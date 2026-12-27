import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s25098 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 900818891721572376) (lf 1138823) (lf 1138823)) (node (lf 12953428137) (lf 1062947929356861476) (lf 12953428137) (lf 12953428137)) (node (lf 16846135515) (lf 140747824168986) (lf 16846135515) (lf 16846135515)) (lf 1121531563521933496)) (node (node (lf 14429642887) (lf 1035937876733116456) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026781) (lf 8191075019440519381000) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555735073) (lf 6936696432321592819738) (lf 53332555735073) (lf 53332555735073)) (lf 70927023743073)) (node (node (lf 122608365609119) (lf 1144019866925006912) (lf 122608365609119) (lf 122608365609119)) (node (lf 15369674953) (lf 693631311247785996) (lf 15369674953) (lf 15369674953)) (node (lf 9076870068535266164902) (lf 9445723847825856102436) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424567)) (node (node (lf 57728185999397) (lf 1112477078286237708) (lf 57728185999397) (lf 57728185999397)) (node (lf 14966972615) (lf 9529802766) (lf 14966972615) (lf 14966972615)) (lf 140203773485287) (lf 3539321))) (node (node (node (lf 13355901063) (lf 9150539907251877609496) (lf 13355901063) (lf 13355901063)) (node (lf 1098981675520925874) (lf 5239505895649074839560) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12839492374438441811996) (lf 120957285662756) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70926889492573)) (node (node (lf 1270064576834273307) (lf 9297996777246626889772) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 68723570810909) (lf 8560136001704948105224) (lf 68723570810909) (lf 68723570810909)) (node (lf 9445746397716005126304) (lf 8560280126788628873242) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 141304224751809)) (node (node (lf 35736342749209) (lf 126457259884646) (lf 35736342749209) (lf 35736342749209)) (node (lf 1035945575462789254) (lf 9445453618654073847820) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 136904835916005) (lf 1062971565098647594) (lf 136904835916005) (lf 136904835916005)) (lf 3195211)) (node (node (lf 12416524425) (lf 1112518859728715788) (lf 12416524425) (lf 12416524425)) (node (lf 15101206729) (lf 720654008523685902) (lf 15101206729) (lf 15101206729)) (lf 70926084202577) (lf 109961632899100))) (node (node (node (lf 1171471) (lf 6641602571436743295004) (lf 1171471) (lf 1171471)) (node (lf 1368215) (lf 6051171642093026263048) (lf 1368215) (lf 1368215)) (node (lf 9298167940976408625308) (lf 114361826410556) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304224522429)) (node (node (lf 51131384569883) (lf 109962840637486) (lf 51131384569883) (lf 51131384569883)) (node (lf 9298023808194401632412) (lf 9445777875628221857800) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 130307766132963) (lf 1153009474127347744) (lf 130307766132963) (lf 130307766132963)) (lf 3293453)) (node (node (lf 15100813465) (lf 9372063005305799114848) (lf 15100813465) (lf 15100813465)) (node (lf 1794253) (lf 1152998479011069964) (lf 1794253) (lf 1794253)) (node (lf 15906726115) (lf 9445732873716808532038) (lf 15906726115) (lf 15906726115)) (lf 3195229)) (node (node (lf 59926403964941) (lf 1466410) (lf 59926403964941) (lf 59926403964941)) (node (lf 5839151175) (lf 990869989521440782) (lf 5839151175) (lf 5839151175)) (lf 9224480056518695862450) (lf 105562445316160))) (node (node (node (lf 1712265) (lf 1117002669220626460) (lf 1712265) (lf 1712265)) (node (lf 16711622809) (lf 127552476479496) (lf 16711622809) (lf 16711622809)) (node (lf 9371954918371161129118) (lf 130855843250256) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304358887615)) (node (node (lf 990895282853224602) (lf 864793390553235514) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 17114325151) (lf 9445372553860781031436) (lf 17114325151) (lf 17114325151)) (node (lf 57731273482311) (lf 846766893926006820) (lf 57731273482311) (lf 57731273482311)) (lf 3522847)) (node (node (lf 810742502202319010) (lf 806229004821676040) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 15906611405) (lf 8707854071681992327180) (lf 15906611405) (lf 15906611405)) (node (lf 139104127639725) (lf 9445777921807710224476) (lf 139104127639725) (lf 139104127639725)) (lf 3195245)) (node (node (lf 1433647) (lf 806234503587856410) (lf 1433647) (lf 1433647)) (node (lf 8120967253) (lf 8707908115977032499214) (lf 8120967253) (lf 8120967253)) (lf 991351) (lf 8264843990133075312664)))) (node (node (node (node (lf 1335435) (lf 7896044216647034552344) (lf 1335435) (lf 1335435)) (node (lf 105564794618024) (lf 103366105989162) (lf 105564794618024) (lf 105564794618024)) (node (lf 14967070875) (lf 108862389141536) (lf 14967070875) (lf 14967070875)) (lf 17114833147)) (node (node (lf 87971199107208) (lf 1008898683024703528) (lf 87971199107208) (lf 87971199107208)) (node (lf 68723570860085) (lf 738665108498317320) (lf 68723570860085) (lf 68723570860085)) (node (lf 8657838113) (lf 738675004102967322) (lf 8657838113) (lf 8657838113)) (lf 70926889590849)) (node (node (lf 122608365592731) (lf 1144030867007455316) (lf 122608365592731) (lf 122608365592731)) (node (lf 15302557896) (lf 8559982881516640485388) (lf 15302557896) (lf 15302557896)) (node (lf 66527500755045) (lf 891816085010481194) (lf 66527500755045) (lf 66527500755045)) (lf 3350935)) (node (node (lf 10920940896786378440712) (lf 135799081615372) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14966972559) (lf 120955809267726) (lf 14966972559) (lf 14966972559)) (lf 140203773255855) (lf 3416479))) (node (node (node (lf 145138219417609) (lf 1008889886931681304) (lf 145138219417609) (lf 145138219417609)) (node (lf 93696104730989123072213014) (lf 6051162634893771505672) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 121510733455517) (lf 130852890460196) (lf 121510733455517) (lf 121510733455517)) (lf 114852675792889672658288700)) (node (node (lf 102815008776339) (lf 109962706419756) (lf 102815008776339) (lf 102815008776339)) (node (lf 139100906021045) (lf 8707754990291166740488) (lf 139100906021045) (lf 139100906021045)) (node (lf 15504023779) (lf 738678302637850656) (lf 15504023779) (lf 15504023779)) (lf 1157564759124213952)) (node (node (lf 53330676293661) (lf 139651399532656) (lf 53330676293661) (lf 53330676293661)) (node (lf 13490512009) (lf 8117306059743079727116) (lf 13490512009) (lf 13490512009)) (node (lf 128108474212521) (lf 1153049056546455594) (lf 128108474212521) (lf 128108474212521)) (lf 3211601)) (node (node (lf 32438747504683) (lf 12013649934) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698586323) (lf 8560009904213916385294) (lf 14698586323) (lf 14698586323)) (lf 70926084153425) (lf 1116978478823964700))) (node (node (node (lf 1216014783430770703) (lf 9297933718055750565916) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8120639541) (lf 8190993954647226564616) (lf 8120639541) (lf 8120639541)) (node (lf 53332690001951) (lf 129754989428796) (lf 53332690001951) (lf 53332690001951)) (lf 139104127525053)) (node (node (lf 51131384569869) (lf 8264979113515059462196) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362592315) (lf 78074720927756) (lf 4362592315) (lf 4362592315)) (node (lf 15369789605) (lf 8781496943784004911136) (lf 15369789605) (lf 15369789605)) (lf 3244303)) (node (node (lf 15235063971) (lf 1117018059967430756) (lf 15235063971) (lf 15235063971)) (node (lf 1925327) (lf 8781496932788888633356) (lf 1925327) (lf 1925327)) (node (lf 1126030764565946594) (lf 8560280156475442823248) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3162463)) (node (node (lf 59927477723149) (lf 13289021510) (lf 59927477723149) (lf 59927477723149)) (node (lf 122609976631495) (lf 8117414147233648443406) (lf 122609976631495) (lf 122609976631495)) (lf 8389566565) (lf 13422911600))) (node (node (node (lf 14161240211) (lf 9298167905236374257692) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665770) (lf 693629112224530440) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510338141) (lf 129757136912476) (lf 6510338141) (lf 6510338141)) (lf 9445881521099734106334)) (node (node (lf 18144022454295) (lf 1008908578629353530) (lf 18144022454295) (lf 18144022454295)) (node (lf 11806492703664705601568) (lf 9395585036) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 108203214782563847118798886) (lf 1062939679261016100) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3326241)) (node (node (lf 1026919682631073957) (lf 1112516660436992008) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 6376005711) (lf 8707863078881247084556) (lf 6376005711) (lf 6376005711)) (node (lf 1135037413930401964) (lf 8781695136252470034526) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3342701)) (node (node (lf 11142328850567594819598) (lf 999897533902471194) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1549291054145634328) (lf 9445804900524521013262) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 2089207) (lf 711652311524687896)))) (node (node (node (node (lf 303113) (lf 864774698855563288) (lf 303113) (lf 303113)) (node (lf 1532083) (lf 1112503470458011718) (lf 1532083) (lf 1532083)) (node (lf 1810525) (lf 127554087092256) (lf 1810525) (lf 1810525)) (lf 17114816747)) (node (node (lf 101165808427144) (lf 1035920280788975656) (lf 101165808427144) (lf 101165808427144)) (node (lf 35738221977645) (lf 8781388844198808289288) (lf 35738221977645) (lf 35738221977645)) (node (lf 123710025212065) (lf 9445471640749164757018) (lf 123710025212065) (lf 123710025212065)) (lf 70926621089857)) (node (node (lf 8191075032088930599054) (lf 1035951073020133472) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 179226167328839) (lf 6051252709085342334988) (lf 179226167328839) (lf 179226167328839)) (node (lf 66527500754985) (lf 936857579513495594) (lf 66527500754985) (lf 66527500754985)) (lf 3547567)) (node (node (lf 11342766217) (lf 990890333708189708) (lf 11342766217) (lf 11342766217)) (node (lf 184724396580942) (lf 130851414065166) (lf 184724396580942) (lf 184724396580942)) (lf 1144045712696787118) (lf 711652313336627224))) (node (node (node (lf 900812294652502150) (lf 1035911484695953432) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1515671) (lf 8190984947447971807240) (lf 1515671) (lf 1515671)) (node (lf 139103322218701) (lf 13959299114) (lf 139103322218701) (lf 139103322218701)) (lf 139105067180253)) (node (node (lf 8043618171440365453450) (lf 8412724198492798189612) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139101174472885) (lf 8191345235418162102280) (lf 139101174472885) (lf 139101174472885)) (node (lf 15504007331) (lf 8707601881097975398432) (lf 15504007331) (lf 15504007331)) (lf 3547567)) (node (node (lf 10625756967207516225560) (lf 9150548947436481200212) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 14027399305) (lf 9445471633052583362572) (lf 14027399305) (lf 14027399305)) (node (lf 1117020816129196200) (lf 8707908141265799938108) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3342673)) (node (node (lf 10994736881380318609451) (lf 1112516660839645198) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 14698569875) (lf 6936714440123032567822) (lf 14698569875) (lf 14698569875)) (lf 2007251) (lf 109961767116830))) (node (node (node (lf 1171593) (lf 8264952078723155656732) (lf 1171593) (lf 1171593)) (node (lf 8120639513) (lf 87970057289736) (lf 8120639513) (lf 8120639513)) (node (lf 105785658228184424664121374) (lf 120959567364166) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9445872513899808129212)) (node (node (lf 103914386186381) (lf 9298023803242437673012) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228243487) (lf 639588115719241740) (lf 4228243487) (lf 4228243487)) (node (lf 16443580645) (lf 8781641058972081029152) (lf 16443580645) (lf 16443580645)) (lf 3277079)) (node (node (lf 3557105701) (lf 1144052852273938544) (lf 3557105701) (lf 3557105701)) (node (lf 1925259) (lf 8707754992490189996044) (lf 1925259) (lf 1925259)) (node (lf 68727060930661) (lf 9445732879214366670928) (lf 68727060930661) (lf 68727060930661)) (lf 3342687)) (node (node (lf 12684992653) (lf 14765416540) (lf 12684992653) (lf 12684992653)) (node (lf 1108003719927611542) (lf 8781541969884674048014) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16712114389) (lf 123154631360608))) (node (node (node (lf 1252047977422454807) (lf 6862963501421172195358) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 855787295844221082) (lf 8191047997842755108872) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8657838175) (lf 129757271130206) (lf 8657838175) (lf 8657838175)) (lf 9408965512754617893054)) (node (node (lf 18144022421519) (lf 1117002671636545600) (lf 18144022421519) (lf 18144022421519)) (node (lf 17248559295) (lf 120955675049996) (lf 17248559295) (lf 17248559295)) (node (lf 131407277777063) (lf 8707709969688055742500) (lf 131407277777063) (lf 131407277777063)) (lf 3195179)) (node (node (lf 15503532199) (lf 806222408020246540) (lf 15503532199) (lf 15503532199)) (node (lf 7449731143) (lf 8781695091172493295628) (lf 7449731143) (lf 7449731143)) (lf 62129856929839) (lf 3359091)) (node (node (lf 16040583343) (lf 87964353118240) (lf 16040583343) (lf 16040583343)) (node (lf 1794139) (lf 103364428267546) (lf 1794139) (lf 1794139)) (lf 8658034793) (lf 900814493674995736)))) (node (node (node (node (lf 13355786375) (lf 1135017067461705752) (lf 13355786375) (lf 13355786375)) (node (lf 103916265447589) (lf 1112516665268830288) (lf 103916265447589) (lf 103916265447589)) (node (lf 68725987057693) (lf 11006197796) (lf 68725987057693) (lf 68725987057693)) (lf 16846119099)) (node (node (lf 50031738724379) (lf 7084360466799689891884) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723839311917) (lf 999873890375516168) (lf 68723839311917) (lf 68723839311917)) (node (lf 141302345474209) (lf 1153006175592464410) (lf 141302345474209) (lf 141302345474209)) (lf 116061638510497148122693696)) (node (node (lf 1318945) (lf 1144037464077221984) (lf 1318945) (lf 1318945)) (node (lf 127008023044231) (lf 8191075021639542636556) (lf 127008023044231) (lf 127008023044231)) (node (lf 66528037642281) (lf 1062963868517138474) (lf 66528037642281) (lf 66528037642281)) (lf 3260743)) (node (node (lf 15637749925) (lf 999897532962947084) (lf 15637749925) (lf 15637749925)) (node (lf 184725470445649) (lf 693632410759413774) (lf 184725470445649) (lf 184725470445649)) (lf 70926084202605) (lf 109961364463640))) (node (node (node (lf 1155085) (lf 6862900449926877265948) (lf 1155085) (lf 1155085)) (node (lf 1466519) (lf 9445363544462503018504) (lf 1466519) (lf 1466519)) (node (lf 8265136760400524181660) (lf 15838576682) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304224719069)) (node (node (lf 33537319477275) (lf 1116987273641852972) (lf 33537319477275) (lf 33537319477275)) (node (lf 139100905906333) (lf 8707863076682223829000) (lf 139100905906333) (lf 139100905906333)) (node (lf 59930430972003) (lf 999887084515049504) (lf 59930430972003) (lf 59930430972003)) (lf 3178765)) (node (node (lf 12953329821) (lf 1117015860944175200) (lf 12953329821) (lf 12953329821)) (node (lf 876623) (lf 999876089398771724) (lf 876623) (lf 876623)) (node (lf 7315742763) (lf 8707800060372300988486) (lf 7315742763) (lf 7315742763)) (lf 3277145)) (node (node (lf 24741897609229) (lf 12013797408) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832804051) (lf 8781388847497343172622) (lf 14832804051) (lf 14832804051)) (lf 2056403) (lf 1008901983371526190))) (node (node (node (lf 14026907785) (lf 8265006121918684200988) (lf 14026907785) (lf 14026907785)) (node (lf 16711622837) (lf 108860778528776) (lf 16711622837) (lf 16711622837)) (node (lf 140202699612375) (lf 120960238452816) (lf 140202699612375) (lf 140202699612375)) (lf 70927023726687)) (node (node (lf 121508719763613) (lf 9298167918430513791028) (lf 121508719763613) (lf 121508719763613)) (node (lf 12819325087) (lf 8190993956846249820172) (lf 12819325087) (lf 12819325087)) (node (lf 15906676901) (lf 8781695102167609573408) (lf 15906676901) (lf 15906676901)) (lf 3375389)) (node (node (lf 125906229436579) (lf 9127223304) (lf 125906229436579) (lf 125906229436579)) (node (lf 15906513101) (lf 8560226075896518934540) (lf 15906513101) (lf 15906513101)) (node (lf 13429734148749317144620) (lf 8781650099156684619868) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3228009)) (node (node (lf 130304812884133) (lf 15839158380) (lf 130304812884133) (lf 130304812884133)) (node (lf 5839167513) (lf 8781641049076476379150) (lf 5839167513) (lf 5839167513)) (lf 16980549813) (lf 1135043454868357240))) (node (node (node (lf 14429659287) (lf 8264916056523206393896) (lf 14429659287) (lf 14429659287)) (node (lf 1126004372998078618) (lf 9445426594857286320136) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321745) (lf 140753058660456) (lf 6510321745) (lf 6510321745)) (lf 70927023841345)) (node (node (lf 88521357615255) (lf 9298167925027583557696) (lf 88521357615255) (lf 88521357615255)) (node (lf 141300197728417) (lf 130851279847436) (lf 141300197728417) (lf 141300197728417)) (node (lf 131407143297191) (lf 8117504231320823922724) (lf 131407143297191) (lf 131407143297191)) (lf 3440943)) (node (node (lf 15503581351) (lf 9396215820) (lf 15503581351) (lf 15503581351)) (node (lf 7449731087) (lf 9445804899425009385484) (lf 7449731087) (lf 7449731087)) (lf 110621361578709332567834702) (lf 3252619)) (node (node (lf 12953444525) (lf 1071944679626792992) (lf 12953444525) (lf 12953444525)) (node (lf 6376087579) (lf 122056126218266) (lf 6376087579) (lf 6376087579)) (lf 141303956185273) (lf 9150359763266782461976))))) (node (node (node (node (node (lf 1204359) (lf 810731503327019032) (lf 1204359) (lf 1204359)) (node (lf 1417385) (lf 1112518861339328548) (lf 1417385) (lf 1417385)) (node (lf 14832853147) (lf 90170691190816) (lf 14832853147) (lf 14832853147)) (lf 8389615723)) (node (node (lf 7895918115861830975622) (lf 109962437984296) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723839311931) (lf 8560009900915381501960) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010313249) (lf 8117288053041151606810) (lf 70925010313249) (lf 70925010313249)) (lf 70927023743041)) (node (node (lf 87421577519247) (lf 9298276011418640646208) (lf 87421577519247) (lf 87421577519247)) (node (lf 125358554317000) (lf 6936669403027247153164) (lf 125358554317000) (lf 125358554317000)) (node (lf 9076870067985174806694) (lf 8707863092075386617892) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359035)) (node (node (lf 57727112224777) (lf 806234502648332300) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040714439) (lf 103363622961166) (lf 16040714439) (lf 16040714439)) (lf 131407411994799) (lf 3187075))) (node (node (node (lf 13356032135) (lf 8265105198911463276568) (lf 13356032135) (lf 13356032135)) (node (lf 1098979476296319140) (lf 76974940848136) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709890978005) (lf 122056797306916) (lf 123709890978005) (lf 123709890978005)) (lf 70926889492541)) (node (node (lf 87421711769747) (lf 864785693971841068) (lf 87421711769747) (lf 87421711769747)) (node (lf 139101174472891) (lf 8781496930589865377800) (lf 139101174472891) (lf 139101174472891)) (node (lf 1153045214564843680) (lf 8781650062872800903194) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 1157564759124410592)) (node (node (lf 53328528793625) (lf 1117019164847833190) (lf 53328528793625) (lf 53328528793625)) (node (lf 1035945575865442438) (lf 738667307521572876) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 128108608659625) (lf 1071978764487606314) (lf 128108608659625) (lf 128108608659625)) (lf 3260747)) (node (node (lf 15637881001) (lf 1112519959240359948) (lf 15637881001) (lf 15637881001)) (node (lf 1008921229322191048) (lf 6936696425724523053070) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 70926084186217) (lf 954848892238331932))) (node (node (node (lf 148437157003279) (lf 6862963500321660567580) (lf 148437157003279) (lf 148437157003279)) (node (lf 2023575) (lf 6936615357632695353352) (lf 2023575) (lf 2023575)) (node (lf 1826911) (lf 120958896275516) (lf 1826911) (lf 1826911)) (lf 139104664527069)) (node (node (lf 33537319477261) (lf 1144024268192858158) (lf 33537319477261) (lf 33537319477261)) (node (lf 9298010295745849426076) (lf 8781713103371979554824) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15638241507) (lf 8117414157129253093408) (lf 15638241507) (lf 15638241507)) (lf 3326221)) (node (node (lf 15101075617) (lf 9372081019704308629600) (lf 15101075617) (lf 15101075617)) (node (lf 1925325) (lf 7305757406889440149516) (lf 1925325) (lf 1925325)) (node (lf 16846266603) (lf 8781695123058330501190) (lf 16846266603) (lf 16846266603)) (lf 3277149)) (node (node (lf 33538124849165) (lf 2023466) (lf 33538124849165) (lf 33538124849165)) (node (lf 6376054855) (lf 1044913185855193102) (lf 6376054855) (lf 6376054855)) (lf 8389599349) (lf 1116998270033264704))) (node (node (node (lf 1712289) (lf 1144024266984898588) (lf 1712289) (lf 1712289)) (node (lf 9150449853405299277976) (lf 129751499767816) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9371954918370892693662) (lf 140751448047696) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304358756543)) (node (node (lf 8117414157133615939724) (lf 9298023806540972556346) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1581121) (lf 84671790792716) (lf 1581121) (lf 1581121)) (node (lf 61029942616135) (lf 891802890870800420) (lf 61029942616135) (lf 61029942616135)) (lf 3178785)) (node (node (lf 1026915284316102818) (lf 1112477078017802248) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 14832738445) (lf 8781641047976964751372) (lf 14832738445) (lf 14832738445)) (node (lf 1135037413930598604) (lf 8781713149551467921500) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3244397)) (node (node (lf 34637770743823) (lf 98416625795098) (lf 34637770743823) (lf 34637770743823)) (node (lf 6510256153) (lf 8781695092272004923406) (lf 6510256153) (lf 6510256153)) (lf 974951) (lf 702645112269930520)))) (node (node (node (node (lf 1335443) (lf 8264979098121896673304) (lf 1335443) (lf 1335443)) (node (lf 434227) (lf 135803645329450) (lf 434227) (lf 434227)) (node (lf 14698569883) (lf 114359947362336) (lf 14698569883) (lf 14698569883)) (lf 16980599019)) (node (node (lf 101165808427158) (lf 8486529186987256873000) (lf 101165808427158) (lf 101165808427158)) (node (lf 33539064438813) (lf 8117306057544056471560) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010214945) (lf 8191093043734633545754) (lf 70925010214945) (lf 70925010214945)) (lf 70926889525345)) (node (node (lf 122606218043535) (lf 1008923977697722454) (lf 122606218043535) (lf 122606218043535)) (node (lf 15302557900) (lf 8707556834106585333772) (lf 15302557900) (lf 15302557900)) (node (lf 57731273498665) (lf 1044938474622779434) (lf 57731273498665) (lf 57731273498665)) (lf 3375425)) (node (node (lf 10920940896786378424328) (lf 846775145632071692) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 16040714383) (lf 122055320911886) (lf 16040714383) (lf 16040714383)) (lf 1144045712696983758) (lf 3383707))) (node (node (node (lf 13490004103) (lf 9150593950447406153752) (lf 13490004103) (lf 13490004103)) (node (lf 1515699) (lf 630578717441228808) (lf 1515699) (lf 1515699)) (node (lf 123709890928845) (lf 140748495257636) (lf 123709890928845) (lf 123709890928845)) (lf 141304224768237)) (node (node (lf 6862900449933387776138) (lf 1144024268058640428) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139100906021037) (lf 9445624753240890982408) (lf 139100906021037) (lf 139100906021037)) (node (lf 15772459235) (lf 6936714450018637217824) (lf 15772459235) (lf 15772459235)) (lf 1157564758855778496)) (node (node (lf 53330676293657) (lf 1144050658216755320) (lf 53330676293657) (lf 53330676293657)) (node (lf 128107132035271) (lf 8191093036038052151308) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020816129425576) (lf 8781541995173441486908) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3244369)) (node (node (lf 58827026571307) (lf 16577052686) (lf 58827026571307) (lf 58827026571307)) (node (lf 14295916691) (lf 8707583856803861233678) (lf 14295916691) (lf 14295916691)) (lf 111830139851395718072385586) (lf 774706006654812190))) (node (node (node (lf 11745353871) (lf 8264925057125391384604) (lf 11745353871) (lf 11745353871)) (node (lf 4362543145) (lf 8559928836122088685576) (lf 4362543145) (lf 4362543145)) (node (lf 52232909938719) (lf 130854501072956) (lf 52232909938719) (lf 52232909938719)) (lf 9445872513900345131228)) (node (node (lf 10478164998020239958042) (lf 837768494254080052) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4362592303) (lf 5682236762817187397644) (lf 4362592303) (lf 4362592303)) (node (lf 134706081112293) (lf 8191345248612301635616) (lf 134706081112293) (lf 134706081112293)) (lf 3260687)) (node (node (lf 1017911383462019235) (lf 1117019159479058534) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1695883) (lf 8117459182130410602508) (lf 1695883) (lf 1695883)) (node (lf 1941613) (lf 8707854109065387671632) (lf 1941613) (lf 1941613)) (lf 3211615)) (node (node (lf 12684992677) (lf 16577511494) (lf 12684992677) (lf 12684992677)) (node (lf 122609976533143) (lf 8560136005003482988558) (lf 122609976533143) (lf 122609976533143)) (lf 7852564533) (lf 136352864755832))) (node (node (node (lf 945853788618670227) (lf 9371954881531346681884) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 94905178124558541550665754) (lf 6936669400828223897608) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690051153) (lf 130856648556636) (lf 53332690051153) (lf 53332690051153)) (lf 9445881521099734106302)) (node (node (lf 18144022454287) (lf 9298167921729048674362) (lf 18144022454287) (lf 18144022454287)) (node (lf 11806492703664705568800) (lf 103363488743436) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 131407277777123) (lf 1071946878649974820) (lf 131407277777123) (lf 131407277777123)) (lf 3375401)) (node (node (lf 3154452519) (lf 1062947927477813256) (lf 3154452519) (lf 3154452519)) (node (lf 7449747535) (lf 8781650055176219508748) (lf 7449747535) (lf 7449747535)) (node (lf 9298226494919463764140) (lf 9445777922907221852254) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3285391)) (node (node (lf 11745419407) (lf 1044933530176258074) (lf 11745419407) (lf 11745419407)) (node (lf 12691900407449786155032) (lf 87971265249306) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 2023655) (lf 6862945483724127797272)))) (node (node (node (node (lf 303117) (lf 1008916277895102488) (lf 303117) (lf 303117)) (node (lf 1466531) (lf 1112519963132674118) (lf 1466531) (lf 1466531)) (node (lf 53332555816989) (lf 129753110380576) (lf 53332555816989) (lf 53332555816989)) (lf 17114816731)) (node (node (lf 1269787) (lf 9150620980841263448104) (lf 1269787) (lf 1269787)) (node (lf 35738221977629) (lf 846751500763217928) (lf 35738221977629) (lf 35738221977629)) (node (lf 141302345490641) (lf 846761396367867930) (lf 141302345490641) (lf 141302345490641)) (lf 70926620958785)) (node (node (lf 8191210140627843104918) (lf 123158725001312) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 179227241070663) (lf 720652909012058124) (lf 179227241070663) (lf 179227241070663)) (node (lf 66528037642341) (lf 1062958370958917674) (lf 66528037642341) (lf 66528037642341)) (lf 3162439)) (node (node (lf 15637749927) (lf 990868891822161932) (lf 15637749927) (lf 15637749927)) (node (lf 184725470322766) (lf 140747018862606) (lf 184725470322766) (lf 184725470322766)) (lf 1144045712428351662) (lf 783709907374686232))) (node (node (node (lf 1155211) (lf 1116976278525575192) (lf 1155211) (lf 1155211)) (node (lf 2023609) (lf 8559919828922833928200) (lf 2023609) (lf 2023609)) (node (lf 139103322218653) (lf 14764703786) (lf 139103322218653) (lf 139103322218653)) (lf 139105067180221)) (node (node (lf 8043618172539877081226) (lf 1008900882047959084) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 103915996946589) (lf 8560280116893024223240) (lf 103915996946589) (lf 103915996946589)) (node (lf 15772442787) (lf 8781388857392947822624) (lf 15772442787) (lf 15772442787)) (lf 3383707)) (node (node (lf 10625756967207516209176) (lf 9150593983432754987092) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 15638012041) (lf 846753699786473484) (lf 15638012041) (lf 15638012041)) (node (lf 1117020815994978472) (lf 8781695117560772362300) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3424599)) (node (node (lf 1342130966965354539) (lf 1071955127135223822) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 981902380739747986) (lf 8117306060842591354894) (lf 981902380739747986) (lf 981902380739747986)) (lf 2007219) (lf 1008893187278503966))) (node (node (node (lf 1319055) (lf 7084387479601361141788) (lf 1319055) (lf 1319055)) (node (lf 12953526453) (lf 90169080578056) (lf 12953526453) (lf 12953526453)) (node (lf 123710025162911) (lf 127556637229126) (lf 123710025162911) (lf 123710025162911)) (lf 9335178535360133824700)) (node (node (lf 121506572230797) (lf 1008916279774150708) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575583) (lf 6936615359831718608908) (lf 12953575583) (lf 12953575583)) (node (lf 134705812644005) (lf 8707863089876363362336) (lf 134705812644005) (lf 134705812644005)) (lf 3162395)) (node (node (lf 55528894308389) (lf 9372081032898448162936) (lf 55528894308389) (lf 55528894308389)) (node (lf 1053962173398220938) (lf 8781541968785162420236) (lf 1053962173398220938) (lf 1053962173398220938)) (node (lf 62129722662957) (lf 8707908152260916215888) (lf 62129722662957) (lf 62129722662957)) (lf 3514795)) (node (node (lf 15906349229) (lf 14899634270) (lf 15906349229) (lf 15906349229)) (node (lf 1108007568553853078) (lf 8191345238716696985614) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16712114357) (lf 1117015862219309152))) (node (node (node (lf 10268893331) (lf 900814494077648926) (lf 10268893331) (lf 10268893331)) (node (lf 1126004373065261234) (lf 8559982879317617229832) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6510338081) (lf 130856782774366) (lf 6510338081) (lf 6510338081)) (lf 2105473)) (node (node (lf 52229017165839) (lf 1144024269400817728) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953559225) (lf 122055186694156) (lf 12953559225) (lf 12953559225)) (node (lf 128108608413863) (lf 8781496945983028166692) (lf 128108608413863) (lf 128108608413863)) (lf 3309867)) (node (node (lf 11745419427) (lf 1112467182681440268) (lf 11745419427) (lf 11745419427)) (node (lf 5302181903) (lf 9445777877827245113356) (lf 5302181903) (lf 5302181903)) (lf 69826572574767) (lf 3424627)) (node (node (lf 16040452239) (lf 846764694902824992) (lf 16040452239) (lf 16040452239)) (node (lf 6376104027) (lf 108861986488346) (lf 6376104027) (lf 6376104027)) (lf 8121032761) (lf 7822194189957278826520)))) (node (node (node (node (lf 10134610055) (lf 1144024266716463128) (lf 10134610055) (lf 10134610055)) (node (lf 134702859460773) (lf 999920075568562268) (lf 134702859460773) (lf 134702859460773)) (node (lf 12839492374438441861204) (lf 103365099356196) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 9372081034554964132026)) (node (node (lf 1270046982769180699) (lf 8264952087519248678956) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 68723839311901) (lf 1044909887320309768) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564942032) (lf 8117414153830718210074) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 116061638510494949099438144)) (node (node (lf 18144022470681) (lf 125357748256868) (lf 18144022470681) (lf 18144022470681)) (node (lf 1035945575865450695) (lf 8560009903114404757516) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 13282196226605860044900) (lf 999920069864292394) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3293511)) (node (node (lf 101716168319113) (lf 999876091076919308) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027448521) (lf 6936669404126758780942) (lf 14027448521) (lf 14027448521)) (lf 62129856946257) (lf 1008889888743620632))) (node (node (node (lf 147337511141389) (lf 900806797361922076) (lf 147337511141389) (lf 147337511141389)) (node (lf 1564839) (lf 78074452492296) (lf 1564839) (lf 1564839)) (node (lf 9298167940976811344028) (lf 15972810794) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304224719037)) (node (node (lf 51129505521691) (lf 1135001672419770412) (lf 51129505521691) (lf 51129505521691)) (node (lf 7084401006900703232156) (lf 8781650052977196253192) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 64328745951333) (lf 1044923081459843104) (lf 64328745951333) (lf 64328745951333)) (lf 3195149)) (node (node (lf 15100813469) (lf 1135030259722092640) (lf 15100813469) (lf 15100813469)) (node (lf 876635) (lf 1044912086343565324) (lf 876635) (lf 876635)) (node (lf 7449960491) (lf 9445669823322025230406) (lf 7449960491) (lf 7449960491)) (lf 3440987)) (node (node (lf 59926403964965) (lf 16577200160) (lf 59926403964965) (lf 59926403964965)) (node (lf 16443482325) (lf 9445471634152094990350) (lf 16443482325) (lf 16443482325)) (lf 2056371) (lf 864793392365174842))) (node (node (node (lf 1319053) (lf 864776897878818844) (lf 1319053) (lf 1319053)) (node (lf 16711688377) (lf 114358336749576) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161194702) (lf 122059750096976) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304358985967)) (node (node (lf 121508719730829) (lf 1135006070466281524) (lf 121508719730829) (lf 121508719730829)) (node (lf 17114325179) (lf 8559928838321111941132) (lf 17114325179) (lf 17114325179)) (node (lf 16443547813) (lf 9445777888822361391136) (lf 16443547813) (lf 16443547813)) (lf 3359007)) (node (node (lf 99517413531813) (lf 12013600776) (lf 99517413531813) (lf 99517413531813)) (node (lf 1810637) (lf 9445669791436188024844) (lf 1810637) (lf 1810637)) (node (lf 13429788193594314407980) (lf 9445732885811436437596) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3309929)) (node (node (lf 130303739076749) (lf 16577822828) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120967255) (lf 8560289127390813863950) (lf 8120967255) (lf 8120967255)) (lf 16443547861) (lf 5829873772398985314328))) (node (node (node (lf 10671546515) (lf 9150422822457658785832) (lf 10671546515) (lf 10671546515)) (node (lf 1548349) (lf 720650709988802568) (lf 1548349) (lf 1548349)) (node (lf 8657838173) (lf 130857722298476) (lf 8657838173) (lf 8657838173)) (lf 70927023808625)) (node (node (lf 105014166282395) (lf 9371954901322555981888) (lf 105014166282395) (lf 105014166282395)) (node (lf 17248559289) (lf 140746884644876) (lf 17248559289) (lf 17248559289)) (node (lf 9076870068535266394310) (lf 8191345250811324891172) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506479)) (node (node (lf 8486285992611741450374) (lf 16577036300) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027448519) (lf 84671925010446) (lf 14027448519) (lf 14027448519)) (lf 110620845065368920025317422) (lf 3408249)) (node (node (lf 1433773) (lf 98417296883748) (lf 1433773) (lf 1433773)) (node (lf 104576584825608357357961242) (lf 127553684439066) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1153058410315284712) (lf 9297933715856727310360))))) (node (node (node (node (node (lf 1335431) (lf 900822190256504856) (lf 1335431) (lf 1335431)) (node (lf 1581229) (lf 1071955128611618852) (lf 1581229) (lf 1581229)) (node (lf 14967070931) (lf 10737762336) (lf 14967070931) (lf 14967070931)) (lf 8389615707)) (node (node (lf 1253401) (lf 1117002670025932840) (lf 1253401) (lf 1253401)) (node (lf 33539064504365) (lf 8707583853505326350344) (lf 33539064504365) (lf 33539064504365)) (node (lf 8657838161) (lf 8560009910810986151962) (lf 8657838161) (lf 8657838161)) (lf 70927023611969)) (node (node (lf 105014032031887) (lf 9372062987713613070400) (lf 105014032031887) (lf 105014032031887)) (node (lf 14228750536) (lf 8117261023746805940236) (lf 14228750536) (lf 14228750536)) (node (lf 1908841) (lf 8781650068370359042084) (lf 1908841) (lf 1908841)) (lf 3391803)) (node (node (lf 57728185999369) (lf 76969236840460) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893165199) (lf 108861181181966) (lf 13893165199) (lf 13893165199)) (lf 140203773485231) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 9150548914451132366872) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1098981675319574692) (lf 5682227753418909384712) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 139103322218715) (lf 127554355527716) (lf 139103322218715) (lf 139103322218715)) (lf 68727329366109)) (node (node (lf 102815008792731) (lf 9298023798844391161900) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916399665325) (lf 8191246156226359771144) (lf 103916399665325) (lf 103916399665325)) (node (lf 1153045214430625952) (lf 8707908122574102265882) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 1157564759124410560)) (node (node (lf 53330676293663) (lf 1144040762612105318) (lf 53330676293663) (lf 53330676293663)) (node (lf 14027399367) (lf 6936714439023520940044) (lf 14027399367) (lf 14027399367)) (node (lf 136904835915945) (lf 1062977062656868394) (lf 136904835915945) (lf 136904835915945)) (lf 3342667)) (node (node (lf 15637749897) (lf 1153019920293822476) (lf 15637749897) (lf 15637749897)) (node (lf 6107619411) (lf 8117288046444081840142) (lf 6107619411) (lf 6107619411)) (lf 62129722695761) (lf 963856091493089308))) (node (node (node (lf 148439304486927) (lf 7084324429206577840156) (lf 148439304486927) (lf 148439304486927)) (node (lf 9076653869361316282518) (lf 7305550239107557474312) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332690034775) (lf 122058407919676) (lf 53332690034775) (lf 53332690034775)) (lf 139104664527037)) (node (node (lf 51129505521677) (lf 1008901981559586862) (lf 51129505521677) (lf 51129505521677)) (node (lf 9298023808193998979228) (lf 9445795890026731372552) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 128108474425509) (lf 8560136014899087638560) (lf 128108474425509) (lf 128108474425509)) (lf 3162383)) (node (node (lf 8265006124671624773784) (lf 1035953266137808996) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1679499) (lf 8117414146134136815628) (lf 1679499) (lf 1679499)) (node (lf 16040943843) (lf 8781713137456840015942) (lf 16040943843) (lf 16040943843)) (lf 3293533)) (node (node (lf 59927477723173) (lf 12617932860) (lf 59927477723173) (lf 59927477723173)) (node (lf 6376054807) (lf 1062927584633110542) (lf 6376054807) (lf 6376054807)) (lf 8121131109) (lf 1135012668542779456))) (node (node (node (lf 936836692953890952) (lf 8486511165991677591580) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 1531963) (lf 130851011411976) (lf 1531963) (lf 1531963)) (node (lf 9371950412022486253726) (lf 122060555403356) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 140204578824415)) (node (node (lf 990895282853224588) (lf 1008916280176803898) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 70922862567457) (lf 87970325725196) (lf 70922862567457) (lf 70922862567457)) (node (lf 57731273252903) (lf 990882084149346340) (lf 57731273252903) (lf 57731273252903)) (lf 3211553)) (node (node (lf 1026919682362613922) (lf 98415417835528) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 15906480269) (lf 9445723834631716569100) (lf 15906480269) (lf 15906480269)) (node (lf 1135037413930598572) (lf 9445804943405474496604) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3260781)) (node (node (lf 61026049810447) (lf 846775146571595802) (lf 61026049810447) (lf 61026049810447)) (node (lf 8120868889) (lf 9445777878926756741134) (lf 8120868889) (lf 8120868889)) (lf 974935) (lf 6862900447727854010392)))) (node (node (node (node (lf 89070240874630) (lf 9150422813661565763608) (lf 89070240874630) (lf 89070240874630)) (node (lf 483379) (lf 129754385449002) (lf 483379) (lf 483379)) (node (lf 16846119067) (lf 120957017227296) (lf 16846119067) (lf 16846119067)) (lf 16980599003)) (node (node (lf 101165338640520) (lf 1026913081534218280) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723570860077) (lf 8191093033839028895752) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025212113) (lf 8707601877799440515098) (lf 123710025212113) (lf 123710025212113)) (lf 70926889525313)) (node (node (lf 122608365592719) (lf 117661166862422) (lf 122608365592719) (lf 122608365592719)) (node (lf 1630279) (lf 8781343810401557757964) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 1062952873400696874) (lf 66528037642343) (lf 66528037642343)) (lf 3440961)) (node (node (lf 11342766245) (lf 1112492471449255948) (lf 11342766245) (lf 11342766245)) (node (lf 1712209) (lf 127552879132686) (lf 1712209) (lf 1712209)) (lf 1144045712696983726) (lf 3309953))) (node (node (node (lf 11342651529) (lf 9298167903037351002136) (lf 11342651529) (lf 11342651529)) (node (lf 1564857) (lf 6936606350433440595976) (lf 1564857) (lf 1564857)) (node (lf 139103322218709) (lf 12616957994) (lf 139103322218709) (lf 139103322218709)) (lf 141304224768221)) (node (node (lf 8043492070650799079562) (lf 8265096202707324796972) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139100906021021) (lf 8707800026287440527368) (lf 139100906021021) (lf 139100906021021)) (node (lf 15369789603) (lf 8117306070738196004896) (lf 15369789603) (lf 15369789603)) (lf 1157563659344150720)) (node (node (lf 10625756950164884652056) (lf 1144052857240010876) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 128106595147913) (lf 8707601870102859120652) (lf 128106595147913) (lf 128106595147913)) (node (lf 1049465172316979368) (lf 8707854098070271393852) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3260753)) (node (node (lf 58827831877675) (lf 1112473779885522958) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698602707) (lf 8781370833098833657870) (lf 14698602707) (lf 14698602707)) (lf 2056437) (lf 837756401438113822))) (node (node (node (lf 7600842271574514024582) (lf 6862999529118679597084) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8120705081) (lf 8707502788712033533960) (lf 8120705081) (lf 8120705081)) (node (lf 69825364451359) (lf 140750105870396) (lf 69825364451359) (lf 69825364451359)) (lf 9445872513900345131196)) (node (node (lf 103914654638235) (lf 9297996781644673400884) (lf 103914654638235) (lf 103914654638235)) (node (lf 4362592287) (lf 5903597691702104670220) (lf 4362592287) (lf 4362592287)) (node (lf 15906709733) (lf 8560280130087163756576) (lf 15906709733) (lf 15906709733)) (lf 3293455)) (node (node (lf 1351717) (lf 1135043453861691504) (lf 1351717) (lf 1351717)) (node (lf 1925339) (lf 8191246158425383026700) (lf 1925339) (lf 1925339)) (node (lf 68727060930667) (lf 8781641085360360095824) (lf 68727060930667) (lf 68727060930667)) (lf 3277151)) (node (node (lf 11611185293) (lf 13960110160) (lf 11611185293) (lf 11611185293)) (node (lf 1108007568553951430) (lf 8560181040999756775438) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16980582645) (lf 138551888011388))) (node (node (node (lf 2080579607) (lf 1116978477548830748) (lf 2080579607) (lf 2080579607)) (node (lf 105016045559963) (lf 7305604282303086018568) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690051105) (lf 140752253354076) (lf 53332690051105) (lf 53332690051105)) (lf 9445881521099733975230)) (node (node (lf 34636831121435) (lf 1135009369001164858) (lf 34636831121435) (lf 34636831121435)) (node (lf 11806492703664571351072) (lf 108861046964236) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 128108608643271) (lf 7305757420083579682852) (lf 128108608643271) (lf 128108608643271)) (lf 3457321)) (node (node (lf 6912548903) (lf 1112519958971924488) (lf 6912548903) (lf 6912548903)) (node (lf 5436465167) (lf 9445732841830971326476) (lf 5436465167) (lf 5436465167)) (node (lf 1135037413527748780) (lf 8781713150650979549278) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3309935)) (node (node (lf 16040452263) (lf 1071955127940530202) (lf 16040452263) (lf 16040452263)) (node (lf 1549304248956272664) (lf 90170288537626) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 2023639) (lf 756688307798474776)))) (node (node (node (node (lf 10134560903) (lf 1026930676404617240) (lf 10134560903) (lf 10134560903)) (node (lf 1466515) (lf 1153057307581481030) (lf 1466515) (lf 1466515)) (node (lf 68725718605909) (lf 130852622024736) (lf 68725718605909) (lf 68725718605909)) (lf 17114816699)) (node (node (lf 32437673631771) (lf 1116985074618597416) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723839311925) (lf 891787497708011528) (lf 68723839311925) (lf 68723839311925)) (node (lf 141302345490593) (lf 891797393312661530) (lf 141302345490593) (lf 141302345490593)) (lf 70926084087873)) (node (node (lf 8191210140627843104910) (lf 1117015866312949856) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 127008023060679) (lf 6936696424625011425292) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454227497) (lf 990906273405468714) (lf 62129454227497) (lf 62129454227497)) (lf 3211591)) (node (node (lf 12416524453) (lf 1112510063635562508) (lf 12416524453) (lf 12416524453)) (node (lf 1513271053890756686) (lf 5903651735997144842254) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 9372022478413690945710) (lf 837753102903230488))) (node (node (node (lf 1171595) (lf 1143997876692451352) (lf 1171595) (lf 1171595)) (node (lf 1564851) (lf 8707493781512778776584) (lf 1564851) (lf 1564851)) (node (lf 139103053717661) (lf 14898937898) (lf 139103053717661) (lf 139103053717661)) (lf 139105067049149)) (node (node (lf 1286173) (lf 9150593961442522431532) (lf 1286173) (lf 1286173)) (node (lf 139100905971885) (lf 8707854069482969071624) (lf 139100905971885) (lf 139100905971885)) (node (lf 1053968771944571042) (lf 846764694902751264) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3227913)) (node (node (lf 10805829785) (lf 1144030862041284692) (lf 10805829785) (lf 10805829785)) (node (lf 1044949476249747592) (lf 891789696731267084) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1925227) (lf 8117504250012521594950) (lf 1925227) (lf 1925227)) (lf 3211609)) (node (node (lf 1417261) (lf 12013748250) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 8191093037137563779086) (lf 1744981) (lf 1744981)) (lf 2023651) (lf 109962706640940))) (node (node (node (lf 1712271) (lf 8264979100320919928860) (lf 1712271) (lf 1712271)) (node (lf 12416622761) (lf 9127149576) (lf 12416622761) (lf 12416622761)) (node (lf 123710025097375) (lf 129755660517446) (lf 123710025097375) (lf 123710025097375)) (lf 9445872510601273245884)) (node (node (lf 121508719730843) (lf 1144024268595511348) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114341567) (lf 7305550241306580729868) (lf 17114341567) (lf 17114341567)) (node (lf 15638241445) (lf 8781650066171335786528) (lf 15638241445) (lf 15638241445)) (lf 3195163)) (node (node (lf 55528894341157) (lf 1112466082901360648) (lf 55528894341157) (lf 55528894341157)) (node (lf 1712333) (lf 9445624755439914237964) (lf 1712333) (lf 1712333)) (node (lf 68727060930605) (lf 8560289170271767347292) (lf 68727060930605) (lf 68727060930605)) (lf 3375461)) (node (node (lf 15906218125) (lf 15570722920) (lf 15906218125) (lf 15906218125)) (node (lf 6510272597) (lf 8560280120191559106574) (lf 6510272597) (lf 6510272597)) (lf 16980549861) (lf 136348770959472))) (node (node (node (lf 10671562903) (lf 900822190659158046) (lf 10671562903) (lf 10671562903)) (node (lf 9224227824150620029082) (lf 8707556831907562078216) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 70925010329681) (lf 129757942218856) (lf 70925010329681) (lf 70925010329681)) (lf 70927023841401)) (node (node (lf 52228882915343) (lf 1008911877164236864) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953559201) (lf 127552744914956) (lf 12953559201) (lf 12953559201)) (node (lf 131407143526599) (lf 8707755005684329529380) (lf 131407143526599) (lf 131407143526599)) (lf 3326251)) (node (node (lf 15503515811) (lf 9395658764) (lf 15503515811) (lf 15503515811)) (node (lf 7449862223) (lf 8781713105571002810380) (lf 7449862223) (lf 7449862223)) (lf 69826438324271) (lf 3506547)) (node (node (lf 131404458745999) (lf 1112492472791433248) (lf 131404458745999) (lf 131404458745999)) (node (lf 8255152219) (lf 114359544709146) (lf 8255152219) (lf 8255152219)) (lf 113643749955258445950943288) (lf 8264916047727113371672)))) (node (node (node (node (lf 11208351879) (lf 7896161310237346398232) (lf 11208351879) (lf 11208351879)) (node (lf 846777897163571364) (lf 1071984266676387944) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12839366271999406669852) (lf 108862657576996) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 2072701)) (node (node (lf 1270064574955225115) (lf 9297969755648862617644) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 33538661785629) (lf 1062924286098227208) (lf 33538661785629) (lf 33538661785629)) (node (lf 1013431976714698912) (lf 8560226083593100328986) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 141304358772929)) (node (node (lf 35736342749213) (lf 1117018065336205412) (lf 35736342749213) (lf 35736342749213)) (node (lf 963883583378350214) (lf 8707583855704349605900) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 13282160193960349040680) (lf 1044956066809085994) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3342663)) (node (node (lf 128105521160357) (lf 1112511163147206668) (lf 128105521160357) (lf 128105521160357)) (node (lf 15101206735) (lf 8559982882616152113166) (lf 15101206735) (lf 15101206735)) (lf 70926084202601) (lf 711654512359882780))) (node (node (node (lf 11611119757) (lf 8264852999531353325596) (lf 11611119757) (lf 11611119757)) (node (lf 1564823) (lf 5682236760618164142088) (lf 1564823) (lf 1564823)) (node (lf 9298167940976811278492) (lf 17180917802) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304224653533)) (node (node (lf 33537051025421) (lf 1144008871808729132) (lf 33537051025421) (lf 33537051025421)) (node (lf 9298023808194401697964) (lf 8707908112678497615880) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 59930430971941) (lf 1062937480237760544) (lf 59930430971941) (lf 59930430971941)) (lf 3244301)) (node (node (lf 123708011454621) (lf 1144037459111051360) (lf 123708011454621) (lf 123708011454621)) (node (lf 181426532859982) (lf 1062926485121482764) (lf 181426532859982) (lf 181426532859982)) (node (lf 109412288176133265261609002) (lf 8781641079862801956934) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3490139)) (node (node (lf 33538124898317) (lf 12013830180) (lf 33538124898317) (lf 33538124898317)) (node (lf 134155184283858) (lf 846754799298101262) (lf 134155184283858) (lf 134155184283858)) (lf 1859795) (lf 1008908580441292858))) (node (node (node (lf 1712269) (lf 1008916278163537948) (lf 1712269) (lf 1712269)) (node (lf 12416524441) (lf 120955406614536) (lf 12416524441) (lf 12416524441)) (node (lf 8265145767599913156766) (lf 127557308317776) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304358985951)) (node (node (lf 846764701413228684) (lf 1144013269855240244) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819226783) (lf 8707502790911056789516) (lf 12819226783) (lf 12819226783)) (node (lf 9003074085041039229092) (lf 8781713116566119088160) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3440927)) (node (node (lf 125906229469349) (lf 9127780360) (lf 125906229469349) (lf 125906229469349)) (node (lf 1941709) (lf 8191345237617185357836) (lf 1941709) (lf 1941709)) (node (lf 13429788191944845590572) (lf 8707908158857985982556) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3391851)) (node (node (lf 130304812884109) (lf 15973376110) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510272537) (lf 8707863079980758712334) (lf 6510272537) (lf 6510272537)) (lf 16443547829) (lf 7084252369413516525592))) (node (node (node (lf 14429642899) (lf 1008916278968844328) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026805) (lf 6936696422425988169736) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510321697) (lf 140753327095916) (lf 6510321697) (lf 6510321697)) (lf 70927023808609)) (node (node (lf 122606352326811) (lf 1116998268758130752) (lf 122606352326811) (lf 122606352326811)) (node (lf 17248559265) (lf 5903651734897633214476) (lf 17248559265) (lf 17248559265)) (node (lf 9076870068535266394278) (lf 8707854084876131860516) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424565)) (node (node (lf 1384489) (lf 693631311851765772) (lf 1384489) (lf 1384489)) (node (lf 14966989007) (lf 87970459942926) (lf 14966989007) (lf 14966989007)) (lf 110621361578709332567638062) (lf 3449251)) (node (node (lf 1433769) (lf 990890335318802468) (lf 1433769) (lf 1433769)) (node (lf 14967087323) (lf 129752707727386) (lf 14967087323) (lf 14967087323)) (lf 9445854497302812360888) (lf 783709905562746904))))) (node (node (node (node (node (lf 1204363) (lf 7822257240352062128152) (lf 1204363) (lf 1204363)) (node (lf 1581225) (lf 1153019921904435236) (lf 1581225) (lf 1581225)) (node (lf 16846151899) (lf 103364830920736) (lf 16846151899) (lf 16846151899)) (lf 8389615675)) (node (node (lf 2214797321) (lf 1144024267790204968) (lf 2214797321) (lf 2214797321)) (node (lf 33539064504349) (lf 8781370829800298774536) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510223393) (lf 8707583863400931000346) (lf 6510223393) (lf 6510223393)) (lf 70926889590897)) (node (node (lf 122606218076303) (lf 9372081002112122585152) (lf 122606218076303) (lf 122606218076303)) (node (lf 15302492360) (lf 8191048000041778364428) (lf 15302492360) (lf 15302492360)) (node (lf 62129454243941) (lf 8781713118765142343716) (lf 62129454243941) (lf 62129454243941)) (lf 3506491)) (node (node (lf 10920940896786378440740) (lf 98415686270988) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 16040845519) (lf 114358739402766) (lf 16040845519) (lf 16040845519)) (lf 140203773452463) (lf 3391869))) (node (node (node (lf 1122313) (lf 8412724187497681911832) (lf 1122313) (lf 1122313)) (node (lf 516153) (lf 5903588682303826657288) (lf 516153) (lf 516153)) (node (lf 139103053766869) (lf 129753378816036) (lf 139103053766869) (lf 139103053766869)) (lf 68726792364093)) (node (node (lf 102814874558611) (lf 1008916279237279788) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916399665309) (lf 8560181037701221892104) (lf 103916399665309) (lf 103916399665309)) (node (lf 6913040483) (lf 9445777885523826507802) (lf 6913040483) (lf 6913040483)) (lf 9482770506747171569856)) (node (node (lf 35736342732825) (lf 136352864600176) (lf 35736342732825) (lf 35736342732825)) (node (lf 15638012103) (lf 7305649320498383061004) (lf 15638012103) (lf 15638012103)) (node (lf 136904835899561) (lf 1071984262045827114) (lf 136904835899561) (lf 136904835899561)) (lf 3178833)) (node (node (lf 8560118005452542083208) (lf 1153057303689166860) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14430150867) (lf 8191075022739054264334) (lf 14430150867) (lf 14430150867)) (lf 70926084186193) (lf 1008892087766876188))) (node (node (node (lf 148439304617999) (lf 900814493943431196) (lf 148439304617999) (lf 148439304617999)) (node (lf 4362543157) (lf 8117206978352254140424) (lf 4362543157) (lf 4362543157)) (node (lf 53332690034719) (lf 127555966140476) (lf 53332690034719) (lf 53332690034719)) (lf 139104664395965)) (node (node (lf 51131384602653) (lf 7084387492795500675124) (lf 51131384602653) (lf 51131384602653)) (node (lf 1564735) (lf 9445804897225986129928) (lf 1564735) (lf 1564735)) (node (lf 15906676963) (lf 8707709967489032486944) (lf 15906676963) (lf 15906676963)) (lf 3211535)) (node (node (lf 11208532131) (lf 9150621013826612281444) (lf 11208532131) (lf 11208532131)) (node (lf 1794255) (lf 8560136003903971360780) (lf 1794255) (lf 1794255)) (node (lf 16846282987) (lf 8191345275000580702288) (lf 16846282987) (lf 16846282987)) (lf 3342685)) (node (node (lf 59926403915789) (lf 16577429564) (lf 59926403915789) (lf 59926403915789)) (node (lf 103367511432038389123694614) (lf 1071934784022069262) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8121131061) (lf 123158725222496))) (node (node (node (lf 10403111059) (lf 1008892085954936860) (lf 10403111059) (lf 10403111059)) (node (lf 33539064422427) (lf 140746616209416) (lf 33539064422427) (lf 33539064422427)) (node (lf 1843297) (lf 127558113624156) (lf 1843297) (lf 1843297)) (lf 140203773386943)) (node (node (lf 1302559) (lf 1144024268998164538) (lf 1302559) (lf 1302559)) (node (lf 11806492703664705601592) (lf 90169349013516) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 61029808365639) (lf 999889283538305060) (lf 61029808365639) (lf 61029808365639)) (lf 3277089)) (node (node (lf 1026919682631049378) (lf 999897532694511624) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5436465223) (lf 8560289126291302236172) (lf 5436465223) (lf 5436465223)) (node (lf 1067481769849749676) (lf 8707908159957497610334) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3309933)) (node (node (lf 11142328850567594852390) (lf 990890334647713818) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8120967193) (lf 8781713106670514438158) (lf 8120967193) (lf 8120967193)) (lf 2040055) (lf 900806797093486616)))) (node (node (node (node (lf 106505) (lf 8265006119719660945432) (lf 106505) (lf 106505)) (node (lf 1482931) (lf 1112510066856788028) (lf 1482931) (lf 1482931)) (node (lf 9224371956933029675162) (lf 122056528871456) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980598971)) (node (node (lf 828750302635278472) (lf 9150611973642008690728) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723570860061) (lf 8707601867903835865096) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345490653) (lf 8781388854094412939290) (lf 141302345490653) (lf 141302345490653)) (lf 70926621089889)) (node (node (lf 7010483411371519295630) (lf 1144031966519083094) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1468229559387799623) (lf 9445426597056309575692) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 62129454243881) (lf 1071960072789655594) (lf 62129454243881) (lf 62129454243881)) (lf 3522881)) (node (node (lf 92919941079177) (lf 990868890009886732) (lf 92919941079177) (lf 92919941079177)) (node (lf 1513271053890756686) (lf 129751902421006) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1076488969238724782) (lf 702645114081869848))) (node (node (node (lf 13490135177) (lf 1026904285441196056) (lf 13490135177) (lf 13490135177)) (node (lf 1515687) (lf 8117197971152999383048) (lf 1515687) (lf 1515687)) (node (lf 123709890928797) (lf 13288128554) (lf 123709890928797) (lf 123709890928797)) (lf 141304224768189)) (node (node (lf 8043618172539944263818) (lf 9150539918246993887276) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557138589) (lf 9445669789237164769288) (lf 106115557138589) (lf 106115557138589)) (node (lf 15772475619) (lf 8191093047033168429088) (lf 15772475619) (lf 15772475619)) (lf 3318163)) (node (node (lf 10625756967207516225564) (lf 8265105231896812109908) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 15638077641) (lf 8781388846397831544844) (lf 15638077641) (lf 15638077641)) (node (lf 9150634525732254580904) (lf 8781641074365243818044) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3293521)) (node (node (lf 1342130966160048171) (lf 806234502782550030) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 14430134419) (lf 738668407033200654) (lf 14430134419) (lf 14430134419)) (lf 2007267) (lf 864777999202385950))) (node (node (node (lf 1171597) (lf 7084360458003596869660) (lf 1171597) (lf 1171597)) (node (lf 8120639529) (lf 84671522357256) (lf 8120639529) (lf 8120639529)) (node (lf 105784551419033653416149022) (lf 114362497499206) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9445872513900345000124)) (node (node (lf 121506840682651) (lf 8265006135112823734324) (lf 121506840682651) (lf 121506840682651)) (node (lf 4228341791) (lf 6051171644292049518604) (lf 4228341791) (lf 4228341791)) (node (lf 130307766132901) (lf 8707854082677108604960) (lf 130307766132901) (lf 130307766132901)) (lf 3326223)) (node (node (lf 29140078370853) (lf 1144050653250650224) (lf 29140078370853) (lf 29140078370853)) (node (lf 1794187) (lf 8560181039900245147660) (lf 1794187) (lf 1794187)) (node (lf 68726792478765) (lf 9445723872015111913552) (lf 68726792478765) (lf 68726792478765)) (lf 3318163)) (node (node (lf 15906218149) (lf 16577593424) (lf 15906218149) (lf 15906218149)) (node (lf 1108007568553951382) (lf 8707754993589701623822) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16712114405) (lf 139651399639166))) (node (node (node (lf 5838725143) (lf 1144000075715706908) (lf 5838725143) (lf 5838725143)) (node (lf 138001394393243) (lf 8117261021547782684680) (lf 138001394393243) (lf 138001394393243)) (node (lf 6510338129) (lf 127558247841886) (lf 6510338129) (lf 6510338129)) (lf 9445881518900173848766)) (node (node (lf 52229017165851) (lf 1008916280579457088) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953575613) (lf 114358605185036) (lf 12953575613) (lf 12953575613)) (node (lf 131407277777095) (lf 8117414159328276348964) (lf 131407277777095) (lf 131407277777095)) (lf 3162411)) (node (node (lf 6912598055) (lf 1153057303420731400) (lf 6912598055) (lf 6912598055)) (node (lf 6375989319) (lf 8707908114877520871436) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 9445804944504986124382) (lf 1957999) (lf 1957999)) (lf 3482023)) (node (node (lf 12819226767) (lf 1112479278651703328) (lf 12819226767) (lf 12819226767)) (node (lf 1549304248956256280) (lf 10335109146) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 2039929) (lf 6862963498122637312024)))) (node (node (node (node (lf 11208302727) (lf 109961364242456) (lf 11208302727) (lf 11208302727)) (node (lf 93091568025198314593337380) (lf 1044949474772582480) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 68725718605853) (lf 140748226822176) (lf 68725718605853) (lf 68725718605853)) (lf 16846250171)) (node (node (lf 50029859676187) (lf 6862999537914772619308) (lf 50029859676187) (lf 50029859676187)) (node (lf 35738221912093) (lf 936823494652805128) (lf 35738221912093) (lf 35738221912093)) (node (lf 141302345474257) (lf 1044919782924959770) (lf 141302345474257) (lf 141302345474257)) (lf 116061638510497148659695712)) (node (node (lf 8191210140627843072142) (lf 1135030264822464608) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 127007083520135) (lf 8117288045344570212364) (lf 127007083520135) (lf 127007083520135)) (node (lf 66527500738601) (lf 1044949469739221034) (lf 66527500738601) (lf 66527500738601)) (lf 3227975)) (node (node (lf 11342749833) (lf 999876089398845452) (lf 11342749833) (lf 11342749833)) (node (lf 1513271053890756686) (lf 6051225688587089690638) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 62129856946281) (lf 864774700667502616))) (node (node (node (lf 1269899) (lf 9298275989428408090648) (lf 1269899) (lf 1269899)) (node (lf 1466535) (lf 8781280757807751200776) (lf 1466535) (lf 1466535)) (node (lf 9298167940976811344076) (lf 15570108458) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304224719085)) (node (node (lf 18143888236557) (lf 9371954890327439704108) (lf 18143888236557) (lf 18143888236557)) (node (lf 139100905971869) (lf 8560289124092278980616) (lf 139100905971869) (lf 139100905971869)) (node (lf 1876069) (lf 990879885126090784) (lf 1876069) (lf 1876069)) (lf 3326217)) (node (node (lf 10805813401) (lf 9150593984532266614870) (lf 10805813401) (lf 10805813401)) (node (lf 745551) (lf 990868890009813004) (lf 745551) (lf 745551)) (node (lf 7449976939) (lf 8560226107782356140102) (lf 7449976939) (lf 7449976939)) (lf 3227993)) (node (node (lf 33538124898341) (lf 16577151002) (lf 33538124898341) (lf 33538124898341)) (node (lf 6241820755) (lf 8707601871202370748430) (lf 6241820755) (lf 6241820755)) (lf 2056419) (lf 963865987097739310))) (node (node (node (lf 1155209) (lf 837755300114546716) (lf 1155209) (lf 1155209)) (node (lf 12416622745) (lf 103363220307976) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862815) (lf 130855172161606) (lf 140202833862815) (lf 140202833862815)) (lf 2089087)) (node (node (lf 103914654638221) (lf 1008905280094470196) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819325103) (lf 8117206980551277395980) (lf 12819325103) (lf 12819325103)) (node (lf 16443613413) (lf 8707908125872637149216) (lf 16443613413) (lf 16443613413)) (lf 3277083)) (node (node (lf 125905692565667) (lf 806222407751811080) (lf 125905692565667) (lf 125905692565667)) (node (lf 14832771277) (lf 8117504218126684389388) (lf 14832771277) (lf 14832771277)) (node (lf 13429788193594314408036) (lf 8707863122861712195676) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3424615)) (node (node (lf 103915460010125) (lf 16577790056) (lf 103915460010125) (lf 103915460010125)) (node (lf 8120885333) (lf 8707854072781503954958) (lf 8120885333) (lf 8120885333)) (lf 16980549845) (lf 138547794247792))) (node (node (node (lf 10268893319) (lf 1144024267119116318) (lf 10268893319) (lf 10268893319)) (node (lf 1126003273486450842) (lf 8781343808202534502408) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332689952801) (lf 130857453863016) (lf 53332689952801) (lf 53332689952801)) (lf 70927023841393)) (node (node (lf 86441664369572614550798358) (lf 9150593972437638709312) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17248559293) (lf 129751768203276) (lf 17248559293) (lf 17248559293)) (node (lf 131407143526567) (lf 8781541981979301953572) (lf 131407143526567) (lf 131407143526567)) (lf 3408175)) (node (node (lf 11745419399) (lf 12013633548) (lf 11745419399) (lf 11745419399)) (node (lf 6375989263) (lf 9445795892225754628108) (lf 6375989263) (lf 6375989263)) (lf 69826438291503) (lf 3539315)) (node (node (lf 1071961176664227982) (lf 1112510064977739808) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241869851) (lf 120956614574106) (lf 6241869851) (lf 6241869851)) (lf 141303956283625) (lf 774702706307989528)))) (node (node (node (node (lf 13355835527) (lf 8265096191712208519192) (lf 13355835527) (lf 13355835527)) (node (lf 9002857885867424759972) (lf 1153049059969204328) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12839492374438441861148) (lf 114360215797796) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70926889558125)) (node (node (lf 10404369013426501156891) (lf 7084387488397454164012) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723570810925) (lf 7305757404690416893960) (lf 68723570810925) (lf 68723570810925)) (node (lf 1153045214564941984) (lf 9445669799132769419290) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304224751841)) (node (node (lf 53328528793629) (lf 1144039663100477540) (lf 53328528793629) (lf 53328528793629)) (node (lf 1035941177416278150) (lf 8781370831999322030092) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13282196226605860028456) (lf 1062970465587003434) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3162443)) (node (node (lf 128104447385737) (lf 1112516660705427468) (lf 128104447385737) (lf 128104447385737)) (node (lf 15101206733) (lf 6051252710184853962766) (lf 15101206733) (lf 15101206733)) (lf 62129856913489) (lf 864776899690758172))) (node (node (node (lf 918828892453707914) (lf 900812294920142876) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 2023615) (lf 5903597689503081414664) (lf 2023615) (lf 2023615)) (node (lf 9298154428528259072156) (lf 108864268189756) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304224653501)) (node (node (lf 51129237069837) (lf 9372062976718496792620) (lf 51129237069837) (lf 51129237069837)) (node (lf 9298023808194401697948) (lf 8781695088973470040072) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13134604255219359170596) (lf 1071944679626719264) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3260685)) (node (node (lf 12953329817) (lf 9298276029010826690656) (lf 12953329817) (lf 12953329817)) (node (lf 1695949) (lf 1071933684510441484) (lf 1695949) (lf 1695949)) (node (lf 16040960235) (lf 9445723866517553774662) (lf 16040960235) (lf 16040960235)) (lf 3178845)) (node (node (lf 59927477723179) (lf 16577232932) (lf 59927477723179) (lf 59927477723179)) (node (lf 1761367) (lf 891790796242894862) (lf 1761367) (lf 1761367)) (lf 1728691) (lf 1008911878976176192))) (node (node (node (lf 1319049) (lf 109961632677916) (lf 1319049) (lf 1319049)) (node (lf 16711622825) (lf 122054918258696) (lf 16711622825) (lf 16711622825)) (node (lf 9371954918371161194654) (lf 129756331606096) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304358887647)) (node (node (lf 990879889489084556) (lf 8265006138411358617658) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 17114325167) (lf 8781289767206029213708) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 9445795903220870905888) (lf 1892455) (lf 1892455)) (lf 3490079)) (node (node (lf 125906229502117) (lf 16577003528) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679501) (lf 8560280119092047478796) (lf 1679501) (lf 1679501)) (node (lf 13429788193594314358828) (lf 8781695135152958406748) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3178861)) (node (node (lf 1062952877763625100) (lf 16577839214) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8120885273) (lf 8781650056275731136526) (lf 8120885273) (lf 8120885273)) (lf 16443416757) (lf 900805697581842456))) (node (node (node (lf 14429708439) (lf 1026930677478359080) (lf 14429708439) (lf 14429708439)) (node (lf 35738222026797) (lf 7305631303900850290696) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010313297) (lf 140753461313646) (lf 70925010313297) (lf 70925010313297)) (lf 70927023808577)) (node (node (lf 122606352326799) (lf 1135012667536048192) (lf 122606352326799) (lf 122606352326799)) (node (lf 9445602264933595545760) (lf 6051225687487578062860) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9076843046387410583718) (lf 8781641061171104284708) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359031)) (node (node (lf 57727112241161) (lf 693631316415168524) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040730831) (lf 90169483231246) (lf 16040730831) (lf 16040730831)) (lf 110621361574202983892762670) (lf 3473785)) (node (node (lf 1581231) (lf 999897534573559844) (lf 1581231) (lf 1581231)) (node (lf 14832853203) (lf 130852219371546) (lf 14832853203) (lf 14832853203)) (lf 1153058410315284664) (lf 6862999526919656341528))))))
set_option maxRecDepth 524288 in
private def p25098 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdc0594671806a252a026c035009919a62f4866884f3084413c4277842209da337c5e90ce119ae2f4866a815b00dc056403f806600fa300c5e70c0117f62f385fc8bf7179c2fd45cb8bd219ba035c21500d5088610782208a0717ac28144fb8bd613ea0aac5cb02a9085e2f5821689fb17ac27e414b8426052a0d1c5ed03450f362f683cc879f17b41e743d38bda0f4a293c5271b311d363b5874c9c630d6c1dd8e2f89b60c2a716c38306a5330e2008cc29c5707ac0bd476d8e9e1db2714c4c309a21702713c35b066a0c1a07fc38907fa124407f4e25871607cc2c74017802a005c1224e23870e0ff4248845c8d6f1c2435b46c38d861c2439883929c4307046164ce1838e07046704e1f8baa193270ec627083d386e043847d02653866081824499870ffc2e047458e8a157236ac7850da9326e1aa83049607320458a8b0301762d12640cc81016e031464d4c81998602fc64046bb8f0a1aea13ac21104e9385e1fe84389c2b184c3364c838c4e156a57ecafd018602e40638b0495fb320c06480c115f9320e58b80bd1905378619c83370c4e3782709c483083d38461338cbc8eaf1df43ab4e0f874e17026f0cde10ab538362fc86a49c1700140b146df8ea61b7a704c0b917e9381e25b85589c0b19942e04e0381de38062398dff810e04b26fec41d1bf71d0439447618ec21e143944df98d861c2439887d89be70d6c6f9408d847a02326fbc355065e0e8a6f9cdf3086d37d61dd83b91bdd37ce1dd83b91be1370e2f68dc287a3116c2f6807f07a11cce3be873284e7084413946d38da61e0c371472587fa1c92374c7090dd137c66f783529b8317b46e04def8a8e15142e04dcd892a37326f6c65f0b2137ae30782729bd31bbc3af4de78e121b0a32dc65b0b211b9e3b586e68e831e143a04de58bda0f426f1c487073137863b28743083d377e1fe84609bb70ff432f8dda9bbb0ff46edc48f08c1376624583989baf031c20f4dd586be13541834dd38e520e626e8c5ed0bd211926e7c5ed0bd2116a36bc76b0dad373632f84609b9711e456b462f8c5e18ec2e04dad80320ca418f4da590360f9c4954d7f8c4e0724064855b1aea00ea3a2c7670e89356e10a82130019354623c84871995353e23c8b5c9a8f13bc193831e81ff03fc22e447b8e621d1c1c88337083911a623d846908de11e46ad446988f6353c2348d5088f711c4242847b1a8d001e0038365007d1f6624083988ecf1d3c3b3446386be00fa22fc463068e117a3eac349069a11723e1c07d079d1efe2f482db1b4919b62f4866c8f67083c12b822084e30844138476f8ede1f0c3ec868d0fa91c96248843c8e071c9419e46d98d861c24398427185b209c22ffc5e70bfd032e381878b0db2032a35ac7790d691e6e3c287608f2f179c6bf479184c235fa095c12b0f7e1ecc3cd412b82561e443cb412b825636b2135c20d04d5372601b80351b8f08c4116810e9b8b1c4c3af4dc380fe37061d383d09b7f1c5c3bc86c89b7b1d243c187268dfb1df437e4791824a1e423d9c12102561eca6ddcaf91b7302dc5ff4da38bce097c6d14db78bce149c2fe4db58bce368a3e9c5b90c9d1f4616f858e8f831f4c3e887d50d261f023e9c7d31b6a1a3c3df4db58d221a4c3e84db38192311a6d8c5e90c1219a23e2c03700661f146d88af3016e2fe26d8c037006a03cc0778b7a8faf083c15882530bb208823e2c037006a2df460780f517d51dbe3b786890d0e1f023b7c7d70d221f12376c76f0dd936be5898b3701762c026d6c1230f5d089610782249b571bb43b7877e9b53083c1298220822b02dc5f84111822208f408a470f8bb2193a358c6b10e1d369e6508b5f016e33323b8c5e70ba609642fe46b38d661dc42d544ff895213fa6d2c6150cd91bfe35986ff0451368e2e685fc9b4303145f54d9f8c1217023e9c7c30d2a1f4a6cec82715ca02ec5784827817e02dc606421f841e087a111c20f044509a6303820d04d11fe60e085390ab5097612e88268fe71fe41f087f2904f01e404645538fea20a42a9882682f7051c0bd4655880602b210ec20f0439194632a85ad0ca1366e108860f04ed200e2f68079074e0f3a3f1c81110060a4c3f14d998bce173c4104d978b6e13726cac21104e136462f38d909afb175c32942eb85d608a46be870a9047179c4114d938bd605d425884fc812316b42dc83bc8113024411880889b23097c2e88600929b23ec49e86911281209647e894d0cf2253a3adc2fb05e20912357c6af0eb507a60f482290df21df438045018a0208f433745018bd20f3c2dc866882e305c4280482184be180240fc81f104220941ea882a90470984300481f903a208c1eb881e903b0f6c1f0881c9b1f173c2fd46ef8f061bba6c6c0b5087d362e35f87438ed61d0a379c6af0de536261ac800906fe361e29f83529b0b14fc2b346f18f0a1bc26c1c0471aef35dc3784d8188120d4a6bfc5cd0bfd1c4e3c187129afb1e2c37f4d7b8dde1e0c35c46c58f061b126bcc7830da535de3c286c69aeb1d9c3a786c09ae712f42ac4d71870e164a13ac2db0c2a09d24a5c38b009922561af830691270b3409282ea8a0f17a42c381790a05091e123894b0a2a224a123c5070a16225210bc17109f90556123820b02aa0a4410b41a380f20f3a0c9c1a303260912274c24704fa0b9a253c4a709d1) (q (ReplayFast.packedGroup 6 0x18341a944a78a12129a7b7c00502cd3db619680190ef13dae1ad83529b23149c6c8830890431aac35485cd10413da666b8cdb0c4233327b3c355060d3d9615b87b29ec70db41c98f619e52011a7afc53f0ad11826304866c9ebb0d641d14f5b87fa0e1c1a94f5986d6167c1c94d718cbe35c27abc78d0b3e3d5678d876a9ea7073401f4f518cb224f27a7c47f0b420e3a7a6c61d086d3d2e29a861d0ad13d2613281b09e8f0d342b34f45880610e27a1c1e11b313d061a684389e3f3c7c52b4f3d891e3952796c1d5099a3cf278fc3351e5a3c7c61f8c4106ce04647a080111886306c2408f25010e13540e6819902d2058c398830b007e177c00586e9012202d407083bd044204b41d4822d01ce09cc0594f4186ce004460d8487039a0e44027803f0e4e2e0c06986c5008a03ac5f84f3f8db23c9279ec03f061610d42b64f3b880602c279bc65f094a1f5278fcf1f1e6d39561c38e549de31bc429c81c10e020fc477880b081331bc435d853903821c0401d809903653ce62f3852a9d4315b42b3860b1d413cde7968a569e6b13346c24f338dbe03da798c4371e5f150c2a083bb07721702796c00f15d53cae24080eb06da394c1c84f298d9e1cc2793c6d10e4d394e72987269e4b12041c84f238e4e0e3a35bc6b70e613c86240847a9e3f016c6034f1d8c7a10da764c4d91d91389e26c8e269e371c5c3954f199bf6108278bc38908b93c562ac87610ed53c4e1fb8700895b12b4254800d06420c7c1c087c29e23123c21e4f0f8702200a786c381063d3c2e3628efa9e13102408b4f078a7e1642381c6cf0e05057e2ee815e9cc7398c0504f05866a2252369c3f7010e1b4a781c6d501393a561b88e949e0312a42e04eff880e10147714efd8a721b4277dc37300893be63678eb482bf057c10f4ebd810e3af277bc5390e013aa61998ea89deb0e0c6f84ef38a7206ba778c26503651d4e058875301593bbe31084830841092612485f49ddb07946cc4eeb887a10e42eb860b0b813ba61d383bc9dcf02442a44ee5881a102c771c4c709ae1702770c3bf0cbe119276fce5f0e8f3ad436787469dbb38f46bb8d989db703ac02244b189aa05920bac1750962052a76cc07f07a53b5e2ea84dc86eb0dd43684ed585ae09ca769c3d90259042e085810d04893b461d78de49cbf11b472f4ecf86a602c430b82729d9b0ff421b4ecb87920eca00ec1590019006e00d801d04893ac61ae8eb08f1b0dc43c64e19820a3862764c1cf02d13b1e75183529ca30fdc07586d3813a1b4c09646ff87ee03ac728809c8dd700140b241898dfe1bac0c44ec59bde3602761c46508ba3b0632f84a49d7f35dc0244ebd81e611cc75a8ebb825a3ae637386ca9d6f065c0184eb586ee03cc0224eb38a7e360601b8d808ea70b643a94eb189b239f23bcc3830ef13abe1b281db007d3ab629f8e2c9d5713cc1904e8d8ba63a32754c35d099a0c1a752c3c31d493a9e24c843c9d4b0dc4271830e9d47150c750c5410b813a7e2ef821e9d3b18f42b44e9b8626078426f858e9d3306e471ec53b1c793a5e66185c10a860d4a74ac53b0e013a4e1ae83529d2317c434b4e7386ba39ca73dc3771cf53a3e0a484ed09693a3612c85fe9d17002c0b14e8984b20882743c3131b7e3662742c40b0b813a0e1b085631d03190c66183529cff0b5c3a94e7d8a7e073c2b34e7b81ea011273cc3611cef18f42b147758eea1ae273ac35d065239ce26c83069ce31b1c35d803a9cdf1364185461585b618543374e6d895213f2735c37903ca011a734c33f0692159a733cd7b035d39961d383ce9cc71b5c19e4e618bbe1eca72fc3f30839397638983129cb7133c2b34e59889e1d3438c4e578bae193a720c35d099a159a3aec75d0cbe390272ac65f08b5394e36280449ca31b5c36580449c9f18742ae4e4d89de0c6a28ec4bd0a3936061c38d809c97176c26e4e4980320032723c34d0eb93916035800c9c87200c18e46f58dea1c0a720c34d0b1538fe05f803a8f0b05243c243eb8bde02141f54e3d83ca06ba71dc385003e07840264e398ab638de19d841e9c6b132426d85c09c6710243ae4deb8b9e148425484dc9bb7197c3544dcd9af20fdc04e4d479af220761fb80a08f1b138c189478b862615ec38dc76d0e351e261e183108f0f0e0c18e4785898a13ac25a4783870a007c026477d8c2a0b6c139477989de0c7a3bbc01f0e4106460c881a104891dd636280468ee70d6c183476b86ce0e4a32dc5470cb51d761c38dcc8a0317a4280475987ce2072253c5e3094d0f1e2f283c68beb17842fa44e9859213a23a9c2111bd51c861c18d468e230e1c6ed46e18e221b82384c77d0e4108a63be82288deb1c2437a46cf8e121b3a380c7850e010fee3a983fa8a7b1e2429e474f8f121e1a382c7890e091b6e3c586da8e931d3c3c640718ed601c239cc76b0e711cf63bc87588e6f1de439b47178ef21c5a368c7830da11cee3c187488b571ddc2d547238eea16aa390c7730b5514f63ae853c87f71cf41fd471f8e760fea19ec72306791c06390833c8da31c7c19e42298e0208a2038c6d100e136de01b8035022136661b980468f23179c3c844638066118a3e1c3af0f85363e12f8db689ff17ac27f4655806e19524a5c5e71b1d20862f3882082e317ac0b840af806e02ba055c037015502c601b80b08167) (ReplayFast.packedGroup 6 0x8862ec8220843308640b450618bba087a82fc2bd019a09e282ec5ed00fe091279cc5eb1e7140863ad82089f970d8432480d90e493be681087268db31b647ea4571867215c22dac0c11f9512b62da84ac8dff02ec37f4e51817639422c4cdb10b113afe0f28ebe85170dcc77c428785160a1a82dc3671e493d3e1b58f4e8ebb0e1c3ae4e7d839e39f27fbc2b71fed3efe05d8fbe82031254080478986e61e223acc1c90eb133860e48ce09e5b0d947964e5b839e396a82cc37306253e761be8f9c9c6703f47194fe186c63f82157c2af1b51094e15882529ecb0d7c185492384ae248a6e0c5d91ec9363e03c8dc08f0b15143c247c38bda1f0a2e7c5cf1b1d415e29d81b29fd30d847f45055844205a2716c4031c59414e0f280f31d7d39f61b081a5099e05a473e8163028e05242b2863d20aa00148295055865a140c746852aa0a700c43c88532a0a31ca4827c4871131105620a8556a09b0fcc227457187e611ac2b885751f7a36f66de8450903b083440e47d18fa2162a291c4a90a46085a825c3fd092210e2824c4d50611411e2d28392a08b0ca4183504386623d9a820c497074540fe2008ee2a07b0d9c189503b81fa102406680aca073105c368503784c217fa81acfd50db23f8a819c36d1ef540c61c083529f030db47c04425884a0d4a817c36908d60e42452c369114940b61df83eca0570fcc20f502983b615aa813c5d10bf537c61dc84231be140961b5859b0725408e19784d51ecd40861f9836f0da1115e22b866ca03f0cbc7ae4f89883a0da43a18f889cdf0d74737501d86520c1280dc36d1ca63c9209fc363027d1d46079837708da0fcc3a8501986da3c9280bc3f306e940562d2876a8b270aac73f458d8b260d242c6501386ca00fa3dfc36f0f1118a603c808a8b13172c3df82d5058116162c2858906a5181e3038628a02300dc0198b0395fa2c0a2e2c5c50a2e093c2fa4d7b9af63bca0c3c16b030d094e129900f8bb2087a806c6a104b61e5a047cdc900ea023a5cacba11746099c5ca500b837232f2804c1bb1639401e0e08ca8a00b0024801c19702c540062e685fa9fff2d045bb81bb16613ff6303826a85bf0b7c2e542d785ae164275fc3791d7e38f22bec3790af93d867b083949ff7190421e4ff9848207da7fac6d9007536de2e98ff48f7704646db812a8f2b1eec3ca81210f593fde21a80911af93fd612c86009fe709642e9821e9fe30dcc74d4fef84521be40f34da98bbe36a27f6c63f0ad13fae3b0855a9fd319242b44fe78ba2208a080c663020211823a8c751089d3f967d487269fc7031401d419b8432066c0b04fe181b63f4a7efc0d3007d3f7623c83949fb7191c2e04fd987fa0df424684609faf37bc7ad4fd589020e527e9c1d7007d3f4635b83989f9f095c10e457d8afa011a7e6c487071d3f2e1338d469f9337ec20f48f18d0a23c22bec6cd0eda15f27e3c0051b260c7a38ec78d0e3a1b3c1bc80469f8b006418f4fc3895213ea3a8c7510d9e01127e0c72907293efe1fb80eb013d07a616581e8808703ac09786e30d8a010a07cc06701f202b26c5cd8b00753ef623583969e8f0d047a34fbb86d6166c1ca4fa986e63ea27dcc4cf06ca076c6c24e9b8d8a1c4c74d80468437058c0b4814904361702731c53904ce398a77cc7891df21c7204ec3f7017602727dbc0c708da0fcc70e4fb5872a3ece3b085589f6312141c84faf86660c1a7d6c355064a0c0a7d5c6c51d693ea638986c5062201141df8f7e9f4f131c26b8cc3086d3e960078af89f47133c2b24fa186aa0c941824f9f80d20eca7cec35909260e8a7cdc5d707793e660278af89f2f0bcc1044f958c7e159278ec3fd091e3c727c9c05114c93df67be803a9f230c9c1834eab80463aaa7a2c35f060904fe0698f44805f04fc01780889f1f0ff41c0845a9f1b17542eb88a09d73011475c812e915b22d41f288ac9f17015c5314f898e5a0e42786c01f070a0c72726c3831c990e7618e839d0702128a698c367090e0e4248ec00b02c9229623b839091430d6c185489d86e60c4244cc36d0721211621685d70c9509466f28f0d079d01b62f0825100da08a2421ce3506150a2e14b829d0516231a420c843050e210413e8844850f210c1408287113122160e4889c91032474442850d1101227e44f8d250392342a44fc1c1037a34c244bce211891210e42188970526227a15fc211041e0afa44ec1bd038633a203bc077114a227413e88a080ef01dc44f8289113101de1418295112d01ce03b8073001924de1b68046857f036417c8641057d24ce393839292631b5c396492f80fa0032491c5df044521a61b6804890ab11bc1cbc369072d21461b683928b8f214442a828910d109262e38248923b1464287892292370d341a3881f8bd617a42c54759817a00ea010c021063d0f6640f875912360f741ec8932923724c41f189368eb30f943ac83df125d21fe00b80308a2b21fc28a891b0a2e249a28ac5150a32247243fc883110a144c43f4f8786fe0e8a7c2c53706d61b427c1c54d0da11dd63ba803a9f031ca47924f279e4e0e527bfc0e708b93df66c5841c88830fcc1b48700887710ec1a084409ef711e41c84f79819e19527bbc40901fa11727bac6cd008915b629c81b28acb15941a1856c9ee705e427e4f71881202ba0b9c00d1ab605cc122460d8c16))) (q (ReplayFast.packedGroup 6 0x41bc26f84e7077e0f0425f81b5037e382c7458aeb1c560864085804d010605ca3aac26f21b51ace0cc830d0ade073c26781691e72083c8b345c986b638c445084b70992155c6618f4c897f166c86e855b0c0a17243598755097d226e8ae805122c2003c4ac895d1d2a226c5304e958b36167c55e495d861a45a24acc371061a15bc028895f12b625744ac8a5522ce298c2cd81c10db2104481287290e4e1e6c74a80990e260c4c18887f921ba1efc27383c10c0a0fee2e483fa8db3445c52e86d90075459e26a819900a2073c7378ec91f4639040b18e0b1d16177c3eb80890a823a8c0a382090a060e9c0259166a2db07046195161801e45828b5c1c1180945a619a8e72a2cf14ac041825902e545768ae805114a643f60078ae69e9f3d3c3b090fca07f0ffc81f51658c7a15920fec1fd00994576008915ca2c70144511516180a229428afc59f14c1457602880131445456e2668302a10f42842b681e104ca421c0265159836e099c82b50ef87ee02ec70950c18c4243ba6e2cdc50ab13ed631384209d4b06ec7524f03867e0c12752c539097a16947da45b58b6a1c9a722c4fd1b2616f472248b191623a9274ec349067e3a72458c7172181226e3b58f1b0f19054e44d887902a622c2280c9190a02242a3a5c76121b905ce01a81ef02e5113e1e180ef089e0fe405c8f030e95443e0df910e9313276c4ec8244930f26244c38244a2af167457d5155966a06dc5a1515389160e3a8a8c987036e262a83fc48108d62c623e9c5a916f116c62d887d2941b02dc5fe4a01941a06e45004fdb818a41fa31ac6351fb533d667a81c70382338a88ccc09016e2fca670c0c518b1221667088849107446452848819102249c49085111105453e8a48e8aa29b03146344cf19e1202c2442c88519e1452e60980c3189145260ca818d0489451e0078a629a5b03ac04e4cc7998e030c0648cce998f331c0628d2ca28b0d9c1c8417782e605dc1225143818a310a89dc22f227545060438c12a27f06f454e513d841244ee11681f6a273074c2b286451d4144de13290569f2b074c7ca5135869a10fa899c36b17bd385e281852a9a1b123470b4cf199e206e46864d13865a0c7267acd13037233d2805d00b196144c60f0912f82fa0822896c7271f6144ae0618c4aa2530f041fd511b81e63bea7ebc4df1fad225e0e48896836335dc0d84e9b86e60e1c74d41ed83da446a828c6bb20a1449e8918b92a24b17ac2f38530a24707848865121841e084c0b0511f8382306288ec0e71df5446e0f88244a1eb072487a51198186295a88bc0c514b9445600f818d09f238aa889c1cb01aa3a2c32a5111839605a410482f71d19443e133856ca21b0bdc104510b8b4e3762884c40f06a5441e30e82bca16f188c85b421983960862882c72f2049440e0e381c119d544060e38c18a1ff13bc72680210b161f441e785b90cd943f631090b6a1f7072c10450f981ce3dc287bc5dd0f6543d60e08a92a1e7006419050f18b4a2142877c5370b32155a6d9cdb318cd43b63108556a1d717a42c650e987e6106a848d09120492ef60e081c91779439e37881aea16f166485b50e5862a0f62871c5e70bd21aaa870c1c118611de60e08a548cc30e0c2778779004219840c950df8a6e166c2ad50dd8a6e166c2ac50db9d0a02ca86cc1c11701176626985d902d11de61c184ef0ef214c401080230bf20914330c1f10cc21632852c357092e3e1a820c01f0639384e3108e129da70d5c8204ecd86ae1234766447388e642921eac3d51da5435e05b812ca05711b481550d583c24282845c0cf2115434e70c8782a1a30524006443b81ba10ea867c40301653e0e7c1841ea19b0dac29b857aa19711e4864d0b31e47166c1b58f2290ab2154863cf1b0f7d43163b0838e9f8311e47e040c18c4e030420f50c39dee28aa860c72b10a9157e3b0855ea17f09b412250bd8a6e0dc4380472385aa172a1fdc3fb0e45425e29c81bf212d3f5e0f0858c8c7318e47eb50bb8c2e09da85cc4f90645027e05c8267013d2a062358a809e230ff478850b78a6e156a71cc0c71c7142d6332861aa1670fdc7c250b18cbe123c35550af8de23bca6d5c067001917d66d585f4a15b083c1098164843b056c12a82b3043942ae29d857aa1530904853c22f011542961e1844ea14701d41224e5d9cba1c9a850c539037606ba84fc59b06d63f326f1c5a51bc5427623b8d509c77039c71d509b8016058284cc10d03ea1e0a840c3852101425e311855aa12b1f0c006441d87ee02ec20e4fdf86c63f7a849c3f71faa42467c28726a11f0d8c0698403087d113e07783f9089d4236069908b880602ba716ceeb06a536867d9839699030d8c716412f89060b940974827904e36845fb41158186045257ec03915fa3202844c3f7017e107a843c0030165421617a82c4a1070d041a68568a10317ac2f6801f064541fe0618c42a0fb30340648c06a0f733240648cd09a1f343c67981bd19d541e62cf85a11ac1343e0e181b91a1d41de0e986490ac941d62f58322a0e7074c7f44e9786c23a5a72fc0c51cbd41c61b08563069a10da837c371062141b61c481f30a7e37b21bac3f30a760dd210cc1950431027e1fc80ef013d41ae10a8211016141a61c4810703f60132742c40d1d090e5e23b8396a0cf0d041a6856aa0cb1ca47de50639ede) (q (ReplayFast.packedGroup 6 0x8544c189871382262635d836d038200ec05a8ef0930f0db410989e313ce27ac0e085390b4a00ec81c855a93070db41098099138125c610990f113a925ae00f8385063d25964fe902f13fd1eae2048211042a1eaa4b0c3871bd9232e0e78199099e05a243acf291dd920c6067883090e714fc1b08f5a90e3084410782f503960aea109c9d910b2256c0088212907320e401542138056393c02d82131305216602f802a8fbb0d743ee483980b625da3eec4cd1f211eae07e80b28daf1c9c3628936867b0cdc7ea423586ba13342b1417d82fa3662091c2350246046c42c4235901e047c3ee403d852a0a0c465402b9f6a26e401589a906da00f40758e53209d00f601e87ab067a003c4b0823512d50cf63d5803d20a20cf401d80b51b3908d61b68211042a367405a803b0d721afc35d86c50e861ca40228eb501ce08d405986d714351eae01e81b50f5620e44b5902d140120e60da81c1038e259481689fa8f5700e41c6802700c91b5e1f884811f063f5219ec01313c240b40e581b513ca030c01d423584220854867403d846a0db401e86c5042208540228eb501ce26ca01ec03d136908d611a87272032274211ac97713d200f601e8f2b13a105f63628727209d00f611a82390126043c11b822b12ee26244e0803d01b7036c021c1d108c500f67e180eb0422271405c81bf107200f4438402b93723ed411b8235045608e4108820f02fa2724049810f10ea25c44c3836d01d63c24021802b03a6192416182bd016a0b8c17b89a509163ae2015c98b04ce00aa021c9dd130603ac1b68235045608e411b8987012608444c884810176010c19e82671316074c3d58872867b21c441c81d301c5010e1fb80eb046a08ac11c8237130e45440218fbf0dae1b2c19e81ab0091010e0da83f7017603ac108820f03523734021873f05c6441c20f4875871a26f403289dd002626ba015c2110f5a00ac43a49bd816e3c244de81b51e17414401d49bda05a26f2439c02b10e526f600989bc9e130e340324213839e084a4e4c17d13723ed44e44d9d846a08e4108821501563c2483549dd839e40b24e4cd9d06c2084410a8977135227044da836d006e20c420180b501aa02cc4e280e7037a00ec35c86c51df601244e481e51d5a2772722cf0b0d7136764d4897713a2406406287290d7600ec00981b5137a084e109820f09b2059a0becfb502fa26e24f4ce45136926ce059840913a5255e133887082fb015c0be836d06d6255c4d98eb1002226ba0bec05712b626a411b823900ae00cc6ad802503aa118c1b29041008a3b6c75a804701ce05f435a872b2032286c06989e913c60ff40f28ead13d9286e108821513ce367450d417d841e021c014801102fa3b244de50418d961b1437387272032274405a80d3010e26d424380eb025912c6109820f096140b60cb9120a02f0d74193915a9fbb0d847564fc384ce27127dac0511c9e013c4bb4f5183e60e2c29f858e9c9f003c4ad4e49842608547244e4581a620c26cec4090165220e06a8830805700ac6ad483383ba404a418c40320d520be0e98199099e3e8c15b816890230d8475086430ac9132e2658e968fdb060c0144663896e393c21b4195803e0e14840818d032a198a3f4c6e302591b660638fb48cc7042c0fe44af89b6208a160c6ad0d5217e4331824480f705cc028807b14b201ec0b9800f15d901ee7ee805100f60b04511859b06d6014425787790db112be00f8385210201444ad84871f761ca435d801314a612bc05a8883016e293c0838f7103fa1954137911300d238d22c4c3271e990b0603d8fdd00a2288c29b8051213e1c9c52f82c1202e2972160c051213e1ca435d84870de2166c0098a53095e02d444181cb14aa162417b8641038244dc160458994be15bc2c48a6709463d42257c0510ef200ea18ac01314a501ee00f83851fba166c1b5856f00a201ec044800f090e021c1c8872f0e561cc43b686b50e6e1ba4014817d102e0c9c57a818310222b9c41790cd03c20c546ce87e9020e2b8a18ac817064e2bd41c2803507fa3dac3f680e7020e04c457182e3017243ec575407b9fba007c1c2859b06d614dc0288089090e3eec394872f0e561cc43b686b50e6e1ba40078af3010e00a47e18af503062b9c4088579105e19643f48afb01ce04c4171807b08822bc203dc59b0a6e0dac2bc865700a2022400f83850a9615bc01a8833062a0c8c6c9800d00f612bc089823b1c8912be718835b08063dac257906f0a9208bc30686010d490c5618a88309f870c9c40b4e3b80520b8c897481189be144481683228fd31e0c0ff87e9023a2042419c01f070a15bc01a90411f8e4252417c59b1f761cbc39886e90eda04b471d90cc8fdb007c1c2878303fa07ac0ff87ed20de20c47e1850b0a2220a44178833091e252a837c4af09f9419628883ec9fbb014452d800f15dd3f0e40881250fd13d3626a87729e2f1ca48234e199c3209140f7804c9c571d9c3978fdc92f306fc515417182e23f0c6c9816292eb3ce4751495d868e10fa4acc4b71e091ace220906482e7013c0b986b315dd226e3eb82088d6705cc028800f14b5139e77b8ae8897f10240838f1682e7226c0b98f5715e905ce44d915d0d660664282814d00a21354856808912f62bdc4ba897915d214dc2cd876b10aa1ca439390bd15e61e6c3898389207a) (ReplayFast.packedGroup 6 0x6dc82b4e99876a279a4dcc2fd137128060cc8168939b07947b1495b92b6216603088591399256e4ad800f107125de3628eda907320e44bb805d1399241e4818a01120d23361ab88cc9aef3a646bb8e6a9e2f1e6c86e446d88da4132763c0991e2d21866bb893690bf0c9c72683430a8e0c1418383a71c5120fe26b8ec68a33218441f851910bd3f4e6788fe88cdb0b543364fc3904e2bc47dfcae501762b8a7dad00b038e401a6d3d0091621063e0c78146990b369c7da8b09018a32127dacfb51b4d33866708c0a9f6b02ec05f8b1a98db31b405f8afa9eff0d74185485d893a21724aec33f12b935462378d509e830cfc1a084609e37008c1c190b8828f051c0b14a7f82e629fa678c3432269283e0c9853292930cfc18f4947a1e60c741c18d928d47179c2f486a28a2740443d0450d99e202aa123c50d048e2524289894693eb166c6af49958392189c429498d93ea26044ca80c7131927d64fa8a0f018627da4fac0c5019227d278cc76b1e362272426c0f308da0fcc4264ed98a8e0d4a2a6c54d205537de2498df68da31b14368804507e23dfa428c78d0b3e214270ac3731c291d4e2fd894b0b9a158a003c53f06c6034c20181d5000e1d4c2b442eb86ce0e1c71b8ff1189a1c9c2d4876a82b7056c1754e118c2219a26cbc36b0b3e3f526c3ce35108617042ef81669a5300d41c58d86897f129425f4c8789023c64792494586863d02227c36f089d1c6e0f2871a91b316b46cb489191b209f447c488f88a63b62446c5bd0b6e103a427c7410f36213a445cc491c22321a259c14b0b7a16dc25991088a27143c447450d8a1a144c44685091121144e28b85111289143628c850d0a26222a1e9c37b06a50c663e1800d063202041e94ca7989a329c1338d289d8f3bfc7634fa39dfe3d1a7c3c4811f9240627c1cefb1e5245127aac53f070e3a4a791c72f1ef53c761ae901c9e033e1479148519e3621423a5c74b1f753bae6f7875c93ff3ea41a68ff0928706ec71e48cd891a0bb61be83a283eb07d433842eb84aa403a174c5211cd905b62f1824b02da0baa134c2cf04d1089e176822705d1231e3418942851b0a7c14688c68d3b1a742e5429184fe0a6414888cc904b240c41289ff120122166248885164a06ec5994edf914a3ca475a4ed19d6a3ca41cb483186ba20c2767c329003200c2481c657120527f633f89fc807f0d9401f4c81806e320275cc11921393a9e2d28f6293530d944d44df1839e3e8a503c07f140d01f603e8ed0885710ac6f84e87806e3b3a10dd0ad043539961a68eea9cb311f47be4e4f89aa067c18481691cc200c2721c5db0779117e3be845e9c6f197c1c38e158b22162c0f084df1d0d1e261b6878893d70dbc23789ea9beb0ddc3684ded8b3643326edc395076a37f26e1c3290032067c26a80311b3b4114184833f1c8527461998dd48997274439444c18982132a4f4c63d210627a2330c3270cc1287e2c587d11c2928762de85af0779286e18d8a0980423992503c4531cc928166df889c8e371e3438d859709c614dc1b8857a940327fc412895393fe254a481c903104a27fc50049038cf61a0c33b890292a71a344a949ff8d2219fc4ff4a018cf619d447f49ff8d1225424fec6750cfa23e245dc8a3117619e445e45838b0605e483749fb818a3b7a4f6d04506520064256898a93d7431c1c8403f81a6075401f478988de0e4478d878893d318f475349e7896e3d924f2c307060a176c25584dc93c7150c1a48019203a20c41d3831c93c3014c0b949d981ca3dc24eac409006e40c24e8c6d51a5927267978f6a938b008c7368306938303f47bc49bd820e11824dcc4951bb526d62028407069a0e1c32f8f5f0ace162c31b8f00936700cc7a289af9bea1d724d4c1dd0c7e3d7a4d2c4931f0d26467038f6493174114725901c930f0dac7bd498381a23f4a4b8c3611e3925060758efa90a700ec36086bf0ece1d0c427ce370ab921361bb83c31cb22272420c5d11dd1092628c8248850f21041438853109a09fc427485385220a14429469592e21a5447b868312811a563408695120925c6348868f0cf623ea4b2c541096921c685786c690633b8c82247ab87fa39546e187108ebb0d6c7ad46eb9e520e622dfcc1118ce031457a45bb8dd600c22d9c3610c7a3d7a258c3af00fa01aa10ac5d10bfd08467aa903c841f26a400985b30b7608544fd88510e4e1ca401584b10422260c15f820e8b77084c2cd85a5140a12c450e421584260db410a88511ec61ca40f28989013227b22d9c013042608542df89a906da16cc42887290422083c4fd898901322782108c8510e521aec3938213042228244c58759130e260a108c8510e520db410982150422262404c89e48b67084c2d385a5140e12c450f4211842614e41b6821510a235fc39489890132261c4f3420f8426152c01585bb0b66084410782f510e2072c06c864b057916fe00989a912e2262c2df875d0e5212c401589e110621eac4b2475d842608544c484b113c116fe109802b12e2262c1b680990d8e1ca444c8467008a16fc11c80e701ea264432f875d08be13bc6f24991896227fa04bc36d01321b1c29c81c10076011404a80970dea15b24c5c9fb09630664258497186da00ac10989710e521c9c35d8983057e261c3ac80991411261e01588311369260e3cd86bb0426)))) (q (q (ReplayFast.packedGroup 6 0x3872260c53f071600d41b084c11d0522de313855b1bc24312430c1e510c238f2457c027071a45a2455c05114fe2a1a449c16302d205242ef85c0886b177c21a42af83ca21a2092c5a91bb1048e23182af1ec904860918125024204743f0488f806e103477a48878bb6383a3b2c3b506110cf631085a70abe0ed419e855b06720cec1ca8dfb08350cf63b287670e861cbc19e841a8abf169c7b284b70abe442a37fcefb0d8a1c9c698425586e61bfa0aec25502ba418216ac4430ade196416a892890ef02dc7388940907f169481b8f191ec601bc41f486386f60d54192831d138a0c6a41fc2d11fdd206e2d287d88fe7030c0e4803a8f9f0d9c7d489328f670d9c72e91448f570dd4393478b90ea40ca3c0ca75156a2a147958a4c8eff343c59781b7167d17de2fb85c0895b0364256477b83a63fb23a7c36520511c2e00c89468dfb014452b428d85320a32239c68312a50dbe1b784728ddb0df46fb44c5898a3a3a36dc4d51f211ac61bf8f5c8d3b0d5c68642d585aa1a72353c35d1e6909262e682488d1f0cc464d40238706008a160d0e305811a061b98e368cf706ec8434607870643fa2fac59b212517161a189e28b870d044da45938686399228bc3331c9d13a61b089e888af123c3d5407b823201ea097c0c7025d1126170845688730504252443584aa088a20cc6f1221d0f9e35d8f8087c7030c065418989020622127cff10e4d04a6127812884eb024c13282750136039c6ee43e1871200d41edc4071db10ece1ae883e86e3064481042cd8032344a165c7270d8a0b1c43442c99dda2cda15ac2b516c50b1e0f28b36856b3b7459b42b386862792153c03708063f72152cf4b0e510a6e1e789d51bc90a4e2678af482b70a4c27d413582b604d406180c715e10a4e1bf817982f213fc2c5425d970a1e345c842498d421c3a113c227049222dc33d88b484931a0434788be844f22e445e867d116508765648af31cf62b8a105ceff06ba0c1a0ebc01921e63f1403c80a71e05062e0f88960830f0c9c726416d86e21e2a0afc1d708c5056e83e8ae482b31fcc1f183e7115d05561ad83b908720ecc80e888e826f438462f4135826a450c7248b44826b41f458a41298bea062a00ac037002a36aa052c05513c102562048389137901d649588f3049a01d446a80950efe1bb409a8257014a22ac094827b02be247c09b892d05360a0c43188e70f6608747e785ad110e053428b81871daa230a09bc25704f6057c48f824d1b82056c8078863110e0534140851702a904a605288ab00ea235409a892b123204a415a8e6102d904a605288ab125601d446a80950ef61d3c47989190d2624b435385c3189a0a9415988e710c6106430340a5826a24ac03a88d5012a1e0435888f312321a4c126813702521a9c62680a510c60a9c47382c905cd04a609b8dc1025104de14c8297125a370443141359b4a246204ac919059623cc48c869307c224242ef87cf04ae248c730827b0416221c2e2891f02b20f6c039890f026a04dc1d38803012a3d0439283bc84170f6c105890e82db0f84484407592562464479869300ea0f6c48783e7103605b4443820b805a09720b6c92b049224a203ac92b11e6246410586930f021ac403a812990c60296094822680eb1e04358892b07ce206c1058693049a05b4449822705ce13a4461887702320b1c4738075014a012c087420b85260a54431892d07c224241ed84350bae082a0adc2b502b50b2e1f3881a84170ef41d3890e82db0b2c1734155830e239c2c988c2812b175c43182e308ce046443b8145059a3ff4487844900de0f6c49585d1104619cc113870d0e161bf436d80f7012a239c15582a9115623541058155123e149c290888702da24927fec5d71b1e200c1d383811bbe0ef22e7c5cf0ac91b0e1fe843c81971b0c01d404d81963ff200dc01b0099085612d821482f3162c0bc85909ff70d7426c85669223244c43e850f122139260638aea83130db4265839482d70b2c0b5824b031113062608d2883b307642b24689927224ec34488f4895b12647fd434f86b640741dc83bb208a00641948347069e10048338e49095a1702863c94b204e2282716c3b9198638b2833c5ed0bd60c6a81fd03f20cd42f61da83ee800b0d6c1ff84011c520c0c1dd8347069a330c27684b5000a0c7a85cce3109aa1e144508fd399860ee46f78f6a822f08c411681169eab19247e944c187fe0d3c1a384c09dff3bfc7aa50af87fa123c3d58436a15b14e40dd8558a1470cec2ab40d181a2010a383c1b91d7d0b3e39487270e021b14223804484d70b3c13580f70dbe1c1a84fc3550605427629f83590ea53d2e3a087011e96107a84ac1d5202541ae23583f31e4d415e20480ac9f1311ac1f98f889dbb07940dd8edca083070481cc1e510c23bca196c019065a00c281bcefb1e5240526d3cfb51b4e2c4a27cc37d080a0d4a011c02309f20c7a816c38b085101ce039808aa0570ccc7a64c838a7206fc641501185ee1a92214c42f085210d46f9500b8a7e41ca215c3bb08553a261fb80bf08f20e4439486bb0e821c0401d854f211124be033914e886314fc24e89610949109621884248e1f096c2fe42dd85ba428a2e8c5d1206d0ade15b870e8ba7174c7444251810224ba053c3a704a101ae1d580a700d540267088db10ad1401e31390de9fd3) (q (ReplayFast.packedGroup 6 0x1447548adb06ba22ac3828b709157014402b8adb206621d639386c51dda2cea1a8c7b3115601b443a8a230a7e416c3938713207a137c7a880110e262b3c3df835090eb0d9c1c688af146e05cc5158f2510ea2882457c38d20b61c9c3628011165e05cc5678eed164522ae4558c2500222982455c1d506ce01b426684631efe159428bc0b5076a145a43dc01118491ece036875900ae014456b864116c60b2669887270d8a0b223acca5d00223082320c53f0eb22b5c3208edf0e4e2d748a2894709162d923accf5109be1ecc245847716ca41b45ae470585163cac5b38eb316111a6e39383988c833b7c7f8838716b9145e30e8c8686a33fc41c38b2a84d3382c28b406d80da3022125c1970ad5024e32b869680db01b41b389e1005624b402888ab032e243c6088ba11d622df4457835b1c620d442d29015206e3c6439480930382026477b80cb17d6112c4dd8c0f016a3bc40348ec48127405439787490e521aec2d2821109ca40dc78c806f0bca0efc7b182d101ce15bc0f389f1121220fc37b86fb0f120e1c1fe87110be61c1436f845d08ca330486380f708ce195c332866701261d6434b869b04f209a4125887a86a32784036892d1156243c0288c1117423ac45be88af06b60d9c65e878919a60e1c1fe835111323ec42338cdf1f5242bc22b86810d7219044a28c49016a06f401d43519d6222bc3c48cd307fa0e1c39386c50e263ea46cc9059091e137c66f85a91a1a0d446e048af8ade0d9c45785a5202a40dc7b18f1904221ca403784e50f36303458a82d106ce079c37d87891d123cca457c38d199e1e248198cd30fab1c9c1c386c50e263bec44e80e7077e3a6c1a688af0fa934360f083870b1d2e866868c108ad70d6c0e78e6f09b20ee4797856b0c62224a58ac1c11dee1fe420b80ca956b072c886490f832e01441b38b1b159a243c7588b1d1626169480a90370a723d8c78c87290e5e039c38081e1077e1d241f8844b16320e1c22e846508ce195c32f8b210be21a5c34d862305c643ec58a4a8780263092319c1d30c663d7a487c051163e2c6c4288acc80db01b4496833300a222ac26a8f4d1f5e0cfc1a18b7d1fe21c9c8198c0c91572a1c55a424fa0660e1c12748a9802632c20bbc65f094a3ea2036cdd9066601b41c688ab13c2344c0bb890f1e9a22a460a9041180922a61b38bad17422e942cd81c112662e8c0e588a8921f05dc6f4890e9bbb437460a490f921e2e7a0bbc3331d520e3466e8bab1bba3d3465e8ccf137a05da6eecea91bb937de8208cb69bd3004c6598de5a08232a26eeccbd1f6a2182689cdd91d5201b41c688ab13c22c7c5668d1316393766036838d11562784032452f8bd6179c2974dc1982621cc42a8c0e9b570ed47bf4da58a7242846f489f89ae7197c24e4d1387ea2c4a686cc1510a22df2665c6c51e852ad64f08ae482db079429d816c950f004c6014a7f836e38f24fcc5a51ae527ce3778713035e3f5c82c49e98b4a24ca4f2c3bb09a23d924f1c4d10449278602b892c87eb3bb4794902484d714e41b383910e521c9c3788ef708821b1438981b307ea3bec44e806f04d5271625b8fb2937b1b143939032936b0ed44a9c4791bfa40ca4a3c53f0d0124ce7158c82925b01b4528492b8de64412494ce3106b60e2c01a8307060a1324816842b1c5901b6008806c924b1904857491f838e071458a490f80262b32484c789197123562d386231fd61daa370c3fd0e22123c72a85ab81ce0efc0228dbf062113ae2f590ea898314fc1c58f51103e13ac260447b8cbe23ca12cc1b710c105de66e81731dda2eaa036c00f15ca05dc036847b0b4a3042036cc03009e05dc6048027071a11ec3b587290f3630442d582591fc23c1425b86e100da14e42ac81bf180d1b865d088d5174516ae604847b042205dc0278c1109c20d9c3b587270e260c44394879b0bc6243c753903705a201bc48484b700da14e477b8c8320d6155c1d283f507ee18945f580f701a21b844f985aa80db27c4036490998121dac394879b06be0d9c013838d112a301477b8c8307ee242478f490f8f362e8477b8c8307ee24245d14259981205dc027825908f630441b3876b0e4e1c4c18883bf0e520e345d28cb7206e14e477b80e707e2112c66583870da222be760846488f7300c12c8eb1182509660bb8c0904b211ec45785a50b363362457cc0902ee300c027825908f60d9c3b587290f3630447ab89f9175a22bc25b806d0a72243c2ac8cd1037e3f84664406d9d4e40dc168821109ca3d5c3b5872b0d6a1cbc35785e3107e079c0c286f9005201b428f490f8f36320c77b8cc907ee24260688bea915f05dc013838d1e0911ee66b8f5719b909660bb88af180505de0bb81f1801e2b920bbcc0906ce009c015803306be11ec60181cd009e066426a8f53140202247458f651c16048c7fb89091e7208240f08c130b3630540f88b7d126e1b2436287170e4e40f4188839109be0efc233852b04b2174c746817701a21aa4041865f0221242610481e11ec62df2479c6c50e2624dc7eb903c88f730240ea8f2d099a42547bf804f0d4e390405a83b50a8211ec0cc88cb105e174c0a38e1688f732a46568b9f19663bb423c810b8d9e11ea00dc10b0035226e0e788cb1be206640f9889a91cf0ffc1dc8f9e91ab14e40df855891870ff479e48bf8192) (ReplayFast.packedGroup 6 0x2dea110cc6b07ea30ca0edc015056a076c036829304422d7c5b88adb10ea416a149cb7516c22b741b7905a8443005415a81db06ce01b4149822115923c240cf81cf1be2232c801818f0292140c2958e8d0d423c941048ccb0e4d08860368b6305922b5a0edc06d0442076c3e38c7483b70d9c0ed8f250e4e1b1432d8c7a844308846ae87c79ce6015c1c68334844331a40edc4d503b63abc6f888cb033220bc3eb8221028e44f232dc92d171d16462b286371d410ad602782b489830e340b98f928573189c851891a802b0d9c036802b002a020c15c848709820e4439487270f361b142c88c25133e00441ad8a3300a22b6c14589411df62d9c58480e707fa0e1c7d480371b021c44215853516762dcc18581bb0b4e381a2c8c06d002a020c15c84c10cb6164456487b585162bca2c8c06d090e0d9c1c887270d8a0ff41c3835b1e120ccc7d783050b2225cc88e8dd08b230ee426884c3070e00ac4d785c11bde1f1c3328591085a07ec3e687c90aaa1ed2121c243047e043c6e8465b81062b9c02880111445130657a802b0982196a3dfc28b1655196e1c6865b00222bdc7548a228cb72cb475480648983130457b455f946a288401a88728a1b0fd457444f183762b4215cc2b9010601b482787270d8a2be425fceed15d10ae60418ac901060ad61c6817315f105ae245847716d9020e00a806d010605ac15c84bf0516004415a44bf8516308a15cc05705720d46008890e857305ac036848706ce0e4439387130f7e308a0b5c363006601b401583fd070e12fc0b582b901b6004482787270d8a1c4c7d489411df6227424780e7077e374423289b308561df484684f106a22fea278c38d1e3e29e40e286230abd0ae61b180331eb614d406d8c1b06ce1b8460c8c2b037e23520b5c03310e600ac0b582b906a231d20b5c01102d512fe01587b30022013c51d8b8d06a30ccc0d2912513650ae6019887314c505ae019844302d50ad602b8a5e81371b5404d42ab8a7e39da0b5cc2710e6308a041c16b056a020c1558edd0022015c52a408380ae0ad415c8011071a020a19ec4870e950ae615a838d115d0ad66148011021103c6078904e85570fd460c416b82d6309c02b801114c505ae00a816b00ae3cb4530416b80223cb4612410980ae2992078cf291281020e0b98a3a802b01b41c68351067a020c25f82b513e62bfc00a849d002212044de828b203628c44cd8997167203c40dd8b67034a0ccc43e88a702d6081447740159e561f54204838715fe26f40f08ba10cbe258429a8015167606ec4f04015937a07841c38409174225841a1865f008200ac59781a50666449432d84f10b1a077c0ba8faf060a0bdc00a8deb1c52242435283ab02120ae4155850c97430e342528fe5206526f64de8d9889e30694104858d05f60bc42788175002a0912597c01106ce28ac0dd85390cf6278432f8a388fab0e3414590330faa2c1a58ac33b1c252bfe795838d15fe0a2c8198b2b15731c9c512c38708121b143898fa91b32416425281e109be35c24f9c083097e0d4419e8a2513e528a60e28627018e213a512caf91dba2ba24f9cb2f07ea2c8a33dc5a70c423fac7ea42b581060d4419e806d071a0ad4145904f16ba1c9c1c386c50e26250477d889d160a039c1df840902ef05dc23242b586a20cf459484bf056a020a25fc08306a20cf40368b6116de2cb40088a35066612fc14590331e56406c5b487271616039c1c384091fe20d0c7d78909060912fe5b08b7520660dbe39386c51dda2cf2041c351067a2b240288351067a020c5108011159d020e03689f301060d4419e8367157207cc25f8a291e4a1ca439386f10e760dbc33d8a2486df1d0405d83f71e260dbc70985351462258451c467b8cf628c41f990c28cf70e2c08384090cf628aa25fc1f306ce416c39487270e2640f418884df077e38942c685351e2600441c68aff08822cac32f84be95730e340b98a371527004459749f386a20cf456b89f300a228ba4f9c0111651020e1a8833d13e62b72033c067010527ce596801100a228d2381c539037e1c0a4f8c62709023f5439487410f3638e24f3c7290e4e1bc4362856d1df6099487c49bb80a22dfa496ceed18712426261802b071a36041c385471ba2221c761478180a22eda19ec05700da1d6424089091376294c3c089f301a20cf476e8fbb0e521e6c4968a92867b0344036848106ce0cf40e28627018e226464387458e520ed44f3884e8e07189c1af8f45060e0ed425b87450db10cf62408aa3152606ec29c833d0e0631344f88c4493e73cac4f98a771dba29a24f9cf2b14d23cac24081bb0a720cf43818a7914e227c632f89e1a06627cc393470386ce0fcc381911a8f0301b4529878113c22b0c0688c4904b22a723c0c0410f0127860688c4905162ae454e81b706be0e342048d81070e14d4819872702ee27ca4ddc48120b63cac39487410f36004461389bb0b3614dc1fa8c8901a2306c31386d91d32155a4ddc01120b61c9c80d80e71dbe3cac1c689bb1852308c204838702ee23ca4ddc3670e260c441df838d191e322c1c388f31e6e3fc2484c909121d24b60e290069237189c6eb490f809e28ea484c0110f6522be0b98b7e91570ed436c47b3809e2dfa0d9c20d036516ae32f8681069a39542d584608e0b0e1c48d8dce86a301b43d9835100ae))) (q (ReplayFast.packedGroup 6 0x1b424083910e4e1c4c362850504260e3488d8045113a1e3407383bf22d20d7c4c1803313b631ec638840902460e1c2328f050efa38d403480b28443015c1af808300720e34186805b00da05f480a802f0e521c9c4c187410f361b143898221009e3d4c78f8b83016a3d1488d878d076a31147778c4d08f6312a149c3f308d63f247de408381060a4c02b835085df01445c7429381061eca084c039061a016c00b40838106042400882ee84e33acc63241099842020e0418039061a016c00b806d00ce0d9c80d8f251dbe3d5c3938713113a09c40088109061a00e400b80e7077e09c4008838d06be0a4c02b8eb314bd0a4e1498c7084e33d5c1af8c29184e3acc611408380720c3402d80170b4a3c641df90150e521e6c036903701ce3d5c76f8067071a020c20a827119fd105625e90ad186509c61498cfa8107019c06890150e521e6c3a083670442120460d8ea51859019e0418067082903c6718878509aa3f4c185406784e2020c2c2830d01e23f8402d806d1dbe019c7ab844f17fd019e18680f10b0a020c2c6806717f51636138830d01e2161402d806d1dbe3f84041844f86ce2fe45f88bef0dc214e40df88d5180110560278b7a84e3020c5fe80f1061a16141c685dc81e303c404182a481e3015c52780838b0a113c2c68415010603c47f08363009e2e0c7a980b5004e0d9c1c6830d170214e40df8e6304ce23541fc8b93171609c428285a50d43256478a4271809e07347f0802702320c345c680670e22022413880870fdd020e08c8039061a020c80a80110e4e1b144a087b2882b03c420a465b8a7206ec4fc40f181e21632227c65b089e16342c28f8b0d42013c5c746a186ce250436386c90d8a1b5438b872700221e340928c2718f631f47f086e1189230e404f8c708cb7015c227858d042616141c6830d0bba013c32d8b7f002228ea32dc30d071a17740ea80570a0a0d8c4a086c90d8a1c5c393878d024a196c31e85b3066a15a44ef8f2f1e89196e53380111855113e2c681190b0a00e41c6830d002a113c2eec0571e5a389a2c6c30d00b601b2227c5851fc23124015830d00da0d8c0198bfd18ea276c03384d50616121c22789af18e1161602b8039061a016c00b806d005e161480a87270d8a013c5c4894117ed161601c830d00b6005c017838d0b0a1414186916918d11616017875882bf3d5c635402f80720d9c186815f00b601b400b80571e4a1ca4027858517fa2fbc29c8ef708820fc42d283671e4a1c9c38986c50e521e6c282838d061a2dec5fc8f570622406c01783bf01ce0e1c232865f1e0a300425b90ec8b0b016c0278367061a01b4792872902be0fdc7958b8f1dee2e02298c6fd1485057e01c8367061a015c0af805b009e01b400b8f250e4e1b147ab85311d6200ba298ca4f054b00445f6415f83aa0d941b3830d07ee016c231806d016a12041528f2481af035c0af4517890201b2269c5dd1ec912fe0088c22882b015c48743db9376294a177c05714b90b6e3c48a5e844312042d282c883b71e6c29c84151ded05ee77c902e82470e1c1ed40ab880e0d4a033cfe109aa07340cc8a0102c6051c2e981491c2d00be5c8894117fd005e0be806d044200540ed812315ea122c819848b0e4e1b1477d80e71b32078488d87130996067c3c2802b113a41641df84df0b1a17a43ea80ab09a60b6c0e590fb221a0bbc17985ff002e14c40bd802f00ce091216dc77d01ca3dc457940ab833e14ac888877d01ca174c48e80aa802f17a400180170cce0b6c86d8b0689170144564417d802a076c091817d071a0fd6020806485270e1c2048ec282fb00540ed812315ea01b411083671e4a00540ed81231592005403681db044205f439387130e521d04240838d0526137c81e429383e6066426a8e250a5614b41a19111061622ac78f417d802a076c0918ac90e561cdc393871300da0884240801503b6048c0cc889b146a40f426f8e2509aa0d0c295830b0bde05f2110c01503b6048c578417d810e42f2091c05702fa01b4110829300560fd4091806d1e5612041c6848b066a1c0a245cbfb01a2311a091c1cd00660d9c09143f5986e0734149817d00660d9c036802b024706641af84d51eca280479c80910246224c792820907521c9c2c288f2852705f4110806d009e2e340e68463016a013c240836709aa3d941da8f25190e1ca4313874117061074149417d80da0dbc63381cd09aa06645008123041207840be436f809e2e22110c06d06de0884245836707ea31d2245c06d06de08841b384d51e4a1c9c3628d9903c207340cc8a0102460822110c2211aba0d9476f8d551d66251c6508d6101d6122c7c143f58a7e3abc26c8e6f0a2e1d3a1b7c04f171a3ee45c742219f7231a20edc01500da0ad40ed822115920dbc57c84811f761c9c36284be86df2d8c1fa8b36844301b4110835f06de319c2408f2b18ee166c7dd87290e4e1d043cd86c51dda325c4c182c91a150dbe1af836717c62f542cd85f509023f545ce872913061d043cd8bcb05930ae474c86d884430d9c036838d06be13544e88dd506160ed4164822109023cac79287290e4e1d0436286d91b3207841b783f5039a06647a98f1f016a03448868eef19310dbe5ff80d118950b2626a835f06160ed46ea89d106ce01b41c68b8909023c9439487410db2107478f829381a2) (q (ReplayFast.packedGroup 6 0x3c4c07b86dd0eae2bec2d386210d2e129c2ab41e7966e26145a081e708f2169c310824d0df1122e2d38afa888f1e2422242eb85d6226439386c50e263bec225889c888b0c343e3806c85d7111c22282ea890b00bc8198b5c849b1a5c34c824d0451113e758806688930474211c067005e3ac457b42ab86c20aaa200c11d061a01b401787270d8a1c4c77d889d01ce0efc7118af28787199470a438988d643a2060c3f7018104760178af9023a0294227824f805e14343704221819a09bc0574181877239ba0b6c24b1c4d047608e8067099e0c341ae81cf1196066472d81470a82140c2958e8d1f2a174a08ec30d00da019c1c6805f22d102ae2a180aa81ff188434b86990a12047458a855680cf005407f8220802b004407f802f06ce06040b6847907221c9c00a853f00ce1e242724015802a05b41b3847907221c9c389878d005e03fc57c4067891603fc033416d830203fc00a8505005e0e34186824f145e0cd41c4816d146e0f0c5188873128e28e486385f10f950f0e3c4838882db03fc00a802f09c6167c0b68a2a8713093c186838d002a141419a80ff005e0604517836112aa152c1098a21071234a42af840107fe28c41e6846f0786242c2118ee306050e2601a824f061a0e3400a8505066a03fc0178181145e28dc271859f116228c41c483fd1d26150427d8920849f0604245844901fe0054017824f16c612142d48b65128e1e245ae44858a7e03fc017885516ba251c1c38b651fe2121434d444986c203fc00a802f061a12ec29f90730a3e16a402f806d090e14f44398eb3128e0e1c5878c4d1682385407582670efa19943de84490f5914f6186805f00da0a2c07f86fc8a3f12ec29f830d01fe00bc42a805f00da121c1cc872709cb3fc41c38af2897703fc00a802f0976167c57c44bb81fe0054017830d00be01b424383990e4e1c4c3c68af8891700bc07f848a89730e1c232834d0b290f6e24a87c884d728dc0288ade83030604135430f8e22230c07383bf05d7281477d426b805e03fc57b424f9eae00520c0c0151eae00542d284bd202a1ca43cd90ad0e5e1abc0c087270e2603fc017824f1e3241642f284e5130a20fa127c0150b4a12f480a87290f3642b407f802f145600542d284bd202a1ca43cd90ad01fe00bc0288ad0830306042f9851e81ff003c07f41ab836a00ea07fc4b903560c3c29f82eb049e03fa0d5c2eb01fe0d9c81987290e4e1aec3628d9907b609ac05f8f13035600ea135c3db01fe0bac81987290d761c9c25c830f0822004c1c6826b02323f8c0bb81c108123232135c3db01fe0054175847900260d9c61381c113d209aa1edc01505d603fc81987270e26416427284e10d8a366477d82d10e521d0423c885106ce079c37b86fb0dbe0f6c7448f132112180c29e43db85d603fc81987270d8a366477d82d10e26227403787290e821aec23c84b907b60c3c208801306ce0e3407b8119018a3f8c0bb83f108121c0420f854f191905de389889d077e1b1477d80e7070e05da25cc60107b71e24175430f802a12ec175c01307b503fe009836701fe0c3c25c85e30a7e0bac67d8387128e3fc48968d0085d712e42f1853f01fe1a8c009801506ce0d84839861f070e251c75982eb1fe206f435c872700763ec405e8c908c3f0c3c300c0131845178e07f8015097721443e644b98d460c3c00a8013041a309a1b7c61f0e110c3e3c480ff802600541b3830d0bba1a844f5860107fa0834187836101fe1f54694853f1d6641cc5cb8bb1037a02f406585a906de2eea106c3670b4a40540e085390e521c9c380879b0de2026438987f90ab215b418983110c0a12ec25c820d0bc644a2187c781151d03fe009801506ce0e342718f590e4e1c4c18783bf115e03fc5bf46a180261a823eaca9100a22ee23e6c01318511a8e0098c1889570d7431e849921061a8c7988568802b12ac00880148f930e1c4ff47c7805e014c56447b3885a0c2a3acc59b0b422dda3a7c44b212112ae25582208dfb00bc5794015895600bc511830d0956017c00a46e1805e2b22255c00f002630942c284ab090e0d9c1c887270d8a1ca435d801307b61e2477d894101ce294c3f98119005630943708c21223e3f8a370c33306b61dcc18289bf18462fb460d83b901aa38a41378f708d432a240288bae8c032ed40288a8c8bbb2ecc0288a8a8957004c00784aa8b1b02fc1fb89528b0b105452944ab861a01b402f8a5288f704cc042887e88bf017c036445597ca16845f1444f805e2bda20acea9184d0fee0178af8874b177c1de436f8c7a42ba1a8c3671ef6291a138c5a722a509760178af4844300bc573417d8a7e25820afce4712c1045e25b8308821312dc3b24067944600be0178109039a3f7c0334109805e036c186805b00da00e41b18033071a0054282806708063f7c01f80570406013c78288d9066a3d141dd8e4b095612a41a988810c0208b4139908d022e1154243891081e30e2c49480f1066902ce21682348107156430283a507f501f64e0849101fa3dc403e845e805f020c2c2802f061a042402d806d18d20d941b78edf04e2057a041c0570b0a0344017830d00b600e400b85a50a0a0e346218c330a7206fc350402f80ae08840418039061a016c0be802f06ce0c3402d806d09020e443938713009e02cc5c78eb104b902ce1b3830d00b6) (ReplayFast.packedGroup 6 0x19c0e5807d10b2065c07b801706ce0c34041902b066613547d783090432382c745818f200a0cfc1a083b521a200c46c780bd186627ec61a8115221a30f41388dfb1ddd045629782dd0a5a141c23240bd82e6020e03381cb00a2065c07b801706ce2e040e0803b0d821aec37987291de609c4893407d861a005c0b88083022a05b40368db3024a02d46238789017a31bc03e8bfa82db030c6234115824a020c0b8885900ce03dc00b830d0b4a214478c83bf022a117a026c28f009904560618fdb022a3b7c89589c71c6205bc622412580a22e3400b805102e2020c07b8b83019205b45c04083861a117c041824d02e221640338197002e00bc08c80b70b7e2fec4eb81770249020e126817101ee005c1b3830d0b4a405478c82110e521794270879b0de2017c03680c5016e3b4410681c10a7206cc3fc80831ded09360288b8d00ce072c0b880b500a2065c07b801706ce169480a87290f3609340e08539013215645bd84b71d163bc2126c051170107de79f87f282e3017c186806d03ee05c412680f70a96005c44f8f0a849b03dc2a5801706ce169444b80ca82e30c3403681f701ee005c0b881f7186e03dc00b83670b4a032c0e0820d81ee405439787490e521e6c3a085a50422137c7b181e11e320efc81b80eb01ce1c9c768885110b2019c0cb8c3b186a2fbc4e184b908120e1c7d48d71024a195c2338c3d01fe30ca0fbc051171a014407b801706ce169486c80ca82e7005c07b817183823c2a0b6c01713d608320aac0b5002e0d9c186806d104e03147788c328293135413440f780ce052400b830d02aa40ac12681550666019c26a8309076a40ac0a480f7061a0bbc6348c391dda017c3678f2100d90556028814901ee2e3c4288c7482930c3403380f70ade0524028815504260e340b689ab10a2275a0b1cb8900be0314036415581ee15bc033830d1eae01440a48c67171a1e2c61b4149839e01440cb84cf119637c40b1818f0bb21f5c0a482090a0607dc295822d0ba63e542ff40f782e231ec186845f042605c41278067002e01440b9835b1c6202d40cb8119141a2e3c8a589db01ee100c762812500d20552127c30d002e05c40b9824da29a117a0b9c17118f60c3422f817300ce05c40288197002e2e3c61c824f209e0934624424f8426019c1b389db209e394c07380eb024a2ff20b9c30d02e6117a126c1bd1fe905ce0288171171e3b7c08c817106ce0e346348c7104aa3c9455c8bfc82e3019c0e781971d620c3475481711d9213646db824718ed03de3c48c7081e33fd41c8406f818a030c6974017805e0e34037811901e2010403280f1005e03dc286801700ce00bc0b98e7d15ed05ce07b8f5704b903c6078802f02e609341278ade849b03c40378119056905ce0178ac900ce03c400b806f023200ac017838d061a05cc02889a316ea389c0cc856a83b319240ec411d837e2b4207bc3fb01e301bc01780f101ee04720f3c28b16cd03de21180f1002e019c718806f023200ac017830d07fa03dc3c284d511420ee422b848b070e0d9c1c98f630e4e078436287131df6227482c80e7077e137c6e88e05097103de07b802f133e108c078801700ce38c4037811900560d9c1878b7304e21c9c36287131282227458483bf02dd05de07386fe81ef01bc01780f101ee0472092c40306b6072c06a91130caa02bc264800b00d209bc6c340f7802e019c71880f1089e10440378119005600bc1b3844307fa0c3c1c380f7024a405481b8f631e321f3c10887290e5e039c07581e1077e179423384df09c21d246e884b90cae05bc4be8b0f160217c41e08ef70d2e18141b7871e82df0ff41ad816e824b005c078830f07fa0d6c0338e31089e01bc08c802b005e26845bb81250e4e1b143898941113a2c2c1df816f806e3b144d78f9e823b3b7c57940f18dc200bc03781190056005c0288067071a0c344bd8093806a0d6c078401781260c340378119002e00bc7ab8af88127024c186806f0232005c017838d023a3b7c0b78b6116ba405481b872701d62894582416f80de024c0178edf15e601bc08c809306ce3c94393871320b2137c44e83bf0d8a36640f08f2b005e04741c683871ae205dc25284090da22c2c29c8b00823b0474037802f0c81047603783671e4a1c9c0498edf0a7e00bc2724093805e2b240178af1061a01bc08c80170a0a019c0178367071a120479287290e4e1cac38986b50e6e05bc0138f5706260cd40498e73010e2dd401485a50a1614441f781db167d024e037830d0232005c1b38f250e4e1c4c18883bf06261cbc3a48729005e137c7a881f30716120457b811d0b4a35c4049416f805e458a08ecaf315ee0fcc27340f78b4a16a45bb40938f361d0457b8ae915f63bdc29c90ef0c420fc45718557020e1424049846480df00bc08e8449088a01bc07b876b0b4e05bc1878afa82df111c37e40f780de1114223840080df11142238449023a00bc1b3806f0ed60e4424285a708ce03dc8198b6481ef0e1c2d5406f888a111c224811d0ade0c34036802f0e5e1c9c3a486c50e26366477d889d20b207840b780e705a201bc1df85e509be2bcc1ed84b90cae079c5788727023a0e1c1b38449088a1c4c44e83bf0a721b44233905909be1b146cc81e11df6039c25c8657061a01b41ed806f05a205bc39787490e521e6c223856f005e))))) (q (q (q (ReplayFast.packedGroup 6 0x237a08dc8c90506233a01ec03d11b609f447640f78bae367a07ac695129a24e433f88f480ef1ea43d283df0f1d00b60168077051a234414288e281df240c483882508e61a1c48240e191a6229c14f8916805b0b8c1488076800f3ac4016800714b6001c0088c1e800f05b40778c1d01c2402c016816d01ee0384077803310e60d9402d804f000e07547af811100222a945368a4501ea082a04fc8a51262027a077c0f70a96084c070803306ca3ab41c188730a7e07547af881f0b663a0427a8a1e81c305b40778c1d034203bc07b80e100660d9475683f103ba016c7af861d106602d408d8c2081c303bc0b680e11839084630c827281c3084407b84630706058c1b2854b042614fc02d881f017a0382108c1d501ed046e6018f8716fd03be2a5821301de046c07b81dd06ca14fc019838706a610146c2881f0765046e016816d0022296407b80ef0a96084c01983651d5a0e0c4d481dd0a7e18cc7af881f143e191427a8e850b820ea408d83171e8903be077801102da00b452c420b94da2a7c54a81b71b36255a0d6c1ad205d068602780f6824b29cc7958a8282370e0c10840ef81ee00b400883830a7e207c0ea820b00660d94756854b04260e0c29f881f03aa420c30685670baa193c0d0840f075a3c6c1d49095016a187402783f100b63d1409283170b1e162c0f0865701de0db449b86c70d961d043a6811b14de2ac46a880f508a1046e0d1841e81df291c51e8a49147e068c077811a84170d942b3854b042602f20d1c48115010576339849a81ef00b407b8a5301ee43f208dc3691b7a0e42071c25f01c503de0098011005a288a071c1d31f2d00b60288057005a402c126802d01c60a9c00c805f065203dc3c380dd045618a40ae40f7823600b2071c02d2016093401682a706c2006402f901d06520ee43c380dd03460572016c05704de03dc1268f6d070614fc0168c25142e28646a48b5904e20d7480e825d18820ed464e81c307ee0552016c20b005a2164138402d849a0d7480e83291eda017c58180e302ba3f9c016851882bb03dc620824d07060ca483380190f0e0d7482284c7203a3b3c0ae8203040e21647af82870c1e221a105c53f049a0e0c105424f8d7e1d0c37386b90e7603140798377049e397a105c03700320d746ad820b1d2509be07b805f181503de02b80f68417411419490671dc9046e105824c81ef093407b811b0a96084c105c05f07060a9c1fe824306c2407482283bb0772131c2e086310cca3d7c0fd8f068237017c12680f7054e0444137820b056a0d8400c901d06520d3c1dc87871fba068c3d8811b0f310ad6153834f1fba0ca406e87a084df017c601801300be2b9207bc0f70417152c109827081ef03dc126805f04de152c1098487041509a636b903284170e0c00c853f06ba4074822832913aa131c3c390671606038c443820b0f4e1294218862b03f63d7a07bc54b042609c4126826f0a96084c1c1805f0a7e03dc15a89f706ba4114194825d1dfe2bf413442b580be093407b854b04260e0c29f82b513de32ac12e80c906ba411419480e30f423bfa15ac01301ef152c10983830a7e26041ae90450652097407b8efe84df152c109826f04e309341c1801906ba40748228329098e1e1c8338633110d09be2a58213049a0e0c02f853f04de2c0c4c6825c84df093402f838300320ca46d6878702ea0c64194854b04260e0c29f881f04ba09a607187a084bb0d7405e9044841f083c5938ced037a338a127c3d508d909360b681d980ae0762107c20f22a90846092840f075a3c6a107c1b903863422106c46b07e637f47de40a181421ca20eccaed0367004c60e41ad8e521d041c441a18a7e0e1c2e18352831f417c842415d8342057474f8f7e82f719fc4374177802616120b9c361044a177c321843e82db05b4758801702e3004c60f416d82da005c02b8aee82db3ac400b8c1f0022296a0b1c35d1b0905560628e58824b103c25983b100190456446835281ef038c28940bd806e3b941a9409388fa021c407407d847613fc3e8402f8b4a27d200bc017001e00ba033c5a50b3631da017c06700fa024c00b802f012f29548208a6480cf0c341c68067005e03dc05e87270d8a024c03e802f14ca3bb452a407d80fa025c3b585a7022a024c0178a67061e0b6a04bc0930e4e1c4c44e83bf0e521aec03381151c6201f40208017041e00bc1b3895f14aa025c77b8a4f05d605bc52f4115817a1ca435d807d012600bc00b836714ba295405081c10a72293c01d817b016a279c52f407d80ce3ac403e40bd812600bc8198a5c812700bc51d809300a61302049c02f1476019c05e802f061a256c1c6895f012502f605e8115005e0d4208ac0bd061a014c698806c817b00bc51d802f14ba1ca435d80bd005e005c186805300da1de47f140f794c602fe718895b09b2389c0c081cf033225d472040bd805e02f453140a18daa1aec05f83f71e2600ec0d680a0817b019c0178eb114760294532408389b2076203eca63005f01f40338197002e00bc1868083017a40ac0a4805f026a06d4785806c817b0c3402f806d00ce020c03e902b00a203dc00b8367171207dc5c1408380fa019c0cb80f7002e072c04180b5017a40ac26a8faf1d16017c1a08827015a055407386c71df502f6041806700fa014400b830d2056058a041c30d08be) (q (ReplayFast.packedGroup 6 0x19cc07780f50cae093412d820b031d04e600385a10b5231da066c4d70ac500f607184750a96084c1ae8673000e033432c85a1007a133410a893d02721ecc0ae4139800e19cc10a84cd06ba37c411a8565069a126c1008235069a25442668ea906ba179c7f98f2f11ba405c09e830312020a5478f403d819a19640718475007903be339893d0e4636c40b3403d8b4219cc0038139007a36c40a0883502ba190c21685fb126a0f944a7403d800e168409c805f06ba19cc0bd819d01de172c30a8e110e4619a4804823b045a158c2d68613036a073c73681a7043e014c09d803d087e0c044408d0b10c22f2a0ced0270ea604ec678417b800e057409c40ef828603ba09cc673048e067410540f58ce605ea066c05b0ce6001c00b80cd0a0a085409c81cf01ea0a5c0ae87cd085a405c5a9429780b611d413c40f5819a141409c80070ce6085407a84750a96084c13882a702b909c61028270819b03340e7805b000e1f3457c420b8ce608140bdc27102cf0e9410540cd81ea016c07184750a96084c1ae8673000e402409c82b10576190c0b382b7086617ec0a180cd02f60b645a482970be223f216cc05f0286033416c81c318510b66551801119e50ade02d82b68577001c23a80e300b603d41ae867320120ac40a3849b056f0ab445942b18aca136415688b3028622ea156c3511a1e2d22153c4cd06ba08d41a682ad040303bc10082a702790ab61a6835d0bce3cbc09d843e855306b413cc279031b005c80682a916a60c9c0c642a99d520a8e0078a6481eb16a409c800701e908567088db1046903d62d480f5039e085213cc205015d085602d8af903eb3aa40078013152106b610281f5118e23e209cc017000e04e40ae8215099a1594216827882730d7433980072012038c2a58213035a085472084cd054602bc09c8207128a0a9e79c8f2e8547005c2a582130bce3cbc13cd01718ad085600380f4835b005c02d867301ea390426685430aca395c3278147202e1734107822681eb016c5b8805f001e2afa071c4750ce6001c0e982a701c603d432c84a3048d03d607182a706ba19cc00381d3201211d407a84a3042903d600b80e3054e0d74339800703a6402423a84a101ea390429a86b31a7a0c9c48940f588ea074c459867301ea0bcc0ff8207118a22240c7824d05620a8c46b8ec911d2053c0d48cea831f1c3c6da84d70ac903d623a893d0ce623d413880f50cf219141c48da30ee217f444488d704c2053c4148cb319fe049e0938292819b19cc066827881c711d40c78007035a0d7433981d32012126c0e984cd01c615920c7c007035a0d7433981d3201211d40c7849b01c70bd433980e301e90a9e2d485a1000e005c63b87dd18ad038e02987972276038a147c3791db508560e9864921060d843398437049a085413842478ce6091c49e82e31b620b7c10585cf04110a368408a1285072b4c71e8b3284f3402445e4247927a1c8c47a421795d6096457441ad8ce6192483980d903a60bd48428e111d1a03ba0cecdb11279063e1ae81d305ea1594804856909ae03bc2a185fd0ee208b40c7408d80b602320acc1590519051e7378ffb0c16395a066c8b90cfe228a057c69501ea02bc3498685129d02be07a8695120219f447e40ad819a02ba046c36f000e023446581470fae073c2678649033217640564147811a133c0cc836f039e001c1ae8e6f0db6051c0ce8a1d1c2d063648988ef0d062462046c36f011a059e32481cf09b239bc1dc805f1cd2204471380f98466418c0b640ad841244ec82a408d839e001c1b78db11cde0e247fd860b1cae0bd402f83b1051e001c1b78db11cde0e2424d84d9039e3fec30585411cae0bd402f83b104320ed47348f470c3a005c123818d042e0f3404680ad20f2167c0d68d6a815b395c00b85d70c3a02b415b80f91556003c5aa40f9878211a41418866815b0aec7b780b5054e3ba4191408d84320bd415682a91ede059c00580f9015a0514046827881f3063416c905d04f20c8c07c8a1522910f366b781ad1ac9091e0e78007048e31e2147c28f16b5091e1048f73048d0f0607c83c1055202c4057800301f605b412243c19ede0aec0b690be876311a424d80f482f721b40bd885a827b10dc09e843e851f003c557403d807a0a3a1d6c31d1f8e0c62108c2111b2a00dc1a9436f839e0dba1d2c5cb0cd208b42d685fc8713409c737436f89b215921b2d08121a508ae85d822a868f0d1c50f424b93ba092a1a8c27b0efd01be037907a83eb1a340fa40f78bd203da0a4c19f02910d062f68886862f06ec6d24313a13a001a175c4051d9507762a381dc802b053400a42cf86ee0b3a0adc4a902b50b761b585f4800b0c9c00242db865217120cece8d0f2e06740b442d7990e01b2168cc451f1231020b2c00902c90ad62d785b70c9d0a9e69d8d41052634fa14fc3a512390a3e47f885b051e238203ac075053e27f4478429f9232245c33a891485230f341ec416b82d62c642388b20851b22b43fa424d9272093449d4285877e1d42141cc6d180109c649e893b0cf223d20c7c2f5031d09be3d487a307ca1e3a12fc6ad1ae61a92126c675127908ae3be82d71b29082e344820b127e1a4447c420b8d1a1a2c34388f683eb19dc34588fa83bb101c85a41a1820a07d20b6c5ed20e9046e08d889111d5046e08d82950512) (ReplayFast.packedGroup 6 0x9f60078af6833307047be415f86d211ac826408181020b9c0af8fa483271b6c1a184c509aa0664193852f20920cfc0e58a011c16024418e85df1c1d040624a8381064e10247bb810108c20f2c1e481930cba38a4299827d0a590be60088c2884530044613418f874a063a0afc00f0102057c0d4822905b1063e1c1832720ce063a16cc01115cd08a600b836d04520d4417c82d916990be600b835106da04745b382d9a0660fcc17c422995d2169429c86b315e5088616c902e82bf0e34003808115ee08a4040895b02be088443d8389074b0e1c193818709de419c1e583c910be162c3e88665032638a42964389802e0d860088b268443057c11043519676047459a4221802e2bd408e8aec815b03f4204903b1ba208840348e350159057e4ad801102be2b9a17ccefd0e4d057e75381e106da16941c987270d8a0114073815f15d216941b683930e521e6c29c89e912f62bac57d86210aae12dc0568f1315c502b60e58409015a24bc81d42e78102003c564418f864e19840c742a58392059a14dc1830a3908a60408f0883530e340038af6823b0c9c27784d5033214b2076c4f1159d03a60e4811c8103016c04080e906c23cac15240e98102256c0748f2b182a3cac036829b08f240cc39487270f3630441b686c5126e3cac00885a507ee0d7c6018f53016a30140fa8539096e351c0d4855881d32e445be8017170a256c14d8b8d002e02ec240881b06a21ca439587310e821b5435a87370dd21074877881d1c06021c70d83b7005204b40c2817f01da03a4173870d0e6608a41e385e107d9020604082f917fe0e340038bfc85f30be41b0cc15071a0cee0038c1285f30a9417c90190e4e1cac39886c50d6a1ba449b81e118f6075480980b506750be6068838d000e312406390190e4e1cac39886c50d6a1ba449b801103c2309c0e6833a854b2e441c68007171d020615282f912b606740408c0485370c9c44a84c31e8a0d7c0198187027a048c1a0408186c20d4461d835f070630dc19381870e423d148338081074e217c14d436181a230b21a8c4810b4a206c39487410f360b2217cc2f9054b0a9400b8b7b17e60d7c36d8bfb06be3d4c05a81cd17d6206c753872b0e62078435a86e90677021c71d8e1a85f30be41b3836d06762df40638b85037e189c2408703054e0c9c5c6433b85f20db40688b8285f30cec31381bf06a20be40368517018e0b5c3a28f2485f327a40df86270a720d846088327112a12dc17c855c86c327a42408703064e21ea1a8c62701a20d7c0e68f53016a005c4f4835118a6135418583b505ad0d464f481bf0c4e152c1af803308221b6c5c68c1118ee093463780890246021c09387fa8677034419d81cd0022306a19dc463016a034423c8f7b180e2e0c393872b0e62021c36286b50dd204cc014893705c644c2196c3f70a761bd48ac43219eb21adc3f6430383ca24da17cc7671e450bd60e289f085e706ec43042df87e637d216cc4410e510a9e2d282a6859b14dc2cd8d7e857f0bcc87d42bb9cd63ca47ac42b781b20ff43928491070e373c31a4169802e2d2a053c329003236b487980a702d10ad61b68932809b01342b6426d86d209b2158c01718a10aa6199819f09aa41242998e8d0ba216ea153c8b71bc20cec7e4838e853b005c60e429786da0da456c4295802e2e12149c0c91afe0a3619c80ca84fb13b42fb427986b6198c4504271802e315a0bdc35d1d520ca480e90450032135c1de83a702f60d2c18e426d86da44ca12dc01716a9094e722803a849b1d1c7db42498b4a244a123c0c506d240d4149854f0d6508e629c86b2846f17ac1904227869612a46d6421f8b4a3b4210ac3f308d6059a105c19f0659009611c8237004a356a103c01718a908062358477199d07d66ed8f64835b005c57641a796f212645b1419d802e30ba0c7c85f0c0d06361ef890c82f700641d583a70e1600320b4c33f2039059e0648d8b117d02b607d826d015905561f9815482bb1874844414f8666053c767815d10060b34879833f0a423eba0aed01d06120cfc6f58dac829f006419985270a4a25247d74147924610d4018414186b60afc25682f921c6001209ec32709de0e0c5048186827702441a041399bf23f8a093c6531afa38ba07ac95b039e38c41ae84d903023a82071c35d1f4e41c2049c005202e0e144e4403d88ea152c1098673000e038c01e80f51d52133410a84a3024e24f432c80170272024c7968065051a09e4459881103020ab209cc2710ac9049e339803d01ea128c003821501c611d409385a108ea024c79682a9031a02bc1138207027a0ab2049c4cd0a96084c1ae86730b62024c0578207040a3ce40a382271d420ab42eb8f64812719cc2d884cd1d52152c109835d0bce3a342e6900d0f223a8446581d503ea30545a48b63146e0b940494127800e19cc10a84cd0aca128c0d640f5807a11d43398007027203d432c84a301dd03d609c803d01c619cc00380f51b62128c23a8127027624e40578205040e22cc444813d04a6235c0a785f1184904f626c8e6f1b5205a209dc6430ce617ea093c4750c3a152c1098673024e02bc10282071166051c444825311ae053c6798cff053a0a4a093c2b50b6218742f387710b9a36d412485c111ae098447a860f105223a413e8cc9024e34ba07ac007007a04e423a86730946))) (q (ReplayFast.packedGroup 6 0x28ec18a8e6f076a163452740fd870200dc204903b01fa374403481d106ba0ecc89c41d19476057e531904114a9048608a841108f2048423c8a5f06d629842cf83950f562952090c7dd032604840a5c013148104860a590411f76048454c414b80262a3a090c72706ea004c5444115944604542cf81210fba2982090ca63059a295a08ac36b1476295423c81e51ec1044e52f820d076a004c7378a52821744fc81a40a5a27e032a040c57110d1012e8338094803b0204085804f0102042c052895b003a042c029804b071a01ec0f8404b8216044c240895b014a042c025811300a615bc20881211f86045407389870e621ba46ff411588220e1400f9081006a0e343c181ef03f60452090c38d12b60294085804b00a60e1400f9081006a15bc208810720d21e0c0f7811584fa02c63ee80b08097012c29b859b0d660742025c95b014a042c029808900a6012c8a0838d082212746a888290b3e31d419388128097014c208835d0fba04547e180df00961e0c0ff8120822b1f741c2801f210200d42b7814b01ce261c393873b03a2057c1df83231b260034034811483a3003c579414b870a007c84080350f0607ac08a85bd1ee60c8c2de87c3074e39bc0a5800c822b0d7404a9138803b00741c6807b0227014c0f8410584060814131409586ba135c173401d80a60dac04a801d1ef6039c20881350e4e37340078ae280970e1400f80350ade0e346a8849d0096212c08a811304760b844358577020a219208ac24100fe0c8c082c4fd20de045200ec09500a610440728135070a007c84080350f0607f40f781ff03f6365408283271e1a12c40e88c4905ba0a1c1e585d3141e00744f141d1864e405c26688410a6504166ca80890822039409a856f071a04840588c4903a207d42cf888b10ad02c61ae8fa31d2602c42c184a506460f241d9859081630d74055845d1d2611841e48ea30cd60ecc31b8564812b014c20880e5026a02c41938095020e0b7204ac32712d613cc7868385003e42041c6878303fe0b747b883cb0efa39fc70c80951c1a1292058c053082204d40728089071a099408381051aa212743f0804b109609cc8a08385210200d4208835d042202c474980690a863a8c771830b076a177c7cd85c705a109ce082810706d615bc1f8840d0cde21ac2b985751e4d0846139861704210996208813501ca02241c2801f006a0dac1c6878303fa07bc0ff81fb0242102482b8f71001609943be8e7f04e6185c04a8e9308ce129462486a5072236dc39481610de2003c59e8fe916590486208838d1aa2127441e88670242167c60842dd871a354442e41f586d6003c7928b3d0b6a2c2a0e8c00f16dd042e05283cd02160f7c02d81d101a2118c05a81f516fa0b745bd41f596fa12041b58b8f0fba0c845bd8b8d09b20fdc2cf81f487bf02941e6810b07be0dac02d859b16fa12047ea87290e821e6c1648b8287bf016c1b583df06be3d4c05a8b7d171e0fbe73783b508090f7e5be8b8f0fba0c860438b7f06422e32085c3cd06be00cc052856f0216166c1fd83270db622547a284d109860ed41f7805b03a2118c05a820d0a96104404883bd07be15241d4903087bf0f7c60743ef8216016c1938f45076a225425b8411083e10c41f7859b06d612047958fd50e521c9c3a086c50db20c0c6494431864e22542618f450a960d7c2b784239dce275220fc59b0a6e10446a88fbb0e961ca40da879b08c6155c05a8627041a3112207c7610aad101e7dd8dfb0db10fee05283cd02160fec02d80d10b360fbc7958f6303ca2fba1fdc0a5079a042c02d859b06d60fec2408fd50e521c9c3a0879b0d8a0b241818c2c87df432c5f5410b8216074423180b500b603441b583ef080e3c9479587270d8a0c0c5f7440787b62fac73783f713690fbe6098f2b17f9042e1f783271e8a0ed43ee8c4906be1b6c02d84070902031c0088ce902160c0a203ccbd04b232c21f7c05b06d60fbc2038f250e4e1b141818c38880f335c15d8cbc87df0dac84a80b507de39bc1da83fb080b321c200c61d06dd0fee60882bb18090fbe43d82bb01ad0f966128cbb04b233121efcebd097d0f6e0088c02879b003c56483cd2065040607e8100879b1c9c362830315d10f1e2cd83c19ec60ede0f28ae88763004459143898b36273206bc0111831029605280d685af2d1c612832d16110296052800f0711035e16b800f002e2e142cd836b01ae01b47ea87270d8a1ca43cd8741002e145c7958303166a0b24684801701a232521d5c9e91669035e00b80d700b62b5206bc0170b360dac1d883ab01ae016c59a89331685035e00b80d715d90ec600b82f3185d0eae02d8b2685af0dac1c6800f07560b5c19a82071ce60a76008829c85af081c78484cd03aa42547b28565016a0ed430e82d68757005c02d8ad5166a40cc1d2cf2906050b9e75180bc81030204173800f1f310b9e040805303e60b9c1d287770f06013c073800f075612041d883b70782206c39886e9010e3efc09643c1890210445848c850da50ede0838af287630eac0f9878301ce007c027908108220da41f98f250e521cc437483b11c023bdc6d743b181ce12041b4804f1e4a1cc437487290e823edc1f981f312b6068408182d92292021c09882e321f63bdc59943ab809e2b921d2c081001e005c1c4c04f15d90b9e1c68007009e) (q (ReplayFast.packedGroup 6 0x30606081ac81df003c0b4403d803a00f40078ac901de0f1c57c40ef95922bc4077838d00ca0ff41c084911b9e03d457b40ef95f20e340328ae715ee3f2c10b403d807a0232060c01718ae005c8208c2e811b003c0d6403d803a256c01e800f1592023406080ef16d6166c0af40ef81de05142cd8edf163d03be077859b0b4e16940d38b7902822dc2077c3c115f1030656480c10b362be2060c1d101fa2bcc57c826d01de2bec23a83950e521c9c3cd86c5008a050c060858915ce07ac57540c195f60b5406041438cb211d40a141eb838a42da0a1c74f0a0103be136832701822bec23a8659028603ba060c3930e5e1d24060846715f619645758af50c463a420e8c14516d6057e7b181e5167105167688ae481fb09b457982fd093203042c48a930b120e241d840c187261c9c362804501ce1cac39b86b50e5e1db473d80c1028a02140148af90a6e4244167844d089615e48328af48183033c571408d801e2b5c5b1859b058e3d8a01ec08d007a03f406041218bda08da085c75916e903f61c6827d03a641cc83b834902423d5406c8064818303043ee800f01f900f6046810b001e00f20aecbe70b3e2f8208dcd070b3e309207cc1cf09b203d41b78e6901f1044e22a859f0b522fa201ecaf70fba00f431e836f02be044c0da81d103d6057408d41eb9526167c1f28b3b20a62d9a08dc2fd09321aa435686151fe6046a0e8cb3310c22d22089c35b007a18f41b7856509563a742b49083022604846c6415f95b6167c56f412182be3cba089c11316d63af458f41138b3e0f9475e8b66807b00f42cf87d2807b0e345b3803d16e5042e060835d001e048436d80fd96c6167c5af408d811a09f407e838d00ca074c06c84e9001e0364324811306ba119c085903f087903f63ee800f15ae2d8c59b82bb16bd0236046800f15ba2dd459e80fd060503060078b60811b003c060838d00ca044c0e8838d039e12ac04641d188de31145b58ad91672096459541bd887e25740b68cc28217267423a89a68183042c362872701820e620c4c46f090e334a07ec6c50e4e03f41cc415f8602419a0aec46f15e504961008d5682432d1456b8b631652096459b411387321c9c3628ac9126e2ba40f28af882172b5c5b18303166d03f62378b68818311bc6a740b19c6a086a050c40f0731007600e80a1014902063628080815b0f9c7f140a5802e2962050c01d014a013c00e80a5071a028400387770162298c51180ad00a6030423c801f03e619c407380fd013a374a07ec7d90e521aec53481c11fc5027636a809c818311e41c68007150a2fac54185a507321ca435d80c114f502c6052801f03e619c43bb8053071a001c0838a2314c6294452f80ad048d028600e80a500a602c40508a6508f20e3407e83f7021502863ee8a65144611e41b58a4f14aa29842cf80a082173c0453140fd97d601ec53a40a181420e52058c38d12b600740528053070a007c84080350822042c83481070f0607bc05880fd14c9042e0528a6500a6042c07ec38d01fa298a085c7dd00a6288c085915f0225042e208911714a104061c680fd80f62942052c95b01fa029451d805b14ca04040c7810b01a2057c2d2812482170db402d8a650202063c0568479072a1ca43a0879b14ae0b246418a7a82030e340038a62814b0e34052806481e3153416f40a592b603f409080a514ca063c53180ad8b4a2982052c95b01fa02940908a2314ca02b451d40c1838238fa056c38306da298c06080ad14aa3f0404cc099149d02b605683148183298c52f823914a9029609080a5018207ac0e880c901e207242d2803b0d761ca4532818f1506406452540f183d603245268a8506da120454e81bd01e103060608a2d1486312453e836d21ea40d2060c0c1020235fc0e483390a7240d453d4101949a2a141b6810a8183288451a8a2706da25e44f840a5824202940f5818903a204040c780c102ba2932060c0c9039216942d3803b15821afc71984790e860304539415d957a16a423c9033158a1ca471989b90e82057453a410192da2b0c2d285a708f22afc56382a502020fdc53b41d1946e063c0e84189824206220f5cc49154616940c78aa0831306240c781d114c607242d28215156d074651a85a51465029609080a51442290c5268193819235fc0e4828c814b295c1b6819301920db405281a38392032a052c0c906da02920c9ca35126628aa0c4ca3715862aec0e4821482430e340038a6481fb03f4090805b01a2068c0c9818882bf057c52841a380b603443ee915f0313294451d815f8312293a090c0fd06be0dac090815f00b611e40e8859b1d2a312453a86db034507460f581f1072a1ca43a0879b03a107c62988a7d031229aa0f5c1eb1499074616481d083d72a140c48a7482bf03f4090815f0822016c23c81eb06be15bc74a8327112a3d14261842283d7295c1b583950e521e6c3a08a510592298a0e8c0c117d5068e547832d1539057e02d836b02be064e2cd8a6282bf068c1ca87290e82295c52f8a511f6e298a090c7dd14c2167c51d8479212a02d41b5839502421ca40a5ce6f0e820ed4200842082430dac1ca8a530e521bc408aca5714fe2952040c0f301020b7a07ec95b14460e34032811501fa10440c987dd02be052a07ec121022a03f40e88e9508f20dac1ca8727149e42cc53141d181fa) (ReplayFast.packedGroup 6 0x2e1401ec05b00da036c1af803d01a63d4c14e403d802e2fcc61f80b906da005c5f984870079007e002801d003d00f6043803581d63aec76d401f92b6007c01a805b01b601c40448093007a03e45c7403d80b62df40438b91090e2dfc01e8b8c80e3036c02d80710112024c03a81cd1fbe03e463d836d18ea02345fe4075812608a417c803f090e0db40088c2500ea2fb2049c0db00b60d7c0198f2d064e37544f28c49228222547a2822507720c9c40080930312204c216842f10320a843ef4093864e0e041fe906706a638a4306861710320a24402407180b6036c1ed80f9182500d65c48c6b00e200d4633859f090e30cc1d28398811b121c03ac59f0dd63b6a038c05b181900d619387dd1baa004467e401f806a09b400f8071011a01d404981cd1fbe02aa049c0a1172101d61af8075039a3d4c7ef80b50126409439886e91716380c5bd40938b363b4481287270d8a3b6c5fc407580ea024a050cedf00223412046c05b182a016c1ed81cd1fbe2fac81287270d8a2df403fce7b181d01c602d83271baa022403882f90b36021c40b40758b363b4425f4071912a12dc02d8c1501b6016c8128c0718061ca40e28f16803f00d4136801f005e016c6a8838f0e4e1b14606807517b23ad46ac401f864e375400f807117123ae47dd87270d8a3ad4632407b838a1d2a01ac95b006a01ec02d808900fe02340e68fdf014202ae5c8836d209e1c9c4bb8bfe81430e040e68fdf06be3d4c05a807f01b6028481287310dd21ca436a8487010e04cc5bd8b8305ca2e4c24782750fea09fc40540a18b363d8c81281e50e4e1b141478bee811b0be481287270d8a0234049d0250e561ad40438029171a060c5bf408d8606035a03fc05b182a2df481287270d8a0c0c602407b98d601d65c490250e4e1b141818c32806b00d408c807501120c9c44a838120ce3d141dc8e2900660ff47b5860b0c2e036c2688dd5044a021c0088801100a20641448c1a80eb0c9c6ea803500e2166c08c889509a20e047a28089077a0f24755831b05d2249c0c6881680e3004467f4035803e0c9c02d803307020ff47b5889520ce3d141dc8e290c16185c01a8f4506be034c84686c31e223cec5038003073900d6019838107fa3dac193889520ce3d141dc8e290c22185c30580db09a23754112805b006a119c7c78ddf0796371c087823b05a6042c2ff8075182d00d601a902511322eb201ac895096e1ca4393879b0d8a00d40da8ddc806b3d14231842f1bbe239407080e7172a33241578cb4803f0c9c6ea805b174a334465682f3196d006e2d28398800b003c002400b871a001c6344005803a0014005807b035a0e340038af7071a256c00d877703e61e0c0299081003e0d6c1c5803501122bd42d282d91c624454572848707321ca43cd8071080606840818f6b1dea452429a83b900d20c2c2e4800d0946055c81040718b4a121c1cc87310dd21cac35a872d0e5207cc3c180e7008215bc0438029026205fc0c28af300e202344bf897d00fd02361b483f909cd01fe0f487fc80370e340038af7006a1d742a2853506b60f840f98783020e42044d790990eee014c00f838b15ea169403f8e31222a210c0ca830b00360f2425b83230b023e3c23380a10c3a06f415f80dc80ff2bd42d2854501de0c8c26f85811f1e119c1cc872f0d5e0a6c573407b802e2d2c3bb838d000e2d845af85a503e6014c58b801716961e0c073898f132601042b78487010e0e6439587310e5a1ad43748029025a04c40bf818500f62d7424e807103d22312038c3c500e101ee0f98783020e3f0a005c1ad1e12256c578838d000e2bdc03f807b052e063c1c1835b15ea16941c987270d8a0b640e5821d006e100c7b585470a8a002c7bc80e7008a2b22005c003001601a40b68d8680ff0e340038af700f60a5c0c7838306b62bd42d283930e4e1b1416c8e31043a00dc20180cf00fe03ec743800300d205b477a407f880600dc1c1908b1ef20844034823f1de901ee1c1835b07fa12446e7807b01b21c948258647077226bc15b8def0002002427a84b506020c7a03dc1a900f60db4564407b831e2bd42d283930e521e6c16c807b15d22bac84b8afa80f738c41fe84910706373c0c789b905fa230c32f862d21620f244108e351b6e05947754005800a023201ec59f018100b600b8b50800b00f400e80bf00f6003c4ad908115ee014c07a8005006a0e14840802d00fe024c57c407f88ce05ac31e807f01c5024e57a859f07321cac35a8ae70fda021c572407f87760ee47978e97098e39e2016c005001e0e1401a83fd1ed6014c1ad908115ee02ac2a08f2f1cde25c4572807f021a19ac0168f8f08ce2be40438af50b3e0e6439586b50fda2b9a016c3fd005901fe1c2803507fa3dac840801f0f0607ec2c1832307920ecc408402d8792114c74b8643086d00161ad9081070a00d41938589000a024c4b58f0d1ed613b407e85490b7216b43068617079e08c403f82230f0607fc0fd82bd005a312207ec03521020c9c04980532282022400780fc8217123c3ad82c081fb2c742438813091e042c40b40ef87fa0d6c1e484530b2610dc31a80dc81833f443f6407b801e014c57c838d00f62b9205fc00f15e100f600e803d01de0a5406080fd04e2005c1c68141017e31520a0c017185e35dc60e40fd802e0e345a880bf06c1)))) (q (q (ReplayFast.packedGroup 6 0x19c25b90c105723ffc442910d03c237b426f81d680cf00641948d9c809b000c0d2854b06521d2c25b814f0a6500f6001832900320e0418e83bf00fe0284026806716c600f46688487013202a40e58d2f0fe61af435d87370e52027c8238d5e81330134033800300fe2d8c037c01319fd019e0338099009a028405481b5039601bc01d86bb0e5203048198bac8183028405481b5013201340e5806f00761af439b81390b4a03045f18d3306da07da060c48109aa0302033c099009a019c067c0131965019e050800300fe013404c91030272000c2d3802b0a96019c1c0801906520c741e581a50062022c04b8c7e8133013404c40a58116025e0d283811b5a13b4279832900320c741e483cb024208b489d85f906e214cc0ef8e290c5e1974808404d814a01340508097036a071c05480be812f028402680a5012e1d2c7dd84b70e561cdc00980bf0183000c1948307068a0c2400c8381063a0f241df8dad032e0a7c006809f1b2502fe5d9904119c90296026859b06d614dc00183811b5a137c03f80a1011a2b5c7dd872f0eda0b1c2bd404d814a0134050854b015606d40548fb48157025c7dd87290e4e1aec3cd803b21be105c7c2409780f6410404b40a58b3601341b59035002606d40e080a918310136001807f0a9602940da80a91b4e02940da804d0153000c194801907020c741e58dad0056065c75b80a30952135485384fc81470ca400c8381063a0f2409083090122224a026c0a5036a0dac29b859b00060e046d684df00fe02347dd872f0eda15e432b857b0e621ba4394879b0652006418e83c90142152c1c68175015600dc204804d001a3ffc25290c108c212dc07380a301520c240978f9b028e0b0c44240aba19201ae56581e51601013600183811b5a05d405281b509be14dc2cd836b00fe02347dd872f0eda15ec0f087290f361d041948019063a0f241e5854b006e00340268309096e148c15c910d110901360da854b00060ed47cd8147009a221417b806a814b0dac29b859b00060e046d684df00fe02347dd872f0eda15e47a787290f36437c194874b096e0c24313861d0cae1bc400c831d01420a0c4209011014901ae15e806b058902965708e3d168102860288002813f0ca40cf84d52092082c29983b507d5026e65f823919a9023623c808c8133000c03f8af8812f11e42438cb6811b121c58b407f865200641c0831d079222547218f4480f7121c23c8ba480eb02441de854907520d4a034c0871829014e13380eb01361b1c76d403f87fa0e1c121848f11861c4432f83cb0792043c31c803e809b1204203403f85a61aa201ec36d06d62f6200fc761215900161ad8721030e0c9c00085ed060a26bc09e400380060014052401d83c206ba002c003003a0e344ad800514ba00fc0038a6300b6036c1c1804f031e0d7c01e8f53009a07347ef8a3b14ae293c52a801f209d0136019896314fa2a0c51f8a7b085216941b68539037e3d944e28392807b063c027803d1476121c1b68a6114a63a9452a403f800a00740018a5d01b600fc02680f914c501360278a6514aa0e2451d403f809a014c01e8a6501b6298c5298a5514ae013c01f81b71476293c0758ebe80a700f406d8a6514c2294c52b8487097a01ea026cf2d14c6013c06d8a651476294c4958114807b016c528401f88321ca2002c003003a0e344ad8005000e007c01e8a63031e014c0f98a2314c244542d28a51090e0e6452a87290a72070435d879b0fe600ec2ac8a57016e12dc527821906c900f618a8a22803f297400f8a231476063c18a8e31071a001c531835b12be294452a904f007a1ca401b8403131201a477a403d86da00f487887290e4e02643628a691db629ea01ec36d15062a6c82780990e51007e51d8a230232063c1c6800714c20db45318a550b4a411c29c81c11d8e1ca436b80cb0f361bc40f1804d0ab5001600e800314ba001400f8a3b1446420407a8314803f298c00f8a3b0202299200fc05314750016001800514ca295453181e50fba29842cf8f62800b000c04b8a22800700740028003003e013c14a401f807a0ac2001c005003a000c00f400b90e2011a001c383071a001c019895b06be063c001800b002201fc2018c8101a615147a98045140601d203fc05b071a001c1af804f184e3d4c05a8b8f071a001c8a08c1317fa0db4243803480eb13747e98f64808b0eec7c6843e8007256c0c7835f009e023402d80db0022022400180d31fbe3d4c1028c25183601c42d287e3010e0f6a001c95b0706063c06d835f009e00cc0018b7f039a3d4c0228087171a169403a8b99173626b429c81bf090e10a41cc89c51ec901d606d804f00662e045c181bf04ce027c3f78b8b21761d72022c05b009e2df2001c383031e036c02d835f00660db40508f53000601142d283930e521c9c3cd86c51db62fbc4db8bf10a7206fc2148990808b0db45fd8edb186e01d4623400386be3d4c718836d00b6063c1c1803317d630442d283930e4e1b14022807f01ce1d741fe8dd11dd610a41e482eb08ca000c2c0832281430db461285a507261c9c36283db1db62fb2046c05b031e004461081cd011a2fdc0688c0d0112319c6198c430b4a021c049c1bf0fed02365c4836d181a3b6c63386c50e4e411a03ac4190d8d01c611283bb09a5007e002804f000a007400f82b1002e) (q (ReplayFast.packedGroup 6 0x72c03940819f8e3c3c385407381020d2c1c088030e16066c039408180320c747e3819b0c5100c61ad904513da089c4c5402f805600bc24380032056009c0bb800306b640ac82284b70026447c3a5402f800600ac02b8af7090e000c1ad902b208a12dc3a58ae903762b9a015c0a100560ac4040800300be00ac0368031052a000c02b836b002e06b4062801301363f5439386c5005e24da04dc36b00063aa42cf83ef184900c60158031007a01b2018c031010300ac1384031805600c42cd820680ff0b8c17882fb08f501be7338fe2806300c4026c057000500c6015801700622f3c56a8bbf038204e2018c36b09020e5439386c5002e011c017c1e5185d00ae001803d005e00ac0268031199e39d40554031809a00ac001803100fe39d404d808100dd026e001802700261772040c0031cea3aa404080f3013602941cb409b8e4e1b141578c328103004c67d407f809a00ac0018051006209b401e802f1aae358c0928bd701e601fc6ae859f1ca60e5203fc00300a22f5c6ab80f31b8633f43838d1e805700c4001803d005e0134015809b0006014401380811e3a39d41da807f178e1f545ef81b902a901fe4fd807e810300641948be71ada27ec1da901d067e0a1418e402b809a000c018803d005602047548e75014a000c73a809f1f7a1c9c1ba8c04813f004c6574081805601340018051006209b401e802f19a608040408cd70b3e0e543938375197902060018dc3115100ae026800300a200c4136803d00560ca400c812101023aa416d8f1d06ba39d41da809f0152167c0898c2517b61dec0aa81c3179502a6062820d00262ed204fc0031cea3aa404f80a58b3e2a1a04fc0031e3a0ed44fd8e751faa1c9c00986c5126e07946734081809a000c028803104da00f4017809f01022f740ae8fd50e4e0dd45e24081818a1204001805104da006419480a51d6e0214054859f1ace020407987e881533f5439386c5010224dc0f28d20814b0294009811a814b3f5439380130102340a04fc03d005e000c018804d1b8602660098c26809b000c02b803d005e2bdc0bd80028063000c02b803d005e00c40268d6316c639d4037404d8062000c01e802f009a026404dccdd1cea033a04cc00302f600f40178031009a000c0288be7013202a40da80ac813300f40178031009a004c683404d8702000c02b802b06520064090802704d62c7c5ba82db04ba40cc2658b0c80630264018804d06d6000c028803d005e39d40548bd71a3e06d40e581e5198e1dd204cc031009a000c01e802f02f601ae0098cfc809b000c02b803d005e05ec5b040318006015c028803d005e00c473a80a9036a072c0268cc700761aec394806b20662eaa035c03d0006014401880a9036a00bc02b804d039639d4663803b0d761ca435f86e70d7a1cdc35c8d790d821bcc19480191d6e02141b58481206a04b46cb80e701320574692806b0a7607947a489d881330ca400c8381063a0efc04f404d80060ca400c80511cea0e0418e83bf0056023456e8b1d009a2cf42cf853b03ca2dbc04f90e70e6901ae0ae8d2d194900c60358003065200641c0831d079636b401e802f0026026429180310136429c736409b882a000a04cc329060e0d74613406b8006015c01e802f00d605ec58e4097845e01ca035c03d0006015c046836b065200641c0831d07920144017802b024201342d0859f00d6025c5b78b7316760b6c1ae804b0ef60b5a04bc003065200641c08dad007a00bc035852300620c741e5805700a200ac26680a50eb101ae2cf800307020ca400c831d00ae0144015830706ba1d645b781a5012e18a4018404d86d6000c6d684df0652006409083950e521cbc3a0876d009a0b6c78e825d076a1074580806b2155013659e8add0a7607942bd403d80be000a017c03d0142000c02680991ab22f64668809b19fe370c0178ed08137013404c800300ae004c5b14099809a000c02b803d01420ca400c809b1d6e019c25b8099017e37dc5d240bf8b3614dc05f916d1b4102fe68d904117a502662cd80988157004c656409b813601340508013017d026e2cd804d0006015c01e80a101332d7458b8ad701e60b2c1cb404d8006028401e804d0132370c0558cd90b4a026a055c099000602ac6e180d70382348c06c8d268157000c6e18057004e2dac1358b1f043e2dc204cc099019e02ac06b81c71a0a309406cc5a5048d035e0628fe302721ae435f85a50e8635a40788be28157000c1948019034a00c40428481018a000c01391031fc61afc373812d00fe03cc00987d480ff004c682404d814200f402680ab01ae01fc2358ba7208232e203fc0d70006370c8b5807e81af166c1238139038230d2055c003007a0ca402b804d1b8641fc29b838d093a08841248b66809b028401e804d01ae152c7da80aa81af166c1238139038e070467340998006015c57c404d807a028402680990a96000c060807f08d632e481c8ba68183015c6d340998b36000c00c8329034a015c0188b1920fe2b3458880671f7a12dc39487270e961e6c36281b5123e430449b912316410136050803d04da166c7ea872f0eda1ca43cd87410e4e1204001804d00fe015c04c808101d902665958b390cb62d9a03fc00300320ca43a584b7060e0cfc1a283ad1b590136240859b0a96000c00c8329034a015c018804d036a) (ReplayFast.packedGroup 6 0xc402f804d1d6d00b6016802b002a000c00c832910b2017c03f8eb7009a3db4633407f800600ac00680151eda2a1c016c003005600547b680190652003442c80510b4a00b45de8073032e017c75b804d17822e9403f8bc91aea1fca03fc5390ab212dc1848fe70a2901ce001802b1eda0034028838d000e00c40098bb2805b00ac00a800300320ca47b6800d071a2164003805f005a01cc75b804d188501ce018801319dd00b6001801500320ca4015800d00be00b475b81c910b201341b685a5007204d4065404d80320ca43c38079070636b427a812106b60d3c3b98e31203a022c1a08fd3100608b46e485470cca0844230842d0c3500b600681c906da1694001802b1eda0e34003803107c602aa011c33702cd005600b800300a22e14006803d00da414400b87f3187d00360158003071a001c02b8af7000600ac0068859002e063c039400d801a005200fc62f0792127200ac00300ae2bd2006c01f002a00340e58003032e00ac02b80a1007a023442c80510b4a008c4b98ad10a72005c56a832900321e1c76783bf010a1acc1cc8ad90e521cac1e480a30f361cdc05884b709b60fb43328557104617c430e901115c1008e2d2836d005602840018057007a02340068097072a1cac39b872900320ca43c381971d9e02141df801f15d20fa41da811703b5007e001800d032e00ac00a8057014200f4046838d00a22d7c56b8b1702d22cdc2d2904f065200643c38ecf0a721ca439583bf010a1e6c39b83e907da0ed42f785f106122d9425b82f70aae187412f400d8006005402b80a1007a02341c6885900a200ac003801f065200641c180230f0e0acc0908dad09be13d44c58345018205d4128800d06320ebc0168c2516362b6c59d81bb06da14e433d8b7305ee062c3178191048a097c017c2611d9d00b600180570142023401580510b4a00b45678ad1097a196c18b876303c21cf44b0809b0a3500b61b6802e803f00b4001805715ea000c02b80a100a201346e5801f15a90136001805706da11e4017cae91d4a2b9a016c00300ae028457840158006015c015838d000e2bdc001801500ae00f4050885900a200ac016818f09aa052403681691f5e0aa41a181fb002e258456a8b43049a2d32016c00300ae2bac0018051014200f400a819700ae00b404680cf0c4e031c0178adb01d20a9a017c00300a200f400a80570142065c01680cf005e0ca4186808d06da031c313802b0006015c80c8c870e520ed43a0879b061212dc42782b9037e16941a8402f805e005c5a1402f802e2b540528b4e805b0234015800316be2b5c5a28b37162e05a42d2904f0a7206fc19480190f0e3b3c394872b077e02143cd87370ab204241f44015809a005200fcacf15a20d9c7524015871a00ac00381df007a0284001801516c2312458e8b2d167a031c01681b7065203944234015807a0284046838d0056001c0ef800310b2007c0c78333034a01b40b48015224a189c05f8017164e2cd4107802f00fe12dc2998ff30d3e054a03fc5390c4e031c514855d0dca1d7c03f86ef21aa0822017c627018e0394424401f807a0284046838d0056001c00180510182029c5928b33005e2d1c5699033097a007a053c00300a2028401e808d01820e340158007014e00641948787070636b40ba84f513160d1418c82510566216431380cf018e02a41948019024225840c581ed03223b3c13080e50a322bd2067cb1b159a2c4c2d282b481832d7c56b8b29166e0db475240bf82d2145c1c68651094a24ec2d3825a815319442528916814f000c028806d02d2005400b8ad5169e2c9c1b685a505e900565928015168502961b683aa8143000c42c805100560d6c0508e31032e025c1948019069e407482283831d9e1e1c833805f077213241a088030c523bd44478665045a095c6e3800908c2058421681cb04220772050c38d0056001c00180971eda00c204dc5f115c1025e0018057035900be62485a5168d00ae017802b012e09c2015c02f0056000c01e80170136029c01787cd005600bc05080db15f1026e001802b0142036c017803d002e141404d8197013e315a050c00300ae005c01e802f0056000c05080a5014f40ac0cb809f1a8502960178af9005e1f32050c03d005e005c00180510056141404d8197013e01b45e88d4516a634ac061836d0b4a068a04fc35b203a411476784c90101026e282802f000600ac0188b53002633da017c017000600bc04b802b0136272c125409b805e025c0ec8002812f152c109800300560d6c1948019203a048479783b9106218c482284c7203a3aa402f80811d9e080c2b440818652020404b862900f208bc27e80a6812f0064879831d1cda0d2c04b402f805e3154017800300ae2bb40018051185e41045c2407380ae2bb2017c00300560d6c1948019203a411402b84b700be00bc04d8031032e3adc040807321ee05840da8c1306d614dc2cd85590ece1cbc8238c108137000c815809b1962004c58e409b800640ac028809b002637945cf409b8b3614dc001835b208a12dc0288acd013615643af86ef1c7a2c4a04dc00320560302017c00300560d6c80e904500be12dc194801900ae0dac0178031032e3adc040807321ee05840da81fb01360cf48a5803b0d761ca47e6859f18e9026e0018051090e1d2c5b78add167a167c0f288c080e7))) (q (q (ReplayFast.packedGroup 6 0x3012099cd77019504c66018063007504be1ac800682530dfc0034115805a014c00b4113810e00aa029c113022a01741b18f5301a63f8407c83790196014c052412580563af4064411580ba00c2089c05700ba00ec008802a821f218c1928fa10792390c7b34017802e2bc2047c37b14363e82014c1e51b06250a00bc02d0036042c00b897b01e9005e56490230052005c2b7802186f60c947b388631f4213241d383cf048213f40104029822a005e811801700520edc1bc80470d921c5c3c68aec8053079c5a7401780c212341db837d06f2011c3648717002e0efc44e8aec802f0ff408c856f08b6117432b82e100523dac01b808f021e005c3db87b907ba1e4a014c379008e1b2435a86cd0eda14d42be857f0226021c014850f15e9047e079811e8237165c57b410b8216046a090c32f099a427a08fc0eb160d014e05c8052822f004408b411b85b2288a08bc7bf164d04562468357064a0bb2089ca330b2e28d2086c48d0d85042e030801a820f1e346df8eec8207018c00d4003800605c2080c0031c1103f6001813681f7000c67040f980063102078c00318b903be0018d5281db000c55640e9800634e2071c0031a3103860018c5e81b3000c5ab40d78006352a067c0031a91032e0018c308193000c62d40c18006318205fc00318c502b600189ce8157000c6a640a980063272053c003141502960018bf48147000c64f40a18006286204cc003152d025e0018d14811b000c688407f8006345a03dc003189d01ce0018d3680db000c69a406b8006284201ec00319f100ee0018c1e8063000c5c3402f8a6e0de40f281bf04ce06c4023402d805a00bc02e8ae4805f018c016c01d00b6006a015c00314b5008e50e813a803f000c62c401d8006302a00dc00315dd005e11e8ff8802b0ca46c8802e801b0d6c4924003871a00ac003801b001a007400a8003002e0064194801f1d6e02140cb8481018a09a481981e10e521cc435d86e91fc604cc0da80a4802b0e3401e802b002a0cea00fc02b071a001c0068015013100760158015071a001c00b8c69000600740cb8ecf007a2164015807f0013072c004401d802a00341c6802b000e000c00b8f6d006201aa00dc01505de000a00bc02b071a001c103801580062164028802b003a00540c78294802b000c0158859001a005400e8023005a017c20881cb032e006c0288bc313622ea40e0801702722f342d3832900320e0c3c38ecf17ca36b403384af003d00b600a80230396000c0cb801d00362164028802b00be00ec7b68ecf00122f5200ec01b002a0034001838d10b200ac003802706da01cc208802d029a065c0e5801d065200647b683830f0e048402f8ecf1b5a019c25b84db104601b429c81c1003e10e403d80c5090219ec42988b510f21894094407b882200e466d8f6908fe16fc429401f89ea0e3417b801f221901b6001801d00563db400d8c36803b005401681cb0006065c039800d002e006c0ce85390382017c0368fe30d821bcc62982a9003a4432016c00d0036000c015802d00e600f4036800d071a00ac003801719ea02b2039c01b002a0034001838d10b200ac01e8023032e072c01d832900323db41c1878702423b3c6d6800900ce13d46668d1d096e136c29c81c1104601cc2d38d6105ee2ad400fc5870d56007c12f4073811a156201dc023002e31440018017003640ac6294023801a006c001802b004600b67b68a8680370054006800310b201442d2802d0652006402f803b00e6104404b819703963adc03384b7014214e40e085590ece1cbc03d801a8143000c028803b170101ce01d8003005600b4194801900be169400a800d10b20144039819703963adc0048067174a2f0425b8539038215643b3872f1bc500ee001802d065200642d28015001a21641b68097032e072c75b80a10822019c25b80a30a7207042ac875f0ed21d9c6f3872f00760e542098efc8147028c001802d0032003419480971d6e00540e58197014202141b685a5018a12047ea87270e621b14374804702660784052c2e30411028e001805f1809028600680a1038214e4001802d00320ca4015805f012e3adc00a81cb032e169442c8009014a02342ac84b700cf028c03340a5800600ac42c8015005a0ca400c805f012e072c75b800918190286001802d00320ca4015805f012e3adc00a81cb10b20024619409b81d6435a004c01906521e1c03c83831b5a13d4090835b1c6240740458fd30012066a04bc00d0006017c2d280970136070400981391805026e04b800300be1694006809b0272004c654409ba202003204bc02d000600ac1c680070a0a00c40068013184100b6016800300a20a52046c36d0ed21d9c6f3872f1eea00ec08f8394805b005401181cb0006065c01e800d002e0db42d290f10e521e6c61785390382156406584b71d16262488c4023801a005c0d94015801a000c028838d0056001c00a8f6d005a023444f805f01362f2c5d480970902008a04dc38d011a0034001802b002a3db4003805f113e00b41b68c47012f000c0158f6d0652032431381f7007632ec36086bf0a721d9c3a1855d08f212dc3b28420811b00b4001800d00a216940468bbd0272017c1498ba2811b16940168003001a0db402f8193011a40d4603408d801a00b40c98e2080ff00ac0018f6d00320ca41c68859000e) (ReplayFast.packedGroup 6 0x21c04480111ca20292008c03306be048c04380d1002203e4313803b0196073409381bf0ff5008600180c900563af405a802101b20d7c7a980110079008675e80b50082031c07c804300c9000e0018061228e000c0308003004200bc01c80eb016e01040078047009a0c9452c8a55038221da026c35506fe23341d18c9b022210bc41d404786fe0d5400780b7008e0c941d1846719360ed452e8a5507ee0662023ca5d04aa296201cc00f149d00d60078a70805f000c0308018802f31ac005847d002e2ffa010c02100c2000a013cc57051631ca010c0210032000c007802f12b60dfc01b8a5d12be38c42018f6b14aa14d42a28def038205044738fa1077e2964145889d004e1c543cd8278805f408c1bf80c514c229540e08fe30d821ae435f824f0ece1d2436287130e86297c204802f064a29647d48d99113a4164129849303c20efc26f80e714ce12e432b80fe805f0d5464d89a5076a3bbc533402d806e0354246869d0e0a26ba013ca5d091a297a010c00f0629006600582a2802b01a4532401392b6063a001c00301c1002618887190e720fb2001c0030272256c00980210012029403d80fd10ed00260cb803900160ca400c8ecf005a00bc3c380790116005400480fb01be14640674009832e3b3c004804c804311f4052819704aa005c013807a8027000c09c895b00260082017c09f015500b6815811d0155008601b800b003e02b4060902b1c620d6c20180f101fa032c29c802100f60dcc14580c9135e05bc18788a1077e02fc25b83110b463712010c32900320e0c18e901d074e3bd2009c0030272256c00580ad018203f40658fe30a721ae435f82df0dce1d0c06484090026008403d4013870e065c062847d065200646d68ecf063a004c27a808500f20f2407c812d0116072c073821904ae02c426d909b0ea900a600580c0804f02147674021818a10441c38fe304a61ae407387131f52227477084a4802f03ac04e86e50135004e061847d132a042436c400b8042019c009800b0232256c1ad80272046005c0e784d91cde06040418ffb06de45944088541085a03dc09e896f046608fc01640178232002c0338021004e005c01a8089153a05340838aa906f60c94769802f1589005e009802720460084033800b12d2005c07a8abc802f004c013902300ce002c03580168043009c01480670026002c2b78021008d00d6033800b002e014c52a402980ce004c0058017005200d40139023064a2acc55380c508fa2a6c0298eed157a052c36340358026019c00580171ce600d48118abd00d7014c54d403580ce002c01a80ec80cf003c00b4013802e003c0094027802e002c01c811907e9002e013800b002500d600b805300260264005c061002e00a400580671d5200d407040678052002c00b811900d6019c03680f080cf104442c81970ade39d41948ecf01c614ec0f2806f036a019c264808121520c14736833f1b5901b603d8107019501ae0058017005200d601a80ca8017005c035800a80a70de4029406b86f23aa481580d700a6025a005c197002e04642b7800b019e028403f809f0496079403980ef1b320704438400b802e0de4035809703ca1c740368e750016035a035c197023215bc04f8075011a079438e80e900d6092a046c0a70496038a03ac01706f204dc046805383ca002e0e0800a806b07940e08d7b1fc5004e00b8013006a0184529404794b2041c52a40358006005a011c32506aa3e840118306805f167440b402d85fe02ba014c017001e043c08c806114a1005e014801700ba00bc0a7802d00a611f473783b503aa118c05a8379006a034407c80cb0a76079402386c70d961d0437886e7084206bc14c8e1a80a7005c016804100a604ec00b402f829e005c02e802e802f00a40a7802d010e0464020801708fa006c085902306de010400b8411004e022407281550c7e455c57a402980ea0174070814f021e021c03a802702320224014802f039a00d406880f9017603c42cb8093019502ee07c8627039a104426a8f65012235f43fd81bf019500d61bc808708fa00d4052402f802200ea014c35f00523d4c01780d3003d00be0178fe1003d00be07c80cb005e0292014c041022a00f4014809680eb2bdc03a814f0176006c8118041002e11f40438027023202240a98154817704645724035817600d203acaf70232053c01380890082005c098847d010e046c00d815702aa1044072856f0b3201d45988029168101d623e80870656204c1cf879906f6055420886ed011e13b40ae807519350576268863b102a154440c4157808204c4043801708fa0464013808902aa055c57d859915ed055e37681170261046e08c814f004e02240208017026211f4043801b02aa046c57a4155902e0e8441440e581ca04d43ef83a10fc1054e2cb8af4821f046400e4021a046043c010414f829e018402e8a22829f00ac02b801a8277017400f4119823200b401c813a81ff120c07f404586b601120a6d14114c5023e192808e82930d341a3405980b2001a094c1291e0d04be0978f5e828f1ac40034145825e3aca0a1cd89000d03fe2d180fe82830eec7e940bd86ba02f209dc063027504f6813894b061504ee081805f0273003c01541378e36032a087d023021d00a61bc80288267048472082350122074c72b4131826200b409980631aee)) (q (ReplayFast.packedGroup 6 0xc4027801b00a204e2000c00300b60002001c00100c6000c007802b00be0002001c1030003000c02e8005000e003c0008a50800f0184001400580022b92001c01d0003000400180048003001c00180130002037c06e8649005200244668ecd060241da004c01300060034014800b002a022402081110012004419287e68023002c013400d80060092003c001212a000c009800b1b76001c0068015002e007a006c0130006002c6dd8007000205ec6358bff04aa315a003c00b0006003400a8089000e00041ae80130f1e256c008837d07fa0434749864900710046020811100121f6a006c0070006004c0058331119a007c6dc80030026002c0208111001220ea003c0290007000401180010026000c06f8fc30022003400c808900420c4c00383130059001e00383590a7e00bc1d3807709f100b64ad853f000e0dfc40f835904de0d4c77f8fa3213e07ec1d0812908b20f62010c00706fe14fc0be8f9d0cbe0c942c5815b03f6058a00cc00706b214fc01683310f4213e2008c00706fe14fc19786a7099a407c11a82030a661a7c099400d8082004c08880031f86037c000800706fe0d6429f800d011200443ce87db06a6021c01083f114ba00cc52f401181d603cc01a811e8007000429f800706fe207c1ac80130022022401f8037062600641fe8873091a23340a1832520e63ac44ad80dd02e61b0c34e80450c620ee418080030b82058c3338965040a041427b812b0f82417401e4019800200dc0208013002200fc04481110086037400c4037800e0dfc29f81210166407a00cc00706fe0d6429f8313003218c401b80470092058c185803b085a1eea024c17900fa1822023c007064a3e842168146806f001c1bf853f1ed6109401b83ff084e0a4200cc95b0a7e001c1bf881f06b204bc2b184c709ae08ac6618353087e0c0410282030f2a00643b78ca7189a0a0428c4043a016000201fc0070a7e0aac31e8497214a0c04839843a807b01dc62680b9180100ee33681f9025100de003837f06b214fc1a984250292109c872814680331e7c3e287ae8027006400980048033004c01b8019003d00e61be848d1b9e407c79780391d9a25c415685612002056201cc35d1cde39cc797839b06a500de009802580c200a2009c0370002010429f800706b20dfc40f83530816100c0098059005e3dfc7d08025012900be7cd80cd0779004e00980010a7e001c1ac803706fe0d4c1f8802f018e00e401d803f007a14fc003837f103e05140078967154a02f47f881630d7206aa01ec53f000e0d6401b837f06a6100c2058145064a00f44e9804a807f00040a2853f000e0d6401b837f06a60fc42058403005e004c0638039007611f440f8999017a158c30e803d169a3fc439f8dab084100f600383590a7e158c7cd8fac8077000475e8033144500e629f800706b200dc1bf83530806102c016403381e611f44fd80330dc60f543a8402f8002051429f800706b200dc1bf8353080600bc009403386ee1b1439d804908a2078432b8128805f09ec09a801118ca3af452e402da0861a3c26b83bc80270004009802380ba001a009c011000214fc0038359006e0dfc1a98403028a004c62281351d7a295a009c0010a7e001c1ac803706fe0d4c205881f12b602f489c4011800200360308006801303ac0798ca2800712341fe83d11fb100060018001000b017401440038002000c00f40018012015c006800912b6000406d80f9002200140808124800b00cc7ef81cd03f613ac064828b00f60e0c0028c810a8a05047b28ed7211d004600080db01f2044c044895b06c600cc02083fd070e048c00980e1048609dc06589b3135e3d940118335007e431c70f8437002203ac133880d0fca201c1eb84531011004605180a90c460042011c00112b600cc02083fd070e004c12189af1eca26cc1b180cb0246036c13b8089217214a4038803b01f2044c05282670ffe05443f5401386c600cc09180db1fbe07ec27589af1eca04fc847848f1c3d003602e80098012000c00d80030042022400080410026003419288cd0222047c3f3400d800602240008aed001a03743da835706fe123434e86c30776115c017864c8043021c511400d80421ed4186848d001a288c0438afb15ea431c24485f11055004e009802315da0dfc01b835710720c941d1906708563e82011c03708061ed41bf835706a6151c2468705107226bc1878df31c3e2282010c7b5065e2332009c01315da220c1bf803706ae100c1a98545064a419c0a08fa080271ed4441802c802317c441b40018002015c000800980c2000c00d40018002038402e800100062bda000c01100ba00040018af0800301740018a23000211f40018021010e022407280130396021c23e835500122bb41928fa1134a0244011400983960dfc1b9802f0046197c24982f70d021aac1a685ef08b60efc004402f8a8e0f0a011c15500460e842a987f509b61554325882c80470d5417683050fe221142aa88188027000c16c40018006288c0448003004200bc009800115e62134576400188fa0dfc1aa8839064a0e8c24f808f05ee0b640e58f67060a008c2ed83b50f0e0ef400083a907a6160c2c082090a4e404430e8af307e63eac39f841a8027408c0098116805f021c23e80e48043017400fc00b15f100460148021000600ac00f801b08fa) (ReplayFast.packedGroup 1 0xc000800700c20012000c009001e0002003c02b00aa001a001c0550005002602e8004800300045644007800228ea001c0010005001600080308007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25098 : (runProg 6 (evenMask 217) (s25098,get4 s25098 0) p25098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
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
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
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
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h2 h8 h10 h24 h36 h38 h44 h72 h74 h85 h88 h98 h108 h120
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s25098 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4981 u36 36),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1238 88),Z6390,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u101 Z2310 101),(R (R Z7187 u10 10) u74 74),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u91 Z558 91),(R Z5377 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1503,Z6788,Z1503,Z1503⟩,⟨Z2450,Z7296,Z2450,Z2450⟩,Z3272⟩,⟨⟨Z760,(R Z5749 u120 120),Z760,Z760⟩,⟨(R u98 Z1752 98),(R Z6919 u85 85),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2645,Z7556,Z2645,Z2645⟩,Z3575⟩,⟨⟨Z1004,Z6044,Z1004,Z1004⟩,⟨(R u101 Z1995 101),(R (R (R Z7040 u10 10) u74 74) u85 85),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2843,Z3864⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5026,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1356 u74 74),Z6713,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2355 u38 38),(R (R Z7209 u10 10) u74 74),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3172⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5452,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1519,Z6835,Z1519,Z1519⟩,⟨Z2485,Z7384,Z2485,Z2485⟩,Z3303⟩,⟨⟨Z783,(R (R Z5779 u36 36) u120 120),Z783,Z783⟩,⟨(R Z1815 u97 97),Z6945,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2675,(R Z7624 u85 85),Z2675,Z2675⟩,Z3663⟩,⟨⟨(R u88 Z1032 88),Z6092,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u72 Z2055 72),(R Z7069 u85 85),(R u72 Z2055 72),(R u72 Z2055 72)⟩,Z2867,(R Z4150 u36 36)⟩⟩,⟨⟨⟨Z300,Z5089,Z300,Z300⟩,⟨(R u91 Z1390 91),Z6734,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2381,(R (R Z7240 u10 10) u74 74),Z2381,Z2381⟩,Z3200⟩,⟨⟨Z681,(R (R Z5547 u36 36) u120 120),Z681,Z681⟩,⟨Z1550,Z6880,Z1550,Z1550⟩,⟨Z2568,(R Z7422 u85 85),Z2568,Z2568⟩,Z3378⟩,⟨⟨(R u72 Z821 72),Z5851,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u101 Z1891 101),(R Z6970 u85 85),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2732 101),Z7790,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3743⟩,⟨⟨Z1105,(R (R (R Z6182 u10 10) u74 74) u85 85),Z1105,Z1105⟩,⟨(R u44 Z2172 44),(R Z7101 u85 85),(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z2945 121),(R Z4538 u120 120)⟩⟩,⟨⟨⟨(R u88 (R u72 Z398 72) 88),(R Z5154 u36 36),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u91 Z1430 91),(R (R Z6760 u10 10) u74 74),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2432,(R (R Z7270 u10 10) u74 74),Z2432,Z2432⟩,Z3246⟩,⟨⟨(R Z720 u74 74),(R Z5659 u120 120),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1598 91),Z6900,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2597,(R Z7490 u85 85),Z2597,Z2597⟩,Z3467⟩,⟨⟨(R Z930 u66 66),Z5966,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u101 Z1939 101),Z7024,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2788,Z7839,Z2788,Z2788⟩,Z3811⟩,⟨⟨Z1148,Z6238,Z1148,Z1148⟩,⟨(R u44 Z2235 44),Z7167,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u57 (R u27 Z3003 27) 57),Z4914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4994,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u88 Z1249 88) u120 120),(R Z6406 u85 85),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨(R u101 Z2317 101),(R (R Z7193 u10 10) u74 74),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z5399 u120 120),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1507,(R Z6793 u85 85),Z1507,Z1507⟩,⟨(R u44 Z2454 44),(R Z7307 u85 85),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3277⟩,⟨⟨Z766,(R Z5760 u36 36),Z766,Z766⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z6928,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨Z2649,(R Z7579 u85 85),Z2649,Z2649⟩,Z3613⟩,⟨⟨(R Z1014 u24 24),(R Z6052 u85 85),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u101 Z1999 101),(R (R Z7047 u10 10) u74 74),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2852,Z3875⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u36 36),(R Z5038 u120 120),(R (R (R Z166 u3 3) u8 8) u36 36),(R (R (R Z166 u3 3) u8 8) u36 36)⟩,⟨(R u27 Z1377 27),Z6717,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2362,(R (R Z7213 u10 10) u74 74),Z2362,Z2362⟩,Z3181⟩,⟨⟨Z656,(R (R Z5469 u36 36) u120 120),Z656,Z656⟩,⟨Z1533,Z6853,Z1533,Z1533⟩,⟨(R u121 Z2516 121),(R Z7398 u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R Z3314 u120 120)⟩,⟨⟨Z793,(R (R Z5785 u36 36) u120 120),Z793,Z793⟩,⟨(R u98 Z1848 98),Z6953,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2689,(R Z7629 u85 85),Z2689,Z2689⟩,Z3690⟩,⟨⟨Z1044,(R (R Z6102 u10 10) u74 74),Z1044,Z1044⟩,⟨(R u121 Z2096 121),Z7078,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2876,Z4178⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z5100,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z1398 27),Z6743,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2389,(R (R Z7245 u10 10) u74 74),Z2389,Z2389⟩,Z3204⟩,⟨⟨Z691,Z5591,Z691,Z691⟩,⟨(R u27 Z1554 27),(R (R Z6884 u10 10) u74 74),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u98 Z2577 98),Z7442,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3385⟩,⟨⟨(R u65 Z866 65),(R Z5857 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1896 101),Z6990,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2748 u85 85),Z7804,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3750⟩,⟨⟨Z1115,(R (R Z6198 u10 10) u74 74),Z1115,Z1115⟩,⟨Z2207,Z7122,Z2207,Z2207⟩,(R u57 Z2951 57),(R (R Z4574 u36 36) u120 120)⟩⟩,⟨⟨⟨(R u65 Z450 65),Z5176,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1469,(R Z6766 u85 85),Z1469,Z1469⟩,⟨(R u44 Z2436 44),(R (R Z7280 u10 10) u74 74),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3258⟩,⟨⟨Z725,(R Z5689 u120 120),Z725,Z725⟩,⟨(R Z1630 u24 24),(R (R (R Z6904 u10 10) u74 74) u85 85),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2616,(R Z7498 u85 85),Z2616,Z2616⟩,Z3475⟩,⟨⟨(R Z935 u66 66),Z6016,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u37 Z1960 37),Z7028,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2803 u120 120),Z7844,(R Z2803 u120 120),(R Z2803 u120 120)⟩,Z3817⟩,⟨⟨(R Z1173 u24 24),Z6274,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7172,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u121 (R u91 Z3038 91) 121),(R Z4933 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),(R Z5008 u120 120),(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6572,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2329,(R (R Z7198 u10 10) u74 74),Z2329,Z2329⟩,(R u121 Z3142 121)⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z5408 u120 120),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1511,Z6804,Z1511,Z1511⟩,⟨Z2465,Z7319,Z2465,Z2465⟩,Z3282⟩,⟨⟨Z772,(R Z5769 u36 36),Z772,Z772⟩,⟨(R (R (R Z1787 u3 3) u33 33) u36 36),Z6932,(R (R (R Z1787 u3 3) u33 33) u36 36),(R (R (R Z1787 u3 3) u33 33) u36 36)⟩,⟨Z2656,(R Z7597 u85 85),Z2656,Z2656⟩,Z3620⟩,⟨⟨(R u88 Z1021 88),Z6078,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7051 u10 10) u74 74),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R Z2856 u120 120),Z4054⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z5047 u120 120),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u91 Z1381 91),Z6726,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2369,(R (R (R Z7219 u10 10) u74 74) u85 85),Z2369,Z2369⟩,Z3192⟩,⟨⟨Z669,Z5488,Z669,Z669⟩,⟨Z1539,Z6869,Z1539,Z1539⟩,⟨(R u121 Z2529 121),Z7408,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3339⟩,⟨⟨(R Z802 u8 8),Z5793,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u98 Z1857 98),Z6958,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2698 u120 120),Z7727,(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3696⟩,⟨⟨(R Z1066 u5 5),Z6156,(R Z1066 u5 5),(R Z1066 u5 5)⟩,⟨(R u121 Z2109 121),Z7084,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2933 121),(R Z4214 u36 36)⟩⟩,⟨⟨⟨(R u88 (R u72 Z385 72) 88),Z5120,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u27 Z1404 27),(R (R Z6749 u10 10) u74 74),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2406,(R (R Z7259 u10 10) u74 74),Z2406,Z2406⟩,Z3208⟩,⟨⟨Z705,Z5606,Z705,Z705⟩,⟨(R u27 Z1570 27),(R Z6888 u85 85),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u98 Z2581 98),Z7477,(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3427⟩,⟨⟨(R u2 Z897 2),(R Z5871 u120 120),(R u2 Z897 2),(R u2 Z897 2)⟩,⟨(R u101 Z1903 101),Z7006,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2764,Z7811,Z2764,Z2764⟩,Z3757⟩,⟨⟨(R u88 Z1135 88),(R (R Z6210 u10 10) u74 74),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R Z2220 u108 108),Z7143,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2975 121),(R Z4658 u120 120)⟩⟩,⟨⟨⟨(R (R Z534 u3 3) u9 9),Z5210,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R Z1494 u85 85),Z6774,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u44 Z2441 44),(R (R Z7284 u10 10) u74 74),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3263⟩,⟨⟨Z729,(R Z5714 u36 36),Z729,Z729⟩,⟨(R u88 Z1641 88),(R (R Z6911 u10 10) u74 74),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2627,Z7519,Z2627,Z2627⟩,Z3519⟩,⟨⟨(R u91 Z971 91),Z6030,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1970 37),Z7032,(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2810,Z3833⟩,⟨⟨(R u88 Z1183 88),(R Z6297 u85 85),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2276,(R (R Z7177 u10 10) u74 74),Z2276,Z2276⟩,(R u44 Z3069 44),(R Z4956 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R Z5019 u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1344,Z6616,Z1344,Z1344⟩,⟨Z2345,(R (R (R Z7202 u10 10) u74 74) u85 85),Z2345,Z2345⟩,(R u121 Z3150 121)⟩,⟨⟨Z628,Z5432,Z628,Z628⟩,⟨Z1515,(R Z6813 u85 85),Z1515,Z1515⟩,⟨Z2477,(R Z7331 u85 85),Z2477,Z2477⟩,Z3288⟩,⟨⟨Z777,(R Z5773 u36 36),Z777,Z777⟩,⟨Z1811,Z6941,Z1811,Z1811⟩,⟨Z2665,(R Z7609 u85 85),Z2665,Z2665⟩,Z3647⟩,⟨⟨(R u88 Z1028 88),Z6082,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z7055 u85 85),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,Z2861,(R Z4082 u36 36)⟩⟩,⟨⟨⟨Z247,Z5061,Z247,Z247⟩,⟨(R u91 Z1385 91),Z6730,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2377,(R (R (R Z7224 u10 10) u74 74) u85 85),Z2377,Z2377⟩,Z3196⟩,⟨⟨Z674,(R Z5503 u120 120),Z674,Z674⟩,⟨Z1546,Z6875,Z1546,Z1546⟩,⟨Z2542,(R Z7418 u85 85),Z2542,Z2542⟩,Z3372⟩,⟨⟨(R u72 Z817 72),(R Z5847 u120 120),(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u37 Z1880 37),(R Z6966 u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2710 37),Z7773,(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3729⟩,⟨⟨Z1101,(R (R Z6174 u10 10) u74 74),Z1101,Z1101⟩,⟨(R u98 Z2148 98),Z7093,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u121 Z2940 121),Z4394⟩⟩,⟨⟨⟨(R u72 Z392 72),Z5141,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u91 Z1424 91),(R (R Z6755 u10 10) u74 74),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2420,(R (R Z7266 u10 10) u74 74),Z2420,Z2420⟩,Z3219⟩,⟨⟨Z713,Z5636,Z713,Z713⟩,⟨(R u91 Z1591 91),Z6896,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u98 Z2586 98),Z7484,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3451⟩,⟨⟨Z918,(R (R Z5961 u10 10) u74 74),Z918,Z918⟩,⟨(R u101 Z1934 101),Z7012,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R Z2776 u38 38),Z7835,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3795⟩,⟨⟨Z1139,(R (R Z6222 u10 10) u74 74),Z1139,Z1139⟩,⟨(R u44 Z2227 44),Z7161,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2979 121),Z4722⟩⟩,⟨⟨⟨(R u91 Z548 91),Z5320,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1499 u85 85),Z6778,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u44 Z2446 44),(R (R Z7289 u10 10) u74 74),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3268⟩,⟨⟨Z751,Z5736,Z751,Z751⟩,⟨Z1648,(R (R Z6915 u10 10) u74 74),Z1648,Z1648⟩,⟨Z2639,Z7540,Z2639,Z2639⟩,Z3539⟩,⟨⟨(R u91 Z980 91),(R (R Z6035 u10 10) u74 74),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1974 37),Z7036,(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2827,Z3854⟩,⟨⟨(R u88 Z1229 88),Z6341,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u37 Z2291 37),(R (R Z7183 u10 10) u74 74),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3096,Z4963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4987 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z6392,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u101 Z2311 101),(R (R Z7188 u10 10) u74 74),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 Z3110 57)⟩,⟨⟨Z560,(R (R Z5378 u36 36) u120 120),Z560,Z560⟩,⟨Z1504,Z6789,Z1504,Z1504⟩,⟨Z2451,Z7301,Z2451,Z2451⟩,Z3273⟩,⟨⟨Z761,Z5750,Z761,Z761⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6921,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2646,Z7558,Z2646,Z2646⟩,Z3589⟩,⟨⟨Z1005,Z6046,Z1005,Z1005⟩,⟨(R u101 Z1996 101),(R (R Z7042 u10 10) u74 74),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2845,Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5029,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1357 u74 74),(R (R Z6714 u10 10) u74 74),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2356,(R (R Z7210 u10 10) u74 74),Z2356,Z2356⟩,Z3173⟩,⟨⟨Z645,(R Z5460 u120 120),Z645,Z645⟩,⟨Z1530,Z6837,Z1530,Z1530⟩,⟨(R Z2486 u108 108),Z7390,(R Z2486 u108 108),(R Z2486 u108 108)⟩,(R Z3311 u120 120)⟩,⟨⟨Z784,(R Z5780 u36 36),Z784,Z784⟩,⟨(R Z1817 u97 97),(R Z6946 u85 85),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2677,(R Z7625 u85 85),Z2677,Z2677⟩,Z3666⟩,⟨⟨(R u88 Z1033 88),Z6096,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R Z2058 u120 120),Z7071,(R Z2058 u120 120),(R Z2058 u120 120)⟩,Z2870,Z4154⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u8 8),Z5090,(R (R (R Z321 u3 3) u5 5) u8 8),(R (R (R Z321 u3 3) u5 5) u8 8)⟩,⟨(R u91 Z1392 91),Z6737,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2382,(R (R Z7242 u10 10) u74 74),Z2382,Z2382⟩,Z3201⟩,⟨⟨Z685,(R Z5550 u36 36),Z685,Z685⟩,⟨Z1551,Z6881,Z1551,Z1551⟩,⟨(R u98 Z2570 98),Z7438,(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3380⟩,⟨⟨(R u72 Z823 72),Z5852,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u101 Z1892 101),Z6983,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2734 101),Z7792,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3746⟩,⟨⟨Z1112,(R (R (R Z6184 u10 10) u74 74) u85 85),Z1112,Z1112⟩,⟨(R u44 Z2175 44),(R Z7103 u85 85),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u57 Z2947 57),Z4542⟩⟩,⟨⟨⟨(R u88 (R u72 Z399 72) 88),(R Z5156 u36 36),(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨Z1446,(R (R Z6761 u10 10) u74 74),Z1446,Z1446⟩,⟨Z2433,(R (R Z7271 u10 10) u74 74),Z2433,Z2433⟩,Z3247⟩,⟨⟨Z721,Z5661,Z721,Z721⟩,⟨Z1606,(R (R Z6901 u10 10) u74 74),Z1606,Z1606⟩,⟨Z2600,(R Z7492 u85 85),Z2600,Z2600⟩,Z3469⟩,⟨⟨(R Z932 u66 66),Z5972,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u101 Z1940 101),Z7025,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2800 u120 120),Z7840,(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3813⟩,⟨⟨Z1162,(R Z6242 u85 85),Z1162,Z1162⟩,⟨(R u44 Z2236 44),Z7168,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4917 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4995,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6420 u85 85),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2320 101),(R (R Z7194 u10 10) u74 74),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3136 121)⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z5403,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1508,Z6800,Z1508,Z1508⟩,⟨Z2455,Z7315,Z2455,Z2455⟩,Z3278⟩,⟨⟨Z768,(R Z5761 u36 36),Z768,Z768⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z6929,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨Z2651,(R Z7584 u85 85),Z2651,Z2651⟩,Z3614⟩,⟨⟨(R Z1015 u24 24),Z6058,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u101 Z2000 101),(R (R Z7048 u10 10) u74 74),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R Z2853 u120 120),Z3881⟩⟩,⟨⟨⟨(R u72 Z174 72),Z5039,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u91 Z1378 91),(R Z6718 u85 85),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2366,(R (R Z7214 u10 10) u74 74),Z2366,Z2366⟩,Z3186⟩,⟨⟨Z665,(R Z5472 u36 36),Z665,Z665⟩,⟨Z1535,Z6855,Z1535,Z1535⟩,⟨(R u121 Z2519 121),Z7400,(R u121 Z2519 121),(R u121 Z2519 121)⟩,(R Z3315 u120 120)⟩,⟨⟨Z796,(R Z5787 u36 36),Z796,Z796⟩,⟨Z1850,Z6954,Z1850,Z1850⟩,⟨(R Z2695 u120 120),Z7703,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3691⟩,⟨⟨Z1046,(R (R Z6104 u10 10) u74 74),Z1046,Z1046⟩,⟨(R u121 Z2100 121),Z7079,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2929 57),Z4194⟩⟩,⟨⟨⟨(R u72 Z334 72),Z5108,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u27 Z1399 27),Z6744,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2395,(R (R Z7246 u10 10) u74 74),Z2395,Z2395⟩,Z3205⟩,⟨⟨(R Z694 u10 10),(R Z5594 u120 120),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u27 Z1558 27),Z6885,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2578,Z7474,Z2578,Z2578⟩,Z3386⟩,⟨⟨(R Z878 u85 85),(R Z5863 u120 120),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1897 101),Z7003,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2753,Z7805,Z2753,Z2753⟩,Z3752⟩,⟨⟨(R u88 Z1132 88),(R (R Z6200 u10 10) u74 74),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2214,Z7124,Z2214,Z2214⟩,(R u57 Z2955 57),(R Z4578 u36 36)⟩⟩,⟨⟨⟨(R Z455 u74 74),Z5177,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1470,Z6768,Z1470,Z1470⟩,⟨Z2437,(R (R Z7281 u10 10) u74 74),Z2437,Z2437⟩,Z3259⟩,⟨⟨Z726,Z5691,Z726,Z726⟩,⟨(R Z1631 u24 24),(R (R Z6906 u10 10) u74 74),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2621,(R Z7499 u85 85),Z2621,Z2621⟩,Z3508⟩,⟨⟨(R u27 Z941 27),Z6018,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1961 37),Z7029,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2804,Z7845,Z2804,Z2804⟩,Z3823⟩,⟨⟨(R u88 Z1180 88),Z6278,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u44 Z2246 44),(R (R Z7173 u10 10) u74 74),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u121 (R u91 Z3040 91) 121),Z4940⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),(R Z5014 u36 36),(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6596,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2333,(R (R Z7199 u10 10) u74 74),Z2333,Z2333⟩,(R u121 Z3143 121)⟩,⟨⟨Z618,Z5409,Z618,Z618⟩,⟨Z1512,(R Z6807 u85 85),Z1512,Z1512⟩,⟨Z2469,(R Z7321 u85 85),Z2469,Z2469⟩,Z3283⟩,⟨⟨Z773,(R (R Z5770 u36 36) u120 120),Z773,Z773⟩,⟨(R (R (R Z1788 u3 3) u33 33) u36 36),(R Z6933 u85 85),(R (R (R Z1788 u3 3) u33 33) u36 36),(R (R (R Z1788 u3 3) u33 33) u36 36)⟩,⟨Z2658,(R Z7602 u85 85),Z2658,Z2658⟩,Z3642⟩,⟨⟨(R u88 Z1022 88),Z6079,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R Z7052 u10 10) u74 74),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R Z2857 u120 120),Z4066⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z5051 u120 120),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1382 91),Z6727,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2371,(R (R (R Z7221 u10 10) u74 74) u85 85),Z2371,Z2371⟩,Z3193⟩,⟨⟨Z670,(R Z5490 u120 120),Z670,Z670⟩,⟨Z1543,Z6870,Z1543,Z1543⟩,⟨(R u121 Z2532 121),Z7409,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3341⟩,⟨⟨(R Z803 u8 8),Z5799,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u98 Z1860 98),(R Z6960 u85 85),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R Z2699 u120 120),Z7728,(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3719⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z6162,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R Z2112 u97 97),Z7089,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z2934 121),Z4226⟩⟩,⟨⟨⟨(R u88 (R u72 Z387 72) 88),Z5127,(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨(R u91 Z1421 91),(R (R Z6750 u10 10) u74 74),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2415,(R (R Z7261 u10 10) u74 74),Z2415,Z2415⟩,Z3209⟩,⟨⟨Z706,(R Z5610 u36 36),Z706,Z706⟩,⟨(R u91 Z1585 91),Z6890,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2582,Z7480,Z2582,Z2582⟩,Z3441⟩,⟨⟨Z898,Z5872,Z898,Z898⟩,⟨(R u101 (R Z1904 u97 97) 101),Z7007,(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,⟨Z2766,Z7812,Z2766,Z2766⟩,Z3763⟩,⟨⟨(R u88 Z1136 88),(R (R Z6214 u10 10) u74 74),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R Z2221 u108 108),Z7158,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2976 121),Z4662⟩⟩,⟨⟨⟨(R u91 Z541 91),(R Z5212 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1495 u85 85),Z6775,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u44 Z2442 44),(R (R Z7285 u10 10) u74 74),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3264⟩,⟨⟨Z733,(R Z5716 u36 36),Z733,Z733⟩,⟨(R u88 Z1643 88),(R (R Z6912 u10 10) u74 74),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2630,Z7520,Z2630,Z2630⟩,Z3524⟩,⟨⟨(R u91 Z973 91),Z6032,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1971 37),Z7033,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2815,Z3837⟩,⟨⟨(R u88 Z1184 88),Z6305,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u37 Z2278 37),(R (R Z7179 u10 10) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u44 Z3072 44),Z4957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R Z5020 u36 36),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1351,Z6654,Z1351,Z1351⟩,⟨(R Z2350 u38 38),(R (R Z7204 u10 10) u74 74),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3155⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5436,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1516,(R Z6814 u85 85),Z1516,Z1516⟩,⟨(R Z2482 u108 108),Z7347,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3289⟩,⟨⟨Z778,(R (R Z5775 u36 36) u120 120),Z778,Z778⟩,⟨(R Z1812 u97 97),Z6942,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R Z2668 u36 36),(R Z7618 u85 85),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3649⟩,⟨⟨Z1029,Z6083,Z1029,Z1029⟩,⟨(R u72 Z2044 72),Z7057,(R u72 Z2044 72),(R u72 Z2044 72)⟩,Z2862,Z4094⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z5063 u36 36),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1387 91),(R (R Z6731 u10 10) u74 74),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2378,(R (R (R Z7225 u10 10) u74 74) u85 85),Z2378,Z2378⟩,Z3197⟩,⟨⟨Z675,(R Z5504 u120 120),Z675,Z675⟩,⟨Z1547,Z6876,Z1547,Z1547⟩,⟨Z2552,(R Z7419 u85 85),Z2552,Z2552⟩,Z3373⟩,⟨⟨(R u72 Z818 72),(R Z5848 u120 120),(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R u37 Z1885 37),(R Z6967 u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2716 37),Z7775,(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3737⟩,⟨⟨Z1102,(R (R Z6176 u10 10) u74 74),Z1102,Z1102⟩,⟨(R u98 Z2160 98),Z7094,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u121 Z2941 121),Z4470⟩⟩,⟨⟨⟨(R u88 (R u72 Z393 72) 88),(R Z5144 u120 120),(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨(R u91 Z1427 91),(R (R Z6756 u10 10) u74 74),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2429,(R (R Z7267 u10 10) u74 74),Z2429,Z2429⟩,Z3239⟩,⟨⟨Z717,(R Z5648 u120 120),Z717,Z717⟩,⟨(R u91 Z1592 91),Z6897,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u98 Z2587 98),Z7485,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3460⟩,⟨⟨Z920,(R (R Z5962 u10 10) u74 74),Z920,Z920⟩,⟨(R u101 (R u98 Z1936 98) 101),Z7015,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨(R Z2777 u38 38),Z7836,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3799⟩,⟨⟨Z1140,(R (R Z6224 u10 10) u74 74),Z1140,Z1140⟩,⟨(R u44 Z2229 44),Z7163,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2980 121),Z4904⟩⟩,⟨⟨⟨(R u91 Z550 91),Z5360,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1500,(R Z6780 u85 85),Z1500,Z1500⟩,⟨(R u44 Z2447 44),(R (R Z7290 u10 10) u74 74),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3269⟩,⟨⟨Z753,Z5737,Z753,Z753⟩,⟨(R u88 Z1650 88),(R (R Z6916 u10 10) u74 74),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2641,Z7552,Z2641,Z2641⟩,Z3542⟩,⟨⟨Z985,(R (R Z6036 u10 10) u74 74),Z985,Z985⟩,⟨(R u101 Z1985 101),(R (R Z7037 u10 10) u74 74),(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z2829,Z3859⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),(R Z6350 u85 85),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2299,(R (R Z7184 u10 10) u74 74),Z2299,Z2299⟩,(R Z3099 u108 108),Z4964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4992 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z6394,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u101 Z2313 101),(R (R (R Z7189 u10 10) u74 74) u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3111 57)⟩,⟨⟨Z565,(R Z5379 u36 36),Z565,Z565⟩,⟨Z1505,Z6790,Z1505,Z1505⟩,⟨(R u44 Z2452 44),Z7303,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3274⟩,⟨⟨Z764,Z5751,Z764,Z764⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z6926,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨Z2647,Z7559,Z2647,Z2647⟩,Z3591⟩,⟨⟨Z1009,(R Z6049 u85 85),Z1009,Z1009⟩,⟨(R u101 Z1997 101),(R (R Z7044 u10 10) u74 74),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2847,Z3868⟩⟩,⟨⟨⟨Z139,Z5033,Z139,Z139⟩,⟨(R Z1358 u74 74),Z6715,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2358,(R (R Z7211 u10 10) u74 74),Z2358,Z2358⟩,Z3175⟩,⟨⟨Z647,Z5462,Z647,Z647⟩,⟨Z1531,Z6851,Z1531,Z1531⟩,⟨(R Z2487 u108 108),Z7392,(R Z2487 u108 108),(R Z2487 u108 108)⟩,(R Z3312 u120 120)⟩,⟨⟨Z787,(R Z5782 u36 36),Z787,Z787⟩,⟨(R u98 Z1845 98),Z6948,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2682,(R Z7627 u85 85),Z2682,Z2682⟩,Z3670⟩,⟨⟨(R u88 Z1034 88),Z6098,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u57 Z2076 57),Z7076,(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z2871,Z4158⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u8 8),Z5091,(R (R (R Z322 u3 3) u5 5) u8 8),(R (R (R Z322 u3 3) u5 5) u8 8)⟩,⟨(R u91 Z1393 91),Z6739,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2383,(R (R Z7243 u10 10) u74 74),Z2383,Z2383⟩,Z3202⟩,⟨⟨Z686,(R Z5568 u120 120),Z686,Z686⟩,⟨Z1552,Z6882,Z1552,Z1552⟩,⟨Z2571,Z7440,Z2571,Z2571⟩,Z3382⟩,⟨⟨Z826,(R Z5853 u120 120),Z826,Z826⟩,⟨(R u101 Z1893 101),Z6986,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u101 Z2738 101),Z7794,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3747⟩,⟨⟨Z1113,(R (R Z6190 u10 10) u74 74),Z1113,Z1113⟩,⟨(R u44 Z2177 44),(R Z7104 u85 85),(R u44 Z2177 44),(R u44 Z2177 44)⟩,(R u57 Z2948 57),Z4546⟩⟩,⟨⟨⟨(R u72 Z401 72),Z5173,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1447,(R (R Z6762 u10 10) u74 74),Z1447,Z1447⟩,⟨Z2434,(R (R Z7278 u10 10) u74 74),Z2434,Z2434⟩,Z3251⟩,⟨⟨(R Z723 u74 74),(R Z5665 u36 36),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1622,(R (R Z6902 u10 10) u74 74),Z1622,Z1622⟩,⟨Z2604,(R Z7495 u85 85),Z2604,Z2604⟩,Z3470⟩,⟨⟨(R Z933 u66 66),(R Z5978 u85 85),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u101 Z1941 101),Z7026,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2801 u120 120),Z7842,(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3814⟩,⟨⟨Z1164,Z6250,Z1164,Z1164⟩,⟨(R u44 Z2239 44),Z7169,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 (R u27 Z3015 27) 57),Z4925⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4999,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6438 u85 85),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2322 101),(R (R Z7196 u10 10) u74 74),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3137 121)⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z5404 u120 120),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1509,Z6801,Z1509,Z1509⟩,⟨Z2463,Z7317,Z2463,Z2463⟩,Z3279⟩,⟨⟨Z770,(R (R Z5764 u36 36) u120 120),Z770,Z770⟩,⟨Z1765,Z6930,Z1765,Z1765⟩,⟨Z2652,(R Z7585 u85 85),Z2652,Z2652⟩,Z3616⟩,⟨⟨(R u88 Z1016 88),Z6060,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2011,(R (R Z7049 u10 10) u74 74),Z2011,Z2011⟩,(R Z2854 u120 120),Z3891⟩⟩,⟨⟨⟨(R u72 Z184 72),Z5040,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u91 Z1379 91),Z6720,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2367,(R (R (R Z7216 u10 10) u74 74) u85 85),Z2367,Z2367⟩,Z3187⟩,⟨⟨Z666,Z5474,Z666,Z666⟩,⟨Z1536,Z6860,Z1536,Z1536⟩,⟨(R u121 Z2523 121),Z7405,(R u121 Z2523 121),(R u121 Z2523 121)⟩,(R Z3316 u120 120)⟩,⟨⟨(R Z799 u8 8),(R Z5788 u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1854,Z6956,Z1854,Z1854⟩,⟨(R Z2696 u120 120),Z7720,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3692⟩,⟨⟨Z1051,Z6108,Z1051,Z1051⟩,⟨(R u121 Z2102 121),Z7080,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2931 121),Z4206⟩⟩,⟨⟨⟨Z352,Z5115,Z352,Z352⟩,⟨(R u27 Z1401 27),Z6745,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2398,(R (R Z7247 u10 10) u74 74),Z2398,Z2398⟩,Z3206⟩,⟨⟨Z700,Z5596,Z700,Z700⟩,⟨(R u27 Z1559 27),Z6886,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u98 Z2579 98),Z7475,(R u98 Z2579 98),(R u98 Z2579 98)⟩,Z3388⟩,⟨⟨Z883,(R Z5869 u120 120),Z883,Z883⟩,⟨(R u101 Z1901 101),Z7004,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2755,Z7806,Z2755,Z2755⟩,Z3754⟩,⟨⟨(R u88 Z1133 88),(R (R Z6202 u10 10) u74 74),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z2217 u108 108),Z7141,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2973 121),(R Z4582 u36 36)⟩⟩,⟨⟨⟨(R u27 Z518 27),(R Z5187 u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1476,Z6770,Z1476,Z1476⟩,⟨Z2439,(R (R Z7282 u10 10) u74 74),Z2439,Z2439⟩,Z3260⟩,⟨⟨Z727,(R Z5703 u120 120),Z727,Z727⟩,⟨(R Z1632 u24 24),(R (R Z6908 u10 10) u74 74),(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨Z2623,Z7513,Z2623,Z2623⟩,Z3512⟩,⟨⟨(R u27 Z945 27),Z6024,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1962 37),Z7030,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2805 u120 120),Z7846,(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3824⟩,⟨⟨(R u88 Z1181 88),Z6286,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z7174 u10 10) u74 74),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u121 (R u91 Z3041 91) 121),(R Z4948 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z5015 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6600,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2335,(R (R Z7200 u10 10) u74 74),Z2335,Z2335⟩,(R u121 Z3144 121)⟩,⟨⟨Z621,(R Z5412 u120 120),Z621,Z621⟩,⟨Z1513,(R Z6809 u85 85),Z1513,Z1513⟩,⟨Z2471,(R Z7323 u85 85),Z2471,Z2471⟩,Z3284⟩,⟨⟨Z774,(R Z5771 u36 36),Z774,Z774⟩,⟨Z1799,Z6935,Z1799,Z1799⟩,⟨Z2660,(R Z7606 u85 85),Z2660,Z2660⟩,Z3644⟩,⟨⟨(R u88 Z1026 88),Z6080,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R (R Z2035 u8 8) u38 38),Z7053,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z2858,Z4074⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z5053 u120 120),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1383 91),Z6728,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2374,(R (R (R Z7222 u10 10) u74 74) u85 85),Z2374,Z2374⟩,Z3194⟩,⟨⟨Z671,Z5491,Z671,Z671⟩,⟨Z1544,Z6871,Z1544,Z1544⟩,⟨(R Z2537 u97 97),(R Z7412 u85 85),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3353⟩,⟨⟨(R u72 Z808 72),(R Z5813 u120 120),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R Z1869 u108 108),(R Z6962 u85 85),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2700,Z7770,Z2700,Z2700⟩,Z3726⟩,⟨⟨Z1095,(R (R Z6170 u10 10) u74 74),Z1095,Z1095⟩,⟨Z2117,Z7090,Z2117,Z2117⟩,(R u121 Z2936 121),(R Z4330 u36 36)⟩⟩,⟨⟨⟨(R u88 (R u72 Z389 72) 88),Z5131,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u91 Z1422 91),(R (R (R Z6751 u10 10) u74 74) u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2417,(R (R Z7262 u10 10) u74 74),Z2417,Z2417⟩,Z3210⟩,⟨⟨Z707,(R Z5616 u36 36),Z707,Z707⟩,⟨(R u91 Z1586 91),Z6892,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u98 Z2583 98),Z7481,(R u98 Z2583 98),(R u98 Z2583 98)⟩,Z3443⟩,⟨⟨Z901,Z5956,Z901,Z901⟩,⟨(R u101 (R u98 Z1932 98) 101),Z7008,(R u101 (R u98 Z1932 98) 101),(R u101 (R u98 Z1932 98) 101)⟩,⟨Z2768,Z7833,Z2768,Z2768⟩,Z3775⟩,⟨⟨(R u88 Z1137 88),(R (R Z6218 u10 10) u74 74),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u44 Z2224 44),Z7159,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2977 121),(R Z4710 u120 120)⟩⟩,⟨⟨⟨(R u91 Z544 91),(R Z5248 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1496,Z6776,Z1496,Z1496⟩,⟨Z2443,(R (R Z7287 u10 10) u74 74),Z2443,Z2443⟩,Z3265⟩,⟨⟨Z739,(R Z5734 u120 120),Z739,Z739⟩,⟨(R u88 Z1646 88),(R (R Z6913 u10 10) u74 74),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2632,Z7536,Z2632,Z2632⟩,Z3525⟩,⟨⟨(R u91 Z977 91),(R (R Z6033 u10 10) u74 74),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1972 37),Z7034,(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2821,Z3840⟩,⟨⟨Z1194,Z6308,Z1194,Z1194⟩,⟨(R u37 Z2284 37),(R (R Z7180 u10 10) u74 74),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3074,Z4959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z5021,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1354 u74 74),Z6694,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R Z2351 u38 38),(R (R Z7206 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3158⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5441,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1517,(R Z6815 u85 85),Z1517,Z1517⟩,⟨(R Z2483 u108 108),Z7373,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3300⟩,⟨⟨Z780,(R Z5776 u36 36),Z780,Z780⟩,⟨(R Z1813 u97 97),Z6943,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R Z2670 u36 36),(R Z7619 u85 85),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3651⟩,⟨⟨Z1030,Z6084,Z1030,Z1030⟩,⟨(R u72 Z2046 72),Z7064,(R u72 Z2046 72),(R u72 Z2046 72)⟩,Z2864,Z4122⟩⟩,⟨⟨⟨(R u72 Z287 72),Z5066,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z1388 91),Z6732,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2379,(R (R (R Z7226 u10 10) u74 74) u85 85),Z2379,Z2379⟩,Z3198⟩,⟨⟨Z679,(R Z5505 u120 120),Z679,Z679⟩,⟨Z1548,Z6878,Z1548,Z1548⟩,⟨Z2554,(R Z7420 u85 85),Z2554,Z2554⟩,Z3375⟩,⟨⟨Z819,(R Z5849 u120 120),Z819,Z819⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R Z6968 u85 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨Z2722,Z7785,Z2722,Z2722⟩,Z3739⟩,⟨⟨Z1103,(R (R Z6178 u10 10) u74 74),Z1103,Z1103⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z7096 u85 85),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 Z2942 121),Z4486⟩⟩,⟨⟨⟨(R u88 (R u72 Z395 72) 88),(R Z5150 u36 36),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u91 Z1428 91),(R (R Z6758 u10 10) u74 74),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2430,(R (R Z7268 u10 10) u74 74),Z2430,Z2430⟩,Z3240⟩,⟨⟨(R Z718 u74 74),(R Z5649 u120 120),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1596 91),Z6898,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2589,Z7486,Z2589,Z2589⟩,Z3463⟩,⟨⟨Z924,(R (R Z5963 u10 10) u74 74),Z924,Z924⟩,⟨(R u101 (R u98 Z1937 98) 101),Z7022,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨(R Z2778 u38 38),Z7837,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3803⟩,⟨⟨Z1141,(R (R Z6226 u10 10) u74 74),Z1141,Z1141⟩,⟨(R u44 Z2230 44),Z7164,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z2981 121),Z4910⟩⟩,⟨⟨⟨(R u91 Z554 91),(R Z5375 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1501,Z6782,Z1501,Z1501⟩,⟨(R u44 Z2448 44),(R (R Z7291 u10 10) u74 74),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3270⟩,⟨⟨Z754,(R Z5747 u120 120),Z754,Z754⟩,⟨(R u88 Z1652 88),Z6917,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2642,Z7554,Z2642,Z2642⟩,Z3566⟩,⟨⟨Z989,Z6037,Z989,Z989⟩,⟨(R u101 Z1986 101),(R (R Z7038 u10 10) u74 74),(R u101 Z1986 101),(R u101 Z1986 101)⟩,Z2830,Z3861⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),Z6378,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u101 Z2304 101),(R (R Z7185 u10 10) u74 74),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3100,(R Z4975 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4993,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z6398,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u101 Z2316 101),(R (R Z7191 u10 10) u74 74),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u44 Z583 44),(R Z5381 u36 36),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1506,Z6791,Z1506,Z1506⟩,⟨(R u44 Z2453 44),Z7304,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3275⟩,⟨⟨Z765,Z5752,Z765,Z765⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z6927,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨Z2648,Z7564,Z2648,Z2648⟩,Z3595⟩,⟨⟨(R Z1011 u24 24),(R Z6050 u85 85),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u101 Z1998 101),(R (R Z7045 u10 10) u74 74),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2850,Z3874⟩⟩,⟨⟨⟨Z141,Z5036,Z141,Z141⟩,⟨(R u27 Z1363 27),Z6716,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2361,(R (R Z7212 u10 10) u74 74),Z2361,Z2361⟩,Z3178⟩,⟨⟨Z650,(R Z5466 u36 36),Z650,Z650⟩,⟨Z1532,Z6852,Z1532,Z1532⟩,⟨(R u57 Z2490 57),Z7394,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3313⟩,⟨⟨Z789,(R (R Z5783 u36 36) u120 120),Z789,Z789⟩,⟨(R u98 Z1847 98),Z6950,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2688,(R Z7628 u85 85),Z2688,Z2688⟩,Z3689⟩,⟨⟨Z1039,Z6100,Z1039,Z1039⟩,⟨(R u121 Z2093 121),Z7077,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2873,Z4162⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u8 8),(R Z5092 u36 36),(R (R (R Z323 u3 3) u5 5) u8 8),(R (R (R Z323 u3 3) u5 5) u8 8)⟩,⟨(R u27 Z1395 27),Z6742,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2386,(R (R Z7244 u10 10) u74 74),Z2386,Z2386⟩,Z3203⟩,⟨⟨Z687,Z5587,Z687,Z687⟩,⟨Z1553,Z6883,Z1553,Z1553⟩,⟨(R u98 Z2573 98),Z7441,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3384⟩,⟨⟨(R u65 Z859 65),Z5854,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1895 101),Z6988,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2740 101),Z7803,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3749⟩,⟨⟨Z1114,(R (R Z6192 u10 10) u74 74),Z1114,Z1114⟩,⟨Z2196,(R Z7105 u85 85),Z2196,Z2196⟩,(R u57 Z2950 57),(R Z4562 u36 36)⟩⟩,⟨⟨⟨(R u65 Z443 65),(R Z5174 u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1455,(R (R Z6763 u10 10) u74 74),Z1455,Z1455⟩,⟨Z2435,(R (R Z7279 u10 10) u74 74),Z2435,Z2435⟩,Z3257⟩,⟨⟨Z724,(R Z5671 u36 36),Z724,Z724⟩,⟨(R Z1628 u24 24),(R (R Z6903 u10 10) u74 74),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2606,(R Z7496 u85 85),Z2606,Z2606⟩,Z3472⟩,⟨⟨(R Z934 u66 66),Z6010,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u37 Z1959 37),Z7027,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2802 u120 120),Z7843,(R Z2802 u120 120),(R Z2802 u120 120)⟩,Z3816⟩,⟨⟨(R Z1170 u24 24),Z6270,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u44 Z2242 44),Z7170,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4927 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z5005,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6512,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2325,(R (R Z7197 u10 10) u74 74),Z2325,Z2325⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z616 u108 108),Z5405,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1510,Z6803,Z1510,Z1510⟩,⟨Z2464,Z7318,Z2464,Z2464⟩,Z3281⟩,⟨⟨Z771,(R Z5767 u36 36),Z771,Z771⟩,⟨(R (R Z1786 u33 33) u36 36),Z6931,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2654,(R Z7586 u85 85),Z2654,Z2654⟩,Z3619⟩,⟨⟨Z1018,Z6077,Z1018,Z1018⟩,⟨(R (R Z2032 u36 36) u38 38),(R (R Z7050 u10 10) u74 74),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,(R Z2855 u120 120),Z4050⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z5043 u120 120),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u91 Z1380 91),Z6725,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2368,(R (R (R Z7218 u10 10) u74 74) u85 85),Z2368,Z2368⟩,Z3188⟩,⟨⟨Z668,Z5478,Z668,Z668⟩,⟨Z1538,Z6862,Z1538,Z1538⟩,⟨(R u121 Z2525 121),Z7406,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3326⟩,⟨⟨(R Z801 u8 8),Z5789,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u98 Z1856 98),Z6957,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2697,Z7721,Z2697,Z2697⟩,Z3694⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z6114,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u121 Z2106 121),(R Z7082 u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2932 121),Z4210⟩⟩,⟨⟨⟨(R u88 (R u72 Z382 72) 88),Z5116,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u27 Z1403 27),(R (R Z6748 u10 10) u74 74),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2404,(R (R Z7257 u10 10) u74 74),Z2404,Z2404⟩,Z3207⟩,⟨⟨Z701,Z5601,Z701,Z701⟩,⟨(R u27 Z1565 27),Z6887,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2580,Z7476,Z2580,Z2580⟩,Z3390⟩,⟨⟨Z894,(R Z5870 u120 120),Z894,Z894⟩,⟨(R u101 Z1902 101),Z7005,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2762,Z7807,Z2762,Z2762⟩,Z3756⟩,⟨⟨(R u88 Z1134 88),(R (R Z6204 u10 10) u74 74),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z2219 u108 108),Z7142,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2974 121),(R Z4586 u36 36)⟩⟩,⟨⟨⟨(R u27 Z531 27),(R Z5189 u120 120),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1483,Z6773,Z1483,Z1483⟩,⟨(R u44 Z2440 44),(R (R Z7283 u10 10) u74 74),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3262⟩,⟨⟨Z728,(R Z5710 u36 36),Z728,Z728⟩,⟨(R u88 Z1634 88),(R (R Z6909 u10 10) u74 74),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2626,Z7516,Z2626,Z2626⟩,Z3517⟩,⟨⟨(R u27 Z954 27),Z6028,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1969 37),Z7031,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2806,Z7848,Z2806,Z2806⟩,Z3830⟩,⟨⟨(R u88 Z1182 88),Z6296,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R (R Z7175 u10 10) u74 74) u85 85),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3052,Z4954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z5017 u36 36) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1329,Z6614,Z1329,Z1329⟩,⟨Z2339,(R (R Z7201 u10 10) u74 74),Z2339,Z2339⟩,(R u121 Z3149 121)⟩,⟨⟨Z622,Z5431,Z622,Z622⟩,⟨Z1514,(R Z6810 u85 85),Z1514,Z1514⟩,⟨Z2475,(R Z7328 u85 85),Z2475,Z2475⟩,Z3285⟩,⟨⟨Z775,(R Z5772 u36 36),Z775,Z775⟩,⟨Z1801,Z6940,Z1801,Z1801⟩,⟨Z2662,(R Z7608 u85 85),Z2662,Z2662⟩,Z3645⟩,⟨⟨(R u88 Z1027 88),Z6081,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R (R Z2036 u8 8) u36 36),Z7054,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,Z2860,Z4078⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z5054,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1384 91),Z6729,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2376,(R (R (R Z7223 u10 10) u74 74) u85 85),Z2376,Z2376⟩,Z3195⟩,⟨⟨Z673,Z5493,Z673,Z673⟩,⟨Z1545,Z6874,Z1545,Z1545⟩,⟨Z2541,(R Z7417 u85 85),Z2541,Z2541⟩,Z3359⟩,⟨⟨(R u72 Z814 72),Z5820,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u37 Z1879 37),(R Z6965 u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2703 37),Z7772,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3727⟩,⟨⟨Z1100,(R (R Z6172 u10 10) u74 74),Z1100,Z1100⟩,⟨(R u44 Z2118 44),Z7092,(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R u121 Z2939 121),Z4390⟩⟩,⟨⟨⟨(R u88 (R u72 Z391 72) 88),(R Z5134 u120 120),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u91 Z1423 91),(R (R Z6753 u10 10) u74 74),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2418,(R (R Z7263 u10 10) u74 74),Z2418,Z2418⟩,Z3211⟩,⟨⟨Z711,(R Z5634 u120 120),Z711,Z711⟩,⟨(R u91 Z1590 91),Z6895,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u98 Z2584 98),Z7483,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3446⟩,⟨⟨Z916,Z5958,Z916,Z916⟩,⟨(R u101 Z1933 101),Z7010,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R Z2774 u38 38),Z7834,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3787⟩,⟨⟨Z1138,(R (R Z6220 u10 10) u74 74),Z1138,Z1138⟩,⟨(R u44 Z2226 44),Z7160,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2978 121),(R Z4714 u120 120)⟩⟩,⟨⟨⟨(R u91 Z546 91),(R Z5276 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1498 u85 85),Z6777,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2444,(R (R Z7288 u10 10) u74 74),Z2444,Z2444⟩,Z3266⟩,⟨⟨Z747,Z5735,Z747,Z747⟩,⟨(R u88 Z1647 88),(R (R Z6914 u10 10) u74 74),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2633,Z7537,Z2633,Z2633⟩,Z3538⟩,⟨⟨(R u91 Z979 91),(R (R Z6034 u10 10) u74 74),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1973 37),Z7035,(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2824,Z3841⟩,⟨⟨(R Z1200 u85 85),Z6328,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z2285 37),(R (R Z7182 u10 10) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3089,(R Z4962 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z5022,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1355,Z6698,Z1355,Z1355⟩,⟨(R Z2353 u38 38),(R (R Z7207 u10 10) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3169⟩,⟨⟨(R Z642 u5 5),Z5443,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1518,Z6830,Z1518,Z1518⟩,⟨(R Z2484 u108 108),Z7376,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3302⟩,⟨⟨Z781,(R Z5778 u36 36),Z781,Z781⟩,⟨(R Z1814 u97 97),Z6944,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R Z2673 u36 36),(R Z7620 u85 85),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3661⟩,⟨⟨Z1031,Z6088,Z1031,Z1031⟩,⟨(R u72 Z2052 72),Z7068,(R u72 Z2052 72),(R u72 Z2052 72)⟩,Z2865,Z4146⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z5078 u36 36),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u91 Z1389 91),Z6733,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2380,(R (R Z7239 u10 10) u74 74),Z2380,Z2380⟩,Z3199⟩,⟨⟨Z680,Z5507,Z680,Z680⟩,⟨Z1549,Z6879,Z1549,Z1549⟩,⟨(R Z2565 u34 34),(R Z7421 u85 85),(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3376⟩,⟨⟨(R u72 Z820 72),Z5850,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u101 Z1889 101),(R Z6969 u85 85),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2729 101),Z7786,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3742⟩,⟨⟨Z1104,(R (R Z6180 u10 10) u74 74),Z1104,Z1104⟩,⟨Z2170,(R Z7098 u85 85),Z2170,Z2170⟩,(R u121 Z2944 121),Z4526⟩⟩,⟨⟨⟨(R u88 (R u72 Z396 72) 88),(R (R Z5153 u36 36) u120 120),(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨(R u91 Z1429 91),(R (R Z6759 u10 10) u74 74),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2431,(R (R Z7269 u10 10) u74 74),Z2431,Z2431⟩,Z3245⟩,⟨⟨(R Z719 u74 74),Z5656,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1597 91),Z6899,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2594,Z7487,Z2594,Z2594⟩,Z3465⟩,⟨⟨Z927,(R (R Z5964 u10 10) u74 74),Z927,Z927⟩,⟨(R u101 (R u98 Z1938 98) 101),Z7023,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,⟨(R Z2779 u38 38),Z7838,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3810⟩,⟨⟨(R Z1146 u85 85),(R (R Z6228 u10 10) u74 74),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u44 Z2233 44),Z7165,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z2982 121),(R Z4911 u36 36)⟩⟩,⟨⟨⟨(R u91 Z557 91),(R Z5376 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1502,Z6784,Z1502,Z1502⟩,⟨Z2449,(R (R Z7292 u10 10) u74 74),Z2449,Z2449⟩,Z3271⟩,⟨⟨Z759,(R Z5748 u120 120),Z759,Z759⟩,⟨Z1655,Z6918,Z1655,Z1655⟩,⟨Z2644,Z7555,Z2644,Z2644⟩,Z3572⟩,⟨⟨Z999,Z6039,Z999,Z999⟩,⟨(R u101 Z1987 101),(R (R Z7039 u10 10) u74 74),(R u101 Z1987 101),(R u101 Z1987 101)⟩,Z2832,Z3862⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),Z6382,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u101 Z2307 101),(R (R Z7186 u10 10) u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3101 u108 108),Z4979⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25098 ok25098)
