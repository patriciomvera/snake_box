import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s28303 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440943) (lf 57349) (lf 57349)) (node (lf 89464347826477860678582308) (lf 1026943873429831776) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1630403) (lf 8265105231896812109908) (lf 1630403) (lf 1630403)) (node (lf 136905372803241) (lf 8707908146763358076998) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 774704907479523460) (lf 3162479) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11142328850567662002214) (lf 8264843990133075312664) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7852499029) (lf 6936669403027247153164) (lf 7852499029) (lf 7852499029)) (lf 141303419363565)) (node (node (lf 981886983818403986) (lf 878307490654584856) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4362543157) (lf 1080966175619760156) (lf 4362543157) (lf 4362543157)) (node (lf 9298154428528259072156) (lf 1622086) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 16980598971)) (node (node (lf 106113677910173) (lf 1144021519279570988) (lf 106113677910173) (lf 106113677910173)) (node (lf 139101174472861) (lf 9298185926231953539112) (lf 139101174472861) (lf 139101174472861)) (node (lf 59930162520101) (lf 9445624766435030515744) (lf 59930162520101) (lf 59930162520101)) (lf 70927023611969))) (node (node (node (lf 1597575) (lf 3522871) (lf 1597575) (lf 1597575)) (node (lf 128105521160329) (lf 1144040762276560998) (lf 128105521160329) (lf 128105521160329)) (node (lf 127556839325832) (lf 7305541231908302716936) (lf 127556839325832) (lf 127556839325832)) (lf 1958123)) (node (node (lf 11879456909) (lf 3219847) (lf 11879456909) (lf 11879456909)) (node (lf 35737416605737) (lf 6862999526919656341528) (lf 35737416605737) (lf 35737416605737)) (node (lf 122060220711062) (lf 8117414146134136815628) (lf 122060220711062) (lf 122060220711062)) (lf 1007715)) (node (node (lf 121506840682651) (lf 109964250284060) (lf 121506840682651) (lf 121506840682651)) (node (lf 12416524441) (lf 8264925058224903012382) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862871) (lf 129757942218856) (lf 140202833862871) (lf 140202833862871)) (lf 114852675792889672658288700)) (node (node (lf 7084274890716363292816) (lf 1035935128759353396) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 4228341791) (lf 1117024660526923820) (lf 4228341791) (lf 4228341791)) (node (lf 1099008067021611234) (lf 8191246171619522560036) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141304358772929))) (node (node (node (lf 4764917767) (lf 3178833) (lf 4764917767) (lf 4764917767)) (node (lf 26941055082509) (lf 131952670801960) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925339) (lf 90169080578056) (lf 1925339) (lf 1925339)) (lf 139104127590573)) (node (node (lf 5838725143) (lf 123158389325835) (lf 5838725143) (lf 5838725143)) (node (lf 132504104607917) (lf 7896161310237346398232) (lf 132504104607917) (lf 132504104607917)) (node (lf 8255152219) (lf 103364428267546) (lf 8255152219) (lf 8255152219)) (lf 8389566517)) (node (node (lf 52229017165847) (lf 131951999082526) (lf 52229017165847) (lf 52229017165847)) (node (lf 35738222026797) (lf 9150611968144450551838) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843297) (lf 108861986488346) (lf 1843297) (lf 1843297)) (lf 139104664395965)) (node (node (lf 88255274414894044227608580) (lf 954870336271843392) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 35738356260913) (lf 7822257255745224917044) (lf 35738356260913) (lf 35738356260913)) (node (lf 131407277777095) (lf 140750105870396) (lf 131407277777095) (lf 131407277777095)) (lf 9482761497348356702400))) (node (node (node (lf 110512261177481) (lf 3375461) (lf 110512261177481) (lf 110512261177481)) (node (lf 12684992653) (lf 1026943870007279712) (lf 12684992653) (lf 12684992653)) (node (lf 16040845519) (lf 8707754990291166740488) (lf 16040845519) (lf 16040845519)) (lf 132507192090799)) (node (node (lf 87971199107208) (lf 123154966773827) (lf 87971199107208) (lf 87971199107208)) (node (lf 103916265447589) (lf 9150296715071022415900) (lf 103916265447589) (lf 103916265447589)) (node (lf 68725987057755) (lf 122056797306916) (lf 68725987057755) (lf 68725987057755)) (lf 8658034793)) (node (node (lf 18144022470681) (lf 131954482937896) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570810909) (lf 8264979106917989695528) (lf 68723570810909) (lf 68723570810909)) (node (lf 141302345490653) (lf 8191147090228696973344) (lf 141302345490653) (lf 141302345490653)) (lf 141304358887647)) (node (node (lf 11745435815) (lf 136352865214584) (lf 11745435815) (lf 11745435815)) (node (lf 141300197728441) (lf 8486511182484352008250) (lf 141300197728441) (lf 141300197728441)) (node (lf 1621361843598295080) (lf 129757271130206) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3490077)))) (node (node (node (node (lf 548869) (lf 3326257) (lf 548869) (lf 548869)) (node (lf 92919941079177) (lf 131956429316192) (lf 92919941079177) (lf 92919941079177)) (node (lf 12027736550504854511682) (lf 1080990369439334496) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9150634525732254580904) (lf 8560289170271767347292) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 918828892453707908) (lf 3482023) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879702695) (lf 6641539518842936737816) (lf 11879702695) (lf 11879702695)) (node (lf 134155184283858) (lf 8707556834106585333772) (lf 134155184283858) (lf 134155184283858)) (lf 141303419363505)) (node (node (lf 33537319477275) (lf 1008913529116033048) (lf 33537319477275) (lf 33537319477275)) (node (lf 4362543145) (lf 8486511165991677591580) (lf 4362543145) (lf 4362543145)) (node (lf 53332690034719) (lf 1933420) (lf 53332690034719) (lf 53332690034719)) (lf 16846119099)) (node (node (lf 123705863954585) (lf 1008913530592428078) (lf 123705863954585) (lf 123705863954585)) (node (lf 139100905906333) (lf 9372080988917983051816) (lf 139100905906333) (lf 139100905906333)) (node (lf 13134604257418583777378) (lf 9445732852826087604256) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 70926620958785))) (node (node (node (lf 873787397950718084) (lf 3506491) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8560118005452542083208) (lf 1135043458626453624) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 647179) (lf 1114120) (lf 647179) (lf 647179)) (lf 68726792478821)) (node (node (lf 88520417976457) (lf 3473789) (lf 88520417976457) (lf 88520417976457)) (node (lf 1369129474381414440) (lf 8486313005409049673752) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 5839167513) (lf 127552744914956) (lf 5839167513) (lf 5839167513)) (lf 2007251)) (node (node (lf 103914654638221) (lf 1035935127148740636) (lf 103914654638221) (lf 103914654638221)) (node (lf 1531963) (lf 8412526032412612132894) (lf 1531963) (lf 1531963)) (node (lf 140202699612375) (lf 8117288053041151606810) (lf 140202699612375) (lf 140202699612375)) (lf 141304224768189)) (node (node (lf 1351843) (lf 1144021519816441908) (lf 1351843) (lf 1351843)) (node (lf 8523341855) (lf 8486313017503677579310) (lf 8523341855) (lf 8523341855)) (node (lf 1099008067021611172) (lf 120958090969136) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 141304224686305))) (node (node (node (lf 11208302727) (lf 3293521) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416781) (lf 1026915282704957484) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906480269) (lf 7305703361494888349704) (lf 15906480269) (lf 15906480269)) (lf 9298240007368015970476)) (node (node (lf 10671546515) (lf 107212988088350) (lf 10671546515) (lf 10671546515)) (node (lf 132503030800529) (lf 8412679151501408124952) (lf 132503030800529) (lf 132503030800529)) (node (lf 6376087579) (lf 127553684439066) (lf 6376087579) (lf 6376087579)) (lf 16980582645)) (node (node (lf 10805829787) (lf 1144021518340046878) (lf 10805829787) (lf 10805829787)) (node (lf 33539064504349) (lf 900814494748737576) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838175) (lf 129752707727386) (lf 8657838175) (lf 8657838175)) (lf 9445872513900345000124)) (node (node (lf 125906229469349) (lf 1035935129564659776) (lf 125906229469349) (lf 125906229469349)) (node (lf 70922862567473) (lf 9150422829054728552500) (lf 70922862567473) (lf 70922862567473)) (node (lf 131407143297191) (lf 120959567364166) (lf 131407143297191) (lf 131407143297191)) (lf 3178761))) (node (node (node (lf 7379454313395251101828) (lf 3359079) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318390243469) (lf 1144037460319125600) (lf 97318390243469) (lf 97318390243469)) (node (lf 22549364814) (lf 84671790792716) (lf 22549364814) (lf 22549364814)) (lf 140203907735727)) (node (node (lf 32437673631771) (lf 16107307019) (lf 32437673631771) (lf 32437673631771)) (node (lf 1098981675520925860) (lf 900812294920142876) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 68725718556701) (lf 103365904662576) (lf 68725718556701) (lf 68725718556701)) (lf 140754200461544)) (node (node (lf 53330676293663) (lf 878297596391964716) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557187741) (lf 8265006128515753967656) (lf 106115557187741) (lf 106115557187741)) (node (lf 140752589668572) (lf 8707709967489032486944) (lf 140752589668572) (lf 140752589668572)) (lf 140203773386943)) (node (node (lf 15503581351) (lf 1008922877850550356) (lf 15503581351) (lf 15503581351)) (node (lf 106115288670369) (lf 9150611983537613340730) (lf 106115288670369) (lf 106115288670369)) (node (lf 136905372803303) (lf 130857453863016) (lf 136905372803303) (lf 136905372803303)) (lf 3277089)))) (node (node (node (node (lf 548871) (lf 3473717) (lf 548871) (lf 548871)) (node (lf 97318121808009) (lf 1035953271707844708) (lf 97318121808009) (lf 97318121808009)) (node (lf 7896134315035445444742) (lf 1144046261780856928) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8255283307)) (node (node (lf 13892968593) (lf 3252619) (lf 13892968593) (lf 13892968593)) (node (lf 1564847) (lf 9297870665461944008728) (lf 1564847) (lf 1564847)) (node (lf 5839052823) (lf 8117288045344570212364) (lf 5839052823) (lf 5839052823)) (lf 141303419314353)) (node (node (lf 51131384569883) (lf 1116999920173121560) (lf 51131384569883) (lf 51131384569883)) (node (lf 8120639513) (lf 9150611967044938924060) (lf 8120639513) (lf 8120639513)) (node (lf 69825364451359) (lf 122059079008326) (lf 69825364451359) (lf 69825364451359)) (lf 68727732019293)) (node (node (lf 106113677893785) (lf 1116999921649516590) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298010295745849426076) (lf 9297969755648862617644) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13134604257418583777316) (lf 103365099356196) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 141304359002353))) (node (node (node (lf 2483134469) (lf 3375425) (lf 2483134469) (lf 2483134469)) (node (lf 12550774947) (lf 864776900026302492) (lf 12550774947) (lf 12550774947)) (node (lf 1679555) (lf 129751499767816) (lf 1679555) (lf 1679555)) (lf 1639378441399517228)) (node (node (lf 792721505079361672) (lf 3408255) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 132503030849705) (lf 7896044216647034552344) (lf 132503030849705) (lf 132503030849705)) (node (lf 8120967253) (lf 8117459182130410602508) (lf 8120967253) (lf 8120967253)) (lf 137455329886418)) (node (node (lf 846764701413228684) (lf 1144021518205829148) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12685107355) (lf 8264979101420431556638) (lf 12685107355) (lf 12685107355)) (node (lf 140202699579551) (lf 8191093043734633545754) (lf 140202699579551) (lf 140202699579551)) (lf 141304224719085)) (node (node (lf 1351717) (lf 1008913531397734458) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 8486340039101441851438) (lf 17114341567) (lf 17114341567)) (node (lf 61029808365639) (lf 130853695766576) (lf 61029808365639) (lf 61029808365639)) (lf 141303956250817))) (node (node (node (lf 1630343) (lf 3178845) (lf 1630343) (lf 1630343)) (node (lf 59927477723149) (lf 131954281414720) (lf 59927477723149) (lf 59927477723149)) (node (lf 778319) (lf 120955406614536) (lf 778319) (lf 778319)) (lf 69826438324327)) (node (node (lf 7895918115861830975622) (lf 107214464483380) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855234388183685070992) (lf 8486529178191163850776) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14832853147) (lf 108862389141536) (lf 14832853147) (lf 14832853147)) (lf 16980549861)) (node (node (lf 14966595743) (lf 878304193193394216) (lf 14966595743) (lf 14966595743)) (node (lf 68723570860061) (lf 6862972514117985091624) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010329633) (lf 8707755000186771390490) (lf 70925010329633) (lf 70925010329633)) (lf 2089087)) (node (node (lf 8412490009117514285188) (lf 1135014321366990912) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 96716463925156082222497824) (lf 9150620987438333214772) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1071983720075411622) (lf 130855172161606) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3178765))) (node (node (node (lf 106507) (lf 3539303) (lf 106507) (lf 106507)) (node (lf 130304007577741) (lf 136355549151352) (lf 130304007577741) (lf 130304007577741)) (node (lf 2752608) (lf 103363488743436) (lf 2752608) (lf 2752608)) (lf 140203773255855)) (node (node (lf 85232590957988797898440714) (lf 138551552508028) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564857) (lf 9150341751067296202780) (lf 1564857) (lf 1564857)) (node (lf 139103322218709) (lf 140749300564016) (lf 139103322218709) (lf 139103322218709)) (lf 140754200363192)) (node (node (lf 53330676293657) (lf 1008913530458210348) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100906021045) (lf 1026930677478359080) (lf 139100906021045) (lf 139100906021045)) (node (lf 140752589652128) (lf 127554087092256) (lf 140752589652128) (lf 140752589652128)) (lf 1153061708313116862)) (node (node (lf 26940786663433) (lf 1117009268907638868) (lf 26940786663433) (lf 26940786663433)) (node (lf 9445602264933595545776) (lf 1080987068756918336) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 128108608430249) (lf 140753461313646) (lf 128108608430249) (lf 128108608430249)) (lf 3227941)))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 1335429) (lf 1335429)) (node (lf 128104447385737) (lf 1144039662764933220) (lf 128104447385737) (lf 128104447385737)) (node (lf 15570903238) (lf 9298276032309361573990) (lf 15570903238) (lf 15570903238)) (lf 15906726115)) (node (node (lf 113261375897744) (lf 3449251) (lf 113261375897744) (lf 113261375897744)) (node (lf 1450033) (lf 8486258962213521129496) (lf 1450033) (lf 1450033)) (node (lf 122609976533143) (lf 90169349013516) (lf 122609976533143) (lf 122609976533143)) (lf 1153054011731837104)) (node (node (lf 51131384569869) (lf 878296495806578716) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711622837) (lf 6862945487022662680606) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424664121374) (lf 122060555403356) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 68727329366109)) (node (node (lf 106113677861009) (lf 109964250480692) (lf 106113677861009) (lf 106113677861009)) (node (lf 4362592303) (lf 1080969475228434476) (lf 4362592303) (lf 4362592303)) (node (lf 134706081112293) (lf 122056797306916) (lf 134706081112293) (lf 134706081112293)) (lf 141304358969569))) (node (node (node (lf 1105927) (lf 3162439) (lf 1105927) (lf 1105927)) (node (lf 128655344107682) (lf 774711504548495400) (lf 128655344107682) (lf 128655344107682)) (node (lf 1794255) (lf 7305604282303086018568) (lf 1794255) (lf 1794255)) (lf 132507057823917)) (node (node (lf 14161240211) (lf 3277185) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766697) (lf 9150422813661565763608) (lf 106114751766697) (lf 106114751766697)) (node (lf 1549291054145634328) (lf 9445624755439914237964) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 8121131093)) (node (node (lf 1302559) (lf 954870333990141982) (lf 1302559) (lf 1302559)) (node (lf 16845856923) (lf 8412724190796216795166) (lf 16845856923) (lf 16845856923)) (node (lf 9371954918371161194654) (lf 103364428267546) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304224653501)) (node (node (lf 55528894341157) (lf 1116999922454822970) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819226783) (lf 8486529190285791756334) (lf 12819226783) (lf 12819226783)) (node (lf 13208364209916567142438) (lf 120958896275516) (lf 13208364209916567142438) (lf 13208364209916567142438)) (lf 9482770506747171700928))) (node (node (node (lf 1188972293469052934) (lf 3162463) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 15906250925) (lf 16107765904) (lf 15906250925) (lf 15906250925)) (node (lf 7449862223) (lf 130851011411976) (lf 7449862223) (lf 7449862223)) (lf 13503516619794991923246)) (node (node (lf 2214797321) (lf 13423370384) (lf 2214797321) (lf 2214797321)) (node (lf 1482805) (lf 6641539521041959993372) (lf 1482805) (lf 1482805)) (node (lf 14698569883) (lf 103365099356196) (lf 14698569883) (lf 14698569883)) (lf 16443547829)) (node (node (lf 14966579351) (lf 963877533915988008) (lf 14966579351) (lf 14966579351)) (node (lf 68723839311917) (lf 7084360464600666636328) (lf 68723839311917) (lf 68723839311917)) (node (lf 70925010313249) (lf 8191093047033168429088) (lf 70925010313249) (lf 70925010313249)) (lf 14093889002893577273406)) (node (node (lf 1368103) (lf 123158725681248) (lf 1368103) (lf 1368103)) (node (lf 106115691421857) (lf 8486457139288823463994) (lf 106115691421857) (lf 106115691421857)) (node (lf 66527500754985) (lf 129757136912476) (lf 66527500754985) (lf 66527500754985)) (lf 3293453))) (node (node (node (lf 1206988890263601156) (lf 3195245) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 130304812884109) (lf 5829873772398985314328) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698569875) (lf 122055186694156) (lf 14698569875) (lf 14698569875)) (lf 9372026984762365821102)) (node (node (lf 120409073901723) (lf 878294296514854936) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564823) (lf 8264952078723155656732) (lf 1564823) (lf 1564823)) (node (lf 9298167940976811344076) (lf 122058407919676) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 8523833403)) (node (node (lf 10625756967207516225560) (lf 131952938606636) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115557138605) (lf 1080987067146305576) (lf 106115557138605) (lf 106115557138605)) (node (lf 15504007331) (lf 8117459193125526880288) (lf 15504007331) (lf 15504007331)) (lf 70927023841377)) (node (node (lf 57727112224777) (lf 1026938375871692886) (lf 57727112224777) (lf 57727112224777)) (node (lf 1597507) (lf 131956429357152) (lf 1597507) (lf 1597507)) (node (lf 136904835899593) (lf 8781641079862801956934) (lf 136904835899593) (lf 136904835899593)) (lf 3408169))))) (node (node (node (node (node (lf 90117) (lf 3211569) (lf 90117) (lf 90117)) (node (lf 89464347826474012186542088) (lf 1035951072684589152) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1728707) (lf 9150548947436481200212) (lf 1728707) (lf 1728707)) (node (lf 132506789159081) (lf 8781713137456840015942) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 918820095555379332) (lf 3211631) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1360147564766552102) (lf 8486204919017992585240) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 134155184283858) (lf 84671790792716) (lf 134155184283858) (lf 134155184283858)) (lf 132507192107185)) (node (node (lf 981886983952621714) (lf 109964250251288) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 3825639465) (lf 131954818383900) (lf 3825639465) (lf 3825639465)) (node (lf 1826911) (lf 1802332) (lf 1826911) (lf 1826911)) (lf 17114816747)) (node (node (lf 123705863954589) (lf 878300895061114926) (lf 123705863954589) (lf 123705863954589)) (node (lf 103915996946589) (lf 9150620980841263448104) (lf 103915996946589) (lf 103915996946589)) (node (lf 64328745951333) (lf 8191345248612301635616) (lf 64328745951333) (lf 64328745951333)) (lf 70926889590881))) (node (node (node (lf 1335443) (lf 3359035) (lf 1335443) (lf 1335443)) (node (lf 6789194545579406164104) (lf 136355549569144) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15570903176) (lf 84671522357256) (lf 15570903176) (lf 15570903176)) (lf 1925347)) (node (node (lf 10805715081) (lf 3375485) (lf 10805715081) (lf 10805715081)) (node (lf 1369121227842879528) (lf 7896017195049270280216) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 999917328870719638) (lf 108861046964236) (lf 999917328870719638) (lf 999917328870719638)) (lf 1666398940121808978)) (node (node (lf 103914386186381) (lf 954870333855924252) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711622825) (lf 9150368773764572102686) (lf 16711622825) (lf 16711622825)) (node (lf 123710025162911) (lf 6936696432321592819738) (lf 123710025162911) (lf 123710025162911)) (lf 114852565098911132447113276)) (node (node (lf 8265006124671624773784) (lf 131954483036212) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8523341883) (lf 1135039059036438572) (lf 8523341883) (lf 8523341883)) (node (lf 1062977070778040484) (lf 8707755005684329529380) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 141304224751857))) (node (node (node (lf 4765048839) (lf 3211601) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416805) (lf 810742500590780460) (lf 59926672416805) (lf 59926672416805)) (node (lf 1053962173398220994) (lf 8117306057544056471560) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 9298240007368016167116)) (node (node (lf 10671562903) (lf 16107724811) (lf 10671562903) (lf 10671562903)) (node (lf 132503030833297) (lf 8265096191712208519192) (lf 132503030833297) (lf 132503030833297)) (node (lf 6241869851) (lf 1261594) (lf 6241869851) (lf 6241869851)) (lf 7852564565)) (node (node (lf 86441664369572614550798358) (lf 131954482855966) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738222026781) (lf 9150620975343705309214) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510338141) (lf 120956614574106) (lf 6510338141) (lf 6510338141)) (lf 139104127525053)) (node (node (lf 95119098552483) (lf 963877535526600768) (lf 95119098552483) (lf 95119098552483)) (node (lf 70922862583857) (lf 8264979113515059462196) (lf 70922862583857) (lf 70922862583857)) (node (lf 131407277777063) (lf 8191246184813662093372) (lf 131407277777063) (lf 131407277777063)) (lf 3318163))) (node (node (node (lf 110512261243017) (lf 3391845) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906349229) (lf 1035951069262037088) (lf 15906349229) (lf 15906349229)) (node (lf 1827023) (lf 8781541966586139164680) (lf 1827023) (lf 1827023)) (lf 140203907735783)) (node (node (lf 101165808427158) (lf 123158389719136) (lf 101165808427158) (lf 101165808427158)) (node (lf 134702591025317) (lf 9297870667660967264284) (lf 134702591025317) (lf 134702591025317)) (node (lf 68725987057749) (lf 127554355527716) (lf 68725987057749) (lf 68725987057749)) (lf 13872528070710125199416)) (node (node (lf 35736342749213) (lf 1116999921246863400) (lf 35736342749213) (lf 35736342749213)) (node (lf 95509714830349899919622172) (lf 8486340035802906968104) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 123710025212065) (lf 103364830920736) (lf 123710025212065) (lf 123710025212065)) (lf 141304358887615)) (node (node (lf 15503532199) (lf 138551888470140) (lf 15503532199) (lf 15503532199)) (node (lf 106115557105825) (lf 1080987068354265146) (lf 106115557105825) (lf 106115557105825)) (node (lf 132506789404901) (lf 130856782774366) (lf 132506789404901) (lf 132506789404901)) (lf 3440927)))) (node (node (node (node (lf 90119) (lf 3375413) (lf 90119) (lf 90119)) (node (lf 97318121824393) (lf 1117015865977405536) (lf 97318121824393) (lf 97318121824393)) (node (lf 12027664488512300269574) (lf 9150621011627589025888) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925227) (lf 9445732885811436437596) (lf 1925227) (lf 1925227))) (node (node (lf 10671497351) (lf 3359091) (lf 10671497351) (lf 10671497351)) (node (lf 12819243183) (lf 6862900447727854010392) (lf 12819243183) (lf 12819243183)) (node (lf 16376365269) (lf 6936696424625011425292) (lf 16376365269) (lf 16376365269)) (lf 141303419347177)) (node (node (lf 51129505521691) (lf 1035935126880305176) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362543129) (lf 1080987066340999196) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701911) (lf 1949806) (lf 69825498701911) (lf 69825498701911)) (lf 9372081034554964132026)) (node (node (lf 106113677910161) (lf 1026927929101942830) (lf 106113677910161) (lf 106113677910161)) (node (lf 9298023808194401697964) (lf 6862999537914772619308) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 107598678076773038304280612) (lf 9445777888822361391136) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 14167680482238421467200))) (node (node (node (lf 1089541) (lf 3522875) (lf 1089541) (lf 1089541)) (node (lf 8560118009301034107016) (lf 1144050657881211000) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 876635) (lf 120955406614536) (lf 876635) (lf 876635)) (lf 68726792478765)) (node (node (lf 97316510998665) (lf 3539325) (lf 97316510998665) (lf 97316510998665)) (node (lf 132503030849709) (lf 9150395792063801491480) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120967255) (lf 129751768203276) (lf 8120967255) (lf 8120967255)) (lf 2056419)) (node (node (lf 121506840682637) (lf 131954482839580) (lf 121506840682637) (lf 121506840682637)) (node (lf 1414197357364871227) (lf 9150395795362336374814) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 122610245099679) (lf 8707583863400931000346) (lf 122610245099679) (lf 122610245099679)) (lf 139105067180253)) (node (node (lf 15235063971) (lf 878307492936286266) (lf 15235063971) (lf 15235063971)) (node (lf 12953575611) (lf 7822257252446690033710) (lf 12953575611) (lf 12953575611)) (node (lf 1892455) (lf 122057602613296) (lf 1892455) (lf 1892455)) (lf 141304224686273))) (node (node (node (lf 13355786375) (lf 3342673) (lf 13355786375) (lf 13355786375)) (node (lf 33538124849165) (lf 131952939237420) (lf 33538124849165) (lf 33538124849165)) (node (lf 129757137707148) (lf 8191147077034557440008) (lf 129757137707148) (lf 129757137707148)) (lf 9298226494919463764140)) (node (node (lf 14429642899) (lf 107213659177000) (lf 14429642899) (lf 14429642899)) (node (lf 132504104607889) (lf 9150548914451132366872) (lf 132504104607889) (lf 132504104607889)) (node (lf 14967087323) (lf 130852219371546) (lf 14967087323) (lf 14967087323)) (lf 16712114405)) (node (node (lf 122606352326811) (lf 878296496611885096) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570860085) (lf 8264916056523206393896) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338081) (lf 130852219371546) (lf 6510338081) (lf 6510338081)) (lf 9445872513899808129212)) (node (node (lf 125906229502117) (lf 131954280783936) (lf 125906229502117) (lf 125906229502117)) (node (lf 70922862567457) (lf 9297996781644673400884) (lf 70922862567457) (lf 70922862567457)) (node (lf 1071984270166999238) (lf 122059079008326) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3211529))) (node (node (node (lf 7379454317793297612932) (lf 3408231) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304007577765) (lf 131956697333860) (lf 130304007577765) (lf 130304007577765)) (node (lf 2752590) (lf 87970325725196) (lf 2752590) (lf 2752590)) (lf 131407411994799)) (node (node (lf 85231410240267290920763402) (lf 16107307075) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 134153036562613) (lf 8264898035527627112476) (lf 134153036562613) (lf 134153036562613)) (node (lf 12839492374438441861204) (lf 1441840) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 1153058410180968632)) (node (node (lf 35736342732825) (lf 878300894926897196) (lf 35736342732825) (lf 35736342732825)) (node (lf 139101174472891) (lf 9150449844055423057960) (lf 139101174472891) (lf 139101174472891)) (node (lf 123709958095008) (lf 108862389141536) (lf 123709958095008) (lf 123709958095008)) (lf 1153061709118554334)) (node (node (lf 15503515783) (lf 1026937276360065108) (lf 15503515783) (lf 15503515783)) (node (lf 141300197695649) (lf 9150620990736868098106) (lf 141300197695649) (lf 141300197695649)) (node (lf 132506789404873) (lf 140753058660456) (lf 132506789404873) (lf 132506789404873)) (lf 3293473)))) (node (node (node (node (lf 548883) (lf 3506485) (lf 548883) (lf 548883)) (node (lf 128104984289445) (lf 131956697751652) (lf 128104984289445) (lf 128104984289445)) (node (lf 8486430125394151096454) (lf 9372063005305799114848) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7449960547)) (node (node (lf 95668115996806) (lf 3375481) (lf 95668115996806) (lf 95668115996806)) (node (lf 1958063) (lf 6641584554839210524696) (lf 1958063) (lf 1958063)) (node (lf 52232641470535) (lf 8707583855704349605900) (lf 52232641470535) (lf 52232641470535)) (lf 1153054011731837160)) (node (node (lf 33537319477261) (lf 1135014318682636312) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953526453) (lf 9150620974244193681436) (lf 12953526453) (lf 12953526453)) (node (lf 69825364418591) (lf 129755660517446) (lf 69825364418591) (lf 69825364418591)) (lf 70926889492573)) (node (node (lf 106113677893777) (lf 1135014320159031342) (lf 106113677893777) (lf 106113677893777)) (node (lf 9298023808193998979228) (lf 7084387488397454164012) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 130307766132963) (lf 7305757420083579682852) (lf 130307766132963) (lf 130307766132963)) (lf 141304359002337))) (node (node (node (lf 9463472261) (lf 3440961) (lf 9463472261) (lf 9463472261)) (node (lf 102266259734690) (lf 1008892088102420508) (lf 102266259734690) (lf 102266259734690)) (node (lf 1794253) (lf 130851011411976) (lf 1794253) (lf 1794253)) (lf 1639378441399468076)) (node (node (lf 1204243) (lf 3441023) (lf 1204243) (lf 1204243)) (node (lf 106114751783057) (lf 8264979098121896673304) (lf 106114751783057) (lf 106114751783057)) (node (lf 6510256153) (lf 8191246158425383026700) (lf 6510256153) (lf 6510256153)) (lf 2007157)) (node (node (lf 990895282853224602) (lf 878294296917508126) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 16845873339) (lf 8412553054010376405022) (lf 16845873339) (lf 16845873339)) (node (lf 140202699514015) (lf 9445471640749164757018) (lf 140202699514015) (lf 140202699514015)) (lf 141304224719069)) (node (node (lf 29140078370853) (lf 1026927929907249210) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325103) (lf 9150422825756193669166) (lf 12819325103) (lf 12819325103)) (node (lf 61029808136231) (lf 8191345257408394657840) (lf 61029808136231) (lf 61029808136231)) (lf 141303956119745))) (node (node (node (lf 1122313) (lf 3195229) (lf 1122313) (lf 1122313)) (node (lf 11879686309) (lf 117661167124566) (lf 11879686309) (lf 11879686309)) (node (lf 909391) (lf 122054918258696) (lf 909391) (lf 909391)) (lf 61030076833839)) (node (node (lf 1253401) (lf 107214867136570) (lf 1253401) (lf 1253401)) (node (lf 8855301943827497320592) (lf 9150620972045170425880) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14967070931) (lf 120957017227296) (lf 14967070931) (lf 14967070931)) (lf 16980549845)) (node (node (lf 10671579287) (lf 878307491728326696) (lf 10671579287) (lf 10671579287)) (node (lf 35738221977645) (lf 8264925063722461151272) (lf 35738221977645) (lf 35738221977645)) (node (lf 794717) (lf 8781541976481743814682) (lf 794717) (lf 794717)) (lf 70927023726687)) (node (node (lf 8412526037914533249156) (lf 1144021520621748288) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 96718788228421268288241712) (lf 8265006138411358617658) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1908841) (lf 140750776959046) (lf 1908841) (lf 1908841)) (lf 3195149))) (node (node (node (lf 221195) (lf 3228009) (lf 221195) (lf 221195)) (node (lf 103915460010125) (lf 138554572406908) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430150867) (lf 1146892) (lf 14430150867) (lf 14430150867)) (lf 9372026984762366017742)) (node (node (lf 85232590957989897410068490) (lf 139651064135806) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1515687) (lf 9297915703657241051164) (lf 1515687) (lf 1515687)) (node (lf 123709890928797) (lf 1540156) (lf 123709890928797) (lf 123709890928797)) (lf 2056315)) (node (node (lf 10625612834976808796184) (lf 1026927928967725100) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 103916399599773) (lf 131954818482216) (lf 103916399599773) (lf 103916399599773)) (node (lf 6913040483) (lf 129753110380576) (lf 6913040483) (lf 6913040483)) (lf 1148555359906676926)) (node (node (lf 31339370061861) (lf 1135023667417153620) (lf 31339370061861) (lf 31339370061861)) (node (lf 9445602264933595480224) (lf 9298167925027583557696) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136905372803301) (lf 8191345269503022563398) (lf 136905372803301) (lf 136905372803301)) (lf 3309861)))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 1597573) (lf 1597573)) (node (lf 101716705222793) (lf 131956831969382) (lf 101716705222793) (lf 101716705222793)) (node (lf 13490503816) (lf 76974940848136) (lf 13490503816) (lf 13490503816)) (lf 16846266603)) (node (node (lf 113261375897734) (lf 3473785) (lf 113261375897734) (lf 113261375897734)) (node (lf 26941189365801) (lf 9150341748868272947224) (lf 26941189365801) (lf 26941189365801)) (node (lf 122060220809414) (lf 96766418878476) (lf 122060220809414) (lf 122060220809414)) (lf 1153054011731804336)) (node (node (lf 10478164998020239958042) (lf 878300893853155356) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12953526441) (lf 8264898036627138740254) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424395685918) (lf 127558113624156) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 68726792364093)) (node (node (lf 123705863905425) (lf 963877534721294388) (lf 123705863905425) (lf 123705863905425)) (node (lf 4362592287) (lf 9298023798844391161900) (lf 4362592287) (lf 4362592287)) (node (lf 130307766132901) (lf 129753378816036) (lf 130307766132901) (lf 130307766132901)) (lf 141304358969537))) (node (node (node (lf 1543577607) (lf 3227975) (lf 1543577607) (lf 1543577607)) (node (lf 128655344124066) (lf 109962438246440) (lf 128655344124066) (lf 128655344124066)) (node (lf 1925327) (lf 8191047997842755108872) (lf 1925327) (lf 1925327)) (lf 139104396091597)) (node (node (lf 115459056910483) (lf 3309953) (lf 115459056910483) (lf 115459056910483)) (node (lf 97318390276241) (lf 9297996766251510611992) (lf 97318390276241) (lf 97318390276241)) (node (lf 1549304248285167640) (lf 87971265249306) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 8121131061)) (node (node (lf 18144022454295) (lf 963877533244899358) (lf 18144022454295) (lf 18144022454295)) (node (lf 1126004373065261210) (lf 8486511167091189219358) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9371954918371161129118) (lf 8117414153830718210074) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304224522429)) (node (node (lf 88253503491431971867082756) (lf 1135014320964337722) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325167) (lf 9150620984139798331438) (lf 17114325167) (lf 17114325167)) (node (lf 13208364209366475784230) (lf 127555966140476) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 9482770506747171569856))) (node (node (node (lf 1188972293469052932) (lf 3277151) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 12684992677) (lf 131955623592020) (lf 12684992677) (lf 12684992677)) (node (lf 14966972615) (lf 140746616209416) (lf 14966972615) (lf 14966972615)) (lf 13503584176538449985582)) (node (node (lf 3825475609) (lf 116561319952468) (lf 3825475609) (lf 3825475609)) (node (lf 11363716799950966136868) (lf 6862900449926877265948) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16846119067) (lf 1343524) (lf 16846119067) (lf 16846119067)) (lf 16443416757)) (node (node (lf 14966841503) (lf 1008913530189774888) (lf 14966841503) (lf 14966841503)) (node (lf 68723839311901) (lf 8264952085320225423400) (lf 68723839311901) (lf 68723839311901)) (node (lf 1056865) (lf 9445471644047699640352) (lf 1056865) (lf 1056865)) (lf 14093889002892771967038)) (node (node (lf 3154452519) (lf 125357748936804) (lf 3154452519) (lf 3154452519)) (node (lf 141300197744801) (lf 8265105217603160948794) (lf 141300197744801) (lf 141300197744801)) (node (lf 66527500738601) (lf 130856648556636) (lf 66527500738601) (lf 66527500738601)) (lf 3326221))) (node (node (node (lf 1206988891270258698) (lf 3260781) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 8707709976289488437388) (lf 6198808653873847435288) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8043744303020015894674) (lf 127552744914956) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 9372026984762097385646)) (node (node (lf 837756402579759250) (lf 878296495538143256) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1368215) (lf 8486313007608072929308) (lf 1368215) (lf 1368215)) (node (lf 8265136760400524181660) (lf 127555966140476) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 17114833147)) (node (node (lf 10625756967207516209176) (lf 131954482970668) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139101174472885) (lf 9150593959243499175976) (lf 139101174472885) (lf 139101174472885)) (node (lf 8634112179769926238370) (lf 8191246169420499304480) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70927023841345)) (node (node (lf 31339370061833) (lf 1035945575126450262) (lf 31339370061833) (lf 31339370061833)) (node (lf 581699) (lf 136355549610104) (lf 581699) (lf 581699)) (node (lf 136904835899561) (lf 9445723866517553774662) (lf 136904835899561) (lf 136904835899561)) (lf 3424553))))) (node (node (node (node (node (lf 155653) (lf 3260721) (lf 155653) (lf 155653)) (node (lf 89464347826477860678582280) (lf 131956428505099) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1859779) (lf 9150593983432754987092) (lf 1859779) (lf 1859779)) (node (lf 136904835670185) (lf 9445795924111591833670) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 918828891648401540) (lf 3285391) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1450159) (lf 9297861658262689251352) (lf 1450159) (lf 1450159)) (node (lf 14765695186) (lf 7305604284502109274124) (lf 14765695186) (lf 14765695186)) (lf 141303419363561)) (node (node (lf 1286173) (lf 954870333587488792) (lf 1286173) (lf 1286173)) (node (lf 3825639449) (lf 8265105201110486532124) (lf 3825639449) (lf 3825639449)) (node (lf 53332690034775) (lf 1818718) (lf 53332690034775) (lf 53332690034775)) (lf 17114816731)) (node (node (lf 88521357598865) (lf 878307492130979886) (lf 88521357598865) (lf 88521357598865)) (node (lf 139100905971885) (lf 1117024660258488360) (lf 139100905971885) (lf 139100905971885)) (node (lf 59930430971941) (lf 9445723845626832846880) (lf 59930430971941) (lf 59930430971941)) (lf 70926889590849))) (node (node (node (lf 1597587) (lf 3391803) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034123428) (lf 138554572824700) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 745551) (lf 90169080578056) (lf 745551) (lf 745551)) (lf 2056427)) (node (node (lf 11879456905) (lf 3391869) (lf 11879456905) (lf 11879456905)) (node (lf 1369129474381430828) (lf 8264952076524132401176) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6510272597) (lf 120955675049996) (lf 6510272597) (lf 6510272597)) (lf 2056437)) (node (node (lf 121506572230797) (lf 963877533110681628) (lf 121506572230797) (lf 121506572230797)) (node (lf 16711622809) (lf 6862999530218191224862) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862863) (lf 87971265249306) (lf 140202833862863) (lf 140202833862863)) (lf 141304224768237)) (node (node (lf 8265006124671624773776) (lf 1116999922052169780) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4228243487) (lf 1144046258291195948) (lf 4228243487) (lf 4228243487)) (node (lf 1099005867797004452) (lf 103365904662576) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 141304224751841))) (node (node (node (lf 1122439) (lf 3244369) (lf 1122439) (lf 1122439)) (node (lf 33538393350157) (lf 109962706681900) (lf 33538393350157) (lf 33538393350157)) (node (lf 15906611405) (lf 8707601867903835865096) (lf 15906611405) (lf 15906611405)) (lf 9298240007368016167084)) (node (node (lf 10268893319) (lf 107212585435160) (lf 10268893319) (lf 10268893319)) (node (lf 106114751733905) (lf 9150539907251877609496) (lf 106114751733905) (lf 106114751733905)) (node (lf 6376087635) (lf 108861986488346) (lf 6376087635) (lf 6376087635)) (lf 7852564533)) (node (node (lf 10551960982613844549654) (lf 1116999920575774750) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 68723839311931) (lf 9298194927933650157598) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690051105) (lf 122056126218266) (lf 53332690051105) (lf 53332690051105)) (lf 9445872513900345131228)) (node (node (lf 99517413531813) (lf 1008913531800387648) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738222010417) (lf 8486340042399976734772) (lf 35738222010417) (lf 35738222010417)) (node (lf 128108608413863) (lf 8707755018878469062716) (lf 128108608413863) (lf 128108608413863)) (lf 3547567))) (node (node (node (lf 6198790635083801870468) (lf 3457381) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15906218125) (lf 131956428898400) (lf 15906218125) (lf 15906218125)) (node (lf 1958095) (lf 9445624753240890982408) (lf 1958095) (lf 1958095)) (lf 132507192058031)) (node (node (lf 828750302635278472) (lf 125357412974692) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 134702859460773) (lf 6420223628153316507676) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332555767837) (lf 129753378816036) (lf 53332555767837) (lf 53332555767837)) (lf 141303956283625)) (node (node (lf 35736342749209) (lf 1135014319756378152) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557187765) (lf 9150422822457658785832) (lf 106115557187765) (lf 106115557187765)) (node (lf 141302345490593) (lf 7305757417884556427296) (lf 141302345490593) (lf 141302345490593)) (lf 141304358756543)) (node (node (lf 11745419427) (lf 139651400097918) (lf 11745419427) (lf 11745419427)) (node (lf 141300197728433) (lf 9150593969139103825978) (lf 141300197728433) (lf 141300197728433)) (node (lf 128108608659657) (lf 140752387571806) (lf 128108608659657) (lf 128108608659657)) (lf 3490079)))) (node (node (node (node (lf 155655) (lf 3391797) (lf 155655) (lf 155655)) (node (lf 128104984289447) (lf 1135030264486920288) (lf 128104984289447) (lf 128104984289447)) (node (lf 12027736546106338197510) (lf 1117024664016584800) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7449976939)) (node (node (lf 11745239175) (lf 3391859) (lf 11745239175) (lf 11745239175)) (node (lf 16040468655) (lf 8412426949922274918424) (lf 16040468655) (lf 16040468655)) (node (lf 1761367) (lf 87970325725196) (lf 1761367) (lf 1761367)) (lf 132507057856689)) (node (node (lf 33537051025421) (lf 131951596429336) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120705081) (lf 9298167905236374257692) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701855) (lf 2097280) (lf 69825498701855) (lf 69825498701855)) (lf 2072701)) (node (node (lf 123705863954577) (lf 1035935128356700206) (lf 123705863954577) (lf 123705863954577)) (node (lf 9298023808194401697948) (lf 7084360466799689891884) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13134568226422340206628) (lf 96768029491236) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 14167680482238421270592))) (node (node (node (lf 872488965) (lf 3277117) (lf 872488965) (lf 872488965)) (node (lf 12550791341) (lf 1144052856904466556) (lf 12550791341) (lf 12550791341)) (node (lf 12175328519692063621130) (lf 122054918258696) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 68726792429613)) (node (node (lf 97317584773261) (lf 3359103) (lf 97317584773261) (lf 97317584773261)) (node (lf 106114751783081) (lf 900822190256504856) (lf 106114751783081) (lf 106114751783081)) (node (lf 6510272537) (lf 130851279847436) (lf 6510272537) (lf 6510272537)) (lf 2056403)) (node (node (lf 121508719763613) (lf 1116999920441557020) (lf 121508719763613) (lf 121508719763613)) (node (lf 11585104751533025091610) (lf 9297969747952281223198) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 140202699612319) (lf 6493992588950267789338) (lf 140202699612319) (lf 140202699612319)) (lf 139105067180221)) (node (node (lf 1368227) (lf 109964250529850) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 8264979110216524578862) (lf 12953575599) (lf 12953575599)) (node (lf 61029942616135) (lf 127555160834096) (lf 61029942616135) (lf 61029942616135)) (lf 141304224555201))) (node (node (node (lf 1237127) (lf 3227993) (lf 1237127) (lf 1237127)) (node (lf 59927477723173) (lf 131953476108340) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695823) (lf 103363220307976) (lf 1695823) (lf 1695823)) (lf 9298240007367613317292)) (node (node (lf 10671546503) (lf 94567664214060) (lf 10671546503) (lf 10671546503)) (node (lf 7084346957107568115856) (lf 8486511163792654336024) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14832853203) (lf 90170691190816) (lf 14832853203) (lf 14832853203)) (lf 16712114389)) (node (node (lf 10805829783) (lf 878297596123529256) (lf 10805829783) (lf 10805829783)) (node (lf 33539064438813) (lf 8412490009113151242280) (lf 33539064438813) (lf 33539064438813)) (node (lf 8657838175) (lf 140747824168986) (lf 8657838175) (lf 8657838175)) (lf 9335178535360133824700)) (node (node (lf 6641602578041397330052) (lf 131954483134528) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 70922862534689) (lf 8265006135112823734324) (lf 70922862534689) (lf 70922862534689)) (node (lf 1071984270166999206) (lf 127556637229126) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3227913))) (node (node (node (lf 7379454317793767399558) (lf 3424615) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 103915728511117) (lf 131956831551590) (lf 103915728511117) (lf 103915728511117)) (node (lf 22549364814) (lf 90169349013516) (lf 22549364814) (lf 22549364814)) (lf 140203773485231)) (node (node (lf 85232590831888008332066826) (lf 16107724944) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 134152768102564) (lf 8412471988117571960860) (lf 134152768102564) (lf 134152768102564)) (node (lf 12839366271999406669852) (lf 122057602613296) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 140754200461496)) (node (node (lf 53328528777241) (lf 878307491996762156) (lf 53328528777241) (lf 53328528777241)) (node (lf 103916399665325) (lf 9371810772940340330536) (lf 103916399665325) (lf 103916399665325)) (node (lf 1153045214564941984) (lf 120957017227296) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 1153061709118554302)) (node (node (lf 8486285992611741450374) (lf 1035944475614822484) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197630113) (lf 9298276008120105762874) (lf 141300197630113) (lf 141300197630113)) (node (lf 132506789404841) (lf 130857722298476) (lf 132506789404841) (lf 132506789404841)) (lf 3326241)))) (node (node (node (node (lf 1106053) (lf 3522869) (lf 1106053) (lf 1106053)) (node (lf 101716168319113) (lf 1117018065000661092) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486466157489704943750) (lf 9150621013826612281444) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8255299691)) (node (node (lf 113260302041222) (lf 3408249) (lf 113260302041222) (lf 113260302041222)) (node (lf 16040452263) (lf 6862945483724127797272) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 6493992581253686394892) (lf 52232641372183) (lf 52232641372183)) (lf 9445818464107210014896)) (node (node (lf 51129505521677) (lf 1144021517937393688) (lf 51129505521677) (lf 51129505521677)) (node (lf 12416622761) (lf 9298194926834138529820) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424664186958) (lf 130855172161606) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70926889492541)) (node (node (lf 123705863938193) (lf 878304193998700596) (lf 123705863938193) (lf 123705863938193)) (node (lf 1564735) (lf 1080966176693501996) (lf 1564735) (lf 1564735)) (node (lf 128108474425509) (lf 108862657576996) (lf 128108474425509) (lf 128108474425509)) (lf 141304359002305))) (node (node (node (lf 11074084997) (lf 3522881) (lf 11074084997) (lf 11074084997)) (node (lf 128654538801314) (lf 131951865495580) (lf 128654538801314) (lf 128654538801314)) (node (lf 1925325) (lf 6493947543058389352456) (lf 1925325) (lf 1925325)) (lf 139104396091627)) (node (node (lf 10403111059) (lf 3473791) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607919) (lf 8412553050711841521688) (lf 132504104607919) (lf 132504104607919)) (node (lf 8120868889) (lf 8707754992490189996044) (lf 8120868889) (lf 8120868889)) (lf 8389599349)) (node (node (lf 8117414157133615939724) (lf 878307491057238046) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 138001394393243) (lf 8486340030305348829214) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371954918371161194702) (lf 96767358402586) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304224719037)) (node (node (lf 55528357437477) (lf 1035935129162006586) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325087) (lf 8486511175887282241582) (lf 12819325087) (lf 12819325087)) (node (lf 13208364209916567371814) (lf 8560289146082511536176) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 141303419248833))) (node (node (node (lf 1188963496369373188) (lf 3277149) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12685025453) (lf 123158725263456) (lf 12685025453) (lf 12685025453)) (node (lf 6375989319) (lf 127552476479496) (lf 6375989319) (lf 6375989319)) (lf 69826438291503)) (node (node (lf 18143619768329) (lf 107215269789760) (lf 18143619768329) (lf 18143619768329)) (node (lf 8855301943827497287824) (lf 9298194924635115274264) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16846151899) (lf 127554087092256) (lf 16846151899) (lf 16846151899)) (lf 16980549813)) (node (node (lf 12819095707) (lf 109964250382376) (lf 12819095707) (lf 12819095707)) (node (lf 35738221977629) (lf 9150368779262130241576) (lf 35738221977629) (lf 35738221977629)) (node (lf 8657838173) (lf 8560289133987883630618) (lf 8657838173) (lf 8657838173)) (lf 69827243663455)) (node (node (lf 8412526040113556504708) (lf 116561655914580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 96718788228421268288241696) (lf 1008916280176803898) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66527500755045) (lf 122060555403356) (lf 66527500755045) (lf 66527500755045)) (lf 3244301))) (node (node (node (lf 1155085) (lf 3309929) (lf 1155085) (lf 1155085)) (node (lf 130304812884133) (lf 139654084034686) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698602707) (lf 108861046964236) (lf 14698602707) (lf 14698602707)) (lf 9372026984762366017710)) (node (node (lf 102814874558611) (lf 878287699444989976) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515671) (lf 1080958479038251036) (lf 1515671) (lf 1515671)) (node (lf 139103322218653) (lf 108864268189756) (lf 139103322218653) (lf 139103322218653)) (lf 8523849851)) (node (node (lf 10625756950164884652056) (lf 1035935128222482476) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100906021037) (lf 8412724196293774934056) (lf 139100906021037) (lf 139100906021037)) (node (lf 15504023779) (lf 130852622024736) (lf 15504023779) (lf 15504023779)) (lf 2105473)) (node (node (lf 26940786647049) (lf 1144030866671910996) (lf 26940786647049) (lf 26940786647049)) (node (lf 9445602264933327044768) (lf 1117024661869101120) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 132506789388489) (lf 8560280150977884684358) (lf 132506789388489) (lf 132506789388489)) (lf 3326245)))) (node (node (node (node (lf 1204359) (lf 3473719) (lf 1204359) (lf 1204359)) (node (lf 128105521225897) (lf 1117019164512288870) (lf 128105521225897) (lf 128105521225897)) (node (lf 127556839325832) (lf 6493884492663606050824) (lf 127556839325832) (lf 127556839325832)) (lf 1941739)) (node (node (lf 9731940489) (lf 3539321) (lf 9731940489) (lf 9731940489)) (node (lf 35737416622125) (lf 1080958478769815576) (lf 35737416622125) (lf 35737416622125)) (node (lf 122060220809366) (lf 8560081960708442816524) (lf 122060220809366) (lf 122060220809366)) (lf 1153054011597586608)) (node (node (lf 88521223397517) (lf 878304192388087836) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526425) (lf 9150341752166807830558) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862875) (lf 130856648556636) (lf 140202833862875) (lf 140202833862875)) (lf 114852675792889672658419804)) (node (node (lf 123708011454617) (lf 1008913530995081268) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523358271) (lf 1008916279237279788) (lf 8523358271) (lf 8523358271)) (node (lf 134705812644005) (lf 130852890460196) (lf 134705812644005) (lf 134705812644005)) (lf 141304358904033))) (node (node (node (lf 2617319431) (lf 3162443) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 1008898685172187176) (lf 1417261) (lf 1417261)) (node (lf 1794243) (lf 87970057289736) (lf 1794243) (lf 1794243)) (lf 139104396091565)) (node (node (lf 2080579607) (lf 107213926793227) (lf 2080579607) (lf 2080579607)) (node (lf 132503030833321) (lf 1008916277895102488) (lf 132503030833321) (lf 132503030833321)) (node (lf 1794139) (lf 90170288537626) (lf 1794139) (lf 1794139)) (lf 8389566565)) (node (node (lf 34636831121435) (lf 1008913529518686238) (lf 34636831121435) (lf 34636831121435)) (node (lf 1548349) (lf 1080987066475216926) (lf 1548349) (lf 1548349)) (node (lf 9371954918370892693662) (lf 8560136011600552755226) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 139104664527069)) (node (node (lf 88255274414894044227608610) (lf 1144021520219095098) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325151) (lf 9298194936729743179822) (lf 17114325151) (lf 17114325151)) (node (lf 131407277777123) (lf 129754989428796) (lf 131407277777123) (lf 131407277777123)) (lf 9482770506746634698944))) (node (node (node (lf 110512261111941) (lf 3318163) (lf 110512261111941) (lf 110512261111941)) (node (lf 11611185293) (lf 1008923973939626070) (lf 11611185293) (lf 11611185293)) (node (lf 16040714439) (lf 8117459179931387346952) (lf 16040714439) (lf 16040714439)) (lf 13503584176538181550126)) (node (node (lf 88520954929289) (lf 117660831580246) (lf 88520954929289) (lf 88520954929289)) (node (lf 1387172460931514421) (lf 8264852999531353325596) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 9224371956933029675162) (lf 108862657576996) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9298276040562678857908)) (node (node (lf 8191210140627843104918) (lf 1026927928699289640) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 33538661785629) (lf 8486313014205142695976) (lf 33538661785629) (lf 33538661785629)) (node (lf 794657) (lf 96767761055776) (lf 794657) (lf 794657)) (lf 141304358985967)) (node (node (lf 6912548903) (lf 126457260564582) (lf 6912548903) (lf 6912548903)) (node (lf 106115557171377) (lf 9150548933142830039098) (lf 106115557171377) (lf 106115557171377)) (node (lf 1621353597059760168) (lf 140752253354076) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3162395))) (node (node (node (lf 95118293082253) (lf 3309933) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 6862891440528599253016) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 130851279847436) (lf 1744981) (lf 1744981)) (lf 9372022478413690945710)) (node (node (lf 981871590655615122) (lf 878297595049787416) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 104465954029718) (lf 1080962877084827676) (lf 104465954029718) (lf 104465954029718)) (node (lf 9298167940976811344028) (lf 129754989428796) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 16980599019)) (node (node (lf 88521357631641) (lf 1116999921515298860) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115557073053) (lf 9298167911833444024360) (lf 106115557073053) (lf 106115557073053)) (node (lf 1876069) (lf 8707755003485306273824) (lf 1876069) (lf 1876069)) (lf 70927023808609)) (node (node (lf 57727649128457) (lf 131955758227542) (lf 57727649128457) (lf 57727649128457)) (node (lf 680003) (lf 138554572865660) (lf 680003) (lf 680003)) (node (lf 128108474212521) (lf 8707863110767084290118) (lf 128108474212521) (lf 128108474212521)) (lf 3457321))))) (node (node (node (node (node (lf 286725) (lf 3309873) (lf 286725) (lf 286725)) (node (lf 89464347826477860678565896) (lf 131956428505155) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1630279) (lf 9150593984532266614870) (lf 1630279) (lf 1630279)) (node (lf 9150666052579048063144) (lf 9445804931310846591046) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 918828892453732493) (lf 3309935) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16040468655) (lf 6198817661073102192664) (lf 16040468655) (lf 16040468655)) (node (lf 16376307922) (lf 8117261023746805940236) (lf 16376307922) (lf 16376307922)) (lf 132507192074417)) (node (node (lf 18143888236557) (lf 963877532842246168) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120639541) (lf 9298122869240100470812) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701915) (lf 1900648) (lf 69825498701915) (lf 69825498701915)) (lf 17114816699)) (node (node (lf 106113677910169) (lf 109964250431534) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100905971869) (lf 9298275998224501112872) (lf 139100905971869) (lf 139100905971869)) (node (lf 64328745918501) (lf 8560289137286418513952) (lf 64328745918501) (lf 64328745918501)) (lf 70926889394241))) (node (node (node (lf 1597603) (lf 3440955) (lf 1597603) (lf 1597603)) (node (lf 8560081976655523119240) (lf 139654084452478) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 876623) (lf 96766150443016) (lf 876623) (lf 876623)) (lf 1941613)) (node (node (lf 11879587985) (lf 3416479) (lf 11879587985) (lf 11879587985)) (node (lf 1369129474381430824) (lf 8412526029114077249560) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 8120885333) (lf 122055186694156) (lf 8120885333) (lf 8120885333)) (lf 2007267)) (node (node (lf 121508719730843) (lf 1008913529384468508) (lf 121508719730843) (lf 121508719730843)) (node (lf 9150449853405299277976) (lf 8264952079822667284510) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202833862815) (lf 7305631313796454940698) (lf 140202833862815) (lf 140202833862815)) (lf 141304224768221)) (node (node (lf 8265006124671624741008) (lf 1135014320561684532) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8523341871) (lf 6862999539014284247086) (lf 8523341871) (lf 8523341871)) (node (lf 1099008066820260004) (lf 108863462883376) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141304224751809))) (node (node (node (lf 10134560903) (lf 3260753) (lf 10134560903) (lf 10134560903)) (node (lf 59927477755949) (lf 1008900884195442732) (lf 59927477755949) (lf 59927477755949)) (node (lf 14832738445) (lf 96766150443016) (lf 14832738445) (lf 14832738445)) (lf 8855504637150434525356)) (node (node (lf 14429659287) (lf 107212853870620) (lf 14429659287) (lf 14429659287)) (node (lf 132504104607913) (lf 8265105198911463276568) (lf 132504104607913) (lf 132504104607913)) (node (lf 8255168603) (lf 120956614574106) (lf 8255168603) (lf 8255168603)) (lf 7852433461)) (node (node (lf 88521357615255) (lf 1135014319085289502) (lf 88521357615255) (lf 88521357615255)) (node (lf 33539064504365) (lf 9298275992726942973982) (lf 33539064504365) (lf 33539064504365)) (node (lf 794719) (lf 127553684439066) (lf 794719) (lf 794719)) (lf 9445872513900345131196)) (node (node (lf 125905692598437) (lf 1026927930309902400) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738221944865) (lf 1080966177230372916) (lf 35738221944865) (lf 35738221944865)) (node (lf 131407143526599) (lf 8781541995173441486908) (lf 131407143526599) (lf 131407143526599)) (lf 3383707))) (node (node (node (lf 7379382255801213173892) (lf 3539301) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915728511141) (lf 1117015862554853472) (lf 103915728511141) (lf 103915728511141)) (node (lf 22549364814) (lf 8560289124092278980616) (lf 22549364814) (lf 22549364814)) (lf 140203907735759)) (node (node (lf 101165808427144) (lf 126456924602470) (lf 101165808427144) (lf 101165808427144)) (node (lf 103366442524836) (lf 6641584557038233780252) (lf 103366442524836) (lf 103366442524836)) (node (lf 68725987057693) (lf 130852890460196) (lf 68725987057693) (lf 68725987057693)) (lf 141303956283577)) (node (node (lf 53328528793625) (lf 1144021519011135528) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557187757) (lf 900825489865179176) (lf 106115557187757) (lf 106115557187757)) (node (lf 141302345474209) (lf 8117414157129253093408) (lf 141302345474209) (lf 141302345474209)) (lf 140204578824415)) (node (node (lf 15503515811) (lf 963886881576763476) (lf 15503515811) (lf 15503515811)) (node (lf 141300197728417) (lf 9298167921729048674362) (lf 141300197728417) (lf 141300197728417)) (node (lf 128108608659625) (lf 129757942218856) (lf 128108608659625) (lf 128108608659625)) (lf 3211553)))) (node (node (node (node (lf 286727) (lf 3424565) (lf 286727) (lf 286727)) (node (lf 128104447402121) (lf 1144037463741677664) (lf 128104447402121) (lf 128104447402121)) (node (lf 127008023060679) (lf 1135039062526099552) (lf 127008023060679) (lf 127008023060679)) (lf 7315742819)) (node (node (lf 11745353873) (lf 3539315) (lf 11745353873) (lf 11745353873)) (node (lf 1433767) (lf 8486213926217247342616) (lf 1433767) (lf 1433767)) (node (lf 6376054855) (lf 7305631306099873546252) (lf 6376054855) (lf 6376054855)) (lf 141303419347121)) (node (node (lf 51129237069837) (lf 131954482806808) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120639529) (lf 8486529180390187106332) (lf 8120639529) (lf 8120639529)) (node (lf 69825364451415) (lf 120959567364166) (lf 69825364451415) (lf 69825364451415)) (lf 70926889607277)) (node (node (lf 123708011454623) (lf 131954482987054) (lf 123708011454623) (lf 123708011454623)) (node (lf 9298023808194401632412) (lf 1080962878158569516) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13134604255219359170596) (lf 8191147092427720228900) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 141304359002361))) (node (node (node (lf 2483101701) (lf 3350935) (lf 2483101701) (lf 2483101701)) (node (lf 15772016813) (lf 131951597060120) (lf 15772016813) (lf 15772016813)) (node (lf 1695949) (lf 127552476479496) (lf 1695949) (lf 1695949)) (lf 1639370194860933164)) (node (node (lf 97317584773257) (lf 3383707) (lf 97317584773257) (lf 97317584773257)) (node (lf 97318524493969) (lf 7822257240352062128152) (lf 97318524493969) (lf 97318524493969)) (node (lf 8120885273) (lf 140746884644876) (lf 8120885273) (lf 8120885273)) (lf 1859795)) (node (node (lf 121508719730829) (lf 1135014318951071772) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819341499) (lf 7822257243650597011486) (lf 12819341499) (lf 12819341499)) (node (lf 140202699579599) (lf 90170288537626) (lf 140202699579599) (lf 140202699579599)) (lf 139105067049149)) (node (node (lf 1859747) (lf 963877535123947578) (lf 1859747) (lf 1859747)) (node (lf 12953575583) (lf 8412553062806469427246) (lf 12953575583) (lf 12953575583)) (node (lf 57731273252903) (lf 129754184122416) (lf 57731273252903) (lf 57731273252903)) (lf 141303956250849))) (node (node (node (lf 1368199) (lf 3342681) (lf 1368199) (lf 1368199)) (node (lf 59926403915789) (lf 131953878761530) (lf 59926403915789) (lf 59926403915789)) (node (lf 647239) (lf 108860778528776) (lf 647239) (lf 647239)) (lf 1957999)) (node (node (lf 14429708439) (lf 107213927612460) (lf 14429708439) (lf 14429708439)) (node (lf 8855301943827497320616) (lf 9150593950447406153752) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16846135515) (lf 1310752) (lf 16846135515) (lf 16846135515)) (lf 16712114357)) (node (node (lf 12819112095) (lf 878300894658461736) (lf 12819112095) (lf 12819112095)) (node (lf 68723570860077) (lf 6641611585233067819048) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510338081) (lf 8117459189826991996954) (lf 6510338081) (lf 6510338081)) (lf 9445872510601273245884)) (node (node (lf 8412526040113757855906) (lf 1116999922857476160) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 70922862469153) (lf 9298167918430513791028) (lf 70922862469153) (lf 70922862469153)) (node (lf 1044962122311188646) (lf 129755660517446) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3326217))) (node (node (node (lf 7379454317793767399556) (lf 3457383) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130304812916909) (lf 1135033559599251558) (lf 130304812916909) (lf 130304812916909)) (node (lf 22549364814) (lf 96766418878476) (lf 22549364814) (lf 22549364814)) (lf 140203773452463)) (node (node (lf 85232590957989897477251082) (lf 136352529252472) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1396149973103722518) (lf 8486258964412544385052) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 12839492374438441861148) (lf 130853695766576) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 136905574121656)) (node (node (lf 53330676293661) (lf 109964250415148) (lf 53330676293661) (lf 53330676293661)) (node (lf 103916399665309) (lf 1008916278968844328) (lf 103916399665309) (lf 103916399665309)) (node (lf 140752589668512) (lf 122056528871456) (lf 140752589668512) (lf 140752589668512)) (lf 1153061709118423230)) (node (node (lf 1384489) (lf 131955624009812) (lf 1384489) (lf 1384489)) (node (lf 7121298999747529801888) (lf 131954818678848) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 136904835915977) (lf 140753327095916) (lf 136904835915977) (lf 136904835915977)) (lf 3195173)))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 1204357) (lf 1204357)) (node (lf 128105521160357) (lf 1135032463510175844) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147913) (lf 1117024664285020260) (lf 128106595147913) (lf 128106595147913)) (lf 16040960235)) (node (node (lf 113261375783046) (lf 3424633) (lf 113261375783046) (lf 113261375783046)) (node (lf 16040583343) (lf 8264898033328603856920) (lf 16040583343) (lf 16040583343)) (node (lf 122609976631495) (lf 6936714439023520940044) (lf 122609976631495) (lf 122609976631495)) (lf 1085498367919587504)) (node (node (lf 51131384602653) (lf 878294296783290396) (lf 51131384602653) (lf 51131384602653)) (node (lf 12416622745) (lf 9298275991627431346204) (lf 12416622745) (lf 12416622745)) (node (lf 105784551419033653416149022) (lf 140750776959046) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70926889361469)) (node (node (lf 123708011454621) (lf 878307492533633076) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362592315) (lf 9297996777246626889772) (lf 4362592315) (lf 4362592315)) (node (lf 130307497681061) (lf 120957285662756) (lf 130307497681061) (lf 130307497681061)) (lf 141304358969585))) (node (node (node (lf 11074117765) (lf 3547567) (lf 11074117765) (lf 11074117765)) (node (lf 128655344124076) (lf 1134992877669023772) (lf 128655344124076) (lf 128655344124076)) (node (lf 1695939) (lf 84671522357256) (lf 1695939) (lf 1695939)) (lf 139104396091621)) (node (node (lf 14161207443) (lf 3539327) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849681) (lf 8486340027006813945880) (lf 132503030849681) (lf 132503030849681)) (node (lf 8120967193) (lf 8781541968785162420236) (lf 8120967193) (lf 8120967193)) (lf 8121131109)) (node (node (lf 990895282853224588) (lf 109964250300446) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819325083) (lf 9150422816960100646942) (lf 12819325083) (lf 12819325083)) (node (lf 8265145767599913156766) (lf 8560081968405024210970) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304224653533)) (node (node (lf 55528894308389) (lf 131954483085370) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325179) (lf 1080987067548958766) (lf 17114325179) (lf 17114325179)) (node (lf 13208337187768711561254) (lf 108864268189756) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 9482770506747171700960))) (node (node (node (lf 1188972292462395396) (lf 3342685) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11879686285) (lf 126457260146790) (lf 11879686285) (lf 11879686285)) (node (lf 7449731143) (lf 129751499767816) (lf 7449731143) (lf 7449731143)) (lf 13503584176538450182222)) (node (node (lf 2214797335) (lf 13422952515) (lf 2214797335) (lf 2214797335)) (node (lf 8855301943827363070096) (lf 1135039057694261272) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14967070875) (lf 96768029491236) (lf 14967070875) (lf 14967070875)) (lf 16443547861)) (node (node (lf 14966579355) (lf 954870334661230632) (lf 14966579355) (lf 14966579355)) (node (lf 68723839311925) (lf 6862999535715749363752) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510321697) (lf 90170691190816) (lf 6510321697) (lf 6510321697)) (lf 14093889002893577404478)) (node (node (lf 8412526040113757855876) (lf 117661167542358) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 96718788228421268019740704) (lf 1117002671233892410) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 57731273498665) (lf 127558113624156) (lf 57731273498665) (lf 57731273498665)) (lf 3260685))) (node (node (node (lf 1206980094170578948) (lf 3178861) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 130303739076749) (lf 1144052853481914492) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 120955675049996) (lf 14430134419) (lf 14430134419)) (lf 8855513644349823500462)) (node (node (lf 102815008776339) (lf 878288798956634136) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564839) (lf 7896017197248293535772) (lf 1564839) (lf 1564839)) (node (lf 139103053717661) (lf 120958896275516) (lf 139103053717661) (lf 139103053717661)) (lf 8389615675)) (node (node (lf 10625756967207516225564) (lf 131952938418187) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100906021021) (lf 8486511172588747358248) (lf 139100906021021) (lf 139100906021021)) (node (lf 15772475619) (lf 140748226822176) (lf 15772475619) (lf 15772475619)) (lf 70927023841401)) (node (node (lf 57727649128485) (lf 1008923977362178134) (lf 57727649128485) (lf 57727649128485)) (node (lf 9445602263833815416992) (lf 131955624050772) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 132506789388457) (lf 8707854103567829532742) (lf 132506789388457) (lf 132506789388457)) (lf 3375401)))) (node (node (node (node (lf 1335431) (lf 3506487) (lf 1335431) (lf 1335431)) (node (lf 128104984289417) (lf 1135033563021803622) (lf 128104984289417) (lf 128104984289417)) (node (lf 127556839325832) (lf 76974940848136) (lf 127556839325832) (lf 127556839325832)) (lf 16846282987)) (node (node (lf 10805715085) (lf 3187075) (lf 10805715085) (lf 10805715085)) (node (lf 35737416622121) (lf 6862972505321892069400) (lf 35737416622121) (lf 35737416622121)) (node (lf 118211594469526) (lf 103363488743436) (lf 118211594469526) (lf 118211594469526)) (lf 958563)) (node (node (lf 103914654638235) (lf 878307490923020316) (lf 103914654638235) (lf 103914654638235)) (node (lf 16711688377) (lf 1080958479172468766) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195679) (lf 127558247841886) (lf 123710025195679) (lf 123710025195679)) (lf 114852675792889672658419772)) (node (node (lf 123708011454609) (lf 1026927929504596020) (lf 123708011454609) (lf 123708011454609)) (node (lf 4228341807) (lf 1080987067414741036) (lf 4228341807) (lf 4228341807)) (node (lf 134706081079461) (lf 140748495257636) (lf 134706081079461) (lf 134706081079461)) (lf 141304358904001))) (node (node (node (lf 4764803079) (lf 3195211) (lf 4764803079) (lf 4764803079)) (node (lf 33538393350181) (lf 1026913083681701928) (lf 33538393350181) (lf 33538393350181)) (node (lf 1925315) (lf 7305631303900850290696) (lf 1925315) (lf 1925315)) (lf 132507057627309)) (node (node (lf 2080563219) (lf 13423370251) (lf 2080563219) (lf 2080563219)) (node (lf 106114751766673) (lf 131954818351128) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376104027) (lf 96767358402586) (lf 6376104027) (lf 6376104027)) (lf 8389566549)) (node (node (lf 52229017165851) (lf 1035935127282958366) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738222026805) (lf 9298167906335885885470) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371950412022486253726) (lf 8707709964190497603610) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 139104664527037)) (node (node (lf 88255274378863047984037892) (lf 109964250579008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 900822192135553076) (lf 1581121) (lf 1581121)) (node (lf 128108608643271) (lf 130854501072956) (lf 128108608643271) (lf 128108608643271)) (lf 9482770504547611443392))) (node (node (node (lf 110511187435657) (lf 3514795) (lf 110511187435657) (lf 110511187435657)) (node (lf 15906218149) (lf 131955757809750) (lf 15906218149) (lf 15906218149)) (node (lf 1695943) (lf 8191246156226359771144) (lf 1695943) (lf 1695943)) (lf 140203907735787)) (node (node (lf 101715631349897) (lf 123154966773771) (lf 101715631349897) (lf 101715631349897)) (node (lf 1387172460663054372) (lf 8412426952121298173980) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 1810525) (lf 120957285662756) (lf 1810525) (lf 1810525)) (lf 2039929)) (node (node (lf 1318945) (lf 1035935127954047016) (lf 1318945) (lf 1318945)) (node (lf 68723570810925) (lf 9150395800859894513704) (lf 68723570810925) (lf 68723570810925)) (node (lf 8657838113) (lf 8117360113933724549152) (lf 8657838113) (lf 8657838113)) (lf 141304358985951)) (node (node (lf 6912598055) (lf 16107765955) (lf 6912598055) (lf 6912598055)) (node (lf 106115557171361) (lf 8412724206189379584058) (lf 106115557171361) (lf 106115557171361)) (node (lf 1621361843598311464) (lf 127558247841886) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3195163))) (node (node (node (lf 112711552868493) (lf 3342701) (lf 112711552868493) (lf 112711552868493)) (node (lf 61026184060967) (lf 7895909108658213191704) (lf 61026184060967) (lf 61026184060967)) (node (lf 6241820755) (lf 5903651734897633214476) (lf 6241820755) (lf 6241820755)) (lf 132507192107241)) (node (node (lf 981886983952629915) (lf 878304192119652376) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515577) (lf 9150395794262824747036) (lf 1515577) (lf 1515577)) (node (lf 9298167940976811278492) (lf 140750105870396) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 16980599003)) (node (node (lf 88521357631633) (lf 1135014320024813612) (lf 88521357631633) (lf 88521357631633)) (node (lf 139101174472877) (lf 1080989266169593896) (lf 139101174472877) (lf 139101174472877)) (node (lf 57731139264549) (lf 8781541979780278698016) (lf 57731139264549) (lf 57731139264549)) (lf 70927023808577)) (node (node (lf 89462576903014139050622984) (lf 1117010368419266646) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 811075) (lf 139654084493438) (lf 811075) (lf 811075)) (node (lf 136905372803273) (lf 8781650087062056714310) (lf 136905372803273) (lf 136905372803273)) (lf 3522857))))))
set_option maxRecDepth 524288 in
private def p28303 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x68c07f8017062e08b40eb40bf81de03c405f87e3028913f6770840f157e0f842298429084e109421a81390a6205440ab855d1aea35cc6928d6309fa04341288d711d5a01ec31787d10b0a227c6ab87dd01de0ca41498ef5835208ea770cabf08a61504219842f1dc2111c65687610a760544779c55d19193b8655f8541086610bc77087610a760544778c5530e6b15746b647298ec214ea373c7290e6a1ac225dc6cd0e9d0f862a08abf081e10cc21784bb0ec214ec29a815102b2056c24b855d09fa014403a8541086a10bc6b8844b0e761b9c209867d084609f4146808f052a357417e83e10f760c8c1928065006a355c427c1f71c9d1b9e21a84330b8e172417e83e10f761b9c35883330e1513f621a842f0d0a170433944bb80a2154c03a833d157e1dd42078453084e1504219842f1bda112c39d855d1aea0f9c0a8812d0a6e025404d81a309fa123405380a304fa034c23e8db118b209240168e4d00f21f643ed885d105e21f4403884f0c6218bc15184bb0d6e07d40fd86e31136225444488a710ca22942c786a10e413bbe12d8eed83520742756c87710fa227c42e87dd0fb23ab2773cee700f13bae38d825102323ba63188e2700f50f6e1ed83eb05f93b9e71386309dcb1a5c0fe8b729dbf154c2ae8d829c9b00b40fe8e4c957f113c2288453085e378c6e58051157e2fde149809a957f114476f844f1b9601442298de3085e3b9404b8abf0d121a146d58451081e37842238ca70492113c6e58051084e15042198431085e15746b7814d014605fc6298423005a01e420887d9093a2174239887d09fa1c343184abf885e11442278dcb00a23b9404b84531bc610d421886770b8215746b7814d014606142118abf082212cc24e847317ed3b9622884530526378a771c7c10cd21eea76fc451089e372c02884531bc6103c217844b1baa155c6b7809f16070a4c04b440f889e11442298449088a3b7c2078ee31bc637546e58ca700a21a042ab8a591ade0a4c70c814902fe35140878b029dc73b7c20784450a8210d4219842f1dc21a043b08a590a76023c33c4edf888a154c2ad8ddc881f1114228840f1dbd3b7642e8806881f11142278541086a10cc2178edd1dc21a043b0853b0ce6103c6e481510aae35aa770c4530aa6376a76fc5531ba93b7622284530a8210cc21785370a6a1d846ed855702a235d276dc1510a6d3b662ad85470aa6382a76bc449011139062228e409dab01a4033832101c53b4e0a6814f05f93b460ee8e0c9d9f155c238453d90ba21f229cc53d087214e2766c6670cbe110a765c0cb093939c61db8e709d930dd438087469d8f0c5c1754ec58ac613fa761c0791d8311a475fc7db105e212a75ec3b107e13aee44887cc9d130c7c2ff86f0915b3a244564eb9914221e275bc3251c693ace3008eb29d6b0ec43cf83f4915f22bc4564eb386461baa17cc2f907e93ac60cb83f29d5f064c1f94ead80ee00140764eab9c521f42754c60509153a9e239849e9d4b216444f8840906b20d441b88aa901f22644074823915e208a751c10f198517b62f68ea183c6173a74fcccf18e63a760838cc29d37164c3584e999cfa0b7274bc3231cdd3a562fd86ea958b0e840748311017a2b12749c6d10c6e1d12748c3230d9218043754e8f877619da73fc6d11cfd33ee2fb81d4858f0c6c1d882c707e12b160a187e385de2b143f14815823233ea3e2c7c510293a3637d876a9d171b541754e89915e224a3fec8890ff93a1e27280e9198d3a1641988979132225a741c5f50d393a0637d87469cff18dc3a34e7d901a225273dc2c30d3939e63e988a10fcd3306660810f19ed39de36a87489ceb1f1441a486f911221ba445c6cf06321baa3e3c7c711161a8a739c5750b9d2036453880c9ce31c1c3b748178f8e205c17747fb91321fea434c8af10d139be36486ea9cdb045465d4e6b8db20bb2669c10f020e334a734c7070d61399e6d787131b51399637b832a9cc706d41004e618df61db25b6c61d16b306a411a474f88e6121a3a5c4d101f916a63a786a50e95168e186830716b10fde0f385790b99039e2d186a70b51038607382f501c10fce1fb82f107e52dae5b68b690efa2daa72fc6d70b4121d61d8876e8f871f0c43a4e5d84ee112401b8084959f0bdc1f84acb863e1bc2140c28105de2004562c8991035104e200841289170c8c3784485890a1aa4245422b84d20212113c22705e608aa561cac3158a2b2c2528ace9cb70c943784e59864a1bba561ce57158e129c5614e57895612c45604e558aea1732729c6cb0dd139460678531077a1274356876e9c9f00c41208e4d80f20a8c725c7d31142200a724c095012e01a403380cf07720c8470e4e478fae391644288549c8700bc0fc80569c8318742214e3f8c2e110a71ec2650c8d1fce42e87f29c77134c35847f180621fc403cc07100f138e60fa8e37807e015a71ac6c90dd9291612c8a449c670a1404b4e31863a0fd241cc89f107138be177880b115e205a716c21900d1387e1de86fb1c3d38ae06e82fc9c53227c3ee4e2790fa21743ec47f1837e1f5444887f09c4b16143174e2389c61afc3904e21872e0d041954e1f8a4e1e4c3b74e1d83c60bf270dc3b70e0e0cea70cc4650135385e3378e1583d21742709c07d04f5384618081b906a60b6a707c21d041a0bf2706c5730b69) (q (ReplayFast.packedGroup 6 0x3c746594dff88a611446ff4f1d878e01ec78cc7d90fa6217445088070fce0a9413e8f118b72026a429c2990162114c6e8804517ee04c60ab813087c3214c1f08d4090a710a44298cb887c310a4212876107c12fde2268bf69e0b135430f84429dd307f402b4ead804a110a703c4d701fd371e0d7823a8e5315943944dc3865208da6d0cdfd1dd637ca6c0c429084e32e47028eeb1bf531762148427184231847758c5c9aff1d8433c47e9806e1fa26b2c4050d61354612e8b58991f06a41194c3f823a30fc0414c85863a0fba632c31b07e130fe21980fc987309f41df82a494ef007c78a4a6f8852109c7018cb71dd637e243ec017020121b663a811319a121561238245196920b641787da8b7304e4436453988523c4206ac53908a203540a88d1081ab33d42298d9308a2113421480d51af6370c1e3887910fa228442e88030fb20a9413e85b918be011404b809d1e2232ca2dcc0d508a235ec6e1887b110a21542dc8df3078e114c6c988791142200c15487e71bfa14e409c8f1703ea32cc6d08447006e05cc08287e984ba02220b9c0d902e5103e44287e881ab03542298d930a7204e40ab8c65081e0f1c4168a77021229ba53bc44d084e354461c8631008a027443c8097114209f440182a494df11342138a6f0c623184022809d160529be1e38a76905b0f1c29c813908a6364c14c882d02260424642482d8852109c4168c851dd23542416c429084e20b43188cb510a701ec53787d2905b10a42128877113e1f74077829310030ca40a2c6210476051411b440f88a6364c29c813902ae31942268429084a359461f840f008a0a4c04b809d191e043475643639142214a06ac53908a6364c21380d50c62344a141c2a5055209f40fe8e010d0a07ee310867881ab055c09c887910f6228444287e7100620b466883c7054a0aa40ed81fb01aa042466240d582e60d8c06a839f1036226440082829037206c1774d538c4208ec013844298cb114c2138e031afe354c31883c7021229de43c8a6f91421f9c436c55d02ed16e62128f1c8a7333d42298d931e3211442268429084e360478d85b918c2317c6318c651b8e15943b08c5d0a7614e477584d31842027c04a804d093d16e66c084531b26114422685b91e0a37f46ff8f171966027c3adc293013116e622984511b263c6479f8299089a109c7038e050b523ce4318809f10f2026453988a104fa1a7433286691006174c5378a77054a0a8c0ee85b9073a1d6c436889911653c162298d931b0211342b28f05013e02641498d149e0b114c2268f051e5222843b087cb0a7611047a08cb5005a3d0e149809b0cf200e4342805703fa38027a0cf1719453cfe2268dc51e523ce46d18dfd1e2e32ca79cce051e2e32e2794ce031e2e32da6e2c09f1e16005404a4d8188a6364c78c8451089a109c2128d8100ea3c7c6e28f2918c2371c3188f3918b937162288d6b1b8a370c43c88a11e7b210c79dc55d08e137166b584531b263c6421384251b8a344c318887b110a215479d8f1d1bf53cee21384531b26344c3188f3b089a3cf43b0853b08820f1c226842510f221ec45088851006215415282a904fa07f433c86851bea3c762ab8f1c9e7b114c6c984270a82344c3188efd90f2228477e4f3b88a6109c2128e031bf218c479cc557022e3cde43d8e4509dd37166b583c708a6364c78c8d81089a109c22384cb1b8a381c702863110f2228440182a504fa3cd604d80211e6718842214dc5889a37143b08d149e63132c29d4d81853211346c083c71e0a228440182a504fa3cbe04c809b1e5b01140584f05884e21e43188f049b8f317c6318c651b47132c3b08da29b031144229844d0852109c6c08d7b1afe13f43b08d791b8b132c6d1c5610a75364e11e8da31b8a371c1218f2b1b25368e11e823f048e368c7018f2b852618845ac4f29991e3c7c61f4f278aaa11c2791c5631e453c962af84709e47111c09584cb0a7613ec27f87671e431b4c3a34f1f808a027404a4f1d822e13ba78dc0450146025278cc4271a2618c443c88a110863c4a78bc02d1df53c56310823a9e27156c2384f05996a113421487d31e0a01ec0228113012a028c6be4f11822601ea787c4d701f93c363ed8f07905e212c2384dc3884e37f47838dc29e17111c04f8f098256020a6b2c4271afa3594783c2470c613c163e98879084e18c46308cb51e0700b403c4f0188e20aa477fcedd10913bf642184709df7109c7734ef98a8202fc27f4ef78d0e19da770c0770fa21f4c44f88a10fba1f2c076800d00ad02fe2ad80be9a4f029c55fc28d012d02fe55f80bf08a2114c6f88de51a4e15746bb4d2780a210bc0a88bf6957f02fc227855b1ba51f8e01680568ecb0cc407f44fd9afa3bac647440f82a2055c69340bf817e2afc22784530a8210cc2178dd10ec214ec0a8855d1ad50f866518dcf086a10bc19e825100f61f4444f87dd01de0ca414982370cf208ec3448145835209ea05fcabf08a61504219842f017e14dc29a876102a215746ba40bf9dc201d4207844b157e12641f0845108a610a421384250a8210cc217805109fa14ec04a809b0ec21d9413e8ded1b7e15741288d75014e028c6d88c59005a01e43ec87d110ba227c43e88070fba18c431782a3054a15f40f781f503e207ec1df83c1068a0d6c6ce828f05fa02fc6a581210e96) (ReplayFast.packedGroup 6 0x113c6ff482f88c2368a415c83710551ffe41b87fe9037226440d47f5905e1fd2216c8a108591fbe45087ee8fc3217c3f0486591122192429c8a710a5220645388a490c7229c4314825914e209242ec85d117521ce44288b890b32244439484d9122213241dc8911075207e44f881e907f227c440483d913e2162351c88f0d4510b641f842c903f20f421642ef903e0bba40ec81d05dd206640c82ee9d131ec47444ecb88ee3b2a74ac3231d290b1e3cf82c68b470c3c2d144158802105223dc40308f538463628e1088231004208457b880a15ea14ac46505293a463d18e9096db097c5b64f11814e0a140a4809908762d62784c0a71e0f014422f8e3290b7221442d4231804608c40804ef984a62d6277ac25303a13bae22e84429b27133c6c94ee1885e10e427d4edb85120bf2443c85d110d3b561298285035208cc5ac843b0c4a321c04c4ec58ea6196a701c4630996158c76d4abf88ca2afa056c0ad088e380a702c7010471012602380489c07095c0434df780e237da6fdc0a91bf5012602482fc9c03111c7844dfd8c1a196a6fdc447025637e601980829bef00b46fb47cf905e1f3a6fbc0770fb71f6c417884b08d537d6090874a80df1534236406d80da00540374dc78c420a1c11a4dc18e3613ba6d0c03f0fc5075e01f8c38839f075c00c81ce852b013c14a809682a7054c17e4d93899a1ac26c0c22d0135088611082fc9acf0c943df482185de20dc41047df91421f7a691c25d1e5533d63118dc699430bf4027828f0135322e26b815719e932066918c8b1902042c6504d239a46041c08a8d3a9a47359c0878d228f971f2c3e9c8a10fa535f60e382269af703640708a2e9af3100c2214d4f879e33fa694cdb90e26370268bce1b047534564e289d30efa273a689c6691aa533d607e801d012932e6382876e996f00b40fe80791c960aa25c4c02d1dc12e1e5c38b7d0efa2e2265ac22f08850a4614882fc8ec71d8c14b8678990f0ed419d4c7f98fe044c0848117190d32461498e1898ff324408c811118fd3246648810d1a5125a64a5896d053e25a243cc427084a1c6c43c461f8d56187c2e7867c996701f446a4cb18ab213ba630c3c7054931763e988a10f9630e606c805497ef18943584a6f84ba28ce0d482389463368c791488d8c4208da404c82f101121e679b863090db07f471b40d5889e035242ac27b0526188477a4853911a1a8a403c01d02051fae149862110d91f9642f87e48fcf030c76a47cd8a961d6e06c817489fb0d8c42140d581aa33d21edc8791142210a141c7bd187219e20d3cf0d00f1016e44887cd00b3016c000805882e700e402b41318352074a06ac13101aa1134229845102e61d6c14184fd0e1a027c0a88099012a013c02683db0e36380c0d38e0487b705446fc8dfb034f0f6c14b85650ec21eec0d3832505f91d6e6f9871b1bf90a0e06a817309fa114c6c98131089a1f9c09c81570eb635f46fb8e031c0a0f1c2ab81170ec20a4c1f087ed0fd6318442e880705051d6e38d8d791a9e04242ae875a8fdb011404e80968fcf03540b984fd08a6364c098844d1e3e1f9c6be8df71c06381463083c70ec21fb47008685089a200614981fa8fdb07f41548eff1d9d1f9e38d8d0e8fbb132c762417382e6214a3adc3e11e0e1fb229cc84b085320bc3f6417388a604c406a870d02e605643ad8447089a345468b84cb0ac21d8427c8ea70a6905ce09884cb02e6111c22682931e6905ce2298d14826303542268429084e21540988a3108a611440b98a6f09fa36043ee81510ec214e478d844118ba00b403c87d311421f2c3f38eeb1e851f9e2268293013619e401c86851dd237d23eec429084e368229cc1510e5113f638a87171bed05ce06a81311462215414c844d085210942298a6f09fa0f1c08985390fb21f443e9885d113e228440387dd0fce0a9413e81731e5e04e40ab83e10aae353c40080ee946332d438d8cb089fb10a421384fd1af10f861e381768263035409883e110a521b611d801f01350f8622983e10eb71c5468943e1889a054468a8da31a2d04c6098817390aa11342288d7b19660f1c29c81130fb21f4c42e88a1100e1f9c152827d07c2025c04c8045027205cc62f45b986260fba1f0c4511af62fdc659413187c2215414c844d08a621b42dc8d7d196a380c1e385390fa622843f38a31016204c43ad855f027205da518cd7d078e215465a85390fb2217440382a504fa1f4c45087e710da11340228f108b730f8406a8715146204c6436845310aa0354386844d19a204c41e385390fb21f4c42e88a1100e1f9c152827d0b720262518c0d50e2a114c1f088550e1a0a6422680b1008a33445188131899632e465b85611b4604c427f4a31878e21b42268f190a710f861f0885388a2372a1f0c3e110da214c51a8d6b05320f1c51883f30f6a1574519485388a621542268d6b078e214c098875a90a711342148cb700f61f6442e8807054a09f4098809887c30a6405883e110a52fde0898f2890a721542288d7b1966044c78e43e1853221b442980b1008a10cc42a80d50e1a113421483e11afa32d41e3807b1df21f643e9885d1142201c3f382a502ee09f409c809a87c3114c14c886d0162011406a87151ba22fdc09c81571ad60f1c42a83e090a7215408288531e530a640588f1d808a113421484511af6))) (q (q (ReplayFast.packedGroup 6 0x42163409032a1071f6c03d50818b26364a83fc1af1b2541f60648028a0f71bd48238721110222c283cc58516e13f5e2a38c9788a211ba53ccae115ba12dc53c4c078492090c1238c96980b1aec7eb4a7b95d612dc53d4a99896e2a62601c36119e5300622084330112006411c4adb854a035476e8ff295872b8c56c834b15b522165618885180212b42548c049803300c2598c06910b12d444284af180141de3068453103d41d609c848d0a3541ce124863081db043c26180eca0e312fc228842ca0df154c234506d820e092403d506b866e0ce43b64229864208a2834c4651e35419e21a8433066241960809063804608e2830c03f0815417e03380690186229a7a2c0331e8a1fb282ec3310201416e23287eca0b307742eb8202a0af07340e885f3111519363b8876b05e21a9437646458c8a10d432641e58052079417e46fd8dfa1bfc2215055874e1d5a829c297029e0262828c417009622e27f8c0310b0a3fc2827c6211df1413637d87930e89412e1d5833a8d7f1afc2748720a093014422f8096a08f1bd43ab50459ada1c4c6b950438f220eec3348e60a0831dec81fc39d07a940f63318770a0770e6c1ea5039870e3b1a81bc4671d4a145281ac84508d540ce30b8648a0631bec3b7502f89961184221502d8062093c03c502b8d06119433b502988a611aa813c03f1dab40940aa488f911e3b52812cff91131408e08a8ff71ffd40861de8772a03f1554233501d8c161c34324501b903e21dc318422b806e08aa80cc7fd10213de63438f789feb132c7fa50178242405626884faa027110427d5011a01e3afc7ff500f805a403608a8076a0173aec0eb50098f9e11a2803c46302a20252802c1510349400e3e99003108611a2801c03f0fa21f5441c8ebb081612b402a500187da0b5a7ffc55708d11fd63fa887e9ffb21042334ffb805e3edc44c87cf8f9e212a7fcc83b10893e4630b8683051a119414a8f910c8d3fde75f80769feb118c29b4ff3909211aa7f8c62f1c4e01e27f7c02d1fdb226475f80789fd7130c2164fe982a237fa0b1c16305493f9e2b084fe9fcb185c33c4fdb8db23f6a7f1c6211f2d3dbe2248f6e9fbf028412b8fde9fc3056404a4fdf850a021404b8435003e08d27e4c4d51f913f76410889c9fb7072c1744fd99e3e0ee43f648a188be012c20988a108213f160198fc49faf0c1c3714fd58f8a0b6a7e9c707076e1db27e8c46302ae3c7a7e7c8810e3d3f3613880849f971b7c1934fc98c4a110a3f3c7e700cd3f1e12b80889f8b02ac12b80849c67111432344a1819e1282260c0451c650886260832c841f083c1104f6b814a0a147b54fc3899639027e0c459103d3b6e04a8edb012d03460688291851e0a427dfc15902b60bf276dc3b91db53ef623b849e9c670294719482b84fa025a351c82b0d453eee09f84c901d93c8e026804f05f9055622b8f2282a705540a94f8b88023e2a7dcc60d0c5d3bd60d48ef49f6f07e471b48b988ba22e27dac235003202227d9c0330152020a7d8c44904ee00dc0444faf848201e27d6c1af0af53e363678f8c9e8300d47a04fa3891e3e8a7d5c701190d3ea60a884631e353e9e0518465052a3b4c78d4fa581460114581c4651605349e2328d269f47115c2d684088c33186c30c86b09f2b11147ca4fa1835e16927cfc1cd03a2167c1754f9d8e6e19227cdc5ab0ced3e666c986b10c36110a724c4650cfe185c2cd8e489f2f0a4c11d4f958c8e192c39b869a9f271734357849c9f2339cc33b4f8f84b2191a78bc61708ba19fc78b4f8d86321bb27c5c6171dd53e2612081f51ee73dcc6d04f8786320baa724ce491ee93e1626784d106753e0e12081f50f973c0c3e587e29f03187412c82349eff003c3f84f7d8292026a7bdc4d90d613de60538dff051a0a540a7814d1da6383c1f482d49eef0a4c5b64f75888a190c6bcc73d0e56364c6bc86b09ee71f2c7814f71889200cc0548f6f84ca02127b6c4651e3d3dae12c821f0d1a0b427b4c4451ecf1cdc3214f65876e1c1c3b94e9b8b323a6a7b1c42f0876191a7b0c86f10393d7e13e82a29ebb025402682fc9eb711cc24e4f598c2e19fc3234f57850a2db2078c4c301e138ae06f8e2a9eab20b403b4f5387660cea3e4c8390f913d0610c80648e531a1439487611e813d463848c869e9f032406680289e9b121c2804f4b8b0a17727a4c02f03ea015a7a3c4651b8928c62308a309e8b10bc0414f43806e3d0a024c04900c93d0e12e80809e8311043394e4983563922057c0af043e0b5279fc45f00a209f404d4f39898603ba79bc82b116d3cd6318842b09dd3cbe00c8234802738a4261801301d93ca671484c301e2004e009881e9e4716b42064f1d805a01da78cc45d1e2f170433b4f1184923c0a72bc45d082139262ca85bd0af537fe053828d08ca02626fbc43b0469368e22f80510135322e2e181ec958b123c20548bb8ac6132c230853a9173170420948a78416086c17e48a588be014404a47eb88ca1faa450c0451c91227e2278df69133113c235489184923c5a0b0c1611589223e1298f108ec711943b1472988c21ca2444c6db090d221625b8e5681e701cc07940eb80e603aa078c07301e103be03980ee88130fec204440d87f61032076c07301d9102e1fd840a80ef01c403b407b80e201ea400c4651001217e2318c8a906f) (ReplayFast.packedGroup 6 0x46c620c8068a35f09bc8954f99888a3e628c3c42f230d46b63478463051a185c6bf51ab88a246a6264881e90af1a3442b40ef899204fc07751a78c3a0a1411b51a58c3a0a1475651a388a6342a705c54f0abe382a8d0c45100dd467e09c87510a313dee10a806489b7136c7bd4f5384723d4c11a40fb8c3a03ea8cec843192d466e7608076a333118c0a88098a32f006c01381cca32b118c04d42e185c2073a8c9c6a50d561692815d19108293d767698f5c819b0a34232861720562afc33c82d105a6026406683bd063638728c8c0cf05f9463e2e0902aa31b11143a1812d0fb941f641f88409d8b116476248a7808a229c02e907ca3171b442d251898ea629d28acd1591081038e06180e2a2eb029404b420b8146082a794c0731e51004e0398012a2a71af48a95143889e3ffa7f8c24f1fe1407e229901e8e5311843944ac5860e2b12447c0a7111d40ae146902aa283097c8ba432f84c60cba89bc307228530fe04f8c3ea2230e7489b50c18d764302858c25b21613d1604e8f44a0a711948294ed18bae3b4285bc447222140e61bd91409f5b187485b46238c463eb2753c6d52071031e0638ea69d2b1b2c74a518788761922895c4452255461622d84011f85460e268812109fd460622287430c3a1922831c4bf0a2d1966306865881f70cc483180faa2ff3a9428c517d8db216828bdc2871d593a3e7478672a27b00d489e5179899203ca75bc7a51d6d42be22790aea2ef052c26b811f01f90cbe30e832f046d45d601a8219035245ce2cd81d0a2e30c94376516f9ffe3afc88e516d88b6110a8b5c0fd087202528b4c67b0a3138ce30e8e329f8311447e051678f8e228c3905165888635962018d6484ef09dc325516381422afa8b0c02f03ea435a8afc6cd0dd106fe00781be9def188477b515d805a456e1279102a2b30fec25f8455103d455e01f8670a02b187411a4f51888e405207cc0f91ea13f062a784689e6f11cc24d4e7d897e3f0230fc045014a2afa19dc61f067519ee1d186f906563cdc3ab46758cf610ec33a4ac5a28639f4602467188aa2b12336c66d0ce2110a827c287209d455637b872099031b1416e4c7f98fe320236dc6db1d8d454e1ac862d0e3d454635b85db229f0c3c371514d904639928a5c1db0401452636082dca28f39d41ea51458c02122a8a1c6bb05b5450618982e98daa0ba289fc7a7063e38d2897c12d225d44f610881d0a2771bdc196513987761dc289bc77b226b1bd43ac51338916074a898c72111022252897c73b09fd1d3e36d874e8ddf1b3c18c86eea25b0c6436782e8a2571d0c32451298802100c84b512791c600a275ec31f0f363af261fc149023a30fc041801d085e0252892c31d01c5392e1548e4b00f5448e3668e5886430c8417e512186fa0fca850d0a100f5447e77f82a4a23b045403d511b8526416a88cc03505c208540e651178a8214ea88ac2a306120a926decdbd048a32aa889c23f18c1444609790f2a21f0494044510d848a046403d510b80ce180c0324faf80623eba884c23d1e55441e268905ca20b00b4881c07922031f4c4219028a1ff1d04358476589a2049c3b250fd83ea090415450fb83ea0a8a87cc23f216543ce01b90f2a1ef098404450f5887e19f2879c273011143c63e78470a1df00bc0eb50d7807e435c44c42e7862e0b9a32ec05110921974443842b0cad43b60258068a1d7123420a50e9808a3d140be8092a1cf114c2aa8717203e13f627e84eea1cb17d407350e3851a4122797c2850125095e12b8f2ea1c31b3c76350df8762118c3b850dd803e0fdc2094fb7805e3eda2bac5750b95436e11990d98046040286bc7cf00ad38de23587cf0fc5368644c87cf1b410a061cc828082ab00fc71b87c902a9082e022821b04163b4c04950d5888e04946fc4147816a051c07e50d384c243460948080a19f045c1f048b980a222e2723ce4700f5433613a861d2161432e2ab8f0d201d43262cf85970d61431e23180948cbb117c4248841110e20f428c85150272123404d841504fa16ac32e50c58136063404b4c978a86325a05fc46b017e11c2861c45308a2378a860c30705bd42fe1d08820a17b15cc2db50bb86fe16a277bc28d1ded42e6229846c9d5b0cc411b433589b60cd475650b784be28ca7efc617088a40bc65c84429e5f02841428f2f010a005400c8df7012d3cbe142842f086a3cbc7ef50b5889209e404350b3878e0aa22a2c1170a8a12fc6e050b183520cc411c50af807e1032856c24900f142ae213824f0c5d42a61248efa9eab033c24e48578b36191223dc4ef1eaa215a05cc4d7092e02e423d509b8aba036484d8470a14f027c852c15111493aae7558076a1470f741674abd8a462af279ec7d31e79428675f8898a02b049480a4185830a14da237c55b08dd31961628c64826304c413d509f908e11a284ec2b304693bae2008eeaa1371f3c02c509980a2117c2085097818e127a84ac86311293ab67568100a12704e470c5091857e0fca847c55d08d12e6e301822680b7016c3ea4b9784ba02125c9c4470256021a5c8c527077a1dc25c6c447025e0222526ca4d14a20cfc527438f825a0e3a5c5cb8b17362e4419f8b9697172e2c5c9834b17192e2e1a28357171542366db82471b4d422e20d8a5896ff07dc5bf50898b42097c2d250878b0a32a23edc7db00f1)) (q (ReplayFast.packedGroup 6 0x29410f8e2b015d11be752851a815f3afc7b580af19e611bc6864ebf98e63dac92f8cdb199e15741278ebea4c306dc56250ff8ade304275fc0791d7e42e27c7c251049e3642715c3e321fd0b560228f8f1c560a2416a4f6b9ed6342292fcc73247f00c466d43db87b63ee242cc85910893f862318fe0815f0a1405744c188c613028c5c2851f0144962028431087e19248c58646a1ff0a1491f505f829a0792797c1491e5d0b5602280a50126061c16a4cc19982043408c8cc69c17186c3b64cf7822a33da6fbc4c1050a37da1dac045014a024c12c91a7202a0ed47054f2184de40541978e0b8032417a397c72f21fd33462ab8e0a998b33440838cc49dc3095411a4d69887210bc7708f2109fd34fe06191249a5735a469f81131a55290e0db8a42a1b70cc486d525d9c0a3d4a3a4c6c90e91496e12c8648a007113c8015259835a08ea208c4170821423e3e98843211d494e39286b09c3b1d0c222864a90331a3470e40438816010c40c446fa4a60f6c2375257864a038a92ac46302ae0252883c127220d0b4670782d0a1b30cc47568233088243628bace350dda1b342804c5d98ba01da0fdc28703f5371e6e3801f1c310b3e34882ce9cf3041c0ba8e7900ed0f961428da2859f0f94167443b87da029c0228093029245d421d90491f1e187c16682552362006411d8c870d5649542e581eca4ab38ac20c806c815f0fb434880aea4a71c548f852518cb2493e443924d909240a2925c0a724930a148cc5247814e223c1f182850599491644581d28b2b16542df524386e208e22dfc5bf0c45205640a8d1a89d712fc27552418b56196291fc255059948f62138630a477052c08f83311c0d48e62178536a1db105c8764ef788ba170477b523780a210427cdc2931f3532c63898cb097ef08ec67a8bf6a3973afc78e449989320a427bdc1071fed079605180451ef600d47d481e480b707d402d8fae9f4f152c8e5472982a21ca2534c04501463dec7d3480789ae201a33dc67b14d135a608681071ad148d609084d11eb905560fe81549d57041c7559232903f0f3c0bd41ab880a06ac01444c78c2a131c40f5233820e3eea918c60d00e201e43ec87d10fa6221c83b88430cae141c236522f8da2169a32cc4530cb148ae44c8ebf1f5d45ae0a4922a9c5b00d471650d1806e434261fd16b187d46a622c91a8a45b118c0a8809aa45742c4198811f088203fa914c48d0272418a8b5c015002e027c0a4811d22d5489e2a991db1ffb114c7fe52259fae3fe4338522387b6119a910ce2b041e0192868c27321a1487e123871b0c653d8e04f8b028b8b117c20988a50b8a053c0a6820f1ec520be0a8882ea43b16b42ee521b82921d9241ac83507a948662ad8b9ea42f386c0a2507da0fa196a90ac1491be9484e4228fd6a423151c53241e58802117c82488a5029e3b4c0f281e91d9610527bdc03501be3dea907c1e1044948361ed8632a4170eb41f852099f5231e2903c60d08ae207a902c7b507e5480e24789d6a403126c4eb501b848e1c6c80d500987621dc20ebd00903ad47be2118412a39315f48f7519f88ca0a4c400919f01352dc62118b709e7f11448e441799e7e05e28ffc4351aa147f60058e7ca3f7091c85951f982163eea849c0392125476e03991da9fcf132c7f351f7879e1d4c3c651f58b8210528f9c2470e3647c63068630a3df07bc776c03704ba3bb28f6c2470e363cd608b8f34a3d712a420451e98cde10528f3d15123cb21bc44d51ab80e646aa8f1c42314b147862148176a01722648058844a3bf1d4433e51dd8706074a8edc4c320ed47661ab8ac4816b02d401451d7a2361a5a8eac5571b652e5e019809d172d474e23591d19dfe0a8a5cbc447172d473e0228c90a39b00042054209842a082417e51cb891e46ea8e4c60d23510a76150829d16a53fce06182fc98c3091c63040f7910e3fca064c097086e10ec23180290476024c06480f687c304fc1f051c784b63caa8e2c54f1dbd3cfe09c8f3e87c304241f04297852e368a8e1cecb005113b626184eca037183480d4fb5888e04bc1308fb4a0cf419c31944ed821613b23a5c01d088e04943a5808b0105443e223910e8aa30f3c2a88176a383006478a485190a215128dec1a92379445e03984c31ffe41dc42040139ffe004c42048838c1a210c44190b90cb61d4488b51bf824a134428051bd8662096c11951bb827e132428b5067a3720aa243ec2610662048c8338c0110fa02228dcceb910052096412881885c309cc17051b789a203fa8d4c073235146d6198815c81ef0ed407b815ca31f0f3c154483f907e21da736c617231d33866718cdd19c23e8c673428b851602641d782d299a7334c7368cc6a2eb01148ba4fe1809a3f828d9c4c3021e13ba403c157100e3862219c4330882192276dc0a700a222940a68eda9ebb052407f426b84d61a342cd8f5c99ef044c67b446f88a611ba7c7c0a70516053c049405d814e4124145828900ba105c7b1ce2b00d9318e229844f18c53d760538f631f1e0a241458f5d05af0fa410e82d69f1f029c04b809905a201340a78e0e819b029c34180cc9c3b1d0c3224d898c3a3e3a453c5430aaa362202ec0a520920a2c452845f008a086c453805d082610440678e1c914f086c10f80a520920a2c14488a508be100430f80451142464420a83f7114d) (ReplayFast.packedGroup 6 0x139c4f4404f835a013c0644289809e0a24049504b8e02412a645c4a511b907b60f68c8b0b9246c26decdbd048e092464f4e79805a39e2954c62124d54a9e0188ec2a54b187412f8fad0352191c324859f0b2e49743808d650d62136422146e98dd2394c3648642a1f7090c87d432180660274042406788ca011414a806700d233540618320a54739c433a52a1850e2232174c1c505d14a7e18b82ec99030d246404a6f84ba29ba94ec7030ed54a6e34581bc9c7f119471f5013886a404a929c31f22e93f3e35d8c050c333f3c44a41c18c3a08da0dec1bd0c321cc42cc8644837b191c32485990b26494a003c1c1000e06f28b2c7091ea52fce2c28dd6979f2f3c19f8bf28943148c25046af8d5e1aac26e473d8b0a355a31ac72b0c6a1cf48b252998fa6210c94bc55308e14a5612587daa527052478d47cd8f9a1f5a7fed0771ff9214625f920710a10e8e41183a287b70f6c85c51d98bb606dc8ec4e6383b60a6c73142e9862a0ba217ec31505f94a460e2912ca51f1e5c93c4e998d763a6460242fb86820d641a98bca81cb0bcc17d80e4a5071124941528d813a37e2945c0512092498e91680b09c7300bc71c524783ea07f467150e9813a43a26e3c2931b8d20661378818a38b057c8e240fb84c603ea453c557114d149618f924687470e8c292517b8892498a171c21705c51d2e00a874a9f7b18848bd40cb81963ef2944c62715b52e260398b888cbb116432e52878e06110a942c7d3108641ba903c3fb240d1f8614981570fc1487612087da90b307dc44c858510b24872716c04b1c593e662c98f9885a307d484d428b957e0134146868705160b42270c84309c242e27c8cabf00a23e4204cc46501314a0e132861d010a110c00c80f904714a060fe909aa4ff19cc7478cb8a0e71834839409996061884149801f0042110c04c80f91e2945ee12a917a9467096c519527d86fa49ee1b48238a3bb47740e852798cd20eec3b65087a10e3262751cea31a0549de1819018a4eb49c46845273855a0c6c9055271849e09246c6526f9a12326c1218c98a41f0ac4907526d8cd607a42bb50d5813a4352036ce4500d910ce21984fea4d7118433e86770ec21a728b6c4d7080245b2934c279171937d60a58df4a4cf00b43e98558a4cb055c29d51ed8aae3ffc42183631d7247b2931c2790e7242128f4c52923d146560878f1ca1e7114c8374813824643ca3f0c045232915e60f385790b9d046e16e811b0fc2204a923c7b10be61baa8ecc78523b1406616d901904050316062824504823642062cda504963632061c0c3018a025291bc2931e2d335604b83b901291be666a8d1b022a31ea292c6f906551476292851d08853b6e22287372109207e22f8eda8ab3043c03b44778ab2207a05dc477019602ea857c6cd0dd9409681290aea4270eac3854a498062093c7f884270fb5104e028845f0825290e5218a48a387121c27c51a7813e412285ac1292169393e0fa8e4ea34b185c222902e9e5b119470c8f2d0131467688f846a94df021421a8a6ea2cf07f486b50db805a1f6a84fc11300f53f162238fc483af113c0eb5081888a3e2a755c55d210131760168eab020e003462e508f851a119430b86830ced42067608f1c9daf09e476b413780fa04da42bc2670e86215a7ccc5991f31389e7138fb8a0e307e402c4fcd80a2117c2008423246e43748e140138216004a7adc00b002241da3e6c40f0f992af622f8abd246d17367ad85008aef15dc2e64fc38db21ac27d1cfd30a753a7602e8c2908a631cc016915b0fb611ac66d8251108633cc3e98285237a3a7478e4f7b850a095405242e385c616740e74f6b80623fb2797c113211e01ea790c59921013afe0838d429d4b41c48ce4e2b9f7237de29e924c9077095c41d4cc582ae026a41dc83b18e521de3e388610b1d20ee02e8ccf1852115c0ebc02d03ad1a4e41d91568ce31cdc3224233850a095419882328c3f017460d458188c63f0a2a4c0310a91075e2ae81d68a93093c7f6451b88923f32282c26f234913061878200814b134409390da80bb017410880a504a7094c92340a580ba00d402280a5050a06a4064443b9e0e37421dac53902e9017602e861f1a150b5622b87530a92123c28d42cd84b2469a10fc51710b6427a105c0010ce1054e7bd8fc080db211c64b405d82a601747848d0080bb054c02e80a50c3e101c142820b083201b421d83b50d260b5210dc5870b02459a0a9c25702a6029410d8285209231d210dc15300ba0a147158c7a82a7054c10d80a50981086e0a9805d008a029430f8285012e118c20388771131054e282823d0062087c02280a5050a024c8248df7003206b4166821b02a640a46628ff6843f141410f805d050a02940228093080e092c20c8d091e4233ca715c0a5008a025c2318ce118f134fe847807899c320ec7d14505814a3c1c639805d1a0e14146804877908220e467042cd80ca34fc166483b9076484a282c4530fb6000476a421f843e336c1278c7289833c1c6ca421f814a3c1c02e84c108a6497c683821f1f7216143ed8c98843f114c43b853d107221246828fc1191a35ac03883fb20ee42e42d68505081102be4b581b712e5017612b80a5008a3dac3068ebf1f5201740578ca719460fec7eb884123523cbc64140af9d7e3dac052821f015e38ac7c740af9d7e)))) (q (q (q (ReplayFast.packedGroup 6 0x42440cc818b1e1e49e43b688050cc6193c3b78e070a060fc417f819f02be3af43a883bf073e1e2c0a286390286359476686232589050e3b78f0f24f21db4402863d0fba057c327839f0cbe381c11d86390c7a0774331864f0a06009c7668265255a14a4577880310e6050a0a2c3bf05961d443cf83b126523af41638eaf2122057c0cf819907e20bfc93c876d0ede140c0c58f0f1c0e193c1cf878b100a0512177c78306c233fa0a1c143154d05160ee864f1c0e118428183b10f3e0fc417f815f1d7a4ca467a81451aa628c429492c50d3a42ec2e9880310e6050c5518aa509562aaa0a1c3a1017a0bbc3f2814301d22bdc2568af890e70e8443980bd10420bbc40d88710fca209c2da81430d4203a4195834b161a2c5c2558b0690e70e8443980c110420bbc40d88710fca209c2da81430d4203a4195834b150921ce5638ac914fe1b5c7438ac0900707747688871217e02f406088031545201603f863f0289200e768886b101a06dc36282de8f170e8411e88050f16200c5788b551536077c56648038baa29ec1a480e919fe33a469e82a90cfe200c76e8cfd1d722124238846b0f0648f2402cae715262d7c5448b4e8f1708f45438cff19d20aa44028a8d10e62bc45bd878b01d2139c9934a8d94f22bac54b8b531513077c0b04a8786920d2c5798e7f15d929e611e8cff19d21e0c15488031d7218cc67e863d0c722e021cfc39f163a2c6c25b8a86873f29e45448a8d16462d04570839f1cfe0d245a38a8f22912a3635d8a8d15ba2ce459083491cfe0e7c59f82dd151f45344054a8d951a2b7c73f8ae315864ac2546c34919fe1e0c25b8a8d1cfe2a42544cb2b164e2ca456c8e7f256a2cb253cced110d6203453c8a89165612dc5934a798d8a06dc16d834914f12a0e3b686630ede140c93c932b15062d0c54784b716752a0e5418b7715322e0a541caa9150630545688bb9265a2c3a541c3a115062eec5898ad303b62b3664080bd1c5d2a0e5d48acd15060d242ad8cfe97532ea425b8b08975305840ed84b717692aa65d48bd115f62aa4996c1db02c14cae55b8beb096e2f82787c7071ce2386c93c876d1e1e007470c532986260de41f848758a4221d2993c6c106c2046a992c5f508314c8e33981e90cf101e6018824b00f14c862bc85cf080a00a2854c7130aaa42a2725c6170cfe19ca5f9cdd917e6365a338c68b0ce11a7e0e38b588b230f1c0898e4a8b1b163434f8590a63f0a1c770433b8c423c547708e1b06754c7621c8e3ea6373c347d750a9a15242b298cd2e921914c5e6068c0f0f0a2fc2760cec11f5d4c562a390aca62711442a690aca62309243ed50ad9d8242b2819c2630c3a390421c8e1c9f331a0c8194439899a10e47cc50858e72098c842527ba4f60222987c3ab075a3c52986c3130636074a985c43f004e0eac984c3ad04754c1e3968648a60b1cb413c9134a6070dbc11c53018e5a09d489a52ff8e4a1cc46b2472d8e5a1cfc6b241ad835a0a3c80a423784ca18742328293202a08dc00f8027013603e49764e8b84ca112430e864b006e3ec47d681a91dda0ddc74552fd813e42d27aac52b1ea920a61d0832d02861f9441452fb83b60a7c10052f9814e48540a4801d012544be265912ea03b0d8c216901d09dd4bde017900aa5eb012c20b806aa5e7090c67452f185264a2a977d25d0c914bb630e844908851e6e3cd876ca5d70c6c0f08222a5d318941998a329d17075418a8e8aa5cf33540ae4f9d8d163e72972c44904ca0c82971c5531d850a2e232828a8fcf1f9c04a52e18986043c2a9807107f611a442187d306c610b403d862b23654b7e2119098834f00b40d34d7f8c2e15ac2b8818788c21a046bf40e3830e038a94ec31f0dd5382e22291a51c1614727f9c3b91fe53e1e360835705b51b3e366917086331b3c7c342ed8d9e0c641764ff9a53a3a34324422b814208aa219c279025e1d0c2194651891e10ac2138547108e216c28a86511fae3fe42044847908e3f5a96ec4f1090547be0c780949e63014422f91ee9bef118c2b181511e61304e22f8051213217ac20a4b879bee47c25b5cb6b170e1dec3c2878718254b6e3bb89d2a5b318f43bb89d0a5af15cc43588630b1d3a661838e98a5ab11443ed421f88a2153410f52d38a620ef4067876f0d5a128a6b0c3a5017a205a6afcd610a86357a968c403086213fc24452cf8e163592966c3ad05660fd2965c3ad056a0fd2964c39f0655325664a8ca4a58f3afc6394c6b99a631ac63b52c58e0a38ea961c03701014b06667810b198531ae635810b18d14afe01980809d7f340c08a8cce875f0ebc1d692ba993b0ad47c04c959d7e35b260ecc1d193a07e464a5135886210fc32543a98a1a0ea489a52bd86a24552490c92100514aae02f92bc95df2bbc9558b1095df4afc57685d515dd4afe2ec85db161d43d621b90f4a57b066405852bb808a024a731c30f1cc54ae60ce9204a56f153c6b64c89991233f276fc5471dbd349695b8d251ada04246a152b79b7234e40858d629a4b045c0888d2494df00dc53752b586a24ac2959c3af02b94ac63c18cfe9a57044c0868d24991334ac64452ad99824ab463852af9a8e36ec0868ca8a36346c46948cfca3631c5c38a8dd8992746c45114c899912042464952ad998231a40888c76a5572c4c2eb8af0a363176c4b040c989d2) (ReplayFast.packedGroup 6 0x14740a1808b00fe0f7c3cf83b1028a199c86f411b81d2139c08d41d981d220a20a2cf23013503fe07f814300fe0d9c3f540ff85960ec43cf8143067a0d9c1be837f03b201fc04580ff20121db438186990c7e1f9207fc0ff033e0b2c1d8879f0a5e10c427f81e720121db435286f325a2051449e8927141a03a40648cc6828b140c21884ff01fe057c0f481451d0e12cc47b414592722414074814483d323d4259892283cf10c421b8d128117050c13082cb0f3e01fc0a183a50cd23cb203fc1e70cd2062c1d882cb0f3e0fd417a852f02860dfc1be836703d21dbc29685270a62201c04581eb00fe3a7c4398a7883d73b3427f81eb124a23d4256892683d74b04681408b87621e7c165814306ce0df4297818b07ea0bd40f381e90ede14c4293852d063e022c7668911141612b44ff408b83ce198c04583b10f3e0b2c994814306ce0df4297818b07ea0bd40f4876f0cd2201c19e807f0c7e1a7405891c100a6174c18f831b05fe01ac2fa8e9f16262bc45888a3115fe1b140db901883d319a438287670a51079e0c583b105961e7c1fa831f0a5e050c1bf837d20121db45c881e70a5a14c435292d1110907660ec808f03d207640c583b105961e7c1fa82f50a5e050c1be836703d61c141cf90090a53057408080231e290e7e16583b10f3e07640f4852f02860d9c293876703ce0bbe4d884b711fd07ae3b785270a6207ac55984ab156107ae25784b717b507a61d882cb0f3e07640c583f5063e14bc0a18367157207a43b785270a622f942568bdc83d3050c19e83b105961e7c0ec818b07ea0bfc18f932906ce2f241bf8bed0d8214bc1be82dd101621a44dc831b16ca0bcc17a86ab0e0a1c0c3118beb03ce193c3b38ecd1da2057403f863f17d2022c08080b11d06005c03541e78e061c14165879f201214cc17741d982860dfc1b3833d05960ec43cf932903b2079c0f48bc9166e2fb4182914910160e7c35587050e0614745d986df17d640f431182f303d648b475a451d82861e7c1658669074b098c34c439fa4f21db45d986630dbe2faa0f4c1e705960ec43cf814306ce4ca418f8eb5033e07a41cf86b30d4a1b3436592790eda193c1d2851d178612cc5e0451d85960c7c75a819f02860d9c19e851d0a52197c40588691c1a077c5d684b31755197e18282dc8a531e7c2e98aca8a3b0c145d782dd03be200a1d2c6cd166212cc597439f8f3e0c4618f86ec83d30c7c3cf83b10dda1a94366876d0cc62f842598bd883cf1e7c0a1836705960ec429781d915723a2455641d985960ec43cf852f02860dfc1be8367067a4ca40ec92790eda193c33183a5033e0c445508a7d15762a7c55b8ab3060e1e0c0ef8aad03d22a540f385d90cbd0c4619e8311073e07a429443a587621e7c165852f03b21db433192790ede050c1bf837d06ce0cf499483f505fe0c6c402839f10ea147425789ae873f0e7c5ab8b2517962e9c5e28bc3017a1ad40ed83a50bb21e0c7ee86e2873f1aec16e880b073e2d8c58c8b510dbf077c6b0439f8d760b74405839f166a2ec40ed8d60873f1aec16e880b0dbe0e7c0ee8d61096e2eb2402c6630c9e2a8447f8a7d15762a7c55b8a9503b6176428e8ab303ce1e0c32fc6a1180a47942da451d8cbe147403f8f2c8a5f066471841d982860d9c16583b10f3e4ca40ec830706222a820ecc14306ce0b2c1d8879f03b2067c29788ff0ae215bc70587670d3114be25785710ade14843b389af1c161a620f3c4b7100a2ada0ecc14306ce0b2c3cf81d903ce2f540f4c0610c062e6c13a869c83cf1a9435684b70962121c55741d98e061c14355814306ce0cf416583b10f3e4ca429781e717c22f0c5988ab30c461aec0ec81e905ba2eb4401cd611015079e38187050d561a9435684b7156e188c0f481e717ed14be37986df02860dfc1be8367067a0b2c1d8879f26520e7c2978803100b12dc54a8aa11576176435d878309ce44c4371452f8e061c140a1837f06ce0cf416583b10f3e4ca45e18b6113622acc5f381dd229212bc4058bdb1ac22eb433490090d3214bc31f8442900712dc53e4145817a20a20a1c2cb07621e7c1f881430e0a1c0c3568eaf2122062c78782f5033e200c804814508c6201253cca7f09562a02439c4b710e528c60ee81df15c921ce2578b04900b14dc2218401093d200e38286690cce20146a947e588c6110a3c5c4b71215188e331903d0ba2100422d82ef8886051631f869882870b2c1d8879f26520b1c75790910332062c78783f105fe067c0af8ebd077e1dbc93c876d0a06381c331880502864cac541857d0c7239fc3ee81450c46302c5e88b131686306427382ef0d8203a408d46238c461e2c1a8834b15f51e2e67f8cfd0e261e0c69d8b3b01d22c22311cb15168a2ef49968ad485df0d241a58b14828b2ddc5ae8b83150e29e20a1c2cb07621e7c99482c71d5e42440cc818b1e1e49e43b688050ede0fc417f819f1d7a050c0a286391cfe3a0c5eb8bbf0a522acc53e82ef157514a625b8bd4873f2cdc59884b7151505163278145073e2c9459b8b331da206dc435880d21810e7e0ee864f073e2fa455c8bb31da202f4294439f83ba193c1cf80bd096e2f7c5d68ed10a530e947b0439f83ba193c55a8a9f11fe3b441d28ecd10e214a441080c11561051654a8b61096e2d920a1c2cb07621e7c99482c71d5e)) (q (ReplayFast.packedGroup 6 0x10c400d895f12ea089c55980610109188e31b863d1a1a2b4c3bf8acb15b2257c31190f50d35188e18d80270036188c0ea920e95b3101420085cf0e5a2b3e1798ace95a710142008a211d42259a565c4050802272475089528e0718dc6868405080228442e585cf0cc61cb417982f714320fc43bf89c683db1bc4375837b0ba60ac4686840508021c0c0f78acb0b96173c332866315a62a8c20e81ed0bb6285c3bb8a1883db0bdc1798d0d004e006c0108a2914561dec3bc89cf14160fd40cf81ec95a710fc01384010ba610141bd86eb0de21c0c56585cb0cca18e411a4acb880228742ed8a11264a2772381c6f10dd60dec2e982b11a1a1c0c50e8a9f143e257c3bb8783063628845018eb5033e239a381c4050802172c20284011d42198c4b189650eee259a378c5d3080a100438185cf05e61bc2563c9650ef6259a55cc3c906ae363450b81b712c91c0e2e9888b0dd60dec013801b13422b1c31e86371d2e1b2439681d112ea257c38181b315722722563c5d306f6343450f8ac714421dec56589c8958f0dec50f86eb0ba610fc2188ac7139207a4325807f11cd2b1e686840308021e1c5018e5b22be242c4f684a913f621d6290849a8dd7174c1bd84050802286c2e782f30dd621d2557c19f11d92a965528a2286f70dec2e9843f08621ba45574ac38bae2582557c37b10eb288c3708d0c86f7174c6868027003621d45578ac715a644d40ea8e970daa0dec5668ac30baa1dfc50c8ad58df63592566c9cf0baa271a1bdc87515a62abc2e99135158e009c00d81d50b560ac41bd8acd0d352b4e5638aaf10ea16ac2e982b11a1a18f413a8ac30baa285c3c2869b159a271a561caaf10ea174c5618aad156a23ba568c3011f0d2b3693982c721e92b2621f84310e5a098c3254ac78562174c557822710ea2b0c556806111ca17544774aad955a276a561d145155f21d42e98401155d2ae61a98d90956f17644f044e389c6249a55ac40100c21072559c0c5193e326c11f8c9890eb21d431c843f004e2aae1498234954727844f1877713c922161208cda90eb174c158869a8a3714bc4c242b1804e2aac55982b11556146c31b8639080222142028aa30b9621d46868ab1156e2aec55a8dbb06822ae4560896d0f0a25fa560c40508062b0c4dd89d106a61dfc4d38ac114592b0e202840306be0d643bb89971356274c560c6d91cd12ae655c897c956b2a9c55a85d915712aee5508964957328a41ac89ce956f009c64e4ab5880236dc2d68dbe85632aac28d86370c72100444284051546172c01382b11f012ac6202802700362ac2158cd0d080a009c00d82b1056a2a7c558d0570d96169228dcaab080222142028aa30b9621d428d8ab10832277228dc0271b76146c15b8f808a372ad400d851b1952096477a8ce30496233a55ac02715670ac47c04ab1887e10c455882590c952ac64428aab087e009c200863d046a0ac4557caaf0832276a557c4010bae10644aa4aad8baa2782555c431110a09648928875086e4a92554ca2314362a962ec89608dd710fc2188e6f0dd61b2c3214aa3910a1a0c200841913bd21d6442843f004e21d45518aa505623b8254fca9f143d2a96137843f086221d4396864b080a169436586d908021a0c2e5841915492a9e4be89750bb2252a552c96f12aa27844cc89dd0bb206cc6714aa384de10fc218872d0c96100c98c4aa192a61e144b14a9f943a1e144e44a9b883a2a664df89e10f0a278a54bc2bf11d92a564b081b713452a4e2aa855f1ad92a465128a230f0a2732545ca8b14112a3e478819514192a362278ec2951728943c18a229513289c3bf8a22950f26743c089a8910b1a3412c8884950b289c3bd8a24910b10fc218802708062212541c9e1150312ac4eb4a7f920612dc4f048c58806100447784b70956231484b88dc94fb10f421b91290a7d059e0b3893d02e224d249dc49b127529ee36a81d294f30ddc11c4a318542277c2fe8960869f4c0c0e64341869e0d041a2897e869f25b41a789d0935f26bc4b68347132d26be1a0833f12d5059e0b381651389264e09c8c90927310c400d808506fa020a47fd1e71da1221632386491c0a3a6a43ac43f086209bc9834705887a1a94382487383de034c032483f880220a620d88d8901f23642008418900f275c8948902900b27a44f888038806100425b84ab120a425c4f347e58da216823d3c4a7096a241a1a8c91f13560d444e8476788c63c1217cc2f505f11046025841086771344840411f850e0cea07dc11f029203ea395c33104c64192382c4450d5a1cac7a647038f4e4a72376ccff048a33c236fcba1174a1df45cf46bf850a4be216dc80f112e1b8c2c282da8ccf1bec364878f0e8d197e3bb86f50d7d18fe2ed8e628c470dec3d58313056a482a2c5c1b50c5a1af42ed91511136225443288810b161a848a943a59d0a0e922dbc1a904b64462299c6cb0b4114be4c98785132102d63c88e60808f011c05a452989ae118c932439b8bca15d205ec0bd0736205a156c2ad25d514968a688928a3b4af408583d485d30e1417443ef8d6e1b8a0c8c19119090ae618d82b907dd0e961cc83d2873f06cc56241eb8536452a0f4c6cb0a49079e184857303ba06dc36282db1016204443488650ffa3b442db858b04024bec3068457054237f441f86308117067c3da909080ff) (ReplayFast.packedGroup 6 0x2bda2f4c06b05d207b43138997060617a432089c70b1b06dc362858d05bf219c3e282de8bd301ac4cb82e903de343421f8431004e006c2f481d30c4618e43748a908bd301ac4e882e90606099413b81ed0c4e10fc21884010786271c32181b719c636546c88c990b1a19fc1a5836110ce36744d5889f0ffe08b4101827f13090f0e0358d0d080a18e454886cb02c242220d9c0e91a7102be05781b3036a267a178cafb154509de1588cea82c326fc0f385f9152101ae0f682b11a1a0efc178806b1b5a07640b042078bf2278a0ecc1e703b1058620082b100d6369c178843f086244d411e85e904ee326c7f782e903de006c01385e903a606c403582b11a1a05841789135047a10fc218864303da36b433f8db1078636941848627040e1fe47c6886312ae163450b45e99a1a0bc4158806b02c244d411e843f0862190c0f68dad0cfe36c41e182e903de369455c85e9150a44b44ab8a0d14522b9c5c884011b4e10dc1328c9b1e363fbc62349579a1a1e141a28ae512ae26e2542cd0d134e1dec1a289a9132a255e8358e1a8bd31e1c583912d134d0f0e2008da708ae4c149808c9b1b1a4a9c2aa854d1b5246346d54161856201ac2008da703da36b41788d0d087e10c43918d5d1b4a058489a8643260a4c0411e867f193636346d8803108ae157c76141619a1a0ac403581ed1b5a0bc41df816103cf17d42f98a9882c307b4158806b1b5a0bc41df81d91a1901ae17883bf05d207bc68684050036100c01083c9079e0a8457181611ac6079c564859b0b32355c73481f5187a0f0c54885f922e201aa1e1c5990b36006c01085f50c7201ac94f838a83cf0f3c1e48d63150a2b2c57285f31591058657182e905420bc46868161150a2b2c57285ff13c61dec4f2416195c60bc41df8d0d087e10c40b0864303b32a442fc89de82c31d4457182e91a1a0f2417881ed0cfe05842f485f303b21e1c50f8a1703ce3e344d341d985e22b8c174867f02c217cc89a85ff1a1a0f2415883c303b228321e1cae305d20bc433f81610be617a468683c307920a7c0f6862712ae26245018a0124f21af42b987070b1226c48a6886092af0bc457182e90cfe05842f991350bfe34341e482b103b33e340f7801b0042188c4ab806903b1255e0f7801b0042066c03581d984c6191a0b0cd0d079e0f2414f83bf080a100428d8e1724f244e454f86f30e0e140c0ee8b0702c22b643c289570a4223bc4dc894513fe065406081d91259058651488f1137628340ca818d033624bc4a3816112252c1e3c3878914512c1656c8a290f12283257fc6690d352b2e3bf8ae713010bc617882b11a1a0f246754a89894e27da323cda5189a07d46c84623804e006c2cd81d28bf71e044b0904312cd0bc63968cf285d3188c17482f11c6a3e34191872d129e1d244a8833f19e50ba617886230bf62b8c0f686271a1a10fc2188405080610045448aff2086385c1dd86470c0e40c411682e915961e24504852113fa129c48b89ee9597285450e89b9134a15cc180833f0d8a2b2a57fcd0d15c60bc45448aff160a258c30189e0960b1dfc4b3860313c92bfe21f84310c8e2b9c5114a8985e2188c68686371512188c3208ae30b3210fc202802708062bee734823885e30bc45718953139a2be630189be95ef18f44e64af3864638d248bc6d325b9188e1788ae31a1a188c48b8af19522180c54c4ae594561dec514462385e22b8c6868abb12c217fc4aa45fb85e22b8c2fd8953087e009c11a823b0c462b9431e896095cb34345638e1b12c219fc8354749887e10c420284370e0235e43a445fb95c610fc2028027086e08ec3118ae50c0217ec48b8f750e021d22572c623087e009c11d823505e22b8c6868ae515de386c835867f13992bbe4e789d325b22732572cae3087e009c11a8d0d15ca2b9c5158a230ef618f45144ae78f0a1dfc516863d144d2b96311843f004e08ec21b8e1b20d619fc33b85f113bd255e6868ad90f0a1dec5c88a2a926734344e889cf0eee1e0c4e98b911389245e21f84310c0217ec32148a98e4636941e78d628e470f241e58d5c8bef1e1447742f1856210fc01382f106361bc457182f10e46098c21f84310c9217dc89a472385e20c6c158843f004e4c2c1f8836b06fe08e2178c2b10e460bc4396870285e31c8c57182b11a1a0bc418f83130e5a258c1f989610862006c33f863d016a252c8cb896715661df4042819f12b51c8e57182b11a1a25944b0867f0e46258c3bb878312ce256c1d8876d0ee22e4437987070a061484499895112b20304454831d095e23e2454c3b11d6a0fc40af8197067a076448b472395c60ac44b0896503da189c21f84310bd217cc18f895f0c9625742b986bd0b1221944548703063e0cf41be8367122e254437b872309d242bc4ab4ae383da341a570c9610636273256fc19511dd2b763c189c495b31e143c38a0a9597162443387c505b91c0e21f80270de3482c1bd83f08dd7008421b80970316026a311c43f004e098c11a437b875608ea0f6c2b1080a10042e9837b0dd61bc40f6863d0c6e2b2c38186230bb62774750895495971014013801b0802287450a897d0b963a84332896303a226440da829b1b19188e37581ed0c6e18f41bd85d3056210fc2188405004e006c21b84010e06176c31186fb1af21cb473b81d515962b4e33185ca9597))) (q (q (ReplayFast.packedGroup 6 0x8d205ac18f07c60ad44b7408b80d603fc0a1818f011603041f182b5016a067c46742b5887e009c00d82b114660d9467d81cc816b0f640c78d0d080a100c012897d12e224643be8783130225fc818872f22ee07b2045c143031e01ac68686eb01160ad41d6927324160c4c8cb82b112fa25c43be80b50cd2260205ac77d0f06260405a897e831f10c400d83c282870b0403580ff031e050c2d482c7047a34241df843f087a10c401383ab032613ec3698ec9047609f4200928919d50eae160806b0d3203fc0c781430b520b1c6868027003600840128e0104f64c3c477912707e21df498688f30df639fa163c2c100360084200819f2572442c4144143831e0b0411e80ff00d6343421f8431004e006c34c83ab02860ec4163807f0cd24ca41dd8083023a345a1ddc43f080a009c00d840304f604c411d859d1cd10eae684843100360084200819f2572065c041910b11e21c546db8c9f1fde31320c7c2c102be01ac6848d0d06f20df41b3837f0d320eac0cf818f11de231c47888d311a22324389830701d24c9a1d5c36706fe10fc0138143072319a411d43359d3e231a18dc5271ce10ac693a926e81ff03fc1588311858210fc01382ff856a08d2178c40508022b4a158c06b0d3a03fe476806b080203fc178909105fe0c4405482b08623101420080ff05e20afc56785cf00d60bfc50d8eaf1256009421e9091031603f421f8027255e0c44939837b18c90c465618aa514261b2c94e42ff857e1a72178c06b05e20b2c34e42f1887e009c84e80ff00d610c400d8eaf12f602246de8c9b1b5e09446d240ff887e009c93e80fe85d325ec0f4ca130c5a289207fc0ff1a0e01ac21e8431003607a404482e905e20b2c1ee82c505fe0c4494e8e6f0d9a140496343119926284a17fc405004e006c07385a105ca0732178c1e901fe341c21f802705e20bfc18892cd04690c46202840105e60c6c2e78aa885ff01ac34e42f191160c7c737839107560fd2174c2e9059624aa174c06b0d3a24aa0f4c06b03d239ec49541e981fe009421e83670202098474f40ff80d6343421e8431004a10041f181930316067c07e81e906fe13fc07f81ed01521a74158c41d13bd03fe21e892b124e24bc07f8779126107a60358d0d03d224ac4938695087e009c11a82390cd20dac4988779125d07a6218801b0112009421e80fd03d207b67518c7283d310c421e843f004e13fc0cec36b0471030621f802724f901ae0f68d0700d60bfc0608403033a0d9c89a83331d350676035843f004e098c11c4143828606745078777141906763be87831459050e5148a2b0ef2282a045c021086e067c8f7406b81820ac421f802700d60c4c378406b80d616640ce85f50c720bfc0f48d0d087e1014013840305e101ae0ce867f080a100415880c1159e17440f482e903de182417f843f0862192c31183f3087a009c00d8403004210dc012826500d608ec1d583f105ea09dc910849f1d5e050c045818b09fe14d407e8ed9255a249a13bc401083501ae0ce867f08020ac40608acf05d20bfc21f84310c9608f41f9827700d609f41d6920b05ea0c440fa8335183e00c463187da866b006c01080a324410c462008d95054a3bfc44c42ff833a19fc060806b05d207bc1588d0d087e10f42188027004210dc386863d0c6e0eec81c80af1b3a1cb431a83f31b2e155480f884910ba1e343a887531b324974294819f24a907a60ce843f004e07a431e872d0e9208e20f4c19d018207a41588d0d087e10f421880250c960bfc1f9912106ce09e408092530ae22a4c635892685ff030418f8027056210fc378819d05fe03040f4843f0862192c2ff867f087a10dc1be83d924a61e6c188818b033e14ec76c89d8862306742ff88d885ff067406081e9087e10c432582b104c60cd20cec0c1087e10c417f86430b320c440ce4335863e10fc21e8ebd24260fc20cec43f08620bfc321859901820ac420183351d36148421f84310c920d9c1be8d0d151610f4201870b07620fd40ce87050912288c48784b513dd0cd621f84310c92030415884371aca14841be827907be0cd42c4ce9f125514866868a8b087a10c400d802507e63ac40cf818f01fa020c38292ad12550bfe06082e903de0ac4218801b05fe0eec396897b07e62acc1e1c0890326021217fc0c1056210fc013837f05fe0c7c37842ff856203041bf8acf05d207bc32081ed0c4e101421b84010c0e0f0c2e88fe5075a482c99482ff1346163450943c385d207bc32080c105620ec4994862314260e864d1829b836e336a060c0c104c6030413b806b05d207bc1588d0d12da0a6c4c289cd07421cb489a89d11562273c3bb8aff13a50e864e6843f004e08e41e18ac881830304035896d05d207bc1d083bb139a343421f802704720f0c4e381b519b50f0e20284030be618dc2cc89cf13a239a496d43bb804e006c8b943a180d60ba413b80c112da27340f781ed1a1a10fc013801b1b7608fc671905703a208e44e7863706522b02060c5e90dd2097c89687f900d634344e889cf0f06271435a82e9061e0f0c4e38aef152207b4313822d0f8a0eec33489ab13921dc449981dd0ae6148449a858913860e8443280c110391fe60358d0d0dd227442f4825f225a273c3c189c515de10fc01380210476386c738906b0a4e32423e2c4050802199470a46e980d6) (ReplayFast.packedGroup 6 0x2be403f8d0d00d61c346848aa1077605844e343bb8c5a06dc1d5c96d0706265a108cd0d00d646c4386807f004e006c1d58a9104222be40b091dc84233434035870d00fe2a446848713139e1ddc4e98dd705e227242ec8abb04221a721d5cd0d00d646c420282c1074614cc686806b058246c4013801b228a47721d1c027003617cc30091dc87030e0c98142c180fe2732110cd0d004e006c0b089bf0c0a074a08dc0ff1a1a01ac08d91b104420e0c1b9838104b60b021c0c2211a1a01ac3c2870d00fe2a441c08e67058623ba1c0cd0d00d61e1456c83cf15be4112160cd0d00d60d0416382c11426268c0db834f85fe25821a0cd9b0e26365a17fcea913bd0b7e201840110e90b0603582c71a1a34243898d9705820b7c5f985ff133206dc4aa42df92ba0b7c2ff89da85bf01ac00d80211cf6375c72d81f900ca3142160c43f057a0c8c3008225241e4962110c06b087e009c16f822105820c8c17f8601241e08d217fc2c712f6284c3168d08858301ac1638d0d1a121c4c6cb82ff058218b4057895c85ff365c03582c712963e3405742df9a1a01ac8d8843f004e006c1a78d0d00d646c421f80270036088474a930303a9088668687850e1a01fc21f802715220dfc572411b887e046c07f820780d616a41c4802714f1046e08d80ff00fe01ac6868b07152228a46848381065a0b7c17f8207047a06c4013801b0e4622a41c1837304e647744d389bb0afa44dc1cb8633101621ec43f88231c8a20b41a08da9193613bc8d9822086830f3c03d8c8c85bf06c4514830d1522101420081c5038e17b44d38a17153e1aec2ea857305be163a196cd0d14521dfc516807f152210fc013837e842310041098211153504ee4bf81b11a1a28a43bf8a2d061a01fc5488b07141a01ac20280270036100c4b281d1039a0a8436c85a11aca39a42e985e30de626ec54f83970682077410087f70ff6208c40b8833065a4b241e8851b027619a45c8894687033434514877f145a01fc548843f004e0c7c1bfc36504690dee36c85a686cb10fc01392790e0e08e219ac021086e025404b866917210c4621f802706210c7e686807f152201ac21f802711e20c4603e82c304f61a641b98f9685ff2c1c54742b5960e2834548829b87060ad414d819511e10ad61e783cb040e33a214dcd630e46081e16188f0823703fc08d82b5040e0a6c1c1912c8537081c17f89a700d60b1c50b829b12c90c163668482858f1014163420780d6101418286cb040e1682182c02700363e340e982ff9d52278a15ac11b004e006c15a82ff03aa0744445860114490bfe013801b1d2a3e340e642b581fe01ac20282c1056a0b1e36585a6858310fc013930322590ad608d8a1712fe01fc686843f004e269c36283531c2206e44088d9110ca0e2c512823506661f149478a1f0ae6163c4f185d71d522b1a08dc0ff00d610fc01385a90d921d143808389047103fe03f806b1a1a247c07f811b125a0ad43c38781125e24c436486fb0e890ad615a891b02363e3449642b5924e046c49680ff00fe247c035840306020ad449785a90d920cf42448745209a248c38089310d8e0b7448e83a310150ad607f806b016a34320cec7131a05046e07f807f123e01ac68687850f121dfc4978927126241343698923096a23d42b889270336231a07fc07f123e3434010843701fe046c49687890efe249c498892b2086387c04d411b80fe247c07f806b1a1a1014201811b124e1e0449881818e5e199a08dc07f123e03fc75b88f509e2248c21e8431080610048ba82f5093e12a449240ff9a1a10f42188403125e14043c2892d010b1b34243407f80fe021455780850236060421e843701fe067429d807f1412250c513850d1a0903fe03f811b01fe01ac6868a8b0b5213dc5048a23096227ba0cec08501fe01ac333831f0862046c0c98d0d087a42bc27c91b111e1046e07f806b087a10c4201811b0b5213ec0a1c6d3090d046e07f807f1a1a2a2c18c892b144a300c4d140ff810a01fc08d80ff032623b207fc43f004e06740c7843d004a03fc07e818b11d9046e042833d02be01fc21e802506f20df41b3837f134624ac08089b7144a1b0407f8939031606640cf8943121e2824182811a81ff24ac21e843103da2abc27f4085887e009c07f823500fe021415988ec81ff021403f8a968183009c00d86d114f502d6681808b8e263422042c07f077e10f401283f3010a44841b3810101160fd44958ae11d3e24e41398ceb19b607d404e8c28811710fc0139308810b0fcc00d802700fe10fc218927b087e009c11c83690662162203fc43f0862009c00d808b00fe021416583f324f6022c03f8085059609841f9407f816a022c686843d004a0c441f980c122420d9c1bf81011d3e24bc4968777126201fc19a40c18116030403580ff016a0c441f98d0d056a25f40a1897f0eee260433486988287101420182c08183022c03580ff016a0c441f984050806008421b809b01820ad44be814312fe0b061c0872f258e24620a1cd0d0f061ddc4b889810a4e15ba060c43f004e0d9c11d40b5811610fc013831f259602d41608234816b022c18f92cb087e009c1bd83f4810b10c400d8939010a0b041f9408b816a022c18f82c10e060d9c21f8027047601ac1498698816b10fc01382ff00d603fc04585ff016a009c18f843f2416)) (q (ReplayFast.packedGroup 6 0x7fe686807f01fe022c08d816103b204ec0e481e709ea0e8437d878914123594060860313b1079e013801b15222bc40f381d2839304ec0ec81610362046c03f806b1a1a10fc20281c90b421a943688a91040e26945148ae506022b44178927910222a7c29787fd03fe1a7c55d41ff83be100414f92fb03fe2adc029841c840f01ac68681d900fe072420285a10da22a4408d8785065a39ec47841c9827607640b0811b011603fc03f806b1a1a009c00d81d303aa08840e48789080a100475084f50712081c5048a03057a17541d18dba844304ec0b08027003607540e981d90236022c07f8d0d087e10c411084f509ee0e241d08a0b0df60eac93c82bd055722a480b8d168443058400d813b004e074c0ec81d500fe01ac68681c995220af434e413b83b2058408d808b01fe01fc0358d0d004e006c1558a911a12072455d822102761e1438a8ae505e22a7c14d91dd142a175c6dd429b880a45f209dcd0d03b201fc03580ff0116046c15581c9160a2a440b0829b027508860e48d0d0236076403580ff01160aac582807f15220584013801b04421b6417281d1056a23c468680ff0236076403f806b01160aac5488b0502c2072411082e50036009c36c81d1056a17da0e4c06b1a1a076407f808b02360aac6848161039207141968785142a18b44be42218ba601ac68681d900fe03fc045811b05562a446848161036210142018abb061208840e585e302762a7c3c2870f03ba2b944be8e69054226e410087f710463882110cb051522009c00d802123ba074476382b51e82088215ac195058622a2110c40108362a620ecc16100d6009c00d82b503b20884108c4050d9617cc2d041d98422046c04580ff00d634340ec84f50cce0d920ecc2b502c201fc0358d0d080a009c00d82c703b2074a163c21106310ad68a282fe8423084468680ff069e058403f806b080a009c00d91dd03b31b2c0ec85a08423058407f837705fd05860b082ed02c2046c04580ff00fe01ac686843f004e08443c2877f05562a4415a837f14590aae68684f5070e0b1a108c1610236022c07f806b1a1a0aac10884f5058f1b5474083a0855710fc013838084233434035807f1522046c58280ff087e009c4778195062222a415b823482c3046c07f807f00d634340b082ab058e2a445828d09063e28a4572862d042225f218fc2ab02c215f416380ff0116343408d8b0509e61b7403f8a9100d6101420187850efe269c5168e6913760cfc1e1831f07150f0e6c881b7037225941e8897e858f0aac08d808b01fe343427a82c714120eae3c48a22858f343408d82ab01fe022c27a84f702c201ac20284030e5e0eac3c489a5078606dc0dc82c712fa0f4615e827b025622a21e1c3a1086236441e5833f1aae26e480b8e1a875727a450584b5094e242489489f687470f246d643a18742283c3bf8a0a87431e243c08a2a858f256c3c489628557046c04580ff00d6343415584f50d920b1c1a7866707423acc4ad878112cd0e86579896086cb289c3c08a08869f022c19ac40508061cba163c2ab01fe022c27a8161023601ac68682c18d921014201872f1aca199c3808a87036e364419f89b10f0226f2155c2ab13c6073451242ab82c20aac1d0806b1a12058431680ff039a25bc18888d885570d3c8a281cd12a9058608d808b01fe01ac6868161080a13d40c0922f040f28043c48a148303101420182c714021e040c08a1882c3046c6868161142e1e145098a1513b6073620085ff08310586686806b01ce01fc0ec411b80fe01ac6868405023607342d380e70da205820e6c08b01fe01fc4e382c1039a274427a84f7138a270415589531d22081a155c07f138e07344e8808b080a100c397807f01fe022c0e689d109ee270427a89c5040e046c03f81cd13a203fc04584f5138a0cd44cb81b71b220b04035843f004e1b243a38701135626bc11d82ab196609ea19ac07f00d6343436a912d0e8e273c37d877d13a5073603582c11a1201fc686862d12da07344e787770f06274c4e2811b01fe01ac108c3110669073603f806b058234246868715023603fc0e6914512a507360e68d91225a06dc4cb41cd9a120eec66d411b81fe009c00d811b039a0d941088387071207521b2c0ff004e046c00d81cd23ba0cf403f89c700d634241b289970d8a0d044e783778746122a1b2c38707062744316896c8683271c0d88405004e006c200899703a644dc2f68811139221942ea85730b1d0736686807f039a27440358d090e2a33ca110cf8d03a5084603f811b1a1a2a441088f8d04410846013801b111644ca0e6c11b011603fc03f84f509ee27144e089cd00fe009c00d81cd0962273c74b9244839b01fc0e682078962273a0e6c5ff137d046e04580ff00fe01ac68684050236073427a86d10e8e27142d086fb13a61df44e685f3139d073603f806b1a1a05844e88d090e2a10146dd85a10d961b844e7411b81fe01fc0358d0d02360e2413382c102c21a7208dc0ff00fe10fc08d81cd06de28ca0e6c9d11a1a10fc013801b039a3a544e78a910eee274c1b2869e823710fc1bb8a32811703fc08d843f00fe022c10389d0811701fc0358d0d04220d0407389c701162fca1a0cd0d00d608441a091b100fe0f0c16389c707a2254c0db81b507550f4630289be878734340358211068246c4386807f1522) (ReplayFast.packedGroup 6 0x4ec36784bb1aca1c0408d8e910422074c11d814303020b042fd4143920212b44e1411b86ca2732041c207080a100c397808301821b24045810500d610f401287470e0204046798cc30212333a041c20701821b240458105087a10c4202801b0806009408d80831aca1cbc3808101021b33cc661810d18e504ee10380e9011601fc2028403138a079c4ce411b840e022c082843d0862101420180250802158c0c680fd0e5e34046798cc31a0a04343498c731f6630a207fc0e900fe046c07f89d10182022c082806b1a1a1014201808523620e3473486cd138213a4681411b81821b2456a40ff8182022c082806b087a10c407f86cf0a02046c045810501d2030407f86cf086210f428089a713e60d546798d0309ca2834188822081ff03fc045810501820214035811b82363422042c43d0862100c042850082373434389808b06b603a4082807f00d634a41558393258e35b413683cf1ccd03fe045810501d2009403f84311226269c0b5835519e6333c1c68e7122ee1f7411040e99f1a0306045807f00d634340ec811b01fe03a409d80c1152228a4684814305362854316897d1cf623ba0a1cb0513720d0c0128105087a0404200838d036636dc250852713fe123c67c413b81d203fc09d81430daa2b5209dc0e91a1a1e1407f81d900fe100454882f1153e04ec2ea8a17264a2a6209dc1d91a0d03a607f80250116041421e811b0202076403f806b1a1a101420089cf02762a444e883511a120bc435a870f0e261e0c54f89c501d224d449983bd25a6149c327866913861dbc28d86a503be16844e38acd0ae638346e68ddf10d6124c429413b80fe273c07f8ad50daa07fa07fc0250116041421e811b0202076403f80ff139a04ec0f6807f01fe05844cb89cf1a1a274c3bb818913a105860ec8d0d00fe03fc4e6813b139e274c3bb82b513a104ee045810500d610c400d80891cf6020a07fcd0d00fe0c64045811b03b20bfc07f877f137a289c1a1813b066a1b846dd413b828634343bf80250116041421e811b02020b1c0f640ff9a1a0bfc03f83190116046c4dc834319e60cd407f411b811601ac686816102360bfc38081c902862694511835502760cd4679411b9a1a01fc0b0806b139e27344e9877713a21c040e489970d7606242d48e93067a0dd41a089c7023625b218cc3a11a29058603f8d0d080a100c7348e7102c20c6458289cf15ba274218cc08b020a01ac21e84310036009436984fb0b520dd404481ed22ee4b1a0b0c403080a39a404581050862006c1888e1b06321d040b04319811604141888e1b087e009c38383b70eda4c7c0ec807f00d6343434e8a9083b301fc686802101820c644e789d10eee1e0c4e989c50636022c082807f0632343406089d1139e1e0c4e2877713a60c440358a911a121c4c38a843f004e03a449a8391126503a64d58105087a10c420180e91a72350c0ec838c863301ac686807f01822a440458105087e10c4013801b160a0bfc18883190112020c16186990cd208ec1308e1a863334340608b0505fe008418c831b876e1c1c18d8c910ed90c6618f80c10116041403f838d06310c7e04581051a1a030458282ff06220af218cc08b020a34340608b0505fe0c4403f8a91004210dc0d98b910d0e19a486288a883670c643c289b90366251218cc9bb0366251a188c43d004a040418d80fc85ff2b943c2877f14590af6082843d0862100c0f681d991121402060c08b020a01ac686843d004a03040ff86d50392040456a82bd0efe0e844de8a27058e07b40ec84f1122a12d44fa42c78daa2b540828431003602240418385058606cc454818d12910af636a8ad50116041403f806b1a1a10c400d89d30efa271415a8089070a16a476384f1120212d44e042b580fe343436a8ad513a61df44e280250116041421e806b03920404201840103da3a7c0ec84f10ac624044e0849b0952270a0ffc07f0286265c0c48485138212d425389012252270a0c4cd0d00d601fc04581050862101400d840103fe274c3be89cd138a13c44e0833519e60d741a4896d135608b43808e7f138e0ad40c48ccf022631cc7e387e90d32336c87a81b70bda254a0c4c025087a03f420184010312051c24f87a6856b008421b8c87013507fe37d8105087a10c42028403004a1cbc6b286d309f6387c67980fd0692386c4d541439a1a100c3bf814303fe081a155c08b020a10f40128221020245dc738420780d616a404581050862006c103806b0b52022c082843d004a4172110c1050862006c103d0f703d907fe04581051a1a10f421884fb066a33cc1e583550686333c4d489950ac639c20d9c34303650306045807f080a100c4e780c103fe26940f3c35503cd07fe045807f139e01ac2028403039226e41a181e78e5e33ca0ecc6d5080a100c3978ec683931b5438083710e8d03060608a2282c307b41ba808881833434045807f139e030409d870101fd04ee03585a91a1a022c03f89cf0182009c00d87451d261b5450a89a501fe0dd40ea897d023706e466d40ff9a06041421e84310036009408089b903da330c960808301d206344a240c1820a10f421883a114161bec6b286d309f627c42728d02811701fc686843f08621014013840301fe022c08d816103b204ec0e481e709ea13dc1d086fb03fe282c1d590430e5e359406082130555))))) (q (q (q (ReplayFast.packedGroup 6 0x247a1d2c30d0dc622b4888434192c20d0450d437d88061004298849a826f0df409b43a1a32e039c1ec40c9819227cc49784e51419032606484e312450dfe034843f08620b2c15f864881fb10c400d83a4811701ac034843d004a02a41f38193031603f4956837f011612cc47a41b3880610041d088050366282c252909713fd12b620287e4895727241a189b4816b02d42ed85d714390e8e36883a2894f249c484816b1389128e034860315690e8e20283a28927273c150896288ab01a420084190836018430343f5880a48ba1c4c997129e0a7c4c1413180d2006c1c4807d02610fc6034840107df017c20d435f952a284a1acc84910ba1e321a9c43d086e1d7c29a431b863627441af899686370c6c4d3835312fd0c6e1ac831a8537039c14d919687bf048c76b43a586ce0e921eec7b505fd0f660578ce2875728ac50c89a924c2259a1d4c989132212dc47e43a586d202221c8c43d086e0b0429a437b880a100c1bd435f85b20d7c18d42af855e08d21c2c6b5061a1864371432d8d6a0c341d286e285931b4456a4143937e27640a189e10f123434013801b004200943dd82c902de05c4490839112050b264f2839d13b227843c48d0d061a01a4202840307ae20cc3fd84b113aa1b4c19692ff0dce33a416182c90d2216841c2432d865a0f0a0a1c9bf07a227943c0839d0756343419e87a313c6050c1ac8357116e25bc4cc8e7525220ea44aa830907ad0f463cb806a818f031c4ec43b7937e27644f283b7018f278453f89d9080212c44ea80c715010cb619e802700360084012832d0db624841aa8998878729fc4ec43b78f0234343d189e307560cf41ac8357068a25bc4cc89ad2522255414f822d130d0eae3c08d0d0f46278c0a188b71cea22c444086f51c4627541d5904102be05a40b8893724ae240a1d5c3090616255448186012245050e88881430a06142c49b82b513ad0ea60b890e112050e164f0895513b6176c013801b03a225bc0da863f19c6261c3e2860886ef07341038377130d073603587750d6a101420188b1110207344ea86d70906397c26f86270e390dde034840308024444281849b011e275c2898936839b129c25a880680d323b40e68069070a2362034c37700d10e1647684010832006c010841b221644a41c243a38c6e17d42d0437b8daa1ac20edc22d136d01a6476837b1a1a01a43d181da87230cb41c8438591de236c25388dc87030e741cb89bc86f70dec1c288d50702238a1c2c0690d920e1447143a183660e46402912909622a221c5c6b70baa1b8a1c2c37b11aa01a43c08ad511e50e063c488ee86ff4ab4491437b80d201ac3d588ec86ef01a41a7c403122d0cb6369840309ee1222195c9a5036e2852173c40508020cac2e541cd839a23620ffca270caa286a05aca150bb22842034c8f100d607fc00d8021107e0194034805311da44a417380b50f5e1ec419685ff0dde396435983771916256c500899d138a07742eb81b7069d0dde0ff801b004220fc032806911da02d42ff912311b50d3e1ab9276816b02d447742e791da07fc00d8021107e01a44738205880217ac20c41c788021a2c20c40b5816a07fc41f8027004a006c010912700ca44a425588dc816b07fc00d8021107e01ac03488ed08021ed499284190ba617ac05a834f11aa01ac3ba88f10d6a453c44d87fd061e07fc00d8021107e019402988ed0542239447388cf06ee476482c88c711a206c41c182e6816b07fc46588f10d6a01ac3ba883f00a60c3c8a7889b113a1ff473a820503ba02d44e48a11038e162c4da822d12e90dde1ad87750d6a1b8c44a888108061e74479865f11b63a6444488d086eb08b40f3895086cb258c2ea895c8397072c18f4351887e10c43218fdb0c910d3e0ff88ca868307742604335944a268c1ab89cc865b1b2c00d802100d201942fc8e58865710fc00d8021086e00942009323264219ca188c06b0eea101420089a314462b142e98ea106210c7e202837a863b10142018fc2863725b41ab896a8633288c188ca1b0baa284a0ffc1ff11d90c164f084af13ad06ce40281b3096a12cc50541b3921206cc4884221860a241c1108904860b0c1411084ad13d10c164fb84b313cd0bfe3d8879f058f0b04155c2c7055627dc25b89fe858f242448884ab120d0b0621e8403086e100424d849f019e14ea15ac4030802033c25142ab895e12b450542218952129448441ff83fe203a108caad13b9081e32a905483b7009c00d8021004a076a0ffc60311b1079e37b8397068a0caa0edc8c5224d076651483ef142d072620286b30d7a1ad42d38a14838f0e5c1a283d2836712c4401419d8c3a1caa0cbc6c705b906262b0912e83030b2c955404f851e013a0b0c4551f4d050e3bc83a881c70c74071413b88ea3d5208dc0191edd03fe018915a81d3116426340c1895e243a057c0af12ba253c0dc894a816b076c0ee898c8117022c0cb819f118d022e013801b004200944938193224d02160e380e68107100c279830480ff101420089dd0bda2552035cd0d00d6022c08280c101fe020c0428d0900fe0674516407f8182343404180b50116041404280e900fe1dec4d3835519e60e341988220816b022c08280c10106021403f806b1a1a02d44e8408381d203fc060808b020a01fc0358d0d087e10f4218802700361b24103808309f6) (q (ReplayFast.packedGroup 6 0xdb411181e1047505a605e82e9067a073405785ab02d2181c0e2831082d30ba4139807f00d210046e68ca902d207bc0308f7318a905a6139843d004e006c01281d323ba0db408082bd125502f60e6807f00d601a4013801b094602f434882c303a2338a05ec07f09460cf40e680af00d610fc0138401017a05a46718d951b1a1a14227846b1b3a210c2d88eb91f7247c411a823b0d7a0d9c1b6858f0712219c1808fd482d301fc251801b1ddd04a64b3829f13a502f603f84a3039a02bc21f843d004e006c13e80bd03a2074c172836d0252342c33492ce8253114c814843f087a21244438dfd0ea24b3a05ec06b0eea10046718d951b1a1a142278d9d08d616c42d988431092210475c8edd110e20e47dc91f1054a44546fe86bd0dea0e742c78861115e205c3ac8041092a102a057c07f00d601a421f843107f2009c00d8401047a02f40b481cd031e34240f484a303a208d411c82b7056202240f58b8d0252048c1b783a1015e1a146ca8d971aae34bc6ce844f222d07ae0da8d8d03ab091c6c841b5849a4bca0c7c0bd039a08f40b485ab00d610fc20280270036100c0c781b50c0e07ac3738cfd040207546cd4201847a01a421f8027047e0abc6d741eb83d60804034823d087e009c157829a840308f421f8027003607560ea8e0506f507ae11e80270036091c121820103aa085c36a81eb05d50806035840508061b9c6c841b5817a08f40b481cd031e01fc03580270036128c68487910f561a440e882010536124c15081b5138d0a6e035840508063634373824d19d106d603587750d6e06d48a88573212a163a100c0bd039a01ac3ba895d12c6259c4a986b70ae60c341ce86e3113622744328e750b1e093412183d2839b16ac03f8319016a128c1b2418f847a01fc0358405004e100c2008de70dce36ec123824d1b5a338c89e841c82d301ac21f843125fe192a05ec23d00fe01ac21f8431017a05a405e806b08061c94864806b0e4a01fc1d1823d08063a6c8924169838e192205ec16903de08f40e69197031e0c7405e41eb847a10fc0139242831f08f41088a22817b08f40b481ef039a465c0d88211017a07740358775061e063c3ff889d0dc61ae435a8a25059227bc36d834f058d063e11e81ef0536084410081eb053228c46de898f139a063c1d685b8839b08f410880bd02d20774035877500d210fc202802707ea169c18f86b31446453c44d87fd039a0c6c11a82b305e208fc1238d9a85e313041268dae839b01ac3ba8a23073e268a0b4c23d02d20734108c07f094617d414d41cd80fe01a44b085fd156905a611e806b087e10c40b492ff0c9105a603f81c700d5050e21f84310c92031e97f806a817b174c11e807f00d20a6c030842280ff277c035816900fe1ec40a1407f93be101420081cd0bda02f42e9821100fe18dc256407f839a277c0f780bd0ba6101420085ed042227840b489e500fe01ac3ba89e30dea031c3da8377137d07361c880bd0ba6277c0358775080225544f08ab70bb627744ed87c505e215d44c389e50c9e1a041d384ad13c61bd40e690468723277c03587b107a2050e3d783b702850e1635a806b0eea0c34371889511020fe41c28721097e3ff2182c11304a201ea05ec391078602f4201840109360c1421684030802126c4eb89df00d61a44342883708d6210424f848f1b4d0c1605e89df00d615744ec87a90f5e1e74182449f93be01ac3458d09117e1dd41fc84b10f521ebc3ce87b513c627844f289bf0d6a143c1ce83c720ee41ea1e1c391017a137c0af85570ad627621d2c29f139d0c76974831c860b1ed40358775060905a64ef83a500d5059e201840106fa425c0b3816911ed0e464ef806b07220e963cb879d018d0e4628189df00d61dd41c887a90f5e1ed4182c9e513c627844df81858d6a0e920b4c90902d2240205ec0bd060a01ac2b289df00d210f4201843708020e443cb83c3212e0612216d2031b990c1605e89df00d601a4216848d093e1ebc0cd83051205127e216849f0963151c4ec449f891a277c0358ddf0d2236ac4ec8a830f620f441db442d8802100c90042b580d61a443448de8820701ac6a386851a9503de0358dad0d0a36c205ec4011ad635c405e80f71ade0ad490140f7817a277c035868b1a121a146ba83f901ee15042b084711ada21048ed8157197503de05e89df00d6100421e8403086e056424f853513b21e5c54140bd93be01ac3458d090d0a35d430684011ad6115c3488d5d087a008421b809b04fa12c475c8103017a14ec3a880f70cb502f62008d6b08ae277c0358775087a10dc2a087af0f3a1ed42b084710a7e29f46b68841091a26fc8f98839081224dc4f08903061a40ec2d980bd1061040e1fc89df00d61a146ba868b1a12183445f84011ad6115c258842d086e008404d827d020612ec83e8470896310dc01089df00d61a146ba868b1a12026c13e84011ad6115c21e8843110611b42a084b0897735bc20184010a1e144449d44b19ade10dc01089df00d61a146ba868b1a12183404d827d080235ac22b83f909622304238893d1086212421688870a2237f2258c5471add040e6b7843d004a141c2648509129232ec7b2810282e305c44e6448981fa08ea181c06b08061b4c24487271ac903060608a2286030c04181895287b31d7c6b24171853e263a0b6c16d02e2) (ReplayFast.packedGroup 6 0x27241ce806b0eea05bc81f83d709560a7c116898c820701fc2518d0900d601a421f8405004e006c201823d04220744508862d046a287c15b86e703d5040648584b513d903de1f387c0818301fc200841b018201fc0348061004a100420c8a1b0bca009c00d81d306be336a060c07f0802106c06084011a010306227807f00d2017c01280f70a8211a442088390182102207bc403111206ca057c09d00d100960358025020202bc3458d06815f009408080f7015e01ac034843f0862100c2008d071a024bfc0de864300fa166c639925f020615045464103886210fc321859900d201ac21e84030f82064c8e18136804b00946844101839a02bc2d5807f0202128c31c8aa6820307342e9807f00d2050c55282bb01fb01846be40f7804a02bc2d5806b010a342434580f7080234042278431087e01ac34592ff0c86166c201929b087a140468180c90a82099492f8ec318e503de03f8403090e1b5c22a40d5890e034621f84310da61b5c32140858802106403f402580fe10040129325004a189c057806b0eea1014511897b0396268c1838085154a301444a880d01a20fd42d386d713de065c51289a300d20cf419a8361057e384c49540d18b56189c0128a23015e25ec0e58085154a25840ee89a300d61dd4602889b0ffa224c4578869060e15f40d88ac50682080c14c805301a21c34319887f101203544e68171067e076a06ac5ab00d61dd41df8795054a289c0ff82070d4216d2068c9a300d2289419a83611256064c03e80b0810b01fc2fe8084817b01a421e843109f204da012c0bd00fe100420d806b01fa1a1407b8069004a034467481c510861f4c06a8d5d060a027464d40d5814601a2068c07f00d2017c01280af0202040c0688129170e189c200806901aa02740518adb078e0d6c8418c8c825301ac07e868500fe01a402f8101015e009408180d10c1a100431380d5039a36dc2d981c5170e4a2442488411dba221c41c91150cb602740518c9f1ac63fb4105818481a301fc25180d100d61954094879d04fa01ac01084370f760aac1be809a82070f74035410180fe01a402f80fd00d61a1425180251b7e07144248edd02020f740b3410180d231840518d7481fb03dc03f84a300d200940e68627015e16ac2008dbb1b5a063c20e86970c9e059c56d83c7014635c207bc07f080203dc02e841c81a30734057870d01a202f45c382b481ef02bc2d5806b00d21a444bd82bb0c0d034601281cd0b5601ac21f843701a203dc6dd8dbf0d0a19cc3b0879315aa33e450487330a8636e207bc0d10e1a00940e68627015e01fc0358775080202f425187910f5603dc0b380d5251211ac1e283c11086212475c8edd0c6218cc15186111da221a44378893116a0e2c3ab8a2a81a31c340578b86817b16ac0b44025804a01ac20284030dcd00960e685ab00fe01ac3ba80bd02d2128c07e80d1056a03dc0b3802502da073403f84a30362189c057830d0392224c4348823020225944a58375129904067688a17131625cc0f3822d136500962d581cd017a05a406882b501ee03f403f84a3067a02bc0358775087a009450a8963139e28a44be85871da207cc195886b10e20e0c1b688811cea24b408089b902060e5c28e4167839a059c1d2896282cf01ac3ba816702db271c47f895282cf077c0358775053e0c344ae838b23ca3832068c0fd00fe16ac0e680bd02d2128c19e80af00d61dd4068827d0caa059c4be896d12fe25a4196416784fa03fc130864f038a210403f84a3067a01ac3ba843f087a10c41fc802704760cc41b6837319060eac8ed879d09fe3292068c07f00d216ac0e680bd02d203f4057840103c20fbc035879d01a225f44b884b711f50346035879d00fe128c068822d0751034619e806b0eea10fc013816d07060c9c11d80d102ce25744b18965129e254c1ba85870b460b6c4134167867a189c19581d913a20eec4e340d180d200840128167011e03420b6c201042e07a4253816d02de23d210bc96312b612dc47c4201939e240425b89c483d3189c03587750612076450a8a0b145224b44dc858709ce0e5c41a92bc83b30c240d8806b0eea072444e8e7507aa0e5c17741c980d61dd40ec81c90dc5078607e807f0b5607340b484a3067a02bc03587750f760fc40f0898112ce0eac4e98a2b14322454184838306da0e048a88931113a05ac8a341e18a8203f42d581cd017a05a405781e103d106161ce86f500d61dd40c241e180fe0fc42a0864f067a02bc035877500d2071407f88431092210475c8edd107a47c415282a3222a1bd40f0839d03ba07d41308c1f0146323410081858eb20614459891101ae206a100cc8d0802328c012850302c215ac8838c8283d303fc327833d00d207144218eb923e2078416182611935078637a806b0eea25f44b688bd070a061207ec07f0b56073405e8169094601a4057806b087e009c165879f031e1a140f481e101ee03fc07e8c9a83c30efc10081c5108621243e98edd205a07841524201877e19541528edd249903f613080fd047107a619e806b0eea26041bc83aa83c309f421f8027091232b20e2c401205211ac2278dd0831f01ac3cf806905960efc313843f086e10046e686971b5a19f4227827d233905a622a807e817b0cf40e685ab00fe01a421f8027017a0ba40b48ce30c0e0aec0308311062a))) (q (q (ReplayFast.packedGroup 6 0x8160858dc301e1080e97b8ce481af035c02e8ccf18524bdc66d41e98406333a0cac461032a07a2081c44904e202840818f9082ef12fc247851508121d442d58e4a81b704e48e740d7999e08141058c7280870d8c1fd810b098613b40ee84ef08fe1204309861504221f1c42988a30e3e0f3c23b817701ae036c254813d0085082e972820a84230f1c889817b0ca647aa105cccf0422082c97b8c468423335c105cccf040f113c0f18ffe840b329497282038aba337c23888451d7643bc61542018892187471e41ff878e353a0f9c019155507ae2ab83cf1ffe212c214899302ed07a62308e3b0301079e0fa90f883c7336c4228ebb1c7230a20f0c7390d161922033c033013a019a0eec0731fd5076e12c8eda83b3113c97141d38a8e3b0a023c3330471006e00d804683a3006c3b341cd803640ca0e5c01b1e9d072600d92ec838f006c71f41c580364a0a0dec01b0b0106de00d866c8367006c7ef419780363cca0cac01b0df9064e00d902e831f006c7e44185803639020c0c01b088500a600d802882e318340388031049e40b477387d10fa61384903416f8036098c842861708ca38fc149832f111a405419981af0af21ac433e84d300d105b64538d8482d70a4c75640b7816e43220b4c07b0fa6210c227906e818f006c33f8617088a38fc06384390d4e16f483f857a82cf006c8d241659132161490641459aa2182c3174143a2ca08e205ec58503ee02f2036c4bf0a8601b4277413788c61fb2098c01b088e0c8423184cb196a1fb2048c68b1ed1023600d803716da3eb40d48e8b0122023497680290e1211e4864412984c20262081c0a1051504062bc918a81fb07e46d040d59f7e0512068c7cf192d032608c8dc0818f006c30b8465088a4c747ba40c18e3618c443c9222817b18cc0038357055102d62cd8e8a815f028c045828f2441022e05192ba810b078c2f38e72810741dc3e8407f9fee3c92035c01b1fa646947384069803632e4943876e80bf07dc612402780a2412422f827d24821052012d2471b6a07f40fc8d8e804308d45ac8fa08037009403f806b087e10c4201840100be006c3d784190bf2190c01385030936008405a8dce8043009c035802500361ebc21f8799086e01fc20084190bde19cc2a083f90042123c6e888c3144e143c7fe402780d6009400d87af00fe100420c86e50f660fc4201890f004e020c24185610ace35bc4e6816b1255009e013806b004a006c3d7807f07e2243c25489ee804f01ac012801b0f5e10fc3cc843700fe100420c85ef0ce610c402f85f90c8609dc2a080211b9e37846f684570ac2159405784691bb235cc6558843108204543e98839239a01da010c06b004a006c3d7843f0f3210dc03f840108321b942fc805f087a00841748027094235946c0870a804f009400d806b0f5e27f200dc027004a01fc03580850bfe1b94034801b13fa282420184a5111227ba034c06b0806100424d83d90581009e012807f00d210040308605083d006e012807f00d6009c00d84010bf21b940e98d6506a6022c6ca8d99016b123c4fe408b80d60094372807f0bf2100c05a8487011502d64cd89f9036e2562045ca95140212944f5405f804a01fc03587a50f1e0b04034840106060fbc110402580fe10fc218840100be02d4012808b0c86179420c408b804a017c035840508021a0434585ca804b02d4045805f00fe01ac01281c70f81009602f807f00d6071c012807f07e2242c50e808b016a01ac3dc82df095e27ea05ac0c700bd022e035808b25fe017a045c05f00fe01ac034843f08620dfc045879f0c92190c05a80c101aa02f407e8aa8817b022c218843f00be01ac3cf8643016a030432487a1087a101420085cb0eba359406884f9017a032468140bd817a01a206ac08b086210fc02f806b0f3e190c05a80c10c921e84034843d080a100406a85cb0eba359406884f91bae032405ec19301790356012806b01161e7c50d40c180be189c012807f00d61dd420284030ba616642f28e69143a287c4d089b50dee0d2c7e7408b80fe0fc404540b5862610fc218864906f20d42045c05f00d6100c04580850d160352045c05f004a01fc035843f08621014200808b0c86128c340868b0b96341c05a895e8117017c1bf8ceb004a01fc060808b0bca040450e40c180be009403f8401083a30a42cd85fd0bca336c0fa895e8117341c03f806b00d2018404587b505ce2aa2045c05f004a01fc035843d086210043db84f90d02022c681839b199e155c501405f80fe030410280c100d20094200810312ea0b0c02f8da7089e40942358c47108220e42068001013a3fb464d405f804a04a450f80c100fe01a4035843d0862100409887b5140604dc49484ff09ce37248128c5100be0bfa09bc06b0f6a01a4081897500fe01f40c082fe8263009450e8129143e1ad403480c1020625d4161807f0946257c035877513920a7c4c68131045a19a44da8697068a0e5c2e98525229d04c601289c9143e287403f84a312be0c3c0358775080228843dd839d07e2242c098816b06b60f544199325112e4544508413180fe0fc4485806912ea1004494807d032a023c49f81651ad64284646412980d20304012810312ea0b0c50e807f0946257c187806b0eea0e8c3c887ab0f5228445108a0322a2227473a8129125204c4753878a8253) (ReplayFast.packedGroup 6 0x75661f82aa81eb03d402041b5836a010410380f5835200dc04e80451e8629bc07a8028836b095c0208075036a0754108808d053d07560208207023a3ec468481b5836a081c667844f044247b467541b5987e081a09bc1b503a9010668182570086078c66d81f3187e333c15a8043008204da0f9ccdb0086113c61f8ccf1ffe211475d8fb71851078e03a8211187e010a0b2c6270ba64aa209bc87d02c9042604f80988087095c0218cea816b027c5c94041889e11ac420883910921f0c76e88430fde090c020405f83fa017a021c44f021211ac4248edd03c6333c1558043216e04dc05a8cf3032707f48fd40b5816a341a09bc043089e042423588491dba078c66782ab1852330c85b844f19e6064c630827d026e3412021c04322c2336a021c1e3080e01d402181090c4e05540f180750086113c084846b108220e442487c31dba210c3f78ccf0556111c19082b119b505562e98299044e31040fb82708213085c15b81e30556342466180530532101c03a804303fa174c113841d199e07cc084926900560554685410983fa0a6402985d3044e28ec679810915d201f45a4823f19b507ce5b98ccf0532185c34082b924d209e40f942b981de0fcc5b342b798520ad6019809d1ede34220f1c2ab025637ec22387e9089e078c23542b39d7640d2158c23d00810abe6918c2b204e3472155cd03040f095c103416599d206d40b2429b8aae333a103c29b040e330c1fd809d1cba0acc684429b8556081c614902705350aae1038cc300ea084415583fb1a12489c14dcd231a15081e03a82af199e08441038ceb00ea084497282b0840f113c7ff88451d76081c14d42b199b6342442c82b0855f0abc7b883fb1a12330c159d2270563446c68542af99d6113c614906f108a3aec71c8cda82cb1c6c0b242ab813e397208dc2650c3a046c977429f98ae348c8138dec8083161422781f72166177400385e105520a8c2d786bb060e0b741cc880b102e0104248840a8517101c113841d0536333c1458d9118820f1c0fe8b6716e648145b7429b9b1a3edc623428b9f6e07dc87c8c4c84ef413c6ed4271883a315c136c0e720f109368ac8c96847313540c0422b9f523752111d1ff0fd105162318cc4816b02d4223822a816b333c05a88991086212475c8edd044615f467590b71a1233cc630824704fa0512111c8491dba42dc77681ef1a1233cc8fd8cea84230584108904f0472088c0b082111a46113c6678c9b23da08ee8e38c9e847305841088d23195605847bb8210844705841088d2318ed006e01a81a90b6e46f400d8290844321f46794217811a3422108c16118e6085c108844f199e340c11191ed044233aa111c435089e0fec6798d0b222e42c466142219076342a10bc211199e08ac681844f07f6342c675911723da330c4098cf28423084405a8d088423379c046c08d1cb90676232819682f73c840c24161808631ca091c4d1024504a630e82631c39048e093819c8087010c0918ccf042205ec0b08447025105862ae844f08d2210441e92f7088e314c0b08465186e13440cb421182f6333c2278d990aba11a44208839107a455c0b08c4121aa34ba094c09d02520c82105c22118ad07a630b8f66815702ac6fc41dd8e96458a0c9c54f08da14e41f0417b888e18840c941238086342c66d8ccf25ee30a42ae90b91092212c76e84290066111c41d809d251a01146758105025e05ec67940ef83fe33c41e58ce881af0ebc15c404fa1e23d22021c0d718e6010c10881e9089e333c0278ce303ba351c1058dad024603bc6dd420ba3da21f46dd41dd889e0fec88b911b1bd1013e0218ccf0422013c0f440ef849a018e38d85571ffe210c1b18eb91e69013e027806301de0174022809d0a06155c43e8b0319d215ac6d888df10a103be0778062824702ac09140ef80ba3f446d54063889e0fec04e805d008a34d488b8b031b61013e22791ed009e018c2ab844f08da21048f6809d01de12fc2818557240e15ac46f40ef808a027443e8b031b7d018e7e88216809f082c121844f23da00cc0ee80ef1a720274130804f00c507761218557089e11b4425842910923b7442187df06c621048f683fb1986042c8ed84c303ba32c43058223085e08d6019809d008a1fb478f827d02720a8c43981748447341404e804508c6431c0c081390a3e14b433d8f388417155c227846d0446113c8f680ef041634ba077c3fb089e155c2368843097e212c2148841107a1f7c8f6810b23b604fc077855122d1088e1118d2f1fa23662111c84107f6446c8ed8d9c824709b409192be82f70f1c87c887302f5010e10881e91b36010c110c05d1b5d010e667911b1bda113c7ff884b0852212476e8557008621f467e9113219e09f409c809d2575010e2278fff109610a4420883910923b7442185570086352210bc87d19f108460f48dd7199e365c6ec8033013a01740228da904862c0c0278ddb00c609846dc9029078e011404e80331092212c76e842918c243e413e81ef0fda3d140328463020a034c8e2817a80c7011404e80330642292c217910b1e3e1fb43f380631fe6439451c83171485081609c87ea840716a45d141e9999e07a461492f70406095c8a188430fbe113c1088ce72016001466b91ed19b2188443e82610526081465e4211889e0fec9138cd7197a47b4105c87d19b1)) (q (ReplayFast.packedGroup 6 0x4c44000876502ae08369128d04841700ac96380b7032a01c40208d03041a011405190070c1a093468241d9816e0654227804319d502de684805d0082450410581d9008200d40ca844f19d6341c76a803900021f6c1228cf303522db409485b725d200a405b82908417082c020821122820654020802b0df2205468d810f22d63322108c20b03b206540208ed50072084466782170146401c6708d18842f01040ca81191d464334679421182be33dc8668cd28417076410580412282341a105c1951daa40a40008ff683b301740ec41e9823233ca0eccd0903b201040ca820b1b62185c2228a69038e059c66784cf099a13446d590c91a6a153c7e081e303d2041c09f884b01de4782105c1950082113c1058ccf041b29a4685420b841608347bb8dbe841b0914797420b9a16185c0f4859f0b2e11146c981c683b307646678fa51a1507660ca80410056113c0ec8daf1bda37648b791c71b7907660ec8d0a840b059c63c41f3899a43220f4c2751c39078e222868103d107762a184ea83b33ddc02041d58426094a0d7c61b0471017e149805e808301040cac02b18e505c600f8aaa823f098c75640fd888a185c341828704b2362480a8f991db61b442bc81af02e101060208cda815f05248344041808203f40578407089e0104018811f2046333c26f8a490ba6154c0ec8469047a210c3e980770ab20884082805d014e10846118a5510be05242b482890d1e0fb48008229034102be2278031023e408c6678207015e3e9461340af8062113c1039023199e02bc67740cd847a033208fc1950082113c01887db047a092c0ea811f0d0601741028c50823f342c22782071492174c20385ad023e20ea0eac44f040e33aa0cac04114923422091cab3024636a20b8c287254206549514093814e024a091cdaf024634d20b0c0fb1a5d047e105805d014e107452b83f72315024e6ff8d2720a60a542328149003e047a029c0a720090106049805302c2492c020409380a600ac63c86930082014c015861e80a7336c0298d06811748ec751407588c6083410e80d480a7022c0188041053200ac227805302be075c2ae807508d2093c125884304161f4c03b900d192a14146dc4053999e05c40ea8ccf014e1a34049840700a6106c52241d58d1a00c402e81dd012708f4049417183e601740b84093814e0b348c58285003e0b4c04b809307c6461c0a48faa82e3314462b817103a9022e04581e3199e01040eb805d185d022e02081e30116093c66782170421088602e8c30842f0a6406381d70415084602081e30116092c127821082f705ec719421184221a3441d861d235e36fa108c83b1bd9022e0f1808b199d078e0f182110082085c34981bd1a3d085e10b805d037a319a10bc4070a8e4894247803900ba10840538a5314aa0a1425080928423078c7b5824f1a4108168c08c4c83c701040f18407014e0174346908a83c701040f181f3814e3fbc349824f249237820f1cf7900ba30c402e80ff186507567bc8c5883a7159c90841778ea23f92057c1d3006240a43ed884304961f4c674855919da48ec65f408b806201d62278d3e808333ac020922b19b501060bb802b080e058403a81d5195a32a40208cab088a02bc60f8fa90146329c24785470ca211c40f18849108232bc443883d1d8a0b5413e8139011502be015803f03e648942468e03194d010601583fb008218348148c1f10823ea40228ca7244a46ac7ad8c83097a048490a92350292051c00b8337015d078e2b3873714ba3cdc24d84cd09f1075603a816102ee00ac6568ca522c2307c90481d38ca2113c2a9846910820fec8fe922482ef00ac227820502ee36346d681d31b52031c2a48dae83a7363401885531d8611a411e824f1566210c6d787d30c2e0a4c2ac8ead1a6905de102844f02ee00c47c4824103c607540e993111d8615746678fa91bbe031c6f041d5889e3154063931103a9078e102817704823e24018844f03ba074c761855304563bc20eec44f25c631420bbc205089e338c0bb80c71b3648fc988417788ca113c6cb855308d2210c42087d3107220f40ee81e30c2e19fc0bb8d991f52333c80680011f3610320f1c44f1b36078c9708ccf252634ba0eecd970aa600ac2278c410422075c6cc81dd199d084622786930a8e48946218469000221049888839107a05dc6224207806248720e9c44f03a50816102802b18dd08160b08fa500ea00ac8b08c1a83e7113c71c87c920c1078e938916e83bb00b476184691566210c91d87d3232a34ba0eacd9b1f12315a0dac44f030f00b498841558c420a4c23285030cee19f434287511ce2081428c40ad8062090469f4075805631b202fc617030d010e1249082808300ac64c9161193500ae020802b008600dc02f4043808601d2055c7431f31010e0208125008501d603a80ad02c2010c0158041088e02ac0ee883b18b23fec6ce40ad805602b4020405f84d2443c021402b99d6010402190d50082010c09284470fd206d40208043024a1344223807502aa30fc0b085d3044e017c34d873709fe3f9c2a084711092211476e8ebb05160f7c015886d18b23384629405f880e174c20e805f16e505560da804300ea101c61f81610ba60554113841d1dc906d6020804309a2111c0ce40f58cc20602020c04101ea0aaa020c04100ea075410881b5055d) (ReplayFast.packedGroup 6 0x1f4c1498ead0ab230d2055c053097e150c228807501aa017c327811b021e081c0fc80d1015611a401d803d044e211475d9071052641246d180b1031a062c5a98b6906160a0208dc45100a211742e08e4b082a1d442469036821f01d406a805301b6017c14990491b4602c40a4854308a200c476184690482210c9338d3680a701d402f810f00a6046c9788c52823739b462a4053821e01d406a805f00a64bc4149805f2092368c78b80b10272052401281691aa9014e0288e6d1a4e014c2ab85551b0e46b46c54053851a368c09c80511a4e39b4018811b02ae3c34029411b8062361c80681150fae103c3ad410f81aa01d402f85d3023605ac113855325e2312c0fb884f04fa41246d180b1031a05fc0a48aeb021e30ea0b5cc5300a20a346d18d27006246b40ab80530fa6210c7938c5a8237154c08d4169821e047e2618b88823703542e9807500be046c113829303f241246d1928b016206340bf814915d6043c6a2411b88ba0a343418fe51b460ef484785c900a22afc69381f90ba6017c2118d7f21322dbc2988e5123220b1415d83230f822e7439c824b19f10356652807501aa48dc6544101891a145206ac0d50236325c420883d10921f0c25f854308a2140c02f85d300ea040411381f900a2467c3408caf023e0a4c034c68100a2117430b90491b4643140348139031618ec28c8b690ef62df208fc0b10ada28f208dc07500be035408092f1194d040622e86170d060a340558da30cf2174c21190990a62329a06dc4bf0a8611440288683051a2afc6d1805510b6211a06ac05f183501d603a80011b9101d60da80750aa6000498d8da6819b043c5c440758062033406d861708ca1a0c1468679211e00040808f790b86333c2ab900d0fae39146e591ad0ed2374c03a80d5023636dc0d087172366350208dc26f214504060008dcc819b00c4228854320463b0c0668cce81b7423c2e98100812f498c04b40698a06119404b8e19218a04e40a7818b0a3201a45b4867d0efe0752055c4bf0a861144146868301a200e464b8abf1c3202ac42040d181a2390a057c04500ba119414a816f03d5017e972805f015e046c0b38c991a5e36642288fa51aae041c7e0854f023d02be6cb80af1f4a355c64c8d2f1e76210c3e987df201a001406d80ec823f466c42180050fbe48ca057c05d0c2e02bc6ab8d971e7a326488e823d02d62aca02fd2e518e605a408f820d0062017410881671b5240343e988431e4a017c67842119b56054c69a41eba5ce02520b4cc730062047c0b48fa902ce32ec6b692990ab105a6639816903d608448288fa51ae108467d787d31086213c13e904901463f5c6b741eb80ba3e946ae416980ba3e946678001194608346d3411f8fc2087408d804500ba0884828811f1952377c6eb8dad048211448b7411f8236185c10881f702d2213c7d7824104fa1f4c2c888431f82047c67c4169823608440fb8ca5194e155c22884bf192e21244208edd107a43e48cf8c9f0d0232bc0f583cf231e0414153823d02d108466d58da90422326a110c001023608846518faf0fa6210c7e08ecf1be5088602e8da6843b02bc66741db88ba076c0eb42178a6219f2108c03108a2408a106c55d2635082e6d582071b3107ee76e8f5e83af1a0c12c92a11ce207ea0eac5ab0bbd06f6125824119d106d60008c74834b00c412592e282df011466a82f501860894024404784c6011a08ec29310022c0c70d8a76823711140b740878892099408d811d010d046e224811a8343055c12c8dc6832b06a412f925d0c8905c630b8b0304c605c20bbc1d11d363d620b7c4d1038d02de30b82931f6a08da035c4650c2e0a4c33e86770d0201ac0d983bd0fd502ae41e805588ca04e404781770a31014e2ac900d197501068c986af09ba1aa42d2403f84f2008a015d2471839008e22481c70c2e11941498237155605bc756801f0af21aa435284dd192214b433e4001889e0acc00040179b7e3dec6a54001804601040ca8001016e005c01f87e303de094c0da4023832a02dc0eb8cce802f065405b802d200602dc0ca80411e3a3c0c0de80ab002e069467e4017889e11ac11e88451d7602dc01f8195005a015406987e303de04140298041005604340ea8ccf242a05240538017004606841f48f9e83ab06540898cf2815706f468480b7032a3c0c11e80530082111442b80ab016e341c8138d0a837b075467580b7032a3c0c11e802d00a6010401591671b7a09146dd84450b363924338861d037a36fc376864b19f2435c814870d0a9a1d4c150835883ab342467580b7032a00b48b380530082341c2cd8128834b044c4478cce82d309f486c4053832a01040b480b700a6069444f820b1bb6409c0ea8dd6841737fc0ecc1491d4506960298169008220ec13b4053832a05a405b81d9089e4044667820b014e043c0828469192e15040f483e300a606940a48d44841705a405b844f032a4044667803f0082211475d87e303de094a0b4c001032a113c10581691b5236e4628824521b505a60ca820b03d207641058001032a311c6288c4d048a05a2105c001032a082c0dacc29036a33aa105c20b032a3a8c02090cd1a11082e05b81d9913e065205bcc290003017467581d9016e06542279311000201140519007041907660ec820b032a00ac6678e9f022633cc0ca80b7089e)))) (q (q (q (ReplayFast.packedGroup 6 0x17441e68141027e302489d81df104906560a7802108a235d46d88ddb00ba404462c41118222130c873414f9a0a1dd401081950ee240247469139031a053c6d1864d08362fec5fe878517dd06560bf854d0ea630440d98195034106ce2a6805108be431413e84710203117c028854d08b21d4c42488410cba221c41e85ab1d8a105421581008343106c5ff418d814606320cac0a314e906363b89139029e4aea0c5c17b18220efc746864d262d05fe0108d0a805707d4015417b982240245f8417784b205ea0b8c17115ea2e3c1a48b9482e305c41ae834d178d05c6580834715f905be30e825f0c9105b61d8903082d718740ca4137853204da06ace5301a9021e85a808681273c240494169888a3e720a1c4410285011e312804682cf0dac825412388a248c208dc4451af1043e010926a820700847ca40c38eea46c2024c045012a335401a82f50186072c0e1804881fb114484140cf8e9e13e203ac05100e900fe067803e81b72fc45cf82a116f10356445848b039d033e2af88a70a9a360a05bcd5f0a9e475203ac45d012a335403a4085817600a2034c45d00d20a5a010cf77004101d622e9049052a1994815406b80d62f3c5f3406b80d60d5c1a58bd280d72f0c1a28bcc80d30ef41dc867880bf0efc17d8b8a807f33440b640239cd60e4a010c021016e00040118cdd004201ac8bd827908923e2c01f808500e900fe011805f184a008c66f80210046040c03592fd19c645ec2248f8b04f2017c30b803f08e201a442481d109a61f0c7988cd70b56171c92385dd0d6215f439f864a80d30084035917b25fa15b4011803f0206017c11382790c2e335c9238b4b15560a4c00c81c1053a3b5c1b48b68807f15542ab8d5a804701a4010806b04f200fc0428022818f1cfc358409983ee1772034c06b007e008413c8069010b112430b84610302134c0bb406980be0084035803f0892185c230818109a6074413c80511e62171c358873f0c9219946d1852b0846395a01fc05f185200040348d0f00d20084035803f000209e408184491eb219fc8bd861708ca071c97e927f0ada229c04285e51b4e07d45b7403f80d2008401f806a80d3340c010806b25fa0084035917b08923e2c03a805f0ada01a203ac45d0c2e19fc2e0927e80d345ec453807508923e2c30b822700d2026443e8040813309e45a584490c962dd40dc8b5b070e0dc4600407588ba45ec0eb406b846e0082034d24703f236b202dc7750ad1015602890491efa02c2029c423147500960288d26804300040108cdd004231b422e80530c2e016c010805f184a0084029805f004a089c671802d067611140e38167097a01543408d8d1a5e36646cf924718ba11448d0854d1aae212442082930f8620f4034405582ce015411e91810189015696a8d98804b017c02a402180a6031c02f800100420094610805300d631247d787d31086059c7eb8c5e80d701d4012c05f004a008460d402b87921534780402580a6008402f805502ce30b42288207184d00860108001004a31d2010c0530c2e117402d8053004a017c02a802b0132014c02f805500a2117411e8edb00be089c30b8ab3195e01ac0b8829319221d0c70e91810cc602c4862802103161b2c5b5409980be014c012809900aa11140e3802b18f6089c25e805108a2326c0678caf2342153442488411dba1f0c41e918f0546467c646827d00d1033e340842316e50266012820500a5009602980c7004a014c000809908a203f41038da681330094029800102ce344203ac0fd00a5016e33f85c11c963a3c30b8445030206cc79081e2804b014c03a805f018e089c0128451088a071c25e862709be185c04c81f9040e016c11e81bd1db644ac678846b0a9a048c424884118ba0a4c3e1883d00d2357204cc0c700b609046d6405b805e1f6a012c05302ce01d401282411b5500960298075018e059c0128ddf005e3c0c02d87cb0fb21f542be800f0fe61f0c75d81bb20e2034c09482d900a6017c063822700a211140358099192216ac2e480b103163b4c7e585de80eb059c0ed405b9efe1f2a02ac45d0d060cec2228051051a39b403a8d271b463f941de815d019e4b7a029c05f00a630940298cdf00a631b4029800119ba0354029805500be48dc978845d004a0a4c824805b01610356029868308ba0a346d18fe502721d4406a8543097e043a06ac0511a4e03548078ccc81ab0a346d1813900a2349c3eb87d3081e210c79380d5235a367a06acd590aae04543ad4055992e210c3e99195108220f442487c308a2150c25f805102360354149805f044e338c8248da30162052402a8d2d1a66491c03440d58d02467a02dc0511b463df409c81691a61014e02f805300b63142055c27d251501d6341845d0155016e06a805b08a2081c0298da901aa016c029807500a2349c06d410f88a245fc23440db88a200c495b8d6d1d8631741258d431f7a36e202dc0d500a601d4000864f01b6043c0b581f91b663ebc120884f2636016c7c187d9196e003c01d803d0f860c2c1cc87f1104215fc43884b70b76177a087c05f00ea0354029810e82d701d402f92f0821f036c97892371c11036e6ea8051051a349c8d68da302ae35b46ee8c9523963c92055c28d038e368c2968fe480a7035403a805f00a602ac06d854308a2185c0188ec308d2081c11e81bd1086) (ReplayFast.packedGroup 6 0x117c8dd848d082a10442d58ca9210e026204dcec120da34ba004c08302c60cf40e5845109be07444bb8979039e153c7e088431092210475c8edd0136029464c8cad00120f6c8f880e90305029691f90ac8137049c0e58af514960114232809b011e02920e7c1cb08a2073a0e8c08302c6049c2688001039611441188331220e497c0e7854f215a328c22f8fe3195a0f6c0ea9086839f497c3ed8c8c837b32346958d6282c711442a3846d037a210c3e981cf18e5026e04d8b1f04fa058a0e7c3051d8236420decc8d1d82355a041c0a3017a23a44758fa5243606f46cf8caf1a9a37c47d784c9010506f609685670e760f9c07b87bd05da06f20e5c243049232620c1c4c5043504fe13e911e817b09ec6038a4a80c7086497a40039a1234140018063017a35b47e0884110861f7c0008dc9256e060c01b81a900a2348c0148ddb016618340e582471b7221f46a1813f23563eec4a081050446023c47541cb9f8221046918ddb0c1a09744248edd12f20f6c8d4857d1a863bb443e81ef23f636e20c1cd6d1f82210441e88491dba00046e492b708a2365c12181d118a207d48fd80511b7221f41308d4312f225dc2649077233e376a05ec0bd04ba027c8688a4b048e36e205ec0011b92365c12180bd18a207d404f845f00a241244528a4b14823354147822d055a053413082fd149a36e205ec0011b9200cc05490d31b723f5c42188491d721fbc76e80bd02ba375a031c0031a0a072c0c18c9710861f7c75c8841006e11440d48d2303ae014401480b300c6073c6df887d1aea47e46a54063848e018c8f98d7483af00042288ccf1ba247b43068db710fa350409f80128307072c6828003192e21042a181db013e229453281831e85072e68280030396074464b884103ae077c0e7811d03c9073e25f8543039d079662c81e39aea0b446ce41df8002313c66781dd85a236520ebc1d10a86089c0eb92470ad62de20ebc22701ce075a0e5cd05097e150c0018c971092210476e81cb03b6027c00a904911d623a413e8ffd18b243ec6ce41db800230fc04f80151a8223ac8ed8dd08397000425f8543015223ac4748ffd0396057488d8dd08397150c25f80a911d623a47fe8ea50066434c0e541d7988206e462a41cb8c1e18442a18a65192e210c1b180e714d618a453981dd0b521e4c3d686c314ea29441ce847f0eae214c458406d8c5601b20e3c45d23e9070e2d48a72823b18841498f18802b027c61f811d1606005486940038006065e0008d0080e3417c4524003800631ca004c97912ee3ff2001c0031a0a11440048071038e365a038c4510a8601a67608cda8013340c124807108a2150c25f8c9722de42b442180090fa63ff488680491aea471c6b1400380063414228845f00a201a46578c99194a307c12181f50a8612fc64b884910823b7441e82a905460efc13e8da32092070c09c80b10a3243143a88b790f7e1814113406988a2007e2a38ec1215a00b462040039a0a114422581cb195e329464b8841000602c464688e923da065c64f801f1959000e64b88451d76210c75c8841097e307c0348cad0c1a47cc7ad8003193e0f9c12d916b1906476c4bc89cb0542015a0e5cd0508a2112c0eb81db256e072c62841db849211442a1916f215a00b461e41d788a2075c628802d2629075e03884510a8612fc8568009005a3ff40348c5883ab3b2c20840bd848e02f20e8c56b1dbe027453240038006002475241cf8ad628145039076839700b485641bf8b0a06fc72141c78a8e3b020e1d0992452368a0decf650719032608c8e47019103de2b3873b01ed06461d78190837316145bf41b39d9600a20d0c0d90a9612e20cbc60d11d639f2026c03f14c9007e3108b0305261d8c00f804d1e5a46d478a406988be014431088010342065c0348cb883433cac8e388010526324442a875d1efa321a024c0a308be07940248a4a832b377c0c580a314d5062e2c28d9882f73c347884007a43e1fd4003415d8066105c04e88a08203092488240ef88ca3db4190809d1fb24354024815c814334140a7877500420404050819503160a642a6814f0eea06842b7817b01dd06860508195079e062c14c854d029e1dd4010856d01de2fc417c887d25662cf409f8cca832b053c667418b829e02840c58021199e00042228d0b03420004228854d1d823f04424814110ba36548fb870d02dd062e0a78775004215b40c587531a1502860a7877500420284080802119dd028612b80a082031d4c2b7818a81430284080814f0329062e2a687750315065612c87750a9a008463e8753088a06520d0c4510a9a0684651417b888a10ca050c101029e1dd4010856d014103be1f980ef17e102862a687750142326c6ae8db108921d4c608817b1ff209e407740a18a9a1dd40d980a1195906ce3a9818a8143028453241a188da050622f80510ea611442a681b882030504228854d004204046d88753000211b46d3884100a2117c0d9410188a215340a787750042017468587531076333c236884310821f4c41e81bd0386014422f8101034219720e1cdb7189e044c78e41bd888a00841378194837321040d9c1010cba20f40d0c27d0b56368c83a8414832b3fe487f41418a9a053c3ba80210ada06543a98c1102f61dc47b2876b1d1a44e417b8395077a2f8c3558c0f176e2cf41a28da3199e)) (q (ReplayFast.packedGroup 6 0x34462c8453000203546274009801202f405980790182114c0d284532022358a060c07908a600040168f09252a36da03cc45301863642004c0bd0166002406090cb005a358c6ba8079049600843e98d731086032483740c18002057c05380c121c600847bc8dcf14923732004c001005a36746ca8d9100420a3401281191b36368c6ab8f8f0e36155c004847b1b32130c0ab8d2e817b02f461440d59e12408c61e40d18002313c22f805100420a340128c571b4630f481687d31086034462a86870b8219d420a8c970a62314a068d02d0fa6210c3ec853d0b0a42ac7ff40bd81660344229901101aa000487988430fa6465428280bc81ab000406a8f091b2a45746e740d59aae45746b940d1a196333c00080a701aa2afc0128fe91ef200e46ca8dcb01a2373206ac0010197029c21d40c98e363bea061c119018503066e88f091ae902ce63980c1016630a422981e901874a1478e40c18182413c7ab8d0b1d3a3422060cc730166114c00081a904ce137c119828503da3be4647860b065202f479487d1232a30a205ecd411e1232ea059d04f1a1502a6131861d03c1012622482630c3a0804325873900910136024856d0099029602280d703220192051c77501371a14001408783ee1614833407b84fa16ac087407188b6063a021c04319d500d601a820900c9018e0ae8dc88087018c05480331ede010c0228063015200cc58186972216037c06e829121d1018e051819700e2412403d827d18e6341c4278cda80931a74010869a808701240218fa9029d01862648f5a8097030443c842b09fa119a024c043009237ec054803321a61dd406181c2809333ac6848043010e01242ad804b006a018410c81b500c643b40cd819904b6036a030c55b0eea32a4370825b01aa29c45d08bfb181a01840cf8b8505422fd2025c0430092012c00080a4809732643ba8ca901ce421c04d404980860924000804b009201ec05e404b80020924021804b00930124059404b9f5202f402580e7032a11442a680a31d8211b40a08b031b3902f60008d951f5200c49898dca81671dd40518fa914d2372c0c691891ba1029603d8ca2810f0294000808700f636da043c0a51b7a010c1e48087006a065c20b80631c5a066c0cc855b17e1021e38a877504f6021c10140a599e636f402183c9014a012420c8bef14b2156c0cf8bf8814b09ec05e8b99033e4862043c71507921dd413d80bd014a2e8c5cc8087227e05b40cf86de814b09ec05e8ba3173240e40b38eaf02e1026e37081b90916305a043c56309a204840a591b7010e414422d8fa2810f04840a591b71bea13442b1808701961c046b4853680873ea402140878996052c6fa9183019648e2021c003008602a40434043808631ca03dc0450146105c2e2404399d6000c02184450042430c04d873700f605bc105409b8002028c6e9820700e2367a03dc0a303a5010e00180a300421214861819714b6117c4528071252648fc0f68a35233605f42598a2e803b03143ed4015848a33ca001c00319d5002625f85430191000e68480031a0a002400e80150086343443e8ccf00f630a2041c2d11a5d01ee7e088410e7642dc13080e101b22b5c54e890d0c56090c8d58d2e808700540048d05000600740218ccf0a9e3f0442584290106212476e88430fbe000404d81051a02014403d8037035200a40598fbb198501ee000807a8137153c7e0884b0852020c22387e9213607d4323808f87c234ba041cc4d07c230da021c015003a00240018d051852049400084470fd2010c2a78fc11092212c76e842900f701ec84d8647078e318406c817880f736540f38db68087049422387e9026e13440ce8d631aae35d401781f50a8e3f5c4218f01009e3ae43f7800f23e20d5c0dd4015800600746828d0d0ace027c5c98447002a00045328d0108be2294824822f0302133c8108a750a1604ec52f401fa48e2dca00ec009003a02c400f8c8d1af6307a00fcd05003a114400f8e9f0085007e6828009003a000c12480b1003e1144047925f0fb5007e6de801f0002323464f8ca31f820f1c09f9048803f11440218a4b0002007c824827d045a293c04d87d90fa63b7442182a51f820d0c6b1401f999e044c6db401d9a0a11440048003003a486c00f8c5b030e32ba00fc567003e320c00080730992328c2a380a517f232b408e8422803f1cec2b383e70f7a03dc096801f1eca0e3c1c6825b05d9007e22891c7003d00766828451001236f400e8c5b21b632ba00ec01d1a0a000c2b3808300f632b464184c900e6151c052ca071ff9020e001801d1a0a36f4041810501f902666a08f3f1ba1020e2b3810d0a8e2c2a00ec0031a1a485400e84d10242051c7ae85670002052419c833719221dcc680845f19420fac6b381a280f70a4c90b88008013000c03d8b97001101ee0048d050132020c2a3801b18e6114423688430fa6092474f807a811f096c8de8765011e292a041c0010012000c68280a300e2020a04ccd05013211442a3846d10861f4c639809b999e0c1467940999b7a000400480031a0a028c024808383a6374a004c0031a0a002404e84471bf643546fc8321020a04bc11e8001199e153c7e0884910963b74214823508be36dc1f08d408013000c682804508a200040418009039e153c7e08843109221043e987c3107a026c64c8ca31906) (ReplayFast.packedGroup 6 0x11ac42188451d76007443e80490152005c960803f00ae002c008901d0bea178c209401d8042430c004846b10923b74421836300620a6403f827d054e22a400e868b03fe35da00ec03108be072425e844904ca187410086490b32164c3868edf09b6349427740198042002414c81f51b2e36646ce8d5721e6150c06b884b1b3e10a4054929b0c8e136404740158892099430e8009053201c48b690a701923d4c00c81330111003e684800f18e60024010802b2186007400a808b00d6376a00ac02b003a00848618009002a022e00480210532117c04584230185022e05380c521b5005601090c308be014404a9049002a04e413e8e4f00d637546eb8d97205207f47d690cd108638dc1948d430fbe00348bc406b8042412413e8e4f08be014404a8139218600b48118ccf029201ac7d6832901163c748cd87d10a8638a479c8d448117117c02881d9012901ae9238d991a5e12fc066401d8042430c0168009053202c400e806b1a15007622f8021017a002414c845f014e0072035c021002a03ec880802d1d4601da015c0210012461422d802b011637a46ed8051214a01ac04a81fd1aea352c09c8115023d022e8c2802d08a6429403590291086333c3e99023192a01da015d185005a002401082990162342c8149103108609143e98077011633ca011c4c9043d003e011800f1a1231cc22f81cd0056002401690c3017211ac42187d300ee02441208d97201a15640b08cce805731cc8d1802d230a11ac42187d300ee00ac048d0cd03d900ae004802d110a1f6a007c00f00470084684400f801202cc068800f0012187414c845f004606148618ab31e42024486d8c9f194e32640158cae81a3003c00491850165003e007800918e6005601680150173430c3ed400f801e0024059cdbd1bda4414655400fa346002414c80b30162003c23588430fa601ac0d4859b04be187409a8c7f24ba05ac06a8a370d16327c6528717195d02ce22d80d109ae052c24280b901ba097c7d6859b0b2a2db419c86b105c602cc7e984990a7d02ce34580b281bb002414c925f15661f6c63940d1801e166c0b5868b08d6210c3e980d101ab330478e40d1995a327c6528c83022232ba007c00905322acc2358843109221143e987df0fde3b7475d8f03193200bc00740cb8e2a0f2431882a50f1a182c06a40c984f2112422d81af004201240e481ad09a63a6c063ce551e6102f605e8f308187117c20980bd84c604a40e681ad1ca9029e7d68b6d030a0ecc7c2409388be111430e82650125028630e825f0046040a049c1030c9616fc08d400f80120a640fa91d304fa4124058800f18e1012630e826308be112402481c90402192c2df8c130dfe11d4063407f88be41246d180b104ca072407c81c080f309f48e9400f80a2117c0fa8f490552474c007800d04fa06ec8248da31efa0d5419f809f027203ac634406b82ae2292018c09f25fa117c0e288a4804b11446d540238352097c7d68185039a050c19b8f84801333ac61482570011005e0178cda8013065c00b8009051a008401280311ae6008c089810719fa3ef46a440318012005c0128ef7006215740d3824f00f100c66b88a490061008e2ae802d01863c7200bc00901260a3464680011946368c0288465004232ac77980231952108c20984710b5621243e180bd002d008e09c800119461a1c2e08675082a1d442468531194e11442378fc0802f413c64c4009801203246818023032e01ac00080cb1aea117c211801721ba462c6f6406b88be108c86e918b00d6114c23588430fa63c7403f8e9d020e044c6a48f7b19f901fe229846b10861f4c78e802d0fb635cc1288d631ef63a7a035d24b08460382011c1970192340c011806b1aea117c00b807f1bd9005e016855d07ca02848618de31d8631741288016814303642ae813902ae39e46a5406b9a0601ac22f807f8d1a05da035c0c91a06008c035802d07ca04e403f8d731bc2054c6a48f7b19fa044c3e68f1c80ff0a1474e8d6f1fae441407f8141047a09446ab8d771ac6084c167406b805a0a141f2815b02b2055c707806b04aa0b3c0508d731a9237bc083807e8143114c0168e9d1aee156c74f919a80d7114c0358d7319123aaa035c4531d3a358c0de80d08047000492580a71e12372c06e8dcf0d1a09ac0118547014236dc0358dd281bb00049258dcb014e106c7eb88d710821afc04c40c9994a32b406f8c8d10763a746518cab088a03740728ca70a9e11c40a08caf0e6e1a3c06440e5888a117c2658f31030249b42bb8da3191a3bcc21180e501b22af206eccad01be323474e8cab1076037465140e1903e104c84c82f505e63e4a011c68d07c609bc09688190e860b5c011406b8e6e01aa06fc0a7050a3c1c8cc8ca30d26329a06ec68d230a096430e80a102d232ba013d24f004d036e7138f0280d70fb42b387bd0f823d94896806a8027042c00940d782823c92004c00919d5035613e91de80b7000c02d8a6481a3094484140c98c3a496a060cc9710922104443883d004e123406040b38e621912009c013027a02ca061c7d51d761f5c20780d91872424c0ba40c188a2150c83140939ef2024a05ec1f91e9502ce30684c308a642e47fe884310820ffc1fe83631e5213bc73287190e221a8a004c257001101e68278cda8063413c6ab400998e602cc0048c410062))) (q (q (ReplayFast.packedGroup 6 0xdc7e68d0b24a209f46d185231de22fe200ac299044e007a009d2810011003e0078018802300dc12e81a90029003e0148001002211940078dcb08a2151c69180090002002c6ca81dd048607d40278ccf23a600e404f882a801f002414c800b0c4e00a400880a300a2071c0098021001e005a010c447001602d47a3812b047a053409d849d0b9a3bac239870d0c16404c31885411df9005e2b7848d0012005c0108d56802f002479d855d21360364420884503ea20f44268d990972114423e91bb1ea2020a009c029001e002414c800b0c4e00a400880a30ad200ac45c85c10ba60004009809f14c6299487285ff0c0629845338a3d0d6e07d4020401380120a64005862700520044327803f108220f42e08013005200ac6b68d6f097e11440aa4013801201cc84d40118052000400980171b9637440088037216e015c7858cce8023002c00480011fae21042a38d9503ba013c6678011187e026200bc029001e117c01490c30026111c005805f002e027c05a8dc52092009c117813b0301005e0048017004307d403840178052430c004800b08d621144268841107a017c00984470532189c6cc8d570a8e01240018d9f182612340d091bb08fa020c7a887a9237d004e0008013002e37440188dc8802f004c014800f80a200dc0d481b3001d004e01480090002002c0098dcb1ba236546e485471fae12fc0278f5b1081004e00480292186002c02f8013013e412413e806b1baa365c2a3824303ea0082009c0290012002c76f801308da07d442180171d7201848f9887d00dd017e004800b00be367404f824303ea01e4824406b914a04e400580c11a0900a600c806b032e014403f803704ba06a40078015802a00a203fc197214e0024038807383ea336a038d09b199d01be84d8d62800f090c003406b832e116c028806b0b82071c3108293042e3242035c197214e0024005806b1a1601bc39a801703de16540078eed092e15f42ce83db0d62091c9748db880df002400590f310863ae48f98cf3006e065c02881a9001e21f4042406ba14e0144004800b00be004c12181f5002e43cc030884903f60512030d0f3108200240fa800b1de2426c0278cbb09863d6a009c453001618340048d971aae154c8f68d9110fa004c041405f83c6002202bc0090002002c14c908d21364724715403188a600240008299001600c404f8c3f21a235046db908d00e6130c80d825d119900c6229800b0c1a00240008ccf053647b46db887d1a82004e03980128057002414c800b0c4e156c04d8ed880330024000800b003206c40158ca300c23c443ec88870a7a092401680010ba6372c02b84511ba2183406d805f20e609fc35e80310246195c1ff83fd0eaa21da030c00b001200040158ca30202374478887d31086018479d8cce80c33c443e9884300024a5c7898dc9105e374a02fc24901b63c443ec853d20e61af44438edd00021964151804183e200c2015c061005632b42e080090532006400586272212117c0208ca701463f5c2a38caf1086212475c8edd10ba032c11d404180560184656800905324bc2015c061003206c4004800b05323c4412487d91dba00ac058904904fa0a9402088a52092014422f8f110fb23b74124827d054607c43e988430a7a174c00090db017e109c448862f0d7a00c402f85c1038e29b429580f480bf3cec6ba402b8016002478887d31086092414c802b21b6189c22890c301463c4c6f2402b80c2002c00482992516092478887d91dba09f415281510fa6210c028845f21b611c405f88910e1a1e1c02f85c100561ca445d85531bb9017e2a0815108be37c42a98ddb09963fd46fb81892306033c0c08e1b1b7e08bc02f4061804631ca018d2d72179008e0058101001100660048001001600c400c8ca31b2a3744016805700c2008c66740618002077202bc6270532372c05193131ba5008e78887d51d76393c13e81f5005a05cc9164019806200240058299004602c40e5904904fa006402b8f3b1aad015e13e8e4f052632b2011c0310012002c0118c991b3a3c442e087d310863f5c7898d990e52367a011c05108be00c4004800b0c4e0a6402b8cad038e12341498da32516015409c8ca70146320c0118cae80af002400582991e22393c3ec827d1dba4a2c87e80419e221f4c4218627053211ac23884512186224405187871bc900fe01f80a31db211c201fcddb192e378a018c00b0012072c0008031220a328a018c00b0012072c0189105193100c6004800b08a6072c0fa8031007e0104653404988a605040374041801207d422f845300160a6481491d31082211413e8ebb00aa3d240308c82807f002414c8079251500c6005800903964412005c197001630a2015d1e9036d00868e88470803b436c72680ab218500664248edd10861f4c78182a303ea326200ad10f0175003e028845f213210542f885e51dd9002e684800f04ca0084004829908be06b40e4800b01263c84063400b801e023400580090532005400c808d08be072443e80410091006601090c3001202349238031053201fc13e846b23a6212476e82a700320f1c67940199ac608fc6ab40158892099430e802100120a64798807122da03241fb8f5280170054018845f0392112413280190016005e84d8d6c80170994224845f039200c400a80090032008486184bd0532) (ReplayFast.packedGroup 5 0x460368ea4801f33ac7e280068013002c0078009000e010c0088553008a118c667800118e600cc0ae8fd91fa2027478f8d411fc204e4085820f00ca3b3c06983b48023001c652800100c50026004800b001e118c00a8007008a010c681855308e2212c2148c731fb23f4404e8f1f1fc204e401a80d302ea04146928273257d0026005800f0022002404e800680130024003826119d6475c525824319b500260048015000e010c019801701023f4409940178aa608f4679871b022e012a00ac0070027010c6674009800e010c6cb8dd71ada36a45f9824303ee1cd479d83db108621246ed8eb91dba1f0c00480148023001c0058043001e326c6469087194a072c2ab83db195a3cec4248edd0f86001c0008ca320a232a464d8c990396421c0fb82a30bba09f42d58164801f31cc0988006801b3fc42138ec080170174003c007185100262ee82a30c1601ea003c00b00120a64000800f000e00346518dcd049207f486d8e4d0f961134228827d0072025c6e5400d801600240098f110faa3aec3e88e290fb214f40168249000e0a6422f801103fa32dc86d817b1c9a3ba402c830b084a109c2288efb04fa0e64006803b007a18bc3c38da3251601542c181391a8a2e24079882101da0d6c45591548023002c00480131e221f4c421800f00223f5c6ef4011802e117c005800900263c443e988430fb23b740168249000e003c14c928b1e620044332866b0cde375c3ed847121523bec2a08deb0e1a0a0a00bc0090016004c1248007001e0a6400b801d1bd1005e0118013800e31ca008c007001e002414c928b1e6219943378df70162478a003c0090002001c0058299001e10746e681fd003e37343138d95044e09b2003c0111a4600840038017001207f4007800b0532089c09b8013004e00a4228846b23a6006413e91a71aad00a62238011021235ba013c62701ce429c39e8b70800f005c02880110042348c00481fd0022003c00582990c4e089c07380271ec604dc6b1873d1aae35b438d8a3f169a001c043807d06aa2bb2013c0090016009c42480191dba064c6c840278016002409b800f0c4e3b3c2358bf31b72109c31791b90325008600b800903fa003c14c8021013e434411380528043002400b81fd0022003c00580131a460a64313822701ce1cf46ab824304c22d3200fcd230021004e00980168033211475d88430fde07f4121802f037d005e02880111ec6003c00880091ae2426c6919246802300440cb401584863892008c017002a014400784230022426200ac00b0c4e003c00482990d2e108c00a40178016189c007800905321a5c21191e32132104c04f85ab002a)) (q (ReplayFast.packedGroup 4 0x1c14c800b0032210c00b801108be340200ccf3b000d005e3e98cf3048a427a005ccdb000e002400a84530159001e003800b00110056003800325ca31ca008c003035202840c2804703e5003e0af85570e6900360af8ebe80073424004800f1e1a000c004800d002241b41828013800e33cc00d8cc2801f1574008400d800e065c0069051001e342a006c0090022000c004800d041a338a006c55d000600240068cda801f002400884530012000c2ae806880170a640094009800e01746754003800631cc000800702ba3402001c009000e002c14c804318e600cc00780031dbe15ac022809d00b6013434b84651eda019c82d8fd90832199403a841505ea0854765849d006a06ac35486ad01c60c942d08ee305c21d32008c2990029000e007800700660a640218447216e0274077832100064a32007c0070532010c073800f08a2004476f856b08da210441e8045013a016c530869717e611947b6806720b612fc09c84190cca43ac28b4011800e00cc14c8043088e027486a8321251a02bc0978003814a1a5c00188a914a1003e0038d991bbe062c1218e2b2236378a005c009000e31cc007800b008602dc6d58d5d004a36a42b5846d10860d8c2a28ce9002e09cc04e88df11c24b0c52381050021005e6d6800701ce36342c2809d14c1) (ReplayFast.packedGroup 1 0x102fe000a000c00908a600540038001001e11b442187d30fbe002c006801700ee0cf400280031f5a0ca468180f10025000600480150002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28303 : (runProg 6 (evenMask 217) (s28303,get4 s28303 0) p28303).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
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
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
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
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h10 h34 h36 h38 h44 h56 h71 h74 h85 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6193 u10 10) u34 34) u74 74) u98 98)
  have u89 := (R (R (R (R Z6194 u10 10) u34 34) u74 74) u98 98)
  have u59 := (R (R (R (R Z6195 u10 10) u34 34) u74 74) u98 98)
  have u123 := (R (R (R (R Z6196 u10 10) u34 34) u74 74) u98 98)
  have u40 := (R (R (R (R (R Z7249 u10 10) u34 34) u74 74) u98 98) u104 104)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s28303 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3539,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1011,Z4652,Z1011,Z1011⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5789,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2691,Z7791,Z2691,Z2691⟩⟩,⟨⟨(R Z294 u69 69),Z3818,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1173 u7 7),Z4914,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u44 Z2129 44),Z6921,(R u44 Z2129 44),(R u44 Z2129 44)⟩,Z2887⟩,⟨⟨(R Z669 u69 69),Z4080,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1395 27),(R Z5134 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2380,(R (R (R (R Z7248 u10 10) u34 34) u74 74) u98 98),Z2380,Z2380⟩,(R u121 Z3138 121)⟩,⟨⟨Z806,Z4368,Z806,Z806⟩,⟨Z1542,Z5406,Z1542,Z1542⟩,⟨Z2548,Z7460,Z2548,Z2548⟩,Z3274⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3579,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1035,Z4708,Z1035,Z1035⟩,⟨(R (R Z1869 u104 104) u108 108),Z6722,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u71 Z382 71),Z3868,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨Z1212,Z4979,Z1212,Z1212⟩,⟨(R (R Z2221 u108 108) u123 123),Z6986,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R u57 Z2923 57)⟩,⟨⟨Z701,(R Z4152 u36 36),Z701,Z701⟩,⟨(R u91 Z1428 91),Z5228,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2414,(R (R Z7287 u10 10) u74 74),Z2414,Z2414⟩,Z3181⟩,⟨⟨Z824,Z4452,Z824,Z824⟩,⟨(R u27 Z1565 27),(R Z5503 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2588 u98 98),Z7534,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3689,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1107,(R (R Z4795 u8 8) u56 56),Z1107,Z1107⟩,⟨(R u101 Z1901 101),(R (R Z6796 u34 34) u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2797⟩,⟨⟨(R u27 Z531 27),Z3946,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1242,Z5021,Z1242,Z1242⟩,⟨(R u37 Z2284 37),(R (R Z7177 u10 10) u74 74),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u57 Z2953 57)⟩,⟨⟨Z731,(R Z4239 u56 56),Z731,Z731⟩,⟨Z1502,Z5300,Z1502,Z1502⟩,⟨Z2435,(R (R Z7353 u34 34) u98 98),Z2435,Z2435⟩,Z3203⟩,⟨⟨Z909,Z4520,Z909,Z909⟩,⟨Z1608,Z5589,Z1608,Z1608⟩,⟨Z2626,(R (R Z7696 u34 34) u98 98),Z2626,Z2626⟩,Z3316⟩⟩,⟨⟨⟨Z186,Z3775,Z186,Z186⟩,⟨(R u85 Z1129 85),(R Z4883 u8 8),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1998 101),Z6853,(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2836⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4023 u8 8),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1344,Z5070,Z1344,Z1344⟩,⟨Z2332,(R (R Z7210 u10 10) u74 74),Z2332,Z2332⟩,(R u44 Z3069 44)⟩,⟨⟨Z778,(R Z4300 u56 56),Z778,Z778⟩,⟨Z1519,Z5356,Z1519,Z1519⟩,⟨Z2464,Z7429,Z2464,Z2464⟩,Z3245⟩,⟨⟨(R u91 Z967 91),(R Z4580 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1645,Z5688,Z1645,Z1645⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R Z7760 u34 34) u98 98),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3551,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1018,(R Z4660 u56 56),Z1018,Z1018⟩,⟨(R Z1786 u36 36),(R Z5843 u56 56),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2697,Z7833,Z2697,Z2697⟩⟩,⟨⟨(R Z298 u69 69),Z3830,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u71 Z1180 71),Z4924,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R (R Z2168 u74 74) u98 98),Z6929,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,Z2894⟩,⟨⟨Z674,Z4096,Z674,Z674⟩,⟨(R u27 Z1399 27),Z5173,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2386,(R (R (R (R Z7254 u10 10) u34 34) u74 74) u98 98),Z2386,Z2386⟩,(R u121 Z3150 121)⟩,⟨⟨Z810,Z4396,Z810,Z810⟩,⟨Z1546,Z5417,Z1546,Z1546⟩,⟨(R Z2562 u34 34),Z7482,(R Z2562 u34 34),(R Z2562 u34 34)⟩,Z3283⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3595,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1039,Z4724,Z1039,Z1039⟩,⟨(R u37 Z1881 37),(R (R (R (R Z6754 u10 10) u34 34) u74 74) u98 98),(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2758⟩,⟨⟨Z390,Z3877,Z390,Z390⟩,⟨(R (R Z1227 u8 8) u56 56),Z4986,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u44 Z2227 44),(R (R Z6997 u34 34) u98 98),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2933 121)⟩,⟨⟨Z711,Z4172,Z711,Z711⟩,⟨Z1447,Z5241,Z1447,Z1447⟩,⟨Z2420,Z7301,Z2420,Z2420⟩,Z3188⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4468,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1572 27),Z5516,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2593 u98 98),(R (R Z7646 u34 34) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3304⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3694,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1111,(R Z4807 u8 8),Z1111,Z1111⟩,⟨(R u101 Z1941 101),Z6820,(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2803⟩,⟨⟨(R u91 Z550 91),(R Z3984 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1246,Z5030,Z1246,Z1246⟩,⟨(R u37 Z2291 37),(R (R Z7184 u10 10) u74 74),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u71 Z752 71),Z4252,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1506,(R Z5317 u36 36),Z1506,Z1506⟩,⟨(R u44 Z2441 44),(R (R Z7359 u34 34) u98 98),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3207⟩,⟨⟨Z924,Z4536,Z924,Z924⟩,⟨Z1621,Z5595,Z1621,Z1621⟩,⟨Z2639,(R (R Z7735 u34 34) u98 98),Z2639,Z2639⟩,Z3351⟩⟩,⟨⟨⟨Z190,Z3784,Z190,Z190⟩,⟨Z1133,(R Z4888 u8 8),Z1133,Z1133⟩,⟨(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),(R (R Z6901 u10 10) u74 74),(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40)⟩,Z2841⟩,⟨⟨Z621,(R (R Z4033 u8 8) u56 56),Z621,Z621⟩,⟨(R Z1355 u89 89),(R Z5078 u36 36),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2348,(R (R Z7227 u10 10) u74 74),Z2348,Z2348⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨Z787,Z4316,Z787,Z787⟩,⟨Z1529,Z5366,Z1529,Z1529⟩,⟨(R (R Z2482 u104 104) u108 108),Z7441,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3257⟩,⟨⟨(R u91 Z980 91),Z4596,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1649,Z5695,Z1649,Z1649⟩,⟨Z2678,(R (R Z7764 u34 34) u98 98),Z2678,Z2678⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3568,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1027,Z4676,Z1027,Z1027⟩,⟨Z1813,(R Z5849 u56 56),Z1813,Z1813⟩,(R u37 Z2708 37)⟩,⟨⟨(R u71 Z336 71),Z3854,(R u71 Z336 71),(R u71 Z336 71)⟩,⟨(R u85 (R u71 Z1188 71) 85),Z4935,(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨(R u44 Z2179 44),Z6940,(R u44 Z2179 44),(R u44 Z2179 44)⟩,Z2903⟩,⟨⟨Z681,Z4112,Z681,Z681⟩,⟨(R u27 Z1404 27),Z5180,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2398,(R (R Z7260 u10 10) u74 74),Z2398,Z2398⟩,Z3166⟩,⟨⟨Z815,Z4412,Z815,Z815⟩,⟨Z1551,Z5441,Z1551,Z1551⟩,⟨(R Z2567 u34 34),(R (R Z7512 u34 34) u98 98),(R Z2567 u34 34),(R Z2567 u34 34)⟩,Z3292⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1073 85),(R Z4757 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1890 101),(R (R Z6761 u10 10) u74 74),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R (R Z2777 u38 38) u56 56)⟩,⟨⟨(R Z405 u104 104),Z3882,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1234,Z4994,Z1234,Z1234⟩,⟨(R u44 Z2235 44),Z7003,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R Z718 u74 74),Z4188,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u85 Z1481 85),Z5251,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2427,Z7315,Z2427,Z2427⟩,Z3195⟩,⟨⟨Z883,Z4488,Z883,Z883⟩,⟨(R u91 Z1586 91),Z5527,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2606,(R (R Z7650 u34 34) u98 98),Z2606,Z2606⟩,Z3308⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3742,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1115,(R (R Z4855 u8 8) u56 56),Z1115,Z1115⟩,⟨(R u40 (R u37 Z1960 37) 40),(R (R Z6842 u34 34) u98 98),(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,Z2817⟩,⟨⟨Z560,(R Z4000 u8 8),Z560,Z560⟩,⟨Z1250,Z5042,Z1250,Z1250⟩,⟨(R u101 Z2311 101),(R (R Z7193 u10 10) u74 74),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u71 Z759 71),Z4268,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1510,Z5328,Z1510,Z1510⟩,⟨Z2445,Z7367,Z2445,Z2445⟩,Z3211⟩,⟨⟨Z932,Z4548,Z932,Z932⟩,⟨Z1627,Z5644,Z1627,Z1627⟩,⟨(R Z2646 u123 123),(R (R Z7739 u34 34) u98 98),(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3372⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3792,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1137,(R (R Z4898 u8 8) u56 56),Z1137,Z1137⟩,⟨(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56),(R (R Z6906 u10 10) u74 74),(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56),(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56)⟩,Z2852⟩,⟨⟨Z643,(R Z4044 u8 8),Z643,Z643⟩,⟨(R u91 Z1379 91),Z5085,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2367,(R (R Z7237 u10 10) u74 74),Z2367,Z2367⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z796,Z4344,Z796,Z796⟩,⟨Z1533,(R Z5376 u36 36),Z1533,Z1533⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z7449 u34 34) u98 98),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,(R Z3262 u123 123)⟩,⟨⟨Z995,Z4612,Z995,Z995⟩,⟨Z1654,(R Z5734 u56 56),Z1654,Z1654⟩,⟨Z2683,(R (R Z7768 u34 34) u98 98),Z2683,Z2683⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1031,Z4692,Z1031,Z1031⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5866,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,(R u101 Z2732 101)⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z3861,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨Z1201,Z4947,Z1201,Z1201⟩,⟨Z2214,(R (R Z6949 u34 34) u98 98),Z2214,Z2214⟩,(R Z2909 u104 104)⟩,⟨⟨Z691,Z4132,Z691,Z691⟩,⟨(R u91 Z1424 91),Z5196,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2406,(R (R Z7278 u10 10) u74 74),Z2406,Z2406⟩,Z3175⟩,⟨⟨Z820,(R Z4432 u36 36),Z820,Z820⟩,⟨(R u27 Z1558 27),(R Z5460 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2578,(R (R Z7526 u34 34) u98 98),Z2578,Z2578⟩,Z3296⟩⟩,⟨⟨⟨Z88,Z3642,Z88,Z88⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4784 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1895 101),Z6770,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2792⟩,⟨⟨(R u65 Z450 65),Z3890,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1238,Z4999,Z1238,Z1238⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7008,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u57 Z2949 57)⟩,⟨⟨Z724,Z4220,Z724,Z724⟩,⟨(R u85 Z1493 85),Z5292,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2431,(R (R Z7343 u34 34) u98 98),Z2431,Z2431⟩,Z3199⟩,⟨⟨Z901,Z4504,Z901,Z901⟩,⟨(R u91 Z1596 91),Z5572,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2619 u59 59),(R (R Z7691 u34 34) u98 98),(R Z2619 u59 59),(R Z2619 u59 59)⟩,Z3312⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3750,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u85 Z1125 85),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1972 37),(R (R Z6846 u34 34) u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z2829 u56 56)⟩,⟨⟨(R u44 Z583 44),(R (R Z4012 u8 8) u36 36),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1307,Z5060,Z1307,Z1307⟩,⟨(R u101 Z2320 101),(R (R Z7204 u10 10) u74 74),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u71 Z768 71),Z4284,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1515,Z5341,Z1515,Z1515⟩,⟨Z2451,Z7406,Z2451,Z2451⟩,(R Z3234 u59 59)⟩,⟨⟨Z936,(R Z4564 u36 36),Z936,Z936⟩,⟨Z1635,Z5675,Z1635,Z1635⟩,⟨Z2656,(R (R Z7756 u34 34) u98 98),Z2656,Z2656⟩,Z3378⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3811,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1141,Z4904,Z1141,Z1141⟩,⟨(R u121 Z2109 121),(R (R Z6912 u10 10) u74 74),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z2856⟩,⟨⟨Z660,Z4060,Z660,Z660⟩,⟨(R u91 Z1388 91),Z5120,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2376,(R (R Z7243 u10 10) u74 74),Z2376,Z2376⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z802 u8 8),(R Z4355 u56 56),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1537,(R Z5399 u56 56),Z1537,Z1537⟩,⟨(R u121 Z2529 121),Z7455,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3267⟩,⟨⟨Z1005,Z4628,Z1005,Z1005⟩,⟨Z1659,(R (R Z5770 u36 36) u56 56),Z1659,Z1659⟩,⟨Z2687,Z7785,Z2687,Z2687⟩,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3546,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1013,Z4656,Z1013,Z1013⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5793,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2692,Z7794,Z2692,Z2692⟩⟩,⟨⟨(R Z295 u69 69),Z3820,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1174 u7 7) u21 21),Z4916,(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6922 u34 34) u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,Z2889⟩,⟨⟨(R Z670 u69 69),(R Z4084 u36 36),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1396 27),(R (R Z5153 u36 36) u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2382,(R (R (R (R Z7251 u10 10) u34 34) u74 74) u98 98),Z2382,Z2382⟩,(R u121 Z3142 121)⟩,⟨⟨Z807,Z4372,Z807,Z807⟩,⟨Z1543,Z5409,Z1543,Z1543⟩,⟨Z2552,Z7474,Z2552,Z2552⟩,Z3276⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1036,(R Z4712 u56 56),Z1036,Z1036⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R Z6748 u10 10) u74 74),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u71 Z384 71),Z3873,(R u71 Z384 71),(R u71 Z384 71)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4983,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2222 u123 123),(R (R Z6992 u34 34) u98 98),(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨Z705,Z4156,Z705,Z705⟩,⟨(R u91 Z1429 91),Z5232,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2415,Z7296,Z2415,Z2415⟩,Z3183⟩,⟨⟨Z826,(R Z4456 u56 56),Z826,Z826⟩,⟨(R u27 Z1566 27),(R Z5504 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2590 u98 98),Z7536,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3301⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3690,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1108,(R Z4800 u8 8),Z1108,Z1108⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6800,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z2800⟩,⟨⟨(R u91 Z544 91),(R Z3958 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1243,Z5022,Z1243,Z1243⟩,⟨(R u37 Z2285 37),(R (R (R (R Z7178 u10 10) u34 34) u74 74) u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 Z2954 57)⟩,⟨⟨Z747,(R Z4240 u56 56),Z747,Z747⟩,⟨Z1503,Z5304,Z1503,Z1503⟩,⟨(R u40 Z2437 40),(R (R Z7356 u34 34) u98 98),(R u40 Z2437 40),(R u40 Z2437 40)⟩,Z3204⟩,⟨⟨Z910,Z4524,Z910,Z910⟩,⟨Z1615,Z5591,Z1615,Z1615⟩,⟨Z2627,Z7700,Z2627,Z2627⟩,Z3326⟩⟩,⟨⟨⟨Z187,Z3776,Z187,Z187⟩,⟨(R u85 Z1130 85),(R Z4884 u8 8),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z6854,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,Z2837⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4024 u8 8),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1348,Z5071,Z1348,Z1348⟩,⟨Z2341,(R (R Z7211 u10 10) u74 74),Z2341,Z2341⟩,(R Z3074 u59 59)⟩,⟨⟨Z780,Z4304,Z780,Z780⟩,⟨Z1524,Z5358,Z1524,Z1524⟩,⟨Z2465,(R (R Z7434 u34 34) u98 98),Z2465,Z2465⟩,Z3246⟩,⟨⟨(R u91 Z971 91),(R Z4584 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1646,(R Z5689 u56 56),Z1646,Z1646⟩,⟨Z2674,(R (R Z7761 u34 34) u98 98),Z2674,Z2674⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3563,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1021,Z4664,Z1021,Z1021⟩,⟨(R Z1787 u36 36),Z5844,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2700,Z7836,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z331 71),Z3833,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1182 71),Z4925,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6935,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,Z2896⟩,⟨⟨Z675,Z4104,Z675,Z675⟩,⟨(R u27 Z1400 27),(R Z5174 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2388,(R (R (R (R Z7255 u10 10) u34 34) u74 74) u98 98),Z2388,Z2388⟩,Z3155⟩,⟨⟨Z811,Z4400,Z811,Z811⟩,⟨Z1548,Z5431,Z1548,Z1548⟩,⟨Z2563,Z7485,Z2563,Z2563⟩,(R Z3286 u56 56)⟩⟩,⟨⟨⟨Z35,Z3596,Z35,Z35⟩,⟨Z1041,Z4728,Z1041,Z1041⟩,⟨(R u37 Z1885 37),(R (R Z6758 u10 10) u74 74),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2762⟩,⟨⟨Z391,Z3879,Z391,Z391⟩,⟨Z1231,Z4988,Z1231,Z1231⟩,⟨(R u44 Z2229 44),(R (R Z6998 u34 34) u98 98),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2939 121)⟩,⟨⟨Z712,(R Z4176 u56 56),Z712,Z712⟩,⟨(R (R Z1469 u21 21) u25 25),Z5244,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2421,Z7304,Z2421,Z2421⟩,Z3192⟩,⟨⟨(R u65 Z866 65),Z4472,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1580 91),Z5523,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2594,(R (R Z7647 u34 34) u98 98),Z2594,Z2594⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3696,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1112,(R (R Z4809 u8 8) u56 56),Z1112,Z1112⟩,⟨(R (R Z1957 u98 98) u104 104),Z6824,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,Z2804⟩,⟨⟨(R u91 Z554 91),(R Z3988 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1247,Z5033,Z1247,Z1247⟩,⟨(R u101 Z2304 101),(R (R Z7186 u10 10) u74 74),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z2974 121)⟩,⟨⟨Z754,Z4256,Z754,Z754⟩,⟨Z1507,Z5320,Z1507,Z1507⟩,⟨(R u44 Z2442 44),(R (R Z7360 u34 34) u98 98),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3208⟩,⟨⟨Z927,(R Z4539 u56 56),Z927,Z927⟩,⟨Z1622,Z5596,Z1622,Z1622⟩,⟨(R Z2641 u123 123),(R (R Z7736 u34 34) u98 98),(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3352⟩⟩,⟨⟨⟨Z191,Z3786,Z191,Z191⟩,⟨Z1134,(R (R Z4890 u8 8) u56 56),Z1134,Z1134⟩,⟨(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56),(R (R Z6902 u10 10) u74 74),(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56),(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56)⟩,Z2845⟩,⟨⟨Z639,(R (R Z4035 u8 8) u56 56),Z639,Z639⟩,⟨(R (R Z1356 u74 74) u89 89),Z5081,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2350 u38 38),(R (R (R (R Z7228 u10 10) u34 34) u74 74) u98 98),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R Z3100 u123 123)⟩,⟨⟨Z789,Z4320,Z789,Z789⟩,⟨Z1530,Z5370,Z1530,Z1530⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z7444 u34 34) u98 98),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,(R Z3258 u123 123)⟩,⟨⟨(R u91 Z982 91),Z4600,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1651,Z5699,Z1651,Z1651⟩,⟨Z2679,(R (R Z7765 u34 34) u98 98),Z2679,Z2679⟩,Z3473⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3569,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1028,(R Z4680 u56 56),Z1028,Z1028⟩,⟨Z1814,Z5851,Z1814,Z1814⟩,(R u37 Z2712 37)⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z3858,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u85 (R u71 Z1190 71) 85),Z4939,(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,⟨Z2181,Z6943,Z2181,Z2181⟩,(R Z2906 u104 104)⟩,⟨⟨Z685,Z4116,Z685,Z685⟩,⟨(R u91 Z1421 91),Z5184,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2401,(R (R Z7262 u10 10) u74 74),Z2401,Z2401⟩,Z3172⟩,⟨⟨Z817,Z4416,Z817,Z817⟩,⟨Z1552,Z5443,Z1552,Z1552⟩,⟨Z2568,Z7513,Z2568,Z2568⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4761 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1891 101),(R (R Z6762 u10 10) u74 74),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R (R Z2779 u38 38) u56 56)⟩,⟨⟨Z406,Z3883,Z406,Z406⟩,⟨Z1235,Z4995,Z1235,Z1235⟩,⟨(R u44 Z2236 44),Z7004,(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z2946⟩,⟨⟨(R Z720 u74 74),Z4192,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u85 Z1482 85),Z5252,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2428,Z7319,Z2428,Z2428⟩,Z3196⟩,⟨⟨Z894,Z4492,Z894,Z894⟩,⟨(R u91 Z1590 91),Z5529,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2613,Z7673,Z2613,Z2613⟩,Z3309⟩⟩,⟨⟨⟨Z141,Z3743,Z141,Z141⟩,⟨(R u85 Z1122 85),(R (R Z4860 u8 8) u36 36),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u40 (R u37 Z1961 37) 40),(R (R Z6843 u34 34) u98 98),(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,Z2819⟩,⟨⟨Z565,(R Z4004 u8 8),Z565,Z565⟩,⟨Z1251,Z5048,Z1251,Z1251⟩,⟨(R u101 Z2313 101),(R (R Z7196 u10 10) u74 74),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u71 Z761 71),Z4272,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1511,Z5333,Z1511,Z1511⟩,⟨(R u44 (R u40 Z2446 40) 44),Z7368,(R u44 (R u40 Z2446 40) 44),(R u44 (R u40 Z2446 40) 44)⟩,Z3219⟩,⟨⟨Z933,Z4552,Z933,Z933⟩,⟨Z1628,Z5656,Z1628,Z1628⟩,⟨Z2647,(R (R Z7740 u34 34) u98 98),Z2647,Z2647⟩,Z3373⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3795,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1138,(R (R Z4899 u8 8) u56 56),Z1138,Z1138⟩,⟨(R u121 Z2093 121),(R (R (R (R Z6907 u10 10) u34 34) u74 74) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2853⟩,⟨⟨Z644,(R Z4048 u8 8),Z644,Z644⟩,⟨(R u91 Z1380 91),Z5086,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2368,(R (R (R (R Z7238 u10 10) u34 34) u74 74) u98 98),Z2368,Z2368⟩,Z3105⟩,⟨⟨(R Z798 u8 8),Z4348,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1534,(R (R Z5378 u36 36) u56 56),Z1534,Z1534⟩,⟨(R u57 Z2490 57),(R (R Z7450 u34 34) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R Z3263 u123 123)⟩,⟨⟨Z1000,Z4616,Z1000,Z1000⟩,⟨Z1656,Z5736,Z1656,Z1656⟩,⟨Z2684,Z7782,Z2684,Z2684⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1032,(R Z4696 u56 56),Z1032,Z1032⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R Z6714 u10 10) u74 74),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,(R u101 Z2734 101)⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z3862,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨Z1202,Z4949,Z1202,Z1202⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z6972 u34 34) u98 98),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R Z2910 u104 104)⟩,⟨⟨(R Z694 u10 10),Z4140,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u91 Z1425 91),Z5201,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2407,(R (R Z7279 u10 10) u74 74),Z2407,Z2407⟩,Z3178⟩,⟨⟨Z821,Z4440,Z821,Z821⟩,⟨(R u27 Z1559 27),Z5462,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2580,(R (R Z7528 u34 34) u98 98),Z2580,Z2580⟩,Z3297⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3645,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z4789 u8 8) u36 36),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1896 101),Z6774,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2793⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3891,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1239,Z5000,Z1239,Z1239⟩,⟨(R u44 (R Z2247 u36 36) 44),(R (R Z7173 u10 10) u74 74),(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,(R u57 Z2950 57)⟩,⟨⟨Z725,Z4224,Z725,Z725⟩,⟨(R Z1496 u89 89),Z5293,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2432,Z7347,Z2432,Z2432⟩,Z3200⟩,⟨⟨Z904,Z4508,Z904,Z904⟩,⟨(R u91 Z1597 91),Z5578,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2620 u59 59),(R (R Z7693 u34 34) u98 98),(R Z2620 u59 59),(R Z2620 u59 59)⟩,Z3313⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3754,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u85 Z1126 85),(R (R Z4872 u8 8) u56 56),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z1995 101),(R (R Z6847 u34 34) u98 98),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R Z2830 u56 56)⟩,⟨⟨(R u44 Z584 44),(R Z4016 u8 8),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R Z1329 u25 25),Z5061,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u101 Z2322 101),(R (R (R (R Z7205 u10 10) u34 34) u74 74) u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u71 Z770 71),Z4288,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1516,Z5345,Z1516,Z1516⟩,⟨(R u44 (R u40 Z2452 40) 44),Z7410,(R u44 (R u40 Z2452 40) 44),(R u44 (R u40 Z2452 40) 44)⟩,(R Z3236 u59 59)⟩,⟨⟨(R u27 Z941 27),(R Z4568 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1642,Z5680,Z1642,Z1642⟩,⟨Z2662,(R (R Z7757 u34 34) u98 98),Z2662,Z2662⟩,Z3380⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3814,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1147,Z4905,Z1147,Z1147⟩,⟨Z2112,(R (R Z6913 u10 10) u74 74),Z2112,Z2112⟩,Z2857⟩,⟨⟨(R Z665 u69 69),Z4064,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1390 91),Z5122,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2377,(R (R Z7244 u10 10) u74 74),Z2377,Z2377⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z803 u8 8),(R Z4356 u56 56),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1539,Z5400,Z1539,Z1539⟩,⟨Z2537,Z7456,Z2537,Z2537⟩,Z3268⟩,⟨⟨Z1006,Z4632,Z1006,Z1006⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z5783 u36 36) u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2688,Z7786,Z2688,Z2688⟩,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3548,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1014,(R Z4657 u56 56),Z1014,Z1014⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5799,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2693,Z7795,Z2693,Z2693⟩⟩,⟨⟨(R Z296 u69 69),Z3823,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 (R u71 Z1177 71) 85),Z4919,(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z6923,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,Z2890⟩,⟨⟨Z671,Z4088,Z671,Z671⟩,⟨(R u27 Z1397 27),Z5165,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2383,(R (R (R (R Z7252 u10 10) u34 34) u74 74) u98 98),Z2383,Z2383⟩,(R u121 Z3143 121)⟩,⟨⟨Z808,Z4380,Z808,Z808⟩,⟨Z1544,(R Z5412 u56 56),Z1544,Z1544⟩,⟨Z2554,Z7478,Z2554,Z2554⟩,Z3277⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1037,(R Z4716 u56 56),Z1037,Z1037⟩,⟨(R u37 Z1879 37),(R (R Z6750 u10 10) u74 74),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u71 Z385 71),Z3874,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4984,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u44 Z2224 44),(R (R Z6995 u34 34) u98 98),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2931 121)⟩,⟨⟨Z706,Z4160,Z706,Z706⟩,⟨(R u91 Z1430 91),Z5235,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2416,(R (R Z7297 u34 34) u98 98),Z2416,Z2416⟩,Z3186⟩,⟨⟨Z827,Z4460,Z827,Z827⟩,⟨(R u27 Z1570 27),(R Z5505 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2591 u98 98),(R (R Z7633 u34 34) u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3302⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3691,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1109,(R (R Z4803 u8 8) u36 36),Z1109,Z1109⟩,⟨(R u101 Z1939 101),Z6803,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2801⟩,⟨⟨(R u91 Z546 91),(R Z3976 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1244,Z5026,Z1244,Z1244⟩,⟨(R u37 Z2287 37),(R (R Z7179 u10 10) u74 74),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z749 u7 7),Z4244,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1504,Z5305,Z1504,Z1504⟩,⟨Z2439,(R (R Z7357 u34 34) u98 98),Z2439,Z2439⟩,Z3205⟩,⟨⟨Z920,Z4528,Z920,Z920⟩,⟨Z1617,Z5593,Z1617,Z1617⟩,⟨Z2630,Z7702,Z2630,Z2630⟩,Z3339⟩⟩,⟨⟨⟨Z188,Z3780,Z188,Z188⟩,⟨(R u85 Z1131 85),(R (R Z4885 u8 8) u56 56),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z6855,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,Z2839⟩,⟨⟨(R Z616 u108 108),(R Z4028 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1351,Z5074,Z1351,Z1351⟩,⟨Z2342,(R (R Z7212 u10 10) u74 74),Z2342,Z2342⟩,Z3089⟩,⟨⟨Z783,Z4308,Z783,Z783⟩,⟨Z1527,Z5360,Z1527,Z1527⟩,⟨Z2471,Z7435,Z2471,Z2471⟩,Z3247⟩,⟨⟨(R u91 Z973 91),(R Z4588 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1647,Z5690,Z1647,Z1647⟩,⟨Z2676,(R (R Z7762 u34 34) u98 98),Z2676,Z2676⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3564,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1022,Z4668,Z1022,Z1022⟩,⟨(R Z1788 u36 36),(R Z5847 u56 56),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z332 71),Z3835,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1184 71),Z4931,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z2170,(R (R Z6936 u34 34) u98 98),Z2170,Z2170⟩,Z2898⟩,⟨⟨Z679,(R Z4107 u56 56),Z679,Z679⟩,⟨(R u27 Z1401 27),Z5176,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2392,(R (R (R (R Z7256 u10 10) u34 34) u74 74) u98 98),Z2392,Z2392⟩,Z3158⟩,⟨⟨Z812,Z4404,Z812,Z812⟩,⟨Z1549,Z5432,Z1549,Z1549⟩,⟨(R Z2564 u34 34),(R (R Z7502 u34 34) u98 98),(R Z2564 u34 34),(R Z2564 u34 34)⟩,(R Z3288 u56 56)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3602,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1070 85),Z4732,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6759 u10 10) u74 74),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2771⟩,⟨⟨Z393,Z3880,Z393,Z393⟩,⟨Z1232,(R Z4992 u36 36),Z1232,Z1232⟩,⟨(R u44 Z2230 44),(R (R Z6999 u34 34) u98 98),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z2940 121)⟩,⟨⟨Z713,Z4180,Z713,Z713⟩,⟨(R Z1470 u25 25),Z5245,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2424,Z7308,Z2424,Z2424⟩,Z3193⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4476 u36 36),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1584 91),Z5525,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2600,(R (R Z7648 u34 34) u98 98),Z2600,Z2600⟩,Z3306⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3727,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1113,(R (R Z4834 u8 8) u56 56),Z1113,Z1113⟩,⟨Z1958,(R (R Z6829 u34 34) u98 98),Z1958,Z1958⟩,Z2805⟩,⟨⟨(R u91 Z555 91),(R Z3991 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1248,Z5037,Z1248,Z1248⟩,⟨(R u101 Z2307 101),(R (R Z7188 u10 10) u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u71 Z755 71),Z4260,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1508,Z5321,Z1508,Z1508⟩,⟨(R u40 Z2443 40),(R (R Z7361 u34 34) u98 98),(R u40 Z2443 40),(R u40 Z2443 40)⟩,Z3209⟩,⟨⟨Z930,(R Z4540 u56 56),Z930,Z930⟩,⟨Z1625,Z5601,Z1625,Z1625⟩,⟨(R Z2642 u123 123),(R (R Z7737 u34 34) u98 98),(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3353⟩⟩,⟨⟨⟨Z192,Z3787,Z192,Z192⟩,⟨Z1135,(R (R Z4894 u8 8) u56 56),Z1135,Z1135⟩,⟨(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R (R Z6903 u10 10) u74 74),(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56)⟩,Z2847⟩,⟨⟨Z640,(R (R Z4036 u8 8) u56 56),Z640,Z640⟩,⟨(R (R Z1357 u74 74) u89 89),Z5082,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R Z2351 u38 38),(R (R Z7233 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨Z790,Z4328,Z790,Z790⟩,⟨Z1531,Z5372,Z1531,Z1531⟩,⟨(R Z2485 u104 104),(R (R Z7447 u34 34) u98 98),(R Z2485 u104 104),(R Z2485 u104 104)⟩,(R Z3259 u123 123)⟩,⟨⟨Z985,Z4604,Z985,Z985⟩,⟨Z1652,Z5705,Z1652,Z1652⟩,⟨Z2680,(R (R Z7766 u34 34) u98 98),Z2680,Z2680⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3570,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1029,Z4684,Z1029,Z1029⟩,⟨Z1817,Z5854,Z1817,Z1817⟩,(R u37 Z2714 37)⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z3859,(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u71 Z1193 71),Z4940,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2188,Z6947,Z2188,Z2188⟩,Z2907⟩,⟨⟨Z686,Z4120,Z686,Z686⟩,⟨(R u91 Z1422 91),Z5185,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2403,(R (R Z7263 u10 10) u74 74),Z2403,Z2403⟩,Z3173⟩,⟨⟨Z818,Z4424,Z818,Z818⟩,⟨Z1553,(R Z5450 u56 56),Z1553,Z1553⟩,⟨Z2571,(R (R Z7522 u34 34) u98 98),Z2571,Z2571⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3619,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z4764 u8 8) u56 56),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1892 101),Z6767,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2781⟩,⟨⟨(R u65 Z443 65),Z3884,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1236,Z4996,Z1236,Z1236⟩,⟨(R u44 Z2239 44),Z7006,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 Z2947 57)⟩,⟨⟨Z721,Z4212,Z721,Z721⟩,⟨Z1483,Z5253,Z1483,Z1483⟩,⟨Z2429,(R (R Z7333 u34 34) u98 98),Z2429,Z2429⟩,Z3197⟩,⟨⟨Z896,Z4496,Z896,Z896⟩,⟨(R u91 Z1591 91),Z5567,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2616 u59 59),Z7678,(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3310⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3746,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u85 Z1123 85),(R (R Z4861 u8 8) u36 36),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1969 37),(R (R Z6844 u34 34) u98 98),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2824⟩,⟨⟨Z570,(R Z4008 u8 8),Z570,Z570⟩,⟨Z1252,Z5049,Z1252,Z1252⟩,⟨(R u101 Z2316 101),(R (R Z7198 u10 10) u74 74),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u71 Z764 71),(R Z4276 u36 36),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1512,Z5337,Z1512,Z1512⟩,⟨(R u40 Z2449 40),Z7388,(R u40 Z2449 40),(R u40 Z2449 40)⟩,Z3225⟩,⟨⟨Z934,(R Z4556 u36 36),Z934,Z934⟩,⟨Z1629,(R Z5665 u36 36),Z1629,Z1629⟩,⟨Z2649,(R (R Z7754 u34 34) u98 98),Z2649,Z2649⟩,Z3375⟩⟩,⟨⟨⟨Z247,Z3799,Z247,Z247⟩,⟨Z1139,(R (R Z4900 u8 8) u56 56),Z1139,Z1139⟩,⟨(R u121 Z2102 121),(R (R Z6908 u10 10) u74 74),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2854⟩,⟨⟨Z650,Z4052,Z650,Z650⟩,⟨(R u91 Z1381 91),(R Z5098 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2371,(R (R Z7239 u10 10) u74 74),Z2371,Z2371⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z799 u8 8),Z4352,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1535,Z5397,Z1535,Z1535⟩,⟨(R u121 Z2516 121),(R (R Z7451 u34 34) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3264⟩,⟨⟨Z1001,Z4620,Z1001,Z1001⟩,⟨Z1657,(R Z5747 u56 56),Z1657,Z1657⟩,⟨Z2685,Z7783,Z2685,Z2685⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3577,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1033,Z4700,Z1033,Z1033⟩,⟨(R (R Z1867 u98 98) u104 104),Z6719,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u71 Z380 71),Z3864,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1203,(R Z4962 u56 56),Z1203,Z1203⟩,⟨(R (R Z2219 u108 108) u123 123),Z6978,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R Z2911 u104 104)⟩,⟨⟨Z699,Z4144,Z699,Z699⟩,⟨(R u91 Z1426 91),Z5205,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2411,(R (R Z7281 u10 10) u74 74),Z2411,Z2411⟩,Z3179⟩,⟨⟨Z822,Z4444,Z822,Z822⟩,⟨(R u27 Z1560 27),(R Z5466 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2582,(R (R Z7529 u34 34) u98 98),Z2582,Z2582⟩,Z3298⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3661,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1095,(R Z4792 u8 8),Z1095,Z1095⟩,⟨(R u101 Z1898 101),(R (R Z6783 u34 34) u98 98),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2794⟩,⟨⟨(R u27 Z518 27),Z3914,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1240,(R Z5014 u36 36),Z1240,Z1240⟩,⟨Z2276,(R (R Z7174 u10 10) u74 74),Z2276,Z2276⟩,(R u57 Z2951 57)⟩,⟨⟨Z727,Z4228,Z727,Z727⟩,⟨Z1500,(R Z5294 u56 56),Z1500,Z1500⟩,⟨Z2433,Z7349,Z2433,Z2433⟩,Z3201⟩,⟨⟨Z905,Z4512,Z905,Z905⟩,⟨(R u91 Z1598 91),Z5579,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2621,(R (R Z7694 u34 34) u98 98),Z2621,Z2621⟩,Z3314⟩⟩,⟨⟨⟨Z183,Z3756,Z183,Z183⟩,⟨(R u85 Z1127 85),(R Z4876 u8 8),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1996 101),Z6850,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R Z2831 u56 56)⟩,⟨⟨Z596,(R Z4020 u8 8),Z596,Z596⟩,⟨(R (R Z1330 u10 10) u25 25),Z5066,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2325,(R (R Z7206 u10 10) u74 74),Z2325,Z2325⟩,Z2998⟩,⟨⟨Z773,Z4292,Z773,Z773⟩,⟨Z1517,Z5347,Z1517,Z1517⟩,⟨(R u44 (R u40 Z2453 40) 44),(R (R Z7424 u34 34) u98 98),(R u44 (R u40 Z2453 40) 44),(R u44 (R u40 Z2453 40) 44)⟩,Z3239⟩,⟨⟨(R u27 Z945 27),(R Z4572 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1643,Z5684,Z1643,Z1643⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z7758 u34 34) u98 98),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3441⟩⟩,⟨⟨⟨Z287,Z3816,Z287,Z287⟩,⟨Z1148,Z4909,Z1148,Z1148⟩,⟨Z2117,(R (R Z6915 u10 10) u74 74),Z2117,Z2117⟩,Z2858⟩,⟨⟨(R Z666 u69 69),Z4068,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z5123 u56 56),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2378,(R (R Z7245 u10 10) u74 74),Z2378,Z2378⟩,(R u121 Z3136 121)⟩,⟨⟨Z804,Z4360,Z804,Z804⟩,⟨Z1540,Z5401,Z1540,Z1540⟩,⟨Z2541,Z7458,Z2541,Z2541⟩,Z3270⟩,⟨⟨Z1008,(R Z4636 u56 56),Z1008,Z1008⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z5784 u36 36) u56 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2689,Z7788,Z2689,Z2689⟩,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3550,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1015,(R Z4659 u56 56),Z1015,Z1015⟩,⟨Z1765,Z5820,Z1765,Z1765⟩,⟨Z2695,Z7796,Z2695,Z2695⟩⟩,⟨⟨(R Z297 u69 69),Z3824,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1178 85),Z4921,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6926,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,Z2892⟩,⟨⟨Z673,Z4092,Z673,Z673⟩,⟨(R u27 Z1398 27),Z5170,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2385,(R (R (R (R Z7253 u10 10) u34 34) u74 74) u98 98),Z2385,Z2385⟩,(R u121 Z3144 121)⟩,⟨⟨Z809,(R Z4384 u36 36),Z809,Z809⟩,⟨Z1545,Z5415,Z1545,Z1545⟩,⟨Z2559,Z7479,Z2559,Z2559⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3593,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1038,(R Z4720 u56 56),Z1038,Z1038⟩,⟨(R u37 Z1880 37),(R (R Z6752 u10 10) u74 74),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2753⟩,⟨⟨(R u71 Z387 71),Z3875,(R u71 Z387 71),(R u71 Z387 71)⟩,⟨(R (R Z1226 u8 8) u56 56),Z4985,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u44 Z2226 44),(R (R Z6996 u34 34) u98 98),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2932 121)⟩,⟨⟨Z707,Z4164,Z707,Z707⟩,⟨Z1446,Z5240,Z1446,Z1446⟩,⟨Z2418,Z7298,Z2418,Z2418⟩,Z3187⟩,⟨⟨Z828,Z4464,Z828,Z828⟩,⟨(R u27 Z1571 27),Z5509,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2592 u98 98),(R (R Z7643 u34 34) u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3692,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1110,(R Z4806 u8 8),Z1110,Z1110⟩,⟨(R u101 Z1940 101),(R (R Z6819 u34 34) u98 98),(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2802⟩,⟨⟨(R u91 Z548 91),(R Z3980 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1245,Z5029,Z1245,Z1245⟩,⟨(R u37 Z2290 37),(R (R Z7182 u10 10) u74 74),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u57 Z2956 57)⟩,⟨⟨Z751,Z4248,Z751,Z751⟩,⟨Z1505,Z5310,Z1505,Z1505⟩,⟨(R u44 (R u40 Z2440 40) 44),(R (R Z7358 u34 34) u98 98),(R u44 (R u40 Z2440 40) 44),(R u44 (R u40 Z2440 40) 44)⟩,Z3206⟩,⟨⟨Z922,Z4532,Z922,Z922⟩,⟨Z1620,(R Z5594 u56 56),Z1620,Z1620⟩,⟨Z2632,Z7703,Z2632,Z2632⟩,Z3341⟩⟩,⟨⟨⟨Z189,Z3783,Z189,Z189⟩,⟨Z1132,(R Z4886 u8 8),Z1132,Z1132⟩,⟨(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56),Z6874,(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56),(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56)⟩,Z2840⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z4032 u8 8),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5075,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2345,(R (R Z7213 u10 10) u74 74),Z2345,Z2345⟩,Z3091⟩,⟨⟨Z784,Z4312,Z784,Z784⟩,⟨Z1528,(R Z5363 u36 36),Z1528,Z1528⟩,⟨Z2477,Z7438,Z2477,Z2477⟩,Z3251⟩,⟨⟨(R u91 Z977 91),Z4592,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1648,Z5691,Z1648,Z1648⟩,⟨Z2677,(R (R Z7763 u34 34) u98 98),Z2677,Z2677⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3566,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1025,Z4672,Z1025,Z1025⟩,⟨Z1799,(R Z5848 u56 56),Z1799,Z1799⟩,(R u37 Z2706 37)⟩,⟨⟨(R u71 Z334 71),Z3841,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u85 (R u71 Z1186 71) 85),Z4932,(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨(R u44 Z2175 44),Z6937,(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z2900⟩,⟨⟨Z680,(R Z4108 u56 56),Z680,Z680⟩,⟨(R u27 Z1403 27),Z5178,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2394,(R (R Z7259 u10 10) u74 74),Z2394,Z2394⟩,Z3160⟩,⟨⟨Z813,(R Z4408 u56 56),Z813,Z813⟩,⟨Z1550,(R Z5439 u56 56),Z1550,Z1550⟩,⟨(R Z2565 u34 34),Z7507,(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3291⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1072 85),(R (R Z4747 u8 8) u56 56),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1889 101),(R (R Z6760 u10 10) u74 74),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R (R Z2776 u38 38) u56 56)⟩,⟨⟨Z396,Z3881,Z396,Z396⟩,⟨Z1233,Z4993,Z1233,Z1233⟩,⟨(R u44 Z2233 44),(R (R Z7000 u34 34) u98 98),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z2942 121)⟩,⟨⟨Z717,Z4184,Z717,Z717⟩,⟨(R u85 Z1475 85),Z5249,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2425,(R (R Z7310 u34 34) u98 98),Z2425,Z2425⟩,Z3194⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4484,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1585 91),Z5526,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2604,(R (R Z7649 u34 34) u98 98),Z2604,Z2604⟩,Z3307⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3732,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,(R (R Z4845 u8 8) u56 56),Z1114,Z1114⟩,⟨(R u40 (R u37 Z1959 37) 40),(R (R Z6839 u34 34) u98 98),(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,Z2806⟩,⟨⟨(R u91 Z557 91),(R Z3992 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1249,Z5039,Z1249,Z1249⟩,⟨(R u101 Z2310 101),(R (R (R (R Z7192 u10 10) u34 34) u74 74) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u71 Z758 71),Z4264,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1509,Z5327,Z1509,Z1509⟩,⟨(R u40 Z2444 40),Z7364,(R u40 Z2444 40),(R u40 Z2444 40)⟩,Z3210⟩,⟨⟨Z931,Z4544,Z931,Z931⟩,⟨Z1626,Z5636,Z1626,Z1626⟩,⟨(R Z2644 u123 123),(R (R Z7738 u34 34) u98 98),(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3359⟩⟩,⟨⟨⟨Z193,Z3789,Z193,Z193⟩,⟨Z1136,(R Z4896 u8 8),Z1136,Z1136⟩,⟨(R (R u40 (R (R Z2036 u8 8) u36 36) 40) u56 56),(R (R Z6905 u10 10) u74 74),(R (R u40 (R (R Z2036 u8 8) u36 36) 40) u56 56),(R (R u40 (R (R Z2036 u8 8) u36 36) 40) u56 56)⟩,Z2850⟩,⟨⟨Z642,(R Z4040 u8 8),Z642,Z642⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5083,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R Z2353 u38 38),(R (R Z7236 u10 10) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z793,(R Z4332 u36 36),Z793,Z793⟩,⟨Z1532,(R Z5375 u36 36),Z1532,Z1532⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z7448 u34 34) u98 98),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,(R Z3260 u123 123)⟩,⟨⟨Z989,(R Z4608 u56 56),Z989,Z989⟩,⟨Z1653,(R (R Z5713 u36 36) u56 56),Z1653,Z1653⟩,⟨Z2681,(R (R Z7767 u34 34) u98 98),Z2681,Z2681⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1030,Z4688,Z1030,Z1030⟩,⟨Z1854,(R Z5857 u56 56),Z1854,Z1854⟩,(R u101 Z2729 101)⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z3860,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u71 Z1194 71),Z4945,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2207,Z6948,Z2207,Z2207⟩,(R Z2908 u104 104)⟩,⟨⟨Z687,Z4128,Z687,Z687⟩,⟨(R u91 Z1423 91),Z5190,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2404,(R (R Z7264 u10 10) u74 74),Z2404,Z2404⟩,Z3174⟩,⟨⟨Z819,Z4428,Z819,Z819⟩,⟨(R u27 Z1554 27),Z5452,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2574,(R (R Z7525 u34 34) u98 98),Z2574,Z2574⟩,Z3295⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4766 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1894 101),(R (R Z6769 u34 34) u98 98),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2790⟩,⟨⟨(R u65 Z447 65),Z3886,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1237,Z4997,Z1237,Z1237⟩,⟨(R u44 Z2242 44),Z7007,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z723 u74 74),(R Z4216 u36 36),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u85 Z1487 85),Z5255,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2430,Z7339,Z2430,Z2430⟩,Z3198⟩,⟨⟨Z898,(R Z4500 u56 56),Z898,Z898⟩,⟨(R u91 Z1592 91),(R Z5568 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2618 u59 59),(R (R Z7688 u34 34) u98 98),(R Z2618 u59 59),(R Z2618 u59 59)⟩,Z3311⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3749,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 Z1124 85),(R (R Z4863 u8 8) u36 36),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1970 37),(R (R Z6845 u34 34) u98 98),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z2827 u56 56)⟩,⟨⟨(R u44 Z572 44),(R (R Z4011 u8 8) u36 36),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨Z1253,(R Z5052 u56 56),Z1253,Z1253⟩,⟨(R u101 Z2317 101),(R (R Z7203 u10 10) u74 74),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u71 Z765 71),Z4280,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1513,Z5340,Z1513,Z1513⟩,⟨(R u40 Z2450 40),(R (R Z7401 u34 34) u98 98),(R u40 Z2450 40),(R u40 Z2450 40)⟩,(R Z3233 u59 59)⟩,⟨⟨Z935,(R Z4560 u36 36),Z935,Z935⟩,⟨Z1631,(R Z5669 u36 36),Z1631,Z1631⟩,⟨Z2651,(R (R Z7755 u34 34) u98 98),Z2651,Z2651⟩,Z3376⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3810,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1140,(R Z4903 u8 8),Z1140,Z1140⟩,⟨(R u121 Z2106 121),(R (R Z6911 u10 10) u74 74),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2855⟩,⟨⟨Z656,Z4056,Z656,Z656⟩,⟨(R u91 Z1387 91),Z5119,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2374,(R (R Z7242 u10 10) u74 74),Z2374,Z2374⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z801 u8 8),(R Z4353 u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1536,Z5398,Z1536,Z1536⟩,⟨(R u121 Z2525 121),(R (R Z7452 u34 34) u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3265⟩,⟨⟨Z1002,Z4624,Z1002,Z1002⟩,⟨Z1658,(R (R Z5757 u36 36) u56 56),Z1658,Z1658⟩,⟨Z2686,Z7784,Z2686,Z2686⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3578,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1034,Z4704,Z1034,Z1034⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z6721 u34 34) u98 98),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R u101 Z2740 101)⟩,⟨⟨(R u71 Z381 71),Z3866,(R u71 Z381 71),(R u71 Z381 71)⟩,⟨Z1206,Z4967,Z1206,Z1206⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z6982 u34 34) u98 98),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R u57 Z2916 57)⟩,⟨⟨Z700,Z4148,Z700,Z700⟩,⟨(R u91 Z1427 91),(R Z5218 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2412,(R (R Z7283 u10 10) u74 74),Z2412,Z2412⟩,Z3180⟩,⟨⟨Z823,Z4448,Z823,Z823⟩,⟨(R u27 Z1564 27),(R Z5490 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2585,(R (R Z7530 u34 34) u98 98),Z2585,Z2585⟩,Z3299⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3663,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1106,(R Z4793 u8 8),Z1106,Z1106⟩,⟨(R u101 Z1899 101),Z6784,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2795⟩,⟨⟨(R u27 Z524 27),(R Z3934 u36 36),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1241,(R (R Z5017 u36 36) u56 56),Z1241,Z1241⟩,⟨(R u37 Z2278 37),(R (R Z7176 u10 10) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 Z2952 57)⟩,⟨⟨Z728,Z4236,Z728,Z728⟩,⟨Z1501,Z5296,Z1501,Z1501⟩,⟨Z2434,Z7350,Z2434,Z2434⟩,Z3202⟩,⟨⟨Z906,(R Z4516 u36 36),Z906,Z906⟩,⟨Z1606,(R Z5588 u36 36),Z1606,Z1606⟩,⟨Z2623,(R (R Z7695 u34 34) u98 98),Z2623,Z2623⟩,Z3315⟩⟩,⟨⟨⟨Z185,Z3763,Z185,Z185⟩,⟨(R u85 Z1128 85),(R (R Z4879 u8 8) u56 56),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z6851,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,Z2834⟩,⟨⟨Z608,(R Z4021 u8 8),Z608,Z608⟩,⟨(R (R Z1331 u10 10) u25 25),Z5067,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨Z2329,(R (R Z7209 u10 10) u74 74),Z2329,Z2329⟩,Z3052⟩,⟨⟨Z777,Z4296,Z777,Z777⟩,⟨Z1518,Z5349,Z1518,Z1518⟩,⟨(R u40 Z2455 40),Z7428,(R u40 Z2455 40),(R u40 Z2455 40)⟩,Z3240⟩,⟨⟨(R u27 Z954 27),(R (R Z4576 u36 36) u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1644,Z5687,Z1644,Z1644⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R Z7759 u34 34) u98 98),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3443⟩⟩,⟨⟨⟨Z289,Z3817,Z289,Z289⟩,⟨Z1155,Z4913,Z1155,Z1155⟩,⟨(R u44 Z2118 44),Z6917,(R u44 Z2118 44),(R u44 Z2118 44)⟩,Z2886⟩,⟨⟨(R Z668 u69 69),Z4076,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1394,Z5124,Z1394,Z1394⟩,⟨Z2379,(R (R Z7247 u10 10) u74 74),Z2379,Z2379⟩,(R u121 Z3137 121)⟩,⟨⟨Z805,Z4364,Z805,Z805⟩,⟨Z1541,(R Z5404 u56 56),Z1541,Z1541⟩,⟨Z2545,Z7459,Z2545,Z2545⟩,Z3271⟩,⟨⟨Z1010,Z4640,Z1010,Z1010⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z5785 u36 36) u56 56),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2690,Z7789,Z2690,Z2690⟩,Z3515⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28303 ok28303)
