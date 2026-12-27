import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s40564 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 8781496952580097933360) (lf 57349)) (node (lf 1368103) (lf 900827140743299136) (lf 1368103) (lf 1368103)) (node (lf 811075) (lf 9371846803936382615596) (lf 811075) (lf 811075)) (node (lf 13208400242012121219110) (lf 135805658841168) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 13691617424) (lf 3211601) (lf 1062957271447371844) (lf 13691617424)) (node (lf 131403519221927) (lf 16107307036) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040845519) (lf 9371909869724328706120) (lf 16040845519) (lf 16040845519)) (node (lf 8855504637150434525356) (lf 846751505326768136) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10330428900450345598984) (lf 3416479) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1515671) (lf 9297870665461944008728) (lf 1515671) (lf 1515671)) (node (lf 16711852233) (lf 720660606197432346) (lf 16711852233) (lf 16711852233)) (node (lf 16712114357) (lf 846754803861651470) (lf 16712114357) (lf 16712114357))) (node (node (lf 105014166282383) (lf 963877533244899358) (lf 105014166282383) (lf 105014166282383)) (node (lf 95509714830349899516968988) (lf 1026943867054456860) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 52232909938719) (lf 135801498239024) (lf 52232909938719) (lf 52232909938719)) (node (lf 70927023726687) (lf 8707755000186771390490) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1335443) (lf 3440943) (lf 999895880608383024) (lf 1335443)) (node (lf 31339370061833) (lf 131954818703432) (lf 31339370061833) (lf 31339370061833)) (node (lf 56630687899719) (lf 8265006135112823734324) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712081639) (lf 5903597689503081414664) (lf 16712081639) (lf 16712081639))) (node (node (lf 9731956873) (lf 3244381) (lf 1071965570347958342) (lf 9731956873)) (node (lf 35737416605737) (lf 864785696119324716) (lf 35737416605737) (lf 35737416605737)) (node (lf 1744981) (lf 720650710592782344) (lf 1744981) (lf 1744981)) (node (lf 140203907735727) (lf 1062924286098538504) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12416393353) (lf 107215269789760) (lf 12416393353) (lf 12416393353)) (node (lf 4362543129) (lf 1008893184392282140) (lf 4362543129) (lf 4362543129)) (node (lf 8255152219) (lf 806241101060374560) (lf 8255152219) (lf 8255152219)) (node (lf 13872528070710259515448) (lf 1071934784022380558) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1318945) (lf 1008913530189774888) (lf 1318945) (lf 1318945)) (node (lf 4362592303) (lf 7084360459103108497438) (lf 4362592303) (lf 4362592303)) (node (lf 9371954918371161129118) (lf 1062952878165819452) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023841345) (lf 792721500716531744) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 10134560903) (lf 3506487) (lf 8117450201319434911804) (lf 10134560903)) (node (lf 128655344124076) (lf 1135024766928781398) (lf 128655344124076) (lf 128655344124076)) (node (lf 13490512069) (lf 1080969476167958586) (lf 13490512069) (lf 13490512069)) (node (lf 1117019166727536808) (lf 693629114774667272) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 1728659) (lf 3457383) (lf 122054381387856) (lf 1728659)) (node (lf 132504104607917) (lf 131953878761530) (lf 132504104607917) (lf 132504104607917)) (node (lf 1745093) (lf 990890333439754248) (lf 1745093) (lf 1745093)) (node (lf 958547) (lf 7231817309306648477710) (lf 958547) (lf 958547))) (node (node (lf 119859250946194) (lf 878297595049787416) (lf 119859250946194) (lf 119859250946194)) (node (lf 11585104751533025091634) (lf 1008900880973791260) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16846119067) (lf 1062937480237834272) (lf 16846119067) (lf 16846119067)) (node (lf 16980598971) (lf 720660608143589402) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521357598865) (lf 1135014320024813612) (lf 88521357598865) (lf 88521357598865)) (node (lf 17114325167) (lf 1080987066475216926) (lf 17114325167) (lf 17114325167)) (node (lf 123710025212065) (lf 1112510067393658948) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326211) (lf 8117450185926272122912) (lf 3326211) (lf 3326211)))) (node (node (node (lf 84122371432583) (lf 3178821) (lf 8707854098070271393852) (lf 84122371432583)) (node (lf 15906250925) (lf 1117019164512288870) (lf 15906250925) (lf 15906250925)) (node (lf 1695939) (lf 1080973874617188416) (lf 1695939) (lf 1695939)) (node (lf 1958123) (lf 6936768480020026228744) (lf 1958123) (lf 1958123))) (node (node (lf 2080563207) (lf 3359091) (lf 2080563207) (lf 2080563207)) (node (lf 1532083) (lf 1026943870007279712) (lf 1532083) (lf 1532083)) (node (lf 14967038103) (lf 882783596854009870) (lf 14967038103) (lf 14967038103)) (node (lf 1728691) (lf 6936768483318561112078) (lf 1728691) (lf 1728691))) (node (node (lf 52229017165839) (lf 107215269134364) (lf 52229017165839) (lf 52229017165839)) (node (lf 33539064504349) (lf 900825483422728220) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839492374438441811996) (lf 96762392371248) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 114852675792889672658419772) (lf 7305757414586021543962) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1335331) (lf 1008913530995081268) (lf 1335331) (lf 1335331)) (node (lf 106115691421873) (lf 9372080988917983051816) (lf 106115691421873) (lf 106115691421873)) (node (lf 64328745918533) (lf 1062958375723958342) (lf 64328745918533) (lf 64328745918533)) (node (lf 3326223) (lf 8191345248612301635616) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 90119) (lf 3244321) (lf 8117450194722365145136) (lf 90119)) (node (lf 11745435815) (lf 1026927930309902400) (lf 11745435815) (lf 11745435815)) (node (lf 1859779) (lf 9298167914032467279916) (lf 1859779) (lf 1859779)) (node (lf 15504007367) (lf 1062970465587003443) (lf 15504007367) (lf 15504007367))) (node (node (lf 1215988393071165446) (lf 3342673) (lf 8707854102468317904964) (lf 1215988393071165446)) (node (lf 11745419407) (lf 864777999537930270) (lf 11745419407) (lf 11745419407)) (node (lf 184724396580936) (lf 9371972920119112007752) (lf 184724396580936) (lf 184724396580936)) (node (lf 69826438324327) (lf 8191237149027105013768) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1253527) (lf 3441023) (lf 1253527) (lf 1253527)) (node (lf 1564839) (lf 9297969744653746339864) (lf 1564839) (lf 1564839)) (node (lf 15101141145) (lf 792718200235491354) (lf 15101141145) (lf 15101141145)) (node (lf 16443547861) (lf 8191237152325639897102) (lf 16443547861) (lf 16443547861))) (node (node (lf 122606218076311) (lf 131951999082526) (lf 122606218076311) (lf 122606218076311)) (node (lf 103916399665325) (lf 1117018059967332380) (lf 103916399665325) (lf 103916399665325)) (node (lf 12913153249393756520478) (lf 103359462211635) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 69826438225983) (lf 1062934181703188506) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 73733) (lf 3260721) (lf 8191345257408394657840) (lf 73733)) (node (lf 12416589993) (lf 963886881576763476) (lf 12416589993) (lf 12416589993)) (node (lf 127008023060679) (lf 9371810779537410097204) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712081637) (lf 7305550239107557474312) (lf 16712081637) (lf 16712081637))) (node (node (lf 97316511015049) (lf 3162463) (lf 8781641079862801956934) (lf 97316511015049)) (node (lf 1369129474381414440) (lf 900815592649981998) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1531287650685304900) (lf 1112485874110955528) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 8855513644349823500462) (lf 8707854069482969071624) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 50029859676187) (lf 123158389719136) (lf 50029859676187) (lf 50029859676187)) (node (lf 8120639513) (lf 783718697226534940) (lf 8120639513) (lf 8120639513)) (node (lf 6376087579) (lf 882803943993278496) (lf 6376087579) (lf 6376087579)) (node (lf 2056315) (lf 8781641049076476379150) (lf 2056315) (lf 2056315))) (node (node (lf 35736342749209) (lf 1135014319756378152) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228341791) (lf 8486313008707584557086) (lf 4228341791) (lf 4228341791)) (node (lf 53332690051153) (lf 1071960077420576828) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926889590881) (lf 8781442900588476366880) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 11208351879) (lf 3440955) (lf 882808889648119868) (lf 11208351879)) (node (lf 4094042157) (lf 131956428505099) (lf 4094042157) (lf 4094042157)) (node (lf 13490512009) (lf 9371846811632964010042) (lf 13490512009) (lf 13490512009)) (node (lf 7449976939) (lf 8781343808202534502408) (lf 7449976939) (lf 7449976939))) (node (node (lf 14295670937) (lf 3178861) (lf 8707863122861712195676) (lf 14295670937)) (node (lf 132503030800529) (lf 131954281414720) (lf 132503030800529) (lf 132503030800529)) (node (lf 16443482325) (lf 1062947927477813256) (lf 16443482325) (lf 16443482325)) (node (lf 111830139851395718072385586) (lf 8707556835206096961550) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51131384569883) (lf 954870333587488792) (lf 51131384569883) (lf 51131384569883)) (node (lf 105016045559963) (lf 1135001672419213340) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725987057755) (lf 1071944679626792992) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846119099) (lf 8781370839695903424538) (lf 16846119099) (lf 16846119099))) (node (node (lf 123705863954577) (lf 900827139535339566) (lf 123705863954577) (lf 123705863954577)) (node (lf 70922862583841) (lf 6641611585233067819048) (lf 70922862583841) (lf 70922862583841)) (node (lf 6913040483) (lf 1062957276212330564) (lf 6913040483) (lf 6913040483)) (node (lf 3383707) (lf 882793496485330976) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110512261177481) (lf 3293509) (lf 999902479959965756) (lf 110512261177481)) (node (lf 34637904994319) (lf 138554572824700) (lf 34637904994319) (lf 34637904994319)) (node (lf 1925315) (lf 9371900858127027437632) (lf 1925315) (lf 1925315)) (node (lf 68726792478821) (lf 8117360100739585015816) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10671546515) (lf 3539315) (lf 10671546515) (lf 10671546515)) (node (lf 4094107701) (lf 131956697333860) (lf 4094107701) (lf 4094107701)) (node (lf 15101255893) (lf 891811142040076302) (lf 15101255893) (lf 15101255893)) (node (lf 8121131109) (lf 8117360104038119899150) (lf 8121131109) (lf 8121131109))) (node (node (lf 34636696870927) (lf 123151744991243) (lf 34636696870927) (lf 34636696870927)) (node (lf 35738221977629) (lf 1026926274868150300) (lf 35738221977629) (lf 35738221977629)) (node (lf 1008927827197329612) (lf 990890336124108848) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 139105067180221) (lf 8781496940485470027802) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6778331171) (lf 1116999922052169780) (lf 6778331171) (lf 6778331171)) (node (lf 106115557171361) (lf 8264952087519248678956) (lf 106115557171361) (lf 106115557171361)) (node (lf 13134604257418382426180) (lf 135802974634054) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3424537) (lf 8707863089876363362336) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 286731) (lf 3195173) (lf 882802292578353200) (lf 286731)) (node (lf 15503581351) (lf 1135014321366990912) (lf 15503581351) (lf 15503581351)) (node (lf 11953940559313576148996) (lf 9371846805035894243374) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407143526599) (lf 120958292590684) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 113810124972175) (lf 3408215) (lf 8781650085962545086532) (lf 113810124972175)) (node (lf 16040452239) (lf 131951999713310) (lf 16040452239) (lf 16040452239)) (node (lf 184724396580936) (lf 9150621006130030886998) (lf 184724396580936) (lf 184724396580936)) (node (lf 1648386740300103782) (lf 891787498379329544) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 12416458905) (lf 13087408156) (lf 12416458905) (lf 12416458905)) (node (lf 2023575) (lf 9371846792941266337816) (lf 2023575) (lf 2023575)) (node (lf 1008923978503880856) (lf 882803943590625306) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 1040503) (lf 891790796914212878) (lf 1040503) (lf 1040503))) (node (node (lf 122606218043535) (lf 1144021518340046878) (lf 122606218043535) (lf 122606218043535)) (node (lf 139101174472877) (lf 8412471989217083588638) (lf 139101174472877) (lf 139101174472877)) (node (lf 123710025162911) (lf 990895278289027123) (lf 123710025162911) (lf 123710025162911)) (node (lf 140203773386943) (lf 8707863086577828479002) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1006706695) (lf 3391797) (lf 8707863098672456384560) (lf 1006706695)) (node (lf 11745468579) (lf 131955624009812) (lf 11745468579) (lf 11745468579)) (node (lf 8486466154191170060422) (lf 1080989266974900276) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16711983273) (lf 8707502788712033533960) (lf 16711983273) (lf 16711983273))) (node (node (lf 97317584773257) (lf 3318163) (lf 8781713137456840015942) (lf 97317584773257)) (node (lf 132503030849705) (lf 900818891184865332) (lf 132503030849705) (lf 132503030849705)) (node (lf 1745107) (lf 882780301741817864) (lf 1745107) (lf 1745107)) (node (lf 16175194349) (lf 8781650052977196253192) (lf 16175194349) (lf 16175194349))) (node (node (lf 85232590957989897477251082) (lf 16107307075) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622837) (lf 963862685005709340) (lf 16711622837) (lf 16711622837)) (node (lf 14967087323) (lf 891811143248035872) (lf 14967087323) (lf 14967087323)) (node (lf 8389615675) (lf 999877191192526862) (lf 8389615675) (lf 8389615675))) (node (node (lf 53328528777241) (lf 900827139401121836) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575611) (lf 8486340030305348829214) (lf 12953575611) (lf 12953575611)) (node (lf 53332689952801) (lf 135802303545404) (lf 53332689952801) (lf 53332689952801)) (node (lf 14167680482238421467232) (lf 846764696245076000) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 7305658333200028598407) (lf 3277117) (lf 8707755018878469062716) (lf 7305658333200028598407)) (node (lf 12685025453) (lf 1135030264486920288) (lf 12685025453) (lf 12685025453)) (node (lf 1646729) (lf 1080989267377553466) (lf 1646729) (lf 1646729)) (node (lf 8255299691) (lf 7231844327605877866504) (lf 8255299691) (lf 8255299691))) (node (node (lf 14228553874) (lf 3309933) (lf 1062970466929311836) (lf 14228553874)) (node (lf 8855234388183685070992) (lf 1026930675867746376) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 52232641372183) (lf 1071955126732570632) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007251) (lf 7231844330904412749838) (lf 2007251) (lf 2007251))) (node (node (lf 1279072875734892573) (lf 1116999920173121560) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 12819325083) (lf 1008905279020367900) (lf 12819325083) (lf 12819325083)) (node (lf 53332555767837) (lf 846775148047990832) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889607261) (lf 7305703371390492999706) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 123708011454617) (lf 1035935128356700206) (lf 123708011454617) (lf 123708011454617)) (node (lf 70922862567473) (lf 8486340035802906968104) (lf 70922862567473) (lf 70922862567473)) (node (lf 15369789603) (lf 1071964471440556100) (lf 15369789603) (lf 15369789603)) (node (lf 3260681) (lf 8707755003485306273824) (lf 3260681) (lf 3260681)))) (node (node (node (lf 900812294115631238) (lf 3227975) (lf 891820483728162884) (lf 900812294115631238)) (node (lf 61027123585039) (lf 1144052856904466556) (lf 61027123585039) (lf 61027123585039)) (node (lf 15906480325) (lf 1080987068756918336) (lf 15906480325) (lf 15906480325)) (node (lf 13429788191944845590572) (lf 792708309798223880) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14429642887) (lf 3424633) (lf 14429642887) (lf 14429642887)) (node (lf 1098981675520925874) (lf 139654084034686) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 15101255881) (lf 990890333842407438) (lf 15101255881) (lf 15101255881)) (node (lf 8389566549) (lf 792711608333107214) (lf 8389566549) (lf 8389566549))) (node (node (lf 86441664369572614550798358) (lf 16106676252) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723839311901) (lf 1008916274136809500) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135030266232471756) (lf 1062946276330856496) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 139104664395965) (lf 8117450182627737239578) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6778429481) (lf 900827140340645946) (lf 6778429481) (lf 6778429481)) (node (lf 869299194305118384) (lf 8264979109117012951084) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443613413) (lf 135804584968272) (lf 16443613413) (lf 16443613413)) (node (lf 3195163) (lf 1062937481580478496) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 8707755012281399296048) (lf 77978150488493595035746308)) (node (lf 2751782921) (lf 1008916280780783688) (lf 2751782921) (lf 2751782921)) (node (lf 954875284611965122) (lf 8486340042399976734772) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16175128805) (lf 1071986465699643500) (lf 16175128805) (lf 16175128805))) (node (node (lf 927828394321764486) (lf 3539287) (lf 1071964472044535876) (lf 927828394321764486)) (node (lf 1450033) (lf 837761899331797032) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 806222407751811080) (lf 6107619411) (lf 6107619411)) (node (lf 140203907735787) (lf 8781541966586139164680) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1515673) (lf 107213927612460) (lf 1515673) (lf 1515673)) (node (lf 3825639465) (lf 774706000279355420) (lf 3825639465) (lf 3825639465)) (node (lf 1117015867118911640) (lf 135800021450778) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2089207) (lf 891790800135438350) (lf 2089207) (lf 2089207))) (node (node (lf 8191210140627843104918) (lf 878307491728326696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1135012671898730668) (lf 8264916051025648255006) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 140202699579551) (lf 999902483382517820) (lf 140202699579551) (lf 140202699579551)) (node (lf 1148553160883421374) (lf 1071941382300352538) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1543626759) (lf 3359031) (lf 1062946277673500720) (lf 1543626759)) (node (lf 15772115117) (lf 1008923977362178134) (lf 15772115117) (lf 15772115117)) (node (lf 40136939708425) (lf 9298276004821570879540) (lf 40136939708425) (lf 40136939708425)) (node (lf 16711753897) (lf 6493947543058389352456) (lf 16711753897) (lf 16711753897))) (node (node (lf 5570256915) (lf 3391845) (lf 1071977664975962192) (lf 5570256915)) (node (lf 106114751766697) (lf 1135006071808557108) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832804037) (lf 1112497968739041288) (lf 14832804037) (lf 14832804037)) (node (lf 132507124990128) (lf 1071931486695702536) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 120409073901723) (lf 139651064135806) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416524441) (lf 1134999473395925020) (lf 12416524441) (lf 12416524441)) (node (lf 14967070931) (lf 135800424103968) (lf 14967070931) (lf 14967070931)) (node (lf 8255266875) (lf 6493974574551758274586) (lf 8255266875) (lf 8255266875))) (node (node (lf 10625756950164884652056) (lf 131952938418187) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819325103) (lf 9150449838557864919070) (lf 12819325103) (lf 12819325103)) (node (lf 70925010313249) (lf 1112497972765573188) (lf 70925010313249) (lf 70925010313249)) (node (lf 14167680481138641207360) (lf 8781496943784004911136) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 9740205143286557491204) (lf 3408193) (lf 1062952873400860732) (lf 9740205143286557491204)) (node (lf 15906349229) (lf 1117018065000661092) (lf 15906349229) (lf 15906349229)) (node (lf 1695949) (lf 9298276008120105762874) (lf 1695949) (lf 1695949)) (node (lf 16846266603) (lf 8191075019440519381000) (lf 16846266603) (lf 16846266603))) (node (node (lf 2080579607) (lf 3260783) (lf 1071986462277091436) (lf 2080579607)) (node (lf 483379) (lf 1135017066924834888) (lf 483379) (lf 483379)) (node (lf 12618104422856248573974) (lf 806229005224329230) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056419) (lf 8191075022739054264334) (lf 2056419) (lf 2056419))) (node (node (lf 34636831121435) (lf 92363473354780) (lf 34636831121435) (lf 34636831121435)) (node (lf 35738222026805) (lf 1116991671687872540) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839366271999406669852) (lf 1112496871911751728) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926889492541) (lf 8707655920994969059354) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1008911880453079192) (lf 1144021519413788718) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 70922862469153) (lf 1080973873006575656) (lf 70922862469153) (lf 70922862469153)) (node (lf 1876069) (lf 990900775847247923) (lf 1876069) (lf 1876069)) (node (lf 3211535) (lf 999887084515360800) (lf 3211535) (lf 3211535)))) (node (node (node (lf 221195) (lf 3260747) (lf 8781541999571487998020) (lf 221195)) (node (lf 12819243183) (lf 98965710602268) (lf 12819243183) (lf 12819243183)) (node (lf 1941709) (lf 1144046259633373248) (lf 1941709) (lf 1941709)) (node (lf 139104396091565) (lf 8117414143935113560072) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 31338296188937) (lf 3539321) (lf 31338296188937) (lf 31338296188937)) (node (lf 93696104730989123072213014) (lf 900803493189877784) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711868569) (lf 1062927585371848718) (lf 16711868569) (lf 16711868569)) (node (lf 7852433461) (lf 8117414147233648443406) (lf 7852433461) (lf 7852433461))) (node (node (lf 105014166282395) (lf 139651063988252) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570745373) (lf 1008922871206674460) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332690034719) (lf 1071953475719815216) (lf 53332690034719) (lf 53332690034719)) (node (lf 1139548160517701820) (lf 882790197950447642) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10773348923201055637508) (lf 131954483085370) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 869298094524989600) (lf 9298023798844391161900) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1099008066820260036) (lf 135805524607056) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3326235) (lf 846773492338098224) (lf 3326235) (lf 3326235)))))) (node (node (node (node (node (lf 90117) (lf 3490079) (lf 846773495559323696) (lf 90117)) (node (lf 3154452519) (lf 954870336271843392) (lf 3154452519) (lf 3154452519)) (node (lf 1614019) (lf 8265096202707324796972) (lf 1614019) (lf 1614019)) (node (lf 13208400238163494748198) (lf 12013535312) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 13691617424) (lf 3244369) (lf 1071964470836330564) (lf 13691617424)) (node (lf 105015240155279) (lf 138548129792028) (lf 105015240155279) (lf 105015240155279)) (node (lf 14966972559) (lf 1080987069293789256) (lf 14966972559) (lf 14966972559)) (node (lf 9298240007368015970476) (lf 7305793433487435923464) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1261038684137005064) (lf 3441021) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 1564851) (lf 6862999526919656341528) (lf 1564851) (lf 1564851)) (node (lf 14295834777) (lf 806232304564568090) (lf 14295834777) (lf 14295834777)) (node (lf 16980549861) (lf 7305793436785970806798) (lf 16980549861) (lf 16980549861))) (node (node (lf 122606352326799) (lf 1008913529518686238) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557187765) (lf 1117015860944044060) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825364451359) (lf 882808893070671932) (lf 69825364451359) (lf 69825364451359)) (node (lf 70927023726655) (lf 891797397205205018) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 1597587) (lf 3178801) (lf 1062946276331094064) (lf 1597587)) (node (lf 10920724719606218145800) (lf 1117002671837872200) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12027664485213765386246) (lf 8412580087702768582708) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16175128777) (lf 6493893499862860808200) (lf 16175128777) (lf 16175128777))) (node (node (lf 10805715087) (lf 3277149) (lf 108860241739846) (lf 10805715087)) (node (lf 1369121227842879528) (lf 1026915282704957484) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 51132995625029) (lf 806232303356608520) (lf 51132995625029) (lf 51132995625029)) (node (lf 140203773452463) (lf 1071931485487497224) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1269787) (lf 109964250185800) (lf 1269787) (lf 1269787)) (node (lf 8120705081) (lf 131951998779420) (lf 8120705081) (lf 8120705081)) (node (lf 6241869851) (lf 846764694902824992) (lf 6241869851) (lf 6241869851)) (node (lf 1693419988264583224) (lf 78073916162062) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 18144022470681) (lf 1026927928699289640) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362592287) (lf 7379508364282998194206) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918370892693662) (lf 1062952874139287612) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023808609) (lf 8117360113933724549152) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 11208302727) (lf 3522871) (lf 8191237177614407335996) (lf 11208302727)) (node (lf 128655344107682) (lf 1144031966183538774) (lf 128655344107682) (lf 128655344107682)) (node (lf 110514274869385) (lf 9150449853951027707962) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117024664419893416) (lf 8117261021547782684680) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 10403111059) (lf 3506535) (lf 1071986461069115472) (lf 10403111059)) (node (lf 132503030833297) (lf 1135009370343440442) (lf 132503030833297) (lf 132503030833297)) (node (lf 2007253) (lf 999873890375589896) (lf 2007253) (lf 2007253)) (node (lf 1007735) (lf 7305604285601620901902) (lf 1007735) (lf 1007735))) (node (node (lf 981886983952621714) (lf 878300893584719896) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 94905178124558541550665754) (lf 1026915279751708700) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675162) (lf 1062947929088426016) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114816747) (lf 8117288053041151606810) (lf 17114816747) (lf 17114816747))) (node (node (lf 106113677910169) (lf 1144021519279570988) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114325151) (lf 9150593953745941037086) (lf 17114325151) (lf 17114325151)) (node (lf 15101321377) (lf 999906875724562483) (lf 15101321377) (lf 15101321377)) (node (lf 3416479) (lf 8191237162221244547104) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110511187370119) (lf 3195205) (lf 990895280705208380) (lf 110511187370119)) (node (lf 15906349229) (lf 1135033563021803622) (lf 15906349229) (lf 15906349229)) (node (lf 1794255) (lf 9150485886046581620800) (lf 1794255) (lf 1794255)) (node (lf 1925347) (lf 7231916385199915925512) (lf 1925347) (lf 1925347))) (node (node (lf 5838725143) (lf 3391859) (lf 5838725143) (lf 5838725143)) (node (lf 1466531) (lf 1035951069262037088) (lf 1466531) (lf 1466531)) (node (lf 14430036119) (lf 882803942785318926) (lf 14430036119) (lf 14430036119)) (node (lf 9224480056518695862450) (lf 7231916388498450808846) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52231030448159) (lf 109964249595932) (lf 52231030448159) (lf 52231030448159)) (node (lf 68723570860085) (lf 954868679756480540) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103053766869) (lf 98418102501424) (lf 139103053766869) (lf 139103053766869)) (node (lf 114852675792889672658288700) (lf 846761397710192666) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1368227) (lf 1026927929504596020) (lf 1368227) (lf 1368227)) (node (lf 106115691421857) (lf 6862999537914772619308) (lf 106115691421857) (lf 106115691421857)) (node (lf 7852630117) (lf 1062958371697426502) (lf 7852630117) (lf 7852630117)) (node (lf 3391763) (lf 8707854082677108604960) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 155655) (lf 3277089) (lf 8191237171017337569328) (lf 155655)) (node (lf 15503532199) (lf 1035935129564659776) (lf 15503532199) (lf 15503532199)) (node (lf 1613893) (lf 1135039059036438572) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 1062970466325332060) (lf 16040911047) (lf 16040911047))) (node (node (lf 1215997189164187654) (lf 3391829) (lf 8781641078763290329156) (lf 1215997189164187654)) (node (lf 16040452263) (lf 900806796556959774) (lf 16040452263) (lf 16040452263)) (node (lf 184724396580936) (lf 9371981927318366765128) (lf 184724396580936) (lf 184724396580936)) (node (lf 61030076833839) (lf 8707745983091911983112) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 88520954929289) (lf 3539327) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564823) (lf 8264979098121896673304) (lf 1564823) (lf 1564823)) (node (lf 16711950489) (lf 806241100657721370) (lf 16711950489) (lf 16711950489)) (node (lf 16443547829) (lf 8707745986390446866446) (lf 16443547829) (lf 16443547829))) (node (node (lf 105014032031887) (lf 131954482855966) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021045) (lf 1135032458745249820) (lf 139100906021045) (lf 139100906021045)) (node (lf 12913288357932669026334) (lf 103366106153020) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 115457138711704186634747966) (lf 1071941381092147226) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 4630585349) (lf 3309873) (lf 8707854091473201627184) (lf 4630585349)) (node (lf 11879653513) (lf 1008922877850550356) (lf 11879653513) (lf 11879653513)) (node (lf 8486466157489772093634) (lf 9298059832039456702516) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175112393) (lf 639585919246123016) (lf 16175112393) (lf 16175112393))) (node (node (lf 10805715081) (lf 3211615) (lf 990900778263347270) (lf 10805715081)) (node (lf 106114751783085) (lf 131953073455150) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531287651155091524) (lf 846775145363636232) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 9372026984762365821102) (lf 8781641045777941495816) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 32437673615379) (lf 125357412974692) (lf 32437673615379) (lf 32437673615379)) (node (lf 12953526453) (lf 837761893560287260) (lf 12953526453) (lf 12953526453)) (node (lf 6107586587) (lf 882793495881351200) (lf 6107586587) (lf 6107586587)) (node (lf 8523849851) (lf 990869991937769486) (lf 8523849851) (lf 8523849851))) (node (node (lf 53328528793625) (lf 1144021519011135528) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523341883) (lf 9150395795362336374814) (lf 8523341883) (lf 8523341883)) (node (lf 70925010329693) (lf 103362683437107) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889590849) (lf 792721503937757216) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 13355835527) (lf 3506491) (lf 891816085681651772) (lf 13355835527)) (node (lf 7315267629) (lf 131956428505155) (lf 7315267629) (lf 7315267629)) (node (lf 1646789) (lf 8486511182484352008250) (lf 1646789) (lf 1646789)) (node (lf 7315742819) (lf 693629117995892744) (lf 7315742819) (lf 7315742819))) (node (node (lf 12080840850) (lf 3195245) (lf 8781650099156684619868) (lf 12080840850)) (node (lf 132504104607889) (lf 1135012668878323776) (lf 132504104607889) (lf 132504104607889)) (node (lf 16443416773) (lf 1062924286836965384) (lf 16443416773) (lf 16443416773)) (node (lf 2023669) (lf 8781343811501069385742) (lf 2023669) (lf 2023669))) (node (node (lf 51131384602653) (lf 1008913529116033048) (lf 51131384602653) (lf 51131384602653)) (node (lf 12685107355) (lf 1008901980485435420) (lf 12685107355) (lf 12685107355)) (node (lf 68725718605909) (lf 1071944680231256096) (lf 68725718605909) (lf 68725718605909)) (node (lf 9372081034554964132026) (lf 720660611364814874) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 123708011454623) (lf 954870335063883822) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738222010417) (lf 7084360464600666636328) (lf 35738222010417) (lf 35738222010417)) (node (lf 7181475939) (lf 1112518863486812228) (lf 7181475939) (lf 7181475939)) (node (lf 3178761) (lf 891800692518862880) (lf 3178761) (lf 3178761)))) (node (node (node (lf 110512261243017) (lf 3342661) (lf 8781713131959281877052) (lf 110512261243017)) (node (lf 61027123601455) (lf 139654084452478) (lf 61027123601455) (lf 61027123601455)) (node (lf 1925339) (lf 8265105220901695832128) (lf 1925339) (lf 1925339)) (node (lf 1639378441399517284) (lf 8191147077034557440008) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 14429642899) (lf 3252619) (lf 14429642899) (lf 14429642899)) (node (lf 11363716799950966136882) (lf 1135032460087623780) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14430150857) (lf 1112497969141694478) (lf 14430150857) (lf 14430150857)) (node (lf 8121131093) (lf 8191147080333092323342) (lf 8121131093) (lf 8121131093))) (node (node (lf 52228882915343) (lf 123158389325852) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723839311925) (lf 131954280759324) (lf 68723839311925) (lf 68723839311925)) (node (lf 1135030266232520916) (lf 999895880608145456) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139105067049149) (lf 846761400931418138) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6778363939) (lf 1135014320561684532) (lf 6778363939) (lf 6778363939)) (node (lf 106115557105825) (lf 9150395803058917769260) (lf 106115557105825) (lf 106115557105825)) (node (lf 15906676963) (lf 120952453726259) (lf 15906676963) (lf 15906676963)) (node (lf 3490073) (lf 8781650066171335786528) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 286739) (lf 3227941) (lf 891809488611885104) (lf 286739)) (node (lf 8486285992611741450374) (lf 1144021520621748288) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940565910645915652) (lf 1080987067548958766) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407143526567) (lf 1062971565098647603) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 96217938911367) (lf 3424599) (lf 999906878006476868) (lf 96217938911367)) (node (lf 131403384938639) (lf 1134993977180651550) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 1135039062526099552) (lf 5839167571) (lf 5839167571)) (node (lf 1648378493627318318) (lf 8117459179931387346952) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1319065) (lf 107212988088350) (lf 1319065) (lf 1319065)) (node (lf 9076653869361316282518) (lf 9150593950447406153752) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117015867253227672) (lf 1112496870435356698) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 974951) (lf 8117459183229922230286) (lf 974951) (lf 974951))) (node (node (lf 122608365592719) (lf 878296496611885096) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100905971885) (lf 1080956280149180446) (lf 139100905971885) (lf 139100905971885)) (node (lf 140202833862815) (lf 990895284127760444) (lf 140202833862815) (lf 140202833862815)) (node (lf 1148555360443678942) (lf 8781650062872800903194) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1543577607) (lf 3424565) (lf 8781650074967428808752) (lf 1543577607)) (node (lf 12550791341) (lf 1117009268907638868) (lf 12550791341) (lf 12550791341)) (node (lf 8486466157489704943750) (lf 9150620987438333214772) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712081609) (lf 8781289765007005958152) (lf 16712081609) (lf 16712081609))) (node (node (lf 792721505079378056) (lf 3342687) (lf 1062958372301406278) (lf 792721505079378056)) (node (lf 106114751783057) (lf 954862086713409588) (lf 106114751783057) (lf 106114751783057)) (node (lf 121510330785989) (lf 1112496869227397128) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507192107185) (lf 999873892657643528) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 85232590957988797898440714) (lf 16107724944) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953526441) (lf 1008898681950502940) (lf 12953526441) (lf 12953526441)) (node (lf 14832853203) (lf 891800695136108576) (lf 14832853203) (lf 14832853203)) (node (lf 8523833451) (lf 8781713106670514438158) (lf 8523833451) (lf 8523833451))) (node (node (lf 53330676293661) (lf 954870334929666092) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575599) (lf 9150422816960100646942) (lf 12953575599) (lf 12953575599)) (node (lf 70925010329633) (lf 891820483057057843) (lf 70925010329633) (lf 70925010329633)) (node (lf 116061638510497148659564608) (lf 8117414157129253093408) (lf 116061638510497148659564608) (lf 116061638510497148659564608)))) (node (node (node (lf 1122313) (lf 3309885) (lf 891816088902877244) (lf 1122313)) (node (lf 1450157) (lf 1144037463741677664) (lf 1450157) (lf 1450157)) (node (lf 876611) (lf 9150620990736868098106) (lf 876611) (lf 876611)) (node (lf 13355992209000642732130) (lf 7305631303900850290696) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 14228553880) (lf 3342701) (lf 8781713150650979549278) (lf 14228553880)) (node (lf 8855301943827497320592) (lf 1035937875122503752) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12618104422856248672326) (lf 1112519958971924488) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2007219) (lf 7305631307199385174030) (lf 2007219) (lf 2007219))) (node (node (lf 1302559) (lf 1135014318682636312) (lf 1302559) (lf 1302559)) (node (lf 16845856923) (lf 1026919677798285340) (lf 16845856923) (lf 16845856923)) (node (lf 68725987057693) (lf 846773494955343920) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732019293) (lf 792718202181648410) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 123708011454609) (lf 131954482987054) (lf 123708011454609) (lf 123708011454609)) (node (lf 70922862567457) (lf 1080966176425066536) (lf 70922862567457) (lf 70922862567457)) (node (lf 15772475619) (lf 107764153057348) (lf 15772475619) (lf 15772475619)) (node (lf 3293449) (lf 8781541979780278698016) (lf 3293449) (lf 3293449)))) (node (node (node (lf 900812294652502150) (lf 3162443) (lf 8117459212916736180292) (lf 900812294652502150)) (node (lf 11142328850567662002214) (lf 810731505474502680) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1679557) (lf 9298167925027583557696) (lf 1679557) (lf 1679557)) (node (lf 1639378441399468076) (lf 7231970428395444469768) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 7895918115861830975622) (lf 3449251) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 466967) (lf 756688302966538264) (lf 466967) (lf 466967)) (node (lf 16711950551) (lf 1112510063769780238) (lf 16711950551) (lf 16711950551)) (node (lf 8389566517) (lf 7231970431693979353102) (lf 8389566517) (lf 8389566517))) (node (node (lf 86441664369572614550765582) (lf 16107724828) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 33538661785629) (lf 131954817695772) (lf 33538661785629) (lf 33538661785629)) (node (lf 1826911) (lf 1062947930162167856) (lf 1826911) (lf 1826911)) (node (lf 1139548161054703836) (lf 8191237158922709663770) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6778429485) (lf 954870335869190202) (lf 6778429485) (lf 6778429485)) (node (lf 869299194305118368) (lf 9150422824656682041388) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15906676933) (lf 129749620490291) (lf 15906676933) (lf 15906676933)) (node (lf 3244315) (lf 1071944680835235872) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1204359) (lf 3375401) (lf 8781541988576371720240) (lf 1204359)) (node (lf 3825606697) (lf 1026930679290298440) (lf 3825606697) (lf 3825606697)) (node (lf 1026932878649893058) (lf 9150422829054728552500) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16711999717) (lf 1112519965682810988) (lf 16711999717) (lf 16711999717))) (node (node (lf 927837190414786694) (lf 3539291) (lf 990900775847329862) (lf 927837190414786694)) (node (lf 26941189365801) (lf 864783497096069160) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430150867) (lf 693629112828510216) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735783) (lf 891787501600555016) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 101715631349897) (lf 107214061830190) (lf 101715631349897) (lf 101715631349897)) (node (lf 3825639449) (lf 810734797835190300) (lf 3825639449) (lf 3825639449)) (node (lf 1794139) (lf 990890334647713818) (lf 1794139) (lf 1794139)) (node (lf 2023655) (lf 990869989521752078) (lf 2023655) (lf 2023655))) (node (node (lf 8191210140627843104910) (lf 900827139132686376) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1135011022429913260) (lf 8412490003615593103390) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9371954918371161194702) (lf 999902479355985980) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9408965512754617893054) (lf 6936768493214165762080) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617368583) (lf 3408183) (lf 1071953476928258096) (lf 2617368583)) (node (lf 12550791331) (lf 1026938375871692886) (lf 12550791331) (lf 12550791331)) (node (lf 44535120453641) (lf 8265006138411358617658) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117024664420122824) (lf 6936669400828223897608) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 10109185075051814371347) (lf 3359079) (lf 120954869743696) (lf 10109185075051814371347)) (node (lf 97318390276241) (lf 1144013271063314484) (lf 97318390276241) (lf 97318390276241)) (node (lf 16443482325) (lf 98415418146824) (lf 16443482325) (lf 16443482325)) (node (lf 974965) (lf 5903651735997144842254) (lf 974965) (lf 974965))) (node (node (lf 102265185853586) (lf 107212584484888) (lf 102265185853586) (lf 102265185853586)) (node (lf 16711622825) (lf 837764092583575580) (lf 16711622825) (lf 16711622825)) (node (lf 16846151899) (lf 990879885126164512) (lf 16846151899) (lf 16846151899)) (node (lf 17114833147) (lf 6936696432321592819738) (lf 17114833147) (lf 17114833147))) (node (node (lf 10625756967207516225564) (lf 131952938606636) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12819325087) (lf 9371810767442782191646) (lf 12819325087) (lf 12819325087)) (node (lf 70925010214945) (lf 107764152664132) (lf 70925010214945) (lf 70925010214945)) (node (lf 3162371) (lf 846764699466301472) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740205152082650513412) (lf 3440961) (lf 1071960072789819452) (lf 9740205152082650513412)) (node (lf 1941677) (lf 1135032463510175844) (lf 1941677) (lf 1941677)) (node (lf 1679555) (lf 7822320312737077985344) (lf 1679555) (lf 1679555)) (node (lf 1941739) (lf 8707583853505326350344) (lf 1941739) (lf 1941739))) (node (node (lf 5838675991) (lf 3285391) (lf 5838675991) (lf 5838675991)) (node (lf 417827) (lf 1144024266179592264) (lf 417827) (lf 417827)) (node (lf 14967038163) (lf 1112477078420455438) (lf 14967038163) (lf 14967038163)) (node (lf 2056403) (lf 8707583856803861233678) (lf 2056403) (lf 2056403))) (node (node (lf 52229017165851) (lf 107213658325020) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738222026797) (lf 1135006070465789980) (lf 35738222026797) (lf 35738222026797)) (node (lf 105181121531399715726983196) (lf 891809487940640816) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 70926889361469) (lf 8781442897289941483546) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1008911880453079184) (lf 878307492533633076) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 96716463925156082222497824) (lf 9371846801737359360040) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 59930162520133) (lf 1112510067527876678) (lf 59930162520133) (lf 59930162520133)) (node (lf 3244303) (lf 1062937480238071840) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13758734481) (lf 3293515) (lf 891820486949388356) (lf 13758734481)) (node (lf 11879702671) (lf 109960827043868) (lf 11879702671) (lf 11879702671)) (node (lf 14966972615) (lf 9372062987713613070400) (lf 14966972615) (lf 14966972615)) (node (lf 132507057627309) (lf 8191201120230085984264) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1261025489527685128) (lf 3187075) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1515699) (lf 1026904284635299864) (lf 1515699) (lf 1515699)) (node (lf 15101239497) (lf 1112518859862933518) (lf 15101239497) (lf 15101239497)) (node (lf 16980582645) (lf 8191201123528620867598) (lf 16980582645) (lf 16980582645))) (node (node (lf 122606352326811) (lf 878294296917508126) (lf 122606352326811) (lf 122606352326811)) (node (lf 95507501207548606221221916) (lf 1008923970718318620) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 69825498701911) (lf 96765613596720) (lf 69825498701911) (lf 69825498701911)) (node (lf 9335178535360133824700) (lf 891797393983979546) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10773348927599102148612) (lf 1116999922454822970) (lf 10773348927599102148612) (lf 10773348927599102148612)) (node (lf 565315) (lf 9371810775139363586092) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 130849266335795) (lf 1892455) (lf 1892455)) (node (lf 3440925) (lf 8117414165925346115632) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 155653) (lf 3178785) (lf 7305793455477668479024) (lf 155653)) (node (lf 6912548903) (lf 963877535526600768) (lf 6912548903) (lf 6912548903)) (node (lf 1630403) (lf 9298113870836938735660) (lf 1630403) (lf 1630403)) (node (lf 13208400242012120989734) (lf 16576938064) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1671340) (lf 3260753) (lf 107760730112068) (lf 1671340)) (node (lf 131404458762415) (lf 810734804009386014) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040714383) (lf 9298167929425630068808) (lf 16040714383) (lf 16040714383)) (node (lf 9298226494919463764140) (lf 882780299124572168) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10805780631) (lf 3539325) (lf 10805780631) (lf 10805780631)) (node (lf 1466535) (lf 7379508360984463310872) (lf 1466535) (lf 1466535)) (node (lf 16711852185) (lf 720660610760835098) (lf 16711852185) (lf 16711852185)) (node (lf 16980549845) (lf 882783597659455502) (lf 16980549845) (lf 16980549845))) (node (node (lf 122608365609119) (lf 1026927928028200990) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557187757) (lf 1135030259721961500) (lf 106115557187757) (lf 106115557187757)) (node (lf 69825364418591) (lf 1112496872717058108) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023595583) (lf 990876586591518746) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 1597603) (lf 3211569) (lf 1071953475720052784) (lf 1597603)) (node (lf 11879653543) (lf 1135017070347386952) (lf 11879653543) (lf 11879653543)) (node (lf 12027736542807803314182) (lf 9150449850652492824628) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16175128745) (lf 6936615357632695353352) (lf 16175128745) (lf 16175128745))) (node (node (lf 11879456911) (lf 3293533) (lf 8191345269503022563398) (lf 11879456911)) (node (lf 1369129474381430828) (lf 131952939237420) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 64327672045637) (lf 1112477078017802248) (lf 64327672045637) (lf 64327672045637)) (node (lf 9372026984762366017742) (lf 74775381278728) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 17044376608787) (lf 116561319952468) (lf 17044376608787) (lf 17044376608787)) (node (lf 3825541145) (lf 1134993975837704220) (lf 3825541145) (lf 3825541145)) (node (lf 6376087635) (lf 846775146974248992) (lf 6376087635) (lf 6376087635)) (node (lf 2040053) (lf 8191345238716696985614) (lf 2040053) (lf 2040053))) (node (node (lf 35736342749213) (lf 131954482937896) (lf 35736342749213) (lf 35736342749213)) (node (lf 8523358271) (lf 8264952079822667284510) (lf 8523358271) (lf 8523358271)) (node (lf 9371950412022486253726) (lf 1112518862949941308) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023808577) (lf 8191147090228696973344) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 13355786375) (lf 3359035) (lf 8707746011679214305340) (lf 13355786375)) (node (lf 128655344124066) (lf 1026943873429831776) (lf 128655344124066) (lf 128655344124066)) (node (lf 1646791) (lf 9371810782835944980538) (lf 1646791) (lf 1646791)) (node (lf 1117024664285675688) (lf 8191047997842755108872) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 14161240211) (lf 3539303) (lf 129750962896976) (lf 14161240211)) (node (lf 106114751733905) (lf 900825488254632000) (lf 106114751733905) (lf 106114751733905)) (node (lf 134705007206597) (lf 999897532694511624) (lf 134705007206597) (lf 134705007206597)) (node (lf 1007699) (lf 693632413309550606) (lf 1007699) (lf 1007699))) (node (node (lf 33537319477275) (lf 878307490654584856) (lf 33537319477275) (lf 33537319477275)) (node (lf 11585104751532957909018) (lf 131952938418204) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810525) (lf 1062937480976498720) (lf 1810525) (lf 1810525)) (node (lf 17114816731) (lf 8191075029336124031002) (lf 17114816731) (lf 17114816731))) (node (node (lf 123705863954585) (lf 878300895061114926) (lf 123705863954585) (lf 123705863954585)) (node (lf 1581121) (lf 9150611968144450551838) (lf 1581121) (lf 1581121)) (node (lf 15101304993) (lf 999906881429028932) (lf 15101304993) (lf 15101304993)) (node (lf 3514795) (lf 8707745996286051516448) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92919001391241) (lf 3227973) (lf 8707863105269526151228) (lf 92919001391241)) (node (lf 1433647) (lf 1144040762276560998) (lf 1433647) (lf 1433647)) (node (lf 1925327) (lf 9371846814931498893376) (lf 1925327) (lf 1925327)) (node (lf 2056427) (lf 7305703361494888349704) (lf 2056427) (lf 2056427))) (node (node (lf 10671562903) (lf 3424627) (lf 10671562903) (lf 10671562903)) (node (lf 1466515) (lf 131956428898400) (lf 1466515) (lf 1466515)) (node (lf 122609976631495) (lf 882783600276701198) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007157) (lf 7305703364793423233038) (lf 2007157) (lf 2007157))) (node (node (lf 17044242358287) (lf 116561319460892) (lf 17044242358287) (lf 17044242358287)) (node (lf 33539064438813) (lf 963875879145439260) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103322218709) (lf 96765009854512) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852565098911132447113276) (lf 8117414153830718210074) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1859747) (lf 1035935128759353396) (lf 1859747) (lf 1859747)) (node (lf 106115691323553) (lf 7084360466799689891884) (lf 106115691323553) (lf 106115691323553)) (node (lf 7315693637) (lf 1112518863621029958) (lf 7315693637) (lf 7315693637)) (node (lf 3375385) (lf 8781641058972081029152) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 286727) (lf 3326241) (lf 8707746005082144538672) (lf 286727)) (node (lf 11745419427) (lf 131954483134528) (lf 11745419427) (lf 11745419427)) (node (lf 55531042054213) (lf 8486313017503677579310) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911015) (lf 1112518865097424988) (lf 16040911015) (lf 16040911015))) (node (node (lf 1215997190170861578) (lf 3490133) (lf 990899678751719492) (lf 1215997190170861578)) (node (lf 12819226767) (lf 1008893187614048286) (lf 12819226767) (lf 12819226767)) (node (lf 22549241928) (lf 1144046260170244168) (lf 22549241928) (lf 22549241928)) (node (lf 69826438324271) (lf 8781532959386884407304) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10268893321) (lf 3309953) (lf 10268893321) (lf 10268893321)) (node (lf 2023615) (lf 8486340027006813945880) (lf 2023615) (lf 2023615)) (node (lf 16711753881) (lf 792718204798894106) (lf 16711753881) (lf 16711753881)) (node (lf 16443416757) (lf 8781532962685419290638) (lf 16443416757) (lf 16443416757))) (node (node (lf 122606218076303) (lf 1116999920575774750) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557138605) (lf 1135033558256893980) (lf 106115557138605) (lf 106115557138605)) (node (lf 12913288357932668993566) (lf 103362079621180) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 115457138711704186634616894) (lf 84670985928730) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 565253) (lf 3326257) (lf 8781641067768174051376) (lf 565253)) (node (lf 12416524425) (lf 1026937276360065108) (lf 12416524425) (lf 12416524425)) (node (lf 7896134315035445444742) (lf 9371846808334429126708) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175112361) (lf 8117206978352254140424) (lf 16175112361) (lf 16175112361))) (node (node (lf 11879456905) (lf 3277151) (lf 8707863110767084290118) (lf 11879456905)) (node (lf 106114751783081) (lf 837768496401563700) (lf 106114751783081) (lf 106114751783081)) (node (lf 14832804051) (lf 882780298319126536) (lf 14832804051) (lf 14832804051)) (node (lf 9372026984762097385646) (lf 990866693402886152) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 50029859659795) (lf 126456924602470) (lf 50029859659795) (lf 50029859659795)) (node (lf 12416622761) (lf 864783491727163420) (lf 12416622761) (lf 12416622761)) (node (lf 8255135771) (lf 1112496870838009888) (lf 8255135771) (lf 8255135771)) (node (lf 8389615723) (lf 8707863079980758712334) (lf 8389615723) (lf 8389615723))) (node (node (lf 53330676293663) (lf 878300894926897196) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228243487) (lf 9297969747952281223198) (lf 4228243487) (lf 4228243487)) (node (lf 53332690051105) (lf 103366106546236) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926889394241) (lf 7231970441589584003104) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13355901063) (lf 3522875) (lf 8117459208518689669180) (lf 13355901063)) (node (lf 59927477755949) (lf 131956429316192) (lf 59927477755949) (lf 59927477755949)) (node (lf 13490495625) (lf 9150593969139103825978) (lf 13490495625) (lf 13490495625)) (node (lf 8255283307) (lf 6493974564656153624584) (lf 8255283307) (lf 8255283307))) (node (node (lf 14228324498) (lf 3244397) (lf 999920072146010204) (lf 14228324498)) (node (lf 7084346957107568115856) (lf 963880281084444744) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1761367) (lf 1112518859460280328) (lf 1761367) (lf 1761367)) (node (lf 2056437) (lf 6493974567954688507918) (lf 2056437) (lf 2056437))) (node (node (lf 1279055281669775386) (lf 1026927927625547800) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 16845873339) (lf 837768490630152220) (lf 16845873339) (lf 16845873339)) (node (lf 51133398294557) (lf 87969520574496) (lf 51133398294557) (lf 51133398294557)) (node (lf 2072701) (lf 6936768489915630878746) (lf 2072701) (lf 2072701))) (node (node (lf 106113677861009) (lf 1008913530592428078) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738222010401) (lf 8486313014205142695976) (lf 35738222010401) (lf 35738222010401)) (node (lf 7181492323) (lf 1071964470836232243) (lf 7181492323) (lf 7181492323)) (node (lf 3211529) (lf 8117459193125526880288) (lf 3211529) (lf 3211529)))) (node (node (node (lf 756688309946753158) (lf 3162439) (lf 1062952874743267388) (lf 756688309946753158)) (node (lf 61026184060943) (lf 1135043458626453624) (lf 61026184060943) (lf 61026184060943)) (node (lf 1053962173398220994) (lf 9371909865326282195008) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1639370194860933164) (lf 8707655911099364409352) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10671546503) (lf 3375481) (lf 10671546503) (lf 10671546503)) (node (lf 12685090997) (lf 131956831551590) (lf 12685090997) (lf 12685090997)) (node (lf 16711868629) (lf 98415820800014) (lf 16711868629) (lf 16711868629)) (node (lf 8121131061) (lf 8707655914397899292686) (lf 8121131061) (lf 8121131061))) (node (node (lf 52228882882575) (lf 125357412614172) (lf 52228882882575) (lf 52228882882575)) (node (lf 35738221912093) (lf 1116998268757737500) (lf 35738221912093) (lf 35738221912093)) (node (lf 1135030266232520908) (lf 999897535378866224) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 139104664527069) (lf 7305793443383040573466) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3557138473) (lf 1144021519816441908) (lf 3557138473) (lf 3557138473)) (node (lf 106115288670369) (lf 9297969755648862617644) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789637) (lf 120958292295760) (lf 15369789637) (lf 15369789637)) (node (lf 3522841) (lf 999887086797176864) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 548883) (lf 3260709) (lf 8117459201921619902512) (lf 548883)) (node (lf 1384489) (lf 954873085252239432) (lf 1384489) (lf 1384489)) (node (lf 125908377215173) (lf 7084387492795500675124) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143297191) (lf 1062971565836959838) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 113811198697607) (lf 3473751) (lf 8781713136357328388164) (lf 113811198697607)) (node (lf 131404458745999) (lf 774711504548495400) (lf 131404458745999) (lf 131404458745999)) (node (lf 6107603027) (lf 1144046261780856928) (lf 6107603027) (lf 6107603027)) (node (lf 1648386740300103726) (lf 8191246156226359771144) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 12416393353) (lf 107213659177000) (lf 12416393353) (lf 12416393353)) (node (lf 1515577) (lf 9150620972045170425880) (lf 1515577) (lf 1515577)) (node (lf 1117010369560772760) (lf 891811142845382682) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 974935) (lf 8191246159524894654478) (lf 974935) (lf 974935))) (node (node (lf 7010483411371519295630) (lf 878300894658461736) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 864795044787683500) (lf 7379472335485979164702) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 140202699612375) (lf 990895280101228604) (lf 140202699612375) (lf 140202699612375)) (node (lf 1148555360443678910) (lf 8781713113267584204826) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 2617319431) (lf 3506485) (lf 999895882890199088) (lf 2617319431)) (node (lf 15772016813) (lf 1135023667417153620) (lf 15772016813) (lf 15772016813)) (node (lf 1646665) (lf 1117024661063794740) (lf 1646665) (lf 1646665)) (node (lf 16712081577) (lf 639585922467348488) (lf 16712081577) (lf 16712081577))) (node (node (lf 1204243) (lf 3440993) (lf 999920069864292432) (lf 1204243)) (node (lf 132504104607919) (lf 131953476108340) (lf 132504104607919) (lf 132504104607919)) (node (lf 14832804051) (lf 891787497708085256) (lf 14832804051) (lf 14832804051)) (node (lf 16175194289) (lf 8781713103371979554824) (lf 16175194289) (lf 16175194289))) (node (node (lf 85232590957989897410068490) (lf 136352529252472) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526425) (lf 131952669949980) (lf 12953526425) (lf 12953526425)) (node (lf 16846135515) (lf 1112497970349654048) (lf 16846135515) (lf 16846135515)) (node (lf 8523833435) (lf 1062927585975828494) (lf 8523833435) (lf 8523833435))) (node (node (lf 53330676293657) (lf 1008913530458210348) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575583) (lf 9297996769550045495326) (lf 12953575583) (lf 12953575583)) (node (lf 70925010313297) (lf 891820490371940420) (lf 70925010313297) (lf 70925010313297)) (node (lf 14167680482238421270592) (lf 8191201133424225517600) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 40134926082057) (lf 3350935) (lf 990895278289190972) (lf 40134926082057)) (node (lf 15906250925) (lf 1035953271707844708) (lf 15906250925) (lf 15906250925)) (node (lf 876635) (lf 9298194943326812946490) (lf 876635) (lf 876635)) (node (lf 16040960235) (lf 720650712538939400) (lf 16040960235) (lf 16040960235))) (node (node (lf 1237015) (lf 3162479) (lf 1062971566440939614) (lf 1237015)) (node (lf 8855301943827497287824) (lf 131954818285640) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 12618104422856248672278) (lf 74775381041160) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056439) (lf 720654011073822734) (lf 2056439) (lf 2056439))) (node (node (lf 18144022454295) (lf 1144021517937393688) (lf 18144022454295) (lf 18144022454295)) (node (lf 9224227824150620029082) (lf 1035926877187244060) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718556701) (lf 1112492473865175088) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727731888189) (lf 8117360110635189665818) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 864779649745617040) (lf 1116999921649516590) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 35737953509409) (lf 9298023796645367906344) (lf 35737953509409) (lf 35737953509409)) (node (lf 15504007331) (lf 108863664291910) (lf 15504007331) (lf 15504007331)) (node (lf 3326217) (lf 891800695740088352) (lf 3326217) (lf 3326217)))) (node (node (node (lf 900812294652559497) (lf 3195211) (lf 8191246189211708604484) (lf 900812294652559497)) (node (lf 91277957943850287122137102) (lf 86871082516508) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15906611405) (lf 9371954901322555981888) (lf 15906611405) (lf 15906611405)) (node (lf 139104396091621) (lf 7305757404690416893960) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1253401) (lf 3473785) (lf 1253401) (lf 1253401)) (node (lf 516119) (lf 810731499300290584) (lf 516119) (lf 516119)) (node (lf 15101255833) (lf 1062927584633184270) (lf 15101255833) (lf 15101255833)) (node (lf 7852564565) (lf 7305757407988951777294) (lf 7852564565) (lf 7852564565))) (node (node (lf 88521357615255) (lf 136352529055772) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570810925) (lf 1135017065582231580) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690034775) (lf 1062946277069520944) (lf 53332690034775) (lf 53332690034775)) (node (lf 1139548161054703804) (lf 8707745992987516633114) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10773132750418941853700) (lf 1008913531397734458) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 869299194305052832) (lf 9297996777246626889772) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16443547845) (lf 129754385449040) (lf 16443547845) (lf 16443547845)) (node (lf 3277083) (lf 7231970450385677025328) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1335431) (lf 3457321) (lf 891809491833110576) (lf 1335431)) (node (lf 3288670217) (lf 1035937878545055816) (lf 3288670217) (lf 3288670217)) (node (lf 1026937276964839618) (lf 9297996781644673400884) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15504023753) (lf 130853897240686) (lf 15504023753) (lf 15504023753))) (node (node (lf 927837191354318991) (lf 3178845) (lf 999907975236288582) (lf 927837191354318991)) (node (lf 35737416622125) (lf 900812294115098664) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698586323) (lf 806229004821676040) (lf 14698586323) (lf 14698586323)) (node (lf 132507192058031) (lf 990866690986868744) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10805780617) (lf 107214464483380) (lf 10805780617) (lf 10805780617)) (node (lf 8120639541) (lf 837756396002066460) (lf 8120639541) (lf 8120639541)) (node (lf 6376104027) (lf 1062947928685772826) (lf 6376104027) (lf 6376104027)) (node (lf 2023639) (lf 999877188910710798) (lf 2023639) (lf 2023639))) (node (node (lf 8191210140627843072142) (lf 954870334661230632) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564735) (lf 1080958479172468766) (lf 1564735) (lf 1564735)) (node (lf 8265145767599913156766) (lf 1112511166368432188) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023841401) (lf 7231916398394055458848) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 4764852231) (lf 3424567) (lf 7305793462074738245692) (lf 4764852231)) (node (lf 102266259734690) (lf 131955758227542) (lf 102266259734690) (lf 102266259734690)) (node (lf 44535120437257) (lf 8412580091001303466042) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117024664420122792) (lf 7231817306008113594376) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 1237139) (lf 3408231) (lf 1062971565098647632) (lf 1237139)) (node (lf 132503030833321) (lf 864793392700719162) (lf 132503030833321) (lf 132503030833321)) (node (lf 1810645) (lf 135798813491208) (lf 1810645) (lf 1810645)) (node (lf 1007733) (lf 6493947546356924235790) (lf 1007733) (lf 1007733))) (node (node (lf 119857371898002) (lf 878294296514854936) (lf 119857371898002) (lf 119857371898002)) (node (lf 1531963) (lf 900814488306286620) (lf 1531963) (lf 1531963)) (node (lf 14967070875) (lf 990890335050367008) (lf 14967070875) (lf 14967070875)) (node (lf 16980599019) (lf 7231844337501482516506) (lf 16980599019) (lf 16980599019))) (node (node (lf 10625756967207516225560) (lf 131954482970668) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 17114325179) (lf 9371846796239801221150) (lf 17114325179) (lf 17114325179)) (node (lf 12987084341976450695200) (lf 135802840023108) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3195139) (lf 7305793446681575456800) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9740205152083657170950) (lf 3522881) (lf 103362683600956) (lf 9740205152083657170950)) (node (lf 12685025453) (lf 1144039662764933220) (lf 12685025453) (lf 12685025453)) (node (lf 1794253) (lf 7896107289032050409536) (lf 1794253) (lf 1794253)) (node (lf 16040943843) (lf 8781370829800298774536) (lf 16040943843) (lf 16040943843))) (node (node (lf 2080563219) (lf 3309935) (lf 2080563219) (lf 2080563219)) (node (lf 417811) (lf 1008923973939626070) (lf 417811) (lf 417811)) (node (lf 14430134471) (lf 806241099852414990) (lf 14430134471) (lf 14430134471)) (node (lf 2056371) (lf 8781370833098833657870) (lf 2056371) (lf 2056371))) (node (node (lf 18144022421519) (lf 107214463729692) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723839311931) (lf 1116994970222805020) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492374438441861148) (lf 891811144321777712) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727329366109) (lf 792718205402873882) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8265006124671624741008) (lf 900827139937992756) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 96718788228421268288241712) (lf 8412724196293774934056) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315693667) (lf 999907980940656710) (lf 7315693667) (lf 7315693667)) (node (lf 3260687) (lf 1071944679627030560) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1409168) (lf 3342667) (lf 990899676335702084) (lf 1409168)) (node (lf 16040468655) (lf 123154966773788) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 9371900862525073948744) (lf 16040714439) (lf 16040714439)) (node (lf 139104127590573) (lf 8707709954294892953608) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1261038684137005078) (lf 3219847) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1564857) (lf 1134990677302804504) (lf 1564857) (lf 1564857)) (node (lf 16711950549) (lf 1071934784022142990) (lf 16711950549) (lf 16711950549)) (node (lf 16712114405) (lf 8707709957593427836942) (lf 16712114405) (lf 16712114405))) (node (node (lf 88521357582479) (lf 878307491057238046) (lf 88521357582479) (lf 88521357582479)) (node (lf 95509714830349899919622172) (lf 131955757334556) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 53332690001951) (lf 98418102894640) (lf 53332690001951) (lf 53332690001951)) (node (lf 1139544861982818492) (lf 8117459189826991996954) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10773348927599370584068) (lf 1135014320964337722) (lf 10773348927599370584068) (lf 10773348927599370584068)) (node (lf 581699) (lf 7896107278036934131756) (lf 581699) (lf 581699)) (node (lf 61029808136231) (lf 130853897093200) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490077) (lf 8191201142220318539824) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 286725) (lf 3211553) (lf 882802289357127728) (lf 286725)) (node (lf 6912598055) (lf 1008913531800387648) (lf 6912598055) (lf 6912598055)) (node (lf 1728707) (lf 1080987067414741036) (lf 1728707) (lf 1728707)) (node (lf 16040911075) (lf 999920069864292403) (lf 16040911075) (lf 16040911075))) (node (node (lf 1171471) (lf 3293521) (lf 8191345268403510935620) (lf 1171471)) (node (lf 131403519221903) (lf 837756401773658142) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978770998018190) (lf 9371954905720602493000) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1957999) (lf 8117450172732132589576) (lf 1957999) (lf 1957999))) (node (node (lf 10268893321) (lf 3383707) (lf 10268893321) (lf 10268893321)) (node (lf 1466519) (lf 8486313005409049673752) (lf 1466519) (lf 1466519)) (node (lf 16711950537) (lf 1112477079225761818) (lf 16711950537) (lf 16711950537)) (node (lf 16980549813) (lf 8117450176030667472910) (lf 16980549813) (lf 16980549813))) (node (node (lf 87421577519247) (lf 1035935127282958366) (lf 87421577519247) (lf 87421577519247)) (node (lf 139101174472891) (lf 131956696973340) (lf 139101174472891) (lf 139101174472891)) (node (lf 12913288357932669026390) (lf 891816092325429308) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 69827243532351) (lf 999883785980477466) (lf 69827243532351) (lf 69827243532351)))) (node (node (node (lf 106663500726406) (lf 3244337) (lf 96765613834288) (lf 106663500726406)) (node (lf 11342766217) (lf 1144024269602144328) (lf 11342766217) (lf 11342766217)) (node (lf 12027736550504384708614) (lf 9298023803242437673012) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16711999657) (lf 7231763262812585050120) (lf 16711999657) (lf 16711999657))) (node (node (lf 88520417992841) (lf 3342685) (lf 8707854103567829532742) (lf 88520417992841)) (node (lf 1369129474381430824) (lf 1135001673762045996) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1531287651155091538) (lf 806241099449761800) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 9372026984762366017710) (lf 8191345235418162102280) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 32437673631771) (lf 117660831580246) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639529) (lf 774711497837576220) (lf 8120639529) (lf 8120639529)) (node (lf 8255168603) (lf 882793492458659872) (lf 8255168603) (lf 8255168603)) (node (lf 2039993) (lf 8707854072781503954958) (lf 2039993) (lf 2039993))) (node (node (lf 53328528793629) (lf 1116999921246863400) (lf 53328528793629) (lf 53328528793629)) (node (lf 4228341807) (lf 8412526032412612132894) (lf 4228341807) (lf 4228341807)) (node (lf 1843297) (lf 1071960072789655603) (lf 1843297) (lf 1843297)) (node (lf 70927023611969) (lf 8707655924293503942688) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 10134610055) (lf 3391803) (lf 8781532987974186729532) (lf 10134610055)) (node (lf 1417261) (lf 1035951072684589152) (lf 1417261) (lf 1417261)) (node (lf 13490512009) (lf 9298059835337991585850) (lf 13490512009) (lf 13490512009)) (node (lf 1925227) (lf 8707556831907562078216) (lf 1925227) (lf 1925227))) (node (node (lf 12147957907) (lf 3441003) (lf 130850474541136) (lf 12147957907)) (node (lf 132504104607913) (lf 1026926277821235264) (lf 132504104607913) (lf 132504104607913)) (node (lf 14832804037) (lf 1062924286098300936) (lf 14832804037) (lf 14832804037)) (node (lf 811091) (lf 8117261024846317568014) (lf 811091) (lf 811091))) (node (node (lf 51129505521691) (lf 900827138058944536) (lf 51129505521691) (lf 51129505521691)) (node (lf 12819341499) (lf 1116987273641295900) (lf 12819341499) (lf 12819341499)) (node (lf 53332555817045) (lf 1112518861070893088) (lf 53332555817045) (lf 53332555817045)) (node (lf 17114816699) (lf 8707583863400931000346) (lf 17114816699) (lf 17114816699))) (node (node (lf 106113677910161) (lf 878307492130979886) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738356162593) (lf 9298275992726942973982) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709958095008) (lf 999906877402497092) (lf 123709958095008) (lf 123709958095008)) (node (lf 3547567) (lf 8781532972581023940640) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110511187435657) (lf 3260741) (lf 8781650081564498575420) (lf 110511187435657)) (node (lf 26941189316623) (lf 136355549569144) (lf 26941189316623) (lf 26941189316623)) (node (lf 1794243) (lf 8265096213702441074752) (lf 1794243) (lf 1794243)) (node (lf 1941613) (lf 792708306576998408) (lf 1941613) (lf 1941613))) (node (node (lf 10268893319) (lf 3506547) (lf 10268893319) (lf 10268893319)) (node (lf 1482805) (lf 1135030261064368224) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 1112496869630050318) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389599349) (lf 792711605111881742) (lf 8389599349) (lf 8389599349))) (node (node (lf 52228882915351) (lf 117660831105052) (lf 52228882915351) (lf 52228882915351)) (node (lf 68723570860061) (lf 1008911876090232860) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218701) (lf 135801497845808) (lf 139103322218701) (lf 139103322218701)) (node (lf 139105067180253) (lf 8707709964190497603610) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3020234787) (lf 131954483036212) (lf 3020234787) (lf 3020234787)) (node (lf 106115557171377) (lf 7379508371979579588652) (lf 106115557171377) (lf 106115557171377)) (node (lf 7852564549) (lf 1071965570347876403) (lf 7852564549) (lf 7852564549)) (node (lf 3408153) (lf 990879887542419488) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 548871) (lf 3178789) (lf 8781532981377116962864) (lf 548871)) (node (lf 11745419399) (lf 1116999922857476160) (lf 11745419399) (lf 11745419399)) (node (lf 11953868501719538221060) (lf 7084387489496965791790) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15503777959) (lf 1071977664975962163) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961448981879698046982) (lf 3359063) (lf 8707863109667572662340) (lf 9961448981879698046982)) (node (lf 16040583343) (lf 1026907586123563038) (lf 16040583343) (lf 16040583343)) (node (lf 22549364817) (lf 9372081006510169096264) (lf 22549364817) (lf 22549364817)) (node (lf 69826438291503) (lf 882780302345797640) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10805780617) (lf 107212585435160) (lf 10805780617) (lf 10805780617)) (node (lf 1368215) (lf 9297996766251510611992) (lf 1368215) (lf 1368215)) (node (lf 1117015867253227720) (lf 846775146571595802) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 991351) (lf 882783600880680974) (lf 991351) (lf 991351))) (node (node (lf 122608365592731) (lf 1135014319085289502) (lf 122608365592731) (lf 122608365592731)) (node (lf 139101174472885) (lf 138554572242972) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202833862871) (lf 135802303152188) (lf 140202833862871) (lf 140202833862871)) (node (lf 140204578824415) (lf 8707854079378573721626) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1105927) (lf 3375413) (lf 990888683635441712) (lf 1105927)) (node (lf 828759099802173576) (lf 1035944475614822484) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8486430125394151096454) (lf 1080987067951611956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16711983305) (lf 8190993954647226564616) (lf 16711983305) (lf 16711983305))) (node (node (lf 11879587985) (lf 3293535) (lf 999907977518104646) (lf 11879587985)) (node (lf 97318524493969) (lf 864790094165835828) (lf 97318524493969) (lf 97318524493969)) (node (lf 14295916741) (lf 882803942382665736) (lf 14295916741) (lf 14295916741)) (node (lf 9372022478413690945710) (lf 8707863076682223829000) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 85232590831888008332066826) (lf 16107307019) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416622745) (lf 900812289282998300) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825608357357961242) (lf 891800691847618592) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615707) (lf 8781650056275731136526) (lf 8389615707) (lf 8389615707))) (node (node (lf 35736342732825) (lf 878307491996762156) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523341871) (lf 7084387480700872769566) (lf 8523341871) (lf 8523341871)) (node (lf 70925010329681) (lf 103362683920444) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926620958785) (lf 7305757417884556427296) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13356032135) (lf 3195197) (lf 8191246184813662093372) (lf 13356032135)) (node (lf 7315365933) (lf 1117015865977405536) (lf 7315365933) (lf 7315365933)) (node (lf 13490495625) (lf 8486529196882861523002) (lf 13490495625) (lf 13490495625)) (node (lf 7449960547) (lf 6936696422425988169736) (lf 7449960547) (lf 7449960547))) (node (node (lf 116560313385106) (lf 3260781) (lf 8781713149551467921500) (lf 116560313385106)) (node (lf 8855301943827497320616) (lf 1008916277358231624) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 52232641470535) (lf 1071931485487259656) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007267) (lf 6936696425724523053070) (lf 2007267) (lf 2007267))) (node (node (lf 10478164998020239958042) (lf 131954482806808) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 138001394393243) (lf 864790088797028380) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725987057749) (lf 846773490995847216) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889607277) (lf 7231916395095520575514) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 123705863905425) (lf 1026927929101942830) (lf 123705863905425) (lf 123705863905425)) (node (lf 35738221944865) (lf 7084387486198430908456) (lf 35738221944865) (lf 35738221944865)) (node (lf 15504023779) (lf 1071964475467087940) (lf 15504023779) (lf 15504023779)) (node (lf 3227913) (lf 8191246169420499304480) (lf 3227913) (lf 3227913)))) (node (node (node (lf 900803498022609030) (lf 3211591) (lf 1071960073998024764) (lf 900803498022609030)) (node (lf 61026049777679) (lf 1144050657881211000) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832738501) (lf 8412724209487914467392) (lf 14832738501) (lf 14832738501)) (node (lf 1639378441399517228) (lf 8781442887394336833544) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 14429708439) (lf 3408249) (lf 14429708439) (lf 14429708439)) (node (lf 16443220149) (lf 138554572406908) (lf 16443220149) (lf 16443220149)) (node (lf 14430150809) (lf 135799216144398) (lf 14430150809) (lf 14430150809)) (node (lf 8389566565) (lf 8781442890692871716878) (lf 8389566565) (lf 8389566565))) (node (node (lf 52231030431759) (lf 126456924258332) (lf 52231030431759) (lf 52231030431759)) (node (lf 68723839311917) (lf 1135012667535654940) (lf 68723839311917) (lf 68723839311917)) (node (lf 1135028616763703500) (lf 999895882286219312) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 139104664527037) (lf 882790194729222170) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6778363945) (lf 878307492936286266) (lf 6778363945) (lf 6778363945)) (node (lf 7121298999747529801888) (lf 7084387488397454164012) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 130307497681093) (lf 135804450734160) (lf 130307497681093) (lf 130307497681093)) (node (lf 3162395) (lf 8781713116566119088160) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548899) (lf 3309861) (lf 8191246178216592326704) (lf 548899)) (node (lf 3288670247) (lf 963880284506996808) (lf 3288670247) (lf 3288670247)) (node (lf 8412670172896167502018) (lf 8264979113515059462196) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9076870067985174806694) (lf 1071986461069115443) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 783713206245908614) (lf 3490135) (lf 1062957272789778500) (lf 783713206245908614)) (node (lf 8781505959783715618958) (lf 810740301567524904) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5704933395) (lf 1135039062794535012) (lf 5704933395) (lf 5704933395)) (node (lf 1648386740300070958) (lf 8707754990291166740488) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 1253513) (lf 94567664214060) (lf 1253513) (lf 1253513)) (node (lf 4362543157) (lf 9372080980121890029592) (lf 4362543157) (lf 4362543157)) (node (lf 1117015867253129368) (lf 98416626106394) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2040055) (lf 8707754993589701623822) (lf 2040055) (lf 2040055))) (node (node (lf 8191075032088930599054) (lf 878304193193394216) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9298023808194401697964) (lf 7895981169550786134046) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 140202699579599) (lf 999902477677985843) (lf 140202699579599) (lf 140202699579599)) (node (lf 1148555360443547838) (lf 1062934183045595162) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4764803079) (lf 3522869) (lf 8781713125362212110384) (lf 4764803079)) (node (lf 12550774947) (lf 1144030866671910996) (lf 12550774947) (lf 12550774947)) (node (lf 44535120453701) (lf 1144046258828066868) (lf 44535120453701) (lf 44535120453701)) (node (lf 16174882985) (lf 5903651732698609958920) (lf 16174882985) (lf 16174882985))) (node (node (lf 1812127763) (lf 3514795) (lf 1062970465587003472) (lf 1812127763)) (node (lf 132503030849681) (lf 1116991673299042356) (lf 132503030849681) (lf 132503030849681)) (node (lf 14295916741) (lf 891811141637423112) (lf 14295916741) (lf 14295916741)) (node (lf 16175177905) (lf 1062924287440945160) (lf 16175177905) (lf 16175177905))) (node (node (lf 102815008776339) (lf 138551552508028) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711688377) (lf 1116985074618007580) (lf 16711688377) (lf 16711688377)) (node (lf 14832853147) (lf 98417028759584) (lf 14832853147) (lf 14832853147)) (node (lf 8523833403) (lf 1071934785230585870) (lf 8523833403) (lf 8523833403))) (node (node (lf 10625612834976808796184) (lf 1026927928967725100) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 17114341567) (lf 8265006123018195828766) (lf 17114341567) (lf 17114341567)) (node (lf 53332555735073) (lf 891820486345408580) (lf 53332555735073) (lf 53332555735073)) (node (lf 14167680482238152835136) (lf 8707709967489032486944) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 9740061028098481635332) (lf 3375425) (lf 999902477678149692) (lf 9740061028098481635332)) (node (lf 1548461) (lf 131956697751652) (lf 1548461) (lf 1548461)) (node (lf 1486246157188874250) (lf 1144046259230720058) (lf 1486246157188874250) (lf 1486246157188874250)) (node (lf 15906726115) (lf 8117288043145546956808) (lf 15906726115) (lf 15906726115))) (node (node (lf 1677910035) (lf 3211631) (lf 1071978765695696990) (lf 1677910035)) (node (lf 434227) (lf 1117002668415320136) (lf 434227) (lf 434227)) (node (lf 12618104419007622332438) (lf 98415418540040) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023651) (lf 8117288046444081840142) (lf 2023651) (lf 2023651))) (node (node (lf 18144022454287) (lf 107212987154460) (lf 18144022454287) (lf 18144022454287)) (node (lf 1548349) (lf 131953475354652) (lf 1548349) (lf 1548349)) (node (lf 12839492374438441861204) (lf 882803945067020336) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70926889492573) (lf 8191147086930162090010) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1008894837821472912) (lf 1135014320159031342) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 70922862534705) (lf 8412616109902717845544) (lf 70922862534705) (lf 70922862534705)) (node (lf 8634112179769926238370) (lf 135802974240838) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3162383) (lf 990879885126402080) (lf 3162383) (lf 3162383)))) (node (node (node (lf 122891) (lf 3244363) (lf 8707755023276515573828) (lf 122891)) (node (lf 11879702695) (lf 92368640737308) (lf 11879702695) (lf 11879702695)) (node (lf 1810637) (lf 9371972915721065496640) (lf 1810637) (lf 1810637)) (node (lf 132507057823917) (lf 846751502105542664) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 18143619768329) (lf 3506553) (lf 18143619768329) (lf 18143619768329)) (node (lf 319511) (lf 837753097467166744) (lf 319511) (lf 319511)) (node (lf 14430052505) (lf 1062947927880466446) (lf 14430052505) (lf 14430052505)) (node (lf 7852564533) (lf 846754800640425998) (lf 7852564533) (lf 7852564533))) (node (node (lf 88521357615247) (lf 138551552344092) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570810909) (lf 1144024264971190300) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825498701915) (lf 1112518862144634928) (lf 69825498701915) (lf 69825498701915)) (node (lf 1139548161054572732) (lf 8781532969282489057306) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10773348927599370633250) (lf 1026927929907249210) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 869299194036617376) (lf 7379562415175108132908) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 134706081079493) (lf 129750358917200) (lf 134706081079493) (lf 134706081079493)) (node (lf 3293467) (lf 7305757426680649449520) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1597575) (lf 3522857) (lf 990888681219424304) (lf 1597575)) (node (lf 3825541129) (lf 131954817695755) (lf 3825541129) (lf 3825541129)) (node (lf 1630279) (lf 7379562419573154644020) (lf 1630279) (lf 1630279)) (node (lf 15504023721) (lf 5682236760618164142088) (lf 15504023721) (lf 15504023721))) (node (node (lf 927837191354310790) (lf 3195229) (lf 1062958370958999622) (lf 927837191354310790)) (node (lf 35737416622121) (lf 810742500590780460) (lf 35737416622121) (lf 35737416622121)) (node (lf 8043744303020015894674) (lf 693629117391912968) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203907735759) (lf 999873890375827464) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12416458905) (lf 107214867136570) (lf 12416458905) (lf 12416458905)) (node (lf 4362543145) (lf 864777994168942620) (lf 4362543145) (lf 4362543145)) (node (lf 6241869907) (lf 1071941381091909658) (lf 6241869907) (lf 6241869907)) (node (lf 2039929) (lf 1062927584633421838) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140077751713934) (lf 963877533915988008) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592315) (lf 6862999530218191224862) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918371161194654) (lf 1062952873400696883) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023841377) (lf 7305703374689027883040) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 9597689991) (lf 3473719) (lf 882808886426894396) (lf 9597689991)) (node (lf 128654538801314) (lf 1117010368419266646) (lf 128654538801314) (lf 128654538801314)) (node (lf 13490512069) (lf 8486367067296275890234) (lf 13490512069) (lf 13490512069)) (node (lf 1080990369708572840) (lf 7305604282303086018568) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 1269907) (lf 3424615) (lf 1071978764487606352) (lf 1269907)) (node (lf 106114751766673) (lf 900822189719748666) (lf 106114751766673) (lf 106114751766673)) (node (lf 16443416773) (lf 990866690986631176) (lf 16443416773) (lf 16443416773)) (node (lf 958563) (lf 6936669404126758780942) (lf 958563) (lf 958563))) (node (node (lf 119859250970779) (lf 878296495538143256) (lf 119859250970779) (lf 119859250970779)) (node (lf 34638710399003) (lf 954857684640038940) (lf 34638710399003) (lf 34638710399003)) (node (lf 14698569883) (lf 999887084515123232) (lf 14698569883) (lf 14698569883)) (node (lf 16980599003) (lf 7305631313796454940698) (lf 16980599003) (lf 16980599003))) (node (node (lf 10625756967207516209176) (lf 1116999921515298860) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12819226783) (lf 8265105202209998159902) (lf 12819226783) (lf 12819226783)) (node (lf 15101321437) (lf 990899682174271556) (lf 15101321437) (lf 15101321437)) (node (lf 3227907) (lf 882793493264105504) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9740205152083657170948) (lf 3547567) (lf 8191345264005464424508) (lf 9740205152083657170948)) (node (lf 130304812916909) (lf 131956831969382) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925325) (lf 8265042170506912530496) (lf 1925325) (lf 1925325)) (node (lf 16846282987) (lf 720650715760164872) (lf 16846282987) (lf 16846282987))) (node (node (lf 5838659603) (lf 3482023) (lf 5838659603) (lf 5838659603)) (node (lf 1482931) (lf 131955757809750) (lf 1482931) (lf 1482931)) (node (lf 14967038151) (lf 846775145766289422) (lf 14967038151) (lf 14967038151)) (node (lf 1859763) (lf 720654014295048206) (lf 1859763) (lf 1859763))) (node (node (lf 34636831121423) (lf 107214866432028) (lf 34636831121423) (lf 34636831121423)) (node (lf 33539064504365) (lf 1135009369000722460) (lf 33539064504365) (lf 33539064504365)) (node (lf 12839492372788973043740) (lf 891809491229130800) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 68726792364093) (lf 7231970438291049119770) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1008911880453030032) (lf 954870335466537012) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 96718788228421268288241696) (lf 1080987067146305576) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6778806341) (lf 1062958370958917683) (lf 6778806341) (lf 6778806341)) (node (lf 3293455) (lf 87969520812064) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1671312) (lf 3178833) (lf 999906875724660804) (lf 1671312)) (node (lf 97318524477583) (lf 125353990062108) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893165199) (lf 1080981571735568456) (lf 13893165199) (lf 13893165199)) (node (lf 9298240007368016167116) (lf 8781496930589865377800) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1261038683667218440) (lf 3375485) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1515687) (lf 8264852997332330070040) (lf 1515687) (lf 1515687)) (node (lf 15101239449) (lf 98415821193230) (lf 15101239449) (lf 15101239449)) (node (lf 16712114389) (lf 8781496933888400261134) (lf 16712114389) (lf 16712114389))) (node (node (lf 122606352326807) (lf 954870333990141982) (lf 122606352326807) (lf 122606352326807)) (node (lf 95509714816837451367415836) (lf 1144031961552699420) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 69825498701855) (lf 96765614153776) (lf 69825498701855) (lf 69825498701855)) (node (lf 2089087) (lf 8191246166121964421146) (lf 2089087) (lf 2089087))) (node (node (lf 10773348927599370633220) (lf 1144021520219095098) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 680003) (lf 1080973873275011116) (lf 680003) (lf 680003)) (node (lf 13208400242012121219142) (lf 130849870561360) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359007) (lf 8707709976285125509168) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p40564 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x173c30b52898df61dd293fc53d031a49fa943c3d90eae2b2a942c40708d94a0e12290e585c24392940ca0714261e8c50748a39146236c433527f827a006c04c527d8e8a1e5a93dc75f0cdd0a361468312a4f300fc036435585c20eec1aa52778522438a93ac18d226149ce41282a8a4e316e42ae526f85c20d52936c2910cc208fa935c5b918e549a63ac875f1e55499e3ac875f1fcd499617380cea4c70f3c15252618cca1b8a92fc5a7246149763308240905b2154416525b8eb2431a902c5bf240949663ab905c91c7238c36452578eb6431292ac0bf01a148ce14886612465482e1e88fde900722dc40148cb919623f490552538806113c8ca5251a48e1b8a927c5d90cd9493646d87d0a49748244405249831a479202fc8cb11fa220202ec05f000201723e7c7cf11d6209a449c8f31125491e204866308d9491633286630dc5490e01f80a1013549061489206a47f0284894523d807e0284038523b9112203642a880ca47311b491bc65f0cba1b8a91ac3cf037548ce122801d013d48c608981d6a45f0cf4122522d86560fba8aec403089a106a445d15d111548ae07a80cca45314f409f522783ca0912912c33d04811e463c885a08d9f1b3c36c877aa447102437152218a6247ea90bd21700fd487e3f788c8909f23f4427521d8b56157290dc2e703fd486619983f0a42f117409e5215803a479a909c4a10abd484629e814290a3236c428520f81ea0162906c8db1015482e41282a4a41323f444f52078cc21aaa902c4bd0ad1480e3308245004a11b2900c0a323ff0a4404e48bf917e23cc48451fda23a15728fdc66108d947e62e084770a6216842b4856d0f1e47de3828774a3eb00fc0508098a3e7052c2ae51f181c6449a8f7c0bf0ef947b601f80a7013147ae25e80cca3d30cf48f3c6610489479605f91e38a7a04f28f0c47723bf028c03f51dd9056221a8edc45d08b2476638e87190b35475e22f828903c608fa8eac45b08b2111c89650f788b6116487b51d38016016a8e8c28701351fd646d87f4a39f130406651cd8982472e05f80cca39319bc8e3c8d11149471622d91c385ca0b8c01351c1843a07d287bc44521ed46fe3a6866ea37b0a4404d482b916220aa8ddc479010946e68db8227062546de116811500e546562379194a22f11d488b51b582fa060418950db840a436a8d9c5b70921234645888d08b4711cc042459f8b46118c2cf51b188ca11ac2ce51af8d3e1a6423651558e320ef48aa47978e321e5a3ebc7d711f61f2a8d6c30105fa067a43ec87d08ad46ae4318880a3530edc1f851a791d61f3a8d2c7d9234723f446551a18c6a145a1a1c2d9024e0d0a8cfc2d90685467618082fd0329466e294816b025d466618583f6a32f1f64431c8fd10c5465625c8418861f0c3c0ca5193915223ec43f51918e26436a42ec85d10be24128c7c11700dd20ce4798832908b241c4225159a2b20baa418c11301991f0e3e1883105d546362f586e2a317038c24984d6a2d745ac175515fa2be0baa8c4c11d00dd461e16c83a9024e1c3c19480d9106d461626f859ca30712b43715181876a0fda8bfc113019545f61e086a8a2db1c0c8b6517186660edc16383f0a24f1c3c37590eb0e46223e8b8888e906f05c417c912710011f1e3e3883685d70b5c175517b8e321cec3c95179894e45de47791759202222a8b9c8df01fd20e617c8723107245c648388ec903b0c9c387881ca2df19e43bc485b90b623c647988f091bf1f1447b481d84461c8c40e88df11e945b633a8774a2d7455c4775169878606520cdc4bd01a1065e0cb830b0335459e47e8806a2cb1b643b95163876e0fda3f4c8f30fd1458644a88c191be23028afd15901f9457648087e691c31f9407e47c98f922384364515ba2761f928acc7e722af240441851558e8e1e5a8a9c7c910720be245dc9071175454607e90fb85f243ec3f2514f8dba0c4a8a6c60d0625215e42b83daa297114408e80728fd710dc65b47c58f8a1faa8a4c2e10e321d1c37142f185be0bc28a3c11700e545161d391438e620d0616c8340a2831144038513f88a201ca89ec4211d0544ee483888ea2731cec3ca477d8a6e04f23bcc77d0d9a1de289bcb2d17960d845e751358e0a1dea1fcc2f921f6215a1fac3f905fa0fd2263c4c70ad144ce0bd9131817e04f2897c3b70f2d44b626f842ca2572334432c8eb10c9136638a84d8a25311dc03f427584ea0be4410912791e620f2217c405085d44962398080a24711ac2cd51218132026c038806f01de0efc19c90e6a23f09f4354511d91b6228a88dc3fb0bca104288cc3fb0bca00b420851178cb611b288ac65508d9444e12d8680a223043c065481790d20d26458881682f30d240bc813aa21f00f4886c26d0115442e29e846ca21300b410e8439220f00dc02d408b80ee022a882c01d045601c2881c33b045d440619a83f6a1ff1354364889121fb2404471486d91f621b287dc907107143e6012801d21ef182c21750f5807a022a879c3c30e7643a2878c8fb0fad042e08583128fdf23ec3f750ef8fe223f43ec481391d6204a17ac2f305ea0f7a876c39f05b20d6c1a050eb89261352874c7190b261e5a873c71b04160c4a872c3bd0e8e0d52871c485013d4386239841aa1bf1c6435182298422185a112c229044a0c4a86ec7130e2a324286dc5c90c01) (ReplayFast.packedGroup 6 0x4c7e21a85d90835167e29180770b3d4c76132808a889b113420c531b83f2484e2ec86692426107298cc045004d4c5e3ab866ea62b137c21552cd847e09040f0833d0f7e1fcc099522f83c248ba964c00320b2415495c8e7707be415c8f08ef7006244a40578ff904964b3481f85e5043a4c4c044816b25914c4e01587d90fb6204443191a703fe104c02b82e7094203d406952cda0aa4ae473b800323c23bdc01883df20ae4c4c044816b25994c4e89480af1ff24ae473b91e11dee00c43ed91a70052087402d9311886a4a9a968d2d108214b369668f62a3f303343858875865e0bc21efc48123f1000e1ef8ef70146240482583fd20b2416c324807d260a091c81f88750006179495684391cee47d4986c45900fd4b6621c840e90eb416482d8649261a41541ef8ef70146240482583fd25b24c1481f8875107a2324987c5e50cd921d6291851d1ec621d482b52d987be3bdc05192d8a61b0f7c985d1e11ded4b7e057930287bf416c96f8ff926160f7c13680ab1cee4c043ef882b10bb087415143dfa616416c96f905910ba06841ef8f63017e485a1efd305207e0fec82d8ff904da01dc3248d891b1a148c420883d0fb22094464866f0eae0f7a985d05b25be4164984c24b1ff14c1e129807ca5bf4164324885d015e4b6403b9305207e0fec98392df11914c1e96d9058a60b11cc03f459f907a167a981c25322494b66123807c90bb41640d09055257239dc96c826d26021f643ef91a304961924337866d0dde2172980c03122194bfe305904aa5fb22c445e51858b8646122cfc8c925b5109e357859f0bf6133421348fd8a3a23f297dc51d10f94be623f804b04ca027a97bc5230261242e426890aa5eb07840fc52f38cde0fe622a855c87bf023404582a3054a00ec01c83a3063e0fe41ef52f1802607e2977c8dd0d254b8e3f7852325c604ba976c51d10814bae3f18908a5d31c3417852e78a3a20f2972c7ef0a4604cc971c01510794b86364884d06814b7e41e851b0a464b768988f6287db0f941f652dba4b219ba961c46f258549fe330924188fa182c354523380620222082c10502220c4a8eac0310115466e23f804b2379217646e882b054a0a8c34a83a5063e1e8439583df10ba1d8a8c5c47f0096027a8c3c00b026918363068212a25b455430586aea24305ac47190eb8016022286dc64904da1a52486c445085d241e305842e920311fc025809891fb0ff441e48eb88f623aa47dc33d11e7121491948eb8a624612474c03f2241239e0d191868f2312043c848e58e2a462a471c0792335235638990da918f11ec89646038e26180a302c7130c0917fe38985fe8c031c4c300440f87f6103a209c3fb082510461fd8410868b0b641a244d38e2a134a26ac71509a922e638a90ea8e431c3c39047238e1e1c8a26bc71509ad1e36388878c8f171c443c5442787fa109a09ac079026904ce03c8132826301e4098442587fa1092097c079025d023603b808c811f01dc047408980ee0222211c3fd084522de242924090eb120c93f485f808a4752426c85f1099207e42f881e8fdb217c3f6485591e621d23f1c8f30fc51f0642a87c09033215440c47f990aa1fe23f0c8550fc1210647e8840803323f400c481191fa204244bc8b7112d223645b888c8ffb22dc3fe48b19202238a05dc901017522a648088b8908f240442347ff920e1ffa44dc8b11219214e45888528f7f23ac3df487191d621c241ec8fb10791eee47d87ba90f723ec46a487991f622a2364c8e90d9121de47386c890eb23943644653918e194a297c89b0a5d115e43c845690e721dc22b484190ea115a41fc87b08ad20f6439845685f3210417c483b907e0be23f1c83d05f11ef641d82f881771f8c05d40198f7a00623e0c7c100311efe3df80188f771eec00c50f580ee43d289cc719227144be38c912e88671014219442b880a10aa3c9c7190f251e6e38c879a8f2b1c643ca449f880e127a20cc40308311e6638c879884531c6c11446178e36185a218c405086110b6202842c8baf10242eb44178806105a20ec4030839106e201841aa1f311f487c44e78e3a139a149c4850525437638790dca1c3100c87052d9a56a3fe246dc6950b16236646c88ad91b622b296bc021046e050296ac045021e4b4e223806ea5a3218c3e652cf8c121b8a966c5370b8a131a965c47d08d94a4e29a9292a32b101421f9194a59347bc7b144c788de131a963c47b230909fe13f831291bb22c446e52c58bda17d437152c3880612e420e52c18f021a5295fc403089646528e8c48523a10fb61f692b6a54302c422892a0a57b1d0412152bb80ee1f343ec8059011203d40a981d6a56f010495b52b9815644a295bc04306254ad60579128a567114473b52b18e9a176433952af88de2086057807e84e70be441e88f3104209ca956c411255744ac33647d590aa1f52954c46f00fd4a9e2019194a54b10ec24652a38b5e123a950c11d045601d294fc66104fa08fa94ec75f0ab943f617c86c921fa20ea149c0490526026a94dc32b01954a661f7832b252f0cd40655295865a032a949c5330dc54a4640281baa51f1144037524d845a0c4a421c2f910be210a3f8c8fd0fe1202e0df805d249a202a946d28d0292052c7a0528d9fae05147c2528b86660fba913c663244d459e0df889fa2ce227a2e7c6450c86)) (q (ReplayFast.packedGroup 6 0x127a9c9c4c90add4e4632a910aa71f00c402c535980063ec49ac808902a6055c96e538d8cc2442a9c5c3b9052d4e262d58556a70f11e49c34003800611e4042825b00054e1e12d8084a70b11e4057826101054e0e3078430a70311f423d905b20ae09b49bc47678ece1b8c32b860926ff07942eb537d899a128428a537b84ee08fa9bcc16b01194dde065870d01994dd61d983f0a3db060c24191eca6e7029c2428293236a47b29b8c03f237b12148de536f897a034a9b6c32d05e1195e32c86570dc54dae06592e901994da621282650bf61aa29b3c4a1081a486e90d80d2a6ab4d540fa5365a5261b8c32c846ca6c70a441225361908222aa9afc54106a605029aec1ef00b54d6e12a8680a67711c499d53598a6214dc82b934f1ec54d5e32a92caa6ab0b9c06953538a7e1b8a9a8c4750cfe1db4942c76725264a14371518388ea17c42f592930ada15a43b39182a69f05ac044534d81564d2e12d8080a69312148fa5347a0b6241e23e89068ca71cb442a8652a5b7196c12a92daa68b469c8845343877a1d1c3cd518d8be246329a0c45908ca1a0299fc8c110754cf613282a2a67717cc20d53398132011c189533783ca090a25fc6550d621a02257c4af097e1b8a99ac48122a94cce2918132823714742ac410b8236042a998c423081e21b4430532d83de1042993c3b924dd4c2e260844ca5b711c435b85f30d012f5e21a931482571de45534003a0b2000c0958ef702ee028c982903f25b6191c324905b264a12141488ff92486026c73b801d00960914825835521ca10e436686d9116e1abc2f2821d0bf218943118bd6a5b74c2c82a905902563bdc0519305207e0fec001818320ae05dc7b1852900f220fc468807d048e4b6a985c12b261548063a483548257000c0a99059025602bc05581c11ff239dc91987d91022218c900903f0ff700ac2f2824b043a1fea990c0e901da009a900c00302a604ac0558e77015e3fe491987db234e00c4239821d00524c9a095c0030256480482c8153260a40fc87b8e7700fa091c01685e5264221a49968349001a00bc01e81f9209608542248070a65b000c0a9932b90c24b268788088a1ef4c1481f83fb20b201dc018802b00fa094c7fc9233043a17943ec87db10c621048d3864900ae416c07a90f700fd4abe3fa87dd01114806291851d1ec605ec82b412b8006054c82c9055257239dc018812b207e00ac2f29129015e07040448ff90fb2092c10e881110c61fee0ff841305ce1284069414d8fb20222095d2b91cee00c423b800302a64abc7fc80890fb6469c014821d00b610d425c84188007000c0a684590256480477b412b829a117409590592592000c9928ff922623d8c3fd824700f600b42f2932b21e24cc473b9333265a104a999c10f0942033400d928ea6631794018808902d6415c265905d0f9a468c994532b91924caa3fdc14d00064c947fc845f08b204ac82c807d015639dc3fd88630bca044c87b532f842a0a8a87bc02b082610442508439019a412c00d90f68ff700c43e687d9011609943fd8240a65b21a4468932ba0ba4ca63ab86728ff7132c3fd5325815e4c1a990c4130822128421a810f019a256600d806e829b000c0a689591cee4c4e055807ea5ff0f140ec521384a64a7a4acc031025600ac82c800300fe021405782471ff2179410e89591ec64c4c044816b20ae132c3e6881110c607fc20982e7094244b608980d292b30874123802b0cc244c405f84630a7a04ec11987fb0f9a204443181ff08260b9c25092548ff74424896904a8c27455435744cb89020874015910900b6412c21a84df093b182c215412b800604ac0a6cef7090a4802095d03f08e641640959305010a02bc05582471ff239dc014821d029a005c22983fd209608dc0fc84159026233433642378bb21104870414da60a02bc7fc80ab1cee11cc0428247006208740148003080619840d08d8b1b1236346c7849d1ec6442c82b814d226202fc99287fb0a7e150409d805b046e0d443e687cb102243c4045808904d2099c0b687e3062a132c20a93228997107426582f10dc6032c2eb8613020910562ec84150b3f07fc1739254893b00a4330803100ee048c992805b0f9643c4436808b011209940b590570902127409290e5264207848f3449d8d5e17ec21292fe825740fc23984030006362c6c79305015e02ac7fc8e770cc20874095895907fa412c23e860b088211b420d84190c5a17d42f6849d0d4a1d14371412b80064b2481f840308e641649828085048e02bc7fc80ab1cee00c4330859f043a00a403b812b1ec602fc994932b0f9a2044904921303fe0b9c8bf532b8052015c07a91cea65300a4420887d0f9a206402b805b01ea10d4065841b05ce17640ff531b8836106425787090bda1b8a885c4812215167e28d851d08da120482b412ba60a02bc7fc80ab1cee11cc82c92c9010a091c018821d0006167c0958265245f022c595c7df10560a8a095c0310052148c99481230cc201dc2018d8b1b1e48bc05a801326361f343ec805700b6022407a843502d604ac06580cd0836415c38582f1096e1204196932b08da1d24595531b9022482498d532b80ae016c07a84350196106c38582f10dc60bf49379226a45f4c849178132a6531fcc8d3932780b64c9621a932389821062990c0290f761f2c407805b03f2) (q (ReplayFast.packedGroup 6 0x4a4481f802b28ab179410e9453882221a443583490faa07e4a28c00d00b55126a24944fa70e4162a24d04b252240fca24944da7da3fe2a25c47720aa117407685230a3a3d8c93a9056a89303b4983c0a5260d511e2228907085a416c266864926c34d842c4528f822e4a3aa1ec24b287951162f9844b21c1510e22594418bb24382a1fc479269550f63248add27dd50ee40b81f884f7029413d5437874e09d213dc25304f550d60c8809884f709ec040809b08be501e00e823ea7db10e401591090bca4b429d9c53b280d17be29d85390bdd4a46239932295bb234441f429d8a7611b2076c29d0fb2218c0768add08f24164239903f25223d8c05f8117019a1284969c02d27654a4614e87d92412218c3f880ed1dee362456e8473207e0fec23c905908ee415403b8523025e02d40028117019a12842af84130cd22102265c01d00dd0a7656e845d00060a747b180bf226205041dd84cb2701496601e8088853b03b477b8d8915ba11dc82a80031f62048c2659057032e16b49cd937924b2002c056807b11c63fe458c87ef053a4a4292cc0031f62415c9cd802f007a412c42fc11725a5132e2658ef71b120222265cadd01da3bdc01e885f209503b656e8473207e117422c8ef7000639dc01893ed0fb21f6c4319209234e132c7b180bf226205041dd922d086a10e48259259033a03b49e7c4e30859496622e80bf028244c41dd818924b148b6015840f245a016292cc47920b211dc82a8d8b1b1e137ca0b8445009e0c4c08c8727019a145c2509258a1ef148428f802b0872108c02c80db2869132e9f687dd241a1f6c8d387d924121fc477b80031f6239dc6c48add08ee41542918131067a132c82b93e3279d132e23c84cb00f643da265c03108e640fc1fd8077108211e482c8473207e117c324905b048209f42658ff8a7db3bdc73b92331b13000c7d88157286e3d8a56ecef700063ec4991903f27fe36247b180bf27da4154a1b94390fb21f74904920d15ba415c2d6811b037248b6250922a95bb36247b194390fb2482403f80ad010a02fc0018fb10a7a44c40c7943b08aa191c56e905b2216045c49d80cd019612842ac81b5245a2582a1dc8632346091c1fd80771082096c82c802d0bca19c42a58412a87350dc03f80ad1ff202fc6c58d8f011a0224136802f007a416c825847d0cc24d7c202802708da079429f86e3022e4ddaa1bc0031f62054c0b091310a7a415a9f6d3ff1dee4c8c81f8d891ec602fc00185370efa05041dd9205270306746c6c30101ca4daa6c4c05307f601dc0018fb102ae362482b85291b1a41542d693810fb21f743f88841241a238c09881b9037602dc39c839f064203fc3f2884506814e060018fb102ae362482b8d8d20aa16b4294939b005e002c01e852d20961fc4455844727e616247fc84cd270210b26c6cd8920ae36343ec87f111c602d49cb4d8da25202b47fc80031f62362482b939b26f200bc01e826d20964fb482d4d8980063ec40ab83fb00ee36246c6920520aa148ca12904b007a50dc250808927721f6400280b90fe2218c9048841082604c42ac855f0e72172c2dc86690dde4f4e3e493d2a86f00f4902905500063ec49dc80b509b550d620784110846109425285c921fd50ce2288074a863104c25093d6a85f128406653ff80064ffa902c531240947e605f91f924a94c8e2259322a7f713049fd542da3ea0efc92141938906064c8fa523988fa48e2a15c26d011950a696b8026a84f111c4745423a846103a474c47f008a10bc474842ca84b01142028447118d508e451811a8cbb19742df941ca8431d5c2dc8560a4b3169c92c8560a83f0c743904add8c922b722e9c5d3086550762b685690e0a1cf4371541b888a241aa0cc04b282f101422288c6877b1d1c1de8794a82b054c9195413a466054c9d7c143275e1692a08c3bb02814ffe03f8ae3a7fe021256ec25b20b12b3e5678add08422b8aa07c483031a47d2a06c665095d4e9e0b085ad274d17be2f785f70dc5502e08d939b28131f8445354078cca11b2a02c1530119500e349940191ba1f7a9ffc25301654ff60ab9232a7f710fc20c53f988e64fde1298084a7eb11cc9f9c0ad27e3094c040414d80f20ff401e8157003205329f7c5e527914fb62248906a67b085499e53a18626045493c524d844e49320c5c12127410436228803f00de01c4090810d044e0a34189818b012d4fae2fd8690a7d3441411f51178a62445a13fc09904fe026a9f3c40d14110a36144828c84ff0efc13f53e58c9221f29f1c4a1023716b408d53e182a616929efc0bf02814f7623f9116a7b716b49ecc51d0b114f5e05a801301a24f5617381fca43703d402a921aa7a723fc3b053d181ea06e29e7c0031f6216b40ad852d279b06e49e5c0b524554f26324866c909b2134364452d82b614a4097452b8a5614b49e3c4a7278b223443b53c38cae11b29e0c49309aa129c8ba8890a77f11c498553bd9086226426a88b90a3e15629ddd0eb025d4ee62918157255e04ba9dbc115256d4ed60f18312a767179420953b1a2a6206c11153af86a20d4c3ca53ad8d56186435753ab8232042418953a981f2210c44c5357880a4d5a9d3d39b274b06e49d1d20d0fb94e860838312a73f013c189539d82a602229cdc16101114e6605f9397897a136e08b80cc893f136c24f5395896a) (ReplayFast.packedGroup 6 0x4012a6bc02b25a2535621e802b00b1534e12b8002a9a30b7c17280d0a99f518464c54cd90fe1232a65c87f091d5326785908f1eea44863f790f12241531e440848ca98b204c3f954c3902e07fa075c0eb004d53061df83bb23cd52fe25d9292a97b41fc0b58f04a97746ac246541f8dda507aa5cc7c7120952de2358463296b1c6c38c86a4a96700c402d54b188ba021264bc2a51056139258dcb2516360d8c58e4c51854a4c2c87a4c31992e31441b18c30a95f43bc47154ada56e01ca214c4e708521462a55c649107952a60a984cd0b19529e0a9859ca94b012c46354a3815601ba2b8c03d084915ae2b5845d0ae1082603780710412062aa50c7810b15527e12e8082a93b00f421148e9888623a2a4dc25b2933196c12154979146157aa4ac7f9114d524e21b91b2822b0454a48c2ed0195523e22f845d069605040108242a91b19a42ae4169806e108a0b2c02b07f6148c03c888110fe220c431884121e2469c207864b0c9a022402c805b094a128c458816502d20c9410187bca91746ac2075489803614dc236814104720212a43d30d2485521605f834b0281520e2429242a903015440e46c181b60c6c07e87e50fce44ec8ab84d50d820baa106c02723860834189473f81b206ac080473d8e7a1cfc236547f887e4ceaa3ec3af0f150a5614a8181013951ee2248045120d51e621b848aa8ef100c237846ca8eb11dc2b454738e761dcaa38c6ed0e4551be1d8926ea8db012c23f809aa8d70f043509138a8d31c1c3a0926f05fa0bc2a33c69b0f310f7637587a507b9519606c80fca8c712248c98586a8c3123481f808aa8bf1954341545d8e761e5a90ec51d243921f603b816b0a5221f404454578a62120423654558b521222a27cbd725491e6e1e1879aa89b16d4244544b8c8e1d3434154498ad215c428d874d288f20f4464866ea87311948d8859b07861e52a0ad1a7245943de01b851d21ed5046a08913090b714dc2b443dd8e42216c1ee53ff9cee122a9b1c53702814d1e96487caa56744742ab511b8e2e18f282dc5f3097d4166241818301314156964887ea07f1f844444fb1907a21fa7b1c87f21e248ca77bc1570111206640c88d29cef1f544444d8f8032362e05d87bc97af21c444144e5910e123213dc523108103b644184888007363c6c580031f6203b413d8e7717ae10140228ef708b2117423b9055028e3d8c89880bf26be009c0a081e303ca08ec1a89243256610b40778313033a04542728ff9a6ee1b8a77bc27b1cee2f5c02280ed00063ec403f8085015a0284123825b1ff23bdc82c911b086a4c8c81f890720b609b49f788c911a643c4416808d034a0a92985d0f11045446e13d8e77010a096c82c824717ae01149599323207e00b488d886911a24fbc9a352b384f64aca91cc1610119412e20292389b1311ec2174bd784f639dc07680031f62412c9858ef71b124a4481f811717ae11dc23c905520b2051c7b180bf019a1284969886121e249625ebc27b1cee412c9858bd7252240fc08b8ef7005a362421a803d010a091c12d808920b21f64408886325a612849b380cd042a4d6600d8072a65714f40ce530b84f639dc07680031f6200fc050807f00fa116c22e847720aa051c7b192f5817e50a25ebc0ed00063ec477b803d1b122f5c82a81471ec64a4481f802d25ea11e482c932b22354bd6016827b1cee0214a1c825b0fb24164431911aa55b11cc9854bd79dee00f423b808504b64d6482c87d910c64afc88c903e84f703b40018fb11b16363c956845908b6117423b847320aa40fc0a38f63017e44c40a083bb04f610d421c904b26be2f5c0c3804b004e10b40f181e509ba0c4c371811926ed2f5e07680031f624ab423b9055028e3d8c05f935f08e640fc13d8439209610d422e913102820eec22c8d8b1b1e4bd4027804d0626067408c8bd7019a4ddc30484b10dc54bd6a0b842d09c6067213dc0ed00063ec4956847720aa051c7b180bf08e640fc015847920b2116c22c93630bca1044434834927fe3bdc13d804b1ff2009c125821d25e94ffe9568473207e00ac23c90590bca104443090f101da000c7d8847720aa11740a38f63282a44c29b1c0ed00063ec4956847720aa11740a38f632262054c23c905908e640fc22c904b0bca465c77b827b28994c263ec92dd90c6103a956c0ed00063ec4991903f00564ab403f8085014a091c7fc92dd086a10e4825804b120e416c12d9059043a17949f788cd11a6469c409882d03f20aa400681af00ad4b76956807f014a3fe40428247264640fc015825b28aa4162956c05327fd21f63f0887ca32f00ac21c9233232e1042048c463012244c282bc70b05e125a6330936281db03b44b48e77007e028403f930500fa116423c903f048e490c82c83fb20ae01bc01685e50522416c32484352559415e4b481171ced25a6a2780ed289211fc0258405252240fc1fd80031f62515c22e8477289641549848435085a231c82b85ad25ba511c03c89691ec613a427a91caa5bb000c7d8815302b64b72a2dc11901994c26a24945728b603b4a24847f04f64c22a2dc44514f601ec59e5457a52240fc076944908fe012c015807f010a02941238ff928ae10d4217860b20b6179410e93ef119a469c409886503f24b4c00684a128b3486c02b52efa5de20faa2bc0ed00fe02947fc8085048e)))) (q (q (ReplayFast.packedGroup 6 0x31a673b805a98cf22042474c658a46055c0984c578b6a425a622c25d00f9310e06181750279310612b807c987f052c91a4c378096241a46dc0990136054c13288da986b11fc443887f11ba21e42c5858702a6133404f843304ca17ec34b4c2f8b52123a614c2d90752210a612c205182b17243014c0f87221de25fdc16117c92fce0af923297e30d2c120490992121e325f7c03d21e221b49b4808a97d7094c23c808097d30f3c1544bbb8a46051c097444d88e611325dcc14b0b5a147494e4baf80be19b25d0c02b087a103a5c3c03f01422e0e921942d04112e062e4864d25fa46425bfc86d21e200f4a4e8089099a529a5bec0370849228e20788a30aad2dee0518b7983062402179c405087e231a081c0e3117103ee08182f301f52db6a60819c96c7013c9c14b4f809a4e7a5a3c0d316631c0419882f0965b11cc20c4a778786050a255c8f90e450dce298847b0b350db6162921882cf059c383870522590ba601882bba7fe01620d9d03f091d069e01b843900b1059e2558a770e0e1db438287030ee2151406980f508ee15a429885372586538c0b38fb720ca3d9c2d9815b16f20214a7481a7037a319c637920d081a22142458002834f3edc8bb80ad1cfa2cb400141678e0e1c1438186cd0576059c0d381b3184253a4a378be906ca305a0d9c3d307a20db47d38c2f05862fa20d3c6cd0dca0da41b08373034e319c6378c3b081a48048aa8c5f176e31d427b94fb18d5069ea74946f17e1059e38386fb0d9a059c0d382e9184a06cc1e8836d186a3e9c1618bea85d353a4a378beb06ca306a0d3c36906c20dcc0d394e928de2fca0d3cc43240245545dc8c7b034e15fc7f441678e0e1c1438186cd0f5e1e8c17482d706c20dcc18e8b3107ea059c6348c77188a10349008c65177613dc0d38c6d0afa3fa20b3c70f28ba45548bd839d07820f0c6208c3d181e2ebc343869b034e30fc7f48f47040e46440b3933e96632cc45a3915518820b0c5f74b4798f20b0c5fd4b31a9ca51bc16583b718ad0ba617483f529ca0b2c1db8c3685d330a4a2e9155078630545d08127034e3d1a15dc7070df62de415d8b590f5e2d3c5988b5685771c1438186fb168e07c40f982e9057610d420687af16f653aa5a3cb890f5e2da45c38b3185960fd2174c2e90dca07c40f982bb0f5e2d1c27b8b30968f2d84a748b3c85772d1c59b94e905762db41e992ca96631ebc3d1872311de45d45988b6516c62deea748b3e96cb124c2534b3196622d945bf917116f92de638387050e061bec3728b8317022de45a8831d081a2dc427b8b7b092645e2a71d0451f8a423c7ba94f107a616cc0ad8b6716420ed4a7254e1910a122a255c7070e0a12ac06952cb87a23e9a8bbcfb707b23ffa5f3c40525952cb61ec81a51ffe029477e8567806248cc3eb94d48957159c53b87070eda1c1438187710df61b942a281cf022e538ca708be7208a0f4c2848b2d29e212aa596c3f5058a2cb2255cb4f16da2d8c18e947122ee12aaa78c14524aa3dd25f3c50917cd4f862e490fc98b71dfc9f04be78df61dc4381876d0e0e29dc2b3874d0e0a045c0e794e329c203d42d385450b7e13d462d83d3000639f45f3843d042a122c73b805c98b703d462d8ea1217a00aca7894f3100a202487891a72736016478f8439213e318e0258c62a9e706f40ad92551f1153c60178031006e3c7c631909e98b703d462d8e7d087a122c44191a729aa00bc01880371dfa4144631c47f0859316e07a86e518c653c424888871112226c40687b5037a06fca7983f518ba316ca7dc58529f3038c9e054f385960b0c60f837317ed53c621e84371d2e3abc247888711361ed43c08eb5093b11f424e4c638d9a1b94631843d086e3a5c75786450c76182c3c98eb50f0231e416283f498c7318c1fa94ef858a1912631cc5d18c6307c62d8493063a45e68bc947097cf0f641e98e7d1ffe191421e802b05861244440888310c6469c208805d03e207bc5f354eb96c22d8c2068b68a9cb0cd41f954e1839e3f14a708fdaa9c7142420b54e1839e396c28481cf01ea538444191a729aa00bc01880371db63f4423f84f5085953862d3848e965b0b2c3224a7f83de07c41c04a778eda53ac53b81171d6d29dea7894eb29c61dc43b687070e0a1c0c53f8a77218929fe01594ef212d29de2d380f514fe3cd453b85c51fe129de83681a129ca29dc052903907ea0f3c5a78b6903e22cb253fc03129c2469c44192c3212e29e621e848a94ef29fc53c81f114ed53c6a7587710eda1c1c382870329e253cc89454f7887a1232a70d4d500b2425c21a94e0a9e73adc07a94f31fe2028ca3a8f35218a14c429b803121aa3e5c0b592330fb6469c96194d5212d53ce07a94f320d953d62d890d4a9e7539423b92550ad203447cb8531016a4354296815b0fde20140dc85b1218953c608b94eaa9df11bc20e54ed82a6438aa75c7070e0a034aa74c2bf07e9538e383870501a61db4381811729c64b0c84b54e782d648caa72c14524aa3e5aa71ceb701ea53948d3888329c6123486254e5842a0174a71c43d218953862378416a9bf11dc04154dd8aca1c143b954db8b260f0c3cc4bf588ee02125f6c70f065203643f14be580624d1c02d419b85be0b940cd4be397c62fe45f6835917e92f8e5f18bef06c62f925f1c35d06d62f8aa6cd03d049a) (q (ReplayFast.packedGroup 6 0x41149f58f0b0142520c13282a3042a2f829f5c08d04ca19849f5550982a62b6484085b70a1e220490487f111122034a828f75054e3a2c9a48f0b02c2541e8f2908eaa0b0a9c7458523028e1564250950502a6055c9a48f0aaa0b051c9e6d3cd177553ee56c82a71d1653eca81cf0b2a030a44a4154fb848e2b6484082a71d16048480694fb04ca1984120833d049241145fa94fd17e242247e28f750a1e051c44087f118c953fea3d9076a9f7091c5fa94fb211153f6055807ca9f7420456c82a71d1651ec83b909729e743d42da81b2a9d70a8c18f82a498df09249314be188a231ba599c06f0c6e01b256cc1210d712b5e3b886e2904f0c4c146834704790f560258026854f048480682a71e1600c41ea8fc515b2208c413882b21e2469c4439233043a00a402b81ab15ad2b6656c909507aa3f145998f750242403410e8be104ca1984825904527d7095c5f8504b84922fa25f0c121054e3c2c1ea805301662ccc7ba803101162f84a7590451657523c0414ad982420a9c1ea805301663c2c806930104da1f7c4158be100f912b6980826d16550f561538f0b21024fac1ea908f054e3c2c8408031024237246e5843b20ee53cc56c8153011243c443f8c2f211211dc2e2856d0ad21c14256904b0d7153ae090900d049253aaa79c43b20ee10d484782a71e162ccc7ba803102424034231846b0a6e4224617887f21e24c04045909504ca43e430586138c26479a56cd081087641dc21a8b331eea048409e801b120e1ae21ead08116663dd40bd853d027a006c01183d5086a10ec463907687ab2ccc7ba817b24520f541a5904487ab2ccc7ba853d02f604f40118021054e3c2c0188121201a0d5ca7893010116425413283df0cc208fc9c69097211201ec1ea8ad8a9e343c4a664b33854e3c2c090900d16664c0484a9081246605ac84783d5043a00a4634907709be1272599cb33211243c443f908118ae123a599c121054e014c8948b33016548862029220966711dc042824716660a9c785803102424034a789301011242540a9816b07be423aa78cb33208a53ae3ef882b0242403410e82a907a2425a599cb33267e4222a52c25701054cfe23b8b7984ae0212599d097210216d41538f0b0062048480690810d72123c43f82570cc243c40458265047e0f5487c821d005231a483b4ad7891e4202287c5b7091d0a9e5bc8fc5054e17142874ad388d21aba454c3d9212d17a68228fc5028a4cfa287c12107aa17a42878b3320ed17a60518b791f89143e0148121201a08741ea9081006e10ec54e805b0c6a18b43e5862515ae2b444368ad30dd217240b485e9099a22a428b850f11de1c8c064831d15612de6153847700520484806821d21022de483b80370876016c8d38883092216c4902908e96f30f540908b33986e1ae2153c3d500520484806821d21122de47e290810b6e31a483b840508fe012c217842d099a5294443887f105621e446394eb211e14742c48153013e099415381a50c4a2ccaa75c47f009610b4266842f080a42042db8121201a231c27a908f0a3a16240a9809f04ca0a9c0d281a90c4a2bcaa52c405210230bc463908e98d300dc21d8c6896f342241ea80290242403410e80a316f2423c28e90810b5230bc43f888310f2469c63d9077006e10ec02d4c7b88fe012c480842d02a631de266858896f3028c806821d00a62de482c818320ee012463b843b210131de54e822f06720ccc0ea43d580520484806821d086a0f5484093eb1e1631dc63d908f225242242db8fc516f2416483b802f18d331a495253eb8242403498ac02922f308746354c77814645e47e243d5886a00a4090900d043a42042488883234e016c01b844520ed0f1e014821d092222044438883102220ac8d382a917d2016c1ea83c7001a00cc01a81f503f21ef437b87c297c304848068b17848e217215ec6610d5d048658b8c77086a420415e812120ee10ec74580a918dd048658b8c77086a0af46e48dcb08fe012c21684e317c202a403a812104fd2f86840840518ee10d458b804b118e423c23f842f0bf62f8435a9095212e1e042478c358096221c61a88dd08aa1a4258bcc7721020af478594a51d161ad45f08b16a30b11ec98a46958d2a022a58bc43b20ee2c5c2474be198ee42047459097087641dc20284351b92372c2d385b50b7616bc8448fc5211e14c4463847b09be013c215859d0c4206140828516962f425c84a8031086a37246e5888710fe237487880890116054c13294eb1f8a094c8c29417211e05ac3c08f7527d608fc1208bf10042078c8aa8351208a1df408290890ef21d6c5f08055162d4fae232864727d610ba8c2c153003a08fc232846b22623dd40b59185211d53ae0a984052736055c8478f75118e11ec9d7c4df0a7a006c9d754e3808a01c2a52cc77086a0af40569176a85b0d4411e539f899a10ca9c1c0f5037d4da622f8242a68f16d43ad944d2497492c2ae4c77a102094c03e80af091a31dc7e2533fa3de3dd2965c469004d3ec67d8848898ef0294785887f21e231da94ec4052949486601c815d011145e62dd9096a2ef045c03a512da68e016263dc5af212d31de0568e8b006248cc9cd815302ae31d684791e51ee931be01f807095b315141ab875b0ef22b6234ac7df11ba1a52636c8b30fc2022215ec2bd059201f2635c031091a) (ReplayFast.packedGroup 6 0x584202813f20d208e4885c47b08d941b643f90f11102218c2638e81000636248318477010a14dc3348f012a423eec12d906d0cc22f9c829803d22164124a91c437223136262638e810cd23c04a908fbb0b6e554c834848f110e21fc46e8d892a4655426c4d0f1098e3a049c3906d2ab2400c3348f012aaa41bc3248d88aab3094caabc0ad00f93626136910d221e1a4c01790530bf63622aaad0f10cc214f42638e810cd23c046d88dad28f6414c01e90f5011209940a9813f027a0d4400d80210046030c11f938d249a01ec03855538b6e058428795510a3a01dc440887f21e221e4044808d0b12162c017800f007a133497690530d1a10b423e906eaaa3131c7408435091621fc8788089007a111c8294669898e3a04050940f11b241a47dd8669248601fc23b84790006171c2d893070522547e35c8ae48cd3131c74080a12619131e3348fbb098e41b423c951e898f131c824954f8006553621e954ba9764462aa4c43d0916551e440954590c64462aa1c6ad0b1554fe01892baaa7711d42b448b5818e009a2dec8b50b7954e626f8445093954a6025941aa78f00c49cd52238a3a157247fc7c911fe1d8a642c407244519a682e866920c611dca9d866920c611dc263904914f222044318ba1094236bc7b58c852a7136be23b80bf0a6e4954066856f1b571c1c43a4c85898e412453c953f0cd222044318ba1087a00ac20886f510fe21e41fd8dab1b5e14a40ad88410b121cce2c585cb09261ccc9e34669834216dc33481471ed602fc3348545098e412421e8a791102220c43191a7174248b42508555006200dc06692551e02414c08c92490b8e11149f58c848cd3131c824843d00560fec6d58daf2a521294251848b110221fc441920910c621b48d384112a7e19a428e852321ee41a47b590532a83505c05f93d3805e48b2334c55d107a19a42e5872d27a554fe44191a71102218c2639049087a01e40048f6b2a6f02fc9165529887a2e84a8ec86501d9131e2398003098e10ec9fd9052898f4c1426395291f75131ea8e8f6b260a000ca9f9003014a3c0401895370f96469c87888832736122c8d990690b4e418c29e84c6aa6f4c14a9f9003014a3c04018951d1ed654dc0148058aa7f54747b595370006123444191a72a7b087402e553781ea4732a8ec4732a3a547c7dd551daa3a418ca9b887f21e24c14a22906d000636ac6d785b727fa3c04052900304960f1aa8ed53710fe43c4982800308e636ac6d7951d2a7a4ff478080a52006021412383c6aa3b3eec8f0951d1e0154f600184732a7716c4a9cd20520d154de2468002aa6b2ebc9525533805254c610e8c68aa5f2fbc3e5540d80960bca923c40308da491ca06511f8cc21ad488f51338a7a44caa96c471083954ae3bf86a4a217100c29b910b28ee41a4242939b1e0153862ac911d29c1547ea8f807eaa5354740518f00aa4f196c11f552588861062a91c15302ae47947b54f639ec646caa8fc0a32a3e3c02900c47710b504e609c9200a87750ec208551faa42547c740552180060684a8e843501564c14824843720a601148c4551f80060684a8e843d25224122a8ecfbb00064e1c836848d1102218c88c9049260a02ac0578e81262a400aa8dc5b10915546621c949c8bd305842d6851d0bd1242e26f85108f171764961473783865392356c3ab0e6e0d04485878a8d4f1ab423286a6aa2f02fc09d551589c21672a89c6f705d554462be8102aa1f15445b247218dd20c9c390550d81b603f2a7fc055044553ee37982eaa9930cac9f5c70705e14e4e398919ea6b30f043cc478d8e561e3290bcf0102d641a28d4d03f26f100e601c803b0fc5363687d80fe98db0e4c2b74be190ca21ca494c929004d2b6619b91a891b305dc90b807f0036116404c4209877e0822454c211052d197634b88d90b0d17a6636858886731f8445942a786720c4a0b3d359272d04869f58f0b17c22b641538e8b1b92372c95c84771f8a22a429b812102a605843be908f0046031432e910a824342045f08477054e3a2c454808500fe14dc95c8fc527d63c2ca7d8ad9024240346e48dcb1b1a41141e7950b04ca198496b824506a20d4ca6485e90902515c92384070dc6059c9c945e99f8a423c2d885e8a9934fac7858ad9054e3a2c40290f1011200f4a7f45e99f8a06ec0de85e901ea02fc9b583010339363699f8be091532f84454933f208922a645482a71d1642045f092b91f8a4fac7858f7502ae11dc56c8121201a0514330895728ae423ca6485b1100a48d2454c2a71d162f8495c8fc527d63c2c7ba815708ee53ec56c8121201a065c24085311152542c132866123f6480c0118025077608fc0ca82571b19542e0469505a6160a929f5cad9054e54047454be1a1122f847e2908129f60a9c74580ab27d63dd484b85b5091e221c43f882b21e25412a84c3d10eb61ed2a82c2a71d160484806811d08a22ccc03a802f007e085478582a9011205ac1e28153211e170c0ee53eba1122f847e282a71d164c4c22e93eb027a006c1538e8b0156047459953eb854e3a2c56c8be11f8a4fac785931308ba116c055807d2102054c0bd908f185e21fc878808d0112099401792d7004e04dc8f353eb82ee4d225f0d08129f62b641538e8b0242403428785b71102221c43f888924121fc441590f1101a54147ba9509187e))) (q (ReplayFast.packedGroup 6 0x1c2c1178bdcab1311dc29b90c70ade11b41ec874d0c8e0aa43379587a3462092423c8470f79561629492eeab0714dc09f53618a3a16b49b0558184ca1a4c1dd88d6aaaf01e4aab457788fe10d4025842f0bf630dc21e95790aee39bc72694171cd616c4a6b8c350f0239c22bbc43d08fe10d4025842f0bf630dc2bb8e5b1d6a505c75785b129ae30d4abfc7811d6d15de0259417186e012c23f842d085e2cec2fd85771cb236c44688887091e16ec75945778c920fecabe92d31b62128446488d110f6221c348848f185e169c2bb8e57295611dc03c885b1c6d55f6a6b83bb11012cee266847f0096397475885b129ae2204443887f234620ac43c957b08aa16242c3815302b6027c7248265049631bc1528e7f07b2069412b834b0d5a2ceaabdc5e5049619b2abcc47f2aef10d45c343bba34636c209bc3bb026e0662abac3d905512ebe5d794d6aae7052c2d68bb9113e48d25f3c47717cd55c6152869310f6208a3b8d4bf0ad21dc494954bf8ada52fc2b5556f8b720f4c0dd42d39caa3a7c2d98ea485070a0c04e83b505a550d60239434aadb3a6c2d78e94aad71c6c38e804b086555a6291851d1c89559e2d485b51d6555961f583eca4f3043c93c55639cbe16d472b535b8cb64d6aab0c43d086e394aaafc5930b32144a0c8c0470322138405e810901e555762d485b51fd94d9623a9364aab73a9c94e8e92a22f445ca8d55578a5220f2aaac5230a3a3e1a0fdc35702b614b4aa981bb0372004c05b833d0e620e7c1a083c506420e5c42482e70fd221543f180ff0bbe08640fd55538a52056c098555185be0b841cd50cd85ca0b840a0427f8b6216ec86641878132061c13f5521886e1232a87c77f0b1553c61a98c84a64f090c993823ea9af16c424754c9aa3a103aa4fc435118d52462dd848ea913120c0c1809ca67346d499c511b8e36446aa43c10724f146ae8d59454a87700b4a1d43dd86460f7298dc44b26354ee60a393b8a5cb01e497252e380f24b8aa38c6f92a1d51a623b9488a8cb10f4a6b53ef863651928fcd1f908393dae0148f6a98cb051c632537f8dd21c8a05dc2dd017531de12c8c768e6f0ed439b48d98146236297ac0af18894aae0509486a49f11dca4f5217871651a2902c31d28e10a562428294893f14e424f51c1a55610428dcc38f29911076239841c8cc7198c9bf4cfd86fe33f28c4d37921df43bc09a517da22e12325f3c53717cd445e8d58410a1cf1f6c045480f808a203a837c47b080a445a834c5370ad9418e29b84a10b8a15a282ec3d90549414e1d98296a093192434950038a3a16a43468c2f02f3464c2c54175808a111c8a38117017e4ddc06591b705e205e480184e302ea03ca801c045236e46e4873871d08613eee440850e9bcf16aca504dcd82325242463c405118d369e13e8bf09af30b7416c93329a3f45f43524ccf820a5242428c5c10ad1203e223914688a716d4247437f86fe168c042807d1b9a11dc6fd8e0f101e333c0558d4908a6051c0a58d1f291e369a407c3fb00ee0b7416d8031087a00ac24687c18f822222229c37f010a37ec2298d7908ee383c22e82d90b6e143c44088890fe220346328d1f2262523c0a98c3f1b4d114e6fd837f08a6168c03e8dcd015a00ac667445386fe114c018880e88a70dfc229880faaae333a229c37f00ee0b7416d80850b4601f423b8dcd015e383c1fd843d1a921eec43f91b2882b110c20d437f86fe094c6bc437f848e095c12d8da71c2e3eec6678453082a00b46e6847324a6383c227841909420dfc0a593131a910dfe3af82d905ae0dfc4298851114a233c2af84550ce1105612d8e17048e095c6d38fbb199e114c03b82dd05b20b6c16b841503fa203c40a87bb10a200bc01e8de7080a400c3af8e0f257235241e7837b028a347c29b92f4a007204c466867288a717642f28dcd08e6457220ac2db05ae0fec22983fd1b9a379c23984430836176420a81fc9f7701dc16e82db006200a410e8f6b101e0d2440987bb0fa623341fd845300b6373421a924f21c13dae16d82d723813c0601b94d49d0310ec5be4db184964fba6d6c251068e09e411e4c778cb62afe1a382409553062c0394167822e059a545c03f014e4622263c01b01990fb61f684c708a23a02334c21503f10fb682e8c77209219a47b584c71d0236c46d690531e022a2c0a98157242e3eec2e1811d03ba01d4037833307da4adc80183b3076e0ec45548adb157e09b4356505398ee131c740803f231d2a2e2638e8118ee41245458669010e41a48319052a0d30114a12806f023a065a831c03d29e2022263bc4c71d0202ac7dd800318ee16c42db906920c641b623b920498ef131c740800301423c043348f6b01563eec0ab80ad20064124245887f21e221e4044808d005e00f4136905320de509423e9069085a14a463b50498cd23dac2638e81000641b405680ab0142400c7dd8f012a424ab48245521898e3a0421b9053008a5094483955120d241bc13681b326f141b600184c71d024ab4824843720a6011494748f191e221226c4c025047d19a63348f01098e3a04a908fbb00063624831906d098e3a04246955320a610dc9299048aaa7123caa8c4c71d0216c4a129068a0db131c74080031b12418c23b807f015a400c04285370cd23c04a908fbb10fe43c4836906f04da443c046905302a6) (q (ReplayFast.packedGroup 6 0x2c9c720815b0a520b4c90dce9d0b5a2ee40a393292a864bda169c4bd05a52c9e6ff80031772561474e479b849a49ea2cfd2e1167615dc43587d510c221e4434834911a210d4202804b08fe10b421784cd186e182459390231d423f6c015821d282e42f42cf8f890f36056c29490b70b5a1622593c47f086a012c2178c370bf60fec90d90250c921794a0b90212aae2c9c7a9521b886a012c61b84050fde505c6d88fdd1d4642fc015821d0bca092c0fc800d0026078402b8027017e3e2c0ad8bbb217212f490d55619b623a8a8f4d1e902692cee2bb8865110610f421b92e116765584247950f8b763a6a662c5232b252cee970843d0aee2194441886911a210d4025847f085a30dc59d8e5b282e535c7574b3b80962cec726941729ae39aa59dc04b282e36c459d45778aee33148b28cbb08723754a37c4050096470a8b2c435007e02848c74cc5886a10f421b91651992329c6518cb7186e012ca0b8cd12afa33128b2c6df0da6102c01f91651bc202848e185f9288f17944955165807e205620291c28aef15dca3792e11bf620548b284391f9641b484d9591087208742f2824b214649ae1ec925b265145966fd88152b2239542f2824b249239048368e9d0a46051c8b28003079e1d7ca238e9d1caa3a943bc83f524d5511e2d3855d1d4a22944689328a2cb3a74205824b0bca095c5a1944716921c0c8b285f8a88f1d5c75252f18c92511a6fdd09f08723a8240ad591102a4bc421c8e551d3e390401692d30bca092c6fd84a11d46121414882d31d3a16b40a3950f00062ee43af9599914a565e4688672aa1f1984294815b04ae565c5a188ab2a1e4eb2169ce9f1caa056c5fa825700060514acb880705a648d2978cfcb1d2242747bd802b02b6087496985e504961284acc909b25e24ca48515599849617940ad8bf504ae000c0a29597100e48d42d990a2ab2f1fc440893d70a592056ac888150872395496985e5094202fc92a80cd065e31b474e8dff0006415c9f5814b0ebe2e2a636d25508ee14dc5fa8c6d1b5d20567e58e91213a00ac10e92d30bca092c25095972136495417381ff102a44745dc8dff0005565e23b85370ade1d3485183d92b2b496c3395593828e1562ac8ce670872404aac2c4bd1b5d18360f1860ca87b0feca1e557787b216cc0dd546f8aee0fec21e84372b0a55dcab08e97249238fca378e992b1e41b4749558f80f2148c287958da95621faa37ce3f1cca3a5c24182910cc24b4c2f2958d21c60274479801d003e08fc03d8257276639d4872946f028a0f3c9d68b68ab1b128474b824b0bca38fc0a9958b1d2616dc0a3958d1cea143c91d8c3eab1b198412b8b431682164c9d6558b8b7e562623b85310ad1561e28792e310fd55deac284832aed561621b843d0aee10d41fd92e12ac23a5c7328e950b62535c43f888910f22034ac28e3f00f2056c29495570b12162ca558647099a1dfc74c88b7090a0a443578e9b0c420f6496981bd094203d428a5585a9ae22048d1920925a6179412584a10ce61d346ff8e7517723a4c23b95798a6e15ba970c0a1251f00fc947483f805a17946d8881903f115de02585772af2505c23f8435009610bc304842d099a30dc20283fb107e408c6f990c31d423f6c6fb90bd005608742cf8f8900f2056c294879b216e16b40a393610b12193c32888ab116648243f8880d0ab24bdc61f81bb094612941cf92e08f373a841fd84771f12408c10e8fdb217a13343cd864708da516494984bb217a3e242948fdb02b6408cac48003028a0f3c154882510522f763f8920d025e4f2c0db479ba8b211dc294815b00f2555c22b8823115a0aa42c483cf0b4e000c3b8c4bd0ee1167e025843508fe42f47ed9023085e17ec2028dff00060f3c124879b216e14742d6814b24e648244088559094210342cf479ba0463f6c6ff8003079e42f486184770a6e431435c83f508da1e04323866517ba1e6c63c483f88fe10d4025842f0bf610b42668c3707f620fc7d09021204a19242f28b271ea601e40ad852908ae22b42c485b3204d2c9e6ff8003049e2c9aab8c8d10ce12c9e324866d119221ec3488781204d20fe23f8435009610bc61b883f217e3a7c7ec802b043a17941258db1119a234c8d38813105a07e4154800d079e015c00181af164d523e03c9584a7ab056c294858897bb027c1329570907f11fc21a804b085e183c30485fb085a30dc20284dd17ba20fc9ea5459848e2fd29eac64907f636c4464887b2aae1a443c08f8c9bf719241fd8e411b62555c464483f8c920fec6fd883f005637fc001824d27aa3f5c10e85e51b62232446692e7102600440fc53d5849a0f3c10e8db124b7561c15451c997721d7c8e44dff84ae523c042483f8c920fec74e802d25a617941258db10a3a128446688d1107e204c00893d524a937ee23b853708da1994a0e86e309d215bc383925497bb2f749694b2784ae2c9c30f8b4297bb128412585e51d4608740158fdd1bfe37ec2668bdd1f16056c294925b217216b40a384a3094a4bc4339874d0ebe162400188ab1166095c3f88811101a07ea978c8c9119a1fbc40992f11775496e12585e5043a00ac23b94592af619cc323846d2b12496c001558984ae52c2a2cc8cd234e204c0fc800d28b12f76250824b0bca3a8c10e9589217216b405f925526be033437184f5065e) (ReplayFast.packedGroup 6 0x427c88487cd0f9620f43f8886d0ca205a463d80df01c62eea63dc4a5094643fa5b8c89709a923ee9248f890a46051c0c8802b043a2dc4430886b0fde1f5402d800b177604cc0a988fa96e30874015840f094254a484f91090fa620ac5b8904b00052dc66fc8df50cc20a441e3c3c704ae090411f8119068e4ed25abd419213d2c9e0168b5710d223447508e672ac22d5c433911d10c221e43f78869069223447508e671caa1a1c5b88e9f0bca092c5938e4102b614a490d933f097a000c9eb81450a592dc65ab88691d42564c7334b57a2323a82578c0031593093447ac75f25e11ece2228c7a8f132b245788755876e1e6224fc4b1093d1d463ac86728bfb087402d4035a5c20b4caa5803487930994353421791064a920b1c14b16e100d601a8fa71cda058c80c804b079211fc0258d731aee220443f886310f22e842509417088a40c421685b1099a138c9ea8f5918da40ac9ec8153017e49548c580cd065e0a320b1c035042e3e9c73692a5206e00dc0158d751ae235dc440887f11064824431886d10f2469c5d0841102d22df4780805b094217642f385df01b6124c2fd85fd01ea03e410a8751206216c43d9902b21ee0f1c7ff814b0aba1d5445887bd02c61e242c547b398da40e47ac87810f0f056c294858a8ea3124c2508d751ae235cc6bb8573093e22e435c88910c7a22c439287290d1b198c37143c9aa36505c8184217806a3e9c73682172a52406210bc21714f216ec81c4217806e1a1c0158d751ae22204443887f1106218c44d886d234e2e84208816916fa3c0402d85e70bbe124c06d88d5040a03e445e88c3118a22ec81c91751162225c42188ed0b760f24253875109aa1e1c39187b2806b552c01a82170d1a1232479c21d005631a2346c883234e44247e8847f0056087402d8009005e003402e80f51102218c5d084a1110e20ac408887f1a8e0fec4798fe32836505c2228fef1fd210b42d4851d25ce1334a31868d078e0a8c1248fb691e703d4250821d0056332a24fc0c1093d00d610b80350aee552c01595311bc900d610b88f52a9600d21e3d4d1104d00d6246802b1102221c43f8883111220ac43c91a7101a0f1c10e805d00b6002401a80f701f203d401588630822177c10e8ba10dea412ca0c847f0096107c20284a107f6378c2d891c3104e23cc6cf8da320c22d5c22284a30a3a4bb4328842d0d92133442181630b11378e864906504ae37fc22280851f22034c8eb814705da08bc597482784ae021406980cd23ae0bb401080bd104d377e6148898878f22044318ba10942220c8d38887105654f488480f5214e16dcacd8de11bc6377c10e904b078e4144123808501a6033422f82ed00420a3411f50e397ea49d412391be91eb552c10b90e320da23d453c50e380562204441881110c6469c5d084a11b1b087402e805b01ea0034665cbf5048e4d52663c45f047d2d5e83590d3219e0f3c2d8927b02963e5405f922b037d29fe0a281be91eb16eca7a48f3a836414210bc2172a96396a295c0792b550dee2d48e58842f552c1fd8cc7199600b41bd8eb5091a2204443888910c620ac4068411081e177c2f3852b1d5216dc25188f31cfa0f3c0a5904b18de30fc0df821b042e09ac06c8d8c91e73ad42db92091996331c1ab8dff04ae391c04280790a46051c8eb88f50ca222c442a87e71206570c0f781f30d722cd45ab832d045d14ae016848d1102218c20784110bce177c43f887907f612846368e4700f215146658cc72b7e14ac328884086f70dec246484f809656f21bdc02d110222243f8884f10c6203420784a114fe3aa42db829129da39f412483cf029630fc0df815301ea23cc871833d003649941bd54ed8cc20a446ff82571c8e090411f8147067a0074a7692f6ab87051c2ae876107b20aa40dd81bf02ab086c0aa80fe94ff00b44408863081e10442f385df10fe21e4443882b17ea213c12b8e7d209612846368e4717ea095c73e8145079e091c0f88a7f06f61cc4adf55c18c1610caadfc4a118da391c2a28ccb198e41b475785b127aa4f1624993c516c956f626f8432ab770934adcc75f2b6f192433755b5849a1d7c979c14b25e549d623b856e91eb2104976851b0a463abc93a8e468e431c8446088f4ab6722c445e88d4ab6322ec4768722ab5f223446142bd890a1c6438d8291057956b63bf86aea3d3008405a91e8ab57148ca5555a98c924702acbd59710d1569e2d491fcab4b17948b240c38186009a8e0c02d0bca092c8e055a385ca0b7c06755a18b6e40a2acfc48308a22e1aaced1dd05451a26344858a820f041cacdc0bd019955f69268136a1fb1cbc87e556b8c92555a97cc0e50625498e01f813695530934931446588a22aa209bc451228d03ce08380bd01e5025e04d846108ca120c0138245012e03a409b527b82b6167a8b2c64923812cee0a992f88b3f051491a42d385a645942bb859f197a10e46eb459f887a10dc65c457788fe55aa169c4350aee21a44688b3b25c20b4c6fa8d63197610e46ea8c371b6237f2169d2e1167615dc433911d10c221e43f78869069220ac468859f2b2237ecabe82d324f6564e46885e5049641b474e93291d4955f6ab084391b624282169c34910560b4c93dc43900563f2c2f2824b043a07e4330829103c208fc12b8be900050b4e34388d11caa3a7c01685e50496))))) (q (q (q (ReplayFast.packedGroup 6 0x13ec0a48b2e8ab7120c0c1809e82671c9c32140ed806a0fec0768435087a10dc09980a311b22a2c8f08e391cca39b47348079009611fca948b7b28da10bcab48e6f04ca17ec32492ee885311dc2e294bf08da158c2144133826610dc21e843501460fec46c8a8b23c2156c58b8c93009611fc480946d085a10bc0a98265099a17ec62088f5196e55a42d48589115622bc46e8cb92092392265cd20900f221043248daf1cfd32de7558e430c92523a649ce931d3238fcab4807928792c5e8f08a8b11b2028c2b98b7b2ab63a6471f8c410c9214ac73a88c90f35156e21e8133086a2a2c8f088d9086e028c75a8e471d2e3aa4291804b08fe2deca3683c7085a3abc13285fb099a16a4abf865c826710f421b8133086a236454591e124ca2c5cab48c931516478458b88d901460a4c14a919b197232dc0828e3f0b52028c03e8247237a310400d8e750bca03343af8149094256642ad4c93aa523a5258bd5291d2504ce21a8a8b2a523a5a076c035026603b253dc4a1174121de32495570f67218488c4133aa9604ca0eec6b9125d04ce09981dd0f6640c405188d923c23d6481585290b5221dc440944d207121de6208fff029248242ae875b20711ece05191e10b8640ac6208fff20721ae43bc85b50eb6324a169c4cd02a64f620eec133014623640ee848d10fe310443c82d30b5214746b087b31f0241440a486b915010b4e24688871056478405188f3214e51b41328b1700f9077609983fb005635dc0518c4111b207748698e151c263e44832848d00f2148c0a4888110fe220c41e886310da469c3278651174212942518877112e29ec16984452159077605181830b864164a44926f005e0994123848d192e220c1e281dc9aef4784864848d16f6220c9a290a683bb07748d3920e8267552c0518293052a47840998d771ae640ac082921b206216a4a8e922aa4eb026400d80cb06560752915c0a317421284066801b237904ce01580a311e604cc93292750b525154a6488830942469c8de801b005e48ac02c52758146466c8564133a3c2028c8cd90a681db00d4076813324ea494473780a307f623648f08e391cd214ac43f848928aa169c73581130306075a928d251006949d69288e6c826704cc8eb91e11cd2028c8eb88d91c72148c1488c412912398488c8e6b0ebe0524ad388668267028c7368d771ae600fc08e9373151601b4199832d026503b6076927528764ed405191ed25722364545844718824dc48b395a921514dc685293711efd50ee05192511d2e2dec4808eaf02ee47847238ea90a5216a4a2a887f10f21eca93ac0ed014649d48eb8291291251b474a91e1223246ac74952758146475c8cd8e9681db49d492880ed276b028c8f08c41276a01f247ace7b1d623914753824d11e949be051808108b2310446c81830b86416400e926ea76b091ca1d91190bca4704434864911a24ed473f48f580f2148c47a543bab523aaa937c08108ba117c2d082430e8e4c9a076c41f0146121414a8293057a0a4433091bd2912027400e802f008e05dc62091e705c243949379339020a22dc35786db0e4e17ec31184e7084a145c43885a701d9508e1498295090a0b7c1959338a79b09349dac75f0ce54dc62918079287a419c88c85e504961d7cacb5275814649d492891e11d5216a428e94551102482446c8c411c8e39f40a4855d0eb63ada9aac88128a949d605192511992333475781830b865224241943503ae047c14652658146486a928c4511515486e1489488a3af028c9b851d3a49a042c03a5167aa8e515287fc1830522462a6d7c75f029215726b3c8d511861f1407e4d6591321fb407e4d61a68a220a665d2371a3d2f7606d93c0964f2d94ad788d4921b47a406643c788fe2432169c1691e02036c45c41fb8cc2184a099c1df09f6034a06fc7170a2d02469f580d2806b0b4c9708035164e037c8118fa122321794434886711a24474048901f0266093c0a5875f0ce211542ae85b9204d04ce00181331bfe3d4a099c0032232219c88e920d10c21fbc43483491ac235940158523028e04cc81085ad2846534c2ae84a509461d340fd41338a46446443087ef1ace358c24f819104ae021422f83c7051a046417680cb004202d40998242878f095c042845f21fe0f1a048d0231ace358c23b906d20422f747a985371bfe44a46d780bf012212d4264935f24a12f7688c88610fde21a41a485e500562fd412394d3028a14b425e93d6904f10443e8d12b0ce1037e59380df11f63f6a0dbc15b036d037e59380df11f61f42405c5ad1772052c8b34809a13654a485c47d1805642f410e8bdd216e16b43e88003079e052ca1184a110123e2405f80cd01ea202a404c5ad02b649ec40388090fe2469c8e98bba8fa32f7485b87d11bfe3e223e8c5ad0056056c0a394230942209c3e687d10fe248349e64827843a37e46fa805d01ea209a5eec21d005612f46368f8902b614a499f8003079e051466587cd17ba1f42665c05d00b603d4006800b1996531429641b7828a06da06fcb2711f6037a8dfc3fb10da43dc41e50ff847e09042618de383ca0d343714133867a04ca5abc649108123ee01591190bca092c10e886b28761f54a2840df964e3f6c83690b724923e2447d90c301be21ac3ea910916ad037e29180791bee37cc2b9802b07f6104420785df2832) (ReplayFast.packedGroup 6 0x2b5a13fc5b704fd572e2dc90b4a29f094411f46d58daa453a25ac4b501820332ae4d32b02814c262509308a85b09e4a1650eb82ae43ac5dd55c78cc2515a54fc1f1153d5716797947b1e29570e106820f062556fea9c8eaaab7b078411f48f580622184435886521e21f5444188f4ab5f4af4993557f8d6e55fa485c4451215559eab38ea70b5e3ab2ad5c3ed0b7616bc7da48518a622142ad3c5b51c69566e3ad921c9217170c485559982b63b12675cce919d61b8aac9c46b0add362e9fe8bf31b1556461d69150ab1b00840655581817e032aabfc5d926b555860f280e51ff1556e0ab8bba89b7128426d553d81a236ac0665531891616ec8685495a92a08faa8ec5bb1d5953d62dd8eb6a9db16d41f648f5a71e122c04480f50b4e23d21ccc55d067a1d341cc54a18a5205aca5054e382c24962a69c071276e01d21e4c5fb079153162b8949d24b243d4103919122c25442a31c3b70d5545de2289176a51f12045f742818502518a054c0a9251d4ade1f092b6a9871c6c38b8642a92b007409b548f8456203aa45c27907c20b32a31c2850625514635a827d05a150ee1c183f2a84708941684bf184a22fc20bbc2df02ed4f4e91981ab0915481e13e920697e352142358bf0a76b4ed485184391d494ed621b843d1d354dc617082e304894c363ac95b6a5fb375421c8cba89cb412446e84e4904f179441352ef82f64b1a331c7572b6d18463088662a4e3222c714526f968e14622afd4950abd49860228430a4af06142ce52518716090a915c6090cc5488e32487570cd544b6018912ca4371c64353520f85da0c4a8ffd58d0919475e08285170e4e2d3a577c75715dd46d6246903f0119385622a85568123044c25e80910851384e2228ad49bf71794acb91189bef17648be47518bca1d426bbc4a12395358644091a32b6d32e65a788c6996f1cd497e4c9389422cbea45848c962f1124a714af189424b7247ac15303b1222e23e860b223d21de2f2867090131d5c93847f78e221c4c3484563848a489c93044e380364f4a22bc5ad244510a62e284bd0ad50d5608985c50ad607648dc80d28693044c8f5423587b206fa118c6510a4e20f2110c5fb0d25060611080db01fa222c5b2417786560c4a076c5bb0921025617082e323cd024e3938516806b00d446c80a3012610d407683fb151605dc04a90232b223d4c812804b08fe2dec217946d0c9240842fd8265291d02560bb8035012610d454588d9014603b40c08f891c823e2c21c86491ef6012c23f842f012a51b20c0c177006a024c0768235086a2a2c8f083550872028c1fd8c41000609342148405009611fc2bb8b7b085e2404a3691c30bf608440a9818104ca04141188649291e42d429181490f360874464883f0fde004c09742319882000c126802b21720874291814900fa08c401380b5025e1fdc3f9834910ca4d9c969442980f2426c850852328790d5603c80a307f63a8c74e852318822bc211ac035012610d454580a301da37d46fc8dfb1d421014025847f16f60f1c216890128da00ac85e860f0c12138c26e8153030246d429481050e4e087411a90b71882000c1248c410006052403e8231004e02d409787f70fde0d2444e936724ae157a11ad4df046a10a20bbc035012610d454588d901da05dc72084392a523dea0bbc0ed012600d421a8a8b02ee028c242868711b247841488661237a310404e801d0006479c8728355275a1d0422b8439101205243af85e51715115e0518485013a478447a8e9c82ef54a46fd40958bf65602049c093012a00d407688d91ea605dc43b4093806a028c049809501da47840bb85630a46310400181490ebe4464433911d24be15720bbc0350146024c24291fe8127025401a80ed02ee024c22b8f5290ef56a47c5445782ee47847c291190bca092c43488d126523e32049c0350306025407683fb23c2115c2b18093204221dc81240938a46054c03c817701460fec03f811308b2116c22f807d1882000c0a4875f162e024c1188027016a04bc3f9886522312c5e03e82472486026c00d801d25e2032c9b582451d460cb41aa821d0e822ce22b1d01f2b5242e222bc095006a03b41488b170056115c29180a3052612140c0809b00362cbc64991b5020a033406584a128460bb42b1840e99271c6c38c86af08be01fa597c2df22fd2c5e22b829111eb148c0518293090a0604921809b197632f400d9339020a033406584a128460bb4969856383be000c43385a702921d7c8fe445781460a4c8f08181203e37bc6f6810523ae3a74148802b0146121404d801b019a032c03e84a105ce091c20785e5043a530a04ac0ed1bf237d401a80a308ae158c47a8049012a044c93a81d507664ce247ac0a3261a02622b1c0a3261a027222bc0ed006a478485b88d91f12148c03c8df91bea37dc6f9902301460fec0a9817d00fe044c22d807d11ea430c2b1809324a23a84015821d18820a341188003062a009c0a480b5025e1fcc3fa886508ae103c32786510942128c25287c901a61c9c476832d0e462cda2b1c0a300fe116408991e1216e23647c48df91bea026c955801b00923a8406680cb236a0cb4176832b0ac523d601a80a301da37e46fa9023052646d414880a300fe116408991e1216e23647c48df92906026c750801b019a032ca11832d05da158e0ef8003043a)) (q (ReplayFast.packedGroup 6 0x30ac69280ed14f608ac05686df0dc21b4c36e948f19d633dc2288075150e338c2fc84370bca2b42543c0ad19ee1b74892844d24a6097427f8cf1226a337c2db8ab2950b342c6784a7b81da33dc64c8a7b087a10ec6718a9319d129ee18282e3060e0b94246888110c644646718403193a009a076c6df0da603b40cd8a8714f602b45398a85005e00f4ae691c31bc217e4a238db4950b29cc87882e105ca02249cd8153150a34549088ddc950b43c4044815319823474542888110c6548c9fa8d1099830b84172814308ba4fca53dc0ed033629ea64eca9300a12d7e21a8b5b89822cb2549c47327f529ee6238d1b193a2a4c688843d14f52a4e68d8d1d0dba1b4c17082df260a168c12e82bf0ef6343c3af814b16be2d6c1ac8b6e950f066c076887f188e143c68d4a8594e6346c68a9493255a3442076c19b06060c1c091819502ae1b7436982e305c20b7c17280ed015a244c5438a85004e00bc04490f110fe143c622877b1526364a076c15701da33042db81470a463364402889d0372156407a84a12b4503b60ab923321e221fc8668dbf01da38426dfc43d252236fa866c1572466355e878887f0a1d2a4e1b18a929a7b094c5fa4d25984e0182685c43724a6338a66cd0f10fde43aa623c303060e0b84172813b2656433253dc5b7005633648d982e9110203d44318a7b2b4530ee17082e502a6055c0b08d1124223712615c06115c230ec615819b1a7930ae9fc8d291a16328c21e86670dba1b4c2a28c2b04ba1dccaa84c2b8a8a199c36e86d3060a0c1c17082df1a4a1dec3af8d57238601442228c4718560d845ba4d5785c20b7c4f589fd06c225da690c44500a1342e33386dd05c20b7c05688152bfe311469e91351a4a1d7c5618ab906be094c5534c3b9a86309e17182e104aa526260fc26523cd2e8e26095a296cf1fac657843b1b691fae21e87ea960b1d342ae4aefaa8a21ba570d30700c12ace3af8ae68d670a1c24286550d661aa21eec5c70a2101860308405238634840308a73194e0f746b68ae10b4e00bc0258cdd273643c443f8a792522355a539c40505c60b9498c40619aba018421d8437194e355c26095fe80c30b7c17280612be2329a40ac4bd2bfd0186030819b1ad101861ee8d6d00c2348416f9455160a220466e92090fe257e46a8814b08ae046c1b184a12aa6495468543dd80c22b842d38d2107ba35a45598ca7102a357421d8a73236622044449209101a57e49248d511a16052c29185590aba12841b593832b4520566908ab3194e0f746b48815009633740598aef160b0b847b1815302ae545c6854aef9afa35a436e86d3086a10f48c28d570c164cec6b987730d722bba559cb67156629cc01f95cd1aae00d455dc479156f028403f4a7387ba35a46908cdd236629cc4444ab387ba35a469084371aae573401f8cdd14e622242874a7385c20b945394ab1807e5732539c7e10ff243ac92c8d0b02a648421eec5bf15c101865d18d7d06060bec1fb8ae11a420b8416f8061155a2abc558839f07a6142427d850714e62acc55b8b0503520f742e38a852abe2aea030c06106060bec1fb8ae11a4202cc60f85bf2bf235a46be86dd0da60b7c6a8877707a61d6c6134c1f8336171a5d1c061194e2b8421a843b1aba307c0598c63283213a45d14c1f80c2329c21d8d5d06062b8418282e305c20b7c58285c7283254e414b8ab50d72096c11e4b058b7e30ecaf9406185be58040308ab1160a355c21b8d5d284a57ea582cd7d0dba1b4c16f92531ad24efc6b987730eae2ae2030d6012bfa35f418182fb07ee2b842d38d210dba1b4c17182df05ca01840138c1f008a357421b8d5724a64efc6b48d730ee61d5c6134061abfa35f436e86d305c60b7c17280a1004e337402280611aba580c58284371aae494c9df8d691ae61dcc3ab8b08ac0757f417182e5004e01146ae802f03520224878887f28f2355c929850f1ad1580657084fb2bfd2e8e65382df165a355c21e9255174557fe08b95a2abfb0b7c202840313ba357421b8d56974735b46908303060e0b7c685819902b62e8aafdc2df15c257cc92a82df09f613045588d57086e10f46ae8ca7231f01148c755f39ada3484181830705be342c0cc815b150920ce41982ea96cf50946ae4ae196ce44a45b38d210dbe1b4c6b485b7287e4c146b985f91aae17945704b6796ce57cc05995f9a9a213046ab95f7806a57d613191baabe70b7c17295f1822e032a61dc537219930860ad8b2096cf34845b385bb1af92d9e6a8830305f60fbc69082e105be35f41e98c2118760d845b355ef8272462a9b2c5f126c957b617f830907e5561e0a395868013002400794aa869f02fc1a78140a5d7052c9754b3ba0922cec2c455eb8e161b8aaf4d0c10b5a42ea062c4dd0189579eadb88d1110e4a92af2d44d07d9578e295887e8a5f210c29755358c9254d2af0c4630add1a260ad8688abbf10e4aa5465788da1db432b55dd83d61042aedc81903f957669769354a72b128490040c5818a4e52aebc5a109d21692aeac4352365574e01b8437110221fc441886310da469c2088e8100b617642fd82150c795746291814710114bae3af8560879b0f3497555cf91924f22ae6c4032385569636d8774a90f017c9e4514184564502a1ac48328694e8601695a49c37386470d831295af521c9d0476b8ed6) (q (ReplayFast.packedGroup 6 0x99493f454780ee43c441e800f2735110e4ac936a886312140518293052a4ce220ac3fd29550a0e0c78351245106b614181ad1df6028420a943f20c9105614181ad1df6199c5b4933a835b000c62f8d971b362ba41238d0f1ffa1054821843120ca09b403b8db1287a232446688d311a243c443d8865105a221c886942b21b64b4c15294eb091e0e942a381ad0f4e00e42de443184b62ba220acae91c3611cc62f8d0f1ffa09b40018ae9048e0a0c6cc90f110f644348879049001a00bc000904f0bf61054a9284430bb210c49e484ef119a01cc40986689b33232443f93c9263e1232687c25315d32ba48dd906495d30a0c0018bf520be36648928081208611642f2954b086e10d48278b17008a343c217862515d136660018c5f0c920a0c05580ad1f6a3ff4287824b110221fc8d190f12af64f2488790430bb2413c23984149a232204688887e98bf419c99d800318be4194141947b1326413a62fc28308f2317c0018d9d1df63664821828328f6413c01686b11cf651e40d095aa9cf7000c21b8655110221fc4318bef0822176412d93409b3b54041414d99a77e0a0a62fd34d1f691db60ab8b208507000c73d828327ea3bec05180a51f6a3ff4a27876d209e00dc62f905f2366220c8d385fd805217f262fce7b0eda413c14193f51df602947fe92bf2616410a3b6c76d18bd17ae2f593648edb10149fa8efb08fe4cb48328479293211b4299804b1b3a36641e3860925264d943b6825b0d095266996865b20c9317e00193f51df60a0c0518fb520be16dca2780a51ffa0fb42e383f507b2111462f544fa65a419473d8003087610f4827947f2085511e4008170a7eb4fd49969065284709848dd53f5a7ea410c996944520c94fd67fe8e7b00064e0e21e802b22f14d2e0528034a65b4cb499dd29120854cb6aa78e7aa657123473b938ea633197c98d42839cf64cac98c4047a3a2011c14386b50506508a995c47920ca000c2399043087a552c00153238056469c432932d29654c6698c8ffd17d64c8a70cc4851c314c8e73d90652a9e4c8c82153199cf6000c9919043087a4d2c47d9064a61723cc00142bb88760aea954d3c9234a443a908c4392a5d44de1ec83eca22310e45f74133920e182c920804d055e04cc140510b845645da70dc25b20c938668de86610522007400f846d013a04e48f34da784a2369a6f0c7570ebe0fb26eec24b265137267a7900b02d63b8a6dfc6a107821e526dac01b00e135ce156833326e90fa61f481de9a87095c2d1434f8a820d3a698c0a3255134962ec841c9a3b4c1c01a47338dea21fc43c852927aa555c0ad87329a3709b41524d158a7a10148854d118fe243c48754d0f808a10bc30f80709a1716dc28788812412468cada467182ae49621fcc3f90ce133de05593048957036461484aa99e31c4c2e495b281cf039407380988677182c483863b1a3e0cec5a74ceba21a40fc2484ce981360efc04c42358b7208d266cc0611b753306a278e809947012c23f842e993b1fc40974c9985be0b948884ac785be0b948bf4aa38a7a0b841728ac6953f2a7c5514c3d888a30f264bc2df05ca032a61ec60b0c8530ee23c91de985710f4611c48d207e4c0254dc65508ea515a54bca9b00c20b7c1728a97222233225b4c0a900692a5e54b8d7316d24c1c67b439585c20b7c12e839496d3018454b8d73015e2da46e4803118462184435886521e21f54441808929aa29e40a980f50b4e075a611cb691b922e8425094d097470b84172813a952f2da46e4802b087a0a6401a8cf700622a5c04587db234e0874a594a9784ca09b454b4b6980c2044c5d14ad181464c121cac3eb07292b1e0bd81429543196c9b8409584ca025254cc29726e125a617182e112d12a5e17182e123ce3862543d1dd20b92a1691d81ba94f7437c32143ef8056574a1eac24701d9096612c80ed85c60b84a4c4061953603b4539929100c20a641f78d291b9236d41ea8ce3159630ec01e82570112360c3ef882b15520b8c170826504da479c6e743d59a520a6418182fb007e02848e291c30102095c1ea43ef81da29cc03082990dbe1b7436986e1006a0fbc67b899319d50fbe36f86d3252201840768a7314f617e414c803506060bec17182e11596091c12b83ef150e10dc01e954b1b422b448f3826515092a1e17082df1bc2361c2f283cf18462a1c61e4a7b81da29cc6988d43132710dcaa543d587de360c1e7892081db03b412b83d481db03b41eac06105320f5456540ed80c24a444c980ed05320c0c17d83ef060a08bc12d8aa1043a0b8416f8a9715320d6453d4aa19b0655346d040ed85320c0c17d83ef060a08bc36f86d305be328c6558249079e2a840768abd158e19f42fc4993a522018414c80b313262da45708cae96d3264c12d806125220a64059821d00520b7c172803529a2032c63484ef1b6a140c6314ae184b600d24c9c061053202cc1eaca9b05f60c140308299045e4a4417182e5006a3724657824b043a00a44c98c6907aa36d2565c30506060b8c170823d0486198414b4abd85c20b7c557caaf157a0d8c5654ad1860a0c0c17d83071c3633dc1368a8495674c2c5544a85879e1b7c36e86d30dc231bc64b8823105643c4443808b0a1e2a146754a9b85c60b84a4d4a8786c22da253dc2e105be44da076ca9b03e22aba030c06115c2) (ReplayFast.packedGroup 6 0xc49fd901114f210f444088832077218ca0a417589b63eac0b18ef11afa40bc81385a901824074898815302ea4c4c7388d9b27f640420bac4db1f5644c40a981631de235f481790270b52030480e84732022366c0ba8e7089b735f481790270b52058c77885730342171c81d8f5d09b6052c8e64a7d899a00bc2f444db9afa40bc81385a902c63bc42b981a10b8e40ec7ae80bf14fa02cc82f84db0235417e8138d7d205e44744428c2ea07705840d085730246051c0cb8b2082c7030480e81631f6b2a4c8084163a04e030480e8d7d205e3604738857325de171c7d585a9087a00d4afa844502c60fb26c0c0a11f6935f6060901d1b0235f47d592b91ce24bbc7788031204e40ec04490f110fe53da81dc15302d64c7a6bed0271afa40ec060901d20be10d49539011087a51ec738505f818240746c085b120be3d74a8d887f10f24f542668883234e220443180c1203a35f481d847d28f6182c73884e3086535f66be8f5d204e417e2d880c1203a417c9cc8e70a0bf47bc8ca901102a614dc81384051b363bc49ee80349afb030480e8d7d1b0346548084d7d9afa10d42948079204e0fec5fa951b10fe52ac82f4d7d8a5201e481385b1254e40441fd9027270e40e447ed4ab2995030606083efa5224042060d027086e0fbc81780c126164d52437d43f006903061f7902f086e030481d945510fe21bc7789387269521be43690f100ee43d42b8868b11f90fbe060903b07fa12f46368f5d07de3bc401e887d270e192481c43ef97ea44a412d934a841312f463640c18182220443787d91afa360481383ef1ce24c647d594e31de24d240509483007e44a410495d5205d4c664408cf725724044817843728a90fbe21d81692a36122c7d5857d25de48cc77840c187fa218c0608435263240441f78fab25de409c7788077007a4c2c0558e7100562e8408984110942472c0668f5d016a05ac00c81e917c94c2e431930a968f00f482243ef87de114406043efa6324044060843510c639c401b802b0822103c2ec84a1204e41142d88ef114f20aec01a80f50d620fbc1318479097d098e1318b46a63f47bc7ae53198896030606092d596b64042060d2d510c603044319027261750fca91903881833bc4813803d083e15cc21b90451f56044c0558e71174212848e580cd1eba030405e816b09ce366c2d38510a5ab218c9778fab25aa02848138e710b6210ec01b848b10fe220c43691a7084a17ec5ad9011005610449a5805b0bb20854358863ea5ab50fc96a52ef9876028c96ac035260a4042966c5c30a7a4bba833d06708e6120414e52bba90e123a93cc0370575441e21e91071ce147366ff83eca20f10dc832506b88ba0a76201829d2635419e22f9318a0cb509480e50618a8214fc962505f84b640e282ad3b32589414619693eaa09f0b7c196831297b308745ec5045aa3640fc9cd5043a73640fca6b4fb7805208748834fb5a8de509a306c25129150d5625e835485170a2c3064c998b6e55720bacc9902e93d9e00f94688b831704ac44efd817e5042062c53f018923a655888e881e7010407943c780960f1a73ec0a724f1369e3308da69a6f018469b4df5952e37d26d2c0792599109e2408426970317845c04da3805a4d9a002c00527ad367e235941c817702ec0014d998e8611b2609cc1326b232526cbd00301192ba69bb935f03ca4d4a42fcd57221d02ee05d929120891ef627a85a4830f044c8e640bb81763d9c03c885f1cfa10f401583fb030e1ef4440888310c6367c8d38ba108223bf49c794b3094200c407a8d9703d200620c3c1871f6e367c77e8da1035a36642d3885f1cfa2ba40578ba10942562483085b52aca044c0ef4da18b5e0fb26cfc85f1cfa4c1c5744d9990be39f401885a715d2061c7db80af087a00ac43192ba9b2f02d406647bfa1e221b4a6247bd90be29e473e418790be39f457480bb1ece1ef46cb81571b3502ee05d8fb7030e1ef62d885b71b31061e42f8e7d01763edc574843d030e029477e87bd0915061e42f8e7d087a122c42f8e7d01763edc574843d1b4a3684440888310c6469c5d084a10f7a3bf405f925500fe138c0668459065e061a3dec87f21e2217c73e80311b364e6c0a991e5035902ee091885f1cfa10f401583fb1b46367c46c8efd00ee00c47da85a70916366c174888110fe220c06c886321e2469c5d084110116016c1d68219043e07a43de87bf092e02ea7dac85f1cfa236477e803115d202bc21e802b2576218c5d08d9d8942044c8e5485f90be36747db485f96d23bf48279051007a217c0d68fb520da41848d9888110fe1fc487890eb2085413e42f94250359410e7b380891fff02fc7fec53d02a604f242fcb691dfa217c7ff904310fe43c46ce8fb702c24964a158ffc90bf410c43f90f116d23bf40568d9d1f6e05849cd9259005e217c82850439f6a12327fed05128f641aa7dac43720a23ed4a478ffe9f6b10dc8289425035a51ec8358b691dfa36747db8efb82c2535c81f942a9b3b367421b90511c3702ac96a4d9da6264ae422e90612bca21fc70d90f11ece367473dc1532261386e055810f16d23bf443f90f11b3a054c0b581d70b8606b26cec0ab16d23bf492c92d520a1366e018905514f13666830906d0359365e9838efc9a1f15f40d64ae99ffe000c01a93831df919a621e91788b7b)))) (q (q (ReplayFast.packedGroup 6 0x2d1e22f82409683116c233856895c32b8416082cb00f92cfe22f959295c321d4385870129de21d438587010c8a0ae403e49598e320edc0bb48e987661c6c10881768277572409d486788d2025e01282448093078c02480968d1b052c127875f10cd16561d8854f82265392268cb411692153c59f4231814223a20ffc1ff04624c147fa42318b2a08c40d684d11ff6000c3468e61087a46aa2cac68d1cc2000c21e81ff22322562268c003046206b42ca8ee109a23e6c0ff868d1cc200ac21e85c52a7e218c20791190942415405d459583fe2b84a6f42318d1a16547fa84d11f3635546a8823110a23fda4acc07f08f202ea481c11d28651d8629595ce8d1b13447cd81ff023a1566228844380ea256494a844289a307fc26891291ff5134600185591dc213447fa803503fe50fa268c5591dc216dc0ff9125048e11cc225944521c202ec2ec92bb09a115662ac8ff50b2b07fc982455983fe16547fb94930ab2195e22d807e8b2b16dc0ff84050ab229e48d98e61086a463a2acc1ff110221fc3f890f121d63d3405f807f00fa11748988153011200bca1441ff83fe16547fb84470b2a15647fb459583fe000c0508ee101563e6c32b8ffb0d1a3fd421b9493007a35ec43f90451e9a43c40d680bf1ffa49622acc1ff01563e6c00186571ff601144839001168e01cc1169425035a3eec2ca81ff01563e6c0508ee102c2195c7fd851d000601dc2db868d1fea0fec6a98d4f24124bb42ac855d0ca219243279003094212942518855011a472c48187dd1e9a1d8445694a09b4301dc403880525da43c46cb459583fe02ac7cd86571ff6051c2ca936a968f045c0ff48f5a49a52b2346d2ad03fd165605f8f4c86771d5c90e41ff80061a347fa833b270e195c7fd8e61005640041188ff7087a0fec05d8035091a192477080b32656220403b81ff01ea4bb4250890b03590cee3468ff504623fdc73090650cae3fec19d8035016607fc2508907003620c219dc68d1fea08c47fb847d1cc210f401586571ff641946aa8d510caa16540d694551102218c20885d90c161ac419d863e8b2b1a347fa82311fee11e49ab90650caa11f4305849d0d621654352468da0ca2d6a32bc657257e3fd2344c40308ee571a32bd06d0cae028477080ab1f36000c0d686891fee10dc5a346898cae02ac7cd80a11dc206b40b080030b62111c2f780bb07da535c443887f11ba21e4a3d90010c921e042c68691099a17ec93046578006398432b8f9b01463b842e286890b8248046d081ac8d13195c7cd85c51cc2028c77082311fee00ac001843d09422e8443288f51106071c53c88eb0d19195e1188ff71cc2000c0d080b3269611fc202802b087a0fec23b85451aaa354c6a88d4f20de06b4a8d91171102218c5d084a10d123d3429b80c50cae15ba883d395081d4196222844b1fee08c47fa4d6589be231c6b292c6a0ab11d442d8da19e9a05ac6d08d9a9acb061482a47c9806217a2399c07721e220f4044851b294d1a262d887332a35134670c900084631a240018e61087213442458231000641b4346cda1035913467308689046210e401580371aaa3544440887f1106218c43691a7081e10445be816900b2171425085d90bf6133407a94750a2614d429987250d1908c60018ffb034208c4a7682bb805610e401b94790576220443f888310c621b48d3840f02d2016c25180db064a359426a4231834210e4015803707fa354c6a794550b52220443f88830576218c43691a701ea103c2088b7d02d2016c25084a5094617242688205064a03f48e587e51e9a22ec3e4807904621802344c0031cc210e401580371aa6353c7cd90651ff6524c2db888110fe220c15d920910c621b443c91a701ea03dc207841116fa05a487b805b0942129425185c923963d3403c8147237e15743968cf10d1231ea832ce611f361514001802b08720ff46a98d4f20da56140d68f4d0b62445ca8d88810e664b7282fcd1f28b941565b191d6a0730414049503582ae355c044485d84962172817c0a101010a9e0b0942a81cf121401f829300de01c467480e7054d409ea9c8e74a03b218443290f110da220c92c949d0afa122a808c27d24b93ed61b095129f571d0c3c94f5da8f63b921b9c485222907fe21e8ba110ca220caf241f78b7e14c426f88c7258e0dcc026916881d345541e18197033a49f4074814080af00a402b400783fe001c0fb4ef19f22058476443f9a412468c1fc4867a232209c433845523f9209e01688269ce303942c981989aff0c2417e822e8bdf096c5fa43ef880617bc9e140c1a04e0fbc21a80c1206a441c96a43ef87de409a6bdcd1123650fbe1f78d7b1de24e1c01a4d7b818240d46bd906d205d35ee6bf8d7b1f5535fe06090350b6e46cc440887f0fe243c48758f5d0a7a44c40a98d9b24b241947384d7b9af639c405580c1206a419498587d911024964a3c815324bd35ee060903522663d746bf8d7b270e40e40188d7d891a05960b2946090a3137c23d81130b86127c22294171216461428b84c30c121c9c3718b4f0a76495a26dd259207e51e225bc47b244105d625e885082c712dc82a40c1818240746be902f204e16a40b18ef102ea3d740b584db1ce2366c7da44db89b63eac0608e1b203905d605f84db1f56058c7788d7d205e409c2d480c1203a05d422e93131ce2) (q (ReplayFast.packedGroup 6 0x2c5a172c4a11a49042e08580430082474a085c06f00e2089c0854195832a29cc1ea42e388722df20cac6dd154e000c1ca8d370cce0e5c1ea86df0da60c0c171830705c20b7c12e85f90bca0b9468b8ab1260e08f4676819502ae2a3c5d382af03da2e42558c3d504ba34dc0cd8ded028e2d0a172c2e105ca311c9a5814108ba020a1cac39507a92a9e56383d5260e1b7412785e5072e1b7c36986670bf234dc1ea8303060e33b462381951a2e055c1298b9a954300c443e46dd80c2199c076839707aa1b7c36e86d3015e094c1ca85f929be1decaa6809505c20b7c65585e5186103b61ea82e305c2094c0764a73984e37d21cbc39707a9242687894e6872f242436e86d305c60b8416f8c2704a64c0c6fa823d0566066c6a1877b072e000a484d2df00c11b8601881b301110f565638908872f093c5f14095872e0f5404a82470dc21ae2484c0611ac50f561ea8094872f309c4848df5012a091c36e86d305c60b8416f824f000608f415a82b7072e493c3b940eda6d24fca04ac0ed260e02524b4c47f0096318c3118432812b03b412980ed012a02b417182e126d2020204ac09501da094c07682e305c2449415b823c812b242404a80ed05c60b8435b8ced197636ec6fa80310c92179433688c921e2094c98e823c92132b1c030454384ca091204ac09501da37f403080af072a36a454b86670dba1b4c17082df1c3a1dd43ac8aa715722b0c1608359157903b607689090c6e150a484c9691ac602546fe80ed042a33b4136922f006200f465d8a731ba9150e4b48d63012a03b436e830305f61fdc2a1803f1516470c69b86350f2a380c1fb83d9142626bc50786790f3a28423fbc30505f608ba39ac43d18d50e966d880398c92232443d87f711a620b4878826d21b6443404682a529d60e94004858300721cd448448158c921fdc878826d21b6443404682a529d61cac1d280090b0600e448440ed956203b404a8305060625a46fe821d197620546f69263052e33b45508dbb277e113c5398df519da375487085d925512a865b385e5154237d25b3c0951bfa2a8403b83fb05c237d432493c9119220f428d852327be345a4b4c09512d12ac604a8d6312d32a5c33386b8919700f412cc26d245d03b604a86b90cce2a5c7018d6306060bec17082df04b203b41f880030cf20f445e58bcf06c62f52370c9691595150e5b48ab11b75025635a86b118ee37d404a89690a861b842058b672a951b8635a86b11bea31dc04a89690a860c1418388cb0dc22d9ea9c8b66919725a417182e1119632bcae6802f183e533a465c969060a0c1c46586e119c5232e17182e10062307ca3046e1ab9a54e4028454385c60b842a191e71596095c13286e10182329c6a8843d0eb237ea370d54b087a335c65585e51195150e182830719be100cae68473005e014423e8441093a438426685d9257e1a1c36e82e30dc20b848f38acb04ae47ec132851b0a862e8c0a98c5f018233fc6ae8cd698bf35a46b688cb18bd35a62d7848f2326162266fc2e305c2338c6578dd31b8a00c42d7848f10fe43c466f409592d231dc65d86b51ac633b404a80311abb08749174cdf983e022a465c75907a2232c3394c778d621ad463b803f0142471403f4cdd886e470263bd47b1bea31dc0608cdd1aba358c03092b91ad21d5c2da848f110221fc8d190f10cde43d4323826526e131dea3d8df50dba1b4c17d82e305c2479c565826504ae4dd43ba8c771baa380c676800321ea0f44a824c7785c20b7c03092b90156337c63b83ed1c222af43af8d8795720d645614c7798ee361ca798d9299bf33fc66f8c7787a22af236dc05f091d16662cc83c301de1e5c36d84e68cbf110424e845f0cbe106420d849b2589302621e802b03de31aa2fbc3ad01b2454a1f7c5f707dd0f8621e932a841f00c4a3240c78b6a16e47df406380c60f841c68c09018d05de62681271785031e03180c707c21c2c1c6838305be083c0bb83b318ee489c12085f91fef117c332931a91e323c439148e99f4a23a47d14ff58e9632127cdc6b70bf13d364768d4e9dc30ecc15983f69aab0ecc15a83f69a9f0c9c3914c098e161b5c3b6d5f50b4617e22cac1470ed90f86604859500c60e34063838307c20b14165911b041e05da2cac063071a0e0c1978c09039a0fdc1d985949813018c1c6807c980b17948114c03806a4032107cd4f03c6083c11e44d189a2300c6028c08980715542a98c029a9f078c9658242980b154460247bd8f7a171a342c45b08d21a12690c1d107ed0d0e1d48342968f25b40134ad388c22b4a570c021048923a62d685a91f4119fe23c867e916b1164af0463d8c7a02ec0a581491e8d18f605d8fe3028a3e3a2ead34b016516565a380848a9f16542a78fc1028a3dc22cad0411ebe051c7d6454f8296052479e406380c6044c1fa430986ce354a15cc45908ba168204ec3ed035a16bc0014063865e2b84286905700c60ad415688e90c79018e03183090a9d018e6a7859508be3b842ca8d4f08be018c15c824080c725646a7845f08b21aac570845b065e018c82b850d116a18f42ea84450c2d018e5708063022602746aa80a51a4102760898d55065e0bc43658f4d15c2018c6a784590e6e02746904f4d8766083c0bb4ee185820902730c27703c64b2c1224d55861253926a9c7a907d9353e03f82bf0109) (ReplayFast.packedGroup 6 0x1d143a18bb50e7653a40e681c717620c540e981a115b21b744c3869f00f625bc236498785960edc6808ad922e253a40d081d3039a071c1f8831517620bfc34c86d90e8a1d0c5da86dd0e761d542b986b90cf625bc236859709060a5c4c38b8d13ca2c543608c90930f2ea44c38bcc93cb2e34586496f92de298453189e506ce2c325dac69b28ce185c202847b08da2eb633d86b8971b0d841b18b8c961f2eb45874bb381b22e7e90288df91be03f258ecb9f17662c745da837716192f460168b2e8d330b2c1db94e9039a36fc3ca81c717621a625d6c7a906ee0fb234cc699076e3404ac6824496372c9458d8d5296ab0d84586c6ed160f45ac902430986122eb24c3cc0d18662d54583820311cd1b764c38c19161a314c5e88c4b01b21b743d48c550e7645b40f88c4e97631d1c8aa90e50f2a478c29e802300f646ba4c3c98717621d1c8aa90e50f2a01ec9c64d0186560e341f842118e3608441894cff9a22123a66fc3a104060c7c9d84cdb8caa1ac43524cd7a60209b4a01471d8516119206fc71d01bd32be2da86db265132ae8d48c2e994f17ac1b94c9d8d62517a299d0f10c9220f4007910c87d34ce408283e8898b1c7438d842a882f11bc2998535258a105c2628c9c8a6317142988d64993b118c23592930c12175c00e842e8bd714cc23185ea98ff09740424c7787620ecc8f34c5f8766091261bc7690d051dbe1248ece8ed31da43b78c84986314743ab9388984f00aca294817902e001a60fcd7f251504e612d865b090a0a44a938241003a009404f81391571122610e802909112f8e23c807f284602ca5ecc43b23652f5612e85a28e7b1cf48fb4bcf8b665282347c2070d1e4642396c3a9233e05c4364c80310951a5e3c092c10d2e11542fd8587099a49822e5c6ef0e5a172c3644bcb811240fc8d941f783ee505c23d8f66974f4824420944b0ab92e8e2d4851d29c12e46129945096fb092c0ff4b6784962c5e10e84ac95f3169c95d4ac5887a52ea561c0bf20752af6ad786829573196c23c846c95631cc41a14aa782d6539c29490ee8f8352bca734125824a1cd612480ba84d332743ec4125954e3b6c6a18fc5024a396c9c18fda83d700b439a4125848e350c7e28aa71db637fc06e8bf51fb63f8c228808508b2117422f812502d616a426d8fd104d2123a092c02d022e148c02983fb00f23fa4a128fd1007a10dc55881251572103c208855103d61f04a3c4ab9886e21844328b7f1106169ca3c4125816a0494066930924b12ac601e802d15f203ec3f2913b156202d405c80b7019a13542509330956300b41fd8079048e3694132808b0fb2218caee8018954f0a6401a8d431f892a3e11f824103ca0d342574a7399b615dc69a442da2422272134c0dd04d251ec123842d17ea3f92216c87f21e203741369379284a091c5fa8fe084d351ec12383fb10fe220403c8523108209a4a128feb0c923fa412495f5035909a6224804510f216a40b593d9099a10b422c808481bb037479c826904963d1c12495f51e75287e21e80312646439a3ebc02b25a252ca30ac04f0c2a10ba3eac26504b6549a3e3d21129651d2620885d904b612fa2a1d03f2a41122601894b30fae4432134c269270e3d1a134c0dd1e72341c6818269086a122471b821d0f8e3cf4201847321c217647a0843b1e7e4a9c98d8f430a863d2495d87d50b52505c7a245438cca037479c8c37120e43e423e91fb1d7600bc3a48543245d21ae28e93290eae16ac95988ce8f8f122471b8269087a3d02244c269086a3d042448f4928f63cfc21b8b5b1e7912267a08269086a037479c8d010912028475d85751b624f24a208f3c8aeb09b446488d311a200e443d882d110e436c15287a7091d122606e8f391e8209a433393051e7a10dc6d880351e7e234c75d8b17105a09b4997426984d23cf4aa58f4084d3037479c87c71e7e09a471b8029043a31a47a042699e821224239915d0bb21f1c79f80dd1e72340468285750142123475d8881110e21fc01e91a3102220ac878886d28c219b492c949d0ae209a4133864b01c6180446288430436001c18b82a88aeb037479c844f224a095c7a583f51e760f44562448988e645742ec844f165a1f1c79f83fd1a0e340c4358ebb014248f401f8f410c5a01bc5c393c9143e13bc24188c911a252ac63f8f45110e15d4244486b8f8e3cfc01e80dd1e7209b4a308f408f8f110487085d90f8e38dca3d8f411e9220de9e4805f09191f1e22090e1165a11cc06e8f39005208743e38f49106e12b475d483781ba3ce4651861f0c322f623eac0dd1e7200bc02582591d751f1e2f685d90e1211042018d071a0630dc32f847d1d7611b4a5992930f9a3d0c8d193291e951d8e3af8dfa8dbf31aca30848d2656086410f887f21e20224139c3ad01b209ca023c485008d03766808d051e82556471b8763260e094c75d8bf500ee00c47a186df1e8e196c96d86b708f23cf4340868307f600ac21e85d92b5e519420881e110c221ac43290f10f761f54441808901160374a599455075a0c9410c88368dbf4a4436f4763abea350c7a386dfaa9a3cf236ec0fd11be507a1eac37707a91b4e19186eb035245649f746c5877e4be2080c53b0b3503c606d810081d703c407544a781b6124c26b915b01fd0f5637882eb106a1f1c4468905094e1b143b143958456))) (q (ReplayFast.packedGroup 6 0x26b42348025047e0adc4de49ad8c46094c060435f935a26bc1af89da935b0d6c1ac89ac91ab11a457047d58c462c0a3e3c45b014a01fa3a4c23f04ca5182311c6690806188c7e487c7162619a420186231f9210147ea80252a4221fc87887491dbe1f5455d8e5e8fab19a420286231faa100c4798fc88e9300f43ea808a8c472bfc14c8669270e1ae43438b0b07da0fd41e786230e922582390c91d125607c448a4623853219a41ab83cf07ea280431586370c4618cc50489991416283c39088d4961f09244d74aff961e2c44afa8afe962319a45888edf08063f242028fd5126654840508883268a397a588c66908063f242028fd50f8e11a4230952110fe43c45f7910f1fe52c3e334840316222c3c7e48b13aa963fc2588c7c7161f2bfc585c45b16f12c26688850e95ff0a6433483ed07ea0f3c50647c78cd2100c2028fd5086e3f223a4c3ed080a05140a58749086e3e0cac290aa8e93100c7bc9585211919a632b80a3080a2c2c3a486691e322c240608f23015623cc71a474981564ed2334c7c716120304585802d0e9219a457f47499612030432b87c71616552c01680ab0e9245e475b47498e922c2c016865701561f1c5878b09018219a475c4749961600b4234845b08c21ac45f788610e911f1e5878b0901822c2c32b846908c2101485190c701563a9401593ed043a431435887c6961f2c24060848916120304585865715fe443c878887f2a4202ac75247718b8a1dc2585cb0901821014201907b210a195c05180ab1e1e3a3c01e843b0bfa085e8d38216961302bc32b425f88d2116c12f8c369607030422d93f09603047422894a280db085407a806c95ff116c20293131d352bee011834895ef25844f7836714210fbe23883ee95e70c048cc46d18da25692570c02504852b6e011813c93cb05ec91444138fb2218c209496fa74648d246fcae102811fa68d192090b6a1d5c70a93168abf148c2af92f68ef71cec94446f986660b1c8b146eb871e0cac15a93748d872b1c0ca83971a5100e601c95b68d771d043bd442993ae1eac4ea40c38082030a1cec32922e60e7217ac36905d620d48ab87c510b20bd407e439d8dd61c8a1b2c0d90746454a1a2c32526fd095619b8255068a0d9460883b305560fda1b2c34504aa1be4588833715e62f6c1928c8d0c5218841608c8919160fd41fb8385071a0ed45bb8c49185a2ef416c8fb502a220ba1a2caf306890ab61d982ad07ed0d166008bdb191a18a40f78c8884ab1be458883370e4a1c5c0d08adb038e074c214839d06ae0d1462482e107621d041f887750eee196c35b825508ea460c340434586ae2ef406c8b7705b20d841b283a9024e30b460088e7057e2f6c9ba8325182203f410187e5108a17dc3618344873b10a41ce91b918590e7637c8b1103422b6c5bb81c7177a10a446f80d9066e0b5c18d80fd0fca1f9c8ab82eb2a261aec4f28c89073a1fa246fc0d9071e0e1c6168c49063603f43f287e7108a455c46f44298df22c4456d81c7177a03640e98c8716ee068419b8c8f0aa6256c616896f08520e0c6248af587521bde09386f688530cdc56d8b77191e25bc37c8b110342071c5de80d903a6321c2a984291b2a3644646863505962f6c192839d11c125be1ab837906ce300462482bf07620fc24adc31b0de60ddc8af439d87e24dd41ce8c110406454a37cc96f0df230b408480628df3256c5798bdb0632142c64383370a0a0fcc27c8c7d06ae320437c82eb106a2234a388b7692b72bcc5ed83190a16321c1d983b5076230445de8c490406141427c895b18fa3204a8887151bbd2bce31a8c8c93cb0b1415f8bdb03da30024b7c1cd15b5256e06c80e3162213e464043d58aaa0f52473c39320a1237e17586bd06851fa63188bda8f1f074ca7446f78dee4e4a3a1c4211d251cb638a82f9112e136237bc84b0dbb1ff40a7469f86524dfa34cc1270e5919ee079957c8b2f1fa407e4309863653ea17bc1270b2d038612b80e082ef256c4ae81f112d9054638982070bed04fe0e6910081c30b2c1db8d0129d20fc456c81a103a607340e3831517621a6439d80e1027e2c740a88c1717662c2a0a8c151169a2ecc57b415182a22c3c581415181b22e7c60e86e711be1c8a09fcc1b189a2d7462c855306ee53ec41a87fd02a1038634c874505960edc680917129d207340e38bb107e20c540e98ad901c204fc34f8754827f1d1439d8729034215cc3c7813f0d72199c33b867b0ada05dc59b8b8903e22d620bbc30905ee2f0c0bb8b130b2f0364396430986ce0d8461c42f787da000c47385b5024e2f145d58bc70dee3ed4a5c876481c31b7416583b722e234041f882ff0d321b643a28743176a1cec39494e9039a071c5d8831503a62b644b78755175a15cc5d8813f034215b44f2859709061ae414b86770c8210d417b830915e60fb40ff80e115fe1ea458040e18006049c3968f691d7e239c0708cea95e70d9c1b08b0891cf0fb400185b51ec90c265798afb03e22bd217bc2d90e260bdc1848b1b07520364473915311da1c8c90286e916a5239e102820716510c263898b4b16422d4410385f711da481217bc2f711ce0c245d28bbf162b0d84360430996aa0c2217bc2f7040a081c5cf8bc893cb11b44c3c023019525be3a2869f8d421a7c03d92028dbb0b2c1db91711a020fc417f86990db2) (q (ReplayFast.packedGroup 6 0x154403980cd09da30dc4a98a41144a26a44af8a628aa30d64233845b0ada0bc49c384c90806101428284f9186e290451a8a2514a2298c210855120e5312e53487ad149930de3d68967147228642108a46979b1dec178474f986e4a02178c69d099211a401282f115fe312c5078a110f3a1ea45098a0717b61d3c3a390e51b7e08fc1c48bc48e9f0d6434e8c4b09920bc45088a0f0f52281c3ce8a1317b64e1c2018aff02421d5c3a7875908d20094629897d179a2d72629c9ef08ce116c201812706863dc4425856f0ffa053c0d18c4d89fe2512625d38709921a741788aff08d2116c0128b4d171a2f6c042807f05861ae4350824504ae439261cc409080e4394177914897b7119c0118141178e04f25c6cb8d0f561e9453842f198722f6c9c387750d3a13241788875989a1de2178c2df0e0e2ca40118469004a0bc450987a3140e15940668c4f10e9073e0e7892085e30b7c3838b29004630dc2b280cd065e0bc25edc02301a212f401180d10e0a1a749c384c90ee62f1439d8c3717b6281a61cc69d0992008c5078c391896159406884c90d3a283c61c8565270e1dd40118c5301991dd6383874107161dd2629c32f0e0e0bc61788c4d88d200946274c4b89921a745078c39270e11a40128779189653743a08c4f1789312e9c3877908d200946258741189a313e1c98242989b008c0684c4ba70e008c62587729873008c61b8a4f0e321cec61c8095190a1c14625c70701a131265268c398f5e299a61bcc3714a61e945274c378f5e1e9c5374c3394d61e9c5264bdb8f46284a4b3c403080a41dc3ab907292bf015489e409b8812100c0f681ef13d6296c38585f88133007c230809901361a84a6d495d858624da49dc409080624ea4abc62914d124ee37e85f88da707cc4f543598d3a4e1c264896106b21b4c4ba893b0f5a1e9c4bb89790df651ca49dc6d312ea25ac3bdc50b00461dae27e80cc8da70d6434e8961270e132419187ab0f5e1e944bb896b12f21de4a3990f306ae1c14383895712ca2574369893b0ed6171c2b9858f23e2259a3b5c96b039e24421acc69d12c2132423384090806101c00f846100462f6c3bd89750f5e1e944b5897912e6159438c946b21e61cec04a8965013e04f44ab876b190a4394383895f12ba0d647af8ef30da6055c49d8911039e3eb23bdc69d12c22f6c9c384c90812101c38b8c3312d61e9c4b98979012a1dac3bd4c338d3a25845ed80230aca30b628580cc97b71324233845b0ada25dc2b787ab09fa25d25d2ca6714d61e74534469d97b624cc5d2869d00460734065937706560bc260ec7a314cd2e9634e8bdb183a30b45d2869c985b11a40128bb2983b0e341c88b038992008c06580d103a21414570469d88d20094581823f17b61a74159893296071a745ed8b0298370ecca314c17804a4a7a5dec2bf17791a7601183f50d3a0e341c28c1718334a5c1fb4c1788d2009462f469d88d2009434e83f7076608fa5edc45b010a2f6c32b82cb04ae0fd2608c38504892efe1608bbe981b0b041fa4bdb8cae2f6c3bb82c10c420cdc9c3846908c2038435c86af04ae4dd25edcbdb0eed30062348d8897b730040118bdb039a46e40654bdba70e2f6c60091290ef13006264845b18022ed4070807e9803116c0e9807e97b70e345d24bcd8d4209125e4c0cb066a458a5e3c59322a92f1601180cb09fe03425e1c2c108d200945dfc2b5047d2ef6770823e870f13242348025047e090c77086a1070e0cdc5dacbb5177a294c3ce8a50977b1e8c3d48a70976b29b4537879f149d2ece1c1824285ef260c4b589f505ee252a34ec3350656261a114c409080a1a74114462f97662bfc3178a20976718ac3148b10935f26bc5124bb1975a29c43d38a50975b1eb43d08a52969b2d3453687af14a12eae1c992509753007c8a54ba5804645fa33ec71705be1da459845f18cfa17c42348409004a101c8a48242973f10845024b8d94de1e845364b89878644e25bbc4c9169a1eac3d094db14dd2d762648a11141e1e743d48a1329b6281a5acc38716a70e441214b51934a0ccc5064b4d8f561eb45274b4b93521e844d54b3794b607c44d44b298e321cec6424b2188d2118437c83331aaa1aba1cdc39b22e1271e5118a250f3a289a214c429138d2c7658e89a896372c6c5314b1d93321eac4d34b1b94c21eac5054b119402288c3d58a24961f29ac53387a514192c0e15f8932818f031c83e85bb1f812bfe5348a670f562832570ca4d14d21ea45334adb958e336250fca6b0f4229a24d7c05512a526b601684108e930ccc1564669804a007c01189288c47119c56d420b8416185a264c66908ce008c3118fdf1c0a380c3a480c10eee095c1f683f5079e25840a2814b1f1a42ec0a08c6d099253c23bbc45b01091d2631187490eee195c9a58f23218a10148518469004a02b49da8253047e099487a95450fb11dde4d686b70c4626b413095f51c063814234845b0812009423086810d061c0c94292bd0eed26b612d80c10c4619a47ef95f507da0fd41e78b0e8fab1f6481d87da8f8f4f9c50147498c46100c84246238c460304a1186230182116c63f862301821f5405687c708d2100c0128405135a26bc83d8e8f1e1e10ec01b8748935f26bc31180c10faa02b44d683ed0f8e11a4012823f04ca093c75b8a1f1e6926be31180c10faa) (ReplayFast.packedGroup 6 0x7b44e082eb06ae1e3c03f40c9899203243bd8a690f3e2932064c6330c52032452d877f0336119c00f8461080a28942068a350ef6188431a850509da294453189a900e626bc520859b0af6108474a40c98c5213243cf80c90ef62912064c63309921e7c3bf871108ce007c2308405019206a43bd8a2b0a0a13b44a586351472166c31089a100e6036c5238055064a10841028c25196a3a544628785108506a650c84fd14290326264879f0336128420680c9143106960f889dc8193008c616409b833613241e2809b0efe1e841ac8b8d143e141c27e8629144a28d42068a5a8137032453884c9034a0f1453683230136296c37482232b6206a2111c0c914e213240d28b4d078a29b4191809b14b6088c58884f114821ba438794db077a263c4fe83a305b2038c41c84c915fe0dc431b8b1c844729b40cd84c9081a28d49bf88ed11f222ec89d81a929b6263c1de89fd044613a452042238e1e038c61482018992102420282010c2e2c6c1038421085213642b9935883532bfc34386a10d3610a458d82072321026e04d84c9078a06940648a7115fe186458d8b4d14da0c8c0d4831f163a0dc458883c10d4236fc3cc94db0e8e15cc2c7898f13fa29041d182d90842038c396409b89920f140d280c914e22bfc30c8b1b14da0c8c0d4831f163a0dc4588819b08520a7c04d89c107b6088c30d86870741186e40f88f9103622ec30086bf0e450f6e202843d087224dc161901281370a7c191840507b6088c21e843901361adc80943db8646206c40f884511f21c8c20484070d7a1b94876914913f90e8633b895d0d710dc657f820504062c6c1148428863f13243168afe8353069426483c50c562bfa0d2c0c912ae03240cd84c914b606940d48c4a834b032452d819b034a29440d4c507144a103427e8a34834b0324538862114c6296c0cd8409080e18d431989a9144a103451a85050dfe254c8a481b513fa0814389839f05b214144a9832100aa13b452080db21f603c2064c4c90f5a03244b581a9019206940cd84fd06e20e8428382290b2e13cc1e086a11b7e536c3cc87290e8e15cc285863507b60c5c1d1861b133a28bc4a48a29063e27ca30dc40d134629544a68a3b13ee0c7e18f820501b6108416c872c87b7266c50a8a1b128e285c4f88a1d063e081437880db0e2a124c16c839f27c10e861b8819b0aa20f6a1b8c4c9078a102420386310dfa186c2858629143e28c44d2894f14be13cc8a4831f0e26081451e89f90926036c16c839f05f2225c26b84210c5d06a606481a50992066c0d483a109fa1a741b88a1f0a0e18a42cb4371833611a423084f3178e536c5a587290a16141c1b8861b0c521aa21b8c68706e228844cd8a151436285c4f8869b0de2124c16c86c999e228721b8c5510d361b2420689cf134629544a68a3b06e227da364c9cb133a28bc4a48a2913e60dc614f871300aa036c1b8469d8a0e18d434e8a208b2f289c52e840d146d0e8626487ad080a2ec462589cd0b3228e431a84c91896268418f8203053e18843148633148e291450c89670842141460a894b118a207ca7f41a98192069426487ad0352312c4e689830c6a268414f84c918962ec420484070c4218cc5238a190e26259c28286ff1296452406c805513ea0dc616c8cde835303241b881a5099210242038a1f13a6262c27e84f3074228c451e87150b2e295c31886fd134a142c8a4831f04060a7c4a789f903520b641ae836510ad165e0cd840d07b7141c5104371819206940cd8025003e008c28389630c522d1c20684fd12c90c5e4c2840d12fd0ac650e86251335069626487ab12e905ce0b9869b0d422c6c103842882e708042648aff0812101430b8b1b040e08142148b1d07824d641588573052e021c0b986c90681032626487ad0f560f140118371175a2bfc5a68b8d17b603240658951019a30e419081af13f60b641cf81a5131a0f0c5bb84e90b26519c3508a3f1636437421480db040e45420d2c0d91562165c42440c989921eb45d68b4d171a2f6c1e28aff06e21eac0e2898d034a1bdc1d180c909de27a45cf8a3f05ae0c5ca7d89fb0e2a038c41791570e8e45548a987ff10b236fc2b9817307b6099c21446f7834a0dc401180d1146630e42aa89fb073e1bda5d6cbad0a0a142c286896714312eb62648409080e008c9bb80cd09fa14042768bb11896252c8d08a392292188419081af13421c5406d89f5148e081407e82d9073e43ea5cfc371004627a4065831729f620bc4228ab1131a07161e181c51ce12d2e1e190e892cf066c2648c4b145618a43bac40d14891a760cd86310c6a154652b840d14610d665d88a1314221e7c50342f1986628320cdcc53270e11a4012819b0eea0bc4627877885e30bc4233845b004612f4066850b0ad1066e2a884c903360d641788a1f0c6a2d2c31086330806007c2028a71144a298c3d38a510a1613cc03989af227a29022a8c4c903360d645e68bac86b3066c34e84c9142628443cf8bcd140d066e17883590d3a4e1c264846708b610242018407004610140cd85511422314c3809149028227bc5e68a070ada154c4b38f71141a049c319862112fa28045058599173d314e1788c378046257e06885050195066e17893870df61cec594819b0ee5154617893870992119c22d8403003e008c2028bcd0ada312c31a86210c66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48120bfc09b141e038c38784c915fe032450984d90842282c255869b040105ce071809b141e1c3c2648aff0192284c20484070e8e45241de8dbf0d0e1a6c2148b1b075a081c41d82f91182225c8c888b914121c24501414f8136032450984c9141e1ea4503858f140a164c4be80e30ae603544ed831d09fe449c50140d58192026c50987190992102420382df02e6283c3d48a0712c205fc64291490e5227bc57b81d1140a03542b9859312fa053c1a180e3034621244a2889309fe22e450140d58136101c20480c9142605fc8a489ef05b2025c0b98a0f0dce13243d48a0715ee1c6416f8c850e522f6c3878aff03360bdc4be8b5d078607140cb86870d421a6c0cc8945010e10a458d80d506520e9c10388430b8e09d4482854505321d94333803485ef101c20480c90136284c0bf9149012e05cc50784c90f52281c4b0846708b6054c0a781a3128a13fc2b785c683a3101c20480c90136284c0bf914902e6283c26487a9140e2584202859909ea25f40a781a3128905fe04d809702e6283c37384c90f52281c4b080c91426066c233845b0d9a1c343858b4b140615bc504897d0aaa103458884f10b8e28142b994f882e7026c5068633140210d404d8961012e066c233845b003e18a40e78635141225144cc8073081a015450184fd140e15b42a981b11cad025e064809b08ce116c2028173012e284c0bf8a07141a188450581cf128a25840ec856d0aa6166450286350c662ea44cc8a0100aa1d0a0e7c6291412066c2828a03081a143450041cb941a18a4504863503e226620bfc097013605cc27e81cf0745025e0b98097004613f40e880cc812f05cc0648467080e1184202809706160c0c1db83b507620e841f18a5313fe26442d0870109ce27b452183631a1d025e04b8173066e0fc4011817f039634044af41cb82e6025c31480c908d20094121822306b2270c4f681f314b905fe04b8173066e0fc40bf8469004a2ecc581417f812e34045814097839603245e18a6b07ca05cc19b801f0046025c3ca879902fe398436a417f88ce11840bf9514812f11a460b82ab012e072e0648bc314d60fac233802321ca45540bd813c838710f4749417389920bdc0b9836703861ea406481cb0cd10d9e16581d315c105ce17b84c901362bfc0b986b516b905ce04d81c309921ea450381730192026c1bc8a1285ef13240e187a90192026c17b8a13140e0d9c1bcc5c322a90d9e26481c30f52026c17b8a0706ce0724490436785ee070c0b9c1a1029f026c4be89ef0e6213243d48a0712c22bdc1a181271092212c3fe814f0aaa280c62683a905b2032404d8a1309922bfc06c817317d90bde26481c30f5206840648467004a007c011838303962ed45708929076e03840e3813f136a260c09e894b06f20c644fa82d90e620ea455882f7109215cc5f6875528ce1a8452382071399072e26487a90706068423380230396074c0e8813d1266244c49c890f06ce0c6448f436781b20edc49982d90e620d9c1d483430d3221242b98bed0eaa519c350892d040e246a1c1c96b03a6244218cc35921c9088e1d8832b07060fc20e1c0c9013611a40128a0f14de0edc0e1832b044634045d983f08447026c50784c90b360c6457041c38136283c0e1859b01362c0c50741c393d2070c1bb89748387026c50789e90632088c0e1830912a1070e2648ae1149e026c50780c914de0edc0d0833503860fc44c689750aa60d6457a89fa86b311a401283588447132404d8a0f019229bc18c8ae1076e11a4012882f108a088c4a8833503860fc44c68975156227ec1acc747070a0bf66df823e8447032453784050446036406d898d0b3228fa111c9e90342256c4ba40c9813613243bf80c9176a2e94111879d141e0d6417e831983a624d217ec4c90f3a166c17e83b10046306217ec4c90f3a27a4395871108d2119c012802313f60eac2cd897502820bf44d383331aaa091217ecaf306c61bcc18c83b313aa080c17e83f7076a26341a1883310910bf616b82fd066a2544a7d882f0bee16448a943b386320d8c16b83b3045235545308335040a2544a7d882f108a454c1a1859181b6263451f859103310d66064809b0992088c3ce8a0f0efe2e945da8469004a0cac1ac8d5507b609122cdc2cb12690f6e19583b128750d6619584c90f3a11a401281a1039607444c6895112ea03641ac89fb07620e0c5df83f086b31cac1b38343024e1a6442585850ffa28fc0a7855509d228ca111c4c901921dfc5da802306b2088c28480cc84470d6451a809b1422088c19584c901921dfc5d28095176a066c2048403138e103452d870b07420e8c7cd8d208747008c06643598192026c50884c90efe2e941ac82cb126d0d663bf84c901922e9404a809b1422088c38683a1176a0cac1ac83f6874311a4233830d07623fd21b8c3b52bad0d660e9893684470324536809b142213243bf8ba513d60c7437682230c4a298c3168a5b26fe23b447788bb22ae1a3c4eb8d7306ae0baa111c9a913d62cdc1118a35019229b44f586ed063a0b5c264877f174a2ed430c862b14c6271c102871109fe13a43918953148223b406d84211176454c3c18604844727ac1ac822313510d6626480c90efe2e940cd862d0c6e296c20689c6863f074c1fb4223819229b43768d4f11de455c18e809b142213243bf8bb508b6) (ReplayFast.packedGroup 6 0x185212ac3b72271025e3a6809684270b746c541338d6a04ca0e8c11124e905ce3248b80829f117c6cf40e9a986173a06ac3fd16ad027e125883e8133052cab7409781aa13240b9809915c2025c16580e8812f027c264817301322b845da80d5012e11a401283f5029e0e1c1de8242829f13240b9809901d3009400f8023126a1ea4494409f81aa13240b98099176a0edc570809700460b046808bc88133027c28480d5012e008c04c80e587b6032a04cc0c9012e0354074809912aa03940a788d507ea054c1c2862312f2084c4ff409981d2054c04f80e501aa025c0e883f5013203841c28623121e247c10989108133025c06a80e5013e074404c8c0083a31be416082cb122a246431581ef125503a60748bdb013e039406a8097019226440a783b507ee0ccc19589ab13da18ac0f88a5c81d3039406a80970192008c0748991076a053c94d83f6829f0b2c49c40e981ca035404b80e90632026443340e98596244c35a94da81cb027c06a80970192007c53584f103a21c3c51e814f053203944f383db13f225cc5ed82d90a12253c19480db0426262ca6d85930d0e03a404391d1050e0b144e989a5040650da109c1a3024e0372072c09f01ca14244a740e583a2032453580d5012e0edc10983f306ae0392109c1d1029e035404b833506560f9c4a789e7240a23bc8ab830906ea26f4a748932833311a401281c4813f027c0cc81d182e6299a0e2c2bf047d066606a80c902e6027c53583b7012e026c20484050dce28840a7829903320fcc1ab81c5134a0c9c39188ed108a074453d89d283a324cc15f89bd03da45144f383db13f1071606a8097019229ac1db809b0dce28840a7829903320fcc2348025055a453a0ccc409080a0cd45a8894f2902080c10289d321be297a0a7c0d5019229ac1db809707ea0fdc1ab83350656253c4f380e58536481204fc17301aa025c064819b012a027c19982c70df2189415683f714de29944ec83b507620e8438786e7040e26444ff862d0b2e1c344f6831d0956095204fc17301aa025c0e8825f013e269c0cc86e722c60fd418a833506560d5c49e82eb1329027e04f8923059603848b189b10656071204fc619076e1c6404a819b004a007c04f833509ea35548b1821305320b2c18980e5126a1b9c27f814f04ea44ec7a64275903a10e4493891311ca249204fc619013e166c234802522c60fd404c832b13d207b460889be813f007c03984610dce0c9c13a826504060ad48b183f506560bdc39188ef22ae0c2c07080b317ea027c2c985c686170d5c184891c85ef0cac4a181ed127e038448742b585320b2ca40890e84eb1b9c13a8299056a25044e88205290109d619386e722c60fd419583570132271417589408133458c17f8469004a36fc350874720a6090c070809884bf07440b980d5012e03242648a6f138e26ac373832704be27b413a89d9056a35541fa833506ae2554175c723053723bc8ab830884eb03240e884c902e6271c4d5825f13da29bc37380d5012e066c1018275066a0a6c1fb82c103da270a14dc3270e1e0ed41d8899113fe13d45218d4f01c630a447c42759356080c00f895500e6520414c829b1272270c33b85d484bf03240b98a6f0dce025406a809708d2119c19583db0e1635543a583a113b232141fb820306220a64031948112a9074604a817301aa025c064819b09920744537859714ba271c4d586e7040235544ec820303e227b438684ff074225541fb82992901095627f8954840329744d5832b03e227b20e8c201003e035404b81d1066a01cc0cd825501c21a142ea425583a20cac3904201978603520e8d16305820b2c48a892b03de24620e2c1ed13b905ce0b9809701aa03245358337076e0fcc0e28505130e101c20486ff229211a4012838d048507160b981c51442025c06a8337019229ac8b18717076e0fcc0cd8299032a097c49d85510335072e3ba8a2a838b143428083a282e7035404b80c9004607140e582e703a20954286817283a30cdc8b182cb0c66248a0e5c0d5066e072c31981d0838b035419b8435038a072c0e8c629012a1c5c06a80970192066c23484670b2e27b437f83db1fe9072e06a80971aaa11a401283b722c6453c1f941c581aa0cdc04b8629019218d40e281f114ba458c0f682c1136d07164d5916303330b2c48a414f840608144e840d5813603544ed81cb029d05ce28080ce829f026c06a89db0de60b5c0648a130992101c2028aff141e1ea418e8a07029e45544f7836302e628142cc84e709ea25f418589450f32519c17586a1163620bc0a8842882e7132404d80c9142603544ed86f315fe283c18e87a9140e053c8aa89ef06c61cc40cc817316ba0714350812308520e9c478919e82e7066404d8a0f0992025c0648a1301aa276c3798aff063a1ea4503814f22aa27bc1b181731622066c4be84ff14061034504861916361084472888f0e450666264809b012e032450980d513b61bcc507831d0f52281c0a7915513de0d8c0b9937d140612f42e3417f82d603720b9c4f10b8e28142a284fb14060bac5b2888d1069053e04d84c9141e1ea450380d513b60c7437982d70192284c2b9858f0b2628144be80e302e627bc1b1814f128a05fc58881d1117206620e8c09b141e0c743e18890833313ec501417f8136283c16b831d02e627bc0bf889711ee)) (q (ReplayFast.packedGroup 6 0x2540f9820b0e0a101c2b2819900ca13fc274831d094210242e380ff0c821c6c11486e30e82219a07fc46708c216940a98b0f012a10143a686570c4a0b2407f80b3087a10e401a924921363f2c7bd8dd70ed219e40a3855f20a20d7c00140df8416038432b846908c2037c0e983e50c8a06a43a486aa81bf0194070865701be073407dc65709920c2c16580b32bee0fd206fc199063a07cc105870501c2102420380df09920c2c04a86e30e8203ec10089a703e246e44f442018cae0b2c22d862506562b4c35c8679010903ee264830b04021e8c4a5869f11da22ec07d86250656291c34789cc81f71a7c47b87c50cae0b2c4d0805501f607bc0d081f1136a0fd41c689e08403195c264830b059625544ff83290d3e0b6447688f70f8a0d9c4d5820100aa03ec18a81a123010d9e4aa8657059602543128a6506562b4c4ec86b902a21da44c883b506d90cae01186eb01950c2e1ba8a6a80cb0384185806506471d3c26440658416195c22d832300ca073432282cb07c50c8e10591b9130d0c2e029831d03e6082c0cc80e10cae119c00f84610aca13a427f91b7228e08ac1b38625099203fc0e9831f06e2171a07fc369064629bc4a88a3f14c20c2c06d84210b9203fc3f288bb227617fc3c084d886471ba419187a50e46290c195895486d3283c502894501b60ca48b9869e86cf007c8db80e10cae11a423081a90d560d9c58784c886cf074c770431d8416038452c831d09910cae47b80db0f8a03fa18eca5d0f4a1e8c5048a4507ca295a175c31d14a60bac4c8431d863a260c2bd8980863b15fc2c28a38862b294c4aa831d1321082e07080c883e703840648199044603842cb83db0cae11a401281f30f8e0b2c26487a30396074c1bc41f38f4a13220d4c645041618ea070c32b035203840f986450cae026c18a83b7058a0c7a1a1c7eb25f90cae07081f303d90c76194873e862b026c199864485fb0bf421c84371d410bf674b843d213d07ce38c873b05622f140f942238aa206620f9c1f3078a03841c384c883e71c6439d82b101c207cc11189e68563102420383a0844706a4070819904460d8c2a84223863a1bb40ca829906060bec17080e1033211a401284c904462d4c1f841a981c21c640d4873b034a0c5417d8303032a0a640f989e7063a0ac450683f106ae2c32158c1a901c20f140d2819506061cec2648797070e0f642e18d3684470c0c39d83870f2e43cc2c7857312fa28140718723224e23b447b8a0322761f1426c84ff087203fc4a241f381c2299a0f6cae1099106a604b8a6901c31c6432b809503520edc165813f0992025c0f981a512a603844f5832b04460c548b183f113fa1ca40d081d3038e0d5c528898f12ee036409383430d32212c2d586dc81c3195c04a81a501c211a401281ed0e8e0bf20f6c2e70cae038404b89c1073607b44d441f38352025c32b80e103e6270452d86d30cae03841658469004a088c12141f38cae06a40708469004a51ac11f41a9812a066432b809b28d62ca41b181a50dca1c1c1ed87c7064606a44ef8a2d139607cc4d982c30cf21ae4343869b145e081cad89190835306640d483230dca103458383b283531c1c158840d0352277a158c3b303530da40d442a1a5a644acabd41a992ca10344b641a58e062ca20ccca21012a06640d481a505420d9c04d42a1835206645008a19073e288a0d2ca011432289c3d384c8833306a432b82a1033206941db813f1442025459487050df614620d2c2a1035228645138a2109921e8c51186350c5206941c78b30834b286c0d2899a8333066432b41c5856607120ccc2b30332195a0d4c1a914410a8604b8a248407065414c83f683530ac44cd81a91446195c2648097144a0d0450d82a1040619e435c86410d36289c3d28a0107221e3a101c99b0406286a150c6570586080e0f789b08353266c32b80950b4e102420387170a1618a427981a9012e251c50d8a170dea289419280db0e2a124c37d8b290dc6289c394874113e20b641d583e514020a8415b82c3139226c4101884721d90a8604b8a250e2e025420484070df61b8c3a089f107e619e43b489b105420d6c0ff43f3812e289438b80950812101c37d86e30e8227c416c87290c52286c35c86870c421b221f2c65708b60b2c0e983e387ea0e4404242b1856218d451142b18c4a195c1648095012e28941a08a1b056228040e9833307ea2c841fb86b9061a1da2158c6e9012e289426482150562195c164809506461e943918a2711da51ac59488bb13921c1c10389dd232207cc34389b10cf21ae21a0c70306810f6e5198a23081a29621d9c7030e0e278a1d4c39322dd0e9e2108e9087430b7c38386e2873f1ebc26443418812100c1a04387989228321c2c24d02490e0e502857b14250cde19b89aa86f32d641fa4375983a29321b3c6fb16510d8e3828b2886b310e474f43418cea17e219bc3370afe25ea19bc5730af603bc4cf43358a92210218cc43906310c9e01a8eee863310dc73343158812101c16f95ea84171024202820a81df101c20280ef09cd0c2e1948321141d0c26398839f06ba0d0217bcc05200d026e04d80971421032604b80c914e10bae2be8a42851311aca1c41a78056069a024c28900910b1e194950c856b11dca5242ad866e458a14dc5bf11d50a1e238905a84eb065456d425f88fa) (q (ReplayFast.packedGroup 6 0x2204660871318d20ff498382f105ba0c2c23c86b726b617648be8d271da201dc87a868b04e2210497682f90a3e2dc2185cd411db603f487a92590bee1f92178cfc11fc645f4175c4792afd0b761148fc685974c1c13942c9806e43c4436808b07923a02163c1711002224c26a42c584c22fd215fc3d105510ac67e182ad8b5e3f22139c1d3270e4a4421d80292a663e747d382558bca45f2114cd6722f9088e245820b8b6a0302101c01f0caa121423a8ca726a1074e0e992911f7907ce01880290dbd074e1018fd103a61a1c0f982991a6634bc21e85e52232218487893071da600c43eb820f0112022c10c821f04e5080e0e981f30d6a00a423c865504c21a0414385d91f7a080621e917c83a7074c21e8b5f1f79074e0f993071da600c469a8061270e3f44aa594611f7a0994225847328862cb498d81d304a619941278a8f1f5d07ce0f9843d1f7a10d47cf8d3500c251148708b2d257e3f442ec84a11f9a092c1008fd320ce3f3c4358fd4840301840f9843d1f7a11cc69a931b288a4afc7e88f9f043a10d487085d90cca092c7e684ad25763b4c2d48fcf09060a720f9cf9f043a00a49c38fd111f63ef46358ed3003e3e7c7e8824b1a6a0184239944303a612140f8c2910cc211b40f6c47308964c6c87087452759074e41b8fd2839f13048fc41cd88a63f520e5c481240d071e16d82dd0f7507161c993ea836341d48438fc320fe00f481a41a597ea14dc09e419da01600d4775413d803e02fc09e8efd033a4b5c990419ba6c60e2c83441998632404c21e8e6482ef192466b413f8726034a080d03f054d03fe29b953a81f7007c1de938d22a903c65608a8106c22ad2077c32d20ad038600f83c12b85032600f927d1b321e5a058c32106ca2382053c43b1f6d026e1228389047d025e1278b7c80e719242ba866c804b37fc06e401f8336007c012809a80d316a426d4067a8f22f5c212406580560f8202ac03d0bd1009604b8025003e01545368501003e074a02ac01f00ce2944012871f00ca015431b85031352254c3158a5b068a23dc3e2897709d606c41638a4080ab1c7c02a8067804a13f427d806480ab007c0f6402580aa195c2348025038a0edc32b813f0745015600f80c88047391c7548e5b1af638c200fc06900ce015400f802309920c2c280850d019901a600f8633003e01a4033805509921d3c22880fa80d3116c042825b08b6021412b8afb0ef1019e011801f0a1213ec06640558eee0154234846708b60094033809528d60d8c585877900d215a2033c0550e76007c03386fb0ee614042838b4080cf007c32b807300ce008c38c873b0562032a039c05500e61cec32b85d5014e071c12a912f181e0e441ef40a789921c6439d82b1178a0e1a039c4c90e321cec158801f0cae008c14c82bf032a0e1c1b18509019d01a65ed928280ab116c02a82990d6e06540d2935a80ab007c05386370c7201a402a850900e501a600f80a70cae01a43fb8362814f007c0538451003e140c3338363152e1c6439d82b1032a10242038705229232ec2f88501043a265c4ca893d134e0c6c5aa8176814f007c233846100aa143427b850900e61ac48bd8b890b3901ce32b84c9070e0edc09f405580461c6439d82b1019d007e0f88065003e142c011876b00c9007e01180650df61c5c0f98c850e8210140cc801f276a03fc32b80730352015417881cd038e0bac27680cc80ab066420281a9276a03fc03286570c6a18a43108055038e0bac27683170b2e15fc0e5405580aa076427c82ea80ab068432b81c101de029c4a58a3913ea291c4d08a5300aa0c9438a80db01e20b641d5820521f5029e20285af066e0e0c3d389551486299402a83a680e701940cc865708ce118408085a109da071c178862901c1007e032801f040201cc31a8631014e073c03240a780ca007c10080730c6a11a423086270d4a195c07f80b1014e1bec38b81f3190a1d040128407044e132417890530ac5080608e80fe83e703fc03281990cae10140ca8343014e047414c8095060a0c0c234801f08c201cc31386a5153107c603281d30df603fc38b81990cae102420384050e762ca48a482b1060606541a1945d0532029c08e85730b862b2c0f8839115b107c604a84c9034210140ec859903e225844a289db13de2c5450241f187a228f44a786c113cd03860e580e10f8d074e04d846701fe195c0e381d3039a019438b8199003e11842028097019229444c783b7130e0b7c1d184ed0cf629042ce857d035306a421b843d1d2906a61ac909c81ff03fc0d441cf89fa088a0d4cc3700c903fe032865708d2009419880ff0192026c5de82ac81ff0194011867d01fe47ac38b82df0812101c38086e30e8221d207fc06508ce116c282850b0ad2019438b82df0812101c38086e30e7613240cc8779071e0bc431481cf039603863d3859681bf4a34001406580ca038432b840908061324064870301be2c3c18581d301fe07c41628333063e0fd418681a883e3038426480df161e0c2c32b81d301fe0194264830b0cae2c3c0e980c908d2118420294c303e20fd415993ad2bda03a20f8c7030812100c0d4c7690bf103fe17d83030405037e03280e106820322032c0e101be0c8c0f9820b0aca037c070865708d2119c01284c9161e01940e48bc522620ea490b824280cb038406f84c9161e) (ReplayFast.packedGroup 6 0x21422c81cd086e34b408b81b121e221fc19b41b18cc200f403090f5269e09940d8925d047e127c1a6802103ca3fe20e6c661007a1234a30887f04ca43c4436925d047e49642b8949d068e00840f181530bf6133408a80f30d5e1c6418940259a8657d41b88317004a3f446ff8fd31f7a0fec06e852b10fe0732012c3190a46009218cc07706321f64878887f2a423f1406a8fc6862f04e47698edd1da23b6c1fe9521062e21fa1b8c1391a763b5c7f28fe303e211cc1b8915c86bf0cf492e431d827202cc956831d270e0d167d38f9f13263e7218ec31d027202cc9c38367255a0ca41b9834506ea05c60b884371f8a0cdc3af88812412468c3cd8455050e0d7c2ab41718d0e123443f90f124b221b4a4e80e30ae243d413383ad1102218c8d19209070a048c1bc875f0f3619cc22a9191117a230c8ba880302e216a426785570dea548c25443799f8a0d7c5e843759f5a264c05d437382720cb47694367a55a0d9a1b8c5d906d3092c0394367827207c41b383691a5e3f4c7d7831f1fa10da609c836705960da4a90887f21e20c66887831886d33f1c693831f1f890d9e7698ecf1dba3b4476d952100be56ea1b2c0bf022e46dc9b543638b0a1ed21b0d03f28a90d7e2508359822e472a0f8c1f11f990c7609c80b3255a037418e8f9f1f4607fc7ce8523029210dc9a380c08663492c245431d863a04e49c3832906620d167de83439fa23ebc12683418bca32bc7ea4331865a0374198854f1f5a0cce7e2875f06660cde143848e8667148c4409209050e1572198c0dd086e148caa580bb0c7a00b421b86872a422f448be888110fe1efc904855d0eb63fc2196ced113263b6a194cfcd1f82264c7f14323803e096c01e83fd08f2037403086b1097e17641918d2d06523f0c2408ab927660cae29c918c8653148c03c85a9269e2e9c3ec4323886e00b48be432182d601a218ec0dd027202cc9c392ad06390c7eadd824d0ae90c7618e8f9f1f523e8c7ce8fa707fa578ca90431d80f204e418e8fd31f7a3ebc7e68fd107f6148c564431d80f20ff40f882cb0a460c645648fc502c63b6a18ccfc713263fba187c4530eb616d4925430d877e0c3c14b42cb85963b3a17cc76f04920b2e7dc81631f5909ce95792f683e33f0476b8fe502c7150c8874139a60e058c09c847303e2080c892422989422e8a0f8c0db02c604e4050801f194a11cc242806103e107b614881ec8273058ca80813901b621bc728413982c6036c0508e51006a57d409c41c5803e195423c93911cb251544408863237600b42078411094217643589255239619fc19781c482c708a49568162821b01840864163845209cc06d8e4d1cba394c0b192bf1cad08a61398667006a08a406d8fbd1f3a3f1c72882cb22523f02165c3fd1a5a0184165810d01b90b2e324852b11921e6c6208fac84e708a4982827315762da47e2427381b64e1c72d422981b602847268e5d1ca64e1c72d934b1ca2058c72b931101b6028472981631cae4cfc727824d091a22048d1878b2791058e00f847307fa32940308229091a30bc21a8e5921c22cb4241816284531924440887f234614ac3cd80dd1bfe393a101c2571c31079e32d8abc83a7007c32a847906e61ac42428a9b040617ac303867f20be336a06dc2731a7a036c11481d30596079a164c029006e0ff416441e7a522079a164c87f038e07ce43f82c910da1c4c74041e7805210ec0f382551da1079e343843b2bbe0be2096c71b2435011e24280a50d6a011c040845f2969036e114802904e6074c01b843b07fa079c2a282cb28b207cc9d0848d2bce54d46348cc1110221fc44181e90432087c38990f110da469c0b4805901b60c3403b946124b203540e387bb04e2126409685810e5e14ba186d2bf1da10b7612e8bf483cf08a4014827303a600dc21d83fd0596079c0f9848d2bce54d46348cc1110221fc44186ef0bba086410f871310da469c0b4805901b6499c18682dd00ee518406a81c704e2126487e42dd87fa0c5a0f3c029006e10ec1fe824f03e619242468c691982220443f88830432087c0f781e70e26468c878886d234e19ac0b4805901b60c3418b807728c2496406a8019038e09c424c812d0b021cbc16e852e862f3b5c18ac52b00490c367d98d2305ba3b3a0f9c299087635246a581f31db90c2e2fd911e85f334ac6938fc10592122c0638fc8845308a469e827285e33b642d78ede85bb01dc014843b07fa220443f90f110da43d492c8e8102d231a4137868b04e2038c10f884125ce0bc2167c07707fa220443f888310c643c443691a721ea3a0487b868b10790b2603b8029006e10ec1fe888110fe220c878886d234e43d492c8e8102d2016c10383ad01c6087c3f188431002231430085cd10824bb42918170850f16d47e4422983a609cc01480370876018466092a518d217ec43f8883042a086410f91a700b20b7435a8229050e351c7f1906708962cb432184fd1932320a143c261050d08a635a8687087621b40b480db21e208542fd82291f8a098423c86b3193a195476890f505922fbc132873b090244bc16742dd88764a9443f886d02d200dc44191a700b2036c878888119821c4c1fe82dd260e4b6c76d8d411fc63fbc03b90f524b21a2c13892ed10820bc63f18523288d0b7621d92a510fe21b40b480371106469c02c80db21e2)))) (q (q (ReplayFast.packedGroup 6 0xfc471343f79a160fce6ff8e7287e300942db8c6707e24c1c73143f1a412342c7398dff1c7a0f960a3852310123a3a1f0c02503de085c19d83a9a5223a2a1c1cccd0896419c59693e31d5d0cee21d803717b22204443887f1106226c43691a71d0205a42fd83a9070600a402d8059043e03dc948833a83db12140f6832c867703d490485b707fa0cec1f0930701b63b048e584a11bfe4bac77943e187c21ad4129827d223e404499a86a687c34c1c786433ba41216dc1fe8ee30676036c3248f4f249237fc8058097239207fa19dcee3201e121433082910d5e1dfc06087570f6a1ec40d794210676449a1d4c38307524a449838f0a87534a44806421783de009410b83a907be0f8495243e3890252dc8ec43e1887600f4822802900ee0ff443f888321e221b40e391a721ea48645f98e8102d252cc3898207043e210c462889909aa1b1c24c84150c010f7e948908887b73ffc7c743c9a21e09b4559421783de085c98392911e0d0f068338f24842f085c1d4d2911d0d0dce6ff8e78842f085c0539291201109561e78a7e83df009421b82550b6e524c440887f10c643c443681ef010e01dc01e9045179643d490c8571293a054c0af82070e260f04a91802323ca3aba0f7c02504aa0dcca49888110c6548c0f793071c6107bea49888110c610dc016840f09420e7c2ef95231106469c43f886d0b6e00dc93c8e8102d2016c07a80f7043207bc1d48573260e472c0cb8ec90b8e094c0ad8b9887531c4c25083fd117222544608601260e33d463d91cb0ca209ec7644255804a0dcc21b83a904a90eb6438951884ab10dc016930704aa3c9a1b9c3ad06e50f061fe802b24f22e840e393a902050eb6a49887f10da43c44408863006a10dc1fe839f005a548c2ef840f075a01dc01e904521ea48642b8949d038e22e4389820718f6225429088c110820ece3288600875b38c41c18eec875703d46bb43a9807a4114a9088810736218ca918ea886e70ea41b99520875300d44c98f26873f10dc1cf9492874f114c74743a3806e10ec82283a1873654821cfc88110c626b21cdc02b086e220443f888310c621b48d38ba1082205a478085e717b90e4e20885d9071f11e432d9112871b0f3c89b438ba74e502c26684a101ea0f721c3c5bb21190e1627f84ef159d0e0e5ec8e77014d0de622980c086eb3bcc7608523061e3c3a1b9c437007a4114016888110fe218c878886d0822103c90c949d0bce4f02073c0a101cd0dc60a581471c750d9e8e58dab24a90d8e90481470a4609ec329855c858f16ec060427b80f209ea138c649007a01dc1fe848d01b65184aec888110fe09c406a90f110da147c92c842301c60b1a061c15304ca109a00fc01f01850d1600f873c8687007cae140eb803e03aa199c01f15710cb600f91fa8653007c9c64323803e470a18ac01f28ad083600f820c855b007c9d941f1803e11b2013c01f004d073643f8c2e838b198c02f8452836332647f34171845650ca09cc22b027100960d89129055a0092039d0e50d6a481a012c0250362442c0394139a20a01c403a942d276d036eaf1848c804b00940d88c40804b036c0128f9f1f7a0d0c7e6402581b6009418a8f9c804b009406d81c500e60ca41ba813902e2037209cc37502920ccc1ba81490a4610dc9a38b12804b01cc09c81f1064600940e6432381b601cc1b3834483e307c47d141c5838a0ab69568072838b04e4769832d01b706c4a1f4073836204e406d8e53260a38847288e571326396cafa8e4f1ca210dc0398e5d038a03740a4832280e70dc47289125048e01cc72682ad17d60d8c72d40739942443c878887f091a10d487085d90be601cc72d437182c639344c98beb1cb50ab603b82ad1a863942156cdff01ba148c21b95f51cb60354a6341b1836202b406d8e53055a396c4c992911ca10d8e727875f0c92093c33788d1110e114c72f42ad83624b6c23c81b1015a036c7298e51086e1adc9ad802d1bed06c61568139036202cc1b192531f390d8e1568f9f036217bc18a42ad83624cfc15642cb84da5182156c1b1027202cc929801f055a06c47de82cb270e3f4423b866128ae3f3c7d783850bca3f541a6c7590b5e1b6c3394341a24216bca654319a3ba123a165c2ad1f5e3ef47e982cb02723b4c6978fd1070a0be62ba8db0859717bc0d842ad803e06c423b81390166018416582f9063234b43309457055a14dc5fa92d701862db400f8bf50a6e4b5c06195830efa0d4400d924d0e390ab67e1803d01ba4d3c878887f055a123a19bc87f2a410c6600f8437027206c405982cb05f217bc1ba84770cc2515caa5802d1fd24074207845109420c6429b8bf5240215bc96b85a70e9a1b4406184db28f23fc41fa84e7110e0f4462e889b06c50c667f480dd02d6136c2d78ff085f304e405981b105963b4421b82f9062f552c76d42f9886e02cc3588ecf07ea3b7c1e8845118c10b2e09c82cb05f217bc18c8455062e0e1466e8d271f8e0c762ba930d1f910c5e7f781631f890be609c82cb1dba3b4421b82f9070a4e8476d42f99da210dc165825b08a20fd476f82f907a22fda0d8c31d03623e7c18b8d431f390c5eafa831593263e9a0e6d5f51f4e350c7d48f9f07fa3e74a90831510fd06c618e8139016657d40128d4303623ef47e8832904960d020d8cdff06520dcc12b80dd00c2) (q (ReplayFast.packedGroup 6 0xe3406083d303fd03a695f909280e31adc1c7406da57e398a035d3ff0bf9016e01480370876019ca3c888110fe220c1cd886310da469c88b8ba102d2016c2f38b2680ab093c3af814b07f101261c58054803f4e1c12a8155004a01c40748049003e07bc0358dff00da03ce12780a98ebe16dc28788812412468c979406d809216dc0ff80ad1b0a4fcc129845f091e21fc87882cd21ea10d413293e880d70094024803d206a3d3c0358f5f049e1d7c056812a80d7009401e9035015a0974040845f0456344c030860d059a10d4a69401f807a00942db885f1a16123c821887f21e2496487a815304ca07bc03580751bfe14f403090471b0a1984194845100da02a496b88df23c6007c1a8924d1b6902a6330806124ba08fc1a881e30316132a036c07b047e00848f1406b804a16dc247887f21e243d4132925902a600f48218d0b10be40d40308f5f1a263ddc7b9866104ae497411f83470042078c08a831309c203ca024c04900d6064c03680a91dc60cec7798bb9223a221428740a980d602a46ac80a1021901b60c9806b03ba01b4771433b815a0cea036c0ad00da0d5c127875f0257094c09541dd8152503c805419380d6064c03583fd1dc63b04056822b2b1e2e44786419387fa0284054803f1e9e563c8de900e80d717941cf40499a16264c024806d00d616dc247887f1a160a6405081930a3a1a1c0ee8414832700fc0508dff237a411a036c075281e01ae6ff8ef2809301844c9824b1a1601b41b18f5f1d82344c0508257009201aa036c993049616dc2478889101a221c41588812412342c0308193028e148c404838508b23c3c050803f248647d41328153054601b40dc4385956e2de477941939ee63b0468980a1032650d4024924d15ad0d8e1fe85b7091e220428e8889101a21fc43c87f11a16051c295815b2aa655dcaa1415582aa095695680e882ab0094038825502a90cee12e8b2a84ab00f42db850f19fe410c43f90f124b2054c63a81ef8a1e21fc878921921ea21b401e904300ee16dc1fe8437073e00b403394c9293a177c0e38713040e22e463d88950a4223041d98fb082ab01c407481ef02a9085e12b80ba83df11cc01285b7042e07bc9f98eec83df009403081ee842f113c596847322ba028401f923d00de187c1c241ef889e2cb4250847322ba16dc28781ef1102222467d9209101a33147649061042e37fc05d42179cf630fa0aac07101d2055410b8b692ab23bb210bcf0b015240320aac02502aa1a1ca81850f110216dc1fe843716d20e7c01694c90bce177c67a8cf90942128c08b91cb06c63b220aac50f110e20ac10b845102aa3c2c09080a1247a2a9410a825717d202ea0aac50f11122034443882b110248242db805307fa10dc5b4839f005a532467a8cf90942128c08b91cb1d92051c291827b0aba172c3f681550176095c59e4155a096167c0aa8254842f0a640308247049202ec6ff808508b2114410b8f0b1b962e1a10bc43716d23b240a386b916e5068e7998b69212901c6074802503464ab403840759bfe06b2038c217067601844c98dc1201202b411593f304a6117c1668435220a01c403a823f008609e40c542cd845600f403082cc87071ef42d042cda8c20994120823f059a0ec400e81e308c90cee4c9833b1bfe3dc433890f110fe0e1a19dc99306760e0c1c3c387091d0e0e01e90431326421c29e887f21e239ec92c433ba0823dc42a7867102ae1f7490683872469085e9568216865f350c05d42179c16382401e8053211210dc0169045042e40ac056822b065e2204443887f10c6226c878886d081e104487a92190ae252742ec85fb1172114444a8641153a4344460871f19be16ec34787b6865f10dca984217a112058c01e8437208a4324016952117a245f443f87bf21e2136c33883da8347068c074420d87b223fa0d1c02503460834239844f22ba2cb49f9821703de3ba210bc473004a45742ec844f165a092c0f782171e524aec2dd8f2a842f092c239915d0bb2018410b8881234619cc6a192691df1085e67994d7078107be050803f03dd08360d180611326370478380a1015200fc804824b009201ac12b9041041a1234a6b8435210e120c5c1420d910e20ac825821524c501ae01f80a1205e2a9422c8b3323ea490c5c1806b0d8a18ac54a832f153d07be91e806f0c3e18b42778aed15aa108456f41a380c2383479380a1007e2da48448473089e45745968b83247a01bc241862d09fe43242d88ae481d300940f782170676068c074929104190abe5ea83f0841b009401e90350b6e38f4106848f110237fc8d184091ce50836012820d1cc600f481a8e3d1d1a1ad41298dff1ce6093c3af87791815083601e903502870fdc71e40e980c200940438e8b199a11cc1f083831d6a217c73682532606112c98d80e9165a1504243924681d314f4225931b0cca0d4c120824304ee09e415b82af0042007407481430e4e062410643e1810e2d7c011438388e601842118e6d17aa02ec0a583e129c61f6490483828847021c14c83f181664c121f0c3291d5d068e5ec887f21e243d44368e81040e1c4c21d81691106469c44092091ec605740af803d208a01dc2db83fd005252cc9c781c7043e068c9de433b804a085c0f7833b07c24a441f84409849e56e2203ce1f1bfe3892202c75f23e5100e9838e3287e3) (ReplayFast.packedGroup 6 0x1ec43f483d7224d016e0f9841f003e4a445638667006e085c088843b00b5044671180351cc5016e3338111006a082c775805b28a9082e0d0857304160aea088cee31ab22364051843124ca3d3c8de8c410222402c00d81ff019a0524114421783e6107c00f9291158e00dc10b8435086e10ec1b18cb30226121446c80a3086238f403e81d10e4e148c123815303063a3cab38e891ad2123c26688810a2a12843f4421783e6107c00f9291158e00dc24688812412468ca998271132632cc7138e89014610c42d491bd1882044400d8e73042e0332138d2651326389a10bc4a102c507ce9488217132654cc74341638ebe38543cd41518a7607c201bc41f003e05a40b18151006e4e1c75a4163883e007c992841f003e05a49488151006e4e1c7458e6d006a058c7184151a522107c00f803702a2264c7468169821e02ac620855882a3107c00f9325006e4a4420f801f02a205a421a843703e609c40518a8b00fa091c0e28e8e83e70b340f98e62859b01dc32483fd221e1f6487891a304f621fcadd848f066a56dc101824729f909c621a836303e7043c05581819882110a0b4d2910cce107c00f83fd091a036c443882b030205a446c80a3006a38f403e8f4f1cfa4aac123933c830306841384169a522107c00f81692a963b8a0b4c48d1102468cadd89931c4e3bcc0558c4082a300dc948841f003e054421a84371d0e402454580ab00fa240c7838247042a232a0a8c6490cce0ff4246887f02d2054446c8035059a3a1caab91ed210d05a6246887f21e2443caa59008806f107c00f9325006d0546aa58f06806f4a440f99387030200dc01a9533201d00de9c381f32522060401b843b083e007c0d08cfd2a66403c77785e52a4651943eb8861064a43c443690f524b205a474080e302a223820c0c43b083e007c1fe818111b200d416780db2a663d3a167d5332011060621d848d1106469c4408863006e107c00f81a107fa060406d82712a663af4a9b8ee2830310ec246887f10da05a444191a71102218c1678ee91e0e00ac20784111e0231a437a8180859f10ec246887f21e24c0410bc993201107ce9c3841f003e4a440f982cf11b2028c03e930704c600d40908f751502052410b42cf883e007ca999325087640ac8068d751ae23bb4167848c83e74e1c948841f003e425486781f31a3a3cca0f9ce17034207cca3c85b521b10d8e21b843b1c4d0cee22894d2859b3b1c01a8f7084c700d484442278eae1ed20aac2991bfe0552101c3f31c790776015911682ab403c6859046827f11e4239908881cf51e402dc88110c6548a00fc01f00b60772035c0a1040640ba02dc05b0716021c03084bd22522fd4035825d0166114408b810702ce12d409f84e7167e22d428a806d8e2e18d43138d1f249901ae894808708ee2b8c25e8451022e041c9b784b509ce2cc428a405b804a016c4c9838b257e12f403580e700da4cfc0aa406d897a31b41c2847703164fdc03681d3a47e3b8a0c5c5b1091e48ec93d41559de648fc73940e79e1248fc744406b98da11dc014953327ee10ec8058ee31e9e16c4a8d829102b614a493c888101ea1fc4486405b80d61a1c01284bd17ea41b402d80e70bde062c9298117272e041c6e5812126de12d400d8451026e139c11388e7209e145459f88b50c4e347a073d06d097a00f40128437208a039c7578117020e0cec22884b50b4e139c28840e7a0da2fd489484bd010e508c0598117020e12d413184e708a2145202dc08720da12f4636819717ea44a402980b304c20b0c12e80bb00b60d8c0ab8145164501ae166806102aa01ac95f85ef1b963a2c785845101cd01ae21d803700d5055689480a528460552035c0532252009403080b320da4afc0e9908f201a16c4035438b88ee0e1e3308314859b009402d906d17ea44a425e847700c20b342288117272e041c0b3936f096a008427388e70a2a15bc59f87170e4a18c431385d725250b361669423014a38c202dc6870a8a016c2d883a0859b01842ea80b303a7195435881d3090a52d2163d33f1c4907760ee801f058e0094166838b00ee12f41c3438b807a4afc8368351a0864242166c2cd06a212f4636838b070f2fd4123864908ee0ff4a2485a7070e123a1c5c079257e0e121c3c8812346035428d90e2870b3b0491f8e3c86a354cc69e92a51102468c32484bd17ea31b487182470a3654d406a85d900f24b0c7a742cda2520d44052923f059a54cc95f8e8c86a34afc78642cda57e403a163c99303b907be2ea912883bb007c01281dd06a20b1c0f78477070a062c1c393f305990e1e136910f0fbe20ac637933f01750e1621d84891a7a0b321b1d2bf1ee90b1e0ee802508ee0b1c9f98545074600b421b803d208a3abc2df94f5086e136ca3c815711020e1472342c7804a07741b1802d02c610dc01e9045206216fc163843709b651e40ab88811eb20e16431910686c70cec2dd90d886a317bc00f433b886e00f4822802d09b651e4033815d110221fc43190f110da103c20890f5293a177c10388b922c2180212ac0b3225107762f7802517ea07740aa930704aa48fc0c54255859a10ec01b8255042d0b3695f900c84ab17f43e7812a83df4afc84a41dd9a3a094c12b8eed01765484443882b209604ac10a8e31032711440b3418ba57e3a2a0aad2bf1e1504ae10e904a821b))) (q (ReplayFast.packedGroup 6 0xd40748035218200fc84790871f86007c83a85b7049654a48488649091e342c44081ad00ea095c7b989bb04f500fe860803f046211fc0258441085e438430f81b10b8e3acc10e8bde8463007c857406f84964aea01fc44f007e02841188b2d00de009427f801f214a16dc5724039807220ac46e8814890f3f0c21e8e58885310a48434485a48a51da238cdff06c911b6a1584698fc20fc2100c02b0401119e2dd8157150a5242232d48f0049118e6ff83e088c33eac3c9874503e1116e247888710fe237443c86968887051458f438d88fe012c3c085af10fe0e3461a887904ca17ec8c594a908650e3623f804b0b5e1e04443887f186a237443c85fb258210cc22a838c8877007c802442b9d12092458b4429887a3a9a213c1b32601016e02d8880841357d41044339a9ce0ce4a50442589ba10aa211c3fb15410e8e2da85af210d0bd62a283a2844f051c11341dd887a07720d7c1af05e907de22281f6884310f43eb439f88fe0e7a09fc477027d0e461c88c0c882f1c549e2441580ee14ca099c44502650c6e38a8c7a85eb0c6c17a43f9888a14c20fbd29d03ed05ce389817287ef110420b43f38636129a1f8c07727c9070e84d81c320e50ee68aa83b90d4d0f6e0128fca859b404c77282cd1f3d03ae07584e687af4e7c2c343c387b60f0c1eb95cb1fb10f860bf95991da90f7e1ef8f091f86055c7b943df82fe3b440ad8ec087b706c4af48fde87af16cc2d58fd6878716ec64c85af1fc10f0647485b12b410c4e5a793cf06250efe26180d287670f4463841c1838203021aecaaf1b0e0d741b58aac87530f0c1df86aa874f2dd459e836f16c109fe2d88e56836309fc0d843a38b6e558a1d0cdff1ed905be19b816e873f012c65184f108650dee2db837a84131714104417982f2122a1cdc39301150e5e2fe8393805e506a1c6c4cd0b0d0896a0d804d04490e162668435093908965a782250e4e30f21b1c14922410d7e229907a86ab16d474d433782d616a46cd416f887a0fec014803100ee16a4a2a8d9b1102220c0b6816f10c6469c5d084112966128c10f821903d2363a19ac807100a1fc487893ba864b05842d8858886432a1c22942cf8b7616c485742cda02a2c247a842c9a02a35ec7a842bb86be04d213ad121299509c614888b7237a439490a4227807a089a134c39704e905fe0b0817e84c702fc9b5422d830a1e42114c3d90b7206ea113c15704e5009e05f80268263000c086920b1f41040e08181308447482422b42178a3a16a447e420b8a4636ba0a8c65902a1032668f80c90d49082623a84bd10b60242103c26924b1012601e81a10ae601220f9d5a7091d0766a48909283ab21fc1bc41d1a5ce0732061c03d21e221b404580c324b107262d78e8e838316bc805419b84c63c9a0c0c779170905d628e85a9249630ba088cc031dd9043e05194de82070cf480840fba60e389201bc5b70049007e01b8209003d038e8f091ef18da02fc29b8bf5225211dc95c8c4303820724065819b25ae4ba401382ff00a1007e00f803723c2029e23b933f0121007e20f801e812305d4034c355235a0242033c30f1d1d016e43183928087092c39a404184fa404487286a6806f107c00f8043021e02ac088841f003e010c989847908be11640558cf700b62a5c01b80671b9604fc02080e31e15010602081d080cf107c00f8043262611e422f84590156043c02d803716d2029c03480671666006c06684a117a101a667d8a970b4e077c0eb83b500d1019e5b48cfb152e02ac5808451005e042c03385fb1a3d029e020833680d311440854043883e007c992804300b610dc21d93870751010e9c380a7008600f403b805b006e107c00f83fd030207540818eaf0b521474a2a832100d2019c440887f1c8e054c2fd884121e244c4a8b864721ea118c22e826501f61aba081c5732266391c291952100ee1a1c1fe888110fe2104878886d24b243d42b8949d040e173430088c3112e040c5e841d583421a1ca90807705910606053805b1d5223cc81540a7a70e0604021805b075201dc02d80370d0e107c00f81a12522403409080a705921f2ca2a8661251e423a0e8c87f18ae122a0c0d38700b60f7a021c05b083e007c0218437087606045688c3b1d15060694883628087016c02181d1287e00d40c041d1883e007c051804300b64e1c0c0ceed11e638c2021c05b152e00dc20f801f0086121446c80a315a230ec131829505263dd403f81211b963a2c99c852308be07440a98183211e16a4a2a887f10da21e4740858b0bf654aa021c48d1106469c9488ee3014e389a020c10f21e221b45f7925921ea15c4599815304ca17ec00d80410086075435789590195044621a818080b7107c00f816900b5038e9b9822d1cf9016e20f801f264a00dc20f801f252207cc02d803d01c610dc21d8e630226044474485a9185e220443f9209234643c49a78203041638f2088c6610b860e9c01e888710fe226c878886d24b243d40a9826503b2109c1e2877f1d1e16d411340e380b607cc20f801f252200dc07181111326398a088c037083e007c0d0822300ee1a1c16440e3807a1234a308881110e21fc132889b21e221b42b8949d0bf654cc4c9925901c6468c904803d0cc2092c0888e890b524d3c1018e3d0226082e6bb8162822315cc24086af1d1e1dfc2da87570f6a) (q (ReplayFast.packedGroup 6 0xd40d243d7804a353417c947b1fe50eae0bf8088874351ec79b40c9819243121cfc3cf1511032601f8035009203247918fdf02c24cfc00183f502620e7c0cb84431f190e7e0d28048870b14a40a283350b3d0c8e32482a0824b565c96940c9807e00d47918125009211dc752803107f6092c47d821d086a4ed425690c7120e182c23e8f671f1a21f432380c8860f0c1c18280510645049695c8049a5220124092909686d31f241c29044847351ec84a41258092434401a8049007e08e41b481250baa0e7c718843d003e384c78b439f803e16a47f881611b363a5c1cf81011d690e7e222941b14fa1272092c239003e0da401f80350092049476d8f17008a112423881971d92056c0a38b22824b0da401f82390092049425341018202123a092d47b088e01142d4880f042a04942388c2f10fe344487882a71f2904960928fef091e09b4ace4369807e08e401a804906d23cd42d48eb7005610f419b8ac505d2103c1d58f9686d308e40248e1b094d09c69f191ca84734314024d29106d20124846410b9e06342c58480ab874240f2024c03f00920da494880ab08c630bc43f810b04e208e414883d6847314742d4842b088a0e7c11c8c6287af30bc43f8879110e20ac2d48e8d049608741518265088a0b4a138c01f20f5042e00f810b185e21fc43c90f1110e20ac44091a30a3a16a426a83d704e1118e617887f003e1474231808701423604498892f29561262231cc2f1102468c43f801f0a3a16a4085947b04e2126cadd824b097d09c620a8fc71a162c248238dff1eed042e012810b1a1640f2055c03f0a3a01242d48369252230bc440888710fe468c41584630156132c26a80a304e251b4498892f04ca23f442e8e8c89ab389c125821d0546099493f8f0d081212fe25f82571de5132e00f8f0311b2028c1388f6d126214ac83c40ab803e14742d480ab126224bc47e84ab8932126e6c0947b1e19126683c95011e05118e024801f06d24a4483d803f185e21fc28e841510f243c4948909907af14742d486612482182c23e82650d4a022c3bf802f07ad105e23e95c086d3012423183692a9a3ab21b4c463006a012401f849900a6092c2f2849b28f60da424792bb110221fc7948fe51c1e468c4318879175e19cc96984550c9a192c37884170649126e2f2802d0496007c7e68f130b62535c8218161175e220443f8889001a11548d1881110c621e440681f903fa0c9433992d304360fcc1ea81b88933007c70d90aa88c7012401f8c2f1102218c8d1824b0bca4b4c339855508c63782234d54d1d35118e12b8b448217009400f82571bfe065c0858ec30496056c5ce410b82c2042a148c66105224902138c0a311b231041384049a522012484243e18a32126c28b4049a17600d4791804907c2175401a803f08c63f7a0b6c16d0161118e2108161000637fc24c4429816a48b2202c3fb08d24c021f0c0351e4601241f08003080a095c01f80770a3a50f422290c70cc2182c23e90f90d4a455412144059d4a4fb485143e1807e147403b83fb15924a440248ea5218e4fb447d8661214610d4920860b08fa506c12f828f0d4a006c089879726ee1b64214435d9b464b4a024d291210a00fc024835d006a3c6c70d8fd728f642e425591a5054d0d76024803506ba00fa1d4c3fb07c10d7670d835d28f60ea21f0c469054d0ea603b851d287a431a024d0bb0092428a077c7d90119012601f803501de01241aec51d1daa16b412585e5023a000c12b8dff08c60ea208ec405238e4f32024c04904ae37fc0cb83e10217092c5ce4049800611447ef814b009103be08e80ab007e147401a83fb1c06381479184c90bca431c62080031bc21de457584511206042c265861f01de31dc1dc835c8937126c07544c988d2443a25fc9bb137223f2255cdb12171121e2438414847317ec26682388953007c85344a7803e42ca12cc031043a010c12c43698b5216c47f28d3b06d23b5a24cc1971521124e20e92b10ad5121e86d858328550b969e682e502c510ae5248a4b295509fe2d4827e85a7318c169918a88430584ab943a9832e2e721d2c3cf101508e643c887b1675046e44f811a84671aa41d4914c8463025c3b141f1847208ccaf781f0807f00fc06041b1888a182c61e863b042a1764210403fa1aa06c4118803f21820e942158eb31e62424c61590d688570e94215941b005e3cc416b85bd28c110ae00f8e9520ea06a447d44298bf218ec881863e874b007c70d90ae836306c4118d0c1152608c2003d3cd1032001a16bd093087a3aca0d8c035212500e6443803910fd00fe060803f21a903a60d28f90807f43040d880e9007e0b5c05992bf04962a941d28429090e09b45558233056a2b040d682d905f210aa243d0912a9a3ac2214cf092a9a38ba1d2c47705b7182c23e866101910b5e95f94591e620e9484985e5005a0be46d882d705b6576a1d2d47b21ad06c611890c081d343540d890c1007e03a41d280b30852121c7094429888a2b5421485b70b8e2b921d2c3a51fd90be612582f8874b430401f80e928f606c41d2444f84da41221d2c24b089e124c2db8e07210e0e9479244938496123c95d8881110e21fc2f291a3105623747848dc3102a56da227cf2f21962c2468580751f2506c6860803f152603a6012801f214a42b478a8d0b035a2c246ff8f7e807f) (ReplayFast.packedGroup 6 0x111463184cd0a2e4f5211dd00b039a3e742228c63099a08ec0a993db0a2f22b444285028477012c11d918a86f30e34a48423baa2e08ec01341cda01614742d4900f08fe012c0518c3b201a192446d8781018106ce948806703663b8c018847d0c161114a9c849d2016133433081cc83674a440338ee303663e742db851706f2054c370437989e63d3c68883788a2f3e7477180310713410c80541b380ce4a4480781b31ab209a442841b380ce3b8c28b8067201616a47718113071206cc7a7438980ce545c898958108ba0214123838903fe4e1c806848f0ebe358228bc153246643c40ea45118296052406e436186c2539a286d0cd1eb514165848f5a846f08dc95d41cd8b52147428281cc8a17182c284c4cd0a0b43c443c808b0b0e0dd613295ac83170dd40c5443fa1e210fa27dc7810cb913de72e8b091c9112fe07d8e4f161238ea21fc1611b2e0ee2200c5a91d5d0ffe7188e5b1612391a1eed19306d10f160f2823e86a31c6c8c24313a1e24e7427942f3888211ec17984df0b8613140278351030a40e418943998efe481a1bac75702e90da62d493d880cf4a4403341b38366539a1a8c47b0b86137c96391b120d5024e08f8092861f11f421f84c50d6a182c32f8d1f04490ade9c38f16853b3fdc23d829c83cf54e41b4406783ce4c9403340f3815e01f2033d3071ca2389c5848e3d0406052c0798e890a3a019a079c01f1d0614f423d833301e63a2a0f3d32503cd0a1e35b8ba683cf4c1c1a883dd0a8a079c06e8523050e153c7d6830f1f910a1e1ee82872bea3f12143c25d1da2037401284fb04ca0a1c247887f21e2539c04284f708be141a111c6490a46123c47e888110fe10041ff920925ca15748a1875d0a09079e1a883dd0a8a0adc1cc854f06ea2c2400f8f751eda098423c86b70cb6079c341801d0e9a505c7b982231f750dd62a2854f06e90e661ee82b70b6e0974afa8f0b1eea00c49fe852302ae051c3ec8335037609cc90483c507310ade2db848f110248248d182b7097e43342048f5e856f16dc247887f0c92007c12e8c45010a117c15b84fb219a0ee41328f6d09ee141ea039416856f16dc247887f0c923b04ac7814725ca25c419e82b7048114163a9884c87bb4c1c1ee8505270e3f12282c50500620f74287904310fe43c4919815317c6541a282c3dd17c63c2a1eed30707b9140e2878c2f004a50647e143dd8d0e007c6ff84ff00620f742879043110221fc8d190f1081248cc81e81ad0a03054c279c47b09e50f767d6824f07b913fe76880f31de513ee0189461011610d43ef90f111ba21fc824850f185e17ec01291851f850d461a88e8d09f3007c4458e82877314742a34351a64a0d421b4c47d077211142624351a60e0d441b4938721290da600f938709f23c2c7e2907706d2423a1a8d30709f63f1c78684f500620d4400f907908f614f4a0b84df00364264a48887f21e2504a27dc4fb09fb222c01243b98d6a182c23e941b044a006c14283b91a3e1a9c2358a7689f74c1c27d90cd003e13f44458f6c89fb007c4458da701e640f227dc01f11163c0a27cc01f270e54e483b436980620da227bcfc31e1243347b944f59f8e3c348668f7689e74ebca0b44f188f611142628850894b071483d43dd838a3f22184c15b0b5a01e41fd84a1094a128c1ee84cd26c24f6c3278651115622cc42a92090fe2203442484572aa60c240dd44ef9b624694a1544ed805a50c2275c3f50ef22dba274d5bb04da234c4168aa8876b1d7c2f292d3076a21a422a9570876b525c96942a7829616b415343b187620ed491442a782c225bc15344e7803e4052156c47b055913863ac875b205512ee3a880c088eb16bc78740ff88ea171407f80c520d2460c25d876689bb44645bf886089b70994ade87ba89b3007c83944d5985e147420a887e88b716bc22d44cb881a4f32264c01f20ed12fe779820b1d81129e13690d289331de41a7877288e3054c97f43bf87fa1322177c2ef077d0f5e773816b1ea50dbe1b781ba879b37fc0ff43af8a5223f210dcdff1e9d062e2d6851d1772062c44e86490a8d062e0b0851d1772052c44e88a721e221e42a3880d27364864046858b0c9a06ec01d947d075e0f32064c03f01810126a3d902c807f4a44064909700924cfc1eb92910192086c01f84711f923de40c583ec88e3561402443d78092478410d804908ee0f5c0649291003e3a3c787907b0496087416d84ad213111a652588fc88c73db4ab59078888715dc6dc442b8b623f220cfd4c1033d0f5e024923f00924cfc10d801f00924ae40649291007e10ac0cb83df1646110ca3d846307ae3f22231ced11de605147604443804a40f40a28f6c8857012495c81a487af3bec84c43a18a5205ac236421ba5224214064c03504363cd4064821b0742007c02484771d6e42cc61582db21b10e8610d80351e6a032400f821b009200fc95c8ff1216616c4080947b21b1086e1d0821b019200d4aa68e3487430124064821b003e11dc23482db2a9a335417c8eb88437032401a8049007e4ae410d8edf29ae22048d183a087ab09345f48215101d0e8600f8f191b620e8210dc0c9003e012495c803f07ae16c4a6b81012086220400680010016468c3f8881110c610ac1ea947b04363e621eacf830437092c2f281f903fa4b4c296867304360f52215c0492572))))) (q (q (q (ReplayFast.packedGroup 6 0x22040b588631eb2418c20741098032019c07c80630212018c033802b087a2cbc25085c0821307dc00f954d203103e62f7806381f2006403393870baa057401a8063078229e4440807f087a00ac4318411081600d41fd816f1d9a06c475e407f80fe01f422e813c80c700d400f810902a205940318ee52a723bba0b2c035003e10f40b2953905923b920d8d2090b6e148c6bd814704f6523408841658a1a0c9a0a8c0252a723ea2084c43d08160424031954b02210426343843d02120544aa68d7b1f4d03e607c801900ce4e1c0aed54d205503e607c801900ce10f49c3848d1102220c43191a7005610f40ae8165006254dc0b7c1b11eae3424686816e836300c421e83371ad635bc6be903082cb00d400f8ee502262cbc25084c728350576015843d022605940d8815d02a33d640a88f5a836301dc21e83fb066e148c81991ff20610596084815d9926472a07cc01900ce007c9c3803502ba54e480c8ee5003e00c46ad8d5f087a44cc07c8f5082bb00d400f815d20323b940a8901a82bb10f496681c1021300d420583fb02220c9c06d8ebc81f303040b2944c81c302dc26b401984a62fd400c40658b620bc202dc71901c10066983801900b6019400f888b056d0196032801900ce4c94445831a80b7019400c806704d2016c9928031003e4e1c21e810901f2009482290ac8213007c9c3843d00c603e40128d7b1f01016e033805b003103e6305847d0d6a11140d884c5084a1c94665822480b74c9402d40d7aa720092031c02b087a47940a98567246603d43ec8af12395016e27e843d0bca4464107886110ca43c444193d280330194033843d04d2006406b805b1e5e515444080631e664e145f14063887a551202dc063005610f49c280f90d6e016a07cd45523663b62031d3250056007c21e83170b6e46cc440888910c6203420784a12a9a3cb478b8cf519f2111412980f91d92472c92a8dff0212018c05d836702960e9a07cc14702b64f4418440d781f24c9435b802b003e10f40e38a7301ae009207cd325003e10f418b91b31102220c43191a72a9a3c5c271941680330194033843d00624c9400c80f903ba3fac1b0945502ba03720eec031087a35ec8d9904502ba3e4a07cc06717c603e20e3c05b236503e60a88031087a03e46bd91b3208a3e440aec8811586220a07cc1511a8235140b78fe88033019c03293252a9a0064a1180f881af11ec06b40f9887a3fbc6bd8f631ffe3e52038d417004900660338065264a10f4a5d8253087a00ac20885d92a9a01c42b9802b006201dc00f843d07f600642db8d7b1ec646cc174815302ba057c43f888301f2479487881c726463e0404584df088a09bc3968bfc803335146a0801882a301dc015843d07f612348ff8b2f040222042a591a3181256da032c15100ce0194aa68f271e4a10f40f48ed705d607720f4c0af2a962fac793406580ce4c94aa6806482a3019c992954d00ca3c9c35b8261003e3c4c015843d091a080444191a7282e1114017935d17fd035e23c8151071e0cac1994065806201dc015843d07f62cbc246820103d6019443f85d9043e08640f490f10f76125c06b80711c16084c7f1431b806e552211dc4df0b4908de328831a803300c403b802b087a0fec246917d03d60194440887f043e08640f490f1003248cc04580d72b210706015843d165e0194062c4a101ea242a033c067018a08ea033c0c5046e007c80283392a5208dc062833900ce402421d8ee308fa356413483f728360704247887f1ece43c46e49232867308dc0628339087505f62e2890102fa012c23f8ce928da11dc1e384450c1e182410883e9020a52fc39383450a310ce606282370672019c804900f2832402c8f08f9d06f2030219cc0c500ce08dc804843b06724e1c80643399dc600c46ac826907ee0e247ce85c50182402c3338077201e1e042d786b9192a0ce42348fab26b24d0c7a7851b11bd0fde1fc81f686df0e34951430f888211fc237841b083217d4259830e846f4afc11b430f888213141fb8484846f0314033801f15264052062d307018a08dc27c80c5046e019c7438e8d061e0dbc9c38e8a86df389c95a8e511d1216c4324848f208621fc0079557034a38f2187c237018a019c74392b5003e07dc74142c3803e3a0a11bc067018a08dc95f82c285af007c74b42c3803e3a4a11bc0c500ce09a48ca82368563192424792bb110222248d1880d06de19aa11bc30f260e4b7c11b947f1d5108de7558e572a3a08dc1578e78846f093c11b413fa43e238a062c067027e222c9838067018a04fe9488d3d09b103160338269018a04fc9fb414f9bfe4102062ca930a42053c95a80c51e1a4ad47688ec103ee01e478483df032e16c429488fd22522fd41618988829f4ad415880c5834a14dc062847708f6137c2df8d151ece47642e9814e85634ad40fb83df246643c443f848f091a00c4158904329220b5a290cf07264a3f0484580312086421c26f847b088a505c1299185003a17ec28f923327fa054c2798f708a3f19243ef90f111ba21fc3488693091e1dfc13285a7224608fa28bc157274a4ff21a8c35107f106ce3e0801510f9019e03381b30477398c00f8a931cc906ce0d98067039b4a4421d418d88fe063429e918b0d4616920d9c1cd2a5206ca0e6c1b32522019ca0c900b0b5207347ce823b1e9e) (ReplayFast.packedGroup 6 0x16bc3c086b9182504960808033270e007c74b81f7020200cc9c38089053200d400f8e971c6233242e084a1024a0b2c0008b2e820302249c38299006a00cc718826d199a332475481c701b63abc2478101195621fc72d8e4721e250ac8868153005e02fc898802702262ba20e3c033270e022414c8035003e3a5c71881c703aa10d446392cd005e396c6ab910c83ab071c9c38089053200d40198e31091a21fc8788fff2855071e0448033270e0a6401a83ff003e3a5c6668cc910a106e60fb8e288113008c031825d17ea008c6ff80888317461446385fb02ba5004824415d803600bc9ce91e28113071c0dc802300c60974088803307f6024403b81d5086a022472b8e4302ba070c1d78ea682bb007c0ee8e92811300cc08881d5086a06e40488077038e192400f83fb03a20574ac785b70a1e38fc72288fd110e21fc463847b230a137c28d88dd21e200bc2fd808918b61a420aec03302220fec9c38687031621fc0ae41d5aa96071a048c0330d0e4e1c1fd8e21012238b20e3c1c700460b7403141c7804637fc9c380331d5204440dc83fe838709fc1bd8ea681c3563c71f403380320a649c380330baa5534019843d091a220c8d3887f10f2220414c8c2b08160384894819a81c300d476d801f1e2e080421e802b165e1bd443183fb0b6e128c0708ec92a8201fa070ccf919ea3c5c3f8827b028e193c32888b11122070c796852d01c24f520e1c57309be134c2228acc806710f40158b2f091a220c8d3888710562204100801f185655344088299006a102c6fa8f170066066c250802b1b1900ce67c8cf503421bd425083fb0946044c8e580d3019a3b2400d8021017a09ec323864f0ca222c43f380330176095c176809b010a090c22c8347088a084421741c184da01dc00f83fb091a0b2c8ff84e5110e000401d88dd22fa2cbc86d85e10bb6305424a8cb6837f0f74a2a405d886a231c12d805c83734c1c03140fd9c9e06b477d8e2480bb196c00e804f04864e2ca934033843a09242fe82a900ba00cc1e580fc83630874154418b9cba03742958e5a82cb37fc71f40db88023aa2049c0931971008e0318d3d004501ce00f927080470444031801900ce09a40118073003e3a4c0f38eab260e38b473c8be31d5203ec8f281530c92007c749813d03622322039c0230222018c039930701f501ce033801900c6044401180db270e1de427e801f260e01cc129814b02ca1d7c0b7c24f169105960a591e502a6484c00e9387003e3a5ca4f816481b7008c0888063260e036c07dc0bf27ee11748988efd2701036e0e0826900ce006403181110046036c98380fb1cfe052c669801f1d3202fc8f2828302a64d7c0b2843502dd03ee0e0826900ce006403181110046036c2db930723ca054c07d814b031503ee00f80fb1cea123c43f81b1a1e2071c044418b817e4d7c8f2815305060594129808508b2054c2db801f03163a5c2f282b0831710d4262816f82de461424f84c3259d05bea2d8cb882cb16dc8d9888111124824431880d037203d48e584a125d6103c71880011795036e9838e2100ee009472e83fb04a64e1c72d864903a2396423d954b086a13cc46384df230a054c0df4073911639d2011c0190222018c0338073260e102c1fd801f02ca008c06d8e431d52070c75380790a5209fc44588fd1d55036e983801f03aa036c27e9271161238ec64f8c9b1c8a062c72340db81b6008a048ce1f1c62563c719402383aa008c048837b2ad205bc3af833082df393c71d8d7b01f50596129930703aa0fec32d81b108f20decab4816502de387c03b82871f7505be23c837b02ca55a435b8079174e3eea0b2d5691c42037472c86b722421a0c44e8b048123395c7218ea7012221fca8d407380320444031806703820594039930701b501ce129807281b707540d8816f01b639247198b091cb9036e17a815d0c92220425f920923461d7c06d856082df02ec7238e5b1c6205bc75b41dd82ae11ec26f88c7230a06fe00e802f0bf6147c0444165a60e05940114073890201cc808416583aa06c417a81650eae513425f8881110e21fc4449209113643c440685610416037470f83d3243206fc1ce87b883ab075473c8e57028a390a0eac51106e2393a0e3c02f282d0706a118062836339e472b8e431c5a3ab40b7c3d308cd059672f8e351af6392a0aec2f5091d05460f98e2c827b093c9874125886a0d42088d32500c503fea9c8e3e81b7103433540919d4e448471640638032024471c8dff00c6019c07f80db03dd03fe00c80911c72018c23b8067003e39942e2920120d212843a680ff1cda042604b85e5024903fe00c8ca900c6024471c826901fd0246031933f00c644a404880670baa036e2f780628123018c89480a30246018c23b809080c70064734806707f6007c7329387006a39b4711807700c639ac2d4851d185e074447e887f0c8e39bc23e80db086a241c24e860b01f300bc28440dba2ce019a031c0191c46007c7328063086a231ca9c802f1cde192406d8e4d206a143c71c831310fd036e00c801f1cca231c01784df08f6019c1fd85c30e660752031c019003e399403380631c724b3472695472365018e00c801f1cca019c1fd80db2a7239ba00cc0630032019c07c803504aa019c00c80f902120304031954d08ee00ac21e840b022240c42d7848b1b36)) (q (ReplayFast.packedGroup 6 0xfc1e8878108c21e2463c80a329d1008e5498087270e006403382990336011c84a802300c7423c0318c2e80474e1c0438022811316a42db8fc280c7048414c806280e710d4a664063a11e0e3401f404782420a4478540338532048484785af007d008e00c94191e15006600f8073003200cc011933f1ce9008e0118063003e022400c80332ada123c44091a31d3609343a840338066506c017801b088a43e423e808900e611dc02380190cc20cb40b1933f17ce14d43ec90f1264e468c43f8247091e027406b8eb320860d2472f40d78ea2018a044c07308ee0e1c019c073267e018c0118033003239fc12680891d6217941a68eb8811300cc00c801f1d3201cc06d81f680c7011c00f801900664e1c75a8e9700c6396c07c80891d5d018e00c8033270e3ad4023801f1d2e182c0318eaf1d6e16bc247887f21e2035c023938700c6006475780331d6a3adc2d7848f10fe43c400f839b1d2d035e0ba807308ee006401993871d6a011c00f8e9708fa0994330832d17ce1abc28d8e470efe05ac0bc4063a70e006400f8e97199a33241fc80728047008c03182dd00e502261c9904280e701cc00c80470112395c06b8ea7003e3a4c0198eab01fa10d4483802f2085035e00c8073003e3a4c01995be80e701cc00c808901ae070c02380ff091e21fc878811101fa10dc21a81251a162c2409a81651ce904d68788163008d04960238163004903fe023806301fe049401180fd086e00646d3888b161238fa092c6b50032022406b81c300c2011c04380251cb2079c2e3819702fe2f0207fc0231bfe011c0198019011213da06bc125022201cc02380fd086e022400c80d71a162c2407f8dff204d04460398089008e00640198e5d1a162c240888e7e824b0494011806301fa10dc04480470032369c27e8b0901fd049601180fd086e10d40448047003200cc72e8e99118e00bc81a81119bfe3922044c047003200cc00f80891d563a4c07e84352a72559c247887f020343c40b1408980e6040407e8089091e220490491a3026a044400f80191d2a4ed40928c30826b0444080813501fa011c044848f10fe43c40bac43502c711f4330941b0c1643e4017808b04ca184a09ac073003200cc75885a9185e220490491a301fa04d47248dff1cfe132c0b14135985e21fc87888810fe2011c03b83fb03a2191c28e8019006605ac6558363269e099473f800b04ae489409a410181fa040400c8111003e01cc8998e3f0a464ed42da875708a6220490491a30aae04962068ddc820354e406d40fdaa9601ca06dc01f003200cc6688cd310a23a62039d38700323aa407c80db008e4e1c07c80191d5e30bc43f807707f60744323851d003e3a5c01980731d6903e600c9387003e3a5c01995391d69022600c956680e711f4305941b088a03e424e4047a70e011c14c80350032022471680731c5e38c40198e33003e38a423e860b1c6a16bc5fa848f048e220444391a31056226c04882c681134e1c0238299006a00640398e2f1c6238d43ab80891c4205d46858147080d02269c38019008e0a6401a8e31006638cc03980891c6a10dc7148e2f2836006c6178881241230c4250883081134e1c0238299006a00640398e2f22ce38c2039d3870032011c14c8035003e38a401995391c65011e00c8063004609a4044807304ba011a044c063003200cc201401980324e0c044406585e201942dd8f3081c316dc2d88f2481231d641e8866f054a1ed43238374811355349c38019053200d400f843d00660adc799848d1106469c1cb4033a70e022414c81250baa44a4048807701120a649c38035024a0384080803307f6070c24788fd110e21fc46e90f121b650ac2c18ea71cb213a4ab48dff01f902460448299270e04942ea91290121049604481010c9206e40c5812501120384080803305f213bc64d816b198506e60928089020200cc0dc81c106e632fc1268575261a3ab20e0c08901c2040401984d519860c7c03a41b981120494070810100660fec0dc8ea70742390a0dcc089024a01dc0708101006655a4a1e4125a70e022414c803501c200cc71781010c920fec0928e2d0372387c0c5c5c5031648020dcc079025314a4a1e41258c92074461780791102101c8d195ba81c3022409480e1024a007c080803303ee071a094c08905324e1c09280e1006a007c01981b881c30224092801f020200cc04880e1025210d40a88cb51d260c7c6ff8e7482530384092809102020224136801f00661a1c24684e510fe1c4c87881c12856140465a40e1824a0244044801f020200cc1fd8129086a054401280e11d2502460448299270e00d408080330122388471681231a16101a092c0890202192409285c103171284150412582020224019812504da007c0ea81dd086a062c0e341dd83aa0224092801f04da040401984e50e2607049668cb483ab0224092801f020200cc094843502a2071e65a82f882a3231c8c2802f0bf64434a00844e825302241368077020200cc1fd848d059647fc272888110fe002c38987f121e20704a1582d9197e326c0949332824b4e1c0448299006a00cc0928e1f259a007c7144125a70e022414c8035006638b408083fb0a5621fc0a84101a70e022414c8035006638c40928eaf02023bec72d4101a70e00cc0928eaf0202022414c80351c6209b42e28eb70d0e) (q (ReplayFast.packedGroup 6 0x5ac00582650575027600c805700123a1c0198e270032015c004848f10fe01d4044d5391d1901d600c800900ae32b40118067063e105429182028067015c00c80091d0e00cc03a80890146466a044c0330146008c00c805700123a343248e890a3a11fc02580670532199c480946d11b6054c1328781019225a42668369037e22bc21a88dd0442328a03ac04b00ae00640048e87008e00ce02b8009004600640338e510066389c58481428067015c00c80670012394401180751d1230bc685888110fe00cc90487f110f2080c0a395d10f0e1ab4aa9407588fe015c00c80091ca2008c0198e8d253a137c21a884f092206344408e3d24120f92019c0570032019c0048e511962008c2478d0b110221fc3f880330405015e5498009003e015c74980230032019c03a8e951a8639d41268e9b0f160d3203ac009003e015c74986890012007c65a80230032019c74c80571d2601d42d38089004a34c471485a3048e15d425c8492811301d4004801f2a1d01d6004801f1d32008c02b8e930032019c99f8e75049a1e2c95d4057803e00241aa801f001203e46a18e748067051c019403f910e21fc46e8037a1e2121a019c64900f235e4111815925c5005e13285fb09c9002601b801900ce007c0118299007e4a4400490751e0641ec2d7848f110e21fc41590f129ce3db46ff903d29b2087415f4009888a4a4401f80370012182c23e941b21f200bc00b801900ce008c125821d245e09940fd40178032019c0118f091e1e092c10e85af091e220444391a31056226c151809104ca04047794009a52200fc01b801900ce008c03a80090062410c00b824b043a12b47e385c50046006403382990cce1ae484c85af2a3e301c5ef82571afe0db41d99046802f01d4011801900ce00c4821824b043a12b49178cfd1ba20274133888710fe220c41590f1234e0aa4919816d00ad002601b803f252201d400c80671e1a08740048f0708ea008c00c806704963c3424792bb1102221c2ec91a3105648ac1548f0f08ee339c671930d07b23bcc3b88ed0801300640118067043a00a41258ce119ca16a428e8c2f038a4aec0198881110e21fc44185e304d6468c408882b0012469c20482a900ae3bcc6ff8ec100f2005c2954075804600640338f0916ce424201fd291006e006400f803f20ea01d4839801900ce0874011824b011247840124089803e006403394d7110e20ac06b82a880eb0064033821d0046092c9488037003e00fc83a8c2f110e20ac154907b07b20f44012903d0146310200bc223002e06bc0fa403faa52111400c801f2522110c01b80230cce01d423b80890146043c15a817d007e0b7c04a80f11b05022663184cd0032022405585af085502ae00c848f1102221c43f91a3102220ac055887904ca462c0a9858d0b121c4422a85270a4a02c47e3836f1f9102c62a2801900ce008c125821d1ed619bc336904b05521bbc2ee820c811300647e181d90032019c10e80230496221c41582a907b2424a03ac4452a5200640339291006e008c14c866700ea028ca3682650156221c24783a300c501d600c8067004601d40588fc1049608740448503006621fc132887905a502c663184cd0032019c2d894d7110e21fc415887927aa02ac13282d31ee204ac0a740ab90560064033885d004501d600c80670046421c8488dc31b8e3f0c0448d0b0496087403a80331ee609ac03c8147044500de01b801900ce008c05580b1088a54e48c2941903ee0d442fd8dcf02ee338a058c037232a02ae01b9539015600dc00c8067004602c422280fd006e02c406c80191b9e13c2003c24b000d040612b80ff998e021206cc0b1015600dc00c80670046111406c80fd82a23c1c12581c51e1d036600c80670046422c7e3815509e902c605580370032019c14c8473088202c415684df0b860bcc5b18303052e0a249b840b1806e1104239841b0bda11ec262841900c20ab425740aba83200de83680370032019c00f8023252241cc83c824b094900de1c580370032019c00f802301fa3c0c8398db31b6e00c405581a101fe099c125821d20f6114c443887f110620ac87891a7055248cc02b80d9016103fe00c801f011643c443f835e81570064781806700460f6c81a8d0b015503f600f801900ce008c225830721c2419c2ec8ddb049632bc6f440f980460064033848f1102036e90491a305c900de932801900ce007c01183db00c203e4839803701b6092c10e8319055103e615e906681b7007c06bc3d920f502768458c2f2121018e35c80c88047008c03182d7003e018c0118019288a3a0a031c01900ce007c011938720ee018c5af801f21624c5415b8661003e11cc6f28a9703d9018e00c8067003e008c9c3907716be007c611848d1e2e221c415832f02562b44012404781464162011d387004600645498e8a806756742474023a522008c9c380191e160484033804708ee018c01982db084e4252031c01900ce4e1c01180471b962a5c1fb40479e1642242228047211e00cc617842710fe040484a4047888a087478582992a72505c8c29095003a17ec2568cd7048e010c3238243047e0d1c454403f88fe07c2011d3870032019c011933f1526021c14c819b008e4254a0c8062804700fc5fa8022807f4e1c54b801900ce008c1878477017611fc04382990242011c84a9419211e) (ReplayFast.packedGroup 6 0x51ec6c08ed11dae3b741fd85e504960c8c3b084a106b20372011c00d00020184044800902d20f04011803907f62da407385e51dd23b94a3d8eef2b1e4aec75e8dff012d00e60198ee325c20022011c00902d200946c08ecc801b00040308089001211dc0068023003e00e401f8b692b8a16c4a6b88811112468c431880d28b21794969867309421d34abc804928f63b2c99f927b1dfd0126761933f24f63bd201fc01f0066002424d8ab71e0500e60048061011205a4000800d004600e45b494590bca019495d4039803e0024017923f003e00cc781933f013a3bca017c03300123c246c09074804701840448001001a00cc004819d0b62008c0178b6901ce3d74193402f88ee00cc0048ee300d6403a011c08928b20184019819d0c92008c2f28bae804700cc0e98008801b00240b48033004a51ec6c08ecd1da23b6476e83fb28b20c8c2f286491b621284464955701ba2be49004001807202240308001001a008c01781610b62021c004816904ae37fc0cb824b0b8e2e62017c02329ae22043f8887f2086003c0438033001200bc01f85e51bfe0154a3d8505009100fe0489008805f192421f95571bfe3d52011c077001205a4019802528f6008c0178fe51f8e30bc2f2824b110221fc8d188631bfe19cc96980dd0aaa4482017c033007e1354247802f1f81008e004816900663e747d48fa307f6085a006d33f00030024011841f00c2022401c805f00a6019c2d881612086123c0068001110221fc44491a31022218c8788879101a0234054824b0bca55ec0fe81f925a6115414f832507e606f2054c1ff0bca025c0fe867306ee0dac0dd40678012008ca3d8061011200e402f816900ce3ee47d4824d0bca0d347f9406780c2022401c805f00ce179404b92ba80cf0024011947b00c2022401c85af00c500be03b84ef0af250f2011c061011200e402f800902d200942d8848f003e220490491a3005e0fd408685c70ef231cc0338023209a0fb42f28097195d008eada802280cf07fc27080c0805f00240448169004a00e40b080610b62123c444880d110e20ac44091a3208600bc02f9459021a06f407a80670552085489f4067897607fa02fc0330012025c02f947b00ce02a42d8848f0156403c8238421211502ae43f8033007e10fc80440a9801205a40198f9d1a4e3f1c7e0831f1f59019e004805f28f6021c0b4803300ce16c42478889101a02a4807904724f606947bb40a99102468c01f95b703fe1d640604067801205a40198f9d1a4e3f1c18e8fac80bf021c0048169006600942d88067091e007c0548889200a01d4406927b034a3db201cc0610112002402f8039015651ec06b80d901e2432c5848dff1f2503c61fd80770c9203c424788fd1102468c43185e525a636c4335854b205103c600481690b6e03e206cd33f00bd02ae030808900be00e400f90170bca092c99f90af195e429201cc00902d200cc6e1900b1f86092c00f907528f64244136933f210e0c8401c850e80bf01840448009035a02ac02f947b01ae036407890331a16432a078c00902d203c4247850f01f30f0470382f881b3018404480ab0012017ca3d81ad01b2123c44091a317ea091c078875121ad03c644091a30c9204f206cc061011202ac004805f28f6035c2dd806281af00240b48fa51a7e0be47f5405f80c2022405581ad001205a4012801f202e092c16790af091e017c3a840ab835a00240198dc32016025c00f907528f642442ba930d21250276a6b888710560f540044091a1e243ac10d4061a0da0224030809d012200d405585e50012509400f824b016332bc78c40ab801205a4a128025003e2c24685850f1102218c2f2824b25a632bc25080ab1bfe3e0a055c3591ec102460048169284a009404e801f006a3c4c0049425003e376412582f9215242aca488881110e21fc8d187f1105643c4abd875120ba115482682651bfe095c92e8f7d01220cf40ab9186813b0024a1280350bca015600f800902d2009427385b7059a143c4408055079901be2f2806e80c300240b48061006650940128075013a007c6dc959f003e00cc085409d801250940e64091803e3bdc7be4089aab2002203ac03309b101ce36586d70bf2446a033c033003e40f202bc24f0ea1012e8538b091bfe3e02019d2ad0011008e3ac90aa80330f9c95b40179bfe3e42004c0190012015c16180190012015c0258e890392006402b800900963a2400b84770066389c011847d091e21fc330832d21e22f9c747851b1c7a4d3c0b5802f1ad2133420b404b802e11dc25b8022806754a4011c0190012015c01180671d1a00cc744804b1c4e00fc0e4848e8097006402b800900663a24746836f1d1d00ce00c806700ae002474680331c4e09b400b8023053605440a98435236900ce00b8b7b03ed005e00c800900ae3a1c01985a91d12022400c800900ae005c71380671d0e00cc2db8e510b523a249668e3d0a46008c20a807302a1005e00c805700123a1c01985a91d12137c23d85b71ca2008c025929d21fe156c2198435002e3a32019c0570032002474380331c4e027400c805700123a240118067091e21fc03a8e8d21e222043f880ab049a008c00c8067091e22043f8887f21e2015c0048887105601d47468e89015611f444d91a30c16024474740ab8a3a015c00c80091ce6080c12b934f1956)))) (q (q (ReplayFast.packedGroup 6 0xbbc12b85e504962e6c5ce862b0c521db42e8947b0b8e0f820b8c11b040605c406b810f02fa057c0bc417182360afc00180df02e210845dc842d014105c606f800302e2067215fc11b057e16b404381970406171c2ca80a104ae092c5cc42bf810e065c10185c70786095c1068b9882370d6425082bf038206f40dc819b02c216b46ff80030296046c61f42bf822e02fc9bb85c7078612646ff800302620fd41528c72857b021caac806102da019c2d68167032e02ac15dc5c70b29040e129810282cf021c07dc13b01f5041e2e383c3151903ae8948d3d0baa1144036d3970042045c25a84bd01a6041ca688bf502ce239c45a8b3f28f601b40758514856f000c0a58170852f0c2c17141a7890210e40d382970f950a161cc858a803302b400c403f837206f400183cf033600fc0df4171879e01ce001877907ea0a945b74019853209a435a822b08a24a848a0817100e6534c14282d505a20edc00c8c0f0e6e000c15282b70902306c2358382856f171c1e18ae6856b0584abb420d84960672101c20304190ac60568066855b242443042a988ee0c5206dc0db07a249ca152c7590ebe062a151c01b199e2d3a150c3fd00ee20f43238bee853f05a402f429b82d205b214bcb7f08d64442096c45f02590a461fd887c851302fc1d89298850f44d41b3428382ae057e0a395d1113e08a201dc64904da0f3c12683c91552542c412882302c2057c8d190f110f619bc98693c9221a412486d85db00761e3445f860284ff1f64886427590f600da137c0b32252019a128cd430005080688782012855080e0ab82028277311c12880bf290a2fc41a7834b08d614fc13c813b2a2e090c188956084d74e949194267828e145a130c5e5244509266ff8002847309ec3ec8ef6846705a40b242258bca4b4c12787d08447148c20a412d825a08ca110c24f0769086ea9c84f283c7078c9bd421387f601dc3248212842f471c911421397c24b4a107c15323de05fa106c17f02e9080e0b080d68403055c054414d83c20532000c00107ad04c6000813083ff0004aaa41fb80020bda06fc00101bd07de00094bc83eb000465d41f38002430a0f8c001197907be0008d1883db00046fc41eb800237ba001c001000507a60008dea83bb00047ee41d9800237f20eac0011be5074e0008e0483a3000470041cd800237c20e4c0011a71071e0008cee838b000475041c38002427a0e0c001217906fe00090c4837b00047ed41b98002408a0d7c001200d068e0009024833b000480f419b800242da0c6c0011bd9062e00090ba82fb000485a4179800243020bac0011fb105b60008e9e82cb00047424163800242020acc00120e10556000907c82a3000483f414f800242120a1c0011f7d04f60008f04826b00046de412b8002420a092c001217d04860008ea2822b000485c41118002431a087c0012041042e0008fa081fb00047ef40f980023f5a078c0011edd03a60008ec481cf00047c440e180023e2a06cc0011a2d035e0008f86817700047c240b180023e32055c0011c8102a60008f7a814300047a9409d80024282048c001213902260008e9080eb000484d40718002404a037c0011bad01ae00090a280cf000474e406580023a92030c0011ca9017e0008e6680970004790404980023b52022c0011e3900e60008f1a80670004676402f80023c42012c0011c55008e0008f1e803f0004791401780023b9a004c00102d23e82000d387000200240118b69005e05a400f8033004a005c67a8cf91e2e111ca12880f022e3cb410a85b129ae22044439209105651ec82581a301764cfc7938dff1d92051c1848cc4802f00940008009009200e4a12947b267e005c8678b091bfe3e5200bc02f00023bec8648b09002d00e60048049008a0094000802316d200bc1fd80bb088e5094a3d80430072012c1b28f8f1f223e5477885b71b4230fa025c02f000200240118b6902d2012c415888729ae03a201cc02f079e00040ab81452a1600e4253404b98de09b40d28f9480930094000801f00924cfc0254055a3ca02fc29e8efd0312045447a404980020024017829902d2007c05d805509520f3c0a5804880ab0004004801f273241b47c090b3215a05141a04039807200ba024c0bb216600fe3ad84ea807316c4a6b8161247648d2012c009005e05a40008023004a2da476d844928f63fbc136804500e23fa401c8ff0805f00bc004802316d200040448eed003e4064a1290310b6200fca3d9037091e21fc21f933f205500fe0178089000200240118b691dda007c80c9425206216c4223804501760d947ac814504e900e622d8008805f0024017846500124a84017c001001205a47d3402380660004011800902d23f1400f9077284a36048478f0b1df608e2011c0010066002480680ad072a1322006c0dd0a5211b2000c061011200240b48001001a008c01c802f16d200fca6b88812346218c6d8824b0bca4b4c339804928f63ca46858caf0aaa3bfc0648257101e18b45a1404980c200040068023005e002400f8b690bca092c0588f12807f01840048169000200340118039005e2da4070801f00de5712017c00902d200e400f80330956007c01794d710fe092c004816900661a1c324803f0142360403a8d0b207a095c6ff891708c500fe0198f0709fe37fc1ef95871d8100e60198009004a) (q (ReplayFast.packedGroup 6 0x1f648d180570315037e0638113192e05a49c380df038206e40e281ed01ce00c4a7387db234e44242fe81c3086a041a06fc087018e029c0898c9702d203ac06f8103021e073447d84350352041e12f941b21f20a8c14781008207037c01882570cc203f401080b50202090c132833d01162a9c3ec80a11022218c3fd40fd819a032c25082e701fa1794969824b043a205a07ec0a1055a4b4a06fc1ff04ae19840b480f7004202d4080824304ca0cf406f40f78bca017c125816d019a1284435806481d705a40ce8067041a4fb410e88fb006248bc03a843504ca43e408040df82da02ac0b59188818f044c64b8169270e02fc8e5834926ee12842588dff0006031c0e0819b038a07b428e8031005648dc0df85ab0eb6155c451889d086a0bf424e847d0a15031e6ff80030226472c25080bf06920a9408440b9a64a00669c3801880ab0fd40868b1e8033015400c8163028606bc037906d02aa0adc037906d02aa06bc0a181631bfe03c40ab808f82be053a037c1af0286058c043815102c201bc0019573079e055425e958517ea03c40cb8385028a2c7c2d38b23072215aa037c14302a205840d78087049637fc0788197267e05540a382571631015600c814300aa41b40aa806f01e2079c113953902b101be83681550902050c0b191e50a7a4f7c6ff80030652093c0a5875f08be053c3bc80c707a62dbc5a48b8505820aac5e386aa80ab050c04381512ab2059401893c70fb2482407d80f11a7a05542d6826727723314020c0f5016a50ba00cd3870082006402a802b00a601bc0dc81bd043a54e417e8be502a6055c8f280e680df015402985d520da01bc620807a80df015402985d520da02fc8f28153012237fc037877907ea54e41ed8075250e01aa037d53900e10156836805500de039c0dc819b037a055c2918147066a01fe11481be80df0154043806f00c2017c13780ab02ae057c032406f80de042c836807b2a720f6c330824b005a179401e906d01f20fec03b825701fa4ca446488cd21e2204c43290f509da136a037d06d00de01ee06f813100e501bea9c906d093e01bc054807500e20a0c035406f822e0bbc037807b011e095c330807e811f00f433893b90fb2204443185e5049613b203fc0b107b21d5c2f2824b18a256541328215292901ee05080c10ce25024ae8406f831a06740f580bb041a062c91b867104ae179401683d90fb23144408886304ca13b40a6823e80ab021c8f28c47031e062402a8061037a07241ac924d0bca00b425081370826057202ac087188e41b4037819b038a07b408b845100aa000c0a5803e80df47940a99539010e01bc2ea826f011201f492c82570fba000c032920d013101be29e80bf028241b408b9377019637fc144800306521aec9b682a522ee04c45b7807b17f2052c106401980820064037807f037a039c836819b028e148c0ab81d5005600c402983fb0d0e54e417e81c3044e19c48cb820717ca08e43ed80b90e7221c42f38cf105c501fe037906d2a7201fc06e80f907b6148c21c953907b61ad424082a10f6501fea9c807f011e02a2068c0d128b654f482b8b8a811f54e4836807502ae00c403595d12592227203fc17109021ad42b9906d00fe023c00184390d1a169c0d581a6811f10e412e808508be07a203fc439005602ec0ab8671232e44b43ec87db0bc203dc431807e80df47940a980bf2a7201bc04881c280df54e48f28153017e01bc04883da80df1ad4a9c91e50312054c05f906d05320654240808f012201bc081800302961d7c3bc8b8e812300c421c87d524b1023ea9c91e502a641b40b880748033010483695392ab201840e280670112006401e80ab011e2274ae88064811f055c87887ef011e3194132833d04a6497200cc299032a03ac836809123ca062405f86b509020f8c00c81030006052c03285b90eae0602081c6b504ba37340428281025903ae8f286b50b26072a048c01900cd01fe20793c1075901069c380eb0122014c081810700fe021c0cb86b5037a080c0018253111601041ed85e5049e10e45cd861d1729041e029816700fd040e0298dff00fe00c414c8c4504ba06540ba81c9010a0eac22c845f0fb604cc438829707b502460758053020e01fc0438103038203ec101888b012205c62f291968207000c018808702c24f1c3ec87db24121fc443191a702e205cc0738529028a040a0f3c33d04a640420b9c0870062000c9e387d92412218c3ed91a702e22ee469e888b02e505c614c819500a6069405f81e702e20bf49164171977248b421c8074820f014c0b8820500ff021c059810700fe080a102c0530532311412e86b5032a07040e6808508b2117c0998091035207a688887b282e3014c043816102e2041e059912900fe065c0834171a78e1f6c8d387d910c600c4029829905ba311412e86b5032a021422c845f296a04cc6ff817101ce066c17e8429277105c69e387dd115a05840b88173a78e1f6c4388161005600c41fd81e900ea02ec21c951905c6465c43e8bfb099e08140b9428587f64bea0b8c51d0b5a0a12075d38701d5046e38186cf0bf103ae0758087057a046c030816d04de02cc0b0807f032e02ac0a38a748237046c1018171038206f407381b9033614a40a38335056a06fa0b8c0870236065c1018171057e171c1e1813107ea2eda15fc009022e) (ReplayFast.packedGroup 6 0x92c12781a3000631140568bd5024204ac04285e508be465c04e9417088a006c00e804d230a373411f8dad042100160028013a5220002002c04300b207740a3849f03a2076401385e5000a128426192d30442491443080030fde095c6328b43067a4cdc3b640058086009c2f2805903ba055c2918147024607440ec80870026095c03e8b19233a00b44098865000a44641038435013a231ca128cb9003a36b4059402d808601640ee8027114257440884013808601640ee807f01c2004c3ed87f321d5004e001804300fe016401386670a8a004c090955900f5004e0138865223210d4409804300b2077403f80e102ae00b42f28573232e027426f88c716c6006c00e80130fea1f749fe401382ae010c0e881d906fe2eec6328013016e0cf419f81f903fa087410c821f05ce068c39680cf04a62e5c08c86c5047901fe021805903ba009c6ff80030ebe052c03f80d509420884225800081ab010c05f91f901a21794095407f808601640ee8dff0006052c01380030ebe2d6c05f812b0442179425080d0807f094c0138dff000613a4134814b0ebe14f4333854523ca4f7c05f8efd00fe06241a9807d04ca09dc1598343007e4eaca2d87d9094244d49048b6f15fa06d4975407f84a614f424f93df017e3bf41a993f700fe117c9bb81e3275501fe92283c50dc500fea0291e4804f010c9c381ed00b206f46fa8087004e509426f81c5006200f40b183fb088a505c5b1801d007e039c0a38157047209cc323833d048609141298257061a06e40599053073e000a01fc027270e50940e28059037a37fc10d800302a648cc3ee920d013206fa01ec4730539009e9c381c3270e07b402c81bd1bea151401381c5007a37fc001814b007e114412980ad027100f69c38027038a4e1c02c81bd01ce055c2918147066a556403f81b8804f00f41fe8043270e07cc0ea8059037a15cc014802701ce4ff49dc87d90fb602dc43188712522058c21c80c5081e546411c85df046d009e9c380272522058a013d1e5017e009a063c3db028600a4062c4390821024e0ab827b01dd01760a180dd07f609ea02cd38700ba016499281b90c92024c0b4819507f601dc89980a10a4621cc43280c72231020e04181db03be117c0c281e3020902a6127887680bb010c02c932503450166021805903b213c4054405981aa02a414c8043010e016421a91850bf605dc02e80f680b3035498087db234e1f644318093005600c4054840f018a016207bc0a91bea13c206ac169015207d427840a982d2010c04980a9011200f40908077226602ac291827f01aa4e1c0e240a981ee03f421c91330152148c2029387038503f624480f7813a10e447d80eba70e07ca049d291012608ca05cc03101ed024e07585c308b2117402180930b424b1c05c83bd13c903de1368694817305641fe800108f2058c32480f104f61f6405c80af2461024e075847902c62b6c2e191db030a05ec07880f702b2137c222809281ef148c000807701aa1f6499280b881d7010c09580eb104206ba075c233270e2d9c0b140df88f608ea063c4f10331030e28e8de68173000498081ae812f010c0f9930104da071491c90f5038250940e1409184f22afa000c001025501ae0b4812080cb2b44119405795a204aa028d5bb079e496a021d2910001009e0a9809080334e1c0b140078fb22044431835c800300640898687270e00042e180b902d241b464b80270006001c0b181b903360714018802b043a010c27882fd038617f461387cd0fa61f2c3308863113643c443680c3081e53143bf9509037d001e013800320da05a48999387000e08cc0d780f102aa052410e875f035e000c3bc814f15062ce41e88d7f06da2dba003c113192e13c4001906d02d2170c899800700a2015c032814911f6088421a84a124dd01969f680a880af000c05580890292088425080d31662144c28c84cd086a2bbca4e4051800605a40cc8230804f009c11981af006208749c38163049604d408982ef192e127c917826504ae04046f1925c804f044c64b81690b8612049c380270372071401884f105fa070c2fe87cb04ae52c45bf402782260bbc64b906d02d2127c2e1848109e2001c0138257010a11748ed822d00a2015c03585e50496087447d9329119a204c432835c80af00ac018848108722dfc3e588612966103c91682150942006c05e80d30516483a028c07103321372013c3fb00ee017c0f88065011248dc2f2802d04964ca401e88c9119a204c432825709da4b4c3dd84a103c2034c5d584d0800f05a40ce806727da01d2000d3870032044c04380b90002058c0a88233035e00c402b81550a3a001c07881f729ce1f6490487f104960874917826523d203342508c31029d001e000938702c608cc0d7808702d2015c0aa81350226325c05f91cb2b0237fc9af937709620b9c00186e303ca009c131821d06020bfc00380510bb2184202bc5c5097a11dc42d80a680034e1c04380c701be000c05380010382066c073814906c62274acd81be8003000c0b48113012e015c3af80eb0002043c2f2821d2b2a0f440bc4001800603ac043800101fa006c05a80f702921f0207bd3ed283602a2000c0030ebe4e1c05080010292088425080cd0ef2008405e819f164903ae0b6805f015603dc0a485e5016a04fc9e6405782d205f405d806729ce))) (q (ReplayFast.packedGroup 6 0x494c0a8933f007606b2007c009008604940068b67000d0036006800f0012043a006cd3d0019003e836800d8086000408a800d000209a40ce8001001e5564033400f800207ac001800902fa094c0078075282e00f400e81550026099407f4013800e19248ea87d923460a94054400f8002001c001824f001e00a400385e508724592006c00d0d860024000819d02fa07ac07c825d0b8602bc1f58082801b0004006805301da06740f582b104ba020422f809104560cea006cdff000202ec000806702ae068400393fd0fb2218c00685e525a644648cb84a1086a06540048001033a05f40f5804100ea4fdc463845f0036013c04893ab019900360008087055e0552005c5e50fa24b4a004c00b0532002402980430002021c0068115225212f40598c6d014d003600386670086002c14c85730012192405c878100c5002e00380430002002c08a819d0c92003405d93f902aa004c8e584a1002a4bd40c580030eb2089200ac001001a02ec2b981668027000400680bb0ae6021c08980fa801b0004006800fa5220552006c0070086000408a864908460022005c0090062001c02184bd18da34f401381a3002a0282004c00d00020024260844d001e019a004c00d000200240339559033900260068573000e010c03b8087225200fc0d2800f015a00240d180a1035e192429483fb108222ac005400f88ee4fdc02f400d853200342608001010e11cc22693fb00ce09bc07180a6801b0a640218001010e0034033826f024212f408991cb006d003614c8573000e199c000816900de00340b0820f01f10036006800f27320132007c00d00264cfc0074013800e010c0008115002602ea007c0870ae60a640b481970086000c00780e1028a0152006c00707f605a4021800101f2077499f9585001901360008043022a003c1244041800e010c000811509de094c0ce400f800e0f3c007403fa5724ad402f403782d2001c03b80ab025208ca013c001035e4afc0ce40158c920a42009c5290751003e12680071a3609d4411400b979e0302003d387008607cc003825304ae06e4001826d001605a40de80970fbe20ac637400b800e094c0dc8257008600540f9400780022fd40cd4005842e5082000c007264a001c005800f000609746228bd5010a02b422f80131bfe0a641348001004e001407881ef03c602449d5802d09424b4c43488d104c202c2016c0cd01a602f49074027838a039c0138031028e07049dc93a70082502a009c007001e000c62280ad00c200c45ea814307f6000400581bd0c920974042845f00ee17946ff80dd00ba148c43e87d9107a05d4045886104ca141c063400f8016000403b8357001e052c28881bd0c92004c0e7814280271d7c112854d0059003e00580070002151403b800f037a1d7c00980dd0a4619240169291028500b61fd8add0151004e01681bc801f00040098005001e1d7c1ab800b000e15149fb825308e603c412785e51692046c5a1400f8016004c0078007010e02fc07d91e302a648cc3ee920d0132074c003803f0001003e3af80070a8a003c016c0bf06ae094c9af828702dd003e0008005001d004e0058007002655640e240138016009c0e085ad02c24f1c13587d901ea48241388027038205842d693c70fba48340dd8031000e021c073819704e60d6c1298b18801f001caac80aa8017508c003c001001609b40038013001e47940a9808d0fb2468cadd8248801f004c003800b000237fc00195bb001e13a4464827502e9004e003801302d2002c0008dff270e005612c81c48027001c013800b000237fc9c3800303820a9c0de4007801600040038003002656ec00784e91192088c06e4013804e00549c381c0800f0054afa801304ae021422e8d43002a0004005826d0c9200b4003803702a201640a140378016000429183bf0c9209b4003801507f6101413d846d11ae436c3bf803700b20a6a01bc1530406037c1ed402d9a863104afa800b0002035c07880590baa0374a12820107761f6200ac00b000201dc00a87d90fc2468c9c3802d01ce1924add82850006350c078402d80864e1c2b98001001600543ee88ad02d6030c031401584da4c04a159379015605a40bf400b80020054afa8dff1a8606e405081af0c920fec13d800b0fb2042c14f805929ce043a00ac003002a4e1c0dc4015805a000404386490ebe005405080bf006e02cc08b8359239e128411281ae806f00048998113030e043c8e581af0a3a12841094015800219240a48015053e016401881b3021d00560008649010e042c05980150016043c1fe942500e100b60008077287e06e4324802c800b0014005c5230c9208e41f8800b0ff2556a016d43f03723104001875f260a06bc1fd81fb044a02a425088c9107a148c2a680a1017e034200acbb907722272009c0270381003e0b480012b762324878887b082a00dc980910f2856436c28d829b0112054c3bf80de800f024c002c00f002a4ee2000c04301d6010c0028125000e0384043800103ba004c07d81a28003010c00380e11bfe000c3af9325005a061c000402d9b3a0422009c043000e03842108248800f004c0218005024a05ac9c381f3005a4c940218113034601ac12588fb24660874003402d8086001409281230a8a021c0ee81970b5a0aea002c04303b201640ee802700fe03840ab8005048e) (q (ReplayFast.packedGroup 6 0x940ac4001801e00849c38001002a004c0038025088a009c26680230bf64a44008801d001200140a8801b001616ac13284fa8007000c007400980560552001c0150056000c016803c800700ac0019387004a058a001c113005605a400483fd043a092c3338025003a03c403c81550002054428e8011026a2b6c0a7875725e2310409580030ef200a400c8017003e0524180800d209e2ce2007c02d2522003a016d3870049001602b8004800f001c064402b95a20012014c4310009009e6318004804b34740024023878e0012010d5290009007e8de8004803b2364002401ba8da001200cc2950009005e1498004802b47840024013800e1ae2008c0a30009002e0ff817d0a5202ea003d307000b00140098010800b00140098007002a002c0098d3d000d00560098007002a4afc01d40158026001c5fa8019264a005c9c3802327da00a4330825717ce01a2009c01f270e008c00a80170496006410e8013006600040188757003600ec2f28dfb26520074435401ba70e008c00a80170496006410e80130066000401885ab1a86036c001401580264c940194013802a37fc0098005270e008c0d08015055e00ec2f28019005616e42a28039028e57444508865018a00a4a9c80310b8e065c6104015a70e15143bc801500264e1c2a287790342008c00b80b307ea4a1a00ac00307a6052c2dc81a1270e008c3ab8545002a00e405f8b8516de171c29e83b127be53940724015829600149c380230416229442982530cc209f4120833d049e0df2002c005006d002600c8009014600540304009a252002200cc0130049000600c802f0002001401b801b20ce00ea00dc01b00324e1c011802100061d7c00280370b8605a40129325002e0934a9c8029087244cc08980390a46052401384a1019a034c05a82e7223221a443088530fde0e04238812e804f00aca4b92d8804300640028037264a005c6a1803b270e008c0b480252a724fb4014401b803200460038011071600da00cc019030600842e180a3008e50d4a44801b00b6047c0eb40218306170c15c91de803347b40c181a105c20bec18280950d862a8c14c80d903ea08bc10e8b9317a6049c59a4005800a008c12d80052376008a008c0050046001c1628007000a008c104800b80260952002d2910076004400b8d3d000e002c00192f504ba021422f80330bca00bc000813b0122078c01c93ab028e00b425080048017004400b8013004a4a4401d8d3d000e179432483570ebe093c054800b104e233c250843508724474014825301e600cc0a584570062231c00d80d0800b001400f4011a522004401080032b76233440980190066004c012821d049600ec19195a90226368a010c0190066004c012821d0496350c01d83232b5236c400ec8cd0226204c6d14011803200cc00385c508ee004c012821d0496192495f803b07f60c8c04f84a10022512200cc2990026068405980192252001a00cc013004a0a640d080b3043a092c0288c410005005600c8015004a068489480a5270e00540128035257e003a00cc0150011003e020800f004e06bc007801904ae050c1258bf50cce37fc078825702aa051c35c8b448033003c0a1803b003206bc12b8dff267e49b40788155003a49dc0a9808e801f00f40078021097a0552010d3870286000c0a58545079e0a640398162801f003c0a8814300820084078815b035e006401f808f02a900fe0a1800f0082006401f81af02a20084078801502ca09341e781b1028a056c294882510521fc4906812f279606da010c019239603d46368155035e05441d28248801f00ec010800e80834c1c01d4021807649240a180f100820084021800300324e1c0a183cf05320e2c03940438286010414c801500864e1c35c40438286000c1e78b6b0532059460f821d166900860a180f1029e0084013d5f502c50086020958b02aa04d456d803b2ba2229c406823501ea127c0c880cd01a60bbc01080268083051c0a28155007f4cfc001403d801e00ea000c001038d00ee000813c8073000407440378002012a019c001009100c60008044805f00040194029800200ba012c0010049008e0008022803f000400f40178002005a013d24505da0a3404d4015a5c2004e000801f00024e1c011955902d2012400b83d9002a00e43ab801300061de41fa814b16dd004e000801500724e1c01184510026009a00ac0150325009e000955902d2012400b8dff01d2574445288d11bb900560008451002a012c01380390cc20aa403640278002007c22893870046004caac8017049608540b4926b009100560009387004611440099559002e092c10a816900924f24469882d2aea007a009c0010bb21794870813c801f4c1c0d74009800200940048165270e3472006c01b019500260048067001a00049838024801b0004260816d0a3a102c012805f270e0714032841d00c217642d6811d04a10026000802503e207d403384830012048498384c1093e00340e283ef2a590036000805f004a503404483fd001a02ac03c852315920942006c00124920092004c1f503e2419a003c0390003003c000800700860454006800916ce019a004c00f0002062c0068001001e0a640b480f9000e010c08a800902fa509403a910f0fbe20ac136820d20b9003e836800900860494006800f0012001c14d816d02ea) (ReplayFast.packedGroup 0 0x2000c00793870056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40564 : (runProg 6 (evenMask 217) (s40564,get4 s40564 0) p40564).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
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
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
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
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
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
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h18 h38 h39 h56 h70 h74 h78 h85 h104 h108 h116 h128
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u10 := (R u74 Z459 74)
  have u82 := (R u18 Z883 18)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s40564 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,Z7641,(R u1 Z3 1)⟩,⟨Z936,Z4516,Z936,Z936⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5472,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2616 u52 52),(R Z6624 u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u70 (R (R Z296 u66 66) u69 69) 70),Z3690,(R Z7745 u104 104),(R u70 (R (R Z296 u66 66) u69 69) 70)⟩,⟨Z1181,(R (R (R Z4764 u8 8) u56 56) u78 78),Z1181,Z1181⟩,⟨(R u101 Z1998 101),Z5767,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2802,(R Z6838 u128 128),Z2802,Z2802⟩⟩,⟨⟨(R Z590 u44 44),Z3875,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1381 91),Z4935,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2263 108),Z6233,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2976 121),(R Z7127 u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z758,Z4224,Z758,Z758⟩,⟨Z1526,(R Z5172 u78 78),Z1526,Z1526⟩,⟨Z2395,(R Z6492 u128 128),Z2395,Z2395⟩,⟨Z3219,Z7367,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3539,(R Z7662 u104 104),(R u65 Z31 65)⟩,⟨Z1006,(R Z4576 u56 56),Z1006,Z1006⟩,⟨Z1773,Z5601,Z1773,Z1773⟩,⟨(R u116 Z2678 116),Z6733,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u70 Z380 70),Z3745,(R Z7774 u104 104),(R u70 Z380 70)⟩,⟨Z1212,(R Z4802 u8 8),Z1212,Z1212⟩,⟨Z2117,Z5969,Z2117,Z2117⟩,⟨Z2841,(R Z6860 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u108 Z611 108),(R Z4008 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1400 27),(R Z5066 u78 78),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2284 37),Z6302,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R Z3074 u52 52),(R Z7150 u104 104),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z777,Z4288,Z777,Z777⟩,⟨(R u27 Z1558 27),Z5236,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2432,Z6522,Z2432,Z2432⟩,⟨Z3268,(R Z7426 u104 104),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3578,Z7691,(R u65 Z116 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4644,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u116 Z1847 116),(R Z5659 u56 56),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2697 116),(R Z6771 u104 104),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3789,(R (R Z7811 u104 104) u128 128),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1242,(R (R Z4845 u8 8) u56 56),Z1242,Z1242⟩,⟨(R u108 (R u74 Z2158 74) 108),Z6006,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u57 Z2917 57),Z7058,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4068,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨(R Z1469 u21 21),(R Z5095 u78 78),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2322 101),Z6337,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3138 121),(R Z7299 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z808,Z4364,Z808,Z808⟩,⟨(R u91 Z1597 91),(R Z5294 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2465,Z6548,Z2465,Z2465⟩,⟨Z3327,Z7447,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z172,Z3632,Z7720,Z172⟩,⟨(R u70 Z1137 70),Z4700,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u101 Z1894 101),(R Z5713 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6818,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u27 Z529 27),Z3833,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4883 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2203 108),Z6129,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2944 121),Z7107,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z733,(R Z4148 u78 78),Z733,Z733⟩,⟨Z1506,(R Z5138 u78 78),Z1506,Z1506⟩,⟨(R Z2355 u38 38),(R Z6461 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3180,Z7344,Z3180,Z3180⟩⟩,⟨⟨Z830,Z4444,Z830,Z830⟩,⟨Z1634,Z5417,Z1634,Z1634⟩,⟨Z2558,Z6590,Z2558,Z2558⟩,⟨Z3390,Z7474,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3471,Z7646,(R u1 Z8 1)⟩,⟨(R u91 Z967 91),Z4532,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5492,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2623 116),Z6661,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3696,Z7756,(R (R Z322 u8 8) u39 39)⟩,⟨(R u85 Z1186 85),(R Z4773 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R (R Z2032 u38 38) u39 39) u56 56),Z5778,(R (R (R Z2032 u38 38) u39 39) u56 56),(R (R (R Z2032 u38 38) u39 39) u56 56)⟩,⟨Z2817,Z6843,Z2817,Z2817⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z3883,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u91 Z1387 91),Z4989,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2267 108),Z6245,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2980 121),Z7132,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z763,(R Z4239 u56 56),Z763,Z763⟩,⟨Z1531,(R Z5180 u78 78),Z1531,Z1531⟩,⟨(R Z2404 u39 39),(R Z6501 u104 104),(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨Z3231,(R Z7374 u104 104),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3548,Z7673,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u116 Z1033 116),Z4592,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1799,Z5607,Z1799,Z1799⟩,⟨(R u116 Z2684 116),Z6739,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨Z385,Z3750,Z7785,Z385⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4816 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R (R Z2141 u10 10) u44 44),Z5984,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨Z2855,Z6871,Z2855,Z2855⟩⟩,⟨⟨Z622,(R Z4024 u8 8),Z622,Z622⟩,⟨(R u27 Z1404 27),(R Z5074 u78 78),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2291 37),Z6310,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3105,Z7161,Z3105,Z3105⟩⟩,⟨⟨Z783,Z4308,Z783,Z783⟩,⟨(R u27 Z1565 27),Z5242,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2437,Z6526,Z2437,Z2437⟩,⟨Z3276,Z7432,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3593,(R Z7696 u128 128),(R u65 Z126 65)⟩,⟨(R u18 Z1106 18),(R Z4657 u56 56),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u116 Z1854 116),Z5671,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u37 Z2703 37),Z6777,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u74 Z501 74),Z3810,Z7834,(R u74 Z501 74)⟩,⟨Z1246,(R (R Z4855 u8 8) u56 56),Z1246,Z1246⟩,⟨(R u74 Z2162 74),Z6018,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 Z2929 57),Z7065,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z681,Z4088,Z681,Z681⟩,⟨Z1476,(R Z5100 u78 78),Z1476,Z1476⟩,⟨Z2332,Z6341,Z2332,Z2332⟩,⟨(R u121 Z3150 121),Z7305,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z812,Z4384,Z812,Z812⟩,⟨Z1616,Z5327,Z1616,Z1616⟩,⟨(R u57 Z2490 57),Z6558,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3341,(R Z7452 u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z186,Z3639,(R Z7726 u128 128),Z186⟩,⟨Z1156,(R Z4716 u56 56),Z1156,Z1156⟩,⟨(R u101 Z1899 101),Z5724,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2758,Z6823,Z2758,Z2758⟩⟩,⟨⟨(R u91 Z550 91),Z3841,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u18 Z1318 18),(R (R Z4890 u8 8) u56 56),(R u18 Z1318 18),(R u18 Z1318 18)⟩,⟨(R u108 Z2250 108),Z6134,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2948 57),Z7112,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z738,(R Z4161 u78 78),Z738,Z738⟩,⟨Z1512,(R Z5142 u78 78),Z1512,Z1512⟩,⟨(R Z2377 u78 78),Z6470,(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨Z3193,Z7351,Z3193,Z3193⟩⟩,⟨⟨(R u18 Z887 18),Z4460,(R u18 Z887 18),(R u18 Z887 18)⟩,⟨Z1644,Z5436,Z1644,Z1644⟩,⟨(R Z2562 u52 52),(R Z6600 u128 128),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3434,Z7480,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3489,(R Z7651 u128 128),(R u1 Z13 1)⟩,⟨(R u91 Z980 91),Z4548,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1735 u38 38),Z5550,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2632,(R Z6670 u128 128),Z2632,Z2632⟩⟩,⟨⟨Z335,Z3718,Z7761,Z335⟩,⟨(R u85 Z1190 85),(R (R Z4780 u8 8) u56 56),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z5829,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R (R Z2827 u39 39) u56 56),(R Z6848 u104 104),(R (R Z2827 u39 39) u56 56),(R (R Z2827 u39 39) u56 56)⟩⟩,⟨⟨(R u74 Z603 74),(R (R Z3980 u8 8) u78 78),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1392 91),Z5020,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2271 108),Z6254,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7137 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z768,Z4252,Z768,Z768⟩,⟨Z1541,Z5202,Z1541,Z1541⟩,⟨Z2415,Z6509,Z2415,Z2415⟩,⟨Z3257,Z7389,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3564,Z7679,(R u1 Z89 1)⟩,⟨(R u85 Z1069 85),(R Z4608 u56 56),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1815,(R Z5639 u56 56),Z1815,Z1815⟩,⟨(R u116 Z2688 116),Z6745,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z396,Z3756,Z7794,Z396⟩,⟨Z1234,(R Z4828 u8 8),Z1234,Z1234⟩,⟨(R u108 (R u74 Z2147 74) 108),Z5991,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u116 Z2886 116),Z6876,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z642,(R (R Z4035 u8 8) u56 56),Z642,Z642⟩,⟨(R u91 Z1424 91),(R Z5080 u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2304 101),Z6314,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3112 57),(R Z7166 u128 128),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z790,Z4332,Z790,Z790⟩,⟨(R u91 Z1580 91),Z5253,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2444,(R Z6532 u128 128),Z2444,Z2444⟩,⟨(R Z3285 u56 56),(R Z7436 u104 104),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨Z139,Z3602,Z7702,Z139⟩,⟨(R u85 Z1123 85),Z4668,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5694 u56 56),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u37 Z2714 37),Z6783,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R u74 (R Z510 u66 66) 74) u78 78),Z3816,(R Z7841 u128 128),(R (R u74 (R Z510 u66 66) 74) u78 78)⟩,⟨Z1250,(R Z4862 u8 8),Z1250,Z1250⟩,⟨Z2188,Z6022,Z2188,Z2188⟩,⟨(R u121 Z2933 121),Z7072,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z4112,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨(R u85 Z1487 85),(R Z5120 u78 78),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2342,Z6450,Z2342,Z2342⟩,⟨Z3161,Z7334,Z3161,Z3161⟩⟩,⟨⟨Z822,Z4404,Z822,Z822⟩,⟨Z1621,Z5358,Z1621,Z1621⟩,⟨(R u121 Z2523 121),Z6563,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3355,Z7458,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3645,(R Z7733 u104 104),(R Z190 u66 66)⟩,⟨Z1168,Z4732,Z1168,Z1168⟩,⟨(R u101 Z1937 101),(R Z5734 u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2778 u38 38),(R Z6828 u128 128),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u91 Z558 91),Z3860,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1355 u82 82),(R (R Z4900 u8 8) u56 56),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u108 Z2254 108),Z6146,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2952 57),(R Z7117 u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z747,(R (R Z4175 u56 56) u78 78),Z747,Z747⟩,⟨Z1516,(R Z5150 u78 78),Z1516,Z1516⟩,⟨(R Z2381 u78 78),Z6481,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3203,Z7356,Z3203,Z3203⟩⟩,⟨⟨(R u18 Z898 18),Z4476,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R Z1654 u128 128),Z5447,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2578 116),(R Z6612 u104 104),(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3443,(R Z7487 u128 128),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3496,Z7657,(R u1 Z18 1)⟩,⟨(R u18 Z992 18),Z4564,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R Z1760 u66 66),Z5593,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u116 Z2674 116),Z6702,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R Z348 u69 69),Z3724,(R Z7768 u128 128),(R Z348 u69 69)⟩,⟨Z1201,(R Z4787 u8 8),Z1201,Z1201⟩,⟨(R u57 Z2076 57),Z5958,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2834,Z6854,Z2834,Z2834⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z3992 u8 8),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u27 Z1396 27),(R Z5058 u78 78),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2275 108),(R Z6264 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7144 u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z773,Z4272,Z773,Z773⟩,⟨(R Z1550 u78 78),Z5215,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨Z2427,Z6514,Z2427,Z2427⟩,⟨(R Z3262 u128 128),(R Z7397 u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3572,(R Z7686 u128 128),(R u1 Z99 1)⟩,⟨(R u85 Z1077 85),Z4624,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1822,Z5650,Z1822,Z1822⟩,⟨(R u116 Z2693 116),Z6767,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3776,(R Z7806 u104 104),(R u1 Z424 1)⟩,⟨Z1238,(R Z4836 u8 8),Z1238,Z1238⟩,⟨(R u108 Z2154 108),Z5996,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z6883 u128 128),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z660,(R Z4048 u8 8),Z660,Z660⟩,⟨(R u91 Z1428 91),(R Z5086 u78 78),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2313 101),(R Z6320 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3123 57),Z7295,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R Z799 u8 8),(R Z4353 u56 56),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1590 91),Z5265,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2451,Z6536,Z2451,Z2451⟩,⟨(R Z3290 u56 56),Z7442,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3615,(R Z7709 u104 104),(R Z163 u8 8)⟩,⟨(R u85 Z1130 85),Z4684,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1889 101),Z5705,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2734 101),Z6788,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3822,(R Z7852 u128 128),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4866 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2195 u44 44),Z6106,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2939 121),Z7077,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z727,(R Z4127 u78 78),Z727,Z727⟩,⟨Z1501,(R Z5124 u78 78),Z1501,Z1501⟩,⟨(R Z2351 u38 38),Z6456,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3173,Z7340,Z3173,Z3173⟩⟩,⟨⟨(R Z826 u78 78),Z4420,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1626,(R Z5378 u56 56),Z1626,Z1626⟩,⟨Z2541,Z6577,Z2541,Z2541⟩,⟨Z3384,(R Z7463 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3666,Z7739,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1176 85),(R (R Z4755 u8 8) u78 78),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 (R u70 Z1941 70) 101),(R Z5749 u56 56),(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,⟨Z2794,Z6833,Z2794,Z2794⟩⟩,⟨⟨Z582,Z3864,Z582,Z582⟩,⟨(R u27 Z1377 27),(R Z4911 u78 78),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2259 108),Z6159,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2956 57),Z7122,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z753,(R Z4188 u78 78),Z753,Z753⟩,⟨Z1520,(R Z5158 u78 78),Z1520,Z1520⟩,⟨Z2386,Z6485,Z2386,Z2386⟩,⟨(R Z3208 u128 128),(R Z7361 u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u18 Z906 18),(R Z4500 u56 56),(R u18 Z906 18),(R u18 Z906 18)⟩,⟨(R Z1658 u128 128),Z5462,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2592 u82 82),(R Z6620 u104 104),(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨Z3449,(R Z7635 u104 104),Z3449,Z3449⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3465,(R Z7642 u128 128),(R u1 Z4 1)⟩,⟨(R u27 Z941 27),Z4520,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5474,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2618 u52 52),(R (R Z6626 u104 104) u128 128),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R (R u70 (R Z297 u69 69) 70) u78 78),Z3691,(R Z7746 u104 104),(R (R u70 (R Z297 u69 69) 70) u78 78)⟩,⟨Z1182,(R (R Z4766 u8 8) u78 78),Z1182,Z1182⟩,⟨(R u101 Z1999 101),(R Z5770 u56 56),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2803,Z6839,Z2803,Z2803⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z3876,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u91 Z1383 91),Z4979,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2264 108),Z6234,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2977 121),Z7128,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z759,Z4228,Z759,Z759⟩,⟨Z1527,(R Z5175 u78 78),Z1527,Z1527⟩,⟨Z2398,Z6494,Z2398,Z2398⟩,⟨Z3220,(R Z7369 u128 128),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3545,(R Z7664 u104 104),(R u65 Z32 65)⟩,⟨(R Z1014 u52 52),Z4580,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1787 u39 39),Z5602,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u116 Z2679 116),Z6736,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R u70 Z381 70),Z3746,(R (R Z7775 u104 104) u128 128),(R u70 Z381 70)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4807 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2122,Z5970,Z2122,Z2122⟩,⟨Z2850,(R Z6861 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z618,(R Z4012 u8 8),Z618,Z618⟩,⟨(R u27 Z1401 27),(R (R Z5069 u56 56) u78 78),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2285 37),Z6305,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7151 u104 104) u128 128),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z778,Z4292,Z778,Z778⟩,⟨(R u27 Z1559 27),Z5237,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2433,Z6523,Z2433,Z2433⟩,⟨Z3270,Z7428,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3579,Z7692,(R u65 Z117 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4648,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1848,Z5660,Z1848,Z1848⟩,⟨(R u116 Z2698 116),Z6773,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3791,(R Z7815 u104 104),(R u65 Z443 65)⟩,⟨Z1243,(R Z4847 u8 8),Z1243,Z1243⟩,⟨(R u108 (R u74 Z2159 74) 108),Z6009,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u57 Z2919 57),Z7059,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4072,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1470,(R Z5096 u78 78),Z1470,Z1470⟩,⟨Z2325,Z6338,Z2325,Z2325⟩,⟨(R u121 Z3142 121),Z7301,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z809,Z4368,Z809,Z809⟩,⟨(R u91 Z1598 91),Z5295,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u108 Z2468 108),Z6549,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3331,Z7448,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z176,Z3633,(R Z7722 u128 128),Z176⟩,⟨(R u70 Z1141 70),Z4704,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u101 Z1895 101),Z5714,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6819,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u27 Z531 27),Z3835,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4884 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2205 108),Z6130,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2945 121),Z7108,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z734,(R Z4152 u78 78),Z734,Z734⟩,⟨Z1507,(R Z5139 u78 78),Z1507,Z1507⟩,⟨Z2361,(R Z6462 u104 104),Z2361,Z2361⟩,⟨Z3181,(R Z7345 u104 104),Z3181,Z3181⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4448,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1635,Z5431,Z1635,Z1635⟩,⟨(R u18 Z2559 18),Z6591,(R u18 Z2559 18),(R u18 Z2559 18)⟩,⟨Z3403,Z7476,Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3472,Z7647,(R u1 Z9 1)⟩,⟨(R u91 Z971 91),Z4536,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1712,(R Z5504 u56 56),Z1712,Z1712⟩,⟨(R u116 Z2626 116),Z6663,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3708,Z7757,(R (R Z323 u8 8) u39 39)⟩,⟨(R u85 Z1187 85),(R Z4774 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),Z5782,(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,⟨Z2819,Z6845,Z2819,Z2819⟩⟩,⟨⟨Z596,Z3886,Z596,Z596⟩,⟨(R u91 Z1388 91),Z4995,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2268 108),Z6246,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2981 121),Z7134,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z764,(R Z4240 u56 56),Z764,Z764⟩,⟨Z1533,(R Z5181 u78 78),Z1533,Z1533⟩,⟨(R Z2406 u39 39),(R Z6502 u104 104),(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3233,(R Z7375 u104 104),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3550,Z7675,(R u1 Z39 1)⟩,⟨(R u116 Z1034 116),Z4596,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1812,Z5615,Z1812,Z1812⟩,⟨(R u116 Z2685 116),(R Z6740 u104 104),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u70 Z390 70),Z3752,(R Z7786 u128 128),(R u70 Z390 70)⟩,⟨Z1229,(R (R Z4822 u8 8) u56 56),Z1229,Z1229⟩,⟨(R (R Z2143 u10 10) u44 44),Z5986,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨Z2856,Z6872,Z2856,Z2856⟩⟩,⟨⟨Z630,(R Z4028 u8 8),Z630,Z630⟩,⟨(R u91 Z1421 91),(R Z5076 u78 78),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2294 37),Z6311,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z3106 57),(R Z7162 u128 128),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z784,Z4312,Z784,Z784⟩,⟨(R u27 Z1566 27),Z5244,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2438,(R Z6529 u128 128),Z2438,Z2438⟩,⟨Z3277,(R Z7433 u128 128),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3595,(R Z7697 u104 104),(R u65 Z127 65)⟩,⟨(R u18 Z1108 18),(R Z4659 u56 56),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5688,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u37 Z2706 37),(R Z6778 u128 128),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R u74 (R Z506 u66 66) 74) u78 78),Z3811,Z7835,(R (R u74 (R Z506 u66 66) 74) u78 78)⟩,⟨Z1247,(R Z4857 u8 8),Z1247,Z1247⟩,⟨(R u74 Z2163 74),Z6019,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2930 121),Z7066,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z687,Z4096,Z687,Z687⟩,⟨(R u85 Z1481 85),(R Z5108 u78 78),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2335,Z6343,Z2335,Z2335⟩,⟨Z3155,(R Z7306 u128 128),Z3155,Z3155⟩⟩,⟨⟨Z813,Z4388,Z813,Z813⟩,⟨Z1617,Z5341,Z1617,Z1617⟩,⟨(R u57 Z2493 57),Z6560,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3351,(R Z7453 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z187,Z3641,Z7730,Z187⟩,⟨Z1157,(R Z4720 u56 56),Z1157,Z1157⟩,⟨(R u101 Z1901 101),Z5725,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6824,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3854,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1330 u10 10),(R Z4892 u8 8),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2251 108),Z6136,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2949 57),Z7113,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z739,(R Z4164 u78 78),Z739,Z739⟩,⟨Z1513,(R (R Z5144 u56 56) u78 78),Z1513,Z1513⟩,⟨(R Z2378 u78 78),Z6473,(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨Z3194,(R Z7352 u128 128),Z3194,Z3194⟩⟩,⟨⟨(R u18 Z890 18),Z4464,(R u18 Z890 18),(R u18 Z890 18)⟩,⟨Z1646,Z5440,Z1646,Z1646⟩,⟨(R u116 Z2568 116),(R Z6605 u104 104),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3437,Z7481,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3491,(R Z7652 u104 104),(R u1 Z15 1)⟩,⟨Z985,Z4552,Z985,Z985⟩,⟨(R Z1737 u38 38),(R Z5568 u56 56),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2633,Z6677,Z2633,Z2633⟩⟩,⟨⟨Z343,Z3719,(R Z7762 u128 128),Z343⟩,⟨Z1193,(R Z4782 u8 8),Z1193,Z1193⟩,⟨(R u57 Z2067 57),(R Z5848 u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z2829 u39 39) u56 56),Z6850,(R (R Z2829 u39 39) u56 56),(R (R Z2829 u39 39) u56 56)⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),(R Z3984 u8 8),(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u91 Z1393 91),Z5039,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2272 108),Z6256,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7139,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z770,Z4256,Z770,Z770⟩,⟨Z1544,(R Z5204 u56 56),Z1544,Z1544⟩,⟨Z2418,Z6510,Z2418,Z2418⟩,⟨(R Z3258 u128 128),Z7390,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3566,Z7680,(R u1 Z90 1)⟩,⟨(R u85 Z1070 85),Z4612,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1817,Z5644,Z1817,Z1817⟩,⟨(R u116 Z2690 116),Z6746,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R Z404 u104 104),Z3757,(R Z7795 u128 128),(R Z404 u104 104)⟩,⟨Z1235,(R Z4829 u8 8),Z1235,Z1235⟩,⟨Z2148,Z5992,Z2148,Z2148⟩,⟨Z2889,(R Z6877 u128 128),Z2889,Z2889⟩⟩,⟨⟨Z643,(R (R Z4036 u8 8) u56 56),Z643,Z643⟩,⟨(R u91 Z1425 91),(R Z5081 u78 78),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2307 101),Z6315,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3116 57),Z7170,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z793,Z4336,Z793,Z793⟩,⟨(R u91 Z1584 91),Z5255,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2445,Z6533,Z2445,Z2445⟩,⟨Z3287,Z7438,Z3287,Z3287⟩⟩⟩,⟨⟨⟨Z141,Z3603,(R Z7704 u128 128),Z141⟩,⟨(R u85 (R u70 Z1124 70) 85),Z4672,(R u85 (R u70 Z1124 70) 85),(R u85 (R u70 Z1124 70) 85)⟩,⟨(R u37 Z1883 37),Z5699,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2722 u21 21),Z6784,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R (R u74 (R Z511 u66 66) 74) u78 78),Z3817,Z7846,(R (R u74 (R Z511 u66 66) 74) u78 78)⟩,⟨Z1251,(R Z4863 u8 8),Z1251,Z1251⟩,⟨(R Z2191 u44 44),Z6024,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 Z2934 121),Z7073,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z724,Z4116,Z724,Z724⟩,⟨(R u85 Z1493 85),(R Z5121 u78 78),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2345,Z6451,Z2345,Z2345⟩,⟨Z3166,(R Z7335 u104 104),Z3166,Z3166⟩⟩,⟨⟨Z823,(R Z4408 u56 56),Z823,Z823⟩,⟨Z1622,(R Z5359 u56 56),Z1622,Z1622⟩,⟨(R u121 Z2525 121),(R Z6566 u128 128),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3357,Z7459,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3661,Z7735,(R Z191 u66 66)⟩,⟨(R Z1170 u21 21),(R Z4738 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 (R u70 Z1938 70) 101),Z5736,(R u101 (R u70 Z1938 70) 101),(R u101 (R u70 Z1938 70) 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6829,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z560,Z3861,Z560,Z560⟩,⟨(R u27 Z1365 27),(R Z4905 u78 78),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2255 108),Z6148,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2953 57),Z7118,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z749,(R (R Z4176 u56 56) u78 78),Z749,Z749⟩,⟨Z1517,(R (R Z5153 u56 56) u78 78),Z1517,Z1517⟩,⟨Z2382,Z6482,Z2382,Z2382⟩,⟨(R Z3205 u128 128),Z7357,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u18 Z901 18),Z4480,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R Z1655 u128 128),Z5451,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u116 Z2579 116),(R Z6617 u104 104),(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3445,(R Z7488 u128 128),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3508,Z7658,(R u65 Z25 65)⟩,⟨(R u18 Z1000 18),Z4568,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R Z1761 u66 66),Z5595,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u116 Z2675 116),Z6704,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R Z349 u69 69),Z3741,(R Z7770 u104 104),(R Z349 u69 69)⟩,⟨Z1202,(R Z4788 u8 8),Z1202,Z1202⟩,⟨(R u121 Z2093 121),Z5965,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2837,(R Z6855 u128 128),Z2837,Z2837⟩⟩,⟨⟨Z608,(R Z3996 u8 8),Z608,Z608⟩,⟨(R u27 Z1397 27),(R Z5060 u78 78),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2276,Z6270,Z2276,Z2276⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7146 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z774,Z4276,Z774,Z774⟩,⟨(R Z1551 u78 78),Z5216,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2429,Z6515,Z2429,Z2429⟩,⟨Z3263,Z7423,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3574,(R Z7687 u128 128),(R u1 Z100 1)⟩,⟨(R u85 Z1079 85),Z4628,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1825,Z5656,Z1825,Z1825⟩,⟨(R u116 Z2694 116),Z6768,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R Z429 u10 10),Z3784,(R (R Z7807 u104 104) u128 128),(R Z429 u10 10)⟩,⟨Z1239,(R Z4837 u8 8),Z1239,Z1239⟩,⟨(R u108 Z2155 108),(R Z5998 u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2914 57),Z7053,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z665 u69 69) u78 78),(R Z4052 u78 78),(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,⟨(R u91 Z1429 91),(R Z5090 u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2316 101),Z6325,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3132 121),Z7296,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z801 u8 8),(R Z4355 u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1591 91),Z5267,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2455,(R Z6538 u104 104),Z2455,Z2455⟩,⟨Z3317,(R Z7443 u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3616,(R Z7710 u104 104),(R Z164 u8 8)⟩,⟨(R u85 (R u70 Z1131 70) 85),Z4688,(R u85 (R u70 Z1131 70) 85),(R u85 (R u70 Z1131 70) 85)⟩,⟨(R u101 Z1890 101),Z5708,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6790,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u27 Z522 27),Z3823,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4867 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2197 108),Z6112,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2940 121),Z7079,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z728,(R Z4128 u78 78),Z728,Z728⟩,⟨Z1502,(R Z5125 u78 78),Z1502,Z1502⟩,⟨Z2352,Z6457,Z2352,Z2352⟩,⟨Z3174,Z7341,Z3174,Z3174⟩⟩,⟨⟨(R Z827 u78 78),Z4428,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1627,Z5381,Z1627,Z1627⟩,⟨Z2547,Z6580,Z2547,Z2547⟩,⟨Z3385,(R Z7465 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3668,(R Z7740 u128 128),(R u70 Z289 70)⟩,⟨(R u85 Z1177 85),(R (R Z4758 u8 8) u78 78),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1995 101),Z5751,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2795,Z6834,Z2795,Z2795⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z3866,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u91 Z1378 91),(R Z4915 u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2260 108),Z6160,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2973 121),Z7123,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z754,Z4192,Z754,Z754⟩,⟨Z1521,(R Z5165 u78 78),Z1521,Z1521⟩,⟨Z2388,(R Z6489 u128 128),Z2388,Z2388⟩,⟨Z3209,(R Z7362 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u18 Z907 18),Z4504,(R u18 Z907 18),(R u18 Z907 18)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5463,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2594,(R Z6621 u104 104),Z2594,Z2594⟩,⟨Z3454,Z7637,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3469,Z7643,(R u1 Z5 1)⟩,⟨(R u27 Z945 27),Z4524,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5479,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2619 u52 52),(R (R Z6628 u104 104) u128 128),(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R (R u70 (R (R Z298 u66 66) u69 69) 70) u78 78),Z3692,(R (R Z7747 u104 104) u128 128),(R (R u70 (R (R Z298 u66 66) u69 69) 70) u78 78)⟩,⟨Z1183,(R Z4771 u8 8),Z1183,Z1183⟩,⟨(R u101 Z2000 101),Z5772,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2804,(R Z6840 u104 104),Z2804,Z2804⟩⟩,⟨⟨(R u74 Z592 74),Z3879,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1384 91),Z4981,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2265 108),Z6235,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2978 121),(R Z7129 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z760,Z4232,Z760,Z760⟩,⟨Z1528,(R Z5176 u78 78),Z1528,Z1528⟩,⟨Z2401,Z6496,Z2401,Z2401⟩,⟨Z3221,(R Z7371 u104 104),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3546,(R Z7665 u104 104),(R u65 Z33 65)⟩,⟨(R u116 Z1022 116),Z4584,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1788 u39 39),Z5605,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u116 Z2680 116),Z6737,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u70 Z382 70),Z3747,Z7782,(R u70 Z382 70)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4809 u8 8) u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2134,Z5972,Z2134,Z2134⟩,⟨Z2853,(R (R Z6862 u104 104) u128 128),Z2853,Z2853⟩⟩,⟨⟨Z619,(R Z4016 u8 8),Z619,Z619⟩,⟨(R u27 Z1402 27),(R Z5071 u78 78),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2287 37),Z6306,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7158,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z780,(R Z4300 u56 56),Z780,Z780⟩,⟨(R u27 Z1560 27),Z5240,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2434,Z6524,Z2434,Z2434⟩,⟨Z3271,Z7429,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,Z7694,(R u65 Z118 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4652,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5662,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u116 Z2699 116),Z6774,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3792,(R (R Z7816 u104 104) u128 128),(R u65 Z450 65)⟩,⟨Z1244,(R Z4849 u8 8),Z1244,Z1244⟩,⟨Z2160,Z6010,Z2160,Z2160⟩,⟨(R u57 Z2924 57),(R Z7060 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z674,Z4080,Z674,Z674⟩,⟨(R Z1473 u21 21),(R (R Z5098 u56 56) u78 78),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2329,Z6339,Z2329,Z2329⟩,⟨(R u121 Z3143 121),Z7302,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z810,Z4372,Z810,Z810⟩,⟨Z1606,Z5300,Z1606,Z1606⟩,⟨(R u108 Z2474 108),Z6550,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3337,Z7450,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z184,Z3635,Z7724,Z184⟩,⟨Z1148,Z4708,Z1148,Z1148⟩,⟨(R u101 Z1896 101),Z5716,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6820,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3837,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4885 u8 8) u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2207,Z6131,Z2207,Z2207⟩,⟨Z2946,Z7109,Z2946,Z2946⟩⟩,⟨⟨Z735,(R Z4156 u78 78),Z735,Z735⟩,⟨Z1508,(R Z5140 u78 78),Z1508,Z1508⟩,⟨Z2367,(R Z6463 u104 104),Z2367,Z2367⟩,⟨Z3183,Z7347,Z3183,Z3183⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4452,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1640,Z5432,Z1640,Z1640⟩,⟨(R u18 Z2560 18),Z6592,(R u18 Z2560 18),(R u18 Z2560 18)⟩,⟨Z3432,Z7477,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3475,Z7649,(R u1 Z10 1)⟩,⟨(R u91 Z973 91),(R Z4540 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1726,Z5516,Z1726,Z1726⟩,⟨(R u116 Z2627 116),Z6664,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3713,(R Z7758 u128 128),(R (R Z324 u8 8) u39 39)⟩,⟨(R u85 Z1188 85),(R Z4777 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R Z5785 u56 56),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56)⟩,⟨Z2821,Z6846,Z2821,Z2821⟩⟩,⟨⟨(R u108 Z600 108),Z3891,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1389 91),Z4997,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2269 108),Z6247,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2982 121),Z7135,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z765,Z4244,Z765,Z765⟩,⟨Z1537,(R Z5185 u78 78),Z1537,Z1537⟩,⟨(R Z2407 u39 39),(R Z6503 u104 104),(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3234,(R (R Z7376 u104 104) u128 128),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3551,Z7676,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u116 Z1035 116),Z4600,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1813,Z5616,Z1813,Z1813⟩,⟨(R u116 Z2686 116),Z6742,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u70 Z391 70),Z3754,Z7788,(R u70 Z391 70)⟩,⟨Z1232,(R Z4826 u8 8),Z1232,Z1232⟩,⟨(R u108 Z2144 108),Z5989,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2857,(R Z6873 u128 128),Z2857,Z2857⟩⟩,⟨⟨Z631,(R Z4032 u8 8),Z631,Z631⟩,⟨(R u91 Z1422 91),(R Z5077 u78 78),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2296 37),Z6312,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z3110 57),Z7164,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z787,Z4320,Z787,Z787⟩,⟨(R u27 Z1570 27),Z5245,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2439,(R Z6530 u128 128),Z2439,Z2439⟩,⟨Z3280,Z7434,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3596,Z7699,(R u65 Z129 65)⟩,⟨Z1110,(R Z4660 u56 56),Z1110,Z1110⟩,⟨(R u108 Z1859 108),Z5690,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u37 Z2708 37),Z6781,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R u74 (R Z507 u66 66) 74) u78 78),Z3813,(R Z7836 u128 128),(R (R u74 (R Z507 u66 66) 74) u78 78)⟩,⟨Z1248,(R Z4860 u8 8),Z1248,Z1248⟩,⟨Z2170,Z6020,Z2170,Z2170⟩,⟨(R u121 Z2931 121),Z7070,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z692 u6 6) u10 10),Z4100,(R (R Z692 u6 6) u10 10),(R (R Z692 u6 6) u10 10)⟩,⟨(R u85 Z1482 85),(R Z5115 u78 78),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2336,(R Z6345 u128 128),Z2336,Z2336⟩,⟨Z3158,Z7332,Z3158,Z3158⟩⟩,⟨⟨Z820,Z4396,Z820,Z820⟩,⟨Z1618,Z5347,Z1618,Z1618⟩,⟨(R u57 Z2499 57),Z6561,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3352,Z7455,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3642,(R Z7731 u128 128),(R Z188 u66 66)⟩,⟨Z1158,Z4724,Z1158,Z1158⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5731,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6826,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z555 91),Z3858,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u74 Z1345 74),(R (R Z4894 u8 8) u56 56),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u108 Z2252 108),(R Z6138 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2950 57),Z7115,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z742,(R Z4168 u78 78),Z742,Z742⟩,⟨Z1514,(R Z5145 u78 78),Z1514,Z1514⟩,⟨(R Z2379 u78 78),Z6474,(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨Z3201,Z7353,Z3201,Z3201⟩⟩,⟨⟨(R u18 Z894 18),Z4468,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1649,Z5441,Z1649,Z1649⟩,⟨(R u116 Z2570 116),(R Z6606 u104 104),(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3439,(R Z7482 u128 128),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3493,Z7654,(R u1 Z16 1)⟩,⟨Z989,Z4556,Z989,Z989⟩,⟨Z1752,Z5587,Z1752,Z1752⟩,⟨Z2639,Z6679,Z2639,Z2639⟩⟩,⟨⟨Z345,Z3721,Z7766,Z345⟩,⟨Z1194,(R Z4784 u8 8),Z1194,Z1194⟩,⟨(R u57 Z2070 57),(R Z5849 u56 56),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R (R Z2830 u39 39) u56 56),Z6851,(R (R Z2830 u39 39) u56 56),(R (R Z2830 u39 39) u56 56)⟩⟩,⟨⟨(R u74 Z605 74),(R Z3988 u8 8),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1394,Z5048,Z1394,Z1394⟩,⟨(R u108 Z2273 108),Z6258,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7140,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z771,Z4264,Z771,Z771⟩,⟨(R Z1547 u78 78),Z5212,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2420,Z6511,Z2420,Z2420⟩,⟨(R Z3259 u128 128),Z7395,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3569,(R Z7681 u128 128),(R u1 Z91 1)⟩,⟨(R u85 Z1072 85),Z4616,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1818,(R Z5647 u56 56),Z1818,Z1818⟩,⟨(R u116 Z2691 116),(R Z6747 u128 128),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z406,Z3760,(R Z7803 u104 104),Z406⟩,⟨Z1236,(R (R Z4834 u8 8) u56 56),Z1236,Z1236⟩,⟨(R u74 Z2150 74),Z5993,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u116 Z2892 116),Z6881,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z644,(R Z4040 u8 8),Z644,Z644⟩,⟨(R u91 Z1426 91),(R (R Z5084 u56 56) u78 78),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2310 101),Z6316,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3117 57),(R Z7171 u128 128),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z796,Z4344,Z796,Z796⟩,⟨(R u91 Z1585 91),Z5256,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2449,Z6534,Z2449,Z2449⟩,⟨(R Z3288 u56 56),Z7439,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨Z161,Z3613,(R Z7706 u104 104),Z161⟩,⟨(R u85 Z1125 85),Z4676,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1885 37),Z5700,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2729 101),(R Z6785 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z512,Z3818,(R Z7847 u128 128),Z512⟩,⟨Z1252,(R (R Z4864 u8 8) u56 56),Z1252,Z1252⟩,⟨(R Z2193 u44 44),(R Z6025 u128 128),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2935 121),(R Z7074 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z725,Z4120,Z725,Z725⟩,⟨Z1496,(R Z5122 u78 78),Z1496,Z1496⟩,⟨Z2348,Z6452,Z2348,Z2348⟩,⟨Z3168,Z7337,Z3168,Z3168⟩⟩,⟨⟨(R Z824 u78 78),Z4412,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1623,Z5371,Z1623,Z1623⟩,⟨(R u121 Z2529 121),(R Z6570 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3359,(R Z7460 u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3663,Z7736,(R Z193 u66 66)⟩,⟨Z1173,(R (R Z4751 u8 8) u78 78),Z1173,Z1173⟩,⟨(R u101 Z1939 101),Z5737,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2790,Z6830,Z2790,Z2790⟩⟩,⟨⟨Z565,Z3862,Z565,Z565⟩,⟨(R u27 Z1372 27),(R Z4908 u78 78),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2256 108),Z6157,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2954 57),Z7119,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z751,(R Z4180 u78 78),Z751,Z751⟩,⟨Z1518,(R Z5155 u78 78),Z1518,Z1518⟩,⟨Z2383,Z6483,Z2383,Z2383⟩,⟨(R Z3206 u128 128),Z7359,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u18 Z904 18),Z4488,(R u18 Z904 18),(R u18 Z904 18)⟩,⟨(R Z1656 u128 128),Z5452,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u116 Z2581 116),(R Z6618 u104 104),(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3446,Z7633,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3512,(R Z7659 u128 128),(R u65 Z26 65)⟩,⟨(R u18 Z1001 18),Z4572,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R Z1763 u66 66),Z5596,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u116 Z2676 116),(R Z6710 u128 128),(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R Z350 u69 69),Z3742,(R Z7771 u104 104),(R Z350 u69 69)⟩,⟨Z1203,(R Z4789 u8 8),Z1203,Z1203⟩,⟨(R u121 Z2096 121),Z5966,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2839,(R Z6857 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R u108 Z609 108),(R Z4000 u8 8),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1398 27),(R Z5061 u78 78),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2278 37),Z6282,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7147 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z775,Z4280,Z775,Z775⟩,⟨Z1553,(R Z5218 u56 56),Z1553,Z1553⟩,⟨Z2430,Z6516,Z2430,Z2430⟩,⟨Z3265,Z7424,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3575,Z7688,(R u1 Z101 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4636 u56 56),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1831,Z5657,Z1831,Z1831⟩,⟨(R u116 Z2695 116),Z6769,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3786,(R Z7809 u104 104),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1240,(R Z4838 u8 8),Z1240,Z1240⟩,⟨(R u108 (R u74 Z2156 74) 108),(R Z6000 u104 104),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u57 Z2915 57),Z7056,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R Z666 u69 69) u78 78),Z4060,(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,⟨Z1447,(R Z5092 u78 78),Z1447,Z1447⟩,⟨(R u101 Z2317 101),Z6326,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3136 121),Z7297,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z802 u8 8),(R Z4356 u56 56),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1592 91),Z5276,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2458 u44 44),(R Z6540 u104 104),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3319,Z7444,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3619,(R (R Z7711 u104 104) u128 128),(R Z166 u8 8)⟩,⟨(R u70 Z1135 70),Z4692,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R u101 Z1891 101),Z5709,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2738 101),Z6791,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u27 Z524 27),Z3824,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4876 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2198 108),Z6122,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2941 121),Z7080,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z729,(R Z4140 u78 78),Z729,Z729⟩,⟨Z1504,(R Z5135 u78 78),Z1504,Z1504⟩,⟨(R Z2353 u38 38),Z6458,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3175,(R Z7342 u128 128),Z3175,Z3175⟩⟩,⟨⟨Z828,Z4432,Z828,Z828⟩,⟨Z1628,Z5397,Z1628,Z1628⟩,⟨(R u18 Z2548 18),Z6582,(R u18 Z2548 18),(R u18 Z2548 18)⟩,⟨Z3386,(R Z7466 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z294 u66 66) u69 69) 70) u78 78),Z3670,(R Z7742 u104 104),(R (R u70 (R (R Z294 u66 66) u69 69) 70) u78 78)⟩,⟨(R u85 Z1178 85),(R (R Z4761 u8 8) u78 78),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1996 101),Z5760,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2797,Z6836,Z2797,Z2797⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z3868,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1379 91),(R Z4919 u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2261 108),Z6161,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2974 121),Z7125,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z755,Z4212,Z755,Z755⟩,⟨Z1524,(R (R Z5168 u56 56) u78 78),Z1524,Z1524⟩,⟨Z2389,(R Z6490 u128 128),Z2389,Z2389⟩,⟨(R Z3210 u128 128),Z7364,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R u18 Z908 18),Z4508,(R u18 Z908 18),(R u18 Z908 18)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5465,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2613,(R Z6622 u104 104),Z2613,Z2613⟩,⟨Z3456,Z7638,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3470,(R Z7644 u104 104),(R u1 Z6 1)⟩,⟨(R u27 Z954 27),Z4528,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5490 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2621 116),Z6653,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z300,Z3694,Z7754,Z300⟩,⟨Z1184,(R Z4772 u8 8),Z1184,Z1184⟩,⟨(R Z2009 u104 104),Z5773,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2806,Z6842,Z2806,Z2806⟩⟩,⟨⟨(R u74 Z593 74),Z3881,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1385 91),Z4986,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2266 108),Z6236,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2979 121),Z7131,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z761,Z4236,Z761,Z761⟩,⟨Z1530,(R (R Z5179 u56 56) u78 78),Z1530,Z1530⟩,⟨(R Z2403 u39 39),Z6498,(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨Z3227,(R Z7372 u104 104),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3547,(R (R Z7666 u104 104) u128 128),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u116 Z1025 116),Z4588,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1791 u39 39),Z5606,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u116 Z2682 116),Z6738,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z384,Z3749,Z7784,Z384⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4811 u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R (R Z2140 u10 10) u44 44),Z5982,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨Z2854,Z6869,Z2854,Z2854⟩⟩,⟨⟨Z621,(R Z4020 u8 8),Z621,Z621⟩,⟨(R u27 Z1403 27),(R Z5073 u78 78),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2290 37),Z6309,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7160,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z781,Z4304,Z781,Z781⟩,⟨(R u27 Z1564 27),Z5241,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2435,Z6525,Z2435,Z2435⟩,⟨Z3274,Z7431,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3591,Z7695,(R u65 Z125 65)⟩,⟨Z1095,Z4656,Z1095,Z1095⟩,⟨(R u108 Z1853 108),Z5670,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2700,Z6776,Z2700,Z2700⟩⟩,⟨⟨(R u74 Z488 74),Z3805,(R (R Z7817 u104 104) u128 128),(R u74 Z488 74)⟩,⟨Z1245,(R Z4853 u8 8),Z1245,Z1245⟩,⟨(R u74 Z2161 74),Z6017,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 Z2926 57),Z7062,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z675,Z4084,Z675,Z675⟩,⟨(R u85 Z1475 85),(R Z5099 u78 78),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2330,Z6340,Z2330,Z2330⟩,⟨(R u121 Z3144 121),Z7304,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z811,Z4380,Z811,Z811⟩,⟨Z1614,Z5310,Z1614,Z1614⟩,⟨(R (R Z2485 u104 104) u128 128),Z6551,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨Z3339,Z7451,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z185,Z3637,Z7725,Z185⟩,⟨Z1154,(R Z4712 u56 56),Z1154,Z1154⟩,⟨(R u101 Z1898 101),Z5718,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2753,(R Z6821 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u91 Z546 91),Z3840,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1307,(R Z4887 u8 8),Z1307,Z1307⟩,⟨Z2222,Z6132,Z2222,Z2222⟩,⟨(R u57 Z2947 57),(R Z7110 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z737,(R Z4160 u78 78),Z737,Z737⟩,⟨Z1510,(R Z5141 u78 78),Z1510,Z1510⟩,⟨Z2369,(R Z6464 u104 104),Z2369,Z2369⟩,⟨Z3192,Z7350,Z3192,Z3192⟩⟩,⟨⟨(R u18 Z884 18),(R Z4456 u56 56),(R u18 Z884 18),(R u18 Z884 18)⟩,⟨Z1643,Z5433,Z1643,Z1643⟩,⟨(R u18 Z2561 18),Z6593,(R u18 Z2561 18),(R u18 Z2561 18)⟩,⟨Z3433,(R Z7478 u128 128),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3488,Z7650,(R u1 Z11 1)⟩,⟨(R u91 Z979 91),Z4544,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1734 u38 38),Z5521,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2630 116),Z6665,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R Z326 u39 39),Z3716,Z7760,(R Z326 u39 39)⟩,⟨(R u85 Z1189 85),(R Z4778 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),Z5788,(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56)⟩,⟨Z2824,(R Z6847 u128 128),Z2824,Z2824⟩⟩,⟨⟨(R u74 Z602 74),(R Z3976 u8 8),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1390 91),Z5000,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2270 108),Z6250,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7136 u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z766,Z4248,Z766,Z766⟩,⟨Z1539,(R (R Z5188 u56 56) u78 78),Z1539,Z1539⟩,⟨Z2414,(R Z6504 u104 104),Z2414,Z2414⟩,⟨Z3251,Z7385,Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z88,Z3563,(R Z7677 u128 128),Z88⟩,⟨(R Z1036 u82 82),Z4604,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1814,(R Z5634 u56 56),Z1814,Z1814⟩,⟨(R u116 Z2687 116),Z6743,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u70 Z393 70),Z3755,(R Z7790 u128 128),(R u70 Z393 70)⟩,⟨Z1233,(R Z4827 u8 8),Z1233,Z1233⟩,⟨(R u108 Z2145 108),Z5990,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2858,Z6875,Z2858,Z2858⟩⟩,⟨⟨Z640,(R (R Z4033 u8 8) u56 56),Z640,Z640⟩,⟨(R u91 Z1423 91),(R Z5078 u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2299,Z6313,Z2299,Z2299⟩,⟨(R u57 Z3111 57),Z7165,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z789,Z4328,Z789,Z789⟩,⟨(R u27 Z1571 27),Z5247,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2443,(R Z6531 u128 128),Z2443,Z2443⟩,⟨Z3283,Z7435,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3599,Z7700,(R u65 Z130 65)⟩,⟨(R u18 Z1113 18),Z4664,(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u116 Z1860 116),Z5693,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u37 Z2712 37),Z6782,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3814,Z7840,(R u74 (R Z509 u66 66) 74)⟩,⟨Z1249,(R Z4861 u8 8),Z1249,Z1249⟩,⟨Z2181,Z6021,Z2181,Z2181⟩,⟨(R u121 Z2932 121),Z7071,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z694 u10 10),(R Z4108 u56 56),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1483,(R Z5116 u78 78),Z1483,Z1483⟩,⟨Z2341,Z6449,Z2341,Z2341⟩,⟨Z3160,Z7333,Z3160,Z3160⟩⟩,⟨⟨Z821,Z4400,Z821,Z821⟩,⟨Z1620,Z5352,Z1620,Z1620⟩,⟨(R u121 Z2516 121),Z6562,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3353,Z7456,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3644,(R Z7732 u128 128),(R Z189 u66 66)⟩,⟨Z1167,Z4728,Z1167,Z1167⟩,⟨(R u101 Z1936 101),Z5732,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6827,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3859,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u74 Z1352 74),(R (R Z4899 u8 8) u56 56),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u108 Z2253 108),(R Z6140 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2951 57),Z7116,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z744,(R Z4172 u78 78),Z744,Z744⟩,⟨Z1515,(R Z5146 u78 78),Z1515,Z1515⟩,⟨(R Z2380 u78 78),Z6475,(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨Z3202,(R Z7354 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u18 Z896 18),Z4472,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨Z1653,Z5443,Z1653,Z1653⟩,⟨Z2573,(R Z6608 u104 104),Z2573,Z2573⟩,⟨Z3441,Z7486,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3495,Z7655,(R u1 Z17 1)⟩,⟨(R u18 Z990 18),Z4560,(R u18 Z990 18),(R u18 Z990 18)⟩,⟨Z1759,Z5591,Z1759,Z1759⟩,⟨Z2646,Z6701,Z2646,Z2646⟩⟩,⟨⟨(R Z347 u69 69),Z3722,(R Z7767 u128 128),(R Z347 u69 69)⟩,⟨Z1199,(R Z4786 u8 8),Z1199,Z1199⟩,⟨(R u57 Z2074 57),(R Z5858 u56 56),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R (R Z2831 u39 39) u56 56),Z6853,(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R Z3991 u8 8),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u27 Z1395 27),Z5056,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2274 108),(R Z6262 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7142,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z772,Z4268,Z772,Z772⟩,⟨Z1548,Z5214,Z1548,Z1548⟩,⟨Z2425,Z6513,Z2425,Z2425⟩,⟨(R Z3260 u128 128),(R Z7396 u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3570,Z7685,(R u1 Z92 1)⟩,⟨(R u85 Z1073 85),Z4620,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1819,(R Z5649 u56 56),Z1819,Z1819⟩,⟨(R u116 Z2692 116),Z6764,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3763,(R Z7805 u104 104),(R u1 Z417 1)⟩,⟨Z1237,(R Z4835 u8 8),Z1237,Z1237⟩,⟨(R u74 Z2152 74),Z5994,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u116 Z2898 116),(R Z6882 u128 128),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z656,(R Z4044 u8 8),Z656,Z656⟩,⟨(R u91 Z1427 91),(R Z5085 u78 78),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2311 101),(R Z6318 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3118 57),(R Z7172 u128 128),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z798 u8 8),Z4348,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1586 91),Z5261,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2450,Z6535,Z2450,Z2450⟩,⟨(R Z3289 u56 56),Z7441,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3614,(R Z7707 u104 104),(R Z162 u8 8)⟩,⟨(R u85 (R u70 Z1129 70) 85),(R Z4680 u56 56),(R u85 (R u70 Z1129 70) 85),(R u85 (R u70 Z1129 70) 85)⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),(R Z5704 u56 56),(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,⟨(R u101 Z2732 101),Z6787,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u27 Z515 27),Z3820,(R Z7848 u128 128),(R u27 Z515 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4865 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2194 u44 44),(R Z6026 u128 128),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2936 121),Z7076,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z726,(R Z4124 u78 78),Z726,Z726⟩,⟨Z1500,(R (R Z5123 u56 56) u78 78),Z1500,Z1500⟩,⟨(R Z2350 u38 38),Z6454,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3172,Z7338,Z3172,Z3172⟩⟩,⟨⟨(R Z825 u78 78),Z4416,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1624,Z5376,Z1624,Z1624⟩,⟨Z2537,(R Z6572 u104 104),Z2537,Z2537⟩,⟨Z3382,(R Z7462 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3665,Z7738,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1175 85),(R (R Z4752 u8 8) u78 78),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 (R u70 Z1940 70) 101),Z5742,(R u101 (R u70 Z1940 70) 101),(R u101 (R u70 Z1940 70) 101)⟩,⟨Z2792,(R Z6831 u104 104),Z2792,Z2792⟩⟩,⟨⟨Z570,Z3863,Z570,Z570⟩,⟨(R u27 Z1374 27),(R Z4909 u78 78),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2258 108),Z6158,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2955 57),(R Z7120 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z752,(R Z4184 u78 78),Z752,Z752⟩,⟨Z1519,(R Z5156 u78 78),Z1519,Z1519⟩,⟨Z2385,Z6484,Z2385,Z2385⟩,⟨(R Z3207 u128 128),Z7360,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u18 Z905 18),Z4492,(R u18 Z905 18),(R u18 Z905 18)⟩,⟨(R Z1657 u128 128),Z5454,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2584,(R Z6619 u104 104),Z2584,Z2584⟩,⟨Z3447,Z7634,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3515,(R Z7661 u104 104),(R u65 Z27 65)⟩,⟨(R u18 Z1003 18),(R Z4573 u56 56),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨Z1765,Z5598,Z1765,Z1765⟩,⟨(R u116 Z2677 116),Z6732,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R Z352 u69 69),Z3743,(R Z7773 u104 104),(R Z352 u69 69)⟩,⟨Z1206,(R Z4800 u8 8),Z1206,Z1206⟩,⟨Z2112,Z5967,Z2112,Z2112⟩,⟨Z2840,(R Z6858 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u108 Z610 108),(R Z4004 u8 8),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1399 27),(R Z5062 u78 78),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2281 37),Z6285,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3052,(R Z7149 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z776,Z4284,Z776,Z776⟩,⟨(R u27 Z1554 27),Z5235,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2431,Z6521,Z2431,Z2431⟩,⟨Z3267,Z7425,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3577,(R Z7689 u104 104),(R u65 Z115 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4640,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u108 Z1846 108),Z5658,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u116 Z2696 116),Z6770,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3787,(R Z7810 u104 104),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1241,(R Z4839 u8 8),Z1241,Z1241⟩,⟨(R u108 Z2157 108),Z6005,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2916 57),Z7057,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z4064,(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,⟨Z1450,(R Z5093 u78 78),Z1450,Z1450⟩,⟨(R u101 Z2320 101),Z6329,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3137 121),Z7298,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4360,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1596 91),Z5285,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u108 Z2462 108),Z6546,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3321,(R Z7445 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3620,Z7718,(R Z167 u8 8)⟩,⟨Z1136,(R Z4696 u56 56),Z1136,Z1136⟩,⟨(R u101 Z1892 101),Z5710,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2740 101),(R Z6792 u128 128),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u27 Z528 27),Z3830,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4879 u8 8) u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2201 108),Z6126,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2943 121),(R Z7081 u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z732,(R Z4144 u78 78),Z732,Z732⟩,⟨Z1505,(R Z5136 u78 78),Z1505,Z1505⟩,⟨(R Z2354 u38 38),Z6459,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3178,Z7343,Z3178,Z3178⟩⟩,⟨⟨(R Z829 u78 78),Z4436,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1629,(R Z5399 u56 56),Z1629,Z1629⟩,⟨(R u18 Z2551 18),Z6589,(R u18 Z2551 18),(R u18 Z2551 18)⟩,⟨Z3388,(R (R Z7467 u104 104) u128 128),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z295 u66 66) u69 69) 70) u78 78),Z3689,(R Z7743 u104 104),(R (R u70 (R (R Z295 u66 66) u69 69) 70) u78 78)⟩,⟨Z1180,(R (R Z4762 u8 8) u78 78),Z1180,Z1180⟩,⟨(R u101 Z1997 101),(R Z5764 u56 56),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2800,Z6837,Z2800,Z2800⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z3873,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1380 91),Z4930,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2262 108),(R Z6166 u128 128),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2975 121),Z7126,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z757,Z4220,Z757,Z757⟩,⟨Z1525,(R Z5171 u78 78),Z1525,Z1525⟩,⟨Z2392,(R Z6491 u128 128),Z2392,Z2392⟩,⟨Z3211,Z7365,Z3211,Z3211⟩⟩,⟨⟨(R u18 Z909 18),Z4512,(R u18 Z909 18),(R u18 Z909 18)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5469 u56 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2615 u52 52),(R Z6623 u104 104),(R Z2615 u52 52),(R Z2615 u52 52)⟩,⟨Z3460,Z7640,Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40564 ok40564)
