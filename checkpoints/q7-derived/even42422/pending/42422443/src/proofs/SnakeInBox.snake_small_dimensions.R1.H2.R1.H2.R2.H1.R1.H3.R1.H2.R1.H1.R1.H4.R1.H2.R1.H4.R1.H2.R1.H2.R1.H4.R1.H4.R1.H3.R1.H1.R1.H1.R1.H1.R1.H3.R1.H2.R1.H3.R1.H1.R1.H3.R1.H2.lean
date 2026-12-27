import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s27281 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 57349) (lf 57349)) (node (lf 15503581351) (lf 1035951072684589152) (lf 15503581351) (lf 15503581351)) (node (lf 1925259) (lf 8264979113515059462196) (lf 1925259) (lf 1925259)) (node (lf 16980484325) (lf 9445732842930482954254) (lf 16980484325) (lf 16980484325))) (node (node (lf 106507) (lf 3309953) (lf 106507) (lf 106507)) (node (lf 434227) (lf 8486313005409049673752) (lf 434227) (lf 434227)) (node (lf 1108003719927611542) (lf 12013600776) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549861) (lf 108864268189756) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429642887) (lf 109961767116830) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 8486285986010308657180) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699612375) (lf 1112510067527876678) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445872513900345131196) (lf 8560226107782356140102) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14966579343) (lf 1026927929504596020) (lf 14966579343) (lf 14966579343)) (node (lf 8523341871) (lf 8265105202209998159902) (lf 8523341871) (lf 8523341871)) (node (lf 57731273252903) (lf 7674584201973245181964) (lf 57731273252903) (lf 57731273252903)) (lf 3326217))) (node (node (node (lf 1597575) (lf 3277149) (lf 1597575) (lf 1597575)) (node (lf 128105521160357) (lf 1135033563021803622) (lf 128105521160357) (lf 128105521160357)) (node (lf 13893165199) (lf 9298023806540972556346) (lf 13893165199) (lf 13893165199)) (node (lf 17114718383) (lf 8117414153830718210074) (lf 17114718383) (lf 17114718383))) (node (node (lf 1171471) (lf 878304192119652376) (lf 1171471) (lf 1171471)) (node (lf 1098981675520925874) (lf 8265096191712208519192) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14967087323) (lf 1112497969141694478) (lf 14967087323) (lf 14967087323)) (node (lf 8658034793) (lf 120959567364166) (lf 8658034793) (lf 8658034793))) (node (node (lf 85232590957989897410068490) (lf 878304193193394216) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 68723570860085) (lf 8264979100320919928860) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010329681) (lf 639585918440816648) (lf 70925010329681) (lf 70925010329681)) (lf 9445881521099734106302)) (node (node (lf 1843357) (lf 1135009370007896122) (lf 1843357) (lf 1843357)) (node (lf 11806492703664705601592) (lf 954873083440300072) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1908841) (lf 8117414146134136815628) (lf 1908841) (lf 1908841)) (lf 3162395))) (node (node (node (lf 303109) (lf 3195245) (lf 303109) (lf 303109)) (node (lf 33538124898341) (lf 7895909108658213191704) (lf 33538124898341) (lf 33538124898341)) (node (lf 1843409) (lf 9298122889031309770816) (lf 1843409) (lf 1843409)) (node (lf 140753327947984) (lf 11006410788) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 1712269) (lf 878294296783290396) (lf 1712269) (lf 1712269)) (node (lf 1564823) (lf 6420178592157042720796) (lf 1564823) (lf 1564823)) (node (lf 12839492374438441861204) (lf 1466436) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114816731) (lf 127558247841886) (lf 17114816731) (lf 17114816731))) (node (node (lf 33537051025421) (lf 878307491996762156) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557187741) (lf 8412670146501176623132) (lf 106115557187741) (lf 106115557187741)) (node (lf 7181492323) (lf 130851011411976) (lf 7181492323) (lf 7181492323)) (lf 14167680482238421270592)) (node (node (lf 55528357437477) (lf 1144019867797536832) (lf 55528357437477) (lf 55528357437477)) (node (lf 1459212463387459588) (lf 900825490133614636) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15638241481) (lf 8560280119092047478796) (lf 15638241481) (lf 15638241481)) (lf 3244331))) (node (node (node (lf 11208351879) (lf 3408249) (lf 11208351879) (lf 11208351879)) (node (lf 129754989961356) (lf 6641584554839210524696) (lf 129754989961356) (lf 129754989961356)) (node (lf 64327672045637) (lf 1117019164847833190) (lf 64327672045637) (lf 64327672045637)) (node (lf 1859763) (lf 12616957994) (lf 1859763) (lf 1859763))) (node (node (lf 5704687641) (lf 1008913529384468508) (lf 5704687641) (lf 5704687641)) (node (lf 12953526453) (lf 8486258964412544385052) (lf 12953526453) (lf 12953526453)) (node (lf 1135030266232471708) (lf 15973376110) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141304224768221) (lf 8560280145480326545468) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 14832607389) (lf 109964250431534) (lf 14832607389) (lf 14832607389)) (node (lf 139100905906333) (lf 9298194926834138529820) (lf 139100905906333) (lf 139100905906333)) (node (lf 107598678058756990325784612) (lf 8559928838321111941132) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 17249018049)) (node (node (lf 6641602578041397330052) (lf 1008922877850550356) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1044949476249747592) (lf 9372062976718496792620) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726115) (lf 108861181181966) (lf 15906726115) (lf 15906726115)) (lf 3391803)))) (node (node (node (node (lf 155655) (lf 3162443) (lf 155655) (lf 155655)) (node (lf 22542605918217) (lf 1135030264486920288) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449747535) (lf 7896071253637961613364) (lf 7449747535) (lf 7449747535)) (node (lf 1135037413930598572) (lf 103364428267546) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1155211) (lf 107215269134347) (lf 1155211) (lf 1155211)) (node (lf 1482931) (lf 7896044216647034552344) (lf 1482931) (lf 1482931)) (node (lf 5839167513) (lf 1071955126732570632) (lf 5839167513) (lf 5839167513)) (node (lf 16443547829) (lf 129754989428796) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268893321) (lf 963857191004717086) (lf 10268893321) (lf 10268893321)) (node (lf 855787295844221082) (lf 7084360458003596869660) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371954918371161194702) (lf 990906279244038224) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445872510601273245884) (lf 8560289158177139441734) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8191210140077751713934) (lf 1135006071473012788) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 9371954882630858309662) (lf 12953575583) (lf 12953575583)) (node (lf 128108608643271) (lf 103363488743436) (lf 128108608643271) (lf 128108608643271)) (lf 3260685))) (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 1044928033423917192) (lf 1144050654123114616) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8781650092566125265038) (lf 1144024268998164538) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17248936173) (lf 1153006175592677402) (lf 17248936173) (lf 17248936173))) (node (node (lf 9961593105863866925062) (lf 954870333587488792) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 466983) (lf 9150548914451132366872) (lf 466983) (lf 466983)) (node (lf 14967070931) (lf 10335739930) (lf 14967070931) (lf 14967070931)) (node (lf 1153058410315284664) (lf 130855172161606) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 120407194820755) (lf 963877533915988008) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738221977645) (lf 9371783744745506291740) (lf 35738221977645) (lf 35738221977645)) (node (lf 8657838161) (lf 693629113969360904) (lf 8657838161) (lf 8657838161)) (lf 2105473)) (node (node (lf 15101075609) (lf 109964250579008) (lf 15101075609) (lf 15101075609)) (node (lf 12953575613) (lf 1144024267790204968) (lf 12953575613) (lf 12953575613)) (node (lf 66527500738601) (lf 1062926485121695756) (lf 66527500738601) (lf 66527500738601)) (lf 3359007))) (node (node (node (lf 11074084997) (lf 3342701) (lf 11074084997) (lf 11074084997)) (node (lf 59927477723179) (lf 9150287705672744402968) (lf 59927477723179) (lf 59927477723179)) (node (lf 6107586579) (lf 1008922878186094676) (lf 6107586579) (lf 6107586579)) (node (lf 111830139851395718072385586) (lf 122056797306916) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 221203) (lf 810733704162213916) (lf 221203) (lf 221203)) (node (lf 9076653869361316282518) (lf 8264852999531353325596) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123709890978005) (lf 16577511494) (lf 123709890978005) (lf 123709890978005)) (node (lf 2072701) (lf 129757942218856) (lf 2072701) (lf 2072701))) (node (node (lf 6241361933) (lf 1008900883859898412) (lf 6241361933) (lf 6241361933)) (node (lf 139100906021045) (lf 8412679153700431380508) (lf 139100906021045) (lf 139100906021045)) (node (lf 8634112179769926238370) (lf 1062924286098440200) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304359002305)) (node (node (lf 88255274378863047984037892) (lf 123158725681248) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027664488512300269574) (lf 9371810775139363586092) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712016073) (lf 84671925010446) (lf 16712016073) (lf 16712016073)) (lf 3375413))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 34637770743823) (lf 7822194189957278826520) (lf 34637770743823) (lf 34637770743823)) (node (lf 134155184283858) (lf 8265105231896812109908) (lf 134155184283858) (lf 134155184283858)) (node (lf 8389599349) (lf 14764703786) (lf 8389599349) (lf 8389599349))) (node (node (lf 10182981059645553131524) (lf 1035935127148740636) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 12953526441) (lf 6862963500321660567580) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701855) (lf 17181892736) (lf 69825498701855) (lf 69825498701855)) (node (lf 139105067049149) (lf 1153030364848504900) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 17044242358287) (lf 1035935128356700206) (lf 17044242358287) (lf 17044242358287)) (node (lf 9298023808194401632412) (lf 8264898036627138740254) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 134706081112293) (lf 84671790792716) (lf 134706081112293) (lf 134706081112293)) (lf 3195139)) (node (node (lf 8412526040113556504708) (lf 1117009268907638868) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 745551) (lf 9150422825756193669166) (lf 745551) (lf 745551)) (node (lf 1126030764565946594) (lf 127552879132686) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3375425)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920940896786378440740) (lf 1117018061242564708) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 5302181903) (lf 1135017069340753972) (lf 5302181903) (lf 5302181903)) (node (lf 13503516619794991923246) (lf 120956614574106) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9887652997285959254020) (lf 878287699444989976) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1482805) (lf 9150422813661565763608) (lf 1482805) (lf 1482805)) (node (lf 8120967253) (lf 98415686483980) (lf 8120967253) (lf 8120967253)) (node (lf 1040503) (lf 13959299140) (lf 1040503) (lf 1040503))) (node (node (lf 32437673631771) (lf 1116979578335592478) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004372998078618) (lf 8412526031313100505116) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371954918370892693662) (lf 76974940848136) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 115457138711704186634616894) (lf 8560289163674697580624) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12953313433) (lf 878307492936286266) (lf 12953313433) (lf 12953313433)) (node (lf 17114325179) (lf 8264916056523206393896) (lf 17114325179) (lf 17114325179)) (node (lf 131407143526599) (lf 120955675049996) (lf 131407143526599) (lf 131407143526599)) (lf 3211535))) (node (node (node (lf 1089541) (lf 3539301) (lf 1089541) (lf 1089541)) (node (lf 32438747504683) (lf 5829873772398985314328) (lf 32438747504683) (lf 32438747504683)) (node (lf 22549241934) (lf 9298167921729048674362) (lf 22549241934) (lf 22549241934)) (node (lf 17248919785) (lf 8560226083593100328986) (lf 17248919785) (lf 17248919785))) (node (node (lf 7600842271574514024582) (lf 1026904287253135384) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1564857) (lf 9150593950447406153752) (lf 1564857) (lf 1564857)) (node (lf 16846119067) (lf 12013830180) (lf 16846119067) (lf 16846119067)) (node (lf 8523849851) (lf 129756331606096) (lf 8523849851) (lf 8523849851))) (node (node (lf 8043492070650799079562) (lf 1035935127954047016) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723839311917) (lf 9298023790048298139676) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101321425) (lf 103363220307976) (lf 15101321425) (lf 15101321425)) (lf 70927023808609)) (node (node (lf 2885984291) (lf 1008913531800387648) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 6862999537914772619308) (lf 1597507) (lf 1597507)) (node (lf 15638257893) (lf 8117459182130410602508) (lf 15638257893) (lf 15638257893)) (lf 3309861))) (node (node (node (lf 4764803079) (lf 3309935) (lf 4764803079) (lf 4764803079)) (node (lf 59927477723149) (lf 6641539518842936737816) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430134419) (lf 1144031966519083094) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 846766894463025188) (lf 2007219) (lf 2007219))) (node (node (lf 945853788618670227) (lf 864776899690758172) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 3825639449) (lf 9297870667660967264284) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218709) (lf 14764925020) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889492541) (lf 140753327095916) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10537361549) (lf 1035935128222482476) (lf 10537361549) (lf 10537361549)) (node (lf 106115557138589) (lf 8486511165991677591580) (lf 106115557138589) (lf 106115557138589)) (node (lf 59930430971973) (lf 6051171644292049518604) (lf 59930430971973) (lf 59930430971973)) (lf 17249067201)) (node (node (lf 125905424130211) (lf 136352864755832) (lf 125905424130211) (lf 125905424130211)) (node (lf 7896134315035445444742) (lf 1117002670294368300) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150634525732254580904) (lf 6936714440123032567822) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3522869))) (node (node (node (lf 1188972293469052932) (lf 3416479) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11142328850567594852390) (lf 7822203197156533583896) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1761367) (lf 9150621011627589025888) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 15972810794) (lf 8389566549) (lf 8389566549))) (node (node (lf 2080563207) (lf 1135014318951071772) (lf 2080563207) (lf 2080563207)) (node (lf 16711622825) (lf 8264916049926136627228) (lf 16711622825) (lf 16711622825)) (node (lf 105784551419033653416149022) (lf 135802974158916) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224653533) (lf 999920069864292420) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10551960982613777367054) (lf 1144021519413788718) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362592315) (lf 8264952079822667284510) (lf 4362592315) (lf 4362592315)) (node (lf 1099008067021611234) (lf 7674539165976971395084) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3293443)) (node (node (lf 6912548903) (lf 1008923977362178134) (lf 6912548903) (lf 6912548903)) (node (lf 1695939) (lf 1144024268192858158) (lf 1695939) (lf 1695939)) (node (lf 1639378441399517284) (lf 7305757407988951777294) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 1335429) (lf 1335429)) (node (lf 10920940896786378424328) (lf 1144039659006836836) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 14027448519) (lf 9298276004821570879540) (lf 14027448519) (lf 14027448519)) (node (lf 17114718439) (lf 130852219371546) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887652997285959254020) (lf 878296495538143256) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 134702591025317) (lf 1008916277895102488) (lf 134702591025317) (lf 134702591025317)) (node (lf 1794139) (lf 936847138179645452) (lf 1794139) (lf 1794139)) (node (lf 2089207) (lf 15838576708) (lf 2089207) (lf 2089207))) (node (node (lf 50031738740763) (lf 1144021518340046878) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738222026781) (lf 9371756723147742019612) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332690051153) (lf 8707493781512778776584) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358756543) (lf 9445777921807710224476) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1286297) (lf 1008908580441292858) (lf 1286297) (lf 1286297)) (node (lf 9371810785588751483038) (lf 9150395800859894513704) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9076870068535266394278) (lf 130851279847436) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3195157))) (node (node (node (lf 4630585349) (lf 3457383) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 6641530511643681980440) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712335) (lf 1117002671636545600) (lf 1712335) (lf 1712335)) (node (lf 140753462198504) (lf 9445723842328297963546) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 14026924169) (lf 1134990678310223896) (lf 14026924169) (lf 14026924169)) (node (lf 1564851) (lf 9298185917435860516888) (lf 1564851) (lf 1564851)) (node (lf 68725987057749) (lf 417834) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599019) (lf 127558113624156) (lf 16980599019) (lf 16980599019))) (node (node (lf 1286173) (lf 878297596391964716) (lf 1286173) (lf 1286173)) (node (lf 68723570810909) (lf 1135017067730141212) (lf 68723570810909) (lf 68723570810909)) (node (lf 17248821457) (lf 120955406614536) (lf 17248821457) (lf 17248821457)) (lf 70926889590849)) (node (node (lf 1351717) (lf 1116998270033264704) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 9297969755648862617644) (lf 1630403) (lf 1630403)) (node (lf 15638257865) (lf 8117504218126684389388) (lf 15638257865) (lf 15638257865)) (lf 3457321))) (node (node (node (lf 10134560903) (lf 3391859) (lf 10134560903) (lf 10134560903)) (node (lf 130304812884109) (lf 8412426949922274918424) (lf 130304812884109) (lf 130304812884109)) (node (lf 51132995625029) (lf 1144037464077221984) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056419) (lf 990882084149559332) (lf 2056419) (lf 2056419))) (node (node (lf 1946361861) (lf 954848892238331932) (lf 1946361861) (lf 1946361861)) (node (lf 8120705081) (lf 900812294920142876) (lf 8120705081) (lf 8120705081)) (node (lf 1135030266232520916) (lf 15570722920) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 114852675792889672658419772) (lf 1044938474622844988) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121506572230797) (lf 878300895061114926) (lf 121506572230797) (lf 121506572230797)) (node (lf 139101174472861) (lf 8486529180390187106332) (lf 139101174472861) (lf 139101174472861)) (node (lf 59930162274341) (lf 639588117464072204) (lf 59930162274341) (lf 59930162274341)) (lf 141304224751809)) (node (node (lf 95119098552453) (lf 139651399639166) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912455614601) (lf 8412724198492798189612) (lf 114912455614601) (lf 114912455614601)) (node (lf 8255283307) (lf 936826793187688462) (lf 8255283307) (lf 8255283307)) (lf 3473719))) (node (node (node (lf 13490266249) (lf 3383707) (lf 13490266249) (lf 13490266249)) (node (lf 130853629116558) (lf 7084360455804573614104) (lf 130853629116558) (lf 130853629116558)) (node (lf 118211661586583) (lf 9150621013826612281444) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980582645) (lf 1044943972181000234) (lf 16980582645) (lf 16980582645))) (node (node (lf 10671546515) (lf 810734803673841694) (lf 10671546515) (lf 10671546515)) (node (lf 33539064422427) (lf 6862972507520915324956) (lf 33539064422427) (lf 33539064422427)) (node (lf 140202833862875) (lf 135805658841156) (lf 140202833862875) (lf 140202833862875)) (node (lf 139104664527037) (lf 1153043558988234820) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14966579355) (lf 954870335466537012) (lf 14966579355) (lf 14966579355)) (node (lf 4228341807) (lf 9297969747952281223198) (lf 4228341807) (lf 4228341807)) (node (lf 1099008066820260004) (lf 9445426597056309575692) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3383707)) (node (node (lf 15503532199) (lf 1135024766928781398) (lf 15503532199) (lf 15503532199)) (node (lf 1794243) (lf 9298194936729743179822) (lf 1794243) (lf 1794243)) (node (lf 15906726117) (lf 8560226076996030562318) (lf 15906726117) (lf 15906726117)) (lf 3260741))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 155653) (lf 155653)) (node (lf 15503515783) (lf 1117015862219309152) (lf 15503515783) (lf 15503515783)) (node (lf 1053962173398139018) (lf 9150422829054728552500) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 15906676909) (lf 90170288537626) (lf 15906676909) (lf 15906676909))) (node (node (lf 122891) (lf 83572212391960) (lf 122891) (lf 122891)) (node (lf 483379) (lf 9297969744653746339864) (lf 483379) (lf 483379)) (node (lf 9076798001593970114710) (lf 9127780360) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549845) (lf 114361826410556) (lf 16980549845) (lf 16980549845))) (node (node (lf 7895918115861830975622) (lf 109964250300446) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105016045559963) (lf 9150368772665060474908) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245099679) (lf 1112511167039520838) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445872513900345000124) (lf 9445669823322025230406) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14966841503) (lf 1035935128759353396) (lf 14966841503) (lf 14966841503)) (node (lf 8523341855) (lf 8486511167091189219358) (lf 8523341855) (lf 8523341855)) (node (lf 108203214782563847118798886) (lf 9445471633052583362572) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178765))) (node (node (node (lf 1204363) (lf 3342685) (lf 1204363) (lf 1204363)) (node (lf 128104447385737) (lf 1144040762276560998) (lf 128104447385737) (lf 128104447385737)) (node (lf 16040845519) (lf 1008916280176803898) (lf 16040845519) (lf 16040845519)) (node (lf 140203773452463) (lf 8560136011600552755226) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 25840603750407) (lf 878307490654584856) (lf 25840603750407) (lf 25840603750407)) (node (lf 1098979476296319140) (lf 9150539907251877609496) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14832853203) (lf 1071955127135223822) (lf 14832853203) (lf 14832853203)) (node (lf 113643749955258445950943288) (lf 122059079008326) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 102814874558611) (lf 878307491728326696) (lf 102814874558611) (lf 102814874558611)) (node (lf 33539064438813) (lf 8412553052910864777244) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510321745) (lf 8707502788712033533960) (lf 6510321745) (lf 6510321745)) (lf 9445881521099733975230)) (node (node (lf 15101075613) (lf 1135014320964337722) (lf 15101075613) (lf 15101075613)) (node (lf 1441222253865320508) (lf 1026930677478359080) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 66527500755045) (lf 8560136003903971360780) (lf 66527500755045) (lf 66527500755045)) (lf 3195163))) (node (node (node (lf 565253) (lf 3244397) (lf 565253) (lf 565253)) (node (lf 24741897609229) (lf 8264843990133075312664) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 9150593972437638709312) (lf 5839167571) (lf 5839167571)) (node (lf 958563) (lf 108862657576996) (lf 958563) (lf 958563))) (node (node (lf 1712265) (lf 878296495806578716) (lf 1712265) (lf 1712265)) (node (lf 2023615) (lf 6641539521041959993372) (lf 2023615) (lf 2023615)) (node (lf 12839366271999406669852) (lf 974916) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114816699) (lf 129757271130206) (lf 17114816699) (lf 17114816699))) (node (node (lf 51129237069837) (lf 109962706640940) (lf 51129237069837) (lf 51129237069837)) (node (lf 139101174472891) (lf 9150539909450900865052) (lf 139101174472891) (lf 139101174472891)) (node (lf 15504023779) (lf 140746616209416) (lf 15504023779) (lf 15504023779)) (lf 141304359002361)) (node (node (lf 55528894308389) (lf 1144021520621748288) (lf 55528894308389) (lf 55528894308389)) (node (lf 1459221259480481796) (lf 8265006130714777223212) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15638241449) (lf 9445723834631716569100) (lf 15638241449) (lf 15638241449)) (lf 3309867))) (node (node (node (lf 13355835527) (lf 3424633) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877763625100) (lf 6862945483724127797272) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6241820741) (lf 1144040762612105318) (lf 6241820741) (lf 6241820741)) (node (lf 1728691) (lf 557098) (lf 1728691) (lf 1728691))) (node (node (lf 5704687645) (lf 1026906486276390940) (lf 5704687645) (lf 5704687645)) (node (lf 12416622761) (lf 9150341751067296202780) (lf 12416622761) (lf 12416622761)) (node (lf 1826911) (lf 17180917811) (lf 1826911) (lf 1826911)) (node (lf 141304224768189) (lf 936857579513495620) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 121508719730829) (lf 1008913530592428078) (lf 121508719730829) (lf 121508719730829)) (node (lf 7084401006900703232156) (lf 9298275991627431346204) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 107598678076773038304034852) (lf 8707502790911056789516) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 17248821441)) (node (node (lf 8412526040113757855906) (lf 1026937272601968724) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1044949476249747592) (lf 9372080991117006307372) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16846266603) (lf 114358739402766) (lf 16846266603) (lf 16846266603)) (lf 3440955)))) (node (node (node (node (lf 286727) (lf 3195211) (lf 286727) (lf 286727)) (node (lf 31338833158153) (lf 1144037459983581280) (lf 31338833158153) (lf 31338833158153)) (node (lf 5436465167) (lf 8265006135112823734324) (lf 5436465167) (lf 5436465167)) (node (lf 1957999) (lf 10335322138) (lf 1957999) (lf 1957999))) (node (node (lf 1171595) (lf 105562444947520) (lf 1171595) (lf 1171595)) (node (lf 1532083) (lf 8264979098121896673304) (lf 1532083) (lf 1532083)) (node (lf 8120967255) (lf 806222408020246540) (lf 8120967255) (lf 8120967255)) (node (lf 16443416757) (lf 130854501072956) (lf 16443416757) (lf 16443416757))) (node (node (lf 12416393353) (lf 1008893187278503966) (lf 12416393353) (lf 12416393353)) (node (lf 1126004373065261234) (lf 900818891990007836) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8265145767599913156766) (lf 1062963873282097232) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 2089087) (lf 9445732873716808532038) (lf 2089087) (lf 2089087))) (node (node (lf 1302685) (lf 1135014320561684532) (lf 1302685) (lf 1302685)) (node (lf 17114341567) (lf 9150620975343705309214) (lf 17114341567) (lf 17114341567)) (node (lf 131407277777095) (lf 9395798028) (lf 131407277777095) (lf 131407277777095)) (lf 3293453))) (node (node (node (lf 1597587) (lf 3375461) (lf 1597587) (lf 1597587)) (node (lf 1044936279962468488) (lf 1144050657881211000) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1712209) (lf 8412724206189379584058) (lf 1712209) (lf 1712209)) (node (lf 16040960209) (lf 8560181047596826542106) (lf 16040960209) (lf 16040960209))) (node (node (lf 9961593105864873598986) (lf 963877532842246168) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 516135) (lf 9298122867041077215256) (lf 516135) (lf 516135)) (node (lf 16846151899) (lf 16577151002) (lf 16846151899) (lf 16846151899)) (node (lf 1121531563521933496) (lf 120960238452816) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 120409073901723) (lf 1008913530189774888) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738221977629) (lf 900825489059872796) (lf 35738221977629) (lf 35738221977629)) (node (lf 123710025212113) (lf 7305604282303086018568) (lf 123710025212113) (lf 123710025212113)) (lf 70927023841401)) (node (node (lf 1843393) (lf 954870336271843392) (lf 1843393) (lf 1843393)) (node (lf 12953559225) (lf 8486511172588747358248) (lf 12953559225) (lf 12953559225)) (node (lf 1621361843598311524) (lf 1071933684510654476) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3440927))) (node (node (node (lf 11074117765) (lf 3162479) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964941) (lf 9297861658262689251352) (lf 59926403964941) (lf 59926403964941)) (node (lf 14430150867) (lf 1144030867007455316) (lf 14430150867) (lf 14430150867)) (node (lf 2056437) (lf 127554355527716) (lf 2056437) (lf 2056437))) (node (node (lf 10403111059) (lf 810733699330375708) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 8412426952121298173980) (lf 1515577) (lf 1515577)) (node (lf 139103322218715) (lf 13960110160) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926889607277) (lf 130857453863016) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 6241624093) (lf 1008913530458210348) (lf 6241624093) (lf 6241624093)) (node (lf 103916399599773) (lf 8486466129995403804700) (lf 103916399599773) (lf 103916399599773)) (node (lf 1876069) (lf 8117459179931387346952) (lf 1876069) (lf 1876069)) (lf 17249067257)) (node (node (lf 88255274414894044026257412) (lf 125357748478052) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027736546106338197510) (lf 1008916279237279788) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016041) (lf 7305604285601620901902) (lf 16712016041) (lf 16712016041)) (lf 3391797))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 61026049810447) (lf 8264916047727113371672) (lf 61026049810447) (lf 61026049810447)) (node (lf 16376307922) (lf 9150548947436481200212) (lf 16376307922) (lf 16376307922)) (node (lf 8121131109) (lf 14898937898) (lf 8121131109) (lf 8121131109))) (node (node (lf 1237015) (lf 1116978478823964700) (lf 1237015) (lf 1237015)) (node (lf 12953526425) (lf 7084324429206577840156) (lf 12953526425) (lf 12953526425)) (node (lf 52232909938719) (lf 103358656905267) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304224719085) (lf 999913472794427460) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 34636696870927) (lf 1116999921649516590) (lf 34636696870927) (lf 34636696870927)) (node (lf 9298010295745849426076) (lf 9150341752166807830558) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 130307766132901) (lf 6936669403027247153164) (lf 130307766132901) (lf 130307766132901)) (lf 3227907)) (node (node (lf 8412526040113757855876) (lf 1135023663659057236) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 876623) (lf 1026930677881012270) (lf 876623) (lf 876623)) (node (lf 1941613) (lf 129751902421006) (lf 1941613) (lf 1941613)) (lf 3408193)))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 1106053) (lf 1106053)) (node (lf 10920940888539839889416) (lf 1117018065000661092) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 7449862223) (lf 1144024268595511348) (lf 7449862223) (lf 7449862223)) (node (lf 13503584176538449985582) (lf 122056126218266) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1206980094170578948) (lf 711652313336627224) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 4094074917) (lf 9297996766251510611992) (lf 4094074917) (lf 4094074917)) (node (lf 6510256153) (lf 135799081828364) (lf 6510256153) (lf 6510256153)) (node (lf 974951) (lf 14764703812) (lf 974951) (lf 974951))) (node (node (lf 50029859676187) (lf 1116999920575774750) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548349) (lf 8486313007608072929308) (lf 1548349) (lf 1548349)) (node (lf 9371950412022486253726) (lf 630578719186059272) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358985967) (lf 9445732879214366670928) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 15100797081) (lf 109964250529850) (lf 15100797081) (lf 15100797081)) (node (lf 12819226783) (lf 6641611585233067819048) (lf 12819226783) (lf 12819226783)) (node (lf 131407143526567) (lf 122055186694156) (lf 131407143526567) (lf 131407143526567)) (lf 3244303))) (node (node (node (lf 872488965) (lf 3359079) (lf 872488965) (lf 872488965)) (node (lf 58827026554915) (lf 6198808653873847435288) (lf 58827026554915) (lf 58827026554915)) (node (lf 184724396580942) (lf 9150611983537613340730) (lf 184724396580942) (lf 184724396580942)) (node (lf 15906709713) (lf 9445669799132769419290) (lf 15906709713) (lf 15906709713))) (node (node (lf 9597722761) (lf 1026927927625547800) (lf 9597722761) (lf 9597722761)) (node (lf 1515687) (lf 9298167903037351002136) (lf 1515687) (lf 1515687)) (node (lf 9224371956933029675162) (lf 98417297096740) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615675) (lf 130855843250256) (lf 8389615675) (lf 8389615675))) (node (node (lf 8043618172539944263818) (lf 1116999921246863400) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723839311901) (lf 1008916278163537948) (lf 68723839311901) (lf 68723839311901)) (node (lf 17248821471) (lf 9127362568) (lf 17248821471) (lf 17248821471)) (lf 70927023808577)) (node (node (lf 2886000675) (lf 1026926277485690944) (lf 2886000675) (lf 2886000675)) (node (lf 565315) (lf 7084360466799689891884) (lf 565315) (lf 565315)) (node (lf 136904835916005) (lf 8191246158425383026700) (lf 136904835916005) (lf 136904835916005)) (lf 3375401))) (node (node (node (lf 1543626759) (lf 3342703) (lf 1543626759) (lf 1543626759)) (node (lf 103915460010125) (lf 6862900447727854010392) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569875) (lf 1026943873765376096) (lf 14698569875) (lf 14698569875)) (node (lf 2056439) (lf 7305757420083579682852) (lf 2056439) (lf 2056439))) (node (node (lf 1946361875) (lf 878307490923020316) (lf 1946361875) (lf 1946361875)) (node (lf 8120639541) (lf 6420223628153316507676) (lf 8120639541) (lf 8120639541)) (node (lf 123709890928797) (lf 14899634270) (lf 123709890928797) (lf 123709890928797)) (node (lf 70926889361469) (lf 140753461313646) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 12684861595) (lf 1116999921515298860) (lf 12684861595) (lf 12684861595)) (node (lf 139101174472885) (lf 9150593952646429409308) (lf 139101174472885) (lf 139101174472885)) (node (lf 59930430971941) (lf 639588115719241740) (lf 59930430971941) (lf 59930430971941)) (lf 141304358772929)) (node (node (lf 99517413499043) (lf 136352865214584) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486430125394151096454) (lf 1144024268058640428) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 9445471634152094990350) (lf 1925227) (lf 1925227)) (lf 3359031))) (node (node (node (lf 11342520455) (lf 3473789) (lf 11342520455) (lf 11342520455)) (node (lf 131404458745999) (lf 8264925054926368129048) (lf 131404458745999) (lf 131404458745999)) (node (lf 6376054855) (lf 9298276029010826690656) (lf 6376054855) (lf 6376054855)) (node (lf 8389566517) (lf 17180917802) (lf 8389566517) (lf 8389566517))) (node (node (lf 5838725143) (lf 1144000076588236828) (lf 5838725143) (lf 5838725143)) (node (lf 16711622809) (lf 9150359765465805717532) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424664121374) (lf 114361222430788) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224653501) (lf 1044956066809086020) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10671579287) (lf 878304193998700596) (lf 10671579287) (lf 10671579287)) (node (lf 4362592303) (lf 8412526032412612132894) (lf 4362592303) (lf 4362592303)) (node (lf 9003074085041039229092) (lf 8117261023746805940236) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3318163)) (node (node (lf 6912598055) (lf 1026938372113596502) (lf 6912598055) (lf 6912598055)) (node (lf 1794255) (lf 8265096203806836424750) (lf 1794255) (lf 1794255)) (node (lf 1639370194860933164) (lf 1062927584633323534) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3178821)))) (node (node (node (node (lf 1597573) (lf 3178845) (lf 1597573) (lf 1597573)) (node (lf 92919941079177) (lf 1144039662764933220) (lf 92919941079177) (lf 92919941079177)) (node (lf 14966989007) (lf 7822284280641524072506) (lf 14966989007) (lf 14966989007)) (node (lf 16040911055) (lf 140747824168986) (lf 16040911055) (lf 16040911055))) (node (node (lf 11610988677) (lf 810731505138958360) (lf 11610988677) (lf 11610988677)) (node (lf 134702859460773) (lf 1117002668952191000) (lf 134702859460773) (lf 134702859460773)) (node (lf 6376104027) (lf 12013649934) (lf 6376104027) (lf 6376104027)) (node (lf 2023655) (lf 15972810820) (lf 2023655) (lf 2023655))) (node (node (lf 50031738707987) (lf 878296496611885096) (lf 50031738707987) (lf 50031738707987)) (node (lf 68723839311931) (lf 7084387479601361141788) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329693) (lf 9445363544462503018504) (lf 70925010329693) (lf 70925010329693)) (lf 140204578824415)) (node (node (lf 12953297049) (lf 1008913531397734458) (lf 12953297049) (lf 12953297049)) (node (lf 1581121) (lf 900822191330246696) (lf 1581121) (lf 1581121)) (node (lf 9076843046387410583718) (lf 140746884644876) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3227925))) (node (node (node (lf 106501) (lf 3539303) (lf 106501) (lf 106501)) (node (lf 90068884532267570048622602) (lf 6862891440528599253016) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15101206729) (lf 1135017070146060352) (lf 15101206729) (lf 15101206729)) (node (lf 130857723298000) (lf 9445732849527552720922) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1712271) (lf 1135014318682636312) (lf 1712271) (lf 1712271)) (node (lf 1466535) (lf 9150620972045170425880) (lf 1466535) (lf 1466535)) (node (lf 53332555767837) (lf 1466410) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599003) (lf 129757136912476) (lf 16980599003) (lf 16980599003))) (node (node (lf 1946378253) (lf 878300894926897196) (lf 1946378253) (lf 1946378253)) (node (lf 68723570745373) (lf 1144024266984898588) (lf 68723570745373) (lf 68723570745373)) (node (lf 1153045214564942032) (lf 122054918258696) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 70926889394241)) (node (node (lf 24741763391523) (lf 1116999922857476160) (lf 24741763391523) (lf 24741763391523)) (node (lf 1728707) (lf 7084387488397454164012) (lf 1728707) (lf 1728707)) (node (lf 15638257833) (lf 8191291194421656813580) (lf 15638257833) (lf 15638257833)) (lf 3522857))) (node (node (node (lf 11208302727) (lf 3539315) (lf 11208302727) (lf 11208302727)) (node (lf 103365704188044) (lf 8486213926217247342616) (lf 103365704188044) (lf 103365704188044)) (node (lf 6241820741) (lf 1035953272043389028) (lf 6241820741) (lf 6241820741)) (node (lf 2056403) (lf 1062939679261229092) (lf 2056403) (lf 2056403))) (node (node (lf 3557007385) (lf 954870333855924252) (lf 3557007385) (lf 3557007385)) (node (lf 3825541145) (lf 7822176177757792567324) (lf 3825541145) (lf 3825541145)) (node (lf 1008927827197329564) (lf 15570231400) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 114852675792889672658288700) (lf 1153024867290349628) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121508719730843) (lf 878304193596047406) (lf 121508719730843) (lf 121508719730843)) (node (lf 103915996946589) (lf 9150611967044938924060) (lf 103915996946589) (lf 103915996946589)) (node (lf 107598678076773038304280644) (lf 7674485122781442850828) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 17249050849)) (node (node (lf 125906229469349) (lf 139651400097918) (lf 125906229469349) (lf 125906229469349)) (node (lf 128106595147913) (lf 9150593961442522431532) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742763) (lf 990869989521440782) (lf 7315742763) (lf 7315742763)) (lf 3506487))) (node (node (node (lf 110512261243017) (lf 3408255) (lf 110512261243017) (lf 110512261243017)) (node (lf 130854635823246) (lf 7896017195049270280216) (lf 130854635823246) (lf 130854635823246)) (node (lf 122609976533143) (lf 1466487) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114405) (lf 999913472794427434) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429642899) (lf 878300893987373086) (lf 14429642899) (lf 14429642899)) (node (lf 34638576050203) (lf 7822203199355556839452) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862871) (lf 140749501890628) (lf 140202833862871) (lf 140202833862871)) (node (lf 139104664395965) (lf 1153049056546455620) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10671546511) (lf 1008905281906409524) (lf 10671546511) (lf 10671546511)) (node (lf 4228341791) (lf 8264979101420431556638) (lf 4228341791) (lf 4228341791)) (node (lf 1099008067021611172) (lf 90169349013516) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3178761)) (node (node (lf 11745419427) (lf 1144031966183538774) (lf 11745419427) (lf 11745419427)) (node (lf 1925315) (lf 7084387492795500675124) (lf 1925315) (lf 1925315)) (node (lf 16980484331) (lf 8191345238716696985614) (lf 16980484331) (lf 16980484331)) (lf 3293509))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 286725) (lf 286725)) (node (lf 8486285992611741450374) (lf 1117015865977405536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436465223) (lf 9297996781644673400884) (lf 5436465223) (lf 5436465223)) (node (lf 16980484269) (lf 738675005847797786) (lf 16980484269) (lf 16980484269))) (node (node (lf 221195) (lf 85771235647516) (lf 221195) (lf 221195)) (node (lf 417827) (lf 7084387477402337886232) (lf 417827) (lf 417827)) (node (lf 6510272597) (lf 98415418048520) (lf 6510272597) (lf 6510272597)) (node (lf 16980549813) (lf 120958896275516) (lf 16980549813) (lf 16980549813))) (node (node (lf 1677910025) (lf 954849991749959710) (lf 1677910025) (lf 1677910025)) (node (lf 138001528627387) (lf 9297942725255005323292) (lf 138001528627387) (lf 138001528627387)) (node (lf 140202699579599) (lf 1071965574978715718) (lf 140202699579599) (lf 140202699579599)) (node (lf 9445872513899808129212) (lf 8560280150977884684358) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 122606218043535) (lf 1116991672963498036) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575611) (lf 9150593953745941037086) (lf 12953575611) (lf 12953575611)) (node (lf 108203214782563847118569510) (lf 9395585036) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3195149))) (node (node (node (lf 1335435) (lf 3162463) (lf 1335435) (lf 1335435)) (node (lf 828755251310133384) (lf 1135043454868357240) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14966972559) (lf 1117002671233892410) (lf 14966972559) (lf 14966972559)) (node (lf 9372022478413690945710) (lf 936833390257668122) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 43433863667727) (lf 109964250251288) (lf 43433863667727) (lf 43433863667727)) (node (lf 1098981675319574692) (lf 9298113859841822457880) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16846135515) (lf 10335182874) (lf 16846135515) (lf 16846135515)) (node (lf 1153058410315284712) (lf 127556637229126) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 120407060603027) (lf 109964250382376) (lf 120407060603027) (lf 120407060603027)) (node (lf 68723570860077) (lf 9150422815860589019164) (lf 68723570860077) (lf 68723570860077)) (node (lf 8657838173) (lf 9445372551661757775880) (lf 8657838173) (lf 8657838173)) (lf 9445881518900173848766)) (node (node (lf 1581209) (lf 1144021520219095098) (lf 1581209) (lf 1581209)) (node (lf 1441222253865320504) (lf 1035937876733116456) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 57731273498665) (lf 936825693676273676) (lf 57731273498665) (lf 57731273498665)) (lf 3244315))) (node (node (node (lf 4630814725) (lf 3260781) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964965) (lf 8412417942723020161048) (lf 59926403964965) (lf 59926403964965)) (node (lf 6107603027) (lf 9298167925027583557696) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 114360215797796) (lf 974947) (lf 974947))) (node (node (lf 114358739894408) (lf 783712106397941788) (lf 114358739894408) (lf 114358739894408)) (node (lf 1368215) (lf 6862900449926877265948) (lf 1368215) (lf 1368215)) (node (lf 12839492374438441861148) (lf 2023492) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16846119099) (lf 130856782774366) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569883) (lf 109964250415148) (lf 51131384569883) (lf 51131384569883)) (node (lf 103916399665325) (lf 9298113862040845713436) (lf 103916399665325) (lf 103916399665325)) (node (lf 15772459235) (lf 7305757404690416893960) (lf 15772459235) (lf 15772459235)) (lf 17249067261)) (node (node (lf 55528088969221) (lf 116561655914580) (lf 55528088969221) (lf 55528088969221)) (node (lf 11953940565910645915652) (lf 9150449846254446313516) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136904835899593) (lf 9445732841830971326476) (lf 136904835899593) (lf 136904835899593)) (lf 3326251))) (node (node (node (lf 13355901063) (lf 3449251) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 8486258962213521129496) (lf 1433647) (lf 1433647)) (node (lf 134155184283858) (lf 1144050658216755320) (lf 134155184283858) (lf 134155184283858)) (node (lf 9224480056518695862450) (lf 13288128554) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10182981046451145162756) (lf 1026927927893983260) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 12416622745) (lf 9297915703657241051164) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701911) (lf 17181335680) (lf 69825498701911) (lf 69825498701911)) (node (lf 139105067180253) (lf 1044943972181000260) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 990895282651873420) (lf 1026916381881040942) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9298023808194401697964) (lf 9372062967922403770396) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 128108474425509) (lf 8781289767206029213708) (lf 128108474425509) (lf 128108474425509)) (lf 9482770506747171569856)) (node (node (lf 8412490009117514285188) (lf 1026937276360065108) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127557309112456) (lf 8486313017503677579310) (lf 127557309112456) (lf 127557309112456)) (node (lf 16040943843) (lf 120955809267726) (lf 16040943843) (lf 16040943843)) (lf 3506491)))) (node (node (node (node (lf 286739) (lf 3342667) (lf 286739) (lf 286739)) (node (lf 57727112224777) (lf 1144037463741677664) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989319) (lf 9298023803242437673012) (lf 6375989319) (lf 6375989319)) (node (lf 69826438291503) (lf 108861986488346) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1269899) (lf 702645114081869848) (lf 1269899) (lf 1269899)) (node (lf 1466531) (lf 8412553050711841521688) (lf 1466531) (lf 1466531)) (node (lf 6510272537) (lf 12013633548) (lf 6510272537) (lf 6510272537)) (node (lf 9298276040562678857908) (lf 140750105870396) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 101165338640520) (lf 1008913529518686238) (lf 101165338640520) (lf 101165338640520)) (node (lf 9224227824150620029082) (lf 7896017197248293535772) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371954918371161194654) (lf 1153035865829670992) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023726687) (lf 8191345275000580702288) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 15100797085) (lf 1144021519816441908) (lf 15100797085) (lf 15100797085)) (node (lf 12819325103) (lf 9298194927933650157598) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777063) (lf 108861046964236) (lf 131407277777063) (lf 131407277777063)) (lf 3326221))) (node (node (node (lf 1597603) (lf 3391845) (lf 1597603) (lf 1597603)) (node (lf 1044936279962452104) (lf 1144052853146370172) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 184724396580942) (lf 8486511182484352008250) (lf 184724396580942) (lf 184724396580942)) (node (lf 17248936169) (lf 8117504225823265783834) (lf 17248936169) (lf 17248936169))) (node (node (lf 81605370723245044522893318) (lf 1008889888743620632) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 93696104730989123072213014) (lf 8412724187497681911832) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967070875) (lf 135800021352474) (lf 14967070875) (lf 14967070875)) (node (lf 1153058410315186360) (lf 122059750096976) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 120409073868947) (lf 1026913083346157608) (lf 120409073868947) (lf 120409073868947)) (node (lf 68723839311925) (lf 7822284264148849655836) (lf 68723839311925) (lf 68723839311925)) (node (lf 141302345490653) (lf 90169080578056) (lf 141302345490653) (lf 141302345490653)) (lf 70927023841377)) (node (node (lf 1008911880251736216) (lf 963877535526600768) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 17248559293) (lf 9150620980841263448104) (lf 17248559293) (lf 17248559293)) (node (lf 1621353597059760168) (lf 1152998479011282956) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3490079))) (node (node (node (lf 1105927) (lf 3211631) (lf 1105927) (lf 1105927)) (node (lf 33538124849165) (lf 6198817661073102192664) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698586323) (lf 1008923977697722454) (lf 14698586323) (lf 14698586323)) (node (lf 2007267) (lf 129753378816036) (lf 2007267) (lf 2007267))) (node (node (lf 14161207443) (lf 878300893853155356) (lf 14161207443) (lf 14161207443)) (node (lf 4362543157) (lf 8486213928416270598172) (lf 4362543157) (lf 4362543157)) (node (lf 123709890977949) (lf 14764703795) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727732019261) (lf 140753058660456) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 51131384569869) (lf 1026915282369413164) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021037) (lf 9150548916650155622428) (lf 139100906021037) (lf 139100906021037)) (node (lf 59930162520133) (lf 9445624753240890982408) (lf 59930162520133) (lf 59930162520133)) (lf 141304358969537)) (node (node (lf 95119098552483) (lf 125357748936804) (lf 95119098552483) (lf 95119098552483)) (node (lf 127008023060679) (lf 1026930677746794540) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638012073) (lf 738668407033200654) (lf 15638012073) (lf 15638012073)) (lf 3424565))) (node (node (node (lf 1188963496369373188) (lf 3375485) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 61026049777679) (lf 9150359763266782461976) (lf 61026049777679) (lf 61026049777679)) (node (lf 134155184283858) (lf 9150593983432754987092) (lf 134155184283858) (lf 134155184283858)) (node (lf 8121131061) (lf 15570108458) (lf 8121131061) (lf 8121131061))) (node (node (lf 2080579607) (lf 1116999920441557020) (lf 2080579607) (lf 2080579607)) (node (lf 16711688377) (lf 900814493943431196) (lf 16711688377) (lf 16711688377)) (node (lf 69825364418591) (lf 103362079522876) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224719069) (lf 1071971067906097220) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 52228882915343) (lf 1135002772938129454) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808193998979228) (lf 6862999530218191224862) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 134705812644005) (lf 693631312992616460) (lf 134705812644005) (lf 134705812644005)) (lf 3252619)) (node (node (lf 1368103) (lf 1135023667417153620) (lf 1368103) (lf 1368103)) (node (lf 876635) (lf 1035937877135769646) (lf 876635) (lf 876635)) (node (lf 68726792478821) (lf 130851414065166) (lf 68726792478821) (lf 68726792478821)) (lf 3440961)))) (node (node (node (node (lf 1138821) (lf 3260753) (lf 1138821) (lf 1138821)) (node (lf 89464347826474012186542088) (lf 1135032459752079460) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 6375989263) (lf 9298167918430513791028) (lf 6375989263) (lf 6375989263)) (node (lf 13503584176538181550126) (lf 127553684439066) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1206988890263601156) (lf 878288798956634136) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 93091568025198314593337380) (lf 9298023787849274884120) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120868889) (lf 891811141905858572) (lf 8120868889) (lf 8120868889)) (node (lf 974935) (lf 14898937924) (lf 974935) (lf 974935))) (node (node (lf 50031738724379) (lf 1134993976845107230) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738222026805) (lf 9150395794262824747036) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843297) (lf 8117197971152999383048) (lf 1843297) (lf 1843297)) (node (lf 141304358985951) (lf 8560289170271767347292) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 1581215) (lf 954865384912748602) (lf 1581215) (lf 1581215)) (node (lf 17114325167) (lf 8264925063722461151272) (lf 17114325167) (lf 17114325167)) (node (lf 131407143297191) (lf 127552744914956) (lf 131407143297191) (lf 131407143297191)) (lf 3326223))) (node (node (node (lf 73733) (lf 3408231) (lf 73733) (lf 73733)) (node (lf 58827831894059) (lf 6346382606463792283672) (lf 58827831894059) (lf 58827831894059)) (node (lf 184724396580942) (lf 9150620990736868098106) (lf 184724396580942) (lf 184724396580942)) (node (lf 17248919761) (lf 8191345245313766752282) (lf 17248919761) (lf 17248919761))) (node (node (lf 1171597) (lf 1035935126880305176) (lf 1171597) (lf 1171597)) (node (lf 1515671) (lf 8486529178191163850776) (lf 1515671) (lf 1515671)) (node (lf 1810525) (lf 135800692441124) (lf 1810525) (lf 1810525)) (node (lf 8523833403) (lf 140751448047696) (lf 8523833403) (lf 8523833403))) (node (node (lf 8043618171440365453450) (lf 1135014319756378152) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33538661785629) (lf 1026930676673052700) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101305041) (lf 108860778528776) (lf 15101305041) (lf 15101305041)) (lf 70927023611969)) (node (node (lf 11208532131) (lf 1026927930309902400) (lf 11208532131) (lf 11208532131)) (node (lf 581699) (lf 8264952087519248678956) (lf 581699) (lf 581699)) (node (lf 128108608659625) (lf 8560181039900245147660) (lf 128108608659625) (lf 128108608659625)) (lf 3408169))) (node (node (node (lf 2617368583) (lf 3482023) (lf 2617368583) (lf 2617368583)) (node (lf 130304812884133) (lf 7822131139562495524888) (lf 130304812884133) (lf 130304812884133)) (node (lf 8043744303020015894674) (lf 1117015866312949856) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023635) (lf 8117414159328276348964) (lf 2023635) (lf 2023635))) (node (node (lf 5704458259) (lf 109961632899100) (lf 5704458259) (lf 5704458259)) (node (lf 4362543145) (lf 6641584557038233780252) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218653) (lf 16577708126) (lf 139103322218653) (lf 139103322218653)) (node (lf 68726792364093) (lf 891816085010546748) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14832345243) (lf 1135014320024813612) (lf 14832345243) (lf 14832345243)) (node (lf 106115557073053) (lf 9298167905236374257692) (lf 106115557073053) (lf 106115557073053)) (node (lf 57731139018789) (lf 78074720927756) (lf 57731139018789) (lf 57731139018789)) (lf 17249050873)) (node (node (lf 125906229436579) (lf 138551888011388) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466154191170060422) (lf 8265096202707324796972) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976939) (lf 9529802766) (lf 7449976939) (lf 7449976939)) (lf 3408183))) (node (node (node (lf 11342651529) (lf 3539325) (lf 11342651529) (lf 11342651529)) (node (lf 104465350049934) (lf 9297942723055982067736) (lf 104465350049934) (lf 104465350049934)) (node (lf 122609976631495) (lf 9372063005305799114848) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852564565) (lf 103358656905258) (lf 7852564565) (lf 7852564565))) (node (node (lf 10268893331) (lf 1144021518205829148) (lf 10268893331) (lf 10268893331)) (node (lf 9150449853405299277976) (lf 9297933718055750565916) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105785658228184424395685918) (lf 135803645329476) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304224522429) (lf 1062970465587003460) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10671579279) (lf 878307492533633076) (lf 10671579279) (lf 10671579279)) (node (lf 4362592287) (lf 8486313008707584557086) (lf 4362592287) (lf 4362592287)) (node (lf 1062977070778040484) (lf 8191048000041778364428) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3326211)) (node (node (lf 11342766243) (lf 1035945575126450262) (lf 11342766243) (lf 11342766243)) (node (lf 1925327) (lf 8486511175887282241582) (lf 1925327) (lf 1925327)) (node (lf 1639378441399517228) (lf 8191246159524894654478) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3195205)))) (node (node (node (node (lf 1138823) (lf 3195229) (lf 1138823) (lf 1138823)) (node (lf 128104447402149) (lf 1117019164512288870) (lf 128104447402149) (lf 128104447402149)) (node (lf 14966972615) (lf 7896071256936496496698) (lf 14966972615) (lf 14966972615)) (node (lf 16040911023) (lf 846761396904886298) (lf 16040911023) (lf 16040911023))) (node (node (lf 11611119757) (lf 878300893584719896) (lf 11611119757) (lf 11611119757)) (node (lf 846777897163571364) (lf 1144024266716463128) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6241869851) (lf 16577052686) (lf 6241869851) (lf 6241869851)) (node (lf 2023639) (lf 17180917828) (lf 2023639) (lf 2023639))) (node (node (lf 85232590831888008332066826) (lf 878297596123529256) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 33539064504365) (lf 900822190524940316) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338129) (lf 6051171642093026263048) (lf 6510338129) (lf 6510338129)) (lf 140204578824383)) (node (node (lf 15100780697) (lf 1026922978950807610) (lf 15100780697) (lf 15100780697)) (node (lf 1441187619047702584) (lf 8264979106917989695528) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9076870068535266164902) (lf 846753700323491852) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277077))) (node (node (node (lf 2483134469) (lf 3309929) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532266470469812234) (lf 900805697581842456) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15101206729) (lf 1144024269400817728) (lf 15101206729) (lf 15101206729)) (node (lf 140753462198480) (lf 11006197796) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 1155209) (lf 1144021517937393688) (lf 1155209) (lf 1155209)) (node (lf 1466519) (lf 9298194924635115274264) (lf 1466519) (lf 1466519)) (node (lf 68725987057693) (lf 12617932860) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980598971) (lf 130856648556636) (lf 16980598971) (lf 16980598971))) (node (node (lf 4093878299) (lf 837764098019508268) (lf 4093878299) (lf 4093878299)) (node (lf 106115557187765) (lf 7896161312436369653788) (lf 106115557187765) (lf 106115557187765)) (node (lf 6913040483) (lf 127552476479496) (lf 6913040483) (lf 6913040483)) (lf 70926620958785)) (node (node (lf 55528088969251) (lf 1135012668542779456) (lf 55528088969251) (lf 55528088969251)) (node (lf 1859779) (lf 8264979109117012951084) (lf 1859779) (lf 1859779)) (node (lf 136904835915945) (lf 9445669791436188024844) (lf 136904835915945) (lf 136904835915945)) (lf 3162411))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (node (lf 129754989961380) (lf 9150296712871999160344) (lf 129754989961380) (lf 129754989961380)) (node (lf 761941) (lf 1117018065336205412) (lf 761941) (lf 761941)) (node (lf 2056371) (lf 1153011673150816292) (lf 2056371) (lf 2056371))) (node (node (lf 5704491033) (lf 963877533110681628) (lf 5704491033) (lf 5704491033)) (node (lf 8120639529) (lf 8264898035527627112476) (lf 8120639529) (lf 8120639529)) (node (lf 1135030266232520860) (lf 15839158380) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852565098911132447113276) (lf 8117459208518689669180) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12684861581) (lf 864786795295408174) (lf 12684861581) (lf 12684861581)) (node (lf 139100905971885) (lf 9298185919634883772444) (lf 139100905971885) (lf 139100905971885)) (node (lf 107598678076773038304280612) (lf 8117206980551277395980) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 17249050817)) (node (node (lf 99517413499013) (lf 963886881576763476) (lf 99517413499013) (lf 99517413499013)) (node (lf 127557309112518) (lf 9298167914032467279916) (lf 127557309112518) (lf 127557309112518)) (node (lf 7449960491) (lf 103363622961166) (lf 7449960491) (lf 7449960491)) (lf 3522871))) (node (node (node (lf 7379454317793297612932) (lf 3539327) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1071961176664227982) (lf 8264952076524132401176) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568553951430) (lf 806221308240166920) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114389) (lf 1044949469739221034) (lf 16712114389) (lf 16712114389))) (node (node (lf 10671546503) (lf 864777999202385950) (lf 10671546503) (lf 10671546503)) (node (lf 67623924883483) (lf 7895990175650529263644) (lf 67623924883483) (lf 67623924883483)) (node (lf 140202833862863) (lf 936857586157355078) (lf 140202833862863) (lf 140202833862863)) (node (lf 139104127525053) (lf 8117504250012521594950) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14966579351) (lf 1008913530995081268) (lf 14966579351) (lf 14966579351)) (node (lf 8523341883) (lf 9150422816960100646942) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 6936714439023520940044) (lf 1892455) (lf 1892455)) (lf 3211529)) (node (node (lf 15503515811) (lf 1026943869671735392) (lf 15503515811) (lf 15503515811)) (node (lf 1925339) (lf 900822192135553076) (lf 1925339) (lf 1925339)) (node (lf 15906726061) (lf 8560280120191559106574) (lf 15906726061) (lf 15906726061)) (lf 3342661))))) (node (node (node (node (node (lf 548869) (lf 3342663) (lf 548869) (lf 548869)) (node (lf 1384489) (lf 1135030260728823904) (lf 1384489) (lf 1384489)) (node (lf 6376005711) (lf 7822284277342989189172) (lf 6376005711) (lf 6376005711)) (node (lf 139104127590573) (lf 10335109146) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 352267) (lf 102263910064186) (lf 352267) (lf 352267)) (node (lf 417811) (lf 900822190256504856) (lf 417811) (lf 417811)) (node (lf 8120885333) (lf 1112497968739041288) (lf 8120885333) (lf 8120885333)) (node (lf 16443547861) (lf 122058407919676) (lf 16443547861) (lf 16443547861))) (node (node (lf 204809) (lf 954870333990141982) (lf 204809) (lf 204809)) (node (lf 138001394393243) (lf 6862999529118679597084) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699579551) (lf 1153057307581481030) (lf 140202699579551) (lf 140202699579551)) (node (lf 9335178535360133824700) (lf 9445723866517553774662) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 122608365592719) (lf 1116999922052169780) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575599) (lf 9298167906335885885470) (lf 12953575599) (lf 12953575599)) (node (lf 131407277777123) (lf 76970377691148) (lf 131407277777123) (lf 131407277777123)) (lf 3244301))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 1044936279962468516) (lf 1135043458626453624) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16040714383) (lf 1135017069743407162) (lf 16040714383) (lf 16040714383)) (node (lf 16040960233) (lf 990876586591420442) (lf 16040960233) (lf 16040960233))) (node (node (lf 9961593097067773902854) (lf 954846693215076376) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 516153) (lf 8265105198911463276568) (lf 516153) (lf 516153)) (node (lf 14832853147) (lf 12013748250) (lf 14832853147) (lf 14832853147)) (node (lf 9445854497302812360888) (lf 129755660517446) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 120409073885339) (lf 954870334661230632) (lf 120409073885339) (lf 120409073885339)) (node (lf 68723570860061) (lf 9297996768450533867548) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010313297) (lf 84671522357256) (lf 70925010313297) (lf 70925010313297)) (lf 9408965512754617893054)) (node (node (lf 1843353) (lf 109964048818240) (lf 1843353) (lf 1843353)) (node (lf 1441222253865304120) (lf 1117002670025932840) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 66527500754985) (lf 990868890010025996) (lf 66527500754985) (lf 66527500754985)) (lf 3490077))) (node (node (node (lf 9463472261) (lf 3309933) (lf 9463472261) (lf 9463472261)) (node (lf 33538124898317) (lf 8486204919017992585240) (lf 33538124898317) (lf 33538124898317)) (node (lf 6107619411) (lf 9371954901322555981888) (lf 6107619411) (lf 6107619411)) (node (lf 1007715) (lf 120957285662756) (lf 1007715) (lf 1007715))) (node (node (lf 1204243) (lf 878297595318222876) (lf 1204243) (lf 1204243)) (node (lf 2023591) (lf 7895918118056491204636) (lf 2023591) (lf 2023591)) (node (lf 12839492372788973043740) (lf 13289021510) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9372081034554964132026) (lf 140752387571806) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 4093878285) (lf 954870334929666092) (lf 4093878285) (lf 4093878285)) (node (lf 103916399665309) (lf 8265105201110486532124) (lf 103916399665309) (lf 103916399665309)) (node (lf 15504007331) (lf 891787497708224520) (lf 15504007331) (lf 15504007331)) (lf 141304359002337)) (node (node (lf 55528894341157) (lf 117661167542358) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 9298023798844391161900) (lf 1630279) (lf 1630279)) (node (lf 136904835899561) (lf 9445777877827245113356) (lf 136904835899561) (lf 136904835899561)) (lf 3440943))) (node (node (node (lf 13356032135) (lf 3539321) (lf 13356032135) (lf 13356032135)) (node (lf 25841409253391) (lf 9150341748868272947224) (lf 25841409253391) (lf 25841409253391)) (node (lf 14765695186) (lf 1144052857240010876) (lf 14765695186) (lf 14765695186)) (node (lf 2007157) (lf 13959299114) (lf 2007157) (lf 2007157))) (node (node (lf 10182981059645284696068) (lf 1035913685531148316) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 16711622837) (lf 6641602571436743295004) (lf 16711622837) (lf 16711622837)) (node (lf 53332690001951) (lf 17180917879) (lf 53332690001951) (lf 53332690001951)) (node (lf 139105067180221) (lf 1071965570347876420) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1302559) (lf 1026927929101942830) (lf 1302559) (lf 1302559)) (node (lf 9298023808194401697948) (lf 9372080982320913285148) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 130307497681061) (lf 9445372553860781031436) (lf 130307497681061) (lf 130307497681061)) (lf 3162371)) (node (node (lf 8412526037914533249156) (lf 1035944475614822484) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 647235) (lf 8264979110216524578862) (lf 647235) (lf 647235)) (node (lf 16846282987) (lf 122055320911886) (lf 16846282987) (lf 16846282987)) (lf 3350935)))) (node (node (node (node (lf 548883) (lf 3178833) (lf 548883) (lf 548883)) (node (lf 57728185999369) (lf 1035953271707844708) (lf 57728185999369) (lf 57728185999369)) (node (lf 7449731143) (lf 1008916279774150708) (lf 7449731143) (lf 7449731143)) (node (lf 13503584176538450182222) (lf 114359544709146) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1155085) (lf 702645109250031640) (lf 1155085) (lf 1155085)) (node (lf 1466515) (lf 8486340027006813945880) (lf 1466515) (lf 1466515)) (node (lf 8120885273) (lf 16577036300) (lf 8120885273) (lf 8120885273)) (node (lf 991351) (lf 13288128580) (lf 991351) (lf 991351))) (node (node (lf 1269787) (lf 1026907585788018718) (lf 1269787) (lf 1269787)) (node (lf 1126003273486450842) (lf 8264952078723155656732) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9371954918371161129118) (lf 5239505895649074839560) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 115457138711704186634747966) (lf 9445723872015111913552) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1302681) (lf 864793392365174842) (lf 1302681) (lf 1302681)) (node (lf 12819325087) (lf 900814494748737576) (lf 12819325087) (lf 12819325087)) (node (lf 128108608413863) (lf 114358605185036) (lf 128108608413863) (lf 128108608413863)) (lf 3162383))) (node (node (node (lf 7158066364012550996100) (lf 3457381) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 25841543503907) (lf 1144052856904466556) (lf 25841543503907) (lf 25841543503907)) (node (lf 184724396580942) (lf 9150593969139103825978) (lf 184724396580942) (lf 184724396580942)) (node (lf 16040927441) (lf 8191291202118238208026) (lf 16040927441) (lf 16040927441))) (node (node (lf 11745353871) (lf 1008913529116033048) (lf 11745353871) (lf 11745353871)) (node (lf 1515699) (lf 8486511163792654336024) (lf 1515699) (lf 1515699)) (node (lf 14698569883) (lf 936847139119169562) (lf 14698569883) (lf 14698569883)) (node (lf 2056315) (lf 127557308317776) (lf 2056315) (lf 2056315))) (node (node (lf 6862900449933387776138) (lf 1026927928699289640) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738221912093) (lf 8265006121918684200988) (lf 35738221912093) (lf 35738221912093)) (node (lf 15101321437) (lf 9127149576) (lf 15101321437) (lf 15101321437)) (lf 70927023841345)) (node (node (lf 1335331) (lf 1008911878976176192) (lf 1335331) (lf 1335331)) (node (lf 1153027620231151800) (lf 900815594528817196) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1621361843598295080) (lf 7674737324360576057356) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3227941))) (node (node (node (lf 1006706695) (lf 3285391) (lf 1006706695) (lf 1006706695)) (node (lf 59926403915789) (lf 6420178589958019465240) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698602707) (lf 1117010368754810966) (lf 14698602707) (lf 14698602707)) (node (lf 2007251) (lf 130852890460196) (lf 2007251) (lf 2007251))) (node (node (lf 14161240211) (lf 837755301926486044) (lf 14161240211) (lf 14161240211)) (node (lf 3825639465) (lf 9150296715071022415900) (lf 3825639465) (lf 3825639465)) (node (lf 121510733455517) (lf 14765416540) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926889492573) (lf 130857722298476) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10478164998020038606860) (lf 1026927928967725100) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115557138605) (lf 8412724189696705167388) (lf 106115557138605) (lf 106115557138605)) (node (lf 59930162520101) (lf 5682236762817187397644) (lf 59930162520101) (lf 59930162520101)) (lf 17249067233)) (node (node (lf 99517145063587) (lf 126457260564582) (lf 99517145063587) (lf 99517145063587)) (node (lf 127008023044231) (lf 1035937877001551916) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835670185) (lf 90169483231246) (lf 136904835670185) (lf 136904835670185)) (lf 3473717))) (node (node (node (lf 1188972292462395396) (lf 3391869) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 61027123585039) (lf 6862972505321892069400) (lf 61027123585039) (lf 61027123585039)) (node (lf 16376365269) (lf 9150593984532266614870) (lf 16376365269) (lf 16376365269)) (node (lf 8389566565) (lf 15838576682) (lf 8389566565) (lf 8389566565))) (node (node (lf 5838675991) (lf 1134992877333479452) (lf 5838675991) (lf 5838675991)) (node (lf 12416524441) (lf 7822194192156302082076) (lf 12416524441) (lf 12416524441)) (node (lf 105785658228184424664186958) (lf 108863664209988) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224719037) (lf 1153035862406725700) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10551960982613777399830) (lf 1135014320159031342) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564735) (lf 7896017198347805163550) (lf 1564735) (lf 1564735)) (node (lf 134706081079461) (lf 7305604284502109274124) (lf 134706081079461) (lf 134706081079461)) (lf 3260675)) (node (node (lf 3154452519) (lf 1144030866671910996) (lf 3154452519) (lf 3154452519)) (node (lf 12175328519692063621130) (lf 1117002670428586030) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 68726792429613) (lf 140747018862606) (lf 68726792429613) (lf 68726792429613)) (lf 3522881)))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 1204357) (lf 1204357)) (node (lf 10920940896786378440712) (lf 1135032463510175844) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7449731087) (lf 9150620987438333214772) (lf 7449731087) (lf 7449731087)) (node (lf 17114718443) (lf 129752707727386) (lf 17114718443) (lf 17114718443))) (node (node (lf 1206988891270258698) (lf 878294296514854936) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 103916265447589) (lf 963880281621315608) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120967193) (lf 1112497969007476748) (lf 8120967193) (lf 8120967193)) (node (lf 2040055) (lf 15570108484) (lf 2040055) (lf 2040055))) (node (node (lf 32437673615379) (lf 1135014319085289502) (lf 32437673615379) (lf 32437673615379)) (node (lf 35738222026797) (lf 9297969746852769595420) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510338141) (lf 8190984947447971807240) (lf 6510338141) (lf 6510338141)) (node (lf 141304358887647) (lf 9445732885811436437596) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1843359) (lf 954870335869190202) (lf 1843359) (lf 1843359)) (node (lf 17114325151) (lf 8486313014205142695976) (lf 17114325151) (lf 17114325151)) (node (lf 9076870068535266394310) (lf 129751768203276) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178773))) (node (node (node (lf 2483101701) (lf 3424615) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 6420169582758764707864) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 22549364817) (lf 1008916280579457088) (lf 22549364817) (lf 22549364817)) (node (lf 17248886993) (lf 8560280126788628873242) (lf 17248886993) (lf 17248886993))) (node (node (lf 1171593) (lf 1116999920173121560) (lf 1171593) (lf 1171593)) (node (lf 2023609) (lf 9150611964845915668504) (lf 2023609) (lf 2023609)) (node (lf 53332555816989) (lf 936847139790258212) (lf 53332555816989) (lf 53332555816989)) (node (lf 17114833147) (lf 122060555403356) (lf 17114833147) (lf 17114833147))) (node (node (lf 8043618172539877081226) (lf 1144021519011135528) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570810925) (lf 1117002669220626460) (lf 68723570810925) (lf 68723570810925)) (node (lf 17248821469) (lf 114358336749576) (lf 17248821469) (lf 17248821469)) (lf 70926889590881)) (node (node (lf 15235063971) (lf 1035935129564659776) (lf 15235063971) (lf 15235063971)) (node (lf 680003) (lf 9150395803058917769260) (lf 680003) (lf 680003)) (node (lf 16712016103) (lf 9445624755439914237964) (lf 16712016103) (lf 16712016103)) (lf 3424553))) (node (node (node (lf 4764852231) (lf 3359091) (lf 4764852231) (lf 4764852231)) (node (lf 130303739076749) (lf 8264852997332330070040) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 1135030264822464608) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 891802890871013412) (lf 2023603) (lf 2023603))) (node (node (lf 5704491027) (lf 109964250284060) (lf 5704491027) (lf 5704491027)) (node (lf 4362543129) (lf 6862945485923151052828) (lf 4362543129) (lf 4362543129)) (node (lf 139103053717661) (lf 15570108467) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792889672658419804) (lf 990895278289092668) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 103914386186381) (lf 1144021519279570988) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472877) (lf 9371954881531346681884) (lf 139101174472877) (lf 139101174472877)) (node (lf 64328745918533) (lf 6936615359831718608908) (lf 64328745918533) (lf 64328745918533)) (lf 141304224751841)) (node (node (lf 99517413531813) (lf 138551888470140) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466157489704943750) (lf 9150539918246993887276) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742819) (lf 846754799298101262) (lf 7315742819) (lf 7315742819)) (lf 3424567))) (node (node (node (lf 13490135177) (lf 3359103) (lf 13490135177) (lf 13490135177)) (node (lf 130854635823270) (lf 6862999526919656341528) (lf 130854635823270) (lf 130854635823270)) (node (lf 122609976631447) (lf 9372081019704308629600) (lf 122609976631447) (lf 122609976631447)) (node (lf 7852564533) (lf 129749620391978) (lf 7852564533) (lf 7852564533))) (node (node (lf 14429659287) (lf 878294296917508126) (lf 14429659287) (lf 14429659287)) (node (lf 1531963) (lf 6641611578635998052380) (lf 1531963) (lf 1531963)) (node (lf 123710025195735) (lf 135805256138820) (lf 123710025195735) (lf 123710025195735)) (node (lf 139104664527069) (lf 1153042459476590660) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12819095707) (lf 109964250480692) (lf 12819095707) (lf 12819095707)) (node (lf 8523358271) (lf 9150395795362336374814) (lf 8523358271) (lf 8523358271)) (node (lf 1099005867797004452) (lf 8559982881516640485388) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3547567)) (node (node (lf 11745435815) (lf 1117010368419266646) (lf 11745435815) (lf 11745435815)) (node (lf 1695883) (lf 8486529190285791756334) (lf 1695883) (lf 1695883)) (node (lf 13429788191944845590572) (lf 9445624756539425865742) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3227973)))) (node (node (node (node (lf 1335431) (lf 3244381) (lf 1335431) (lf 1335431)) (node (lf 101716168319113) (lf 1135033559263707238) (lf 101716168319113) (lf 101716168319113)) (node (lf 16040714439) (lf 8265006138411358617658) (lf 16040714439) (lf 16040714439)) (node (lf 17114718415) (lf 7305757414586021543962) (lf 17114718415) (lf 17114718415))) (node (node (lf 774704907278172292) (lf 837753102903230488) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857885867424759972) (lf 7896161310237346398232) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376087579) (lf 891811142040076302) (lf 6376087579) (lf 6376087579)) (node (lf 2039929) (lf 114362497499206) (lf 2039929) (lf 2039929))) (node (node (lf 85232590957988797898440714) (lf 878300894658461736) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 33539064504349) (lf 7822257242551085383708) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838175) (lf 78074452492296) (lf 8657838175) (lf 8657838175)) (lf 140203773386943)) (node (node (lf 1581213) (lf 1116999922454822970) (lf 1581213) (lf 1581213)) (node (lf 11806492703664705601592) (lf 9150422822457658785832) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9076870067985174806694) (lf 7305757406889440149516) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326229))) (node (node (node (lf 4630618117) (lf 3178861) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 7822122132363240767512) (lf 1417261) (lf 1417261)) (node (lf 1712329) (lf 9298113881832055013440) (lf 1712329) (lf 1712329)) (node (lf 140753462165712) (lf 90164517224484) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 14026907785) (lf 711654512359882780) (lf 14026907785) (lf 14026907785)) (node (lf 1564839) (lf 9298275989428408090648) (lf 1564839) (lf 1564839)) (node (lf 68725718556701) (lf 557107) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114816747) (lf 140752253354076) (lf 17114816747) (lf 17114816747))) (node (node (lf 6241361947) (lf 878304193461829676) (lf 6241361947) (lf 6241361947)) (node (lf 106115557187757) (lf 8265096193911231774748) (lf 106115557187757) (lf 106115557187757)) (node (lf 6778806307) (lf 129751499767816) (lf 6778806307) (lf 6778806307)) (lf 14167680482238421467232)) (node (node (lf 29140078370853) (lf 1135014321366990912) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459221260487139394) (lf 9297996777246626889772) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16712016101) (lf 8191345237617185357836) (lf 16712016101) (lf 16712016101)) (lf 3195179))) (node (node (node (lf 10134610055) (lf 3375481) (lf 10134610055) (lf 10134610055)) (node (lf 129753983254668) (lf 9297870665461944008728) (lf 129753983254668) (lf 129753983254668)) (node (lf 696389) (lf 1144039663100477540) (lf 696389) (lf 696389)) (node (lf 1859795) (lf 8117504231320823922724) (lf 1859795) (lf 1859795))) (node (node (lf 3556974597) (lf 1008892087766876188) (lf 3556974597) (lf 3556974597)) (node (lf 8120639513) (lf 8412471988117571960860) (lf 8120639513) (lf 8120639513)) (node (lf 1135028616763703452) (lf 16577822828) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224768237) (lf 8560181066288524214332) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 14832345229) (lf 878307492130979886) (lf 14832345229) (lf 14832345229)) (node (lf 139100905971869) (lf 9150620974244193681436) (lf 139100905971869) (lf 139100905971869)) (node (lf 107598382910851810972958756) (lf 8190993956846249820172) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 17249018081)) (node (node (lf 125906229436549) (lf 1008922874092453972) (lf 125906229436549) (lf 125906229436549)) (node (lf 114362699792520) (lf 9298276000423524368428) (lf 114362699792520) (lf 114362699792520)) (node (lf 16040960235) (lf 9530015758) (lf 16040960235) (lf 16040960235)) (lf 3359035))) (node (node (node (lf 1138699) (lf 3211649) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 8412526029114077249560) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951382) (lf 9127223304) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114357) (lf 12617023548) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429708439) (lf 878307491057238046) (lf 14429708439) (lf 14429708439)) (node (lf 94905178124558541550665770) (lf 8264925057125391384604) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140202833862815) (lf 1112503470458011718) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872513900345131228) (lf 8191291226307494019142) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12819095695) (lf 1026919680415924276) (lf 12819095695) (lf 12819095695)) (node (lf 4228243487) (lf 1144024267119116318) (lf 4228243487) (lf 4228243487)) (node (lf 61029942616135) (lf 738667309266403340) (lf 61029942616135) (lf 61029942616135)) (lf 3227913)) (node (node (lf 11745419399) (lf 1026943873429831776) (lf 11745419399) (lf 11745419399)) (node (lf 1794187) (lf 7822257255745224917044) (lf 1794187) (lf 1794187)) (node (lf 139104127639725) (lf 9445723835731228196878) (lf 139104127639725) (lf 139104127639725)) (lf 3162439))))))
set_option maxRecDepth 524288 in
private def p27281 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8d408881410226221c74686fd1da2092c2ed80950f161e3441387e70f86203411d80a507dd08d6674805507fe014c1fb808d1c36022c6f788d102da3b1c285888509b6112c672850f09ba1adc34186650d923fec3e88e730112366c200807f004e0094467809305f21e2c74688270dfa211c768824b0bb617dc11a854b04f2188c2a44885811a386c0448d9b00fe3afc0a188a7110a3fec049878d0fce3a743fe845b0781229e0cc808d1c363afc24e80891b36050c03f803b01261e343f3882308ba130c75f845d08ce148c75a88a70186041c6a148d180aa24020d9c0ab012901560468e1b0112366c09d808d1c36022c6f780551d7e06cc0cb81a1117d06ce0b6852f1d8d01560458def19ce39cc0468e1b0112366c671807f0286065c0d381ab0342223446888bf110a03b416b8375074a1fb443287d7055a01540d980c9007600440498f3b0ecd1fd643587f4913f01f4062488b8dfa1372441c08b1bde023470d816919ce39cc0448d9b19c601fc13380a5113e00ec44180931eea2422441c88b120a220a44fc89f120a263a484c1191fe908d603f8885118a233c0528235046204641f78f75012d241616b8f769203014c48589010112022c482843f0189241603b8893092e123424989111212241433e8f809203014c4804fff87663b3601f8ecd01253d8e2e78f629ffb03fc7fcc44b09013b4e1d980951d9b0f04055c78d0fce1ff2029c08d1c3602246cd813b02ce022c6f78ce719c601fc0ca818b031e223446882d71ff221ac3c88053082e102c7698ecd1d69014e05380ab00aa014c7bb4ffb811200ec6cd4ff98112366c03f87850076024a7fbc80310ba1e4a766ce730112366c03f862b0c5e3b44766824b0bb6025c3c58827108e3d5474e4ff5846a0fba7f9c82510d2203a3f7c7ef0fe221d23e6c8650f991f7e43c87de9fe30e4c13a4fb38b863eca7f7c5bb1fd53fb604683491efd3fae0fc859a9fd31fac1ce4fe3870e3f8a7d2c69705e23e927f3c6970b8e1a9a7f2c6971f493d9e141837b02221a3c16f80ed1ecd3f8e0fb82749fc31a5c17886790b961a9a7efc317046239827dcc6811f713eee0448fba9fbb0ba47e4c38b075d2aa67e48aa89f9f084479ec2ad1e7a1eca7b3c16f055a3d9c3d54fc99f923f3a7edc14b1ae53f5e46f873711dd1f461c88fd68eef1ddc3e848f981b623e27ecc28906a60b8434282a08f7321543dc4fd7811a3f5614586c306213f4e04482610112009400a860303ce096a7e8c6050e093f3e4e0873d14153f363f6886390ca218a7e5cfcb14161cac5034fcb8e6e1cc45164fc381163f0a152c28905493f263988733135d3f1e2e08fc5887e19027e1c62104f13f060468fab85163eaa7dfc6b70e013ef614482e105413eee30282609f7318043804fb78f9621827dacfb5140e1ce44d74fb58e6e1cf44de4fb38d0218042b88fb18cb21bfa7d7c6850e053eb63bb87ee9f570e14184483990aa20e242bc6970cfe0b9c35347798ef2215c3244fa98a86166a3e5c8710f953e9e36187228fa71de43e982ac8f6f1fb443287b6906721e4419459d840218742ce4fa58cf21a9a7d1c65d05913e8634482a29f3f040c1644f2585163c927cec28b0d321b0c332429f85120a7a151c28905453e6e0448025002a079c0f2835d04c13e6674c86cf1d253e3e0448f8f1f2f3e54737824f1b093e5612182451b2d28a65128a290e5e26e27c9c2511cc13e4635982ff85060bfa792c6c31e493e3e0448f8d9c9a35ec7c5c24b1c793e2639d8a249f0f097c1a781e684f71adc390427984f20afc13d4f839f060392536c2ef1f0d29a6536849114d13e1e07b810c9f0b06d41024f838ff21e76427879c9f03112c2354709894e04c214ec28905391c16384864b0e093dfe14586bd061d3df634e80f7089611fa7bdc6970cf62a8a7bcc28b06113dce34b8f729eef0dcc7afc3a5055a3cf43f4457b8d2e3d7a2bac5750c9a15ea7bacf3b10113dce178867d0d553dc63438570907b0bbc11545ad8ff616b43b9c77310793d5e7aa8f571edf210c3fbc85d0fed3db6174822b1ed70afc1d74f6985da1ab27b3c8650fad0f4e1dc83d29ecb1a5c7b1c2f10d592aa65148a030e6a26e2237c69d0c2e100c22785010d8211fc160872288cf119c327846e845b192c32d8464845308a4159822c95470bc43554aa195422a8c554848515613d8617986ac9ebf0bcc3554aa1953e2a9c2438aa0953f122c2488a9e9ebb08042a185989eb719ec3524f5981fe141c1cb847f0cb61c8a11cc08704711ef643487bc9eaf0ecc2a8803907851db604a87870eda1fdc1e14f558aa217ca7a9c7891ea3213c4104f4f8766156402283c29e9b00dc106806e9e971dcc3e14f498bbe100a0e5c04507660f0c0e58f478ff61ec641387b09e8b12a433247bf90d61efa797cf2f0f7d3d0e25684028f5f00f43d78095810202527a0c05100dd3cfe33c86a88153020c05447ff90d21ffa79ec8790fa53cee43487829e73015c0544f29872e1adc7944f3790d21e3a79ac10905913cce43487a09e631e8c797c86b0f213cb642388270f151ebe0e4878710ba1eba795c4b90ce21b6a794c69909fe1d1c3914f278d3607e41644f2587220c42791c3910d860c32790c42701613c7e04e82629e3b0b3414081c706520a5278dc53d0b0507660e681d9005d) (q (ReplayFast.packedGroup 6 0x209c440476b90ba1daa401c85d10051f6643487d88ecf21a43b3480990d2212a3edc8691049192642d864887df202c1f747d990120fba156c7db05591f5e3ec82ac8fab1f5c156476f8faa0ab2008c76f00211da63b480108eeb1dd400847718ee200423b5c76b00211d9e3b380109e7310440418f388f871a5c3e146ad8ec21ab27f5c69b1fd53f9e34d8fee94531144514427b8d3209ea7eec2f11fcd167634d859c9f531a6c7d44f698ea23f72384c08d0e113d6634c8f589ec31a5c7b04f5b8d2e3d6a7aec6971ed12a8e34b8aa29e431a6c7ae4133811a04ca097c08d025d04d60468134826f023409b43d787720f5a78ec08b1e4102c604580b086230a2c188430f85160c3a393c6990e4d1c8634c87208263023409844558776115204fc089013d1aae34b86aa8d4f1a5c35346a58d2e1a92392c6990e49034614780d085430a24150459b8d36166a2cfc69b0b3d165e34d85968caf19dc78e43d587720f521e8c3b907a115261de854888fb1a7423e44838d3a120a23fc69d08fd166632b85989fc31d547f04f7b8b8e3dea822c45709b5410e1d9810708be01b41e087f50ef9410620f8402a0631294818503f87e6136a428c82710a140f638686129e7f1094250852f1e7d1db601f824f0ab21db202dc05900b540d6040903480b7016c164503b8baa184a81cc6ef00da3f3e16d8fcea06f108c250852f0a1507ae01a81eaa06700fc8195035806640ca3c0c7e70f0140ce049878d8f1a1f9c40c843083d7041c03641e383d600640f1503189461992817c03f0ed91f7615687f10fb91e8e43587a28f0b21ac3c24edb8776100a76bced70d9e3b6a791c28b1e45213e4d889c30e6226ea1f3c04307d20f9c23184c707822086410884f0ff138d625084da9aeb38d46df81451ae938d60a0814d1c6940b63608722861b0a2c1c7830ca057017c803850ca05319642f3859b0c49409e145830ca003400c800483790ca20da812c44b0cc9216642c8648a047007c0f247ad90521eb2810c03f0aa21db280fc45d0985407640e88109083210443588109faf00fc7eb80948f3321ac3cc501b88b63ffa7fec69d1ff9120634e80ff09011e6e42e879aa03307dc13b5017820e01c601a807086170a2c1854ce9894233a27fcc69d1ff140560158402a0271c7c28750118d7a0c2a807c3bd0cc9403628d84c4a0170ba41d750098fce1e3240ec86b1039401e34e8480a00b1284287500389421c5c296850ea00314bc0af84a10a1e136c26e871b1ff71a0c3804ff58a5210da7ebc78d0fce206421b4fcb806602527dac69d0d3214222ccc2bb0cc216622d6c5ad07851bbe019806e8dc71b8c37786649f4f09d43124f898372097a7bac28f051a00ba7b1cf2d0be93cfe0c0850a9e2f2064411842f07d2130a789cf0d1e2614742918f169e273c3478785171e253c3628f85290a4a3c321fbc023002e027a0fac3b91e4e0b241e983d503ea0fdc20e802f08a211fa79dc17b02fe0b22672c1f11e35211e01d80991e5a17ca288c827108d143628883f30a19323e1fa83fd0a1528b630f8617080528a607d847e93831a641c88fa68e471a6439149bd85120b941504915811a0c261458308922328a448889bd0e562702488c7330e7228b247ec06d0f1f1e3c434877a8d5323f4048c0911f6a3e24501418999ca04e444283ff0112022c79d8c8f1aaa04fc6c884dd09be14bc29b8d9300a605b447e808d011619f435482b505620b9c0c482f3112523f60cb88fd122a1ce44884f3b8276339609c83ff011a02246b48ce51c2605247088ce98a5e1372673c0950f0a21ac3be806c99cb04e404680891ad2022c6e4841519ca2622406c80d07dd3396044808d1ad20ffc26e84df0a2a14d422b8e0f1c16338e1d9803f085e0f044dcc7f51021242e01f8901812a23ce21788cf8f1a1f9c40c4309871e0c22442c3ff011206ac0cf84dd1202233c44288f3028a050c6c448f39b2205047424885811a022444248cf92023f040ca81a5033e06ac46f888d119e242c02988f30e9a125c47548f3917e237c1ff808d07ee143c47984e91d0e384c17c8e6a921723bc39488a70c460bb47e449018356067c0d283ad0756014c4808fd7111a23ac482867d0cfe236407088c8920b1a5c3544901920a0eb402981ab07fe067c26e819512161494480490b811a02244858999022235a44c4c1491c2124260888e10920b0eb402983a9075606ac1ff819f09ba06540d2808d07ee0a2c3e88311067a143c7e586530c96241448488ef1172036c4c4490980a6188c25e86a9140524160468089011637946c88e111d6e05b409d88be920302340448d910276384247cc2f90282233a449c8f91125234634b8f628eff21743bf48a79fae23aa356c69705da172435648878d2e1ab2442ce091ad20534708488390d6210243bc6971e7d1f0e1798f3e8f43224c24b89108c47237c39688f28603172c03f423585060444180411385060c02052c87910ed02467da89b880ff1a5c17886a680ab127c0b6811c80a70ffc046808900fe0fdc0458d9b1c3639cc6f7805500a623440b68ec70a1e1f444428ffb014a04e40cc819f02c2220c746824705f20324048878b0f06209c43487c30f4208ec1f6811e814b01544428ffb00a60fdc1ff808d1c36022c6f788d102da3b1c28787d11ce602246cd807f09ba) (ReplayFast.packedGroup 6 0x131e82880e90642131a831c45d20c522061e0882109851bbe019804f2036029c377806d06fe03b40f788808bb3147467145d78bb608f2230c42f10221e1422cc03b0292024a0b5c051079105a601c83b3093a0214408880f10261fd41f78f370efe0f042eb85d9014e01b4037846108b220b40b4816b05b607bc3b7514b8a46116c217914993720f028a3c03f01250e9616a83a4a28b17ac12f514383e2169410a47b783c207942df88568d7712b409941fb805e3dd40fd82c8874b085c3db83a48d731ae435d840287030e0438751418b4620a289fc013003e07a22c5c3db00ba162a89ec15f09b540be1d9902e8e8f1adc3a386fe8d6b1ad4089513b870a409a338c671097e1b6a89cc745072a188413d4c618e5e0ddc1d04c5d8c96193c27d847f05821c8a62dc6190e492e9e5168720974b1a144de4ba398b62e9c5d285a31745316e62e85a90b4e316a62ecc610b4a317289bc813086144d620584310f2a02a2899c6b70e45403624d900c901b020c0b6849f101a029a898c4a10846100a897c03d049e0252896c409086144ae0289129a09a449e87a886aa24b136c27084990d921f6441f85f4a2470fd46478509072e1c82890c2950422447e3dc87cea233084488c855ca1e71284879511d82aa446e25384daa23320943da511787fa136a88ac52d20d53c5e8048f16a22743ec21751118d921372887c77f03d5443602881eaa0d7108c8355069a0d21dea08ac7bf0f0a02042ed824b07de025c04a8115000a08f20d7c1af0ed1442e7ec81e2a21300ec09d80c901261e0c3c387ff0f360f24854848d01c9441e32f85e8a20b06c43b451018816440421747958f2a2062881c7d9101d44064078f37205143fe407842ca1fb00dc85b886b21f71e0440c50f98bb60144202886b1022203c40988830ffe1dfc2f990e1a1c20f2a3d7c20d04861eba87bc6f109b107260d881c8a1eb200c40950f3884a142a878c5f321df210443550ed8bb643ae44185f2a1d300cc873c86b21cb233c04a50e3893a0fba808c43120222042870c5a51e81437e20e83d2a08700e4821480d8f2a2032823c039208d002e1e187fb0ffa1ec43c081c9001601ba7a3cf470391437602b8411014d436e2ed83ee8473176c11c438f826a0e3c09850d985a61a8a86bc26b1e7143561628276a1a7137426d86830d721992868c6c3219f0e4439050cd904e1b62865c44b08d142a624283c8904742a404c479f8f3e208a0c2c185030e0b22864c451200d431e2128402a18b128426c445588ea1152861c1d5005d43063e4829480c3177411c405f80be0184164504d881e413285fc01f03cd42f62d88624a15f0ee485750bb80ce0b2285cc5df1e8702347a1438f871e1fc285bc20d1e8142d61258864a16742a4049458b883e162a858c2570096027a857c5df208141560559054a15b19fc84f508b807e422c04a50ab8a6e1372854c0ab0785039e01480c703c20a4407350a78486416a852c4730791416e2ee81b120b5428e81886650bc6100a848c3b32121423e20a908ea14306dc2c48548a13f0b9c482509d8052079284dc2e70541426611f8094a12f05d40585095895e199276dc6f70dca40c476d8664a1270e343f850918292118c438508f82da029a54fc78b0f063d2c79b8a9ea11b0264845c7870fee411a844c2e30541421e22f8870a10b1e0c04c5083831602c2393c3910d861c9a41cc41704d6406a3ebc8390fad42063c3877f202d41fe1d980510eea1ff41e0507d8d1626f279ac10b1e6941ee23d8102a0c7126c83150798ffe1fca83bc555078541d63418702a0e71ffc3bd50718fee415a837c7750ff941b67a58238a0d71c5c28440fd8d8a0c3207cc0f901fa00ba834cf37014d419e0568f2f047141960d88238a0c7145c2614f4388463d0a830c05d005d417e2ed81b10eea2032800c4232001415e02190568b0f06dc2c3505d905a20d282dc26b047141663c18096a0af116c1e0505588c60f12829c149012d003e799849d023e003c3ec5051893a413e064811ea09b15fc1e5480590a22012825c04f00d941260198092a08f117c1e05039807e0f0281ac47319c940a602780a6a043107c1e845878aca161c2a4501b809e02a2809c42100c602c2808c785200700ec04a4fff812a00040544fef8d860e44185400982da015400480a69e37117c42e4ecd8a5e1284211850e8b17162c1e94ce580ae0f2254fc0a9001608e2440c033207116b61d985ac88df187c23748798ca640a2438c0811d99211e040884690df101481a486b880a10c2434c081203521961d9902090bb02047ff476d87661db242dc42320250156042805490b31a4c67248558d1611aa425c497153d08de0438236847b021c11e48298d263c6a2c2c6930b09160e349858287830ecc1e0423b810e08ea1e2c3b307890efe1d983be87870ecc1e146a38d1e1a8a388c6910e211c3e348870e82430214090411f810a047a1e5c3b507950476042811c852b0a0414a40ad810602b2053c083014d0f261da83c88127020404940978102025a04cc08101311fc614590108fcf108c80147bb8fe21eea3eac8650fa91dd63f387748f8b1f9c3e2479f8fce1e7a3cac7e70f290fbe43583ee8ed321ac3b447a790521e9a417c855105d20b64388858904f21c4437482590e220b23f0c8710fc11ea643c87a89017))) (q (q (ReplayFast.packedGroup 6 0x224130825f06261bcc3f683a1059a0b5435546f3811201ec12f81b904c20c4c3e686f314220b6490a897f03ae4802379c08900f6097c0dc826106261d5450a8f89125a075c3794f8980f6081c90047b18f621dc2613cf89052921d60f782108de725fc166867305291aae49681d712fd01ee394808b0c5209e44b2807b14221aac379899d10ea26cc551c1ab034a27f424b88b090eb0de42f587ef142a18147ef894c8fdf0b64334831b0d660e843f786d88de7284404687d11f823de41878f7f0eca0b0432d81a70a6622c423f848f13e51aae045862904f2259431886350bd61ca418986f3239228544d9866905b20dcc1d087eb104e1b6435986b1133a1f4450c407b811618a413c8965011218d406286310bd61ca420087610ebe1d2c3aa89b31432285430483730d221ac403d831310ea1aac4ce834b8696062243ac6670cfe1b644bf8875059a3eb41d046ab85060bdc4d986ab23ea2a8c2bd82cb06ce24b4458818b184e03b4487407b8112009400a825b00f647d455181e680f727f401280150cfe01ec0f352178b963d9290ac66d0529484e170829f8d0a0a7a908c75905da21da7b9c32d133a08ec50a407b939601ec4588497092628447b989e2a41f05848fc520d8cf21a92905c6b30225482639787118d621c42903d205142219fc55152058916125c4f988b100f629b2901c0891f1e097c4a652018112097c1308025002a079c7cd835b0313062447151ff804a00548568f6503cd08ee046834d1efd08de3de8f33047608dc1f6800d023d47f64138860a3f714bc0d651f98dea13728fbc68b1f0125761a78260918b25740cf88c4a3eb0b9c35551f385ce19fc14f51f18faa1f1c13851ef8d163ef24f5c9eb140e12fc4ef4841908217d2445c1611115072e0d881ca93d747bc25d84bd13d547be46c84b911dd47b61dc83bb23613f26176874d1f9147ae33e857aa3d31c640c1850ea3cf204443551e582c647822c7c21d0b1e3e1237dc6fb0cc9443e250841b0a56143a3c9d10f0f25466e20a919aa3c3012c8f051e387f618928f0c253013d41ce028907310d50a76172829c89e7018c40b84f310a20fb430751df80ae4132007c08505f21774007501da03a13128eec3fb005d41a6834806ca16f0e2c212872481a708bc069876898731cd461c50238026408a429c037216d1f163e2885287b310641ec91db80ba0f4a8ecc03523af102c027843120e743ec0374e77848639da7a0c0511e8241cc82651d585f2051408f51d3819605cc09851d185c60a728e7c21b036a07828e6c56f0ace1992279c421102e203c42887db09e613bc0b3847101620f5c132857d0c29472e0cb80b0a2e714648b951c9875a18fa8e3c28306f61f72086c2e5021947161ab8704a1c300e4408880f10261fd43ff877f21c20f0a8e1c409086540560d090b0860f02342588307202933962088ce4a38345bc8bc515b80720f02672c7ff1e6e015c67280a708e2456a8dfc3fd0bf6137a8dec0510795411609c90448be31fec28885f0a37703fc23f4f218b623c8287bc4a10a5a43da85dc0652175446e01d8093119e21aa5edc159223510d6294843497ab2f6c24a8bd4a37302741304815902a10ba84cc785213123ce4798092a36f0ecc0a39086a36b013c0f55041877241023c7c04f081640a43c79182a367018c21083d0a36303dc80351af83ce097280ad015026946b6027840b2227444c03651ab802642fa673c04f0066339a8d4c3cb234f43d421851a58052079a8d1c47123431044672519f80a21d9a8cec40b085d466e0b69028a333051c0495197828e46561268098a32713fc1cb8724a323058c04f50dfa00e437c23f468f8d1e0b7c07687d4a31f11fc4254bb1865e0cd41918bfa95d72ec45d98ae7062a2baa5d9cbb106320c7c5d9518b809e41a40374bb98512462c8c78bb9064e2b9a5d8cae917620cac5dd518fa3160c8418f8af4a31b0a4c658518b85160a245df8bb106722ba28c4c2471f2639ba8bdc28b051245ea54dca9b1f2636241248d8495372a6c6cb518782c20da28c2d185178e2ee418a8bbea30b46145dd83211765461618d832d17613e4e1258f92a30700e40365181807e02528bfc40b015123f602788fd015145f60b086f509c145ee0b083ad0dea0d9a004cf331e6e105400451798aa20f0a859c03f216545de02b91349eef03ec0174c4f8d361a643124c4d8d160a8a54dce89049a39321d2c37303de0e9254bca97189a2a642458a9a989b123c2468c54952f313454b8497189d309e0f78f76815b015c20880ac96470ce418f8c2696232d745888321164545d628e9173880e10d28b8c40b086145be4dc8430a2db010c1e0516b8862010c8a45169961e2c848b3c32116a9436609d885c9da719b486c47778eee21d2637c03f1da531b6027806e98d7013c89a4c699bd235544328dde95432b44561832115890156798805490972a844258c69091a12246364c6998d6124c637484b892a212c2478c68a2cb016c03e5163844603128b0c45d20e1457e2ea84090fb145760b3847109e9440e8818432a2b7059c2855071829211647a984c2903f130c838881ea2b3127426251578936101c1f750db810e436a8aad14f10221fd482b5153879a18928a8c05707950e4e1c98276a29f148c2174f639ec60262384c1550e11453625681790a15) (ReplayFast.packedGroup 6 0x497c6c851a79a2200e493b92391b3504ae6cb80b71a2204ac93a8d92825700e4095914b1b2104ae0c084251e7e14bc25084710a1e1c2c0958d99234e05ac6c6901304ca10c48e7903a825749dc6cd8529025549de0c087e6a47314a491c52758a3a04aa3a4c74904f549ce0ba8708a4e3204c8ba526f84be0db2936d07d05421a14270422783ee089a935c387075d3dbe91591748bef0f0c7b785f6a4d3175420787d8a4cf0e2c392526580a2410a931c45b1d7549862ca83d6a4bf116c2919210a4bb00e492dc405229541760db8548888f111c82e52598baa17d292bc71b0d8d495606a876689d713ac1f7525388ae1fd48ad525186b6079a86ac2c121a9493e196834aa49b032c017524b85120a340f35249880a101c75152478bb6175473852458f3a0392921c045229526e643589b922a1490610f821b059148fe9158430a47b3d3c8b7c40522dd48ee4dc9174a473117c90852378052078291ac043238148ae40887f522d93e16210922a8b1b16347c252338fc21dba918c4a702654876042921ca45f012412f50c383be430a84ec017213948b6144828d03d13d4e7a98098a4571a6c34e806307ad48a60ba8132a37f46fc304481f88c6207a913c409086942360a3908c8157026405583c0a44b00fc872d0e5086110362aa81b10819488e34d83d680c306c40305221881e05aa90fc40521c30144870521d893e1f6290dc28905160daa90cc28f051604d290ac45b18dd484e343846aa12b12c484a5211878248264dc8436a40f0ff430452058d0a0a82901c3e507a5480604a84090f1947fe00d802d03c147d614b81e287eb0fd430451e98d3a03fc1644f478aaa3d1a8eac6fd02c233a28e7c809101d40f6209903ca2db117c8b651bd807e3e3c4355199878641fe4dc9172881b0114206400f828a003a406c41510193ffe01c907e9767102c7ff47ef8e721fba5d8cbb117650d2e169834aa31312748ea49eb827227aa8c1cf5b23fd45f629991e8a06b010c8cc4411882240d28b1c313231145460229076a14b00dc83b507b80ca41ea849c2d32429415602491cea0a30ddc90450478822454235ac53722f90df61be86b4a08b04fc82848598b4a21620c3c425030e0e54058500f86a6484a7f6c7570f8531361728c4c9fbb03dc7fc45878bca161a514c69d14513cc633d8fdc82433cc40904fdf9f1e10c27e0c2a103c53ede25390409f3700fc408878523313e3e4dc83c29f1308fc2a586089ee7129c0aa84dc8bb3117c2ec4f4787863c5e4dc912c9547059c09b4a9b8d1215c250cc4a10a5e136a50ac03f1423102c8a549fd807e415422c4819a07241148a3477588160ecc0418287050a013c01c84310eea20624f9c0512305278e20291bc939705e42568153026126ce1798904933b20444bfc40b229d259601f914a92bb15fc1358bec929b107420144cb8996100a496c45718dd1ebe0d885550f5d243e20188e38776403a095c42f02562042458c2570c11227e1f4842e910b19f4352423b80a208ea40ac4c3080e3d4440a46f38a4611640a4845d1e2d14e6106803723ad04ae3fa904681fb04ac07e440d9e8e0f0a1d2c04f20850e861a69092869748547db8ed28477103485241898d661b6a086c66b0b5201ee16e86a280a7062403d84010112005400e808b047618240298a11242e19e43e186a50b9218cc44f4053821a25fc03d8aa313660d2c4fe873d00a50d2e0d381a11fbd04360c484010476182403d90ad142225744d9810d13fa11040d388b1091e12544f989e309a214ec27d80530e662862086c07b215a28442458497139627cc45880f700ee043211dc23b136614e411d89b32422221211dc18900f6009400a823b142242b4379423b83122534046823b0e7a1ccc4fe8a19032e1f447e181a1121e26744b288e304620444703423b80f6014a0c4c07b153626cc1d28a110312022411d860504bd08ee302807b153626cc1d28a11125a075c1a582d9037225fc90a87cb0fd608ec4ce83710112022c1d0873d13fa11048b18640925b02243028f9b04bd0e9603d90ad12fe3dcc1d287c306c23f7a1d2ca9b136601ec856897f0112009400a8a15242e079c12f83a50d4a3d8433e88b101c2278a1d2c92d0112005400e808b0b421724313863304f203144b2806b00fa0e940d3873b13f93dce8568089004a005412d81e70b9647fa54dc07b0112009400a895d154628441768f5d120a19f454d825b0b96079a54dc9e312fe0d5407188e292bb01ec8568539954628421a5c07b06260d2c4d9819f1f8206ac0d288e3133a27f4458831f12fe42b47c4434b80f614e44bf90ad0696284229cc3151ee50d2e044831304c218140c4ca150e72014a03dc07b0a7226740c4823b01120d2c13041898a72267403d808d011225340c48fc11efe26cc50a83311b121aae7c98e88831314e44ce807b004a00543798fed068e062229cc6ab13663e3c29c8353110914e603d86ab13663e3c4ae894d0112009400a853915352576044895c9f1f1aac4d9807b01123e3c1d682609f1f01ec01280150de707a490146ab80f61aac4a686f3004a00540f48f8e9fbf22c406d88e28de71aac4a6807b0de63e3a7c4c49714211bce3558015004a14e60f28f890a721bca7c4c079139514e6044808b0a720312379c9fd1396481490385cf14211aae1b8807b0e52)) (q (ReplayFast.packedGroup 6 0x1bc0de9254a633139c743512f881644ba98bc03f21cd4c560db85910bc14c4e21890fb20954c4601990e4a22710148894f1b82763c6a892c45722493c8630e8f20a61f197c068530d9fee46828efd1df100a15fc2ea840f0c214c2e7b886870cbe1192984ce0b1d2a05b46ef5251a4a20792983c621072a1c827d8c6811f6215e2982c45f08ba369a831c72b0e623112403c2e924d51e0622c814920c51bbe40c86ee8477014411d88070f0207aa8b0c49b0a3a4582981c13b25a946d6409877f236944be28e842f21ea1042855c6f12155206e897881a8ae700d492a45458a8a15ca38bc4230c4a1c5c320530181ce031297fc4ad011a25361dc894ca5fb09648c84aa389322a8a384c1790e114bee0ab91e08a8f07f42a3859aa19719f4865524f8ec216fc353511f8e72493a5d8c295223e085258dc5bf1eb529f65218a8b063e29f2575caeb17622c6c583831716112c6e194831d16354be697c8b0e9cc309341218e609ad7368409f8d6aa5f30c7419a8b208bc317842a450bf849645227fec4a120d63ff43f344fd809242fc03e44f989fa13e4201524d80920794171924100b6493297bc45101f6034297ac67d12094bce01e9290a24f449c4f141158f0a4b1c0038114a5e3018c21083d2823b1e8c08e52e782ba42c2843d08719814b96256828b051e4b92971c6fd24f94b3640b912ca10f4b9c66e82bb055e4b342d0822b210e4b8c6588c810a724bb605a8c9aa5c70a34144804b04ae0782843c043191a421c8488c9b199e4a4411f92ef25c632f2843c3b3051642446679229210e329a966d2ed259a3382976d2ed19b94bbe1238cbaa5db189c66c52eb82aa4622974c5df22614b9e97380b719354b9e66e80bd25ce323497492e125d600fc04a878b1e9642a46588cbb198e429c2c58ce0a5d700fc97492e1012a1e1c3fb83c319b2155465852e9817a09549718c8d2122333a973c0bd197632f4646824721154b960bc8136a5c70a2c14486fd02c20daa970ccb1048632ea64fc86b193d4b7e89a800125214b7612a8364a5b7166c31240478112011c83052d9848e452296bc48d085d405e1069016a5ab00ec4795061851a0a3c1dc906096632cc41908b1aa5a709ac65d52d1849632ea90cc259013d46262539218a25f3ccc8c4400fa25e3cb4944400d9e660924006800ea59f0e5c80952cd881248fa965c03d21cd43be8779258a1e3175487852c9849e4802963c24b012949b6172926ca587092c9004803900608ea938c1eb21f644b27a0c037041a3d028cac2dd0421418e83187889fe7050401e919498e314a46384803900649c26c3cd87258635fa6c3c24f1b0d2f6649d81c3129d2e465da8b9103862f6227acff309e9361e1228d86a58b070c1a552c3849638fa960d2c1049a091c71f52c19ca2090c73a52bf807601046bf50639ea2418a7a3c0451e8d3c5e78b8f4ea0f304ec7104f95a4563a321e0c03f0f0a1fd404983c3078204e483c46fb8dfa3e52374c6e90df53e8e5978b550e5e2d5a329c6531f4508f61f6823ca57b05dc1819230a37f0f0c1e090798a96115c8df41ff880a10ba067c0cf08d507ee0fd81ff0591374683c916c9b9b3744123824d1b99421e09d908687d31fd406e83c0801b0be41f483eb023e003411e500d8a42242a7a9c03f029a3d4c369900c9943327c6508664a15300fc85451498bba4522579c49515e541e683c84109c6b14ac71a52bb8952144a904c3db07a1375e90483c29ba337441218dd6a5731bf430452b788ee142a21ac80f08694ad64098434a5671bf48df52b1890a46828a4c03f22914abe144828d03c14ab68488e5ea55721dc482867d09bd49ee144927aa0371e4c80d4e2d829a050471652a9a42a3c6290fd21f10d54a9e3689258a54b2044913522ba456489a216c52108593fa63e58fe8a54711f408152a190ae079a94fc1670d754a7634489bc87ab01741ea529b8a4e130a94cc53509b941a602790688ddf1df43c886eea52f42b40f350a9812a102c02b8783121631bc3ff90a8a52b092c1288dd6a52748ac8b8529188164392947c5db1ea94a262ea85f2a293105c1358a9f953e0252862c457211b45242185085807e42322fbc54b0bed08de17c8141046e421240cc7850fea2062307c6910d26183a7cac4a702b61372438cf851a0104ae29590c481cf04ac047887101ce39347ca928881cf21c4758812b007e4a2411f845f22da1fe43fe879d0f0202dc69f810710ba1bcc038813b1d76081c70b80e724e521c609588711f16422a438d28f025600fc1d99289047e092c05b8d2f020e45b422f86f310e21fe43fe8e6902761e743c08e0700e249cc10380e7802e039a924d24912154a3e0959285a50a422a90ec13b243a4212946c2f9046d4a2e2979004a513422c0955287880e14744855179807e45e2942c24b1ccd48c60aa923086870e141a187f0a45305542539228a4ab49540365283877a06dc01752818d0215e293fc03f23813e567ca8e6ea4fb0584270527b85c20b227c5c24f1f1549e62dd863aa37b092c7365099807e46f4435854b102242640f2412b816a04ac6c7521d88264872072c107027e039293ac52f0942216a8e7c425030202c2095c0b502552086204914a8987415c410849d08c604fc26151a78d3a1a64286412b816e344401c812b0812101c6cc8d93234e) (ReplayFast.packedGroup 6 0x1ef48049053191a0544653800d1975001e66585d922f60eb46678007027205740a98c8d194e127482987891ea2407a003cce11996421c145828906ce0d8c3649259107e212428887bd2012205c63d8c8d0102025404b91c3000e12dc8af4c7b99c2094c65d8cb120b64bb20b4cccb210e17ac0af8260817302e42f5862b154502e666e816919b2321463d816901720abc15d822b1902332c05a8c9b0a72102c658843104fe204465d854b21d9321606080b898f702f405c48cf9e5e45fa05cc8cf18f6342c05c81691996326c66c8c8d081649fc66048cf82d218ac6468cd919ba00ec04a87870fee45e466040b982d2233c3158cdd19b232ec2ed80b919023d5c66048cf919e31ee2f58aa3a10e332a467c0e7198109fe025924a82d3189c317862d193e233c6858c85016a2a8c64d8c811982102c9728ca718f609fc0b48431199e20449299314954733041d9828b051e338c64d8c811976334c041840b009e176c290880d220644045518ca6990b18bc66548cf818a039c6428c9119e633ec7fa88cf1f9533be6428c9119e643a46774c9f817a162c3178ccb191a02dc8018785102245c464f53578a52338a9aac507072e03fc391865b09054b5e1bf80ed0fa5046e3df81b121b61da408d85d68793013c205877d1002204482592d7079148e60219238a6a714048164c2f985e04445c253519a72052468843c59cc6092c6c541b3807e06cc1e245f987761374236440183be07543448289218610049a2934e8a8b17e42a2534f8d8e238a9a6cd911c8e090c734534b87161c8a9a4c6c11e89369e6b6813f1b4d38de0248e36a0d3102c8345347881648d2989c40b262547760738e98880310048ee534587fe0fe40174e3784364caa6bbce37029235e43508d76a68704fc09d8dc2a68300fc92f471188021822274c3fb0c110fd61fa92070a1d08d61bd8234870713a41c1871083130c9c0c44aed95da176299fc8d511ae00ba87ad33f21ea2d6a99fd33f15be168c570533f8b4e16a45ac51e387e2478a10ac2dd03de08525b2c7370e5a2d92993c5a10b362e8a59ad32716694cf65a98b4f0b522b7299dc1b70cc94ce60a385d8a66f0c9c6e04e379c6e1a8471c4d759aea3a1a99ace8d1d0e14847414237848e08da999c26b15f14c0e1729302a65f4cbc4754b678e622d9a998cb5316aa1cac5ab526180ce107c930532f91b2124446f532d906e160a6e0c7371d19368e6bb8da3028a3702995c1b503c941e61fc84da9fb719fc7e091f29ad73f6c6b5814920f135ae7ed8d6aa65305040a68e369daf4ca476b8e88a6531b4c3688ef495db2ce458e832515d949ee34c838b24f53f6e0a3813d1fb54c9e56c85a9166d4c0e150864f01a143d65af85a515c52ca65908b250e622ca2826c4bf097a27827cac6d50296118c5a2439383ee0e4a072c03508ba0392745c14910dd3a1643590f523411ec624d851920e107260d887b103913a0631082769b13179c2014d31807a2402508c045142117669958d311d023a0c6c485d92099377630e90129a6334c40608e829a6334c405a8ddd0bb246b474245d99cfe17646c480bd1a6217646c480b52651176699585d91d034cb473f45d9811e3a0c0628e7f264e4c049818e811d1617647434e8b8772022c29792e91ce63e54745532d9a6202ec994532b818639fc741916d0fee02dc40991711bb94c0e2158409080a101c2058e8b1d023a1c6ee83b901164ba40735109a2124c0a826c6f31d09366e02b8d9b20994ca61d28ddca64f4994698532588161fcc3fb8f370ffe204c86e91a109ce10ba866c4d108cd39ce25086f121ee137422b8e72a0e3118c838400f8ab2003a7a4c08b084e3d22430c66d1da6433443053239c8e444e75c820d1a71154e2ac85531de540e660a831518893e0e32f865909653b1e1dc841908053afe0e18e4a9d6b0afc15882249d3b05b48c54169809e102c21881692269243e86e879503fd17ee37285fb0dee243a739c13910b937be0be81832481338e6718e9c9b3743d48b8479f8192127401a879e9a8701448894ce399c6350c6cd83a51bdd386e3418f809b37338c6a193231d7e117c08380bb1d6a039c8b687fd201202d46cd8e73206a3dbc70d8e8d1d8e14bc37d4e738192010c09d8f832071338e67180b71bdd338e05e8d9b01863ad49928e1b08164c8c75f845f2116338c42e8515028e39cc37d8e8ca23f102c021809310ba447c96a5325817a3c6c6cd5323a6464c940608eb4a64b148c82b87f7102602d48ce8deea64742446cd511fa4aa1e0a768c2731e3939ce7398ed09f2f31b43be87f5214939ce1258e729ebf16a40e1911e853f0b8c14f43a78d260b540f88f5e87470a2417182c8866b0dec7c842a7874e0a9c1d1432386460c7419b8335164d0c8e1918b0706763012191c32506462c5a5fdc337064a2fea7c6cf971f194c6e18b8331065230128b1c063239d418e2ac8e4a8d57458c3554fb78e66418a2c6c21d0b191fbe0468fb686e30dc43f753158a5e4c6a93ac5672629493e176924ea193060c93a40fb81f64322685d0871a15417e043905e83eb42ec0fa44f3882613ca869c3fd21a54c8635f8402a63f1e0c8a3479f88ba407c3cf80e4a03f148c80f51ad806a148c08391aca63b3fbc286531b894244f292ac7ff25610f0e408880f10261fd43bf915b0786)))) (q (q (ReplayFast.packedGroup 6 0xba2a9cef50aa639622afc55f0c86158a573c55120c52a8e1908ae6953f2a8c54f4bed9452212a5d7c39106212e465c8813b175e349a5f5c53723f12ebe5e48baf0276383a5f1c1ab09b92f860d3807c975f04ec05b8dc91c16102c01d8bae97bf4c948a84bc982762e440618d26978f481c26e4b9182762e4402790431c152e465c8813b1c1e04ec05d8dc897232e444c4c13b13112f1690992069773204411f83c0976f31d463b8739188d2e4609d8b911c3204ec01d8e0b08122ebe22f908c972304ec5c8908b1c152e4609d803b028e08fc5c885df0c52382467192b90a52152c6eb8e0a9723381c1258e1695472a8c5e3872b17892a8e399872f17bd2a7e5f18bc90e722f824aec2e105d2079a465c5db048a17ca44fc79d04b213a2440c0391fbd1fe63ce825509d11bae34184648dbf1b7c37588e2809b095c8f98fef009a26ea3cec6e70df2238a005c0390015131e064849d08c6415c3f987f91e661e747a884c6909b1ae47fd4849857e0ac411548478a0646ea421c1f30c1a20a2089c37b022605bc3d687e4907f303c1948c368c2b1c3481e861507da15f4277847107a920e6250920e89831fe43fb8f511026227c26048158a32126c881480988ae4c523ecc4ad026102fe02080c9017d1f0628c849b102908e62ea840b049609ac54f80050002233c11c47bd80ba0f6c03e479ba1ba1e5443547978d6608d23c4c2e903ee08923b0c41b080504860b6919b093e0482383c055233504768cd816d093e032408e87908cc714b473946618086497a2cac0670b2a0f4a31bc04f24e117de1068f968b77149c21b45ad807e050c24e88808b330bb435344b7871640b220cc673065a0a52173c2e71fb5103633e89b287b312ac284434b86be3eba15ec67f21350aee33f82e7054504060808f76851f112c86f428d881610246b2427f89a6119210ac4d108c905a61219148823709ac01e8243153d0466121840c808f32640238cfc81cb032407240bf810609140d8905f02361dac3c887c1014e04642eb4007842a33740b48cd9000e08fc13f8cb11976092c1248c8d0bb2012c05f85c3255d09fe13f821582d233642f58633154505a6003823f051a085497092ef0b420aec157828b051217640b4822b03c618041b2819f243505a62d0828d0bd6421c665862b0b320854003823f25c2330401f804907b24abc9168169040e152c2d6428d842a001c9688cdc842b1684147828d000e08fc15d82af191a32c410a80bd04550a3e13f828d8bd6421c66580c1191909fe66e8007048a32ea10ac6610ca20a242b881e281d3018c2109202817310942978181200900360069258815b169475f4069a14e3cbc41c404d8e56270a003c007017602e40268ce1193608540568c8100d203a46468fcb0f063cdc41c8cba81d3152c66e827f196215646604069993602b4640804f0172338410a8cdd0baa105c03480a921d61e42056c0b900d202e4670821519ba175464d8417009a0ae4003865d051a336431b8721015a331c1ec857d0b621844074884d196233042ac82bc815b338c66e85d5198202b441f85f30a9615640748cb0815b0ed42ea808305160a3c79b880924d202b481e849902ce334c09b910f194e127466742bd8baa43aa146cce119ba16842cc83d923be331a10ac0b905760ae413e80070ca20abc31986350b3233643538069087e0af203dc669042a1cac3dd886700f505a6670857f198d01a667092d31935013600380b9009a0abc15d806904560f640b4828d19b10af65f68baf17de180c2d18bea851b0aec15c827d19c2326c663895d197505a621f800680d302e40348ce0817f012c129922c80d302e4003804d0b86173431b8633017e0a24034841907a6007489f8cc107660a341298168851b33742ea8c9b082e020c67180070172198432e8cbd254e20fc3ec84990bd23b1a034c00705760ae405c827d0b9a02fc11182bb057a01a41478c9b197605a4135808912c207645d740bf85760abc11280bf19c205a664d8cc1191a452465d404d8b761662003c0071995003e302872b137d001e05c8007210e17ac31e863b24f2170c2e585cd001e168439482bb055e089410382bd02d20224025922d009a0a3405a8068851b012c04481b9051a0a2c144828f03b225dc4c989d3013a0d2c18f933e809b0ee49788f75009a320401a806f23ae1dfc6518813225905a60b492f1096e31f48ec8c8a896f00ec80187870efe48046448c6d194505a6677816900864c5c9008d0482d331f464a803520e5003e843822319c202f46588c8d001e3302074c0492495003628892cc800f02e466590870bd618f4003831319c219743288663001a03a46678707198211b47ca40e9a10e17542048289231214dc6538085019204f40b480bd190200d425b925910861e6c2fb918d1196449407445f7a10e09fc2fb8cc0896f02f464080352312329c09e80c9210e175414486c909c2137422b8499096e20fc3cb85f301d2152c13f918c896f04f40428f3322be413c19088ca82d34624653813d0626421c2f58c8d00763d8c36482611771003605c8ccb210e17ac31e8007062633842ea8651055e0a2c1448139001a333c29b92eb02be05a46538c8d0192211c01d854b1ec602647e086c90f0e32c48c691850f362e44074876109222eda006c139210e1b5492c883f1092) (q (ReplayFast.packedGroup 6 0xd541ab80f10356065419f885901da04442ae80db182a25ec359811309c628b4933485987161d4463b81950356069452b80db16e10ce61c5875118ee026c189833f06aa0d5c07881950aba4c1c35f83388abb06ac1c58751034a157493387210c961abc2fc8859115e238406e89e090b3138c42c8895120e22a4450c11111412166448849311b51576099860b0c3218842ae8859112a25362498890912b038c06e889c90b3157442c8895120e17e424b867d1225216642c88e91122233446388db0d2607cc16885f914a619f4343883b11da4504472485989ba044442c88bb097a384242cc0db12f217e424b867d130d1576457897d01b6238218fc1ef15c10b2e46088cd03862392156c67703862ec2078c09b06aa0cfc1c5875118ee03c415682cb063e300a19cc7510c42499c863827884fb1a4c13e42cb855a0e2c3a8809b067e31dc0d582cb0cfa0ce4600849317fd0ce604d8355067e038406d8b1e85971d441768904855b026c19f81a501e22a443568a8681e30694078427d83e64b5a078c1ab01360d5c1aa833f07161d4463b8859092e2a4c39b8ce281370e2c3a88c77075e3f247b4819f035606940ca82b305963fbc04d86b701e209f42ae82ad067221666008b2101b62a2a19cc69306722c1c5938a3b15ae0a04336873703e2169c351885f25ae3a0457c4339892e0ce453b455d98062a4418fc0db164909f6078809b0d6e1afc360838b0ea231dc7b4819f1fa606940ca8fef075e0b2c0d58fc904fa0c7c933861f0806137450287ad1e250c7e36081330d6e1afc35784e30e360c7c94c80c10ec235ac476431f8d2604cc31e863f0bd6180c2d084dd063e2b8c5678b5b162a29240f881c30a7a19dc52988310ab90c7e18f8859170a30bc55888a181da044a18fc327063e306242cca6102222ddc3ebc0db14b909f6078838b0ea23da463b8fd3075e0acc04d86c10d7e1adc32d819f034a065415a81ab1f921f5c93384e310b21414212827d114225342ec8327063e2a0a530ce8d1d06149c710494d9482122c52148a19142125c4a64a5983e207cc5694a5381da471a4a6c48f168d22864508f67092e123c5c048a183e207cc24b8b9490b3142c20183b9200d1f5e35b86bf0d82192c32d861f0e36100c2fc918e8f5b18ac2b6c0c104c103c61c587511ed231dc7e983af0566026c32c86c10d7e03c40d281ab1f9215b430f87ad080515b61c5875118ee3f247b4819f035606940ca83af1fa63fbc159809b0cb21b0435f80f1151e1adc93384e30fae1eb4201842504fa22842b688591d1a31c474148a196ea2a045cb48598ada3a3442c8aaf0e6e2af242cc49717062eac5fa8c2d16a11f5e3b087ad943a280424b88b481e3186462d894d0b3d026e1c5875118ee3da40cf81a5032a3fbc0d58fc90e464c1c39084e30d76186404d8a8f14ca152c3018fb919d203c43d68abb182d1eb63d687d7064e0c8458947d79d1a3a2436787371c422e0c0888b508f5b2d845c68bf9185a2af22b6c31f06422d82078caa1172d026e1c5875118ee3da40cf8fd3034a06547f793070e421c8c1d782cb03563f2404d80f10c063ee47e38c2517fa15b45458a3b06730ce4549456d892e308a156cb7d16f6125c52940f181e20ab45b68ac501b6294a156c1f10d26182c1568c3318062a445f48859050203b42b642ad855a300424b8a76855b07c4349860b05020ab4076849718562f9c42c856d86fe1f5a156c1f10d26182c5468a6f114221641bf8a2d107614043ee80f3151103c65318b9d092e2e7a04dc38b0ea231dc7b4819f1fa606940ca8fef260e1c84305872309c60ebc16582b503563f2434c800714b2298404d86050c060ab44718a2d0a0203c2156c7231fde1c8430286030c162964271868d0c1603c49a9856c81e307c4078837b05061a4c53f8aad01da0ab43d6816f02222d242468b4e8adb42bc7fc409b8ea20e2c63b8fc91ed2067c0d581a5075e0b2c98387210e46138c7e981951fde182c52c8a610d32001c130825d0182026c8008641238a161c55a8a2d005a238c2b6895c956b06e40f8837b05061a4c27186990a024d2407886670ada29fc55680ed0fa61f2414a80db16212ab655c8a45155a2adc19cc73706723a3253fca7f14cf0dec141869301da0ab43d6816f022220d6586848d161d03c60f8869310b220ec8e380ed01e203cc53d885910761eec41a88250a7a16940e186772286410c2b04a6194c2299c55a8a33092e2b7255ac31f0bb1298656a8a6117322ad45c94aa195421762533cae301b6299a55ac1f31ecd2a8618f832115ca3ee456f4a5994b22dac5b484971499296655a8b7314b2297406d8ace94b3296456480db14ad296652c8acb1f722b445508dc094b30c7c7468737092e29647dc8a5e96e72ddc5b88b7315863ee499b8b78956b216441a87cb156a29445bb849716e12ad633b81c3052a0c7c5648acf092e28c2532c7210c321c8c35d84e3260e2a3c5328b8b14b6125c5c14a65956a2eac5d6849714c92ad65408be518f22ad45fb8c2d16b12f965f28abb96be036c55d4be58b522f945578a47063e04447468e230a5218bc7414be597ca125c5a84be59ece07bc24b8bf495032f9460b8b13150230b60f78f66951f2a3c61a8497185931de170834f075d31d621d8c478b820f725f7c03d232d158e2a3859b077a) (ReplayFast.packedGroup 6 0x298424b87c916be0a542df85cb16b2070c57040df8b420a0c0f980df1472290407981c90fba20ec4148a451f8e28f20e4c2d3059e29242e58a3281bf07cc2d080df05be299a06fc0ed03e60a0c168827d14a61f543d987c910761eac2c28583105205c41da864300ae0a5406f81c9020e085a17fcaff146e123457e40ef8b1a0a0c077837b05fe2bdc51b8b0516020b4407683350fc61f540f6822514b10bfe077858d0b420bfc5258a39148e290419a81f301e61f8c43088370b7e20a452242ff8b420c7c58982df05fd1636349869516950c7e16880ed06f6168414182ff16c22d4424b833516be1f8c2e5831f0fa90bfe076837b050607cc529876f10761f842c1864705fd03be1418ac714622b345618ac115a21a5407782d103e60de49198f90887310e409f8eaa887304442c683b5080a185c09f84391d75185e435880f1e6e437409f8dda8b1b04fc7504587a1760f5a2aece0f1c1a381c0438405076a338c7088e170a4e176c8814439a1b6479a116c38b0ea203ac3608721096e14040d581a5087e18bc11643399eba2922116cf5d152d053e5648ac7091a28c2075c0eb1f860ce2075c75101360e2c63b8313067e0d541ab80f1032a157411680530756069407584bb018a10e42c39299029e224a2c3d321174d12ee3a8838b0d32001c02f861f216d08b612c80c1151218f20a7c05301e20444075885907161d4463b809b06260cfc1aa8357032a157409983ab035606940c484bb097a08b40a785870d5e178407692f51549161e34c80070e461c8430b861f00be142c06290cb13d61d820a7c751032a026c1aa833f0266216402980f10222062425e838b034a0d5c63b814f157e036c60c414f90b2014c0ca809b06aa0cfc09980f10222062425e80eb075606ac1c58751034a0d5c1898c770d32001c24b8a830b0e053c32587210c3e18bc02f80c48b0f04446bb422d8a36161c5e48d7881d7014c42c838b0ea231dc04d8313067e0d541ab80f1032a157409981ab034a030c05e80eb2392186426e8a2d1eba1e840888189097a161c50f896d03e608b22c3c51b0a3238ca116c111031212f45128f67117106265c88d7281d702f41c5809b0756030c02988590ea231dc189833f06aa0d5c07881950aba06ac0d280eb045a24141898133029e06242c380db157d161e08884bd0f2e161c3f24189862604cc3eb814f8b420b4c3368497029e297c25e8737031247f4351414f8b42125c34c80070222038c0a78797046a2a9435787230e42187c3138a81204a142a0a7c7e30fca218c3d38ed3172214940a7422d87161d4463b831306ae0eac075822c8b0f1e9c282cb91029d08b61aa83ab06ae0e2c3a88c77120a161c2fe862709ba499c390822d109614142018985092e226a2c3c699000e016c31e861f1502161c164858d04bd161e2c3871b1e2628ec93e45878d321c8c95b866481d7168434c864f0cce192c391872109c6182c30c861f0c4e162c285922f200e03ac2c388bf118a125c453ca51114e2a0a462cc19114e2dda45fc007242e17248b2458781b622fc46283790b0e07cc16982cf119204442f0816f0c8e4cb43d548c994ba485c52648c5949e229c53a41138d66044a45fcabd14b6229e35985e18222044a2c3c37905061a4c0f987d314c5014e42c838b0ea231dc04d8313067e0d541ab80f1032a15741d581a5073628fc029864b0e46161c2f0888d1459178600386990c42187c02f86671512185c30c828305a2178445380c50c561d8446288bf14ca239a453c6170c42186414180c30e2e17ac51688ef118a22fc47386b304fa21b436e85250db1178616886210c32182c2d085e1092e2d7c5818acf0d2607cc529883b092620a45a1868716b5017e02f80b08bc319f453b4587919228b216fc2df05b62c5490b8ad480a70e2c3a88c7701360c4c19f835506ae03c40ca855d147e2a2431086190356161c9a586af00a6178451648618d260a0c5258a371462292419a837903e60b4c91945e1832a03c4141838b0ea2069404d835706aa0c4c63b839b111a232446288bf11ce097c1688a7f037209f486040538c321d442f586030c4e28b42cc88c911de239c47588a700a6168c430458787161d4463b809b06260cfc1aa835701e206542ae8a3f1512187c30b86210c3206ac34c80070e36142c543844b0cca161c30185e1004a28b22c3c58704bd2a260448a2c8b0f161c82e871725324c2a543c195147e21641c5875118ee026c189833f06aa0d5c078855d034a29de53b8a2c9503161c12f4a77911a124c46c4a3f90b20e2c3a88c7701360c4c19f835506ae03c40ca855d034a499c390865b0c961afc53b888d0ec218f48ea84030a0a29042328485147d29fe33b86730cda2d749278b6294ef0e2c3a887210d7e192c933885918ee026c189833f06aa0d5c07881950aba0eac0d58a77092628ec46c4a7788061414537c497091a24145a64a6181da0de414187df0f5209f417f81711696099c34a92d690b30e2c3a88c7701360c4c19f835506ae03c40ca855d0356069442c8a43161e03845308b3e94cb09f4531c7c9184d298646f8ba7147713741164859947603c442c811107161d4463b809b06260cfc1aa8357032a15740d581a515661acc4568751071628b45d392670d7e138c20181130a0a03cc5534a3b8ea20e2c63b809b0626))) (q (q (ReplayFast.packedGroup 6 0x8141188837111e165c315861919c60f74430488f99c60ee450e8a210b521cdc50789cf18ea280241bc231040a16846718837143a1e8451087370356280241bc3bd0772165c1de83b91fd6186449989350e5624da118c5a1077a0ee4118859b0566221a3e6c9350e5e24da3e5c32d1c82285c0e189348463168442b8697000e0814016801b13061f2c30286011f4a19e43ce81e512a224c417f81bf046226da3e5c5a1040a338c51087cb14461cbc7ae89b68f97081451085a107f61f2c4db80f1002218223e5cce307760ee439d8a011ec2221445a89e7091227d4344c4fb08f915de34c86b711c508162bb82050b421a243e5889b0fc1106616684188f97485c2bbc2050b420ee42bb85a5139a0f74344c62b106d15de2d083b9124a100621f83dc84630ca472842058c06223c2d087e90c02338c1de83b9080218fc10285770d121a1c3e585a70462261c4f483e100ee038445b47cb99c61a844994401887e1104118893512661cdc49542318b4e274a102c56f0c0615f444785a10fd21f34300800719c60ef401683bb004210048f182050d323e748e687cb106a21642d3899f0462398a3e5c71b077647fc010802b077249ec0d28195254512e625c88e08803223c30191ff0b421fa43008ce30c421f2c170926b067a10023e5c8350b4e289c3e58a2a8803009c010802b198a1002447c6010c06338c79888370c56223c2b781db114e168444d83bd07763e743b088bf9ed222e60cf836a914f1684671886111370ee403c83e091274b046c5488f8b4208a4798860119c601e44e989d70e721cdc4d481ab139121864e989d70e56276a2bfc3b919e215fc67c48598392257a41bc3b91d3615fc74748358f5224d23f4c3bd005a006c3db867b0aed1f864e685a313a51f5e79881e08f431e8451047cd92a625442d3891a8f971cbc4dd47a992461ce449947a1943a1ce44db47619352274c39c89d68ebb25f439a898c8eb31c6c8e647178916271a338c8a5092e274a333c8e1087a235a323c03311f9190e3f98f3721ad0a9634582a48c2f185c4a0831d12e9185e18b8315127516ce34d82c3058e1a647d3458da5ae1ecc10845878a963f7a2c2c3b907b915ee4e391ed1149157622f89c4898f04f4263454593c2150c4f444c78086131a2a1c3bb0772125c24588a923622772280c45b0b59139e4698991064e26fa25dc425011612ac6c4446983a60774017443980ba4822216cb3107930c541968b26874f023425390ae8743127409f901e86f33cc43db43398072466219ac47f25fe401a18fc40708590bfe3ac859885fb12a48e642fb8956473216fc7f507910b4e003903085a31adc33c87430e010aae39586b10ce10a9e1a9875d05c249aa0a7cfcd029d09f633d8570845b29a4249849717ad07264b7873912d505c60b8867f182619f462580e303322cea0b8c67f18262a7433e80e11895045e22086408227319408b8c1318b2072461e8c590922312c345907d0626122c628818f0332112c7be811319d211a208bcc6518b2045c2488c4a822f319462c8c3d0e7a08b42458c510d3a125c54e817108963df47ee841d022e2ea403a8a6c822f319476985a10cda0a4416c89db13b2045c2d38c5f18c61a1c2a180071e4219945f884ab029e1fb43e6829503721514201422d98ca30f462c81710e7a219c7d682a682e30cac1968b3b18ce1244625848b09ae1a0c0b8421783ae47420e4c497153905c6234844b18a1053e1b9839e822f304c6328171029e045a0b8c313022f31942d48c1303860b7433582950f9e1ee43e587eb022e46520a7cf5f18ce070c2d482dd06560c541948b3b18522f4c1d08bf110ea1eec433810d0e521cf462c84d51fa1045e0f78bf105520aac7af839d18ce0c541948c2907422f4a089c68316760e6c28a8b7f035a0dd40898c5109ce03cc2458c65081a15ec39482a70fda1fa43e687a902de0444614834d06922f4c60982810cae317c7bd85b317520e9c63141138d063f747be844b083a401423440f18cf6493a077c2d503e2070c33b912081bf128426e40a38f1a025a008c38b01360eac0758751096e14040ca84e306aa0d5c67484ad035603c40d2831318ee08b406f80bd0022028c077811314ae297c25e818926861cdc52e80e325ea2952089c1110312044c55384bd1555044e088818901e617843598ab3172214946bc40ef94f6294407988a68147036c0518b9101de04440c48d790a4e35c2077c48d16dd028e5b88c15022203b408940118ea203ac3609307096e14040d581a501360d5417f838b0ea203ac36087210c3212dc28081ab034a026c1aa801116a2291c2468b4a802303c41bc809b06aa1d4407584b70a020e2c36087210c32163427183ab0356065414181a506ae0c4c63b81f3029e03bc5218a4b1472223c520867301e607243e9876f0faa1f243f087ab052a0cd40b8848503620104051920b010a045c922801083930e2c3a881a501360d5463b8a3905a6072419c40ef906a03840778b47167e123c97a8b5281df123424b8a6f167a19f45a640df845a001c34c838b01360eac07583f30ea212dc28086c10e4218642c3860b032a4c1c25d84e306aa0d5c67484ad09320ff40d580f1034a0c4c63b823f018a096412987170aba10e4077814f05fa0bec2c68085022e0bfc06f8b1316c22d4452382d10ce6) (ReplayFast.packedGroup 6 0x362c7318219070e0e241c280b5026e0baa10cc569054e13a41028e970c663a44007821d040e362c3138c77075e0acc13b80b5053e259c0e18958840f08fc1dc92cb1d1d003e1028e9707f615a415386331d22189c274823f043a081c016801b00420fc472082551162079c6c5800f12ba31dc93583890162377c14f92de801f15a415383fb1c8222c46c584e904aa39fc1028e970c663a441dc8e8f044e08742f589bf136a157c41887bb001e3fbc4c8832710de084e10c82a90425003e6718569054e13a4113821d040e006c016800f03cd0a9e2b48227043a1ed430282a6801f42b400742a7936a081c016801b03ca0a9c4a047b58ad20874103802d003618140f28e41201e15ae5ec81bf038226022b4c601040a3a5c2b58e410ad2087467188a70f6a180c4a281bf12ee0b8415147b5840a170474b4227840a338c1cd82271d2e229c3da45c58b8a275a3dac3b91d1e081474b822707f613a411f86331d221f2c4588d8b21d20874103801b005a1f2c0f381b919c6089c274823f040a3a5c3138e9b0c663a442078e7f05aa17ac10c87b5215a209447e855f142d1f2e671822709d208fc1028e970c4e3a6c3198e91081e39fc10e820707f200ac3e587f9113e47cc47e8a271412231c8c98e631fde268c09b890585f2382a47ecce30e720c6c3e68fef133d227e671898b0e5e0c6c4c68fef12e51fe639d855b23e6262a207c3b91d1e103c6628cc1113e1fe46c58e411a62149c2908e9311cf475474a48a78b8216fc3b04897912e28bc39a8a08912f1cec3978a0c906f289c4d18a090342065c0d388f1122e3d9c45d455b8e761cf45134231914e289c39e8a08844f081474b8ce30462089c14486850ab6331447186b70d7a20dc73f8317133e1ccc4d24837906e18144a948378e66231c4ab455b8512239a113c55b198239fc10e8207044a0fec1de802707e233147208edb044d1f0e24389f0844f3a4c23382268463087410383fb077a0eec01383f10d2e19e443b90ad055e08943ce8edb08ca39fc7498e41044f11741498978844b00b400d856b03cd0876118821d0cf21a5c1fd83bd0776009c1f88877215a1f0c15782f1112e3b6c48f8465106d0876118821d2272338c113822511fa24cc2e689d291fb1ccc49b85cd13b50896112822712460b9e2e689a8842b1a0c10a4231844a089c671823105cd1f36515872f144d0b9e112822719c620d42e48924843b08941138ce300420fc410e8923123a0b9c49a87cd0e7624ac313919311f90b9e6718227044a087449189050d2e001c30286010f3a246c1738e7f0652247a482c91d124600841f8883512661cf4399892b126e3ca431388fd81620a7a007c9bb001e270a463c7390e661814517421d844a089c671821d118e257c47e85cb10b123f667188fd12e21a64003879c91fb1ccc2e5896a918f08742ad88c691ef0e5c13d48c7844a089c671802107e2189c2e5829f016221844638a270e7a1ccc5049193145d231e67188a70e721cbc8c98a2a90c3338c4df89bb0e561cdc4e1919313610876112822719c6087411847898b9a1d8214fce9b1bbe09ac731422187f200ac0ac8130843b338c1138225043a1e2411087f1017a3ad2110c21d044a0a7c30282211cfe185c4c8832912e51e2612d88930b9623dc4a08953053e1ccc4ab8fef044324fc30b8e7e843b089c110856b044a338c016801b0462087412b920503d10bae6ef8e9b1c1609ac17c895a843b088410e8223000e18cc062802107e202c46628f3a846317342e58760844b089c67182eb05d2089411883af071617342e588608463089c175822511ee0954720802b044e0bac11288f7067e0fe41aa813504aa08fc1dc8e8f1cc6382c0d887890c4e3a6c46382311bbd231e20785dd00ae09ac833895b0222231a3c4c38703ee09d405b878891ef170c274422585d60ba411382250ab60eba473ccc50f39156e662855a844b00841f882c305720afc1c3838b07121e7405883bd0772189c31986051fce08944a8895711ce24e2112c2e9044a088c0cf90b10189089611280bd11250bae016801b05d61814300891b125e0794807891f1193071c72045e1a10e33ca2adccc10f390bae1138ce3126a189c2ad89330e561cdc49b892b07161c8439291930d5e1b0c27184fb11ee248449480f30bc20bac24788968bc30e2c1d781a306261784460455b844e189c49a82050bd60fec2db85bf05da24c4304892f0a7a19bc2ad882f10e623249358fc9123a24dc473c60d1d352326176831306aa0cfc46089210d661b7425f92f5124d22d607088a2914f1ce439d8a04911f22dc39c88a2906f0384493423180420fc40ca80b0844f3a5c102c3bd077216841028231106e181430088a7111e089c2d489cf1fd62492453c3bd005a006c1dc8a1d1426254c7f5893303ca0a9e0e08e40844f20dc3008605000e08142d083fb077a00b400d802707e20ee444785a9044e1a6435b8edb0f3a3ebc0f482a70b2f18642cb42a7926201e411442278c0218140038ce3116a1ccc39888a7119224c450082270876478c31f422785d200b400d82a703d2089a464c3bd07721a6c2cd879d118b0acc7b548b5877a0ee45118feb126d229e1de83b9136e3fac491488f8c02001c67183bd0772283c34d85970b3618643ce82b3057e286c1d78733136920de1dc85a1077a)) (q (ReplayFast.packedGroup 6 0x81c26989ab05ce215c7b088b512e90b9e016801b0b9e4a5a0e2c1c102ae081c02984d509ae26c44d58053005a006c0e2849113763e9495041c580a6071413ec491137507060ab820700a6003c67183bd038209f426a86810e0226c42b886b713861cc42df89ba84fb014c0078ce3114e26fc74c86d1077a3b642b8867b0d4226ea0e0c157040e014c0078ce307f20ef40e08361114e3dc432084d9087626a20e0c20702ae014c007894102c60aa20abc20700a6003c016801b02ae07044df870506be0d8413e859703c109f602981c1137e003c382836112820d7c4ba8fb1119226d20e0c053001e338c13e81c10aea26d42a986cf1d310706671800f04fa0e1c76b805305ce0a444da85cf1246070c0e085c68b9f173c4d442e799c6003c13e83871dae014c173805319c6003c3648e990f5217e445389b48bf317bc0e185c792820d6c4ba427d99c6003c76b86c900a600b400d827d0b8e0b9c45392508b8f338c007805313761cdc4d889a90876190213ecce3001e3b5c1de85c504fa338c0078ed7005a006c90b92508b8b00b400d85bf0b9649420abc22702ad0e1e72d86cf1cb10a561dd83b90d11089e671800f1f31055e103800f005a006c0ab83870e0a0d7c1b08227052a165e7d981e8852b003c382836119c60a5417589530e7a1ccc4a589570e8e1a0c4a38495033a226214ac00f02ba1c12113c387040e003c3828361005a0d7c189815719c6006c0f08fb1052a089c016801b03c2247c464892e852b254c49d891b129e0b64399866d0ad616a44ab829522721f3c49c87b910e90e1e0ab8387040d0e763f6839c870f06fc671437d9cc6091472042cb801e027604e825e837f156c0d08a0882af081c0ab81bf06fa0b2c1ad91f285970df4165898b001e0a4450b8935038639641c3840d08ba27b21c3c3bb070e103e33e8464870f22ec07089ec85230ef4148437d801e0ef41be867b0b8a15c21bec02d003642b40f382cb91a2275a0dfc02d003606fc16581e903ca172c42b42cb805a006c1bc41bf801e0ef415d81bf052319ec2bc41bf82ae285c4aa88c91315055e103800f07761c1433c86ff0d7a0d7c1b08291037e055c165898113fe3fb4459846d01c22792165c35f06c200b400d8679037e07a4165893b02ba0baa165c35f06c200b400d8679037e07a418982cd0cee3a64464893f1fc2246c2b58e591c7e0a542ed87c90bea1f7c422837d1ea245620dfc3bd0ae215e42e391fe82af19e400786ff0d6e081c382835f131a0d844ab802d0d3e338c00d873f10fe3a647f0881d0f6e24dc6c381bf02ae38148ac8e58852319e400786ff005a1c141b0835f0d6e338c00d85150e6a1d744ab8fe10f6e24dc0df8e40840f014c0078ce311a60e1c20788ed040e1cec39a88f111ea19e435b86fe840f103c4768207215a2332103c8e1081e23b41c383bb05220b2c448859711e219e423682068b2f0a4420788ed070e014c469800f19c60ef41dd86c90e5e3b5c47a83671f3a19f410342cb881e23b41c3800f19c600b400d8f611fda26cc478867b1d32172c36781e705963962207c38700a6234c0078ce30e721cf439988f111c223d43a3868311b6125444881a711c10e1e02988d319c60e1c20788ed0e7a238426888db092a069c448440f80a6234c1c3800f19c60ef41dd8697081e238439a88f50adb001c37482d0881f014c46983871fda224426888db07f20eec1dc92ab056a401c24488dc870f338c1fc83bb11e2137c39c88ed06b319f4235435787f219f42fc42eb9b0e103a103c0e111b5014e02982eb0b920e1c1ac85b705da003c1fd83f907e2067c0ca81ab00220304287863d0c4a49ac1ab84dd040d15a60d2807c870f0d6400782eb04c200b402985bf0036172c7c3435980a60bac2e4800f040a0aa44a242eb801e3a640038ce3070e08141758359055206ac1d4820519c60ef41dd802b12a6252c46187310e6e255c4aa869922661ba44e582a685d70e1c102800f05d6254c0d281ab1132125c4a54205803608121c3c00f0b2e15b42cb800f070e02d41304387801e18f42cb85690e0a06ac0ca81a500223b3412e800f0c7a014c1dd83b90c720b041c3848323c616e454b4639918a0fec016801b07e20ebc13a90bd12b915a667181ab0ad1165e67181ab06ae15a6008821c86b30d541ac81a3078a254c4aa87371295157e27f89c0881f36a473b8e5a84a30ef41dc859680a7003c02982510c821eb431c425180a6003c74c8fc50c8203044a282511b150bae6c58e9904a3094473f42278ad63902029c00f19c60fe4015819f032a06ac098822706ae137402982a701821902029c3f911c223c4029872d11e9089e007801b013e089c46182a9878a3a62113c01b013e00ac1fc8131044e0a9e4c48da6844f0fe41dd84db09ba0886341846a843b08741108a0d0e562822110c7310e6e28ba10eca2714561cb45024219921a23844cd88a1115d081e78989c8840b067c04f41c58b9226a2026c1111c39003e113821d040a338c74b8569054e13a411f86270c663a6c748800f0372081c4df89b5038607144ba82191cfe47cc36988611d260aa46c5804d0442398c482899085530ee48738e8e843308fc2074207840a3a5c2b482a70c663a443138e9b09d208fc671840f001e081474b8569054e18cc748862709d20fe40158e7f040e) (ReplayFast.packedGroup 6 0xbac38d81971d3200841f880b107620ee47318e0b1d2a3a3c6ef85db00ae2032175c0990272014c1b38ce3001e110431e86190f4207cc34c8e99000e0fe447187230d16138c26f8e930d9e20da026c19705d61ce44cf804d12250bae4d1804d122d0b961fc802b026a157c09841c58f9a1ce43998a2e838304e41fc83bb054e04ee42a84de822f026409c800f19c60fe4015811703820a2434281c5026a15dc17287330426269417582a70276134445e849513dd0bae14486850aee04e400d809f06ba01340cb891885cb0a243428577013204e4029800f19c6006c4e1873113620b9404f835d0e0a26f426888a3092a26aa172c05319c60a24342857713861cc44d8802b013204e41fc800f038a04d41dd83b9054e04ec268852f114626ac23e848913590b4634183bb08c9070602981c112ea0b4423389ab092a121c45191ed13590b4667180530132001c17289c30e6226c426882d085cb1adc34c88e30d060b4607189aa8383338c1dd87330442026400781c10e0a055c04c813907f200ac15181350597272c4e042a39d2604fc70541c1813204e41fc84db038204e41fc802b02ae3ca40988f2304c601344b980e3132d013618c804c84c723ec071890683830ef41dd81570d32001c374415793de038c4c641178132014c67189bb0382055c26889e9022e338c04c80531376070426889e90272003c1fc802b038a04d409d820781ba22da09dc685051204e41de83bb05ca26f415186e923c232b409d8c92838b1a1435e83490e01055e1dd86eb001e1c1404c813907f6006c1f881c5060e055c1ae809f054d07164f4800f01321bfc34281168383084c34c86b7000e238c341868502af27a408bc0e3130d0266029800f19c60fe41de802d00360eec10381570382026413181c5022e0b2c26a84d704261a6435b80070dd23ee416881e8859700b400d8789114e079a08bc00f19c6098c16583bd0ae21a040e0811704610b2e0e28263013207040ab820700a6338c1de802d00360ee40f38feb05961ce418087a105d6285a180c73d077a0ee47f584d505ce2804175c5a31d2d0b2e0e28099005a006c0f48157040e003c1fc82cb09aa135c1b082d1a27a0982165c3bd0772026400d81c5005a079c7f58263143a284c29e89870cee06e40e0800f19c608c451384190c821f3c21d882f0fc2158215dc3bd153507160078ce304c6081c0ab81c1038a068411842638132003c016801b242e4a5c0dfc3bd0cf616fc2b8409d805a006c3eb81e88133026415d80990382055c103800f19c6027439c81bf038b338c26a835f04c5027604c81c102ae081c0078ce3038a027426a82638d0a3efc10941c582c60d6c1758952813b338c0078e99144e1b441038e51013a254c1228e748133081c00781c501320b4474c8263144e17bc04e895284c702640e2854b05a2081c0ab8ce3038208c4269868d00a6003c1de83bb0e721ccc4c58a2f1f3a268c18a826305960d92131ce51038e098c4aa42d199c6070404c820702ae1354109869909ae071400783bd0776001c37482910e7a261c16881c712a6098e0af826285a3084c7288315133e4474791429193c2281424a8487115e47b44f84213842628343998a0484271cf439a8a2a82b724ac39e8932813307040ab8207001e338c04c84d50cf2056c10982d1060224ac39a893684271a5c0ab83bd07761ba4157887682b7026433c820702ae13540e2854b0382003c671815b0cba32cc38083610ad5056e33c8697077a0eec37488e305a21af43ae81c31ca20c544cd8735134902660e280991316275c0ad88d11269056e0ab81c302b61724725415b87f21684442825f09b102660e281c102ae081c0078ce307f21cec1488e990bde1b440ad84d912fa02642d0888482b7003c74c81c50bde081c12f809d1289026633783b10772070c72b8e510832056c0b187cf1c0a4afc6bf882f0f72021406480990ac2084c3c1853f233d0a460e08ce30e76485c495825f124907160e08157040e003c67181c5077a1354148928105cf27fc39e8a1285230ef41dd8697052227fc39a856d143507160e08ce3038a285c39c873b142609f64ff89cd04bf0ee42e4843b07b90716671800f0aea014c45341c180a6003c67183bd038207142bc85750d02229a0e2c157040e014c4da81c5137e135426b89b11356097c4918fe104f9097e02989b5038a26fc0078e99000e07040ab8207077a0eec12f836105ce1ba42b58cb484bf014c1038157038a26fc26b89ab09aa26c413e81c100a607144df820702ae13544d8825f12ea070c728800f0cf21c0435e89911e3e185a12fc053001e338c34291f30e0226ec35b8731138507160078e9900a617bc4a081c102ae081c00781c50382081c0078f1e838b058c12f41c1840e00b40e0801b038a49441898053136a003c74c82e712ea19dc1c389bb0b8a3d92173c35f06b626fc2f78940838b014c0e089b5037222240ab8207001e338c1d883b9038a26fc3378e990da21b2c2f785ed1daa33ac676894105ce26ec39b89b109a626ac1c381d7124616a476c8445136e16e44d444458afa14f42e88561087620ac7418779080a11148814387936a06e41de802d00360ee44ba81e721263f9c3e789b7105e168c29e856085cf07140e0815707f200b400d82e709b219f4856830103cd0b9e02981c102ae))))) (q (q (q (ReplayFast.packedGroup 6 0x64601e92c882af01dc1ef413b8ad624bc48f81c7123504460f781f112d1038624788a281b70eec269813a813b014c06d809d01c226c408882f31352172444341119146044424989aa822307244d440e1813a014c06d81ed015a270c14a89ad034e26ac24488a2813b036c04e81a303da06a4856804d809a227446680dd12f1013602688db01c2224204ec0db015a0fe41dd83f10772027416082b907160e241c28157075228344d289190a1e19fc241898d13f60c8498c409d81b60bb41d7819b013a31dc1aa80db015a006c08892190182004432085c913b504461aa80db06ae00ac19f83f9026a066c016801b0042071408886ad267d044625e81890d5a01340c882630222264a0e2c0ad002228320cdc3f902c2137204ec0db040a06fc27481c503360d4404e8f8d1296226410c8493128d08661dd840e838b02b406d81bf09d20714856836a838b08140158227013a3e344ab82cb0389036e67180db0e6e02b40298219138626c410e89c109f626b424781a71145087667180db0e6e014c10c89b1032e014c10c8ce301b61cdc4d881a100560fe409b805311fe264435988d309ce08d408887e50f4e141425a84bf08ce26aa10ccce301b61cdc1fc802b046204e40d5821d071600440ca81a51296243409888af067607144cd82830d660dec3cb82190fc6138c347926718b6188450081f312c508c60d5819f11c1089e1c282e1067a0eba06dc0ad00a626ec515838b01b60b8463b83af040a0d44476802b07f20cf409a899f0356065450284dd122612f411340db80a626ec4c38231116e036c0cf88ec8463014c0d289ba844f04440c441c587163f52056c05319c61c2c056821d038a1cac0d589ba8427125445d41c58e16338c0568053137e06ac10e415787f60fe41618385269d02b605686ad13ae06fc671872d04fa02b43568157038707b44e24157815a0bb47ae85a10b6e172c4e78925215a25dc0ab89c723da0384452415783860b3c0f8866f0d62110c0ab87bb0421055e29e8691107619244218281050625844bb8993067a49aa056c70b00a6338c151825f1351014e671839b00a61c2c39782a3038a097c4eb40538736338c0298a2f015a289c1098a1702ae16842d182510f41055e0298a2f19c602b4118839b144e0b641098a170ec20a544fc843b07760ee40ab8621044e216441d87bb090e0f744f685cd10aa20d44c581c310e9055e0298a2f19c602b4118839b144e0b641098a170ec20a544fc843b07760ee486889a3090e0f7c1ee89ed00d616e42e688550f4220d40ab898a844f182c310861910b21e840f988288427338c1cd80ad0ec202b46718231077231d2056c1bf015907b61dd8358815b014c05685c913ad02b60298a2f03da288442b89d711a2262c50b802d003624d40f380ac83db16dc12841c98b9222120abc5a503e20c54156405380a6055c671873b0392225c90b8227042627fc0dfc1bf03d9089e2e489c88427152c495802d0036215c12881e712fa02b450041ed9e6216fc3f441c980a6055c12f81a111ad06fe30181be83270ef41dc89cf1fce24920abcce30e7223b40ab899f038a0e443618fef02a60c420abcce304620e6c0ab819d111d055e141839b19c61ce411881c50392055c489837505ae03b40c987d503da186431087a103e621620f6c1ed19c60ef41dc859f0f4207cc0f88859106a0e5480c41c999c60ef41dc86930d2a1e844fb86190b3e13ec15f87248327338c39c815712260b5c18d83750739055e671818d0461026624489c680a7014c8568ce30e72003c04c815708be27a20abc3bb02771a2c236409982720fe41dd813a80a70ccc09c8ce30e720e6c00783f9077a0eec1dc8053096a137426f82eb038a261c14082cd0ce6036c4478fdd13ee11ac34a864b0d0e4c1c509885906e6026441a8fe70f4207cc0ab87d30fba1f24436883b083215642aa86dd10521acc30590cf133d055e0798193122502661b982cd03863fa420c405399c61cec0298467044e003c12f855c80a71ce44c380e308ce27a2026c89512f2036c454400f813204e402682130392003c175805308ce055a029cce3001e014c04c81c90e5e0c02029c099009a0724029897501b6038c451840d13550a8e44b89c3137e1cb44d8400f8392013434b80990272003c1fc83bd005a006c1dd802b0cf20a8c00388e30dd21af409a82af013e3f840df91ae855f2e446ce813d1ad90a8e0268679013204e400783fb07e21c1437f83070545089e4be80e313c1084e109804d013204e400783f90cf21adc2bb86ff055e4aaa109c04d013204e41fc8213081a137c113809903920c060268213081a262c07189ec8427072404c8213013204e4026822705d70fe41dd835909bd084e45d80db13150726856804c822f084c427404d813204e40298ce3022e01344dd89bf0e561cdc4e189b105ca3c9404c813900a601346718117137e003c74c86cf07f23a4c26f80990272014c08b804d137e338c4dd872b1386003c74c86d10d9e1cdc4d882e5039223fc1cb84ff0e46192c1dd846a8393264409c83f90776044470e8e2702760d9a026c00f19c6014c08b8007013204e41fc8231038a1a6417284410c7a3c94026836703921c7438f88e30d16137c29d404d809a08c20e4cce3022e071404c813904620b94792800f088218f431081c90ab6) (q (ReplayFast.packedGroup 6 0x2b41fc802b017a0eb40cf8195026235ac1ba894d046103ae01383f909b202b41fc802b018206941d6819f032a04c46b583751122124c33340e187760ee41c48545052a281424291b113ed009e013843f00410266016801b03ce098409d80eb1af9013603c822a804f1b241fc802d0036009c1f880210132013407080ff19c6045c1bd8fe10b9206fc077800710ae0aac0f3813b01d619042fd879d1caa0b5474140ef85161af407740ff80420ee407f83de82af0d6c2d485a5143903fe010804d00ee1d5407f40e1833e01341dd80e1044241e207fc099060d038601083b902ae013404c82d0809b008404c804d0342038411282151fb21d6c12f8ce3038603fc0ad8733040d056e06e88bc81c301340108225042a3f6434288a31356038484f8495137504462e6889a81c308947ec868505120ef41dd83b90eae26ec07089ad0d3a401c37182b5054101360d08021044a433402640ff93de27a439989aa81df1a5c33c88e281d7185c4c882ed12e5038e00386e28133038c04c82ad0d321adc07f802107f2001c2e687450b8217241b391ff027603ac07787051fde136c0cf81110c2e0e244cf411182720ee47298e830346057c6be40ef81d6038c34c86b701fe008415685cd0b8204ec3a28ce323fe001c1b385c9077a0eec37482910a52149472f40eb81c61a6435b80ff00420ab42e685c102761d148ff80070d920ef41dd80eb0dd2068428a8ce30e16006c04f82e5059e10dc40b880b0e820e6c5d7836281d744e407186990d6e03fc01082ad0b9a17043a285b90132168400d87051fde135404f91ff1f1a4c0448d893b129e24fc03581ab0222185c0c940e381320ab42d086990d6e03fc010802d003617342dc85c10b92079c12e86990d6e03fc16b874519c6001c1b383f901d60ee4189834d01c63ca49aa815b072203bc4c3873d12f9056e0ad892281df0e4417380ef13ce0e1c50e40e386261adc34c800706ce03fc16c80e3119a239446980ef1181038e34c86b701fe001c1b3831305b20b741fc802b026a0ef41dd86e901c6098a16ec97913562794077892681c7038c231890912e50b664f3898301c623a216bc3612371026601083b9013201e41ef42bb87720f7a112c3b902ad026604c86990d6e03fc11286050275089634c86b701fe0ab411285eb0d920fec1de802707e20aec36f8edb19c6391472382d588c6415c29384c0859f4ab46c042bba10e32da156c58500410aae302864084ff19cc20c87770db108762ba82bb23fd070e47a88ed0e66234a0c9c2cf0559053e5158a1b131a4b1449b410d8356014a07fc3bd07760e7206dc66905b2053c35140a59fd2195a010c007014a008406d80ff0e960dcc02940ff804203fc4e440db935227244ed80db01ff274c33889c9077212444e28fdd0e2d036e39a8ce30eaa275c06d8313065a0af44bb40db8e6a338c3aa89d701b621f47d6887b104e1ac479589c518c20b5416b8925114a172c8f540dba0a2087427184e512060c044e340a58042036c05281a5000e0e0c2bb40db93ae0274052874d004227240d28670814b00844e480ff138e12340d288a481331a040038576804300844928193021a274c0e187290ec61d6c3a789a913ae276c35880a50b86036c175809912c1070e0108925021a274c0038ce3013a275c0d589a90e66276c2bb8683079104363af921681b702743948669077a0eec43d88270386271434384651ee212d42f586d681330ddc358809d0e520eec1dc905101321c3a052c3770d620b6404e87290d3e0eec1dc89cd0fc20e0442f8833014a210c828870f12c20266271860b08fa0e4c4e384ed1205008604c89d305ba00b400d80210056036c08689d7013a1d8c3a789a913b60aac99f83c907761a1c13f42ab86ee1ac404e87290cd20ef4199839f0fda1fac43188270d460aac36c85a1138a17ac7b8410d800e1d6c3408ce30aee276c39981ab1351036e04c89d3139a0ff406d821513ad036e16e802d00360084015809d0e521d8c3a7810d1352276c4338f5f06ee3eb44bb839f01b60ccc99f43fd8132274c1e4c9c50387121c24a857a81330eec1dc875f038602744eb8fed10ee229415a900701310e7614486850cc90bb6194893e85a303fc16882ec872326ec1c4c2950a8a47b41c3c4910f850e0e341867905290e0633585a30d450dee34b8699022d0dd66b588da86e719e42bb4215877608521b3c6830aed0d7612385d886b7284c2d38a0e86b30ee4318863507b90d5e2aa85591d910d5649985a3125d0d460738d8a869300fc411433d867a378a19fc4c71c1d0cf61358e6686570ad4162822a852b151414a84950926281214ac8af052a22da176c32b11560bb4454432b86560bb424689e0865727c424989dc860f03fc17fc30705fe27c424b89f6860f22bc45b848b115503fe1fc83bb07e20ee423e900701fe143a180c3bb077203fc24142ff891e123450242ed8912121445742eb8c1a0e02165c3bb07721202029c053013a26fa056c09d015a28ba151c3fd2245068e04081a2852b12442a1428386560f22140c16117d509f6296883884a30cc45fd4235827e1e7a10ec72d070508662b290a081eb03d4981406780ce163a102c67905fd07b622788468393107c2ca41c787161d2204ec6c901390716144924c835300ec90e41a3880a40ca0cdc52d1ff9) (ReplayFast.packedGroup 6 0x382c832815102f208fc1fb87d880df01bc74d42e5a4ba0b94321905685cb189c6a042df9cc6497469742dd9c8243f4699406f8c1601bc8ce8527022d01be041806f1c810b6668f80e71a650b2e21182ca85af12ac10942d59bbe3c5c6e74157807201442028431226a42340ab880f24aa243a168c03923ad0b2e25585e704250aee68c8d0f055b022c12440bf817e398a155c6fd04b24bf40b18031237d0a56408880f0f7e3cdc2eb90dd05ee4a7a148c057225a203c89a8f3702ae4372145cf4504250a2604290e2850f102c80842858a3a240213fc5231a610006000846884f7000425d427180022132133c001099503e600080f883f700040fd410180020402131c0011e91097e00090b884a7000427c41c580020712124c00125d1091600090c284630004851422580021ae2110c001226108760008f42842b000423742138002100a0ecc00103b100be000802e84171bf4104c209047e4c5a104c3c123cd081e021925a8407151c312405580aa423a0fec1f90bb6092402b8405076a21ac89a8811101e099c44190db0ffe17cc2fa8f55208e46842a6855710521b3422341f9a1ae1e5489641f19022070e40e83a083831b4c293901d233906fe362830e8327114c8e6416b8da2210443540db80a212843f3852d02d641aa037c03700a20ed440780db101e01bc3ff869313c505ae0b38471014e3fdc0b5418585be3d3a079c037078501c612080ee80df020c01b8051080a0ed4408880f10263cdc3ff877f1e7243744f1816b00de07cc1bf80f304161f543ee87ab1076160c2a083ef22ae12740b7400f98d61e6c1bf91270b020144894886b10261dfc40b87730d26003c138820f0f8e01c434785ae82b709ac6354157a24e07cc839931305b616320a7c18500bd038e01a80e2827710147ef908d10d6487c89390730a7a19d440981f10efe446416d89f2826b128488a41178c52338a088c0350a46041c6a1410da1f645ca07fc04f0816020c01b91d7262610c489a82090416204440788830f7e3cdc05380ed06fe1dbc3ea87c704e206c412285db0bae17d42f986b30cde153c41683b70ed2112486d40ef84d6233c82d40eb8c9e12ca071c04f0816203c4098f370efe02a40538c6d209609a413380ed1f9d03860db81e881b70a141438766816707e42da8fa8815b1a1c812409d9d2a039c6f3409988ba117c74940618002434497489c0805b16f403f402b800207f4101802e804f1d0c13d4021800240b49908722803710148d4400f8f363a148bb80f306fe47c2006c32d04fd00061dc802100021724200400181d6009c010843f001a0ee40078e8f1d22101489384311a66203c3ff90470796377c00080b321ce362a007c0210132009c74c802d003608fc0778156801b02b400680271d32009c318800e801b00841dc800d087e311a006c021087e0ee41ef8027001e0184316802b022e04342ec8135013a03fc006880f0daa1ffc749802707723a3c0108077001e02dc29b8ddf23460bfa030c11701c100ae0158027001e0ef41dd8cc501c500ae08b809d0222045c0158313021a009c007872900c204ec4a9894101b6255209dc60b004210fc0dc80270772451414f80b307bd0186015810d00c204d6010843f004e3a42030c60b004e0182088c021022e00ac04c843f021a009c007875101c218b4088809d1d221834030c0ff10221efc0308e6282230c4c013800f0e52255c1a7814e81ff009c1dc912d08621014773402b804e39040168021013215f40888313022e043401383f9003600ac0f281e724a2094c14d8345026a04ec0c985d502b644b440888832512496429e866f0ac220bc4398cc5000e009c007872907f60fe41dd88e30d5e1b1c36d874f08d603fa09dc007004e003c1fd83f10c5a18943898cf711c504460108099000e045c0868027001e0fec1fc802d003600ac132811103ca079c928825305360d1409a813b032618b43108cf7269d064e010843f004e0ee47738dab1dda2e4488d413b8baa056c204813b2259056e010843f000e009c00783fb07f20ec467a8da51c4a238c0d486c70e2a3baa09dc007004e0fec1fc8811102e1e14428903b0e161b1c0e088e3012e324a088c0271c810436010802d003608fc0868111027602640abc1e5004e0df209dc0271d31045e2be802102ae02641aa4111804e003c1fd85eb0c6a18242f086290c621b7c2bf8cf6821b08fc07580ef804202642e0821c81d700840138359001d03860138e96813b009c0078e970c5a3a6a04cc43f0221009e05680270b920082013c3b9004210fc1ee83bb07720264013809d08fa008408680e1115222dc24388aa81c3117c4f4848f13b9027604c80e080a700e49894027813203840d08027013a014c29980eb07f20eec1f883b90a1646c40d640eb8596063c17f409988ce0084013809d00a6026429b8764813310fc22b8027013a014c318811107f20eec3a784dd02722174235868b01d602740b0815502be3c8c04c40eb815a170401040ad804210fc156409d804e06ac04e83f9033e1374233409d81de02b4013813b01d6045c04e413b81de0084070810d887a0892077c027015a1d3404e89ed021a069407740eb81d6289a08bc753052903fe82684b911b503be45d8493141102b60d580ac81d7084c4f640ad804203ac112802707f2136407580270576))) (q (q (ReplayFast.packedGroup 6 0x42ac671804100de05648ea803480df0ed47248d3b1d2a03cc4354041808202840078055094e022421583c709c6148421482130ba607fc02b8083080a0ed4408880f1e6e1ffc05384eb2341010605e806d00aa003c0ac90b100ae129c202842b078e42ac02085a104520f84435880f1e6e1ffc053904702ce15f409883f70c0a180c26f888517450106007805502b201b4253825f2162015c202804100de0aac69d406f801e056425390ab19c614840ff404180ae020c1da8811101e3cdc05381670262031c3138e4b008239b2036c0bd00ae01bc007806d23ca17640678c8318fe07f469940d39ede34ea067c00f23ca176402a81590096027c11f84a701a6491c0b58ce30a6e136c26e8683019e0e3a069c00f23ca015c20280db208608ec74a406d80ae01b4037ce99208634fa036c05700de01b482192711d3501be696923d1a6501b61e38055001e022400d823b030a3a5201ac7090a5e05e435d80fb2639006e38482210a5e05e407d8c8e801f006c1a6800f00de05448588eba803717ac215801b01ce003c6f280bd0036003c0378405246a06e469c8ccd19a2055a00dce93001f02f400d800f00de07c405a8151216237cc92e8d22803701bc0f881512162003c2029155235a3522007c40503e2035408780b5001e48d46ef400f90d6204c3bf8811080a0ed40418057226a3a1434a92351cc634cc65f8035001e01b4069801a81ab01bc05a80d51bbe497468f40d5837225fc40887f520ae34cc6618cbf01c6398a00dc03500ae020c20283b5086245dc00d90732626203c409826903e6083c0828f370efe1f5405387ab02de1f0440a82330ae5003e893803520e643e42d28dd51972003a038c49b0a3240748b9406f80e202d46f2807100de02f405a80d506e601546ef8deb1a3e03bc12f80dc81ab101491a82dc80df02f406a80b500e206ec6f5806f1bd106ee91e8dde81bb214c3bf881322e6379a06ac07106e502fe726825f1c9101c605f8071235a18dc75e4071817e01c430591ad19a2333407f8e46817f01c405f80bd1a5902fe91e80bd1a6501c606a8071017e44ac767805502a2035403880bf037a05e43ec801707ee0bfc11f85d901ba3d0490f8e4081bb393c0e58e9a817f01c406a8057017a44a46a0407180e2015c06e80bf1d26391c02b8083080a0ed416f40d581aa06ec11e8e9906aa393211ec05504be06f620285391c8e390472490e122e506ee06a81bb017a34fa0ddc05504be02f46998d2d17be34ea06ac07100ae035406ed0431d31035603880570106015420283b504be02fc75b8e931c8e03cc992842f22b6035414440bf80d649741764071817a34f469c806f1a7d01560388055060101c602a8ca5017e01c406e81b9195200d41488e19069a47942f5840501b608ec70940dd80e20154701923d1c15035692a80d50ef627ca038c0550602015470b80bf00a20d34044815f2162380c06e8e1323aa09242ec8e1900e2381a06ec23b017f0d1402ac42b00aa02f406e85eb05b2014405a90431bbd02166ea80e71cc5015602b80c901ba021420283b5047a00d402a80bf198632fc74d843120e60a444088769037606f487840bf852608f202ac23d00ae03241a680dd0bd6101405f91e50bb2036c09e80550557410c74a40bf847a015c06e8405076a0a4c05f8e408527015c821423d869a02f406e8d3318fe320c91e8d2d23ca17640fec1fd1a5d036e0af8089262a108c06d827119d1072e7a385550526072c73840ef9b9e3d1c6f640dd869e037405e80ef06c2487c05a8dde81df03bc2ec834f0192021402b80bd076a08f47318d331c82214c020877c847b02f411e8d3f21fa393211ec34d22de0aaa077c34f017a0c4c05a80ef1a3e375411e8dce81df0d3c1a6815f017a02240778e631a5e38f41aac0390bed0d3e1a6815f017a42c469f92651d310376042842b06aa176406e8359017a0ed405a8d1f1bd2377c6e780510c62189c6718ded01e6489a06ec0c9069a02f4042834f1a7e39bc7268e99036203747ff88091d850d3e02b80c9069a057c05e8085080a0ed437e92fd23aa0964018835b069e3a5472481b120de46fa1adc057019202141da908f0f223cdc407835b01ba398c0208e4086b347746f5435586aa0c4c042835906ce08f41b9c0b51b9d0d9e05e8361816a347a1adcd3d03fe18c42908ce286b302f420283b51cc634bc71e805105bd0d5602b834d02be02f40428089080a0ed41aa80ef862603bc69f823d1c9903be17c813d0192015402b80a1062603bc11e8e4919d209247bf82792666393a077cd2d1a76090407782491a810d5605e834f9cc634bc71e82df81e610c2148d12b052108f601a8051019202141da81b10ee217647a582f905be090411e434d85ce07c47494345817a349a183c2ff0bb107c605e81f11a4e46b4180c0b51b910bfe0ae921885db01bc74b41f1880a07c48a741c383862672020c04122090bae2ef82cb08461824109835f0df212a499d81e885cf1014021c04305cb026484642df827a032404281b105f21dac3d2904e851300e402883b522b60a243b481b11cd10376064803900aa4c940b6915b01ba41a2144c8012561015602b8054830b00e40c28e4880df02d4202806f1bbe49749218d1c80df10141da808305be0b94699806f21ae09ac2ee879122ae0a243df8e411d2a) (ReplayFast.packedGroup 6 0x82610381f90c520e9c2c58209041645c440887851722451a105cd95081610c440887f522a248e46c142099126362c10482490a5e096c3149357129108264498e950c524bcc7288e05041239720ffc17d20f507e610581f903fd08ce24d907083ff37948488dde83f3082c10381f90b16285475c803f03fe391a117c5551fbd07e61058e9303f2015472041f983f23902104c1410411083e01f92908417362c6bd8d5514223642103c627040d08262058521001243fa103c0411d3e01046c68e8f0082390c01f8ea51bc207fe2aa840b1fbd07f63d88f0a83f3102c13f41f3808236320dec0c9037907c6203840b1be906ee0a081ba839700fc11b41bd90360e820ddc555069106be12a91f4834708947d7416f894e098a090c2f901920482028c1451ae10106028804082af0f845cd405180a200142ef8d8f0112088475680bd047634da028c0051d22001402880b71bc6055c6e88eac82af001402880b71bc601042ef842323aa0874250852f1d06383c6728141263d01460028d3700a2410c74841158306216a020c6270081044628d8dbc808301040028eaa817f35c40b68dba8083001474881151a6e00e475780410bee391408880bf009642c417f8151067e3a0a09dc2431ccd045608880bd017d0106002804108b21e1c3bf8115221a34da08ac005016e378a088c00521223a4207cc5470b3600ac07c930e817f18ac05f40eb80ee212a06dc22501d61c0a042c0851a6d035e01780cf88a6034205fc0051b1d0216757820d1c890206131827b05f9010600280411bc603046aa40418176001405a8d8e803714ec0d6400f86ba34ba002c405000a1dfc89b4005a21a0104215801b0142003c00280c48037001400d842b05b1006e00d80db019e0b9c05f8e9280830014699403b847e24b2002c0410bd6006c0078085000a00ec02bc2a9252100160428057019e010400280490036101493f90a9049639b41118080810b055c02085eb003610ac845824b0109033e88d801a817f052400d4041817e3a6405f8041016e377c00d80cf0bb2051c88d40cfa3aa44bc74a40bf808202fc067801b223e035c0a38e8881af337c00d911f0272015c843800500922e4425392bd23a64904040c01b007e02040028405076a21ac84690991022035c0d740cf819e006a05fc04108560d6406d801a808302fc02040d5848e028a05fc0bf040e39a400d911f007e015c0408405076a21ac8bb9317211a204411780d70ed102fe0ab80b7003601be8488de480db095495c40358e3621e200dc00f006a006c0368405225e364c21184a10a5e01bc672843519c500d6007842b006a17ac1a88d54806b00d400780050372362c01c813a806b006c215800f01aa01b41e3811102de02fc08a824923aa02dc864825f1aae354c7bc8d4f006a0be422f899482df003c7b781ba8223003c036801b1a260aec7b78d16806b05bc12491d50a5e00d405b90c90336355c6a78f7903460be42948998817f02dc6af401b801e364405f897f10221fd48b6801a817f003c088800f080a02fc291842f10221fd48b681bb822a344a088c1111b21068e05b8d6682df02dc6a940d581aa36a205fcd5d016e3452036c16f00da02fc00781f91b0901b60368051001e410c6c54191802e46920c2c5e305ad05be0078d9880db02dc0078d10805700ac2b1400580da00140078d7a822b02dc6ac406d80da26e4002801a817f003c6aa408785f224f2037c7e7026a059c238930d21b9001603780a1000a10ac035800f018901be0028e8b000a01b4895816f1c9e01bc0438dcf055a391a043c087000901be002816f1006392201ad1d502aa00d2002c16f00da101403780571b3644bc00285eb1c9e02fc8848e02800b01bc897816f001e10140c28f8d1c9a392443590e5014620440028139022a0a54701406f82de01bc69641859c7a05be0368405007a21ac872881104861fd48a88e6282d7091c71e4157816e377a06ecf351f3d031e5c888f280db003c03680c71b2a003c6bd80dd0c62043e91c8ce2820b3dbc6c940dd801e48f46cb40cfa23e082c99c40c7819e031c036803f080a036c8a58e4681b7082c2ec81470345033e063806d085639340738dcf1f1642a2063c06d01b6031c01f840501ba033c01f8405229643a469c40fb9bce09246f640c780da036c07d90a9049a176401f84052296082c06340fb81b601b401f840501ba02dc8a58de481c7116c6f240dd880a082437e86f10bb2338c12685291215036e036876d001e10ac1ac8f8d215103560738d62819f452c063c00f2699029e8ea85d880df02dc6e7406d801e362c720806d1a660154874406d80da3a6c0078d8b080a01bc749852308c101be0378e95001e362c72081911d3200f405b91d51bbe224c948406f801e362c720803d00aa01ba036c01b1c823a5c313806d1d31021e0078f8d21d101be202828480db00f412790e68083010474940558486398a020c6f30037362c007c0bd016a003c02a815900da42c400d8041094e0ed468f8ded1bbe373c0288dd5010e42ac079922719c501b605a842b00820d64007806d23ca176402a81590096027c11f801b248e05ac67184a71bda43bc29b911080db006c02080b505aa37b200dc0bd001e01540208089078e02d468f801b0476379a020c0bd078e003c02a806d02b242c402b8083094e)) (q (ReplayFast.packedGroup 6 0xcb45e1403796160cdc59c403187364c6c8c2400ba3d242ec81040098016010474f8627007a00c404490af094a177c3f7800904b2058c37e92b9006e0c4401b82b1070a3e841b6403786d60da41708fa08013002c0048d370062177c3f7800b1d06011401885df007a015404490af0fde06fc0058e83001600f40188009010a08a4044824902be2b5c01b8094808b04f4707403785f2376408e8e7a8063189c004800b1a6e002c722800b00aa00240428e91006e378c636877d0fea415c755400b8c4e002c0208e43001600f40868041008a177c12c92b90a9646440188089049202d40f88fdf1d1d01160058009008234d4020803d021a002c0448249006e011407d8ea5041a07c47518e0d1d3a378207dc041001600f4044810d0492011401b84a702b23a941068ea31bc231b43bf90ab10260c7c671404581f60834131810d02de06fc0048229001601042ec8e0d008a399207dc04100163a92022c2f902ad002e313803d021a177c04482490016011412c9191257200c42a58e49040e3902022c009001634b401e80890bbe04343f78055001609242ec8e491b9e380c0908e3c801700f4044810d0012002c1248d3b1a7a34cc2038045045d002e01e810d0112177c3f782490c16002c12c92b90a9602d40ae820d006e06f42fb8fdf080e03ea005c055036200f404485df021a1fbc124820d006e176400581bd9bbe4c24205918a8017083401b85f70aaa3754120800a836300f4086805502bb177c3f78089049237a470a8ec1009e1e4c8cd410d80aa04343148e4702ba1fdc40985bb0862102c6e9415da0ae390209dc6f90c11043600480410c52043412f81b10276352c6a68d2b0a4e130c6a3413b836200f409d810d0c4e097c3148009008208a41f08ea1016a05740de820d0a722b6409f8dca836306c40048d39001200f409d810d0c4e06c412f862900aa0bfc0188d3d038234a40e18d20838315547ef8dd70816149c69241b18c4e18a40d881c100aa3a4c01b85f70aaa07cc6eb41c19e3248e477941b1806e043412f8629036206f410691d71bbe00dc92f41bd9d2e338c94d8e148363002401e810d0bbe0224211821300c603a430e90130a0608f2086c009021a189c0e0410d807a189c004810d222602d401b827e821b00f43148627016a06c474a8ddf021a3a5a0d8c03719c6149c0d8413b827606f402080091a6906f63138055027601046f080371d4a17dc747413b801207e412f813b0bb234e469381bd1a5d07e6313813b0012070669c8d331a7a07e469d40d181a24d1209dc03d011204ec02a90af0932002431486270452070423383e501322e82134c1830e3e14320e0d323041a38542ec8ce3028a07046f4423d87ca4082104c61d01d104ee3138629007a022485784ad0012015409d8269006e0a2401b823d041104ee09d82699d2e14e46ef413b895a00dc09d82690513444c13fd1d71bc909a601b82090a96481c364846307ce45aa104cdd71fbe1464293840b1c0104ee01b823f0412155409d911304d108f62aa823c84d3475c6fe423d9d72052c2ec4209801608340059323027737a41048ec080ab02d401ec055007904661cb9132807b3914313803c822f42548574095874e383a01ec0551b1e002402a813b1a6e002402a8085007a420404a40c780c6425a02ac04100aa390c02a8d7b00aa0024696800902320154062808b0c52092401983a719c639242038521018d0156004811700aa344208bc6270012031402a80091a66046400480550116092469d8407007a08bc69e40558c4e01546c5823d00aa365485287f710260c7c08b423d847a015408c808b0492364a105c10719cd015600480c50232082c203826900aa00dc8724269880e00dc2ef9287047e39842c392b88417046404582490c4e3a5404582491d821ebc73541198232391c08c86f31af506c622d9210823300241348d39041604642038269007a14749a68900823309a408c85390c4e3ae208cc119036107ce2948dfe8233083410582691cd2046474941b183e6082c13481b10c524d5a0d8c27f1bca458c13281b11cd109fe3138f1484d31bcc10542358a0e0f5a0d8c03d0362090c7e5890104fe1e2a105cd910416189c6ca420b84d208d41059172850b11c4277423584d2364c12f82351ad109fe1f5906c84d30024688423d80120312105c8130efe405a0f9c1f300823a820f9c1f321220104747410d809e0432104c3b3009e020c0799172821b04347a64009816e0022103c4071fbd07e6022907f20ed06ee7b78ea2801302f4004408799c63aac7a98eac801306ec10381f9001218a47488e45074e162c20f8eaf1bc615548ea805d19c6383c75686a1082a147c24f816d22a21fec3f987730fb613c423883d70afa16aa004c20703f20e9c0dd858b1d22363c7228e83049a08246fc8e3102823fcc3c180091e2209248648f7904b6021c73e42098aaa093481741f98376081c0fc8d8f059e162c75791511d561ff48048e670486414a0fcce910377081c2c581f9041206ec8ea8629041637a46ef803f1b9e379c91d9076841735846a88d591abe359c02285551f1e0c7a0ddc209040e07e41d3858b041637a46ef8dcd0bb2373c0dd8dc884173554104c20703f2162c2ef82090dfa082c11b823b807e102c1078f891fbd08de720805525e5082e6c586290415) (ReplayFast.packedGroup 6 0x3140d5819500c6098c0408ed103823de40868e8d266a4cc2016c01b001215bc01682a103aa077c15a80c50116018c06b8262805b006c30080c5005a0ab41484045808a0482043c017246d01ee046811680ef017420f8619042a0f5a035c605221500de30281a303c5002e0e4800a8037002400d802d00ea00dc3028ba503c500de00d8629005a017403b90211ec2069c20f91db0c3218740e4800900ea05740358007033206e40d2818f02163cd42338399006e35ac0df807b10b63c4a01bc0f70bbe00dc150864f066900b6062818f0411006e20f80090bbe00b4364801b027205940cf81a1011a18a4302825f2082089424c81270696078c04380790bb23c4c065c83f0195021e2ec808719c60b5406d8eab103e3a4206dc43710221e1440e84c51b22412400740878196036c043811081b7070c67140cb977a2ed418a8bc280ab17ac84385e119324244684401b805a107c00480550c5218147f080cb0092087c03c920523b607a430c8029004a089483a801b068606ac0ca812f1ad608d46718b2901b60c7497c8b150e622c6206dce830a522cca00dc5df005a181400480550196012410f920503d20094820805d00f2408420f86290036036c28184f70359006e314802d083e002402a80cb043e017403c815d0436001c12f812d0035032e314841f018a3db404582ad04c606b40c0817501b50216749814d1b150156016841f001218a430281e31f5e0894028c015004a0792016c41f0012014402e815d0c5200b40b2819f0316068402a821f00f2476c30e861901960fd40428887007902160468049039e07140178123073100f6789803c80ab059409c862900ba002402a82bd110e1a940f182b10c9608fc185825104be08ba02ac46702ca18a420f815d001200dc02a9207213a04dc7f783f51e26058c6714055811a177c0008125208100de046800724ea177c3469095208100b6314805100ba0024024806b083e06e42ef802d057a02146b5816700fa01540d5819505c20ebc935838b0c4a00dc03d416780ba012410b81cf00f21c4481092f7005d01566b584670bb2059c04c80551659059e233809902962d045a185a915b5021601682bd0c5202140d5819523de0b847de8227075e193c35d82c1231d021601682bd0c5201446718085035a09040b181791e25021631485df043a14ea016c62900a2017400481671ad600b40d58195037a01e47b48fab20424bdc042820703b20fd408693351665081e31188ee837b00b40ca81ab02ce35ac0048051009218a402e85df03c601f411f8fd3002241047ae81bf037a2ca410682070bb106f674682ab22d243d401bcf13079a1432016c1671ad601440048629000e107c02e815d052a087c03c821b23b6408430e861925ee0b3c0d681bd24820e64187864b005a338c48881d90bb200dc54f42cf832e0c24005828903063a3499a8fa2852b35ac00480490c52078c0f3823f004a42bc0df828904a33a0c7468529086e20443c280971b3a19846d0416782ce01420bfc5270a4236fc6fd820f1de105ee14a8b2317fa0c9c60840859d1a021414a412d82ee002a065c08d000e107c02e815d03b242bc09680cb073249020b3c08d001218a4003841f00ba057493a90af04be119c78990950a761a347ae81ad01fa051c2ec4051818a18a4031841f059e059c128805082cf0b840ca926b2025014615e80c5055a18a40048063035a059c0c0817f02ea05ec6b5830905ae338c16c872300a2192c84442d9841a3e8a028cce300c6107c385861907ae43d4238805103863aba16bc08b0002033c13142cf818a018c20f8251059d0b560e18e911d56424408842cf818a0ab414882bb832a08261049012852306b40ba8d6b06120a42156c063083e08248e54087810e3a42155cefb2552371a14acb39163a0c845854293a10e17846578e83098e3422148c5d9051310b45838b1706362c2213fc3cf152d09664ef8a03092a22b2128c2092105090602e8240847b0c240c1817d03e60b24332847524c101ee56e8b5516a62d5c99e807b15fd03ee789841f0612065411e824102c603ec5aa8b2106362cba120c41f0c323d641eb423d82ce3a340fc86a9072e008211aca3515e62bba04ac41f08ea12a41eb86190a25014611e809500a208d46ba423d9d063a1c11ac437080e13d2117cf13028d00f60b1803c801b25ec0068a06815700fc0554229a66208365b28b6716c5081e8b38b0e83f33a0c746852902c507ce2559256838714842938eb68383107c30c935307ad06f683d853a8363107c30c823482c72edc7db8c730e5e310a0aec69d244500f601e8e8c82b3107c7c285b282af055c0ac8321187e2a542448c4082b329e460384891811055e60d8a85091230720a5ceb91b2a485474b4147828e40e46184147828e0cb41908c1e828f300418d8c0a828b315462484951531050e6d193291c46050c770405180a23a0a07dc14501f6370a0a2c14d028238e2098c42d162a2c2458b8371160d04866de8f0f13fa3bba028ce2d00a236e2088cdb9022236ea08ed095026104361918af515462ba207dc1451af102565908af1062e2cba042c1470296370a02ac331168900c6018918504a2303418e8c20808b01148598ef922c23bda022cdc51b5a370c19c8d1a807b00f40228c1506523112022c3370662302a01ecbb517ba)))) (q (q (q (ReplayFast.packedGroup 6 0x11ec83d83d100f24272017c02f008e00240098049083e01740ae80030036095471b821f245a0ea43148f130a763d74026cf35009a119c0a2402f8c5214ec017407785361be4346402f801249d400d8013083e01740ae8003008e01dc3148f13005d01de0248255245a02340a980770536073c84a81c5060605dc099407782a6012412a922d03d20db41b180290df20c0c08e8173248100be3148ce300f6011c004801300ee01e40e7805d0092107c8ed902125ee00bc30c8aa880ef004c004801b04aa000c024841f00ba0574023807b043e48b4189927500f2476c81080870df21b9c332847903ea0dbc03b40878c32058a03dc0470c523d9203bcc53181e30dc16680a5179501465ea8a6a808f002400980030036012423386290a7609540f2802503c6215c14d841f00ba057491692750bbe182485786e70cca113c07583d0801b2e245c3872b1709000e0049275002615bc024807b003618a402085eb02161a9c001800d0752014403b9087008e17846848caf1a1a14942804077883e01740ae85df034a059c920904102fa008c83d405184aa107c02e815d0092177c95781672082119c0d58195004611543ac850e801b0024024841f00ba05740068077000e18042ef841f00ba05740b390410046076c12a836d06ca06740c6907b012a014203bc2550c52177c95781672082008c2338455239a1b9c38d8110801b002412a80bd24ea15bc024807b083e01740ae85df001a076c10d80070c0206c40b38365239a04547ce83d908f6194a006c2550c52177c9578167208200940f084670c0206c409b91cd024e07cc1a3932e8007002400d86290ade004c08586a7000614ec004860104aa18a400681db010e01dc3e888be810f002412a86291e2607440ed8601017a22e493a856f009201ec31483410126281c5018a0b11be1cac093400d87520024024805d04aa18a42ef81a51e26119c0cf81950c02003412c81d517da00ba006c049255e056420f805d02ba02dc82a808706d6037413a89c122a5000e314853b0012006c12a862900263c4c2b7810b0d4e06e42f586010006076c0e883651382058c04989af140e282c358800c812742bc36280fa80071804004801b04aa18a40098f130ade042c35380bd24ea012403d854b00ba068c85780770932058c0c982c1019e3c4c1b2836d05ee04e4090843710221e8c0498003023e38ec7b78e288327012402e92750ade01ec0c98467048a033c51481091095068e09b8ce2832709540f08365004a0c4436290ae82b3107c02e815d03923cd403e410b9eb6015610f82970756042c17a4051a39a0c1492040138012006c12a92750bbe004c02a8609000e1be4373819302b211d42549261208208ac02841938bbe002412a86090dce1be40039275056e1994254812c80ab004c004801b034601540c9415982b219920d8c41f08ea12a428590410a1200740d84193832603120d1d2e70011064e7c2808082cf12a417d413b85d206ba078c8571eca078a009c00900364b9c00982bb018901961748116802718a429d80f10012006c12a85df00ca182400386e7002604b62ef904104c6032e04480c480cb006c00492e701e20194314854b019503c6004801b04aa49d42ef808d25f642bc0ac84af0962015484a91cd02750196004801b04aa18a42ef80f10c12001c37c86e7025a059c85780138966195422783e52042004c89f806520460a5c42481f482cf00540128aa903ca212489940f18c02002400d82550c5204dc857856f02ce03c4091818990ae1a9c1b282b10d8a0c420b3c00925ce031209bc015004a0de4048412d90ae01fc0f14127a68604965c88d7882473c340b1411790920cac1158f2703ee1892086c00904aa0db41b281e306560bbc0a988490622196c8c740938f0a1e8c0498dc3208a35e2065c045054e4d0c0c489fd1af1006e00d80bd0036022485780092162177c2f580cb02a20a4c0ac810d0952048a086c3e501961804004801b04ae022485790b102a206fc0cf810d057a03da086c1c90196180431480090bbe006c12b8089215e42c40a881bf033202d480a819f0ade107c07b82a1056a0ac40678275205a09fc31240f780621762078c621259e40b2065c01b011242bc00482572162107c2ef88b1044a18a401b819f1f5e21247b2913f0fe2070480a83e5022617640658ce3005b1cc461c401b801200b4024801b0ade49d407b8fbd0c52180c30080f1033e01ec0d281ab1ad6045c03c81e1004a01dc85781bf021a3a0c74685292661045e00492750ade012403d805d204201f497b81d1267d03ee20f805d02ba0124830802f032642ba07bc02d00ba0024024801b0ade49d407b82bd05424a7415a846700f605946b580cf11d6236424a888c819f091406790ae81ef00b402e80090092006c2b792750c52180c300807b02ca2c6c08b81e101f600940d390af01ee06fc5754117883e01243148b1b24ea15bc03d860100ba074403c91db2042186497b811681f718043018629000e107c0ae80090ade49d42ef82f503c203ec012823d012a048e16591cc822f00bc088c91119c503ee29d80fb035903de746809100ee07e206dc22f0bb1035e5758e8280f7107c02e815d011a418403d402d8012006c2b792750bbe001c0ac807b02ca35ac0168fbd0c5203c400492750ade001c03d86010c06) (ReplayFast.packedGroup 6 0x65406284270012000402085df0276045c8118f1d0b3a2e8c01ecf011b6a3c1478487b11dc90036004802f0bbe000c45880010082003401e823f04aa015404381d7012618645d140939b6a3c147848ee51ea63b7a043c0090bbe22c406284270116021c8d588490041021e0628427011618840108397016100f600689c10d3200242ef800311620314213802f00021864310803d01ee021c42482e300be065c9aa818f152d021e8118ba3212e420c0a18aec807b4b7414b83690316420c02f88492045003600485df000622c40628427005e0004020800d010e024c01e823f00aa14ec02240979d1e31bc6c640959b3e31bc76a409385c6045a01ec009084e177c4588001008200f2043c00d0012177c00188b1018a109c01780010082095414b8117007b408c01e80479e063c1c6db81fd1dd100f60228f0d239616745d18db51e0a3c241198ee4801b00242ef80031162031401780010082011c01e823f001a015403f804480ab3c0c7838db71e160154746407f834201ee0bd85d8807b011c017853b0079011e00485df000622c40628427005e0004020825506da078c09c81a1022e043402284571e063c1c3e08f0a805f00041f18f5d0012177c00188b1018a215c023802f205a2124139839723563c72017c0090bbe22c40174055829a101c05140478bbe002400188b1018a109c03b80f110ae09540068263008e193c3258055096501de178811680ab03140ba8191025e068406d40478012177c00188b1018a109c42b800104c601fc8d5804720ba3e0c2ce9096808f1a9c17982b30012177c00188b1018a109c078885704aa000400682630d2e01042cd90950c4a02bc0238515034205ec70f8edd09863b52023c1650359003612a82630d8a03f4185884923563b42001c009000642c40cf80090006405412b804b008200042a58055001a0f8402289c100ee0c1a022c11300163edc61c4003808200042a58055001a0f840628263000612dc0d58f0d0017316462b872b18a9000e2ef80010012159c06282630ade01042a58003212a011c30183e1008a002c29d80779e26315c6118325179501567818f071a9a3ba419c8f0a808b177c00080090ace0314131856f0082152c0019095008e180c00683e106d206640d080450d8247342278a96808f109c4e086c506220afc13992da8007325c6788cff1a02000c6814045827206840918044801b0004004856f0a96010430180472162012c35382b105fe05447bc800d1d063b747438ed506723512023c603001215bc2cc86970002159c2a58041018a098c84a8189037e0034005401b8202120a006c8570b3200c2005ce831b3e3b747438ed5000700fc8cc40018c4e001c2ef841f0002002c02e815d0006003437286f7001249d433284a10492008c22a84d10361003600380030012000412480250046002c1d392750bbe47548648f7903e6128429784d919d2432420f805d02ba01240cc818b03fe40dc9208077015a079a000c007083e002c02e815d0012000c93a85df0002003437b86e51db640c4332802500ba01240cf81ab09b6112c7ec83d100f2079c30381e0801b18a40018001001a067c5f1400d8bbe000c00484a5083e002c02e815d09464734304823f00020e9c036913b096e49d481880b7017a067c0d281ab032a138422b868b110a1764006808700f6024c8b4400d84520154006801b172202fc6ad401b8a524cc453e82af01b24842000c00b008e0024000802500360124300860503d207941719204808f18a402340918a3a3a52023c04719c501de8fb84d8808f000400480030016460c20f805d122218641eb8009230602444888c5d07fe06847c084de80030024005841f00ba057405b80030bbe49d476d90410c5240c400d83a7094a01740ae84a3239a18240df823f116217ac02385d9012a1a2c00080f525ee01dc043807b086e20443c287f5012e45b46d64097a302025c0a08e2880ef01dc28a884a80ef01dc74890851b1d01de21b88110f0a48e403b8d8a812b1a3426784c90262051c02ac055012704f409240558a522e4428f8dba808f129402e815d0946473430481bf047e22c442b8887110a3d8415a847f008e3a340ab808700f60152043cdbd210a3bba03dc51d1b8a3be411d8e0080ef0abc04b40478946221c15a847f1ec2221442b85d902ae011c02ac147099a0a24141831906663012023c51f0a523ab200dc41f001601740ae8009000649d42ef825500da1bf4314856f206242bc58d918713820442005c00300160154124401392ba43241d7400b8016006c00482b9058201dc12b80130c9e021a009c013008d002e0038009003601dc12b800300160cac03d84a3010f11fc1f291b3018901ee0048257005d002e004801b00ee095c009841f008e0f9403d90bb001603146ee83d280f7193c15a829908fe46ac1e840478012095c0019275008d01de00480030bbe004c93a841f0c12001c76d80558116032a009c2c30025011e818802f84c6031200dc0090ade000c93a801b05860ae4818812c803700242b7800324ea004c169812c8027107c2ef82c71f0a09d462740038012004c024801b04aa000c9168629083e01740ae9275005e119c078805500ee011c20f871f030601ec3328475257501ee2ef86e7060a07ca023c04904aa48b471b841f00ba057479a82c902fa)) (q (ReplayFast.packedGroup 6 0x1b9c0398071004a021c0f4834b11a901ce21185df0b6501c62ef80090bd60104000800d00921814016807504be37bc17581ad04a6021c5958b370e662cea016c4230bbe078c0f286850b6600940db8185051500ae0088423003e17ac0208001001a000c00485df07c20314045802b1d4a18140c28213095200b41958849007a00d4036c6050c9a1be47f3805500b32f345e885a3179d00f615b82c7045500d6332905d0b2616741d1913f239d00b61f08ba3204616748e7402b9fca3e9433c81af04f61c0a00dcee91e0e42446db401180120044858815f0012004485881390bd60104000800d00061b2402c40118082000400885eb001a000c37e805519c60104000801a802317ac0208001001a000c3028011016e17ac0208001001a000c67180351f4a2124899853b07c23c3403640118082000400885eb008200040068003005a0d7c06280470a7617ac0208001001a000c00480351f4a177c03c802b0c3e3c4c036402b843601247d2807300ea06b47f881190c4a2aa401580f90252084a016c53b00120314024801f03d206dc01285eb0082000400680030dce1be401a8fa5008e00f430f8079022600b4036cc55186e1ccc089403d8bd60104000800d0bbe16cc1098665089a113c03a884a806b010400480010bd6003400186c9003e18140f18857006a012c995909d20460224941803c80b33a7c75180711d4100f68588139017a057c1f093271e023c240388f04806b002401a84270116007c2f5804100020034001860503c6215c2ef803d00aa00dc6718267016e0f845e58bd10e7a2f0201ec009084e17ac0208001001a000c30281e310ae408c2ef806d06be02dc1f0803d17462cd42ce9097010d00d6020800100b2015401a4059801200042f58041001a000c302801f018a177c03683dd009207940db8e3703c6215c811807d264e069c2338f131dca117c62440358036338a010cf011e123b946da81f12019007e2f580410002003430080028037026c049401199c6015404a400da10e33f2001c6290042000400485df001a0044001801b0c12095405b8423118a097c024801f039a402c7f18f69058218942cd865f0356045403980d0803f177c0008009001a0044001801b0c12095405b84230b6623140248569003a007c02c821312ba0b2425481ab200e09a2006c011016e004400d80030846177c05e800d0b660074004856f0ace012400085df006a0f742b440358846086c0598fe3006a189438f805a8023006c0018001001201042ef8f5d07c6097c05688b10c1209547b680b1018a098c0c091cf095206ac008902a803718a403f80b7003501ee6788d012122325a02dc05b0cc9006e01085df0006002403d807f008200044588097003602044ea89a70e722742040c5df0c12095412f88b10846092410981bf014501ee00083dd00060004004804100f63324040407b801201fc00080410bbe180c05e801b001a029479881db12221f4403d40a58c06002403f80010082177c00d80a5001b00242b785670006108c00080410bbe084c16584a9001a059a052c049003a2f8409b405b843e086c9208def00b63cd423b80cd020501fe00083e3008200040048003014a022c12485df015a22c4057807f04aa097c13d8849204e028a057c003014a02b4057825f0012095413d830f0bbe22c4045824900020104051c165014635ac58e8b3906362caa058c2650b3a17645d18db51cf23b940e58e2a815f0024000804103c6408c42b91cf0b3a2e8c75240ad8012000c052808b04920004020854b0102321c6788cff10e2341c01c85271bad029600485df014a22c406240a58012000c21185df018a022410985b302cd028e6cf8edd21223b52001c6290005026e74f85211d45025e42b83dd1eca3d8427e400d9942325c678823b19fd000e00180bd0019025603b80939d3e36349248e8e810f2e446d8813f1add01fe2ef860880f700c496e8ed51d06367c6f88055041d01de0bf93351b5e3bfc7718f531df9017e2ef81e91fc6080a02ac02f0bb1003600180b7001900be6c682471cc9003602080010bbe0032010c00107b9006e7818db71dd208ec6fb400d9d3e3634747823b1bc1002e228801a80070104000800900060f8400685df0016182411f8045018a00bc045842704c61a6430c80210946417415f8849072e3b4411893270cfe46aa022cf011b6a3c249438ee4805f177c004800300020f84006800b00da1824062816f04c606fc251808b008208fc017819f035606942708457012a05ec42b81dd03a6006c54b402f8bbe0024001800107c20034005806d0c1203140b78263037e010411f8ce3005e011428a84cd00aa075c03d405580aa2cd41578b911b663dbc6d740559e0236d47eb8ee4805f177c004806d0c1200041f0800d018a05bc13181bf0946109c045823f0082215c03b91ab00fe0154841802f19c501562708457012d00be34b806d07c216742ec905d028e08c40b8872d0e6a30ea006c00902be42c2005c0090002000c02080c50ade159c1318cc92061000e00083e3001a00242ef8003116203140ca800b005e095404d402f87161a6421386210162017c17490228017003400485df000622c40d5802f00020104043823f04aa0154789800a810f003400485df000622c40ca80c5005e021c7b681e320460b8476883ae810f) (ReplayFast.packedGroup 6 0x4842009c021005a18c46718001008e378c6c78eb3082e00ec8ea8ead0e1a0124733802900263912024d1d51d5a00047598de31d3e399c19e85dd00d900ee0108047005a3aac22d863119c614940008eb31b1e16b4707815304f20cf4233814915f500b6024804d005a012402380210096162c31e86b500760192025c00525263782016c049005a35540308d90805b012401693411bc900b601f802d0093363c9428eb0808f008402380010c62338c02580590092012c01080470c62338c00085d9007e016c0148005005e01da02dc03f0bb201dc126922b1c9d012602580470002012414691551b2101262ec8049048e4d04734404b9b1e011c6f185d90002016c7594047808e012c026d2931aa9012e01f80351bd61aac9484035806a1762024c03f25223794071804a808f17646c78eb1006b3e4c8424021804200d405e8d8a806b008401a8047000202f4146923e808f00d401080bd1aaa36549a38d96806b008405e8d8e8043017c0108e911bbe00d40238001009201c402a4049846e377a023ce910816023c74c843110221e141e29002806b00847488ddf00be176401a8001008e14dc3788e63053e3dcc12380731c15011e6ef840b011e021406a8e62806b3a4474c8f93050d0086024803500be011c0268021000201c4037805f000201c401f802d88160b92010c0350092011c026805f00ce00841ac824b1ba9008601f840b005a0082026c05f009a000403890911d55013601f8eb11cce176c12592c71e5a3d52023c049006a017c7578de9081601340008071008d0136757804d1d91012602485d9007e0174035800100ee091c6ea8f9b22e101de94890e500eb10246f6406b8d56019e01f929110ca0d6202ec0490bb200fc6f48e6d048e4a42024ceaf1bc61764733824722924604759878b000214449478eb0806b017c01a804900ce176435a8457007e023c02e8c6f211a3e34205800101dd01767368e4b00ba090c00083570365019e035803f00ce4a4443280ef000237aa035c24d02d5019e7368e4b00ba2fbc000878b1d920d5c28888ca809300d401f808f00920174077929121224d3202ecde91cda392c0b48eca809300d400080490042373c3b68358804300fc205802124c64232024c08f1d92392c127814a806b3abc6f18e451cce00d40b48eb2806b39140008eb1049e2192014c049000e162c01483db00d609e408481a703320694033805d0d3616dc2d8803480e705049469058806b00d479a406d8822201481e406b87b6088c0248029034e04240cc805d0b6202f493681e304c2181467484e100d6137201ac03500da18f201ac6f5006a1ad43b284390e323df202ec05d23b60f54147903e80e31bc429b800704aa47548e48281230e1c9c25284a3240e1d9434b91cc80db095437e8bc680d70fcc7be843880cb14dc1ed8161006a1ad41d686f50872476c225918706da16dc2c4868b1f3a1d92004c52100110186205915480bf1904000863e80b74b647334059a456366202ac6f31d25014611c8e62809b008401f91bd2521002600484328097053405540479d2e259475c404584d63612020c01b1d2100f669984071bbe46d42174037a35a377a01ac3f3050100b686286b480573134937402984461ef2012c36301ad002e014800a8043102c93f4009902e203c42887db0011007e21080630e1a101c290880f003e13cc3ed82650afa404c8ae83d6803f1084031852108261c3440b880f09e621443ed857d207a0f5c1f6828480370014747401586760cbc3a040138bba09ac85387c50c25004611680508017005c005400d8fa20182004c4130c29000e00385fa8003189c3148009002200040cf90b0800317ac0208001001a000c008820500361bf4009808b049201543008605016e0f847b6804517a22f342d48b8e802717ac0208001001a000c00d86fd0022002400f8249002a009400982490bd60104000800d00061bf430383dd00aa250a00fc5eb00820004006800300361b94008934b003e338c1ee80010bd6010400680030c0a1bf402a82050056186c02c8020805717ac0208001001a000c10285df12862f445e982670e622f2a00dc01b016e00242f5804100020034001801b011600b43008011084e08142ef83e11d4a1814015826304f600f4195884900da12a401a402d803602dc00085eb00820034001801b0c02002400884270116177c13184b700ca00ae30281e306a600da00dc0110bd60104000800d0006002400d8423018a0124300802b04361814023835300be1a6401640478c0a201c7b488791f5e017a016c0490df21b9c1a983a901c2016a015c60100921814016401b8bd60104000800d00060044062801b0c0a01e40d580470056015403b8bca8057010400480010bd600340018011018a006c10283a900f606ac10d82e91e26013200dc01f0012010400085eb001a000c0358011803602d400d80bd0012006c025801f0022022412485eb00820004006800308460614858834b0bbe095c0f48547036a078c7d283e1109220f413a90150c4a085454b401b802217ac0208001001a000c00d86fd049201541ee86051285006e01580b700020f742f58041000200340018009003e004401580490c0a00b47d2801b0c0a000402085df00e201545e88bc112861cf43998bcb04a62f4a038c00900820004024860504be))) (q (q (ReplayFast.packedGroup 6 0x8c02b80590051008e0508022804302840108023811e00ca010c0230042424401c402180c201a4050801f007200dc319802080d3008c1d28039004600dc69f90bf1a5d018601b80650045016602c90bf0081008e0508039006e0182005c0230015019e3158000806b10940a7402180c206e420b80670a62008469e8eb919b6335c25086ee80430e9469c80211a7e475400790850bb100862ea80350aa20584010406780c201961d2802e80c334cc20b860b053e017a01cc0370071017e083864680ab2064400401f8066007c027904300a9007e01980371a5a105c00f40258a56037a00ac0150a150016002802480bb001419e405b800a3a0a02cc0051d61015e0028e9080a70014759404d800a3aaa025c0051d59011e0028e2e808700147074041800a399a01fc0051d3d00f60028de2807711cc628403781860022019c033018200dc6aa84171a22013c0f5877b1e6e011405440399a220e946c54037818600ce0148005067a378c20b8033009e406a019c005017a34da017c0051a6d00a60028d8e804338d467484570d9217c41df401b883a12841094019a1a20c34945401591ee1422002c00508560022009c41d00990016002801b01a6001400980b51a3e102c00a801b262a115c8b54015800a34e400d842b0032039c0028d1f0816005200cc0051a72001421580011a82102400ad1550035004e00d842b2602004c0028d11000a10ac0008d410812006c01f80191a76008467192270a421c3402588171216375c8468139101608fc2a58457002a0162010c03f0de210c45dc90e480331284331852f00ad004e0028d390856000402340058036043c215801b0052039c0108039000e14dc017815f0066010c84684311102115c407854b0d6a2f6c89e911709c23cdc376803b2062004c3168357000a164482e8ae71c9900160028ea723823a92009c42b002618ec2c480370a92006404f403b993a33548cd8caa806f086412e403382be022400384a1262a09f467480370dda1b84009841d0426441c235402f8856006c0149300802710ac07380051d4e37840098ea8805300bc00d8029085600047b78ec51bce056c735402f816a00a4010801b005e10ac00080410bd60ecc01d863f086216844078f37007a3554041804f05a240a48bf80f303de00ca01ec43110221e14440854b0072423422b842b0002451c02d8076807710ac00080410a6e1bc47b9803b1b26355401e8d68807700ec09c8052805f00a400d802f000a06ea01dc0390a6e1bc486284e0805f10ac0008029003600bc7b78ec4805f10ac00080290082008400d8039005e338c913908d1102204401d84570a961e148c0914700b740d411f813900b34acc2ec40538f1a451a017c42b0002010401c90c50856000402086b50bb204143c69034805300bc00d8021094210ac000815f262a02d485584570052338c8ad87f7256900be010842b0002006c8ea85d9005e46dc6cc402f8042006c017805280af20649528ce280a747542ec8039074a10ac0008d551baa091c03b402f881200848ea85d9000a006c21580b900a63634017922480a7109404581850002458c1ca872104ee080431880e8807b00e48cd80c902da1e4438383e90f1d0086029803d016a00846f24053803600e492f40438856102c203809c808310242038ec4807b10ac01e8001003600e402180411b21010e01e842b0002006c0298ebd0812010a029d091003501064108d98807b006c2159300806f057c67493150a5e128404484231f6a09c402c819a8067102c01c82d100a61dd4440908d05b619d410891190f66191496b4021874a006a009c5d5081244b440b88510c1e203c79b803923823c5c02782d100a61dd489a902901da0b6c009401b803634ca00fc0211a5d006e0198ddf003610ac020801f006e3a4c02b8e41007a47940008cc5000e016604482210bca107c0af93150a5e33a4869827108ea04d202bc42b00023a643058cc3197e03fa020c041006702d400fc42b003e00046c580371d2600cc6ef82a91f961e144088ff522ea338c93b8e94806710ac0008d8b0066015a00fc01b008210840318e9b0812362c01b8e930856016474c801f07ca44b498892f12366204440b857d0f0a214482481391cc6177412386110bb2099437e9013239607b426e401f80b23a6400d80411d36102401b8e9300b617643188ce30862007c473405b9cc63a6c2048d8b0066091c87240599d36362c01992c31cc501066ef80411d35015672080691cc500f674a8091007901460b08a18809b3e041e8404b881223ca024c179246100de01b8d32808f12d42918d111a8210249a892d4806f00dc05a86f31b1501060ad8e628077366400f8d92805b435421080631f0a022c13b82b304020f5c51481fa8053102c03a40218bba046a009c87504da09bc79e4009816e02f401080131d2200a401680051d1e0f6c3188ce300023a6c6ef840b1b1601548ea8e95053e0022016c0bd0026176401080290c62338c0008e911bbe102c6c585290866204440787851e6e398c14f8247176500a605e80131d320084014858b1d363a446ef80511b1500a60208013817a008401680010c62338c0098059008e00b401486fd0042004c3188ce3000200fc03b8529177210da014c021005a004c3188ce300020164010802d002618c49ab803f0132) (ReplayFast.packedGroup 5 0xf2006ce350896434a001c0050006003400d8010801b09240224003a3aa004420d860b003606140538003001a00640bc910e8007338c12380490022106c250801b0426007c17c81410006067c94c85ff15d1000e250852f0022106c7da8025177a2eec39d8003177d0096008841b094217f4109401f800a013200dd1d50a5e00140468ce30bb2006c026824705f223e449e8999003e067c4c7401f8e763eec4d0401b922a1f448874011806e001605d801f00361a64008800500c21094045802500c6061c390865b0c961964011823100bd0096011802f00c212842978f3f08e2014c01f805700aa488200dc0b90045004600280610572197439080b900e9001605d842500c2008c2998181200a00140cf81c719d1001621280610176008c250917d030202d4015805b004a14cc8028fef0036096c00282a50056006c8f980bb016a016c012825b0a660a740084005800a00c40cc802709ae0042015c1810176008c05a801b02c21bd41d686b523aa00ac8fd401b8176006c0328f8100ed006e03280770036060429991a700c2194401a8ff88037019403b80231f021a1c345805f084a12848be8181202601840459019003617f40f1406580ae019407340778a66060487980758176008a030c0bb00c101ce29a888a80e300f4123806d008d01be05a806d818200da035c885241a04aa034c24b00790096012802880cf039c01b4065a1ee008a030c00100bf039c02b400f801e4a5202ec00f18d101660078dea809f003c6f2404d801e3722023c00f1aa901160078dec8083003c6ef403d801e375201cc00f1bcd00d616282c1056a435401a4037801e00f2011c00f004500ce10982a30a1212ac35f8212804b091c0204023807a013400f814910d2015a00fc0b50051003e01180250186007c00783a51a81009600f800f1d35007e033801f0182008a00fc0230186009400f82a9007100966c5801f874a009469f80250066008c317801e80673444012c0c30047008c02b40219c6a386c012401f9a5e42d469e400f80b20e94007801f0f02017c01080c31a75008e0048064803f003c01985170142007c0608023096a182c982846704f201145f98107034e29c2019c01f018200846c94023803e030468880c3003f008c017801f005242c480a81510332013c0078021082e0284305827900ba02a43c887990066145c0838a7280670394023401f8142007a017c009005d003e02c83a5001e00dc69c400f801e0e9402c400f80be14d401b8059014200cc011845f10ba31bc5c886fb001d017e01b806500b3182c0508033006e0a7c20b805f1a65008e03480c1004500e61058d328047)) (q (ReplayFast.packedGroup 4 0x12005c4a70032019c00080530006004c008815500961c9c00590ab19c61c3401f800300960f7c01d4019801a015a002c02d000900560638004802748a40024011a4e60012007c4210009003605d8005800a00440274005808200dc007800500b200340098045002a023c02e40158c5e00da009c00500b200dc29a8003007200341d985d503520134496911c801b00dc02c80c10019001601b8013047e001429a80730dfa4b8c2518bc4802701b48458046800b01c42ec400380060014008c04100da4244023400d80d2011a001c005001a00140018037000a004c02c40038022000c002827d1f2617648428040802718d40014011800a013a001c0050006013a007c0c1008d000e0028003001b011c002806c8007000c21f8010800700440068003094214bc047800f04c2058402892990026008420d84a1002a18bc0358a9680271a0c297841b003a12840c7850b00263f72007c005003201a44a1800d8022106c250821300361794297801f001e001c006400f8022006c3178019011e00140b0800f00b9007e008841b003614bc002914d206e062c71a8457009a4364020401b8a5e0044001841b094200cc109801f0bd2193400d870102c2008200fc41b0c96089400dcf8102550066001800500b10036250841b1f6a0032001c0050006) (ReplayFast.packedGroup 1 0xd0012008c00c806f0052000478d80428003002c0078015000600640338001000e004c008838d002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27281 : (runProg 6 (evenMask 217) (s27281,get4 s27281 0) p27281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3899 := (m.poolC true [11] [4, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [4, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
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
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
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
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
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
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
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
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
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
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h8 h10 h24 h36 h38 h44 h72 h74 h80 h85 h88 h98 h102 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27281 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z980 91),Z4656,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1903 101),Z5591,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 Z2790 120),Z7166,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3891,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4986,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2220 u108 108),(R (R Z5982 u24 24) u88 88),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2977 121),(R (R Z7634 u24 24) u88 88),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4214 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1470,Z5110,Z1470,Z1470⟩,⟨Z2420,Z6580,Z2420,Z2420⟩,⟨Z3206,Z7772,Z3206,Z3206⟩⟩,⟨⟨(R u80 Z759 80),Z4448,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u27 Z1571 27),Z5285,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2604,Z6951,Z2604,Z2604⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3746,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1030,Z4704,Z1030,Z1030⟩,⟨(R u101 Z1997 101),Z5661,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u120 Z2841 120),Z7347,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z300,Z4076,Z300,Z300⟩,⟨(R Z1356 u74 74),Z5022,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u101 Z2304 101),Z6136,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u44 Z3069 44),(R (R Z7654 u24 24) u88 88),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z644,Z4268,Z644,Z644⟩,⟨Z1507,Z5131,Z1507,Z1507⟩,⟨Z2443,(R Z6738 u98 98),Z2443,Z2443⟩,Z3259⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4506,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R Z1629 u16 16),(R Z5373 u36 36),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2647,Z6986,Z2647,Z2647⟩,Z3441⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3811,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1100,Z4913,Z1100,Z1100⟩,⟨(R u120 (R u72 Z2057 72) 120),Z5730,(R u120 (R u72 Z2057 72) 120),(R u120 (R u72 Z2057 72) 120)⟩,⟨(R u120 (R Z2911 u88 88) 120),(R (R (R Z7502 u24 24) u88 88) u98 98),(R u120 (R Z2911 u88 88) 120),(R u120 (R Z2911 u88 88) 120)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4128,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u91 Z1388 91),Z5059,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2350 u38 38),(R (R (R Z6454 u24 24) u88 88) u98 98),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3143 121),(R (R Z7678 u24 24) u88 88),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z679,Z4328,Z679,Z679⟩,⟨Z1529,Z5159,Z1529,Z1529⟩,⟨(R u57 Z2499 57),(R (R Z6827 u24 24) u88 88),(R u57 Z2499 57),(R u57 Z2499 57)⟩,(R Z3288 u56 56)⟩,⟨⟨Z896,Z4550,Z896,Z896⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5454 u36 36),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u120 Z2685 120),Z7023,(R u120 Z2685 120),(R u120 Z2685 120)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3859,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4939,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z2134,(R Z5780 u36 36),Z2134,Z2134⟩,⟨(R u121 Z2943 121),(R (R (R Z7567 u24 24) u85 85) u88 88),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u10 Z475 10),Z4164,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1421 91),Z5083,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2381 u102 102),(R (R Z6486 u24 24) u88 88),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3187,Z7719,Z3187,Z3187⟩⟩,⟨⟨(R u80 Z713 80),(R Z4384 u36 36),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1546,Z5185,Z1546,Z1546⟩,⟨Z2565,Z6897,Z2565,Z2565⟩,(R u120 Z3308 120)⟩,⟨⟨Z930,Z4596,Z930,Z930⟩,⟨(R Z1867 u98 98),Z5507,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u101 Z2732 101),(R (R Z7109 u24 24) u88 88),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3661,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z992,Z4668,Z992,Z992⟩,⟨(R u37 Z1961 37),Z5600,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2804 u102 102),(R (R Z7332 u24 24) u88 88),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3930,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4994,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2227 44),Z6022,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2981 121),(R (R Z7640 u24 24) u88 88),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 Z596 80),Z4222,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R Z1494 u85 85),Z5116,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2429,Z6606,Z2429,Z2429⟩,⟨Z3210,Z7787,Z3210,Z3210⟩⟩,⟨⟨Z776,Z4462,Z776,Z776⟩,⟨(R u91 Z1585 91),Z5297,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2623,(R (R Z6971 u24 24) u88 88),Z2623,Z2623⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1038 u88 88),Z4726,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2009,(R Z5671 u36 36),Z2009,Z2009⟩,⟨(R u120 Z2887 120),(R Z7361 u98 98),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z323 u8 8),Z4088,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u27 Z1364 27),Z5033,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2313 101),(R (R Z6247 u24 24) u88 88),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3101 u108 108),(R (R Z7658 u24 24) u88 88),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z657,Z4284,Z657,Z657⟩,⟨Z1511,Z5137,Z1511,Z1511⟩,⟨(R u44 Z2452 44),(R Z6769 u98 98),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3264⟩,⟨⟨(R u80 Z822 80),(R Z4516 u36 36),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u80 Z1635 80),(R Z5381 u36 36),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2662,(R Z6998 u98 98),Z2662,Z2662⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3817,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1104,Z4918,Z1104,Z1104⟩,⟨(R u57 Z2083 57),(R Z5754 u36 36),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u57 Z2929 57),(R (R Z7507 u24 24) u88 88),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4138,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1393 91),Z5066,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2356,(R (R Z6460 u24 24) u88 88),Z2356,Z2356⟩,⟨Z3158,(R (R Z7682 u24 24) u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u10 Z689 10),Z4342,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1533,Z5166,Z1533,Z1533⟩,⟨Z2537,(R Z6845 u98 98),Z2537,Z2537⟩,Z3294⟩,⟨⟨Z906,(R Z4564 u36 36),Z906,Z906⟩,⟨(R Z1787 u36 36),Z5463,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u120 Z2690 120),(R (R Z7056 u24 24) u88 88),(R u120 Z2690 120),(R u120 Z2690 120)⟩,Z3563⟩⟩,⟨⟨⟨Z139,Z3866,Z139,Z139⟩,⟨Z1162,Z4957,Z1162,Z1162⟩,⟨(R (R Z2166 u74 74) u108 108),Z5789,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u57 Z2947 57),(R (R (R Z7572 u24 24) u85 85) u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u10 Z484 10),Z4172,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u91 Z1425 91),Z5090,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2392,(R (R Z6492 u24 24) u88 88),Z2392,Z2392⟩,⟨Z3194,(R Z7740 u98 98),Z3194,Z3194⟩⟩,⟨⟨Z735,Z4404,Z735,Z735⟩,⟨Z1550,Z5201,Z1550,Z1550⟩,⟨Z2578,(R (R Z6920 u24 24) u88 88),Z2578,Z2578⟩,Z3319⟩,⟨⟨Z934,Z4612,Z934,Z934⟩,⟨(R u37 Z1879 37),Z5529,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2748 u85 85),(R (R Z7114 u24 24) u88 88),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1011 u24 24),Z4682,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u37 Z1971 37),(R Z5615 u36 36),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2829 u56 56),(R (R Z7337 u24 24) u88 88),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z268 u8 8),Z4052,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1307,Z4999,Z1307,Z1307⟩,⟨(R u44 Z2235 44),(R Z6062 u98 98),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7644 u24 24) u88 88) u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z621,Z4242,Z621,Z621⟩,⟨(R Z1499 u85 85),Z5121,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2433,(R (R Z6719 u24 24) u88 88),Z2433,Z2433⟩,⟨Z3234,Z7808,Z3234,Z3234⟩⟩,⟨⟨(R u80 Z809 80),Z4472,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u91 Z1592 91),Z5320,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2632,(R (R Z6976 u24 24) u88 88),Z2632,Z2632⟩,Z3384⟩⟩,⟨⟨⟨Z35,Z3783,Z35,Z35⟩,⟨Z1044,Z4904,Z1044,Z1044⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5691,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u120 Z2896 120),Z7373,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z352,Z4098,Z352,Z352⟩,⟨(R u91 Z1379 91),Z5039,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2322 101),(R (R Z6354 u24 24) u88 88),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3106 57),(R (R Z7664 u24 24) u88 88),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z666,Z4296,Z666,Z666⟩,⟨Z1515,Z5146,Z1515,Z1515⟩,⟨(R u80 Z2470 80),(R (R Z6818 u24 24) u88 88),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3270⟩,⟨⟨(R u1 Z836 1),Z4528,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1659,Z5431,Z1659,Z1659⟩,⟨(R u120 Z2674 120),Z7003,(R u120 Z2674 120),(R u120 Z2674 120)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3824,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1115,Z4924,Z1115,Z1115⟩,⟨(R u121 Z2106 121),(R Z5767 u36 36),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2934 121),(R Z7512 u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z455 u74 74),Z4146,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1397 27),Z5071,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2367,(R (R Z6471 u24 24) u88 88),Z2367,Z2367⟩,⟨Z3173,(R (R Z7686 u24 24) u88 88),Z3173,Z3173⟩⟩,⟨⟨(R u80 Z699 80),Z4352,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1538,Z5173,Z1538,Z1538⟩,⟨Z2553,Z6887,Z2553,Z2553⟩,(R u120 Z3299 120)⟩,⟨⟨Z913,(R Z4578 u36 36),Z913,Z913⟩,⟨Z1813,(R Z5470 u36 36),Z1813,Z1813⟩,⟨Z2697,Z7084,Z2697,Z2697⟩,Z3570⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3875,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1170 u24 24),Z4970,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2170,Z5844,Z2170,Z2170⟩,⟨(R u57 Z2952 57),(R (R (R Z7576 u24 24) u85 85) u88 88),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u27 Z529 27),Z4184,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u91 Z1429 91),Z5095,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2404,(R Z6536 u98 98),Z2404,Z2404⟩,⟨Z3198,(R Z7754 u98 98),Z3198,Z3198⟩⟩,⟨⟨(R Z749 u16 16),Z4420,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u27 Z1554 27),Z5240,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2588 u98 98),Z6924,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3325⟩,⟨⟨(R u27 Z945 27),Z4624,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1894 101),(R Z5550 u36 36),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7119,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1015 u24 24),Z4690,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u101 Z1985 101),Z5650,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u120 Z2837 120),(R (R Z7341 u24 24) u88 88),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R Z272 u38 38),Z4064,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1348,(R Z5014 u36 36),Z1348,Z1348⟩,⟨Z2276,Z6070,Z2276,Z2276⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7649 u24 24) u88 88) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z634,Z4252,Z634,Z634⟩,⟨Z1503,Z5126,Z1503,Z1503⟩,⟨Z2437,Z6728,Z2437,Z2437⟩,⟨Z3247,Z7839,Z3247,Z3247⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4486,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨Z1603,Z5349,Z1603,Z1603⟩,⟨Z2642,(R (R Z6980 u24 24) u88 88),Z2642,Z2642⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3789,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1065,Z4908,Z1065,Z1065⟩,⟨(R u120 (R u72 Z2047 72) 120),(R Z5714 u36 36),(R u120 (R u72 Z2047 72) 120),(R u120 (R u72 Z2047 72) 120)⟩,⟨(R u120 (R Z2907 u88 88) 120),Z7387,(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨(R u72 Z386 72),Z4114,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u91 Z1383 91),Z5045,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2341,(R (R (R Z6401 u24 24) u85 85) u88 88),Z2341,Z2341⟩,⟨(R u121 Z3136 121),(R (R Z7674 u24 24) u88 88),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z671,Z4316,Z671,Z671⟩,⟨Z1519,(R Z5155 u36 36),Z1519,Z1519⟩,⟨(R u80 Z2481 80),(R (R Z6823 u24 24) u88 88),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3277⟩,⟨⟨Z883,Z4542,Z883,Z883⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5441,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u120 Z2679 120),Z7010,(R u120 Z2679 120),(R u120 Z2679 120)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3835,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1141,Z4931,Z1141,Z1141⟩,⟨Z2122,(R Z5773 u36 36),Z2122,Z2122⟩,⟨(R u121 Z2939 121),(R Z7525 u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u10 Z470 10),Z4154,(R u10 Z470 10),(R u10 Z470 10)⟩,⟨(R u27 Z1401 27),(R Z5078 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2376 u102 102),(R (R Z6478 u24 24) u88 88),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3180,(R Z7693 u98 98),Z3180,Z3180⟩⟩,⟨⟨Z706,Z4372,Z706,Z706⟩,⟨Z1542,Z5178,Z1542,Z1542⟩,⟨Z2560,(R Z6891 u98 98),Z2560,Z2560⟩,Z3303⟩,⟨⟨Z921,(R Z4586 u36 36),Z921,Z921⟩,⟨Z1851,Z5488,Z1851,Z1851⟩,⟨(R u37 Z2708 37),(R Z7099 u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3577⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3881,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4980,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2211,Z5854,Z2211,Z2211⟩,⟨(R u121 Z2973 121),(R Z7601 u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4202,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1455,Z5103,Z1455,Z1455⟩,⟨Z2411,(R Z6564 u98 98),Z2411,Z2411⟩,⟨Z3202,(R Z7762 u98 98),Z3202,Z3202⟩⟩,⟨⟨(R u80 Z754 80),Z4436,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u27 Z1564 27),Z5245,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2592 u98 98),Z6931,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3341⟩,⟨⟨(R u91 Z971 91),Z4644,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1898 101),Z5579,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2780 120),Z7148,(R u120 Z2780 120),(R u120 Z2780 120)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z982 91),Z4662,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R u101 Z1904 101) u102 102),Z5595,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R u120 Z2792 120),(R (R Z7308 u24 24) u88 88),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3899,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4989,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2222,(R (R Z5983 u24 24) u88 88),Z2222,Z2222⟩,⟨(R u121 Z2978 121),(R (R Z7635 u24 24) u88 88),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z560,(R Z4216 u36 36),Z560,Z560⟩,⟨Z1476,Z5112,Z1476,Z1476⟩,⟨Z2421,Z6584,Z2421,Z2421⟩,⟨Z3207,Z7775,Z3207,Z3207⟩⟩,⟨⟨(R u80 Z760 80),Z4452,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u27 Z1572 27),Z5293,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2616,Z6958,Z2616,Z2616⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3749,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1031,Z4708,Z1031,Z1031⟩,⟨(R u101 Z1998 101),(R Z5665 u36 36),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2850,Z7349,Z2850,Z2850⟩⟩,⟨⟨Z317,Z4080,Z317,Z317⟩,⟨(R Z1357 u74 74),Z5026,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u101 Z2307 101),Z6162,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3074,(R (R Z7655 u24 24) u88 88),Z3074,Z3074⟩⟩,⟨⟨Z650,Z4272,Z650,Z650⟩,⟨Z1508,Z5132,Z1508,Z1508⟩,⟨(R u44 Z2446 44),Z6745,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3260⟩,⟨⟨(R u80 Z819 80),Z4508,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R (R Z1630 u16 16) u24 24),(R Z5376 u36 36),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨Z2649,Z6988,Z2649,Z2649⟩,Z3443⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3813,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1101,Z4914,Z1101,Z1101⟩,⟨(R u57 Z2067 57),Z5735,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2916 57),(R (R Z7503 u24 24) u88 88),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4132,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u91 Z1389 91),Z5060,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2351 u38 38),(R (R (R Z6455 u24 24) u88 88) u98 98),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3144 121),(R (R Z7679 u24 24) u88 88),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z680,(R Z4330 u36 36),Z680,Z680⟩,⟨Z1530,Z5162,Z1530,Z1530⟩,⟨(R u121 Z2516 121),(R (R Z6828 u24 24) u88 88),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3291⟩,⟨⟨Z898,Z4552,Z898,Z898⟩,⟨(R (R Z1735 u36 36) u38 38),Z5457,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u120 Z2686 120),Z7026,(R u120 Z2686 120),(R u120 Z2686 120)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1147 u88 88),Z4940,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u10 Z2135 10),(R Z5782 u36 36),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u121 Z2944 121),(R (R (R (R Z7568 u24 24) u85 85) u88 88) u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u10 Z478 10),Z4166,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u91 Z1422 91),Z5085,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2382,(R (R Z6489 u24 24) u88 88),Z2382,Z2382⟩,⟨Z3188,(R Z7733 u98 98),Z3188,Z3188⟩⟩,⟨⟨Z717,Z4396,Z717,Z717⟩,⟨Z1547,Z5190,Z1547,Z1547⟩,⟨Z2567,Z6898,Z2567,Z2567⟩,(R u120 Z3310 120)⟩,⟨⟨Z931,Z4598,Z931,Z931⟩,⟨(R Z1869 u108 108),Z5508,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u101 Z2734 101),(R (R Z7110 u24 24) u88 88),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3663,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1003,Z4670,Z1003,Z1003⟩,⟨(R u37 Z1962 37),Z5601,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2806,(R (R (R Z7333 u24 24) u88 88) u98 98),Z2806,Z2806⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3931,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4995,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2229 44),Z6030,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2982 121),(R (R Z7641 u24 24) u88 88),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 Z608 80),Z4226,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R Z1495 u85 85),(R Z5117 u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2430,Z6618,Z2430,Z2430⟩,⟨Z3211,Z7790,Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4464,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u91 Z1586 91),Z5304,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2626,(R (R (R Z6972 u24 24) u88 88) u98 98),Z2626,Z2626⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3775,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1040 u88 88),Z4728,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2011,Z5687,Z2011,Z2011⟩,⟨(R u120 Z2888 120),Z7366,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R Z324 u8 8),Z4092,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u27 Z1371 27),Z5034,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2316 101),(R (R Z6248 u24 24) u88 88),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3102 u108 108),(R (R Z7661 u24 24) u88 88),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z660,Z4288,Z660,Z660⟩,⟨Z1512,(R Z5138 u36 36),Z1512,Z1512⟩,⟨Z2463,Z6770,Z2463,Z2463⟩,Z3265⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4520,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u80 Z1644 80),Z5398,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2668 u36 36) u56 56),(R Z6999 u98 98),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1105,Z4919,Z1105,Z1105⟩,⟨(R u121 Z2093 121),(R Z5760 u36 36),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2931 121),(R (R Z7508 u24 24) u88 88),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4139,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1394,Z5067,Z1394,Z1394⟩,⟨Z2358,(R (R Z6462 u24 24) u88 88),Z2358,Z2358⟩,⟨Z3160,(R (R Z7683 u24 24) u88 88),Z3160,Z3160⟩⟩,⟨⟨(R u10 Z690 10),Z4344,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1534,Z5167,Z1534,Z1534⟩,⟨Z2541,Z6850,Z2541,Z2541⟩,(R u120 Z3295 120)⟩,⟨⟨Z908,(R Z4566 u36 36),Z908,Z908⟩,⟨(R Z1788 u36 36),(R Z5466 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u120 Z2691 120),Z7059,(R u120 Z2691 120),(R u120 Z2691 120)⟩,Z3564⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨Z1164,Z4959,Z1164,Z1164⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z5793,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u57 Z2948 57),(R (R (R Z7573 u24 24) u85 85) u88 88),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z512,Z4178,Z512,Z512⟩,⟨(R u91 Z1426 91),Z5091,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2395,(R Z6493 u98 98),Z2395,Z2395⟩,⟨Z3195,(R Z7743 u98 98),Z3195,Z3195⟩⟩,⟨⟨Z738,Z4412,Z738,Z738⟩,⟨Z1551,Z5205,Z1551,Z1551⟩,⟨Z2580,Z6921,Z2580,Z2580⟩,Z3321⟩,⟨⟨Z935,Z4614,Z935,Z935⟩,⟨(R u37 Z1880 37),(R Z5545 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2753,(R (R Z7115 u24 24) u88 88),Z2753,Z2753⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1012 u24 24),Z4684,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u37 Z1972 37),(R Z5616 u36 36),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2830 u56 56),(R (R Z7338 u24 24) u88 88),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4054,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u10 Z1324 10),Z5000,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u44 Z2236 44),(R Z6064 u98 98),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7646 u24 24) u88 88) u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z622,Z4244,Z622,Z622⟩,⟨Z1500,Z5122,Z1500,Z1500⟩,⟨Z2434,(R Z6721 u98 98),Z2434,Z2434⟩,⟨Z3239,Z7811,Z3239,Z3239⟩⟩,⟨⟨(R u80 Z810 80),(R Z4476 u36 36),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u91 Z1596 91),Z5327,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2633,(R (R Z6977 u24 24) u88 88),Z2633,Z2633⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3784,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1055,Z4905,Z1055,Z1055⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5695,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u120 Z2897 120),Z7376,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u72 Z380 72),Z4100,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u91 Z1380 91),Z5040,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2325,(R Z6362 u98 98),Z2325,Z2325⟩,⟨(R u57 Z3112 57),(R (R Z7665 u24 24) u88 88),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z668,Z4304,Z668,Z668⟩,⟨Z1516,(R Z5150 u36 36),Z1516,Z1516⟩,⟨(R u80 Z2471 80),(R (R (R Z6819 u24 24) u88 88) u98 98),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3271⟩,⟨⟨(R u1 Z842 1),Z4530,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5432,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2675,Z7004,Z2675,Z2675⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3825,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1138,Z4925,Z1138,Z1138⟩,⟨(R u121 Z2109 121),(R Z5768 u36 36),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2935 121),Z7513,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u10 Z460 10),Z4148,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R u27 Z1398 27),Z5074,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2368,(R (R Z6474 u24 24) u88 88),Z2368,Z2368⟩,⟨Z3174,(R (R Z7687 u24 24) u88 88),Z3174,Z3174⟩⟩,⟨⟨(R u80 Z700 80),Z4360,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1539,Z5175,Z1539,Z1539⟩,⟨Z2554,(R Z6888 u85 85),Z2554,Z2554⟩,Z3300⟩,⟨⟨Z914,(R Z4580 u36 36),Z914,Z914⟩,⟨Z1814,(R Z5472 u36 36),Z1814,Z1814⟩,⟨Z2700,Z7094,Z2700,Z2700⟩,Z3572⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3877,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1194,Z4972,Z1194,Z1194⟩,⟨(R u44 Z2175 44),Z5850,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2953 57),(R (R (R Z7577 u24 24) u85 85) u88 88),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4186,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1430 91),Z5099,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2406,(R Z6538 u98 98),Z2406,Z2406⟩,⟨Z3199,(R Z7755 u98 98),Z3199,Z3199⟩⟩,⟨⟨(R u80 Z751 80),Z4424,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u27 Z1558 27),Z5241,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2589,Z6926,Z2589,Z2589⟩,Z3326⟩,⟨⟨(R u27 Z954 27),Z4626,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1895 101),Z5552,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z7134 u98 98),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3742,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1018,Z4692,Z1018,Z1018⟩,⟨(R u101 Z1986 101),Z5654,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u120 Z2838 120),(R (R Z7342 u24 24) u88 88),(R u120 Z2838 120),(R u120 Z2838 120)⟩⟩,⟨⟨(R u72 Z285 72),Z4070,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1351,(R Z5018 u36 36),Z1351,Z1351⟩,⟨(R u37 Z2278 37),(R (R Z6122 u24 24) u88 88),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7650 u24 24) u88 88) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z637,Z4256,Z637,Z637⟩,⟨Z1504,Z5127,Z1504,Z1504⟩,⟨Z2438,Z6730,Z2438,Z2438⟩,Z3251⟩,⟨⟨(R u80 Z815 80),Z4488,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1606,(R Z5353 u36 36),Z1606,Z1606⟩,⟨Z2644,(R (R Z6981 u24 24) u88 88),Z2644,Z2644⟩,Z3415⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3792,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1066,Z4909,Z1066,Z1066⟩,⟨(R u120 Z2054 120),(R Z5715 u36 36),(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u120 (R Z2908 u88 88) 120),Z7391,(R u120 (R Z2908 u88 88) 120),(R u120 (R Z2908 u88 88) 120)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4116,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u91 Z1384 91),Z5048,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2342,(R (R (R Z6402 u24 24) u85 85) u88 88),Z2342,Z2342⟩,⟨(R u121 Z3137 121),(R (R Z7675 u24 24) u88 88),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u10 Z676 10),Z4320,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1520,(R Z5156 u36 36),Z1520,Z1520⟩,⟨(R Z2482 u108 108),(R (R Z6824 u24 24) u88 88),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3280⟩,⟨⟨Z884,Z4544,Z884,Z884⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5443,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u120 Z2680 120),Z7011,(R u120 Z2680 120),(R u120 Z2680 120)⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3841,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4932,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u44 Z2128 44),(R Z5774 u36 36),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2940 121),(R Z7528 u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u10 Z471 10),Z4156,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u27 Z1402 27),Z5079,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2377 u102 102),(R (R Z6479 u24 24) u88 88),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3181,(R Z7696 u98 98),Z3181,Z3181⟩⟩,⟨⟨Z707,Z4376,Z707,Z707⟩,⟨Z1543,Z5180,Z1543,Z1543⟩,⟨Z2562,Z6893,Z2562,Z2562⟩,(R u120 Z3304 120)⟩,⟨⟨Z924,(R Z4588 u36 36),Z924,Z924⟩,⟨Z1854,Z5491,Z1854,Z1854⟩,⟨(R u37 Z2710 37),(R Z7101 u85 85),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3578⟩⟩,⟨⟨⟨Z187,Z3882,Z187,Z187⟩,⟨(R (R Z1198 u85 85) u88 88),Z4983,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2214,(R (R Z5907 u24 24) u88 88),Z2214,Z2214⟩,⟨(R u121 Z2974 121),(R Z7607 u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4204,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1461,Z5106,Z1461,Z1461⟩,⟨Z2414,(R Z6566 u98 98),Z2414,Z2414⟩,⟨Z3203,(R Z7765 u98 98),Z3203,Z3203⟩⟩,⟨⟨(R u80 Z755 80),Z4442,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u27 Z1565 27),Z5251,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2593 u98 98),(R (R Z6947 u24 24) u88 88),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3351⟩,⟨⟨(R u91 Z973 91),Z4648,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1899 101),Z5587,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2781 120),Z7158,(R u120 Z2781 120),(R u120 Z2781 120)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z985,Z4664,Z985,Z985⟩,⟨(R u37 Z1959 37),Z5596,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u120 Z2794 120),(R Z7310 u98 98),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3903,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4991,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2224 44),(R Z5990 u98 98),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2979 121),(R (R Z7637 u24 24) u88 88),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u10 Z567 10),Z4218,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1477,Z5113,Z1477,Z1477⟩,⟨Z2425,Z6594,Z2425,Z2425⟩,⟨Z3208,Z7783,Z3208,Z3208⟩⟩,⟨⟨Z768,Z4458,Z768,Z768⟩,⟨(R u91 Z1580 91),Z5295,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2619,(R (R (R Z6959 u24 24) u85 85) u88 88),Z2619,Z2619⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3750,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1036 u88 88),Z4722,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1999 101),(R Z5669 u36 36),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2858,(R Z7354 u98 98),Z2858,Z2858⟩⟩,⟨⟨Z320,(R Z4084 u36 36),Z320,Z320⟩,⟨(R Z1358 u74 74),Z5027,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u101 Z2310 101),(R (R Z6245 u24 24) u88 88),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3099 u108 108),(R (R Z7656 u24 24) u88 88),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z651,(R Z4276 u36 36),Z651,Z651⟩,⟨Z1509,Z5135,Z1509,Z1509⟩,⟨(R u44 Z2447 44),Z6747,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3262⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4512,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R (R Z1631 u16 16) u24 24),(R Z5377 u36 36),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨Z2651,(R Z6993 u98 98),Z2651,Z2651⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3814,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1102,Z4915,Z1102,Z1102⟩,⟨(R u57 Z2070 57),Z5736,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2920 57),(R (R Z7504 u24 24) u88 88),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4134,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u91 Z1390 91),Z5061,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2353 u38 38),(R (R (R Z6456 u24 24) u88 88) u98 98),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3150 121),(R (R Z7680 u24 24) u88 88),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z681,(R Z4332 u36 36),Z681,Z681⟩,⟨Z1531,Z5163,Z1531,Z1531⟩,⟨(R u121 Z2519 121),Z6830,(R u121 Z2519 121),(R u121 Z2519 121)⟩,(R u120 Z3292 120)⟩,⟨⟨Z899,(R Z4556 u36 36),Z899,Z899⟩,⟨(R Z1737 u38 38),Z5461,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2687,Z7030,Z2687,Z2687⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,Z4947,Z1148,Z1148⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z5787 u36 36),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2945 121),(R (R (R Z7569 u24 24) u85 85) u88 88),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u10 Z481 10),Z4168,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1423 91),Z5086,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2388,(R (R Z6490 u24 24) u88 88),Z2388,Z2388⟩,⟨Z3192,(R Z7737 u98 98),Z3192,Z3192⟩⟩,⟨⟨(R Z722 u74 74),Z4398,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1548,Z5191,Z1548,Z1548⟩,⟨Z2571,Z6899,Z2571,Z2571⟩,Z3313⟩,⟨⟨Z932,Z4600,Z932,Z932⟩,⟨(R (R Z1870 u98 98) u108 108),Z5516,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u101 Z2738 101),(R (R Z7112 u24 24) u88 88),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3670,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1005,Z4672,Z1005,Z1005⟩,⟨(R u37 Z1969 37),Z5606,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2824,(R (R Z7334 u24 24) u88 88),Z2824,Z2824⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4050,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4996,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2230 44),(R (R Z6054 u24 24) u88 88),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2998,(R (R Z7642 u24 24) u88 88),Z2998,Z2998⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4228,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1496,Z5119,Z1496,Z1496⟩,⟨Z2431,Z6626,Z2431,Z2431⟩,⟨Z3219,Z7803,Z3219,Z3219⟩⟩,⟨⟨(R u80 Z807 80),Z4468,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u91 Z1590 91),Z5305,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2627,(R (R Z6973 u24 24) u88 88),Z2627,Z2627⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3776,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1041 u88 88),Z4730,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z5688,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u120 Z2890 120),Z7371,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z326,Z4094,Z326,Z326⟩,⟨(R u27 Z1377 27),Z5036,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2317 101),(R Z6256 u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3103 u108 108),(R (R Z7662 u24 24) u88 88),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z663,Z4290,Z663,Z663⟩,⟨Z1513,Z5139,Z1513,Z1513⟩,⟨Z2464,(R (R Z6794 u24 24) u88 88),Z2464,Z2464⟩,Z3267⟩,⟨⟨(R u80 Z826 80),Z4524,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u80 Z1648 80),Z5409,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z7000 u98 98),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3465⟩⟩,⟨⟨⟨Z88,Z3820,Z88,Z88⟩,⟨Z1112,Z4921,Z1112,Z1112⟩,⟨(R u121 Z2096 121),(R Z5761 u36 36),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2932 121),(R (R Z7509 u24 24) u88 88),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4140,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1395 27),Z5068,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2359,(R (R Z6469 u24 24) u88 88),Z2359,Z2359⟩,⟨Z3167,(R (R Z7684 u24 24) u88 88),Z3167,Z3167⟩⟩,⟨⟨Z691,Z4346,Z691,Z691⟩,⟨Z1535,Z5169,Z1535,Z1535⟩,⟨Z2547,Z6855,Z2547,Z2547⟩,Z3297⟩,⟨⟨Z910,(R Z4568 u36 36),Z910,Z910⟩,⟨Z1799,(R Z5467 u36 36),Z1799,Z1799⟩,⟨(R u120 Z2692 120),(R Z7082 u85 85),(R u120 Z2692 120),(R u120 Z2692 120)⟩,Z3566⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3873,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1167,Z4963,Z1167,Z1167⟩,⟨(R (R Z2168 u74 74) u98 98),Z5799,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u57 Z2950 57),(R (R (R Z7574 u24 24) u85 85) u88 88),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4180,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1427 91),(R Z5092 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2401,(R Z6495 u98 98),Z2401,Z2401⟩,⟨Z3196,(R Z7746 u98 98),Z3196,Z3196⟩⟩,⟨⟨Z739,Z4414,Z739,Z739⟩,⟨Z1552,Z5235,Z1552,Z1552⟩,⟨Z2582,(R Z6922 u98 98),Z2582,Z2582⟩,Z3322⟩,⟨⟨Z936,Z4616,Z936,Z936⟩,⟨(R u37 Z1885 37),(R Z5546 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2758,(R (R Z7116 u24 24) u88 88),Z2758,Z2758⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3692,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1013,Z4686,Z1013,Z1013⟩,⟨(R u37 Z1973 37),Z5636,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2831 u56 56),(R (R Z7339 u24 24) u88 88),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4056,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1329,Z5010,Z1329,Z1329⟩,⟨(R u44 Z2239 44),Z6066,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7647 u24 24) u88 88) u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z628,Z4246,Z628,Z628⟩,⟨Z1501,Z5124,Z1501,Z1501⟩,⟨Z2435,Z6725,Z2435,Z2435⟩,⟨Z3240,Z7833,Z3240,Z3240⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4478,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u91 Z1597 91),Z5333,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2639,(R (R Z6978 u24 24) u88 88),Z2639,Z2639⟩,Z3390⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3786,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1057,Z4906,Z1057,Z1057⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z5699,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R u120 Z2899 120),Z7383,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4104,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u91 Z1381 91),Z5042,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2329,(R Z6364 u98 98),Z2329,Z2329⟩,⟨(R u57 Z3118 57),(R (R Z7666 u24 24) u88 88),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z669,Z4308,Z669,Z669⟩,⟨Z1517,(R Z5151 u36 36),Z1517,Z1517⟩,⟨(R u80 Z2476 80),(R (R Z6820 u24 24) u88 88),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3274⟩,⟨⟨(R u65 Z859 65),Z4532,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5436,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2677,Z7005,Z2677,Z2677⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1139,Z4928,Z1139,Z1139⟩,⟨Z2112,(R Z5771 u36 36),Z2112,Z2112⟩,⟨(R u121 Z2937 121),Z7516,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u10 Z463 10),(R Z4150 u36 36),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u27 Z1399 27),Z5075,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2371,(R (R Z6476 u24 24) u88 88),Z2371,Z2371⟩,⟨Z3178,(R Z7688 u98 98),Z3178,Z3178⟩⟩,⟨⟨(R u80 Z701 80),Z4364,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1540,Z5176,Z1540,Z1540⟩,⟨Z2557,(R (R Z6889 u24 24) u88 88),Z2557,Z2557⟩,(R u120 Z3301 120)⟩,⟨⟨Z918,(R Z4582 u36 36),Z918,Z918⟩,⟨Z1815,Z5474,Z1815,Z1815⟩,⟨(R u37 Z2703 37),(R (R (R Z7095 u24 24) u85 85) u88 88),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3574⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3879,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4977,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2207,Z5851,Z2207,Z2207⟩,⟨(R u57 Z2954 57),(R (R Z7578 u85 85) u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4188,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1446,Z5100,Z1446,Z1446⟩,⟨Z2407,(R Z6540 u98 98),Z2407,Z2407⟩,⟨Z3200,(R Z7756 u98 98),Z3200,Z3200⟩⟩,⟨⟨(R u80 Z752 80),Z4428,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u27 Z1559 27),Z5242,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2590 u98 98),Z6927,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3327⟩,⟨⟨(R u91 Z964 91),Z4632,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1896 101),Z5567,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7140,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3743,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1019,Z4700,Z1019,Z1019⟩,⟨(R u101 Z1995 101),Z5655,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 Z2839 120),(R Z7343 u98 98),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R u72 Z287 72),Z4072,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1354 u74 74),(R Z5020 u36 36),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u37 Z2285 37),(R (R Z6124 u24 24) u88 88),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7651 u24 24) u88 88) u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z640,Z4260,Z640,Z640⟩,⟨Z1505,(R Z5128 u36 36),Z1505,Z1505⟩,⟨(R u44 Z2440 44),Z6734,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3252⟩,⟨⟨(R u80 Z816 80),Z4490,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5356,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2645,(R Z6982 u98 98),Z2645,Z2645⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1067,(R Z4911 u36 36),Z1067,Z1067⟩,⟨(R u72 Z2055 72),(R Z5716 u36 36),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u120 (R Z2909 u88 88) 120),(R (R (R Z7489 u24 24) u85 85) u88 88),(R u120 (R Z2909 u88 88) 120),(R u120 (R Z2909 u88 88) 120)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4120,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u91 Z1385 91),Z5049,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2345,(R (R Z6450 u24 24) u88 88),Z2345,Z2345⟩,⟨(R u121 Z3138 121),(R (R Z7676 u24 24) u88 88),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u10 Z677 10),Z4322,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1527,Z5157,Z1527,Z1527⟩,⟨(R u57 Z2490 57),(R (R Z6825 u24 24) u88 88),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3283⟩,⟨⟨Z887,Z4546,Z887,Z887⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5447,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2682,Z7015,Z2682,Z2682⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4934,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u44 (R u10 Z2130 10) 44),(R Z5776 u36 36),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u121 Z2941 121),(R Z7530 u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u10 Z472 10),Z4160,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u27 Z1403 27),Z5081,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2379 u102 102),(R (R Z6482 u24 24) u88 88),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3183,Z7699,Z3183,Z3183⟩⟩,⟨⟨(R u80 Z711 80),Z4378,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1544,Z5181,Z1544,Z1544⟩,⟨Z2563,Z6895,Z2563,Z2563⟩,(R u120 Z3305 120)⟩,⟨⟨Z926,Z4592,Z926,Z926⟩,⟨(R (R Z1865 u98 98) u108 108),Z5492,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u37 Z2716 37),(R (R Z7107 u24 24) u88 88),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3579⟩⟩,⟨⟨⟨Z191,Z3886,Z191,Z191⟩,⟨(R Z1199 u88 88),Z4984,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2217 u108 108),Z5954,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2975 121),(R Z7608 u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4210,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1467,Z5107,Z1467,Z1467⟩,⟨Z2416,Z6570,Z2416,Z2416⟩,⟨Z3204,Z7770,Z3204,Z3204⟩⟩,⟨⟨(R u80 Z757 80),Z4444,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u27 Z1566 27),Z5255,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2594,Z6948,Z2594,Z2594⟩,Z3352⟩,⟨⟨(R u91 Z977 91),Z4650,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1901 101),(R Z5588 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2783 120),Z7159,(R u120 Z2783 120),(R u120 Z2783 120)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3651,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z989,Z4666,Z989,Z989⟩,⟨(R u37 Z1960 37),Z5599,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2797,(R (R (R Z7320 u24 24) u85 85) u88 88),Z2797,Z2797⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3927,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4992 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2226 44),Z5996,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2980 121),(R (R Z7638 u24 24) u88 88),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4220,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1483,Z5115,Z1483,Z1483⟩,⟨Z2427,Z6600,Z2427,Z2427⟩,⟨Z3209,Z7786,Z3209,Z3209⟩⟩,⟨⟨Z770,Z4460,Z770,Z770⟩,⟨(R u91 Z1584 91),Z5296,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2621,(R (R Z6961 u85 85) u98 98),Z2621,Z2621⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1037 u88 88),Z4724,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u101 Z2000 101),(R Z5670 u36 36),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u120 Z2886 120),(R Z7356 u98 98),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R Z322 u8 8),Z4086,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u27 Z1363 27),Z5029,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2311 101),(R (R Z6246 u24 24) u88 88),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3100,(R (R Z7657 u24 24) u88 88),Z3100,Z3100⟩⟩,⟨⟨Z654,Z4280,Z654,Z654⟩,⟨Z1510,Z5136,Z1510,Z1510⟩,⟨Z2449,(R (R Z6767 u24 24) u88 88),Z2449,Z2449⟩,Z3263⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R Z4514 u36 36),(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R (R Z1632 u16 16) u24 24),(R Z5379 u36 36),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨Z2656,(R Z6995 u98 98),Z2656,Z2656⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3816,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1103,Z4916,Z1103,Z1103⟩,⟨(R u57 Z2076 57),Z5737,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2923 57),(R (R Z7506 u24 24) u88 88),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z406,Z4136,Z406,Z406⟩,⟨(R u91 Z1391 91),Z5065,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2354 u38 38),(R (R Z6458 u24 24) u88 88),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3155,(R (R Z7681 u24 24) u88 88),Z3155,Z3155⟩⟩,⟨⟨(R u10 Z688 10),Z4336,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1532,Z5165,Z1532,Z1532⟩,⟨(R u121 Z2529 121),(R Z6839 u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3293⟩,⟨⟨Z901,(R Z4560 u36 36),Z901,Z901⟩,⟨Z1765,Z5462,Z1765,Z1765⟩,⟨Z2688,Z7033,Z2688,Z2688⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1160,Z4949,Z1160,Z1160⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R Z5788 u36 36),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨Z2946,(R (R (R Z7570 u24 24) u85 85) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u10 Z483 10),Z4170,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u91 Z1424 91),Z5089,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2389,(R (R Z6491 u24 24) u88 88),Z2389,Z2389⟩,⟨Z3193,(R Z7739 u98 98),Z3193,Z3193⟩⟩,⟨⟨Z724,Z4400,Z724,Z724⟩,⟨Z1549,Z5192,Z1549,Z1549⟩,⟨Z2574,Z6900,Z2574,Z2574⟩,Z3317⟩,⟨⟨Z933,Z4604,Z933,Z933⟩,⟨(R u37 Z1878 37),Z5525,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u101 Z2740 101),(R (R Z7113 u24 24) u88 88),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3689,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1009,Z4676,Z1009,Z1009⟩,⟨(R u37 Z1970 37),(R Z5610 u36 36),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2827 u56 56),(R (R Z7335 u24 24) u88 88),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z247,Z4051,Z247,Z247⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4997,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2233 44),(R (R Z6056 u24 24) u88 88),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z7643 u24 24) u88 88) u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z618,Z4230,Z618,Z618⟩,⟨(R Z1498 u85 85),Z5120,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2432,Z6713,Z2432,Z2432⟩,⟨Z3233,Z7807,Z3233,Z3233⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4470,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u91 Z1591 91),(R Z5317 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2630,(R (R Z6974 u24 24) u88 88),Z2630,Z2630⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3780,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1043,Z4732,Z1043,Z1043⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5690,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u120 Z2891 120),Z7372,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u72 Z334 72),Z4096,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1378 91),Z5037,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2320 101),Z6262,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3105,(R (R Z7663 u24 24) u88 88),Z3105,Z3105⟩⟩,⟨⟨Z665,Z4292,Z665,Z665⟩,⟨Z1514,Z5141,Z1514,Z1514⟩,⟨(R u80 Z2465 80),(R (R (R Z6806 u24 24) u85 85) u88 88),(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3268⟩,⟨⟨Z830,Z4526,Z830,Z830⟩,⟨(R Z1654 u88 88),(R Z5421 u36 36),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2673 u36 36) u56 56),Z7001,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3823,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1114,Z4923,Z1114,Z1114⟩,⟨(R u121 Z2102 121),(R Z5765 u36 36),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2933 121),(R (R Z7510 u24 24) u88 88),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4142,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1396 27),Z5070,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2362,(R (R Z6470 u24 24) u88 88),Z2362,Z2362⟩,⟨Z3172,(R (R Z7685 u24 24) u88 88),Z3172,Z3172⟩⟩,⟨⟨(R Z695 u16 16),Z4348,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1537,Z5172,Z1537,Z1537⟩,⟨Z2548,Z6885,Z2548,Z2548⟩,(R u120 Z3298 120)⟩,⟨⟨Z911,(R Z4572 u36 36),Z911,Z911⟩,⟨Z1811,(R Z5468 u36 36),Z1811,Z1811⟩,⟨Z2693,(R (R Z7083 u24 24) u88 88),Z2693,Z2693⟩,Z3568⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3874,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1168,Z4967,Z1168,Z1168⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z5820,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u57 Z2951 57),(R (R (R Z7575 u24 24) u85 85) u88 88),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4182,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1428 91),Z5093,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2403,(R Z6534 u98 98),Z2403,Z2403⟩,⟨Z3197,(R Z7747 u98 98),Z3197,Z3197⟩⟩,⟨⟨(R Z747 u16 16),Z4416,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1553,Z5239,Z1553,Z1553⟩,⟨Z2585,Z6923,Z2585,Z2585⟩,Z3323⟩,⟨⟨(R u27 Z941 27),Z4620,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5548 u36 36),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2771,(R (R Z7117 u24 24) u88 88),Z2771,Z2771⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1014 u24 24),Z4688,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u37 Z1974 37),Z5644,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 Z2834 120),(R (R Z7340 u24 24) u88 88),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4060,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1344,(R Z5013 u36 36),Z1344,Z1344⟩,⟨(R u44 Z2242 44),Z6068,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7648 u24 24) u88 88) u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z630,Z4248,Z630,Z630⟩,⟨Z1502,Z5125,Z1502,Z1502⟩,⟨(R u44 Z2436 44),Z6726,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3245,Z7836,Z3245,Z3245⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4480,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u91 Z1598 91),Z5347,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2641,(R (R Z6979 u24 24) u88 88),Z2641,Z2641⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3787,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1063,Z4907,Z1063,Z1063⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z5710 u36 36),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u120 Z2902 120),Z7384,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4112,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u91 Z1382 91),Z5044,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2333,Z6370,Z2333,Z2333⟩,⟨(R u121 Z3132 121),(R (R Z7673 u24 24) u88 88),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z670,Z4312,Z670,Z670⟩,⟨Z1518,(R Z5154 u36 36),Z1518,Z1518⟩,⟨(R u80 Z2477 80),(R (R Z6821 u24 24) u88 88),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3276⟩,⟨⟨(R u65 Z866 65),Z4536,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5440,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u120 Z2678 120),Z7008,(R u120 Z2678 120),(R u120 Z2678 120)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3833,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1140,Z4930,Z1140,Z1140⟩,⟨Z2117,(R Z5772 u36 36),Z2117,Z2117⟩,⟨(R u121 Z2938 121),(R Z7522 u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u10 Z466 10),(R Z4152 u36 36),(R u10 Z466 10),(R u10 Z466 10)⟩,⟨(R u27 Z1400 27),Z5076,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2374,(R (R Z6477 u24 24) u88 88),Z2374,Z2374⟩,⟨Z3179,(R Z7691 u98 98),Z3179,Z3179⟩⟩,⟨⟨Z705,Z4368,Z705,Z705⟩,⟨Z1541,Z5177,Z1541,Z1541⟩,⟨Z2558,Z6890,Z2558,Z2558⟩,Z3302⟩,⟨⟨Z920,(R Z4584 u36 36),Z920,Z920⟩,⟨Z1817,Z5478,Z1817,Z1817⟩,⟨(R u37 Z2706 37),(R Z7096 u85 85),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3575⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3880,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4979,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2209,Z5852,Z2209,Z2209⟩,⟨(R u57 Z2955 57),(R (R Z7594 u85 85) u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4192,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1447,Z5102,Z1447,Z1447⟩,⟨Z2409,(R Z6556 u98 98),Z2409,Z2409⟩,⟨Z3201,(R Z7758 u98 98),Z3201,Z3201⟩⟩,⟨⟨(R u80 Z753 80),(R Z4432 u36 36),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u27 Z1560 27),Z5244,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2591 u98 98),Z6928,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3339⟩,⟨⟨(R u91 Z967 91),Z4640,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1897 101),Z5572,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2778 u38 38),Z7144,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3745,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1029,Z4702,Z1029,Z1029⟩,⟨(R u101 Z1996 101),Z5656,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 Z2840 120),Z7344,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R Z298 u102 102),Z4074,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1355,Z5021,Z1355,Z1355⟩,⟨(R u37 Z2291 37),Z6134,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3052,(R (R Z7652 u24 24) u88 88),Z3052,Z3052⟩⟩,⟨⟨Z643,Z4264,Z643,Z643⟩,⟨Z1506,Z5129,Z1506,Z1506⟩,⟨(R u44 Z2441 44),(R (R Z6736 u24 24) u88 88),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3257⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4504,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R Z1628 u24 24),Z5360,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2646,Z6983,Z2646,Z2646⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3810,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1095,Z4912,Z1095,Z1095⟩,⟨(R u120 (R u72 Z2056 72) 120),Z5723,(R u120 (R u72 Z2056 72) 120),(R u120 (R u72 Z2056 72) 120)⟩,⟨(R u120 (R Z2910 u88 88) 120),(R (R Z7491 u85 85) u98 98),(R u120 (R Z2910 u88 88) 120),(R u120 (R Z2910 u88 88) 120)⟩⟩,⟨⟨(R u72 Z392 72),Z4122,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u91 Z1387 91),Z5054,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2348,(R (R (R Z6453 u24 24) u88 88) u98 98),Z2348,Z2348⟩,⟨(R u121 Z3142 121),(R (R Z7677 u24 24) u88 88),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u10 Z678 10),Z4324,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1528,Z5158,Z1528,Z1528⟩,⟨(R u57 Z2497 57),(R (R Z6826 u24 24) u88 88),(R u57 Z2497 57),(R u57 Z2497 57)⟩,(R Z3285 u56 56)⟩,⟨⟨Z894,Z4548,Z894,Z894⟩,⟨(R (R Z1733 u36 36) u38 38),Z5452,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u120 Z2684 120),Z7022,(R u120 Z2684 120),(R u120 Z2684 120)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3858,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4935,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u44 (R u10 Z2132 10) 44),(R Z5778 u36 36),(R u44 (R u10 Z2132 10) 44),(R u44 (R u10 Z2132 10) 44)⟩,⟨(R u121 Z2942 121),Z7540,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u10 Z473 10),Z4162,(R u10 Z473 10),(R u10 Z473 10)⟩,⟨(R u27 Z1404 27),Z5082,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2380 u102 102),(R (R Z6484 u24 24) u88 88),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3186,Z7701,Z3186,Z3186⟩⟩,⟨⟨(R u80 Z712 80),Z4380,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1545,Z5184,Z1545,Z1545⟩,⟨Z2564,Z6896,Z2564,Z2564⟩,(R u120 Z3307 120)⟩,⟨⟨Z929,Z4594,Z929,Z929⟩,⟨(R (R Z1866 u98 98) u108 108),Z5506,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u101 Z2729 101),(R (R (R Z7108 u24 24) u88 88) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3589⟩⟩,⟨⟨⟨Z194,Z3888,Z194,Z194⟩,⟨Z1254,Z4985,Z1254,Z1254⟩,⟨(R Z2219 u108 108),(R (R Z5981 u24 24) u88 88),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2976 121),(R (R (R Z7633 u24 24) u88 88) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4212,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1469,Z5108,Z1469,Z1469⟩,⟨Z2418,Z6572,Z2418,Z2418⟩,⟨Z3205,Z7771,Z3205,Z3205⟩⟩,⟨⟨(R u80 Z758 80),Z4446,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u27 Z1570 27),(R Z5276 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2600,(R Z6949 u98 98),Z2600,Z2600⟩,Z3353⟩,⟨⟨(R u91 Z979 91),Z4652,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1902 101),Z5589,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2788,Z7162,Z2788,Z2788⟩,Z3642⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27281 ok27281)
