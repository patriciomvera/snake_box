import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s35583 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 57349) (lf 57349)) (node (lf 15637881001) (lf 1135030261869674524) (lf 15637881001) (lf 15637881001)) (node (lf 14966989007) (lf 1112510068198965328) (lf 14966989007) (lf 14966989007)) (node (lf 110620845065368920025317422) (lf 7674737332057157451802) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7379454317793297612932) (lf 3424627) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4094074917) (lf 1117002670831239220) (lf 4094074917) (lf 4094074917)) (node (lf 6107586587) (lf 891787497708011528) (lf 6107586587) (lf 6107586587)) (node (lf 974935) (lf 1071984262045827114) (lf 974935) (lf 974935))) (node (node (lf 1269787) (lf 138553498501131) (lf 1269787) (lf 1269787)) (node (lf 35738221977629) (lf 76974941167624) (lf 35738221977629) (lf 35738221977629)) (node (lf 141302345474257) (lf 990882087370981412) (lf 141302345474257) (lf 141302345474257)) (lf 139104664527037)) (node (node (lf 158333969612828) (lf 116561655562324) (lf 158333969612828) (lf 158333969612828)) (node (lf 125358554316932) (lf 129751768293484) (lf 125358554316932) (lf 125358554316932)) (node (lf 57731273498665) (lf 7674584203072756809742) (lf 57731273498665) (lf 57731273498665)) (lf 3227913))) (node (node (node (lf 1138823) (lf 3260753) (lf 1138823) (lf 1138823)) (node (lf 12684992677) (lf 123158725460008) (lf 12684992677) (lf 12684992677)) (node (lf 15101206735) (lf 1071986461069115443) (lf 15101206735) (lf 15101206735)) (node (lf 70926084202605) (lf 8707863086577828479002) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 11745222791) (lf 3441023) (lf 11745222791) (lf 11745222791)) (node (lf 1564851) (lf 1026943873228505152) (lf 1564851) (lf 1564851)) (node (lf 1567303803656110108) (lf 8191246156226359771144) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 9445854497302812360888) (lf 8560226107782356140102) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8043492070650799079562) (lf 85772108431388) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139101174472885) (lf 1112503466297262088) (lf 139101174472885) (lf 139101174472885)) (node (lf 1876069) (lf 936852085981970492) (lf 1876069) (lf 1876069)) (lf 141304358985951)) (node (node (lf 55528894308389) (lf 136354475475064) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638012103) (lf 1112492471583473678) (lf 15638012103) (lf 15638012103)) (node (lf 128108608430249) (lf 7674692289463813898254) (lf 128108608430249) (lf 128108608430249)) (lf 3277079))) (node (node (node (lf 1351813) (lf 3342685) (lf 1351813) (lf 1351813)) (node (lf 11142112669538808283150) (lf 6862999537914772619308) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 958549) (lf 6051171642093026263048) (lf 958549) (lf 958549)) (node (lf 2007267) (lf 8117459195324550135844) (lf 2007267) (lf 2007267))) (node (node (lf 221203) (lf 864776899690758172) (lf 221203) (lf 221203)) (node (lf 12953526453) (lf 136354475868280) (lf 12953526453) (lf 12953526453)) (node (lf 8265136760400524181660) (lf 8781650052977196253192) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 17114816699) (lf 8560289163674697580624) (lf 17114816699) (lf 17114816699))) (node (node (lf 121506572230797) (lf 810742501127651372) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575611) (lf 135800021942298) (lf 12953575611) (lf 12953575611)) (node (lf 130307497681061) (lf 1044949472155336784) (lf 130307497681061) (lf 130307497681061)) (lf 70927023808625)) (node (node (lf 8412526040113556504708) (lf 6862945485923151052828) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1695949) (lf 1071934784022142990) (lf 1695949) (lf 1695949)) (node (lf 15906726115) (lf 8707800029585975410702) (lf 15906726115) (lf 15906726115)) (lf 3195173))) (node (node (node (lf 13355835527) (lf 3178861) (lf 13355835527) (lf 13355835527)) (node (lf 1417385) (lf 1144037462198173740) (lf 1417385) (lf 1417385)) (node (lf 1108007568553853078) (lf 8117261021547782684680) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389566517) (lf 9445795905419894161444) (lf 8389566517) (lf 8389566517))) (node (node (lf 10256777031044682629126) (lf 1116994971498381370) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 855787295844221082) (lf 126458870497382) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202833862875) (lf 1152999579328708622) (lf 140202833862875) (lf 140202833862875)) (node (lf 114852675792889672658419804) (lf 9445804943405474496604) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 52228882915343) (lf 109963243618356) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953559225) (lf 114358605504592) (lf 12953559225) (lf 12953559225)) (node (lf 61029808365639) (lf 1071986463082397804) (lf 61029808365639) (lf 61029808365639)) (lf 1157564759124410592)) (node (node (lf 57727112224777) (lf 8412526031313100505116) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679501) (lf 114361222430762) (lf 1679501) (lf 1679501)) (node (lf 139104127639725) (lf 7305649328194964455450) (lf 139104127639725) (lf 139104127639725)) (lf 3375413)))) (node (node (node (node (lf 155655) (lf 3260743) (lf 155655) (lf 155655)) (node (lf 58827026571307) (lf 1008900885134540830) (lf 58827026571307) (lf 58827026571307)) (node (lf 13893165199) (lf 1071971067906097203) (lf 13893165199) (lf 13893165199)) (node (lf 140203773485287) (lf 8781541976481743814682) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 352267) (lf 3375481) (lf 352267) (lf 352267)) (node (lf 846777897163571364) (lf 1117015864970772532) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14832853203) (lf 1062924286098227208) (lf 14832853203) (lf 14832853203)) (node (lf 2023639) (lf 8560181066288524214332) (lf 2023639) (lf 2023639))) (node (node (lf 50031738707987) (lf 138547794247792) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661785629) (lf 639585917299965960) (lf 33538661785629) (lf 33538661785629)) (node (lf 1153045214564942032) (lf 1071946880663797796) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 9445872513900345131196)) (node (node (lf 1335331) (lf 126457260212326) (lf 1335331) (lf 1335331)) (node (lf 12027736546106338197510) (lf 130851279921262) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528037642341) (lf 8707601871202370748430) (lf 66528037642341) (lf 66528037642341)) (lf 3162383))) (node (node (node (lf 1335435) (lf 3539287) (lf 1335435) (lf 1335435)) (node (lf 15906349229) (lf 1117002670025932840) (lf 15906349229) (lf 15906349229)) (node (lf 1728595) (lf 738667313829806088) (lf 1728595) (lf 1728595)) (node (lf 70926084202577) (lf 8781695098869074690074) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 9597722761) (lf 86871620280350) (lf 9597722761) (lf 9597722761)) (node (lf 1564823) (lf 1144037463540351040) (lf 1564823) (lf 1564823)) (node (lf 139103322218715) (lf 9445624753240890982408) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056315) (lf 8707854103567829532742) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 774706007527227422) (lf 1286173) (lf 1286173)) (node (lf 139100905906333) (lf 999897532694511624) (lf 139100905906333) (lf 139100905906333)) (node (lf 64328745951333) (lf 1062952875548573756) (lf 64328745951333) (lf 64328745951333)) (lf 140204578824415)) (node (node (lf 88255274378863047984037892) (lf 125354527031396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595147913) (lf 1112503466699915278) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117020816129425576) (lf 8707709957593427836942) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3277083))) (node (node (node (lf 2617319431) (lf 3277151) (lf 2617319431) (lf 2617319431)) (node (lf 16040452263) (lf 9297969755648862617644) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 7674485120582419595272) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 9445624768634053771300) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 123155771842588) (lf 10403111059) (lf 10403111059)) (node (lf 12953526425) (lf 125357748256868) (lf 12953526425) (lf 12953526425)) (node (lf 9298167940976408625308) (lf 9445795890026731372552) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2072701) (lf 9445777915210640457808) (lf 2072701) (lf 2072701))) (node (node (lf 120956816408716) (lf 123156846280748) (lf 120956816408716) (lf 120956816408716)) (node (lf 12819325087) (lf 135800693030948) (lf 12819325087) (lf 12819325087)) (node (lf 130307766132901) (lf 999920072951316572) (lf 130307766132901) (lf 130307766132901)) (lf 70926889590849)) (node (node (lf 3154436131) (lf 7084324429206577840156) (lf 3154436131) (lf 3154436131)) (node (lf 1794255) (lf 846775146571595802) (lf 1794255) (lf 1794255)) (node (lf 1126030764565946594) (lf 8560280120191559106574) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3326245))) (node (node (node (lf 1122313) (lf 3309933) (lf 1122313) (lf 1122313)) (node (lf 434227) (lf 123156980170798) (lf 434227) (lf 434227)) (node (lf 189124053745748) (lf 8781343808202534502408) (lf 189124053745748) (lf 189124053745748)) (node (lf 16712114405) (lf 990900775847247914) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429659287) (lf 1135012668542779456) (lf 14429659287) (lf 14429659287)) (node (lf 1126004372998078618) (lf 1135043460572610680) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025097375) (lf 891797398010511386) (lf 123710025097375) (lf 123710025097375)) (lf 141304224768221)) (node (node (lf 122606218076303) (lf 98966247964724) (lf 122606218076303) (lf 122606218076303)) (node (lf 581699) (lf 120955675271260) (lf 581699) (lf 581699)) (node (lf 131407277777063) (lf 693632410759413774) (lf 131407277777063) (lf 131407277777063)) (lf 1157563659344150720)) (node (node (lf 10920940896786378440712) (lf 1008908581581832220) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1695823) (lf 936852081955274803) (lf 1695823) (lf 1695823)) (node (lf 1135037413930598572) (lf 8707601877799440515098) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3359031)))) (node (node (node (node (lf 286739) (lf 3195211) (lf 286739) (lf 286739)) (node (lf 90068884532267570048622602) (lf 1008911880250982430) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1712209) (lf 1062970470351863900) (lf 1712209) (lf 1712209)) (node (lf 140203773255855) (lf 8707800036183045177370) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 11611119757) (lf 3187075) (lf 11611119757) (lf 11611119757)) (node (lf 1098981675319574692) (lf 1008911882130030650) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16846151899) (lf 8117414143935113560072) (lf 16846151899) (lf 16846151899)) (node (lf 8658034793) (lf 8560226102284798001212) (lf 8658034793) (lf 8658034793))) (node (node (lf 85232590957988797898440714) (lf 783712107270357020) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 95509714830349899516968988) (lf 806229004821676040) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 106993846205060452603936802) (lf 114358605185066) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 9445872510601273245884)) (node (node (lf 11208532131) (lf 139651399745662) (lf 11208532131) (lf 11208532131)) (node (lf 127007083520135) (lf 1112473779885522958) (lf 127007083520135) (lf 127007083520135)) (node (lf 13282196226605860044900) (lf 936826793187688462) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3293455))) (node (node (node (lf 73733) (lf 3440987) (lf 73733) (lf 73733)) (node (lf 130303739076749) (lf 1117015864165466152) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698602707) (lf 936825697434468360) (lf 14698602707) (lf 14698602707)) (node (lf 70926084153425) (lf 936838887815594020) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1712271) (lf 15033630731) (lf 1712271) (lf 1712271)) (node (lf 9076653869361316282518) (lf 9298276011418640646208) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103322218709) (lf 8707800026287440527368) (lf 139103322218709) (lf 139103322218709)) (node (lf 8523833435) (lf 8781695123058330501190) (lf 8523833435) (lf 8523833435))) (node (node (lf 4093878299) (lf 86871620059166) (lf 4093878299) (lf 4093878299)) (node (lf 9298010295745849426076) (lf 1071931485487259656) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13134604257418583777378) (lf 990900779068653638) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 9445881521099734106302)) (node (node (lf 125905692565667) (lf 138548666663024) (lf 125905692565667) (lf 125905692565667)) (node (lf 1044949476249747592) (lf 999897533097164814) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1117020815994978472) (lf 8117459183229922230286) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3440927))) (node (node (node (lf 4764852231) (lf 3195235) (lf 4764852231) (lf 4764852231)) (node (lf 131403384938639) (lf 1008911881190506540) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839052823) (lf 8707502788712033533960) (lf 5839052823) (lf 5839052823)) (node (lf 1859795) (lf 8707800041680603316260) (lf 1859795) (lf 1859795))) (node (node (lf 5704491027) (lf 837756401438113822) (lf 5704491027) (lf 5704491027)) (node (lf 16711622809) (lf 136352864600176) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451359) (lf 846754804666957838) (lf 69825364451359) (lf 69825364451359)) (node (lf 70926889558125) (lf 8560289170271767347292) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1302559) (lf 1135001674298916908) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 103366106644540) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 1153042460282191964) (lf 15906676901) (lf 15906676901)) (lf 14167680482238421401664)) (node (node (lf 15503515811) (lf 9297933718055750565916) (lf 15503515811) (lf 15503515811)) (node (lf 1794187) (lf 990890334647713818) (lf 1794187) (lf 1794187)) (node (lf 62129722662957) (lf 8707863079980758712334) (lf 62129722662957) (lf 62129722662957)) (lf 3195179))) (node (node (node (lf 1188972292462395396) (lf 3342703) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1482931) (lf 1008908583192444980) (lf 1482931) (lf 1482931)) (node (lf 1794139) (lf 7305649318299359805448) (lf 1794139) (lf 1794139)) (node (lf 16980549845) (lf 990906273405468714) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429708439) (lf 13422690371) (lf 14429708439) (lf 14429708439)) (node (lf 35738222026781) (lf 9150621013826612281444) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202699579551) (lf 1044919785341386778) (lf 140202699579551) (lf 140202699579551)) (lf 139105067049149)) (node (node (lf 855771350710796430) (lf 109963646271546) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15369674953) (lf 122055186899038) (lf 15369674953) (lf 15369674953)) (node (lf 9076870068535266394310) (lf 8117261024846317568014) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3260675)) (node (node (lf 15637749927) (lf 8412580074508629049372) (lf 15637749927) (lf 15637749927)) (node (lf 5436465167) (lf 999902483382517820) (lf 5436465167) (lf 5436465167)) (node (lf 1135037413527748780) (lf 1044919782924959770) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3391803)))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 1106053) (lf 1106053)) (node (lf 33538124898341) (lf 1116979577060458526) (lf 33538124898341) (lf 33538124898341)) (node (lf 184725470322766) (lf 1112518865231642718) (lf 184725470322766) (lf 184725470322766)) (node (lf 1144045712696787118) (lf 8560280126788628873242) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 9961593097067773902854) (lf 3416479) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1564857) (lf 1135030263882940474) (lf 1564857) (lf 1564857)) (node (lf 9224371956933029675162) (lf 8781496930589865377800) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283625) (lf 8781641074365243818044) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 102814874558611) (lf 954848893110747164) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916399599773) (lf 846751500763291656) (lf 103916399599773) (lf 103916399599773)) (node (lf 15772475619) (lf 129751768203306) (lf 15772475619) (lf 15772475619)) (lf 69826438225983)) (node (node (lf 29139809902627) (lf 117657945636950) (lf 29139809902627) (lf 29139809902627)) (node (lf 1035941177416278150) (lf 1112479277443743758) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136904835916005) (lf 1062927584633110542) (lf 136904835916005) (lf 136904835916005)) (lf 3227925))) (node (node (node (lf 11074084997) (lf 3195229) (lf 11074084997) (lf 11074084997)) (node (lf 25841409253391) (lf 9150611973642008690728) (lf 25841409253391) (lf 25841409253391)) (node (lf 1744981) (lf 1062926487001071624) (lf 1744981) (lf 1744981)) (node (lf 1007715) (lf 7674692301558441803812) (lf 1007715) (lf 1007715))) (node (node (lf 1712265) (lf 10201464843) (lf 1712265) (lf 1712265)) (node (lf 8120639541) (lf 1117010368754810966) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218653) (lf 8707854069482969071624) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599003) (lf 8560280156475442823248) (lf 16980599003) (lf 16980599003))) (node (node (lf 761885) (lf 1026913084218572840) (lf 761885) (lf 761885)) (node (lf 8523358271) (lf 135799216635918) (lf 8523358271) (lf 8523358271)) (node (lf 130307766132963) (lf 1071965572361470022) (lf 130307766132963) (lf 130307766132963)) (lf 2105473)) (node (node (lf 6641602578041397330052) (lf 6862900449926877265948) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 745539) (lf 1062927584633184270) (lf 745539) (lf 745539)) (node (lf 7315742763) (lf 8781541969884674048014) (lf 7315742763) (lf 7315742763)) (lf 3277089))) (node (node (node (lf 11208302727) (lf 3424613) (lf 11208302727) (lf 11208302727)) (node (lf 1433773) (lf 1026943871886327852) (lf 1433773) (lf 1433773)) (node (lf 122609976533143) (lf 693629112224530440) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007157) (lf 8781641061171104284708) (lf 2007157) (lf 2007157))) (node (node (lf 1243039680132431876) (lf 94567329038380) (lf 1243039680132431876) (lf 1243039680132431876)) (node (lf 94905178124558541550665770) (lf 1117015867118256212) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12913148743045081579550) (lf 999877191997833230) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 70926889361469) (lf 8781695135152958406748) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 6375596059) (lf 123156980498478) (lf 6375596059) (lf 6375596059)) (node (lf 8657575993) (lf 108861047365702) (lf 8657575993) (lf 8657575993)) (node (lf 61029942616163) (lf 1153043559793819742) (lf 61029942616163) (lf 61029942616163)) (lf 141304359002305)) (node (node (lf 1384489) (lf 7084360458003596869660) (lf 1384489) (lf 1384489)) (node (lf 14832771277) (lf 1112497970618089508) (lf 14832771277) (lf 14832771277)) (node (lf 13429788193594314407980) (lf 9445777878926756741134) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3326251))) (node (node (node (lf 10268778629) (lf 3482023) (lf 10268778629) (lf 10268778629)) (node (lf 1482805) (lf 9298023803242437673012) (lf 1482805) (lf 1482805)) (node (lf 6241869851) (lf 8560027915313891016712) (lf 6241869851) (lf 6241869851)) (node (lf 16443416757) (lf 999920069864292394) (lf 16443416757) (lf 16443416757))) (node (node (lf 10268885128) (lf 15033303051) (lf 10268885128) (lf 10268885128)) (node (lf 68723570860085) (lf 1144050653250650224) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371950412022486253726) (lf 90169349062692) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304224653533)) (node (node (lf 999903581552427150) (lf 1116994972370796602) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 125358554317000) (lf 127552745037928) (lf 125358554317000) (lf 125358554317000)) (node (lf 9076870067985174806694) (lf 8781343811501069385742) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3547567)) (node (node (lf 101716168319113) (lf 1117002669220626460) (lf 101716168319113) (lf 101716168319113)) (node (lf 7449862223) (lf 1062958375723958342) (lf 7449862223) (lf 7449862223)) (node (lf 62129856897071) (lf 7674692296060883664922) (lf 62129856897071) (lf 62129856897071)) (lf 3350935))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 155653) (lf 155653)) (node (lf 15637749897) (lf 1144037461124431900) (lf 15637749897) (lf 15637749897)) (node (lf 16040730831) (lf 1044949474772582480) (lf 16040730831) (lf 16040730831)) (node (lf 110621361578709332567638062) (lf 8191246166121964421146) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1138699) (lf 3506547) (lf 1138699) (lf 1138699)) (node (lf 93091568025198314593337380) (lf 1008922876843819060) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8255135771) (lf 936823494652805128) (lf 8255135771) (lf 8255135771)) (node (lf 2040055) (lf 1153049056546455594) (lf 2040055) (lf 2040055))) (node (node (lf 32437539397651) (lf 138553498501187) (lf 32437539397651) (lf 32437539397651)) (node (lf 68723839311925) (lf 98415687041032) (lf 68723839311925) (lf 68723839311925)) (node (lf 1153045214564942032) (lf 999889286625738788) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 139104664395965)) (node (node (lf 158333969612828) (lf 117661167190102) (lf 158333969612828) (lf 158333969612828)) (node (lf 1630279) (lf 135805524869228) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 8117306060842591354894) (lf 66528037642343) (lf 66528037642343)) (lf 3260681))) (node (node (node (lf 1204359) (lf 3293521) (lf 1204359) (lf 1204359)) (node (lf 11611185293) (lf 1026930677478359080) (lf 11611185293) (lf 11611185293)) (node (lf 15101206733) (lf 1153057310131617900) (lf 15101206733) (lf 15101206733)) (node (lf 62129856946257) (lf 8781650062872800903194) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11745353871) (lf 3473791) (lf 11745353871) (lf 11745353871)) (node (lf 1466535) (lf 123158188130368) (lf 1466535) (lf 1466535)) (node (lf 1567320846287716380) (lf 8560181037701221892104) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1153058410315284664) (lf 9445669823322025230406) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8043618172539944263818) (lf 1116978479696379932) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 139101174472861) (lf 990866690986631176) (lf 139101174472861) (lf 139101174472861)) (node (lf 59930430972003) (lf 990895281510514748) (lf 59930430972003) (lf 59930430972003)) (lf 141304358887647)) (node (node (lf 55528894341157) (lf 138553498730620) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490512009) (lf 891790796242968590) (lf 13490512009) (lf 13490512009)) (node (lf 136904835899593) (lf 8117414147233648443406) (lf 136904835899593) (lf 136904835899593)) (lf 3162395))) (node (node (node (lf 1105927) (lf 3162463) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594852390) (lf 7084360466799689891884) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14832804051) (lf 639585916695986184) (lf 14832804051) (lf 14832804051)) (node (lf 2007251) (lf 8191246171619522560036) (lf 2007251) (lf 2007251))) (node (node (lf 679955) (lf 109961632899100) (lf 679955) (lf 679955)) (node (lf 12416622761) (lf 138553499123836) (lf 12416622761) (lf 12416622761)) (node (lf 9298167940976811344028) (lf 8707908112678497615880) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16846250171) (lf 8781650092559614853200) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719730843) (lf 837764098891923500) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953575583) (lf 90169349136420) (lf 12953575583) (lf 12953575583)) (node (lf 15369789605) (lf 1062963870664851536) (lf 15369789605) (lf 15369789605)) (lf 70927023808577)) (node (node (lf 8412526040113757855876) (lf 900812294920142876) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1794253) (lf 1071955127135223822) (lf 1794253) (lf 1794253)) (node (lf 16846266603) (lf 8781587005880947834894) (lf 16846266603) (lf 16846266603)) (lf 3227941))) (node (node (node (lf 13355901063) (lf 3195245) (lf 13355901063) (lf 13355901063)) (node (lf 1581229) (lf 1008911881324724270) (lf 1581229) (lf 1581229)) (node (lf 8120885333) (lf 8191047997842755108872) (lf 8120885333) (lf 8120885333)) (node (lf 7852564533) (lf 936852081955274794) (lf 7852564533) (lf 7852564533))) (node (node (lf 10268893331) (lf 1135009370007896122) (lf 10268893331) (lf 10268893331)) (node (lf 1126004373065261234) (lf 136354475212912) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140202833862871) (lf 738675010679635994) (lf 140202833862871) (lf 140202833862871)) (node (lf 114852675792889672658419772) (lf 8707908159957497610334) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86441664369572064459407374) (lf 963869286505037876) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17248559293) (lf 135803645821008) (lf 17248559293) (lf 17248559293)) (node (lf 131407277777123) (lf 1153051256375214188) (lf 131407277777123) (lf 131407277777123)) (lf 1157564759124410560)) (node (node (lf 57728185999369) (lf 810733702350274588) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906611405) (lf 135804450734122) (lf 15906611405) (lf 15906611405)) (node (lf 139104127590605) (lf 7674584209669826576410) (lf 139104127590605) (lf 139104127590605)) (lf 3391797)))) (node (node (node (node (lf 286727) (lf 3293511) (lf 286727) (lf 286727)) (node (lf 58827831877675) (lf 9297933719155262193694) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040845519) (lf 1112519963803762768) (lf 16040845519) (lf 16040845519)) (node (lf 131407411994799) (lf 8117504225823265783834) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1155211) (lf 3408249) (lf 1155211) (lf 1155211)) (node (lf 9002857885867424759972) (lf 1135030263480287284) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16846135515) (lf 1071931485487185928) (lf 16846135515) (lf 16846135515)) (node (lf 2039929) (lf 8781541995173441486908) (lf 2039929) (lf 2039929))) (node (node (lf 85231410240267290920763402) (lf 1135043454868357240) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 68723570810925) (lf 806222407751811080) (lf 68723570810925) (lf 68723570810925)) (node (lf 140752589668560) (lf 1153011673956614180) (lf 140752589668560) (lf 140752589668560)) (lf 9445872513900345000124)) (node (node (lf 2885984291) (lf 13423018096) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 135805659086958) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454227497) (lf 8781388847497343172622) (lf 62129454227497) (lf 62129454227497)) (lf 3211535))) (node (node (node (lf 1335443) (lf 3211609) (lf 1335443) (lf 1335443)) (node (lf 15906218125) (lf 1008922876038512680) (lf 15906218125) (lf 15906218125)) (node (lf 14430150867) (lf 76974941093896) (lf 14430150867) (lf 14430150867)) (node (lf 70926084186217) (lf 9445777885523826507802) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1171597) (lf 102264783069242) (lf 1171597) (lf 1171597)) (node (lf 2023615) (lf 1116998268758130752) (lf 2023615) (lf 2023615)) (node (lf 139103053766869) (lf 8117504215927661133832) (lf 139103053766869) (lf 139103053766869)) (node (lf 8523849851) (lf 8781641079862801956934) (lf 8523849851) (lf 8523849851))) (node (node (lf 237595) (lf 837756402310529054) (lf 237595) (lf 237595)) (node (lf 9298023808194401697964) (lf 1112516660436992008) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 59930430971941) (lf 1071960074803331132) (lf 59930430971941) (lf 59930430971941)) (lf 140204578824383)) (node (node (lf 88255274414891845003001860) (lf 1144039659879252068) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638077641) (lf 990869989521514510) (lf 15638077641) (lf 15638077641)) (node (lf 1049465172316979368) (lf 8781496933888400261134) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3293467))) (node (node (node (lf 4764803079) (lf 3318163) (lf 4764803079) (lf 4764803079)) (node (lf 12819226767) (lf 7084387488397454164012) (lf 12819226767) (lf 12819226767)) (node (lf 5839151175) (lf 8117206978352254140424) (lf 5839151175) (lf 5839151175)) (node (lf 2056419) (lf 8117504231320823922724) (lf 2056419) (lf 2056419))) (node (node (lf 14161207443) (lf 85771236016156) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 1117018065336205412) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 693632417336082446) (lf 1826911) (lf 1826911)) (node (lf 70926889607261) (lf 8781713142954398154832) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 120958896808090) (lf 1026915283241828396) (lf 120958896808090) (lf 120958896808090)) (node (lf 17114325179) (lf 9395658794) (lf 17114325179) (lf 17114325179)) (node (lf 16443580645) (lf 1044956069225103452) (lf 16443580645) (lf 16443580645)) (lf 70926889525313)) (node (node (lf 6912598055) (lf 900814493943431196) (lf 6912598055) (lf 6912598055)) (node (lf 1925327) (lf 936847139119169562) (lf 1925327) (lf 1925327)) (node (lf 1941613) (lf 8707854072781503954958) (lf 1941613) (lf 1941613)) (lf 3375401))) (node (node (node (lf 1188972292462395396) (lf 3342701) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 483379) (lf 1117015864568119342) (lf 483379) (lf 483379)) (node (lf 189124053745748) (lf 9445426594857286320136) (lf 189124053745748) (lf 189124053745748)) (node (lf 16712114389) (lf 999907975236206634) (lf 16712114389) (lf 16712114389))) (node (node (lf 10671546515) (lf 15034024075) (lf 10671546515) (lf 10671546515)) (node (lf 1548349) (lf 1144050659827368056) (lf 1548349) (lf 1548349)) (node (lf 140202833862815) (lf 936833394284298266) (lf 140202833862815) (lf 140202833862815)) (lf 141304224768189)) (node (node (lf 122608365592731) (lf 1116991673835913268) (lf 122608365592731) (lf 122608365592731)) (node (lf 680003) (lf 135804451127388) (lf 680003) (lf 680003)) (node (lf 128108608413863) (lf 6936669404126758780942) (lf 128108608413863) (lf 128108608413863)) (lf 3162371)) (node (node (lf 11342766245) (lf 9297996768450533867548) (lf 11342766245) (lf 11342766245)) (node (lf 5436465223) (lf 936852088599216188) (lf 5436465223) (lf 5436465223)) (node (lf 1067481769849749676) (lf 8781388854094412939290) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3408183)))) (node (node (node (node (lf 548883) (lf 3244363) (lf 548883) (lf 548883)) (node (lf 90068884532266470469812234) (lf 963880282023968798) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 184725470322766) (lf 1112519964609069148) (lf 184725470322766) (lf 184725470322766)) (node (lf 1144045712696983758) (lf 8781587012478017601562) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 7527046286980775231620) (lf 3219847) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 466983) (lf 9298023806540972556346) (lf 466983) (lf 466983)) (node (lf 14967070875) (lf 8191201120230085984264) (lf 14967070875) (lf 14967070875)) (node (lf 8658034745) (lf 8707800054874742849596) (lf 8658034745) (lf 8658034745))) (node (node (lf 85232590957989897410068490) (lf 810733705034629148) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115557187741) (lf 1112473779482869768) (lf 106115557187741) (lf 106115557187741)) (node (lf 15504023779) (lf 120955675050026) (lf 15504023779) (lf 15504023779)) (lf 2089087)) (node (node (lf 15235063971) (lf 123159530635348) (lf 15235063971) (lf 15235063971)) (node (lf 127008023044231) (lf 738668407637180430) (lf 127008023044231) (lf 127008023044231)) (node (lf 13282160193960349040680) (lf 990869989521440782) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3326223))) (node (node (node (lf 2483101701) (lf 3490139) (lf 2483101701) (lf 2483101701)) (node (lf 130304812884109) (lf 1144037461929738280) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430134419) (lf 990868892963012616) (lf 14430134419) (lf 14430134419)) (node (lf 13577380161132323209296) (lf 990882084149346340) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1155209) (lf 15033630859) (lf 1155209) (lf 1155209)) (node (lf 1515577) (lf 9372062987713613070400) (lf 1515577) (lf 1515577)) (node (lf 123709890928797) (lf 8781587002582412951560) (lf 123709890928797) (lf 123709890928797)) (node (lf 8255135803) (lf 9445777909713082318918) (lf 8255135803) (lf 8255135803))) (node (node (lf 6241361947) (lf 783718704340123688) (lf 6241361947) (lf 6241361947)) (node (lf 9298023808193998979228) (lf 78074721230862) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13134568226422340206628) (lf 999907978323411014) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 9445881521099733975230)) (node (node (lf 125906229436579) (lf 139648178307184) (lf 125906229436579) (lf 125906229436579)) (node (lf 745551) (lf 1044913185855266830) (lf 745551) (lf 745551)) (node (lf 1925227) (lf 8191246159524894654478) (lf 1925227) (lf 1925227)) (lf 3178785))) (node (node (node (lf 4764917767) (lf 3228003) (lf 4764917767) (lf 4764917767)) (node (lf 131404458745999) (lf 9298023798844391161900) (lf 131404458745999) (lf 131404458745999)) (node (lf 103367511432038389123694614) (lf 8781289765007005958152) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1859763) (lf 8781587017975575740452) (lf 1859763) (lf 1859763))) (node (node (lf 1243022086335774724) (lf 837756396606275614) (lf 1243022086335774724) (lf 1243022086335774724)) (node (lf 9150449853405299277976) (lf 138551887888496) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825364418639) (lf 891790800940744718) (lf 69825364418639) (lf 69825364418639)) (node (lf 70926889558109) (lf 8707863122861712195676) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 2080595991) (lf 810743600639279150) (lf 2080595991) (lf 2080595991)) (node (lf 8657575999) (lf 135802303643708) (lf 8657575999) (lf 8657575999)) (node (lf 16443547813) (lf 1044957168736731230) (lf 16443547813) (lf 16443547813)) (lf 14167680482238152966208)) (node (node (lf 15503581351) (lf 1008901984511967260) (lf 15503581351) (lf 15503581351)) (node (lf 1925259) (lf 1112510064575086618) (lf 1925259) (lf 1925259)) (node (lf 68727060930605) (lf 8781650056275731136526) (lf 68727060930605) (lf 68727060930605)) (lf 3244331))) (node (node (node (lf 145138219294724) (lf 3375473) (lf 145138219294724) (lf 145138219294724)) (node (lf 1532083) (lf 9297996781644673400884) (lf 1532083) (lf 1532083)) (node (lf 6376104027) (lf 7674584199774221926408) (lf 6376104027) (lf 6376104027)) (node (lf 16980549813) (lf 999913472794427434) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429642887) (lf 136352864755832) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311931) (lf 1117018059967430756) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918371161194702) (lf 1062934183850901530) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304224719085)) (node (node (lf 999886538786652302) (lf 954865385785163834) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 14295834757) (lf 135804585345118) (lf 14295834757) (lf 14295834757)) (node (lf 9076870068535266394278) (lf 8191048001141289992206) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3293443)) (node (node (lf 12416524453) (lf 9298023790048298139676) (lf 12416524453) (lf 12416524453)) (node (lf 6375989319) (lf 936857586157355078) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 1062934181702877210) (lf 1957999) (lf 1957999)) (lf 3522875)))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 1138821) (lf 1138821)) (node (lf 59926403964965) (lf 6641602578033813061672) (lf 59926403964965) (lf 59926403964965)) (node (lf 184725470322766) (lf 1112518865902731368) (lf 184725470322766) (lf 184725470322766)) (node (lf 1144045712428351662) (lf 8707854079378573721626) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 9961593105863866925062) (lf 3539325) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1515687) (lf 1144037463137697850) (lf 1515687) (lf 1515687)) (node (lf 1810525) (lf 9445579717244617195528) (lf 1810525) (lf 1810525)) (node (lf 141303956283577) (lf 8781695117560772362300) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 102815008776339) (lf 963856092365504540) (lf 102815008776339) (lf 102815008776339)) (node (lf 139100906021037) (lf 846775145363636232) (lf 139100906021037) (lf 139100906021037)) (node (lf 15504007331) (lf 130851279847466) (lf 15504007331) (lf 15504007331)) (lf 115457138711704186634747966)) (node (node (lf 55528894275619) (lf 125359359197284) (lf 55528894275619) (lf 55528894275619)) (node (lf 1035945575462789254) (lf 98415820488718) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 128108608659657) (lf 1071934784022069262) (lf 128108608659657) (lf 128108608659657)) (lf 3277077))) (node (node (node (lf 1122437) (lf 3244381) (lf 1122437) (lf 1122437)) (node (lf 34637770743823) (lf 1035920280788975656) (lf 34637770743823) (lf 34637770743823)) (node (lf 696403) (lf 1071933686255829000) (lf 696403) (lf 696403)) (node (lf 111830139851395718072385586) (lf 8707709969688055742500) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 114358739894408) (lf 10201686128) (lf 114358739894408) (lf 114358739894408)) (node (lf 4362543145) (lf 1135024767264325718) (lf 4362543145) (lf 4362543145)) (node (lf 121510330736797) (lf 8781641045777941495816) (lf 121510330736797) (lf 121510330736797)) (node (lf 16980598971) (lf 8707854109065387671632) (lf 16980598971) (lf 16980598971))) (node (node (lf 6241624093) (lf 92369178198056) (lf 6241624093) (lf 6241624093)) (node (lf 4228341807) (lf 84671790997530) (lf 4228341807) (lf 4228341807)) (node (lf 15638241507) (lf 1153030365654286406) (lf 15638241507) (lf 15638241507)) (lf 70927023841401)) (node (node (lf 8412526040113757855906) (lf 900806797361922076) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 876611) (lf 1062947927880466446) (lf 876611) (lf 876611)) (node (lf 7449960491) (lf 8117504219226196017166) (lf 7449960491) (lf 7449960491)) (lf 3293473))) (node (node (node (lf 13355786375) (lf 3457381) (lf 13355786375) (lf 13355786375)) (node (lf 1433769) (lf 123156845953068) (lf 1433769) (lf 1433769)) (node (lf 1108007568553951430) (lf 6936669400828223897608) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389599349) (lf 8707863092075386617892) (lf 8389599349) (lf 8389599349))) (node (node (lf 10182981059645553131524) (lf 1116987274916986924) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 94905178124558541550665754) (lf 123159664525398) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12913288357382577569822) (lf 1044913188271620110) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 68727329366109) (lf 9445777921807710224476) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 2080563215) (lf 95667713081390) (lf 2080563215) (lf 2080563215)) (node (lf 11806492703664705601592) (lf 135802974732358) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 57731273482311) (lf 1062977064804384872) (lf 57731273482311) (lf 57731273482311)) (lf 141304224751841)) (node (node (lf 57727112241161) (lf 900818891990007836) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906513101) (lf 936847139790258212) (lf 15906513101) (lf 15906513101)) (node (lf 13429788191944845590572) (lf 8781713106670514438158) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3359023))) (node (node (node (lf 13490004101) (lf 3539313) (lf 13490004101) (lf 13490004101)) (node (lf 33538930286629) (lf 963880283500363828) (lf 33538930286629) (lf 33538930286629)) (node (lf 6376087635) (lf 8707601867903835865096) (lf 6376087635) (lf 6376087635)) (node (lf 991351) (lf 1044956066809085994) (lf 991351) (lf 991351))) (node (node (lf 12349284502) (lf 15033524336) (lf 12349284502) (lf 12349284502)) (node (lf 33539064438813) (lf 1144052852273938544) (lf 33539064438813) (lf 33539064438813)) (node (lf 123710025212113) (lf 846766899294863396) (lf 123710025212113) (lf 123710025212113)) (lf 141304224653501)) (node (node (lf 4362330141) (lf 1135009370880311354) (lf 4362330141) (lf 4362330141)) (node (lf 116561924391044) (lf 135805256433768) (lf 116561924391044) (lf 116561924391044)) (node (lf 1908841) (lf 738668407033200654) (lf 1908841) (lf 1908841)) (lf 3383707)) (node (node (lf 128105521160357) (lf 1008923974744850460) (lf 128105521160357) (lf 128105521160357)) (node (lf 6375989263) (lf 1071965570347876403) (lf 6375989263) (lf 6375989263)) (node (lf 69826572574767) (lf 8560136011600552755226) (lf 69826572574767) (lf 69826572574767)) (lf 3375425))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 286725) (lf 286725)) (node (lf 8560118005452542083208) (lf 6862963501421172195358) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14966972615) (lf 1112516665268830288) (lf 14966972615) (lf 14966972615)) (node (lf 110621361578709332299202606) (lf 8560181047596826542106) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 122891) (lf 3539315) (lf 122891) (lf 122891)) (node (lf 103916265447589) (lf 1008923976355463220) (lf 103916265447589) (lf 103916265447589)) (node (lf 104576584825608357357961242) (lf 990866690986557448) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2089207) (lf 1153051255569743914) (lf 2089207) (lf 2089207))) (node (node (lf 32437673615379) (lf 126451354222603) (lf 32437673615379) (lf 32437673615379)) (node (lf 35738221912093) (lf 76974941724680) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709958095056) (lf 1044925282899525668) (lf 123709958095056) (lf 123709958095056)) (lf 139104127525053)) (node (node (lf 19327877150) (lf 15034024088) (lf 19327877150) (lf 19327877150)) (node (lf 12027736550504854511682) (lf 130851279847475) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129454243881) (lf 8191093037137563779086) (lf 62129454243881) (lf 62129454243881)) (lf 3293449))) (node (node (node (lf 1335431) (lf 3342673) (lf 1335431) (lf 1335431)) (node (lf 15906218149) (lf 1035937876733116456) (lf 15906218149) (lf 15906218149)) (node (lf 15101206729) (lf 639588122027474952) (lf 15101206729) (lf 15101206729)) (node (lf 70926084202601) (lf 9445732849527552720922) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 13892837519) (lf 3309953) (lf 13892837519) (lf 13892837519)) (node (lf 1466519) (lf 1117015865776078912) (lf 1466519) (lf 1466519)) (node (lf 1567320846287667228) (lf 8707754990291166740488) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 1121531563521933496) (lf 8191345269503022563398) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8043618171440365453450) (lf 1134992878205894684) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103915996946589) (lf 990890333439754248) (lf 103915996946589) (lf 103915996946589)) (node (lf 57731139264549) (lf 999902480765272124) (lf 57731139264549) (lf 57731139264549)) (lf 141304358887615)) (node (node (lf 88253503491431971867082756) (lf 139653010358398) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128107132035271) (lf 891790799531458574) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835899561) (lf 8191201123528620867598) (lf 136904835899561) (lf 136904835899561)) (lf 3195163))) (node (node (node (lf 1006706695) (lf 3211615) (lf 1006706695) (lf 1006706695)) (node (lf 11142328850567594819598) (lf 1008905284120641580) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443482325) (lf 6936615357632695353352) (lf 16443482325) (lf 16443482325)) (node (lf 2007219) (lf 8707755005684329529380) (lf 2007219) (lf 2007219))) (node (node (lf 1812127763) (lf 123155771523083) (lf 1812127763) (lf 1812127763)) (node (lf 12416622745) (lf 139653010751614) (lf 12416622745) (lf 12416622745)) (node (lf 9298167940976811278492) (lf 8781695088973470040072) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16846119099) (lf 8707908152260916215888) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730829) (lf 109962706747436) (lf 121508719730829) (lf 121508719730829)) (node (lf 17114341567) (lf 98417297686564) (lf 17114341567) (lf 17114341567)) (node (lf 134706081112293) (lf 1071971069919608912) (lf 134706081112293) (lf 134706081112293)) (lf 70927023743041)) (node (node (lf 1368103) (lf 6641602571436743295004) (lf 1368103) (lf 1368103)) (node (lf 1925325) (lf 1071934784626606094) (lf 1925325) (lf 1925325)) (node (lf 16040943843) (lf 9445669792535699652622) (lf 16040943843) (lf 16040943843)) (lf 3260709))) (node (node (node (lf 13356032135) (lf 3244397) (lf 13356032135) (lf 13356032135)) (node (lf 1581225) (lf 123158725509166) (lf 1581225) (lf 1581225)) (node (lf 189124053745748) (lf 8559982879317617229832) (lf 189124053745748) (lf 189124053745748)) (node (lf 7852433461) (lf 1044938474622779434) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671562903) (lf 105562445316160) (lf 10671562903) (lf 10671562903)) (node (lf 9224227824150620029082) (lf 138553498501232) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025162911) (lf 84671790923802) (lf 123710025162911) (lf 123710025162911)) (node (lf 114852675792889672658288700) (lf 8781713150650979549278) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 87421577519247) (lf 123157383151668) (lf 87421577519247) (lf 87421577519247)) (node (lf 17248559289) (lf 120955675050035) (lf 17248559289) (lf 17248559289)) (node (lf 128108608643271) (lf 1153052355886841966) (lf 128108608643271) (lf 128108608643271)) (lf 1157564759124213952)) (node (node (lf 10920724715757726105608) (lf 9297969746852769595420) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14832738445) (lf 122057803939882) (lf 14832738445) (lf 14832738445)) (node (lf 139104127590573) (lf 8117306067439661121562) (lf 139104127590573) (lf 139104127590573)) (lf 3473717)))) (node (node (node (node (lf 548871) (lf 3342663) (lf 548871) (lf 548871)) (node (lf 90067113590792198824411146) (lf 1008901984646184990) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972559) (lf 999920075568562268) (lf 14966972559) (lf 14966972559)) (node (lf 140203773485231) (lf 8191291202118238208026) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1171595) (lf 3424633) (lf 1171595) (lf 1171595)) (node (lf 1098981675520925874) (lf 1144037462735044660) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14832853147) (lf 7305757404690416893960) (lf 14832853147) (lf 14832853147)) (node (lf 8658034805) (lf 8117504244514963456060) (lf 8658034805) (lf 8658034805))) (node (node (lf 85232590831888008332066826) (lf 711654513232298012) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723570810909) (lf 639585921863368712) (lf 68723570810909) (lf 68723570810909)) (node (lf 140752589652176) (lf 103363488743466) (lf 140752589652176) (lf 140752589652176)) (lf 9445872513899808129212)) (node (node (lf 2886000675) (lf 136352864862328) (lf 2886000675) (lf 2886000675)) (node (lf 127008023060679) (lf 140749501988992) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500738601) (lf 846754799298101262) (lf 66527500738601) (lf 66527500738601)) (lf 3244303))) (node (node (node (lf 729663413244969092) (lf 3227993) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 103915460010125) (lf 1008923975550156840) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698586323) (lf 846753704886894600) (lf 14698586323) (lf 14698586323)) (node (lf 62129722695761) (lf 8781713113267584204826) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14026924173) (lf 13423018123) (lf 14026924173) (lf 14026924173)) (node (lf 1368215) (lf 1135012667536048192) (lf 1368215) (lf 1368215)) (node (lf 121510733455517) (lf 8191291192222633558024) (lf 121510733455517) (lf 121510733455517)) (node (lf 8389615707) (lf 9445723866517553774662) (lf 8389615707) (lf 8389615707))) (node (node (lf 4093878299) (lf 109961767223326) (lf 4093878299) (lf 4093878299)) (node (lf 9298023808194401697948) (lf 1062947927477813256) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 64328477483045) (lf 1153024868096147516) (lf 64328477483045) (lf 64328477483045)) (lf 140203773386943)) (node (node (lf 88255274414894044026257412) (lf 126454038659174) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14027399305) (lf 990890333842407438) (lf 14027399305) (lf 14027399305)) (node (lf 9150634525732254580904) (lf 9445579720543152078862) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3326235))) (node (node (node (lf 1543626759) (lf 3342687) (lf 1543626759) (lf 1543626759)) (node (lf 16040583343) (lf 1008908582655574060) (lf 16040583343) (lf 16040583343)) (node (lf 6376054855) (lf 8190993954647226564616) (lf 6376054855) (lf 6376054855)) (node (lf 2056403) (lf 8191291207615796346916) (lf 2056403) (lf 2056403))) (node (node (lf 14161240211) (lf 774706006654812190) (lf 14161240211) (lf 14161240211)) (node (lf 12416524441) (lf 126457259884646) (lf 12416524441) (lf 12416524441)) (node (lf 69825364451415) (lf 738668413609869326) (lf 69825364451415) (lf 69825364451415)) (node (lf 68727732019293) (lf 9445795929609149972560) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 990895282651873420) (lf 1035922482496585772) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114325167) (lf 12013633578) (lf 17114325167) (lf 17114325167)) (node (lf 15638241445) (lf 1062970467734618204) (lf 15638241445) (lf 15638241445)) (lf 70926621089857)) (node (node (lf 15503532199) (lf 1008900885000323100) (lf 15503532199) (lf 15503532199)) (node (lf 1695883) (lf 936833392875012122) (lf 1695883) (lf 1695883)) (node (lf 68727060930667) (lf 8781641049076476379150) (lf 68727060930667) (lf 68727060930667)) (lf 3408169))) (node (node (node (lf 145136138895364) (lf 3285391) (lf 145136138895364) (lf 145136138895364)) (node (lf 417827) (lf 1144037462332391470) (lf 417827) (lf 417827)) (node (lf 23086432342) (lf 738665108498317320) (lf 23086432342) (lf 23086432342)) (node (lf 16712114357) (lf 1044943972181000234) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429642899) (lf 15034024003) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026805) (lf 1144052858850623612) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202699612375) (lf 990876589812842522) (lf 140202699612375) (lf 140202699612375)) (lf 139105067180253)) (node (node (lf 122606218043535) (lf 1135006072345428020) (lf 122606218043535) (lf 122606218043535)) (node (lf 811075) (lf 122055186694195) (lf 811075) (lf 811075)) (node (lf 131407143526599) (lf 7305604285601620901902) (lf 131407143526599) (lf 131407143526599)) (lf 3195139)) (node (node (lf 128104447402149) (lf 900825489059872796) (lf 128104447402149) (lf 128104447402149)) (node (lf 6376005711) (lf 936852084572684348) (lf 6376005711) (lf 6376005711)) (node (lf 1135037413930401964) (lf 9445471640749164757018) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3424567)))) (node (node (node (node (lf 548899) (lf 3260747) (lf 548899) (lf 548899)) (node (lf 90068884532267569981440010) (lf 123155906428958) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 22549241934) (lf 1112516666208354398) (lf 22549241934) (lf 22549241934)) (node (lf 1144045712696983726) (lf 9445669799132769419290) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1171471) (lf 3375485) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123072213014) (lf 123158725607482) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14698569883) (lf 8560136001704948105224) (lf 14698569883) (lf 14698569883)) (node (lf 8121032761) (lf 8781587031169715273788) (lf 8121032761) (lf 8121032761))) (node (node (lf 87421711769747) (lf 837755302798901276) (lf 87421711769747) (lf 87421711769747)) (node (lf 139101174472891) (lf 1112479277041090568) (lf 139101174472891) (lf 139101174472891)) (node (lf 15772459235) (lf 122055186694186) (lf 15772459235) (lf 15772459235)) (lf 70927023726687)) (node (node (lf 1017911383462019235) (lf 116558434009172) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1035945575865450695) (lf 806234502782550030) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 13282196222757368004648) (lf 999877188910399502) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3178773))) (node (node (node (lf 303109) (lf 3539291) (lf 303109) (lf 303109)) (node (lf 1062952877763625100) (lf 8486529186987256873000) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14698569875) (lf 999876092217769992) (lf 14698569875) (lf 14698569875)) (node (lf 13577380161132188991568) (lf 1062939679261016100) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 14026907785) (lf 15033630787) (lf 14026907785) (lf 14026907785)) (node (lf 4362543157) (lf 9372081002112122585152) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218701) (lf 8191345235418162102280) (lf 139103322218701) (lf 139103322218701)) (node (lf 17114833147) (lf 8781713137456840015942) (lf 17114833147) (lf 17114833147))) (node (node (lf 51131384569883) (lf 109962438311976) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362592303) (lf 98415821291534) (lf 4362592303) (lf 4362592303)) (node (lf 13134604255219359170596) (lf 1044943974597197894) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 9445881518900173848766)) (node (node (lf 125906229469349) (lf 1135043455740772472) (lf 125906229469349) (lf 125906229469349)) (node (lf 876623) (lf 1044933529370951694) (lf 876623) (lf 876623)) (node (lf 7449976939) (lf 8560181040999756775438) (lf 7449976939) (lf 7449976939)) (lf 3211553))) (node (node (node (lf 4765048839) (lf 3375461) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664227982) (lf 123158725492780) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122609976631495) (lf 9445372551661757775880) (lf 122609976631495) (lf 122609976631495)) (node (lf 1728691) (lf 8191345250811324891172) (lf 1728691) (lf 1728691))) (node (node (lf 1243039678521819140) (lf 864777999202385950) (lf 1243039678521819140) (lf 1243039678521819140)) (node (lf 1531963) (lf 139651399532656) (lf 1531963) (lf 1531963)) (node (lf 69825364418591) (lf 936826797214531598) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889492573) (lf 8781650099156684619868) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 2080595983) (lf 864786796167823406) (lf 2080595983) (lf 2080595983)) (node (lf 4362575929) (lf 108861046964275) (lf 4362575929) (lf 4362575929)) (node (lf 9003074085041039229092) (lf 1062971567246245982) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 141304359002361)) (node (node (lf 15503515783) (lf 9297942725255005323292) (lf 15503515783) (lf 15503515783)) (node (lf 1053962173398220938) (lf 1062947928685772826) (lf 1053962173398220938) (lf 1053962173398220938)) (node (lf 13429788193594314408036) (lf 8707908115977032499214) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260715))) (node (node (node (lf 10268778631) (lf 3408241) (lf 10268778631) (lf 10268778631)) (node (lf 1466531) (lf 9371783757939645825076) (lf 1466531) (lf 1466531)) (node (lf 6241869907) (lf 8117306057544056471560) (lf 6241869907) (lf 6241869907)) (node (lf 16443547861) (lf 1044949469739221034) (lf 16443547861) (lf 16443547861))) (node (node (lf 7895918115861830975622) (lf 138551888011388) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33539064504365) (lf 1117019159479058534) (lf 33539064504365) (lf 33539064504365)) (node (lf 8265145767599913156766) (lf 1071941383105658906) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304224719069)) (node (node (lf 999903581552459926) (lf 963872585039921210) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15369576581) (lf 127552744914995) (lf 15369576581) (lf 15369576581)) (node (lf 9076843046387410583718) (lf 8559982882616152113166) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3318163)) (node (node (lf 11342749833) (lf 963880281889751068) (lf 11342749833) (lf 11342749833)) (node (lf 7449731143) (lf 1112503470458011718) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574827) (lf 1071941381091835930) (lf 69826572574827) (lf 69826572574827)) (lf 3195197)))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 1204357) (lf 1204357)) (node (lf 59927477723179) (lf 1008900885805629480) (lf 59927477723179) (lf 59927477723179)) (node (lf 22549495889) (lf 1071984262045827123) (lf 22549495889) (lf 22549495889)) (node (lf 9372022478413690945710) (lf 8781641055673546145818) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 9961593105864873598986) (lf 3383707) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1515671) (lf 123158725656640) (lf 1515671) (lf 1515671)) (node (lf 68725718605853) (lf 7674737322161552801800) (lf 68725718605853) (lf 68725718605853)) (node (lf 141303956185273) (lf 8117504250012521594950) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 120409073901723) (lf 123155772538908) (lf 120409073901723) (lf 120409073901723)) (node (lf 139100906021021) (lf 846751504722788360) (lf 139100906021021) (lf 139100906021021)) (node (lf 15772442787) (lf 140746884644906) (lf 15772442787) (lf 15772442787)) (lf 115457138711704186634616894)) (node (node (lf 29140078370853) (lf 126458870825062) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035945575865442438) (lf 135799215833102) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 128108608659625) (lf 1152999578522697742) (lf 128108608659625) (lf 128108608659625)) (lf 3293461))) (node (node (node (lf 11074117765) (lf 3277149) (lf 11074117765) (lf 11074117765)) (node (lf 61026049810447) (lf 9150620980841263448104) (lf 61026049810447) (lf 61026049810447)) (node (lf 7852499029) (lf 1152998479548645384) (lf 7852499029) (lf 7852499029)) (node (lf 2023669) (lf 8781496945983028166692) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 138548666662979) (lf 1204243) (lf 1204243)) (node (lf 8120705081) (lf 126458871218278) (lf 8120705081) (lf 8120705081)) (node (lf 139103053717661) (lf 8560289124092278980616) (lf 139103053717661) (lf 139103053717661)) (node (lf 17114816747) (lf 8781641085360360095824) (lf 17114816747) (lf 17114816747))) (node (node (lf 6241624093) (lf 1116985076766146600) (lf 6241624093) (lf 6241624093)) (node (lf 4228243487) (lf 98416626597914) (lf 4228243487) (lf 4228243487)) (node (lf 128108474425509) (lf 990906276626792528) (lf 128108474425509) (lf 128108474425509)) (lf 70927023841393)) (node (node (lf 8412490009117514285188) (lf 1008893188418813980) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 876635) (lf 1062927585371848718) (lf 876635) (lf 876635)) (node (lf 8255266859) (lf 8191291195521168441358) (lf 8255266859) (lf 8255266859)) (lf 3326241))) (node (node (node (lf 10134610055) (lf 3228009) (lf 10134610055) (lf 10134610055)) (node (lf 1581231) (lf 1117015864433901612) (lf 1581231) (lf 1581231)) (node (lf 1108007568553951382) (lf 7305604282303086018568) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131061) (lf 8781650068370359042084) (lf 8121131061) (lf 8121131061))) (node (node (lf 1243039680132513796) (lf 123156980391982) (lf 1243039680132513796) (lf 1243039680132513796)) (node (lf 105016045559963) (lf 125359358869604) (lf 105016045559963) (lf 105016045559963)) (node (lf 12913288357382309134366) (lf 1062927586781134862) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 68727329366077) (lf 8781713149551467921500) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 4228112399) (lf 837768496938434612) (lf 4228112399) (lf 4228112399)) (node (lf 12953575613) (lf 114358605185075) (lf 12953575613) (lf 12953575613)) (node (lf 61029942616135) (lf 1071984264059142248) (lf 61029942616135) (lf 61029942616135)) (lf 141304224751809)) (node (node (lf 31338833158153) (lf 7896017197248293535772) (lf 31338833158153) (lf 31338833158153)) (node (lf 1810637) (lf 1112518861339328548) (lf 1810637) (lf 1810637)) (node (lf 13429788193594314358828) (lf 9445795893325266255886) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3440943))) (node (node (node (lf 11342651529) (lf 3359091) (lf 11342651529) (lf 11342651529)) (node (lf 4094107701) (lf 123158725558324) (lf 4094107701) (lf 4094107701)) (node (lf 8255168603) (lf 8781388844198808289288) (lf 8255168603) (lf 8255168603)) (node (lf 1040503) (lf 1062970465587003434) (lf 1040503) (lf 1040503))) (node (node (lf 101165338640520) (lf 15033303107) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723570860077) (lf 9372081032898448162936) (lf 68723570860077) (lf 68723570860077)) (node (lf 141302345490653) (lf 891802895568650276) (lf 141302345490653) (lf 141302345490653)) (lf 141304224522429)) (node (node (lf 158333969612828) (lf 123158188458048) (lf 158333969612828) (lf 158333969612828)) (node (lf 125358017413252) (lf 129751768203315) (lf 125358017413252) (lf 125358017413252)) (node (lf 62129454243941) (lf 6936714440123032567822) (lf 62129454243941) (lf 62129454243941)) (lf 3178761)) (node (node (lf 128104447385737) (lf 123155772211228) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449731087) (lf 1112519963132674118) (lf 7449731087) (lf 7449731087)) (node (lf 69826438324271) (lf 8707709964190497603610) (lf 69826438324271) (lf 69826438324271)) (lf 3440961))))) (node (node (node (node (node (lf 90119) (lf 3227975) (lf 90119) (lf 90119)) (node (lf 32438747504683) (lf 900814494077648926) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714439) (lf 1062963873282097232) (lf 16040714439) (lf 16040714439)) (node (lf 110621361574202983892762670) (lf 8707755000186771390490) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 221195) (lf 3252619) (lf 221195) (lf 221195)) (node (lf 134702859460773) (lf 123157382823988) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967087323) (lf 1044909887320309768) (lf 14967087323) (lf 14967087323)) (node (lf 2023655) (lf 7674737350748855124028) (lf 2023655) (lf 2023655))) (node (node (lf 50031738740763) (lf 136348770959472) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723839311917) (lf 135799082385416) (lf 68723839311917) (lf 68723839311917)) (node (lf 140752589668572) (lf 1062939681409040420) (lf 140752589668572) (lf 140752589668572)) (lf 9445872513900345131228)) (node (node (lf 19327877148) (lf 125357748584548) (lf 19327877148) (lf 19327877148)) (node (lf 12027664488512300269574) (lf 130853897338990) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66527500754985) (lf 8560027918612425900046) (lf 66527500754985) (lf 66527500754985)) (lf 3326217))) (node (node (node (lf 1204363) (lf 3408215) (lf 1204363) (lf 1204363)) (node (lf 12684992653) (lf 109962437984296) (lf 12684992653) (lf 12684992653)) (node (lf 1008921229322191048) (lf 693631317556019208) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856913489) (lf 8707908122574102265882) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7600842271574514024582) (lf 85772108652572) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1564839) (lf 1135030264285593664) (lf 1564839) (lf 1564839)) (node (lf 123709890978005) (lf 8781541966586139164680) (lf 123709890978005) (lf 123709890978005)) (node (lf 1153058410315186360) (lf 8560280150977884684358) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8043618172539877081226) (lf 1144000077460652060) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139100905971869) (lf 990866692798906376) (lf 139100905971869) (lf 139100905971869)) (node (lf 59930162520101) (lf 1044938477039059004) (lf 59930162520101) (lf 59930162520101)) (lf 141304358756543)) (node (node (lf 88255274414894044227608610) (lf 1035953268822163556) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 114912455614601) (lf 936847138313863182) (lf 114912455614601) (lf 114912455614601)) (node (lf 1117020816129425608) (lf 8560136005003482988558) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3244315))) (node (node (node (lf 1543577607) (lf 3244383) (lf 1543577607) (lf 1543577607)) (node (lf 11745419407) (lf 810742498443296812) (lf 11745419407) (lf 11745419407)) (node (lf 134155184283858) (lf 7305550239107557474312) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023651) (lf 8781541981979301953572) (lf 2023651) (lf 2023651))) (node (node (lf 5570256915) (lf 123155772432412) (lf 5570256915) (lf 5570256915)) (node (lf 16711622837) (lf 1035953272043389028) (lf 16711622837) (lf 16711622837)) (node (lf 9298154428528259072156) (lf 8781713103371979554824) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9372081034554964132026) (lf 8781695128555888640080) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 103364630364300) (lf 963864888458526764) (lf 103364630364300) (lf 103364630364300)) (node (lf 12819325103) (lf 90169349693476) (lf 12819325103) (lf 12819325103)) (node (lf 15906709733) (lf 1153035863212425296) (lf 15906709733) (lf 15906709733)) (lf 70926889590897)) (node (node (lf 3154452519) (lf 6862963500321660567580) (lf 3154452519) (lf 3154452519)) (node (lf 1679499) (lf 1153019920428040206) (lf 1679499) (lf 1679499)) (node (lf 16846282987) (lf 8191345238716696985614) (lf 16846282987) (lf 16846282987)) (lf 3309861))) (node (node (node (lf 7305658333200028598407) (lf 3260781) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 105564794618024) (lf 109962840637486) (lf 105564794618024) (lf 105564794618024)) (node (lf 23086153812) (lf 8707556831907562078216) (lf 23086153812) (lf 23086153812)) (node (lf 16980582645) (lf 936857579513495594) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268893319) (lf 1116998270033264704) (lf 10268893319) (lf 10268893319)) (node (lf 1126003273486450842) (lf 139653010145392) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202833862863) (lf 846761401736724506) (lf 140202833862863) (lf 140202833862863)) (node (lf 141304224768237) (lf 8781713156148537688168) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 105014032031887) (lf 1026919681288339508) (lf 105014032031887) (lf 105014032031887)) (node (lf 1153027620231151800) (lf 120958292688988) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131407277777095) (lf 6051225688587089690638) (lf 131407277777095) (lf 131407277777095)) (lf 1157564758855778496)) (node (node (lf 10920940896786378440740) (lf 7084387479601361141788) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 15906480269) (lf 130849266098218) (lf 15906480269) (lf 15906480269)) (node (lf 1135037413930598604) (lf 8191093043734633545754) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3522869)))) (node (node (node (node (lf 155659) (lf 3162443) (lf 155659) (lf 155659)) (node (lf 90068884478223274941366282) (lf 900822190659158046) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714383) (lf 1112516666074136668) (lf 16040714383) (lf 16040714383)) (node (lf 140203773452463) (lf 8560226083593100328986) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1269899) (lf 3449251) (lf 1269899) (lf 1269899)) (node (lf 1098979476296319140) (lf 1035926877858742324) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14967070931) (lf 7674692286165279014920) (lf 14967070931) (lf 14967070931)) (node (lf 8121131113) (lf 8191291220809935880252) (lf 8121131113) (lf 8121131113))) (node (node (lf 85232590957989897477251082) (lf 756690509506084892) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 95509714830349899919622172) (lf 693629112828510216) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6913040483) (lf 108861046964266) (lf 6913040483) (lf 6913040483)) (lf 9335178535360133824700)) (node (node (lf 6644129827) (lf 138551888117884) (lf 6644129827) (lf 6644129827)) (node (lf 118210990497927) (lf 140754065391744) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642281) (lf 891790796242894862) (lf 66528037642281) (lf 66528037642281)) (lf 3260687))) (node (node (node (lf 1089541) (lf 3277145) (lf 1089541) (lf 1089541)) (node (lf 130304812884133) (lf 123156577517608) (lf 130304812884133) (lf 130304812884133)) (node (lf 14295916691) (lf 891789701160681480) (lf 14295916691) (lf 14295916691)) (node (lf 70926084186193) (lf 9445795899922336022554) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1171593) (lf 13423018051) (lf 1171593) (lf 1171593)) (node (lf 2023575) (lf 1144019866925006912) (lf 2023575) (lf 2023575)) (node (lf 123709890928845) (lf 8560226073697495678984) (lf 123709890928845) (lf 123709890928845)) (node (lf 8389615675) (lf 8560289158177139441734) (lf 8389615675) (lf 8389615675))) (node (node (lf 6241361947) (lf 123155906756638) (lf 6241361947) (lf 6241361947)) (node (lf 9298023808194401632412) (lf 1112518859460280328) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 64328745918501) (lf 936857583540109382) (lf 64328745918501) (lf 64328745918501)) (lf 9445881521099734106334)) (node (node (lf 88255274414894044227608580) (lf 136349643374704) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15638012041) (lf 1112510063769780238) (lf 15638012041) (lf 15638012041)) (node (lf 1117020816129196200) (lf 7674737325460087685134) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3359007))) (node (node (node (lf 2617368583) (lf 3514795) (lf 2617368583) (lf 2617368583)) (node (lf 16040452239) (lf 9297996777246626889772) (lf 16040452239) (lf 16040452239)) (node (lf 6376054807) (lf 8559928836122088685576) (lf 6376054807) (lf 6376054807)) (node (lf 2056371) (lf 8560226089090658467876) (lf 2056371) (lf 2056371))) (node (node (lf 945853788618670227) (lf 783713205909569566) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 16711622825) (lf 1117019164847833190) (lf 16711622825) (lf 16711622825)) (node (lf 52232909938719) (lf 78074721157134) (lf 52232909938719) (lf 52232909938719)) (node (lf 68727731888189) (lf 9445804936808404729936) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 120958896808076) (lf 94568201453612) (lf 120958896808076) (lf 120958896808076)) (node (lf 17114325151) (lf 16577036330) (lf 17114325151) (lf 17114325151)) (node (lf 16443613413) (lf 1071977666989375580) (lf 16443613413) (lf 16443613413)) (lf 14167680482238421467248)) (node (node (lf 11745419427) (lf 8412490002516081475612) (lf 11745419427) (lf 11745419427)) (node (lf 1925339) (lf 1112503467505221658) (lf 1925339) (lf 1925339)) (node (lf 68727060930661) (lf 8560289127390813863950) (lf 68727060930661) (lf 68727060930661)) (lf 3162411))) (node (node (node (lf 1188972292462395396) (lf 3309935) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 417811) (lf 7084387492795500675124) (lf 417811) (lf 417811)) (node (lf 23086432340) (lf 6936714436824497684488) (lf 23086432340) (lf 23086432340)) (node (lf 16980549861) (lf 1062958370958917674) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671546503) (lf 13422911600) (lf 10671546503) (lf 10671546503)) (node (lf 35738222026797) (lf 1035953266137808996) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202699612319) (lf 999883789067599898) (lf 140202699612319) (lf 140202699612319)) (lf 139105067180221)) (node (node (lf 122608365592719) (lf 1144013271600185396) (lf 122608365592719) (lf 122608365592719)) (node (lf 14295867593) (lf 122057804316766) (lf 14295867593) (lf 14295867593)) (node (lf 131407143297191) (lf 7674539167076483022862) (lf 131407143297191) (lf 131407143297191)) (lf 3227907)) (node (node (lf 11342766217) (lf 1008911880116764700) (lf 11342766217) (lf 11342766217)) (node (lf 7449747535) (lf 1112503469786923068) (lf 7449747535) (lf 7449747535)) (node (lf 9298226494919463764140) (lf 936833390257455130) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3522871)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293515) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 1144037461258649630) (lf 1417261) (lf 1417261)) (node (lf 184725470322766) (lf 1062971569863491678) (lf 184725470322766) (lf 184725470322766)) (node (lf 1076488969238724782) (lf 8191345245313766752282) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 9961448981879698046982) (lf 3391869) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1515699) (lf 123157785477178) (lf 1515699) (lf 1515699)) (node (lf 16846119067) (lf 8707709954294892953608) (lf 16846119067) (lf 16846119067)) (node (lf 113643749955258445950943288) (lf 8707854098070271393852) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 102815008792731) (lf 109961633005596) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916399665309) (lf 98415417835528) (lf 103916399665309) (lf 103916399665309)) (node (lf 15369789603) (lf 127552744914986) (lf 15369789603) (lf 15369789603)) (lf 69827243663455)) (node (node (lf 1351717) (lf 123159664853078) (lf 1351717) (lf 1351717)) (node (lf 963883583378350214) (lf 738668412200583182) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 13282196226605860028456) (lf 1044913185855193102) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3195157))) (node (node (node (lf 9463472261) (lf 3178845) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 1026913081534218280) (lf 1433647) (lf 1433647)) (node (lf 981902380739747986) (lf 1044912088491556872) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 958563) (lf 1071946878649974820) (lf 958563) (lf 958563))) (node (node (lf 1712269) (lf 126454038880358) (lf 1712269) (lf 1712269)) (node (lf 3825639465) (lf 123159665246294) (lf 3825639465) (lf 3825639465)) (node (lf 123709890863261) (lf 8560280116893024223240) (lf 123709890863261) (lf 123709890863261)) (node (lf 16980599019) (lf 8191345275000580702288) (lf 16980599019) (lf 16980599019))) (node (node (lf 499741) (lf 123156577845288) (lf 499741) (lf 499741)) (node (lf 4362592287) (lf 78074721787918) (lf 4362592287) (lf 4362592287)) (node (lf 13134604257418583777316) (lf 1062958373106712646) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 9408965512754617893054)) (node (node (lf 125906229436549) (lf 1144050654995529848) (lf 125906229436549) (lf 125906229436549)) (node (lf 647179) (lf 1044913186862333966) (lf 647179) (lf 647179)) (node (lf 8255283307) (lf 8707754993589701623822) (lf 8255283307) (lf 8255283307)) (lf 3244321))) (node (node (node (lf 10134560903) (lf 3391845) (lf 10134560903) (lf 10134560903)) (node (lf 12953444525) (lf 1135017068803883052) (lf 12953444525) (lf 12953444525)) (node (lf 122609976631447) (lf 6051225685288554807304) (lf 122609976631447) (lf 122609976631447)) (node (lf 9224480056518695862450) (lf 8707854084876131860516) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1243039680132513810) (lf 109962706640940) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 33539064422427) (lf 123159530307668) (lf 33539064422427) (lf 33539064422427)) (node (lf 12913288357382577635406) (lf 990869992743075854) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 70926889492541) (lf 8707908158857985982556) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 4228112411) (lf 109962840965166) (lf 4228112411) (lf 4228112411)) (node (lf 8657575997) (lf 108863664783430) (lf 8657575997) (lf 8657575997)) (node (lf 1892455) (lf 1071978766501003358) (lf 1892455) (lf 1892455)) (lf 141304359002337)) (node (node (lf 8486285992611741450374) (lf 6862999529118679597084) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1712333) (lf 1112518860668239898) (lf 1712333) (lf 1712333)) (node (lf 13429734148749317144620) (lf 8781695092272004923406) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3309867))) (node (node (node (lf 13490004103) (lf 3441009) (lf 13490004103) (lf 13490004103)) (node (lf 1466515) (lf 1008911881727377460) (lf 1466515) (lf 1466515)) (node (lf 8255152219) (lf 8191093033839028895752) (lf 8255152219) (lf 8255152219)) (node (lf 16443547829) (lf 1062963868517138474) (lf 16443547829) (lf 16443547829))) (node (node (lf 101165338640520) (lf 117655261069323) (lf 101165338640520) (lf 101165338640520)) (node (lf 33539064504349) (lf 1135043453861691504) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371954918371161129118) (lf 1153006176398475290) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304224719037)) (node (node (lf 999903581552459918) (lf 123157785804858) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 15369674885) (lf 127555362455656) (lf 15369674885) (lf 15369674885)) (node (lf 9076870068535266164902) (lf 8707556835206096961550) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326211)) (node (node (lf 15637749925) (lf 109961632677916) (lf 15637749925) (lf 15637749925)) (node (lf 5302181903) (lf 1112516664597741638) (lf 5302181903) (lf 5302181903)) (node (lf 62129856929839) (lf 1153006175592464410) (lf 62129856929839) (lf 62129856929839)) (lf 3326269)))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 1335429) (lf 1335429)) (node (lf 59927477723173) (lf 1008911880922071080) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027448521) (lf 1071984266676387944) (lf 14027448521) (lf 14027448521)) (node (lf 62129856946281) (lf 8560289133987883630618) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 81605370723245044522893318) (lf 3408255) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 2023609) (lf 1008923977160769600) (lf 2023609) (lf 2023609)) (node (lf 1567320846287716436) (lf 8117459179931387346952) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 1153058410315284712) (lf 8191291226307494019142) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6862900449933387776138) (lf 1026906487148806172) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557138589) (lf 936847137911209992) (lf 106115557138589) (lf 106115557138589)) (node (lf 1053968771944571042) (lf 891816089708183612) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 141304358985967)) (node (node (lf 55528357437477) (lf 15033630832) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027399367) (lf 846775145766289422) (lf 14027399367) (lf 14027399367)) (node (lf 136904835915945) (lf 7305757407988951777294) (lf 136904835915945) (lf 136904835915945)) (lf 3326229))) (node (node (node (lf 1155205) (lf 3293533) (lf 1155205) (lf 1155205)) (node (lf 61026049777679) (lf 1116985074618597416) (lf 61026049777679) (lf 61026049777679)) (node (lf 761941) (lf 5682236760618164142088) (lf 761941) (lf 761941)) (node (lf 2056437) (lf 7674737337554715590692) (lf 2056437) (lf 2056437))) (node (node (lf 188435) (lf 810733704162213916) (lf 188435) (lf 188435)) (node (lf 8120639529) (lf 15034024048) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976811344076) (lf 8707863076682223829000) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 17114816731) (lf 9445723872015111913552) (lf 17114816731) (lf 17114816731))) (node (node (lf 103914386186381) (lf 783720903363379244) (lf 103914386186381) (lf 103914386186381)) (node (lf 8523341871) (lf 84671791554586) (lf 8523341871) (lf 8523341871)) (node (lf 15906676963) (lf 999913475881549904) (lf 15906676963) (lf 15906676963)) (lf 70927023841345)) (node (node (lf 8412526037914533249156) (lf 9297870667660967264284) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12175328519692063621130) (lf 1112518859862933518) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16040960235) (lf 8560226076996030562318) (lf 16040960235) (lf 16040960235)) (lf 3178789))) (node (node (node (lf 11208351879) (lf 3309929) (lf 11208351879) (lf 11208351879)) (node (lf 12953428137) (lf 1135030262943416364) (lf 12953428137) (lf 12953428137)) (node (lf 1108003719927611542) (lf 7674539163777948139528) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389566565) (lf 8781713118765142343716) (lf 8389566565) (lf 8389566565))) (node (node (lf 5838725143) (lf 123157785698362) (lf 5838725143) (lf 5838725143)) (node (lf 138001394393243) (lf 1144039664711090276) (lf 138001394393243) (lf 138001394393243)) (node (lf 123710025195735) (lf 1071934786035892238) (lf 123710025195735) (lf 123710025195735)) (node (lf 68726792364093) (lf 9445795936206219739228) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6375596047) (lf 864790094702706740) (lf 6375596047) (lf 6375596047)) (node (lf 17248559295) (lf 114361222922320) (lf 17248559295) (lf 17248559295)) (node (lf 57731273252903) (lf 1153049057351958632) (lf 57731273252903) (lf 57731273252903)) (lf 141304224555201)) (node (node (lf 57728185999397) (lf 1008905283046899740) (lf 57728185999397) (lf 57728185999397)) (node (lf 1941709) (lf 1071946878650048548) (lf 1941709) (lf 1941709)) (node (lf 139104127639781) (lf 6936714446720102334490) (lf 139104127639781) (lf 139104127639781)) (lf 3457327))) (node (node (node (lf 13490135177) (lf 3391859) (lf 13490135177) (lf 13490135177)) (node (lf 3825639461) (lf 1035937877538422836) (lf 3825639461) (lf 3825639461)) (node (lf 6376087579) (lf 846751500763217928) (lf 6376087579) (lf 6376087579)) (node (lf 974951) (lf 1071977664975962154) (lf 974951) (lf 974951))) (node (node (lf 12349284488) (lf 136354475368568) (lf 12349284488) (lf 12349284488)) (node (lf 35738221977645) (lf 16577036339) (lf 35738221977645) (lf 35738221977645)) (node (lf 141302345490641) (lf 936838891842437156) (lf 141302345490641) (lf 141302345490641)) (lf 139104664527069)) (node (node (lf 19327598620) (lf 105563317731392) (lf 19327598620) (lf 19327598620)) (node (lf 125358554284164) (lf 129754385711212) (lf 125358554284164) (lf 125358554284164)) (node (lf 66527500755045) (lf 7305649321597894688782) (lf 66527500755045) (lf 66527500755045)) (lf 3211529)) (node (node (lf 12416524425) (lf 1117015863360159772) (lf 12416524425) (lf 12416524425)) (node (lf 14027448519) (lf 990906279244038224) (lf 14027448519) (lf 14027448519)) (node (lf 110621361578709332567834702) (lf 8781496940485470027802) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3522881))))))
set_option maxRecDepth 524288 in
private def p35583 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15ca2bbc6870aed065613a81948b431a242d04eeb8d123baa22dc68908b51176344845c88c31a2423045a58b4a3cb2816c439098121264368848a05701041ee84452053154c1c05027880e0f52807c48b201d409612381d690df212c43750238a76152c32b502187ba0ec41be501f8e2a180a0ccc0710332034a80ec40f049e185a80dc40b1d29016602b8059056140662ae8590a02f209403687878ff21e1a80ac66f0e113c3e36f84a28387012c03641bb852a18ec78787ea803f070c00f81baa02719bc387501182ca0ac2807c4890cad40367cc85da9fc71e0c0364fc18fae1eaa3f7c29510021fba7aac7651f821d9a3d2c8930f491ee67f187b890733d5441c483d9fc620f2805c5b10b5e144c2bc46998d321da2804c03903fa070a803c3d706f5339e673812f1a4540160259003806201b2800c04106f93bde1398ef69fff121c2604ffd8d7e1cca7fdc6df0bb13fe621f80d49fef1c94129861885cb09cc1a482e49feb1dfc03647e7825a1f9a7dac3b507661b7c7da4ff388563f1a3d1c7a301aa22443ca4ff1827a34f27f7c42b0cad3fb634e82b09f6b3ed42ec48e38d3a1d8a3e7c8e30f9d21fe43f863a9fd7317c16b8c829fd300940de4fe7825a33aa7f2c5210bad3f8e43687829fc310fc2504fdf8e52195a7eec15902fd3f6e2508fd99f6e2072431c863112620727e8c3dd1fa13f5e3bf879791261e5a7eac3d70756109a7e8cfd1097d3f4e22284431f8d3f4622284431f913dc63448f708f33221c3cc4073806201ca171c27305c53f3e0be8fcd8f4622443d94fcb904a1ef63fc87bc9f933f1c1ea4f6f8d123dba7e3c5c70b8a195a7e2c0c101a53f0e39186189f83199c3874fbf8d760b8a3fac8930fe93ef679288609eeb04ac1dbc3b707663dd27ddc71f0c313ee643687b89f6f224c41c445f8d12117a7dac8671e46128a7d9c48709ed3ec6243872309fa13da7d7c6710e113eb609d84a29f570f8401f854d06f93ea641e886d104210727d3c6890d0a13e27d2c6890d0a13ca7d1c3c507823e862b386168f5321b43d44f9f807602027cec6eb0dee195a7cdc05b07460e627cccf8d107d3e5e13b8275005921a642588690bb13e562b383a107313e4e36485d89f2320944208415076612827c7c027003a0f9c0494f8d909621a27c5c3e101253e26020837e859b0b3407e4f8787960f3c27a4f4d81da1172485c68506963d32399c6850e65241e18d86bb0e1123a613882c505190b8613982e091c722443be806c91c3238c3a488e091cf23a4473890b0e96241a7c2c06d0f131e24448877c903320641df42e186920b82351c6830d45233e7c288ce8f03221c3c046a78d061a9a7c2c8cd040e23427c1c89310c53c463418f109f030b447884f7f81ca03ea16dc26b05b53df6047808d1ef70a7414c81709ef303940b8829901f53dde23f816102193dd6060810c9ee7200c4304f7181e23dbe215845e9edb201c443878c9ed7210c448881a9ed314e432b4f4b8d060b3c7a54f678d0616943504f658d063d2a7b1c64d0e153d861a686169e0f079c14a8f070f951f9e09e8cec8ef31de43f34f5f8d0a1ad43974f5d825604e4676490984e20c841608673051923a647487490e8e2392474c9090e9a23a27adcd13025e33927acc7fd111b223c4464f578cde1c2a148c27105213d461398f508fc709c4160828c82ef1f8c445417382e60aa40bb4f5591261ed27a9c6730e151ffe3bc87fe9ea30d04170487d8d0619b416386a08ef71dec43e863a9e9f144c2ba47e391321f8a7a6c6c10e651fa63bd87e905293d2e33386a08d5f19dc147428b84e20a2a147c271051d0b66357826b05b13d2635a87308ba325244cf85d11335075e0c881d68f3721b43cd4711891a0482144c27105111c36388863f0e193d1e13986bb05cd3d1634480e9085611727a1c97f12d20c044904f2d8d0619a47964f418c96155279fc27305c13ce63418f389e7b19c43874a2d8d0628b279dc68703a2146c2b940ff8c7e193422340f981fe0a7407c4f39859e19ac3524af995522b9c3a68aea95ef0b3407e82ad04092aae5558af70e7e2be242fc36506be0ac23bac77510bd3bce01f8ef29e6f091479ac2950fba223c3f64f318d060b3c35348a39e620aa439a47df914621e43ef4f338e4613fc30c83cf09e53cc6342845d0c9a1cba797c1cd0aed3cb616786a493433cb44d04a3185a21a9a516c2d10d4928ae5188a2d08c628aa796c99708c6264a795c1d30a2615ca794c6690d3d3c9e07884f1069e11743268732841f02241074f2591221f3a791c86d10793c8633786569e3f00cc0f0806e8faf1dd43eb4f1d8b7e0f523e3c84b0f8d3c6e24786569e3316fc2f547d191261f4278bc09b1dfb3bf43e84f1589260f52789c04b00dd3c4633386a28137021404d4f0f913221fa401c89110053c363e088930efd3c2e1418f09852a1f84783c89d0fd13c16028809a8eaf0d3c35a87569e0722443c44f0191221e8a77fc7a51dfb224c3c547c3910e1f0a77dc52b0bad1d5e34284eb0eae1cca77cc40b0c353bde1a586c105c93bd620780a69de70f841be42c9859203f257ac6850c1e28fe0e98578947b28fc57a858b147928fe2be8581147d3bc62be8ad09ddf07342b945a1839a16841c685749ddb0ad413481a305fe0a0a775c0e908b93ba610081f10561) (ReplayFast.packedGroup 6 0x406e690912f1bf2050401f83e101263a1c05980ab04b2323c6d08e63009603e487b89111d1e08f480d512f9d0e44bc647913181663482834c08706d201440aa876d20d1005e3d48016a25f012c01881c301821dfc3be87a51e06444c1db8e8f081a3682896c0310182021c690803f044602ac6d0815501321e2c3c687970eda1e04069818900d609e40ec81b8a257074428d8194a25303c423051278cde1552892c3f90f41448e06a91218f3e210288fc16d02de0ac288ec43308bd446e32682e2a0a3070c02583f3089a414288cc487097d115e22b8436a22f115421b41b3836600b288ac2db0fe71fcc31d511382b211fc08651118b76083a887c05d00be0ac2852c3df21493efe1fa8fbea023059c808510d844a007a885d0cb07a944260939107913a13e2882c47902aa0434881cfcd02fd41b623c815520da0432880c025037d07a63f487cb03d143fe7e3905ea1fb13e427a90fb8e46143287ccefd013943de0af90e921eb05fc879cfb90f1d43c604a80baa1df1df478190e8a1db00e40fa8080a1d30fec87443b782aa0edc04c50eb81820352874c15f0131439e1f190e58b7e417e047905ea1c7131c09290e186922162852c5512149437e0f08f12a1bb0b1407e50db8f0201b2449c407112543661f38231007a024a86bc5bf204d43563cc87a6a16f19b485b50d387be151c7c550d1889a4332867c3fb02c20272866c3f50aba0e12865c5c32193170432b50c78cf20a2a862c6770521430e08f8df8a1830e2411b85570c2d42fe2268386a09316ec0c59048a17b403c32b85c307a942ee1ef83d4a1670f7c8594f778b7e3dda851c3fb214542e60c985650a3d42de16386a2a16b00ac0de50b38aa24002858c2c7051942be1c48f6d1e0942b624a8656a1570f8c2f390a98dfe403c1ea50a7868e2162852c5bf044a17aa851c161013142861f1909f8df2179a84ec3df074615447c5509b858619e41465099808215441c050978d6a1cda84ac34b0d821cda7b4c5451ed1424e2898572a1231d54385508f87820f2c2f5508d88561172845c7a9077d422633c88e8a10f11e4088508588e61282841c5490bd5420626c8849101141fe338870aa0fb200c3be507b87be151c2f550798e4613ca83bcf8d0ee541d6060907382660432838c6c505c903be07580ef005941be7818098a0db1ea43c78098a0d7030408650698f160262833c6c90bb541960c5820ea0c7159c1ca50618a4214ac77983a11d21417e2058f14a0bb08dc04d505b8cea155282cc035035e036c290905788720e0282ac05b0059414e7a283968eef16e40c58777103141463be8803070d413e416883aa09b1cdc3b148a583262292825c68b08d1412611e820ea08f092c17150458812018411b80a6a087064401650418bb240fe1de84a2a07b150c2a98656a07719a42cc85130aa940d67808479206a043281cc295114140de7808479022240d600987a0a06710fc252503188f23fde06081109f7f15741c44fbb871218047d8c86f10153e86022806c9f2b11344474f77880e3e82799c04501313bc62038396914b14f42b1851e9147102403080a6913b1b041a582e29133058442e889780120262449c56707312246030884e83df07bc0ff82b0911f01441c348879d2a08f473148859e06026a441c3dd1f1522061f5841690ff102c7994879881e3fda436c5c71f7521760438f768d2f1a14451420d81120832109c0890425085604482148423022410844538d02114a33dc67b0d2d1c7633e871c8e3719f438d438b86d20e2a089c0870225042e043810a8223021c088410f810e043a1c2c36907090e261b4838890b715fc778410d810e043204ec08501390a0e1348282812f021404b409f810a027a04cc08501310e1e1b4838690b309cc7df484f880e3e52400c40b1f611fce40087f2902f223c40b4295911e0a523fcc88f10b11dde3fc87768fef1fe43fb47d98ff21f623e4c7f90f911eb63fc87ac8f3f1fe43cf47938ff21e4a288c8930a211fb644987ec8edb224c3b647c191261f02409c84f1025215e43c885a90a7226443f48519132225a425c89910ad1fc644c87f08fb722743ed47af913a1eba421c84b1149038643680e0905f21b44174815910e20523b7c8870edd20d6443885c905b221c4164807910e201a3d0c8910f411dae448876a90672244421463b910a18ea418c8830c75205e440863a8a232144288481590a61442242c8350909204e4198484902320c424243bf902a0efa407c813077d1fb640883be8fd7205c1df47a1901e0efa14ac7ed05291dc63f5829481c31e8407040178ee2005a3b6c76d002d1dde3bb80168ee71dcc00b476f8ede005a3b5c76b002d40be047808d02e53c161fb80851e093e2e01d837c9f031a0c7c04f6781163e2a7a6c4331e993d263428f489e9f0b3c7b34f2f8d0e3d3a388c08f0e213c9e3428f2694631a0c5184f298d063ca2795c6871e553cb63438f2e8247023c091411f811e047a092c08f0249049e04781269deb023477a40a7811a029a397c6850e5d0ba613982e885cf09cc17347378d0a1cda398c6850e61048604781208127022c04946a58d061a92350c6830d411a7e341869e8e6b1a1439a40cf84ee033a146c271051915d63438574947f1a1c51f45798d0e15e22b8c6870ae13bb63318eec9ddf1a1c77745738d0e)) (q (ReplayFast.packedGroup 6 0x7028e3c3a900b6224a8e2c3dd07a93ce62d28f3906fd470e1eb8f8a85cb045c17251c187e2105c8be809aa37f16fc2f651bd8d6a1cca8ddc3db084d46e6243840b07a940860209020a36f0fbc31384169df31c8c77c51b5809646ce7df86272365164e2c98775101546ce8618880a363088c04951af869e1cda8d6c629082546ae36484bea35308f404d51a78b661b242f650e3a1c604828d0c4871fe92c761e785ea9097123426047cd90961f320c6c199076246846468c7f07d630b40c68c91087e04e42bd84151f22207440f879f0f7a3edc4168b1d02fe061c252846f01ba0cdc33082bd0e9219ec7ac835a890713f483c418d86d20fac6169199192e16e40448415103a206c41287970fda3c0c40187bd163a120c0c64b1d807e000c01a8c6f0a9a088c0fb83811ece007c21c812904f2035a241c051031f02ac622418d807e02241b4838708a2112c0c68f670156088c6228c6f013205540c5815118b61db405e8710831b1e5c0448b1d163204a40a0817f030e316c0ab80c109061db406a80d3031e063422082b50375466601f822b0a8e46628d0d1a10332469c01891ab103e1e040368045235146ae20a83f1235302ac6cf51a7a33e06628d2c3eb231546868d08198a3471e040e151a19a3e467e018919d87d6466e8c381c2a333024c1c084bd0be1465e2468124a0f3102c83c506fa0de1df28cac6830b5143262f885eb0d6e43228c9c5471e3146468428473227d463e32885c8a31b01042a68380a31700c48c4c06d230f1e0440f8414a30b170c2e084452307110c32b518183161db280bc031202d45fe0aa917787e245dc20a517d8f2620928bdc15109ed45e63d0881aa2ef206c7818f32a2eb030423c8776a2e3086c8b85069818241a28b9c155013145c631685b90a56175c86d87c98f9221aa8b6c62d22d945be40d8412a2db00cc86f888122d71e1c4125169886e2fa28b3c6f9097d44362a8910ca0431544810513390b2049a86dc18b0351430e403881ea0c33f642524ff5881a13d27f9c4790fd93a5601890da9d23145c289802d07360e642028f4c9d1b13f42624e87880a3d12731c4050731348616280fa97d7124c0bc41999a4244cc0cc8d2117d60f9409c8e8c9c7316fc30c48198f2620626d0c37b072e110c22e4bef8872119a5f5cd21033204a40558da1008a00fc7b382231c7200cc7fa8d21007e06640948f6704563a4c1118e390156368473185b9031600cc8618e8720c2096410b8beb17de1f043e881a92092078474a8e91080e0e842b38ef306f60e5430b854b1fe5430e02280851a4200fc0cc81291ece085c1b483f703861dfc3be87d10eda3c0c10980bd1e660b540818151218545860f09160a2cb0e847d5516387623bca8b0c0330a56437c78681a8a2bf00cc828515d889a13628adc33b1e6d45662898656a2af12442478be8a2ab073c0ca515380a20fdc04c480f900e203a8a8c79321d1453e2dc87eca1a70ebc869514d89b211241cb514b880e3f22870c12521c204828a4c6d50949451615c867aa27b08f47825137a2260352898c4c5098219c435b8656a22700240364e8f8182444a360c6c106961cc26fcc8510dc5323e29588670f8a20242eb81a90b0a0e220ccd131033120a64178808839710ac2234199a26e072c647803103323a34690803f07c2022c5f58bef1b42011487b8e8f080a44f46fc849307aa20a4779837b0cea45147e3842b072a182427c815100da451e3dc817ea28b34840cc8c8f039636844148ef307c200fc1bd86751d1a011487b8e8f080a022c89e8df909260f545f58bef1d2a451474985472196398c21580f9047a0e547958956a28b36840cc8e8d0b96323c0e58829008a43dc747913d1bf2124c6908ef307c200fc1bd840501160f5428a914381fe1722414ce8d008a43dc1c18031074201b4748877f0f0610fc3cb8fb9105e035406e817f030e119c23780c3017e0ad40ae84530d2220a43ff835aa27b030488241cba26e072a7f1c497092a2fa25f6c79b1fc52fa629f854f0cad247e39184f8910f012c0188fbf20fa01b20e5c199191e3a1c4438da11d1a012c1fb891f1bf200c45f48bed00da1dfc3be87830f2e3edc78188031f7220bc04d90e91e660e1c1c48e8f02a2056c0ae84490396124c27a84f9030e43ec74a8561087e112c23780dd0942197415e84770375221e7438c8f227a221a8a0cfb7210944fe79183bea27b1034747913b80624142443ce87110e368289cc7931081406e8248efd1e09247e060906c910f323c1f4804b006201b43be8f03013643a4747840b110d066669080b31a420f840cc901b011603e489c8141091a0f540558d21007e0f840498c8f17d62fbc6d0912f0456088c12c82611d1e3a4c71c8e631222243c830823d03c2247c74a8e910a2a159c2e383a10a960e5422a8656876f01141db51399bf2323c89a8da1226f02ac690513580620114036877f0efa1e9478183b6833344c40cc512d82aa3cca0ccce87191e012c01883692036348401f83e1011606646fc8141091a024c1ea80ab042e088c2d98da11c72398c042818b03861dfc3e8876d042602f416a812483333a1c6478d21033202ac6d041998182012c018836907ee0554834912d013238e43c5878d0f2e1e040cc501b9a42406c20484051b423a3c89791338166323a897c04521ed) (q (ReplayFast.packedGroup 6 0x1f9c67352a9811e022c04692a8a56f197414152b5858219cc14552b38eba0b2c78852b19efa4ab2957c4b90a194ab607280fca5571a446ad52a9999a055467150778b72062c83b85d6a54f00a400d81f503794a96333869ea51b023c94652a39a3a358c10d8d0aa5430d3439a46ab8d561c721a3c3470c314a7e014801b216e3cc40df5175806a45d294ecf251e02084410683bd0022044287cc3fd21f24122935c3fd24d54a6e1568254a52b19b494a48a1852a2282026c04d009e0a5294cc34306cd4a5e07f8f3ca52b0b1c3525293858e19b414550c187ee43023eec18b0349090e14a87dd04851f8e33c87e2a5231bec2f6528f90c61762946c3471e7d4a2e38285ec871f03cc1c78f6ea51319ac51652878f262132942c88f10354576239915c83f300e414281f903714a0e0a2822ca503050404947038e06195a93ec487080249f23f4c0470fd149fe030802ca4fb13ec27b422d807a08b293dcfc7237108b61168092a4f304e40bf460580c2208c302886f077a17fa935d26b013549de0288fbea4eb03043cb80d2a4e710fc23352719fb2128a937c82d103d49b6026815b013141be837806c9fd300647f4526b8f2221bc3015269804a3cec1cc50df8066437a933c3f5247921c630087d910e149961ff83a724c7016c1cc52618a2615c292fc0711fae034a92ec3f1008a105c8b5806ea0fb405c4404f1388f2055408747ab866a3cda1ddcf1320fa3efa1dcc3b900260eec92c82d70f56496e3eb8212a4b30b5c09a8110812f05540c187b50f661e94781809d012e0ecc004810c8c0b1024411881b10de20cc26d84d702a21124053839d046e155c3025257847a480258ec3c31639495601d837ea4a7057c520525187de188c20c524f811e125c1ea488f87ee223a800c3d7200149361f784169143228438e524b8a920f9c1188f18a183014478188032182026a143c1bd003e064c1438656a493021c2dc821d05ae0efc3f587a90fae044400891cea2a33e5402891511019491e025844d21020e1a839c47920e53c3e09d84731e1d491620c924390c6175a920c3af1f1548fe1eb839f06f1453623988331e0643a40af80432299223e4018f0300a2223c04c844923b948f60258388a4771b242ea523981f2262a91bc0f108b948d62a485e8a4670f5c1cf837aa463124c22a922f819a10da916c3db245713fc21352298ce2111a831d0630839489e05382d5046e0852912c36104cd488e37d85e8a2cf121c27e9166a2b7456c109522187424002902c4e513092a161f0837a909705044254a8382d2049a4f0c631083901e603c86730dfe19c4337870313c20f74182920d1c7603e44b2899b034606844a48261126d278603c92050ce61bfc338866f0cce190c1ee830506f2248c683828115062a244b284630d222a146ad83a113c1487e0cc80b71a51487607c89a09d27121c20284f2924700fc1c047e980921fa21f4c821082901e6338866f096a4834338867300f2481437f866f0dea1c0c33383e88eaf011480143e9897212d418283790702109400c803f01760fa409b8d2887d33a4c491875707d13a4e7498e511e930a044894757904a1ef46948357030d0fa620e84150e820fa44938757014e093c1258f48a0c745ac03949f180c210241cb49ed880e418a03cc7030cde1bfc3399205097212d4364807901f12786074845e88430aa414c80fc833f0e5c21084050a1501e603c8137139d01e603f807900fa067c4e7c0b31a51067e1ab81870f6a1fd44e1819f13c227c413189cf033a48720cfc19f243a098c4f6521d8126007c683419f833e0684188521b808a0fc48c4521987ba0e0290bc3892186105a90ac1511de9484e1f58414a42300ac0df52058dfe1bd4338866f2409483e1ee920d80760e02905c44924130fdc447520787e21052902c3dd070200fc6b151ed87ba0de2731c4b10ce21c1a529c4eb069e1cd2525c3e5028a024a521c45f1cc611724e4c45d1341271681e830580820e0217dc30506120bec537430186020bdc4e282ed13910bde18082f105ee290a512d1ed1452160c5124a41808a41bc03749c787da1052180c9c714820c0452546998dea1a62527d20514a629241768a4ea40b481452582f91485481617983031481039e0f08a2a81c7039c071802ca4070fc404d520187e201147c2cf85013522667808f0307f622628ffc7a9104147f629c900ea3f701140288c2ea3f3030466551f780a247028fac0ed005947ce33c828ea3e31b94428889e94030fc404e441b87da106a4efc9df13d20be4500494b92a2253c2e7894aa28b0f3c1e185e6913719748a247798ef2226a8f7c88d10ed47b62c78585159d47ae1e783c923d31a1c3428612a3cf01140374eff80c60e6242eceff10b9016602c80809447288c8f38ac90b1a2b428f3c58b0b1e2b2a511ca271452162451151e58806109a8f1c5b507de1e828f0c81d0829477e0a8844909b945e68bc8418a3bb054427a51db912e04328ecc47307da1fb28a7c089229d132602883888987130c1e184c8a26b04ac89a51d78e2a136a83ac47920e9475621f9084a3a71fdc42051d18f5a21028e7c5b9042517c60258386876f04ac06080d50f2a3c0c78083b68bd317a41e285f0a39b124c09141cf805a3e5c0e782b08d731adc35c83d4a3970b4407e471b867e1c6a8e4c019004a) (ReplayFast.packedGroup 6 0x17529ebc6d50ba941be022906e8d0b1a1430a4d9d8dae36729eac47319254f4e243888ea7a31f44107536f8c424dba9e7c81d1f064f1a9e6c38d13414f2e34186850ecd4f2634586c90ed1224e203856711263bfc9e08ee8a78f16d431185d8a78b16d431185d6a787216444e87649127101c2b388930b5e3bfc032869d05624f0612687250c294efe345846ea77b0f6428091e4a77701841cb53b98daa128a33ec67d0cfe17fa9dbc48d028613129dac7270ecd4ece1ec92f0a2330f6427d9118a76318bc20e53af85ae4a72999c49326654eb611b9354a7570d0418a8858a753404445153a7832600b2261c14709854e862468126a6ff0fbc9d040c3818603049bf53a5a3d63e9a9d1c13301a94e862da8600a73f112427c539d8c460fbc8b7539b88364e6686190bea72f218c2095395903a271a9c9c6df026a128a9c8d14f18554e3e40f841aa71b1bf43b4538b90c617727e2c12d05023f129c4c5b522494e160ac93849f9f05647e78e8ea70f04dc06a5385825a05f29c1c5b507ea1fb29c0c3450e69474e8e983109f2710e41f28141091a024c7c984c6a6ff204c418537d826e245a9bdc2370c2949ee37a927aa6f31b0c17353778ade0e72986c12d05ae4c327c9c2171f254dd60c593738502069290ac04324294d9604393649d1b121c74653718ace0e729b7c5b50bb14db627e84bea08304ec820536b8e521b1a9b4d04503054d9e8d1881e91131dec444536588f2478a9b1c0c900594d861388275037d4d7e2dd8600a6bb0ab49adc29b01f54d6616a8214a6af113499d4349a4c22b32075c0eb06914d562dc821b20c9492623c81352491119621c8464a08b05448225353805606e29a8c16f04a6228a995c409265541ae095906aa69b11e49a6534f830e20e425247f78fee21aa9a6c12f09414d2e07280c90e214a061f29280a6934b3c41b8f0ea68f021c23c841923c6206a9a2c0c9024d4d0e1f2934182821234263533f826e061a0ebc56903ad4cf627288a2a677056423f84d8a117021c23f908b1d1d4ce60a0848d02454cde89883d486930d2408d8174a5ff0f9497f52478b7e491a0dbc357030506ce0db81b2a16b007485a4a3f947e0e942b95335824e09dc06690caa66705a4998cef5265f008c093532d87860f3c2f6532b8d0e1a24030839ca65311e42398c62a64f0fbc1f58ca6a64b08a4991c7050bd14c86343839ca63f08a494551118316444285ec3e321794c761f185e7079e12fa981c3c126054c6e1fa85f0a633103412793178b7e3f0a98acc5f1d1e32b2989d00326230024069530f80963efa929c1f324a54c3623f8159021d4c2e13b827302494c26206816904b2029a856c49721594c1e1e183cf0bdd4c1640e841aa56b1a4423751c9a3924a7e339828ca4a70a1400f428b8cee0a2a08bc32b022e0cca8cac6872329491e2b3901ca10f217c133501f87f2407a748c3b5210d191e3238e90a0d30fdc834506d825e41b2882c12f220940de0439036a06b021c81a50f9847a43e28d6c3f3248d45461fb915085f70fec92942f785f60bda5efc3ef23590ae60188bde82ef0ae40bb525988f24962789c12f1e250ee6794929e802b00541dc4f9587ee3e521dbc031076d46661f39198a1070894841481586da2052288c36d0a2113261fb84c8a45b10049165031826640c2941c3e525050c7e18f87e2a3e70c8495a4a85807e2a12491c3e112453d3e16291f2914b17144524f4d8d123d32334c6691e9d2f063e18bc0a6070f2c2f653018b76084a945c3e325154bfe2469026a5fb1be41f184c4a5f71c1497552f988e6136297bc151024d4bd636185c8a2e317ec26d508788e617dc2fe841b1ed73dac26d4f6784de09ac8434f619ec2184a610c5130b3a3bba3e1c7c3170930762a68f88981318b420b4bfb8f321eda5f6c79f10492cc63be806a8f871f0c0188b308f871f0c0228b308f871f0c598c0b316611f0e3e1812917da2f7a3e1c7c317cf00fc7b34bdf84de09a406947c3810a09bc135826d04d2085c97a8b31008a4bdc6048b85044608ac5ef8c2117ce00cc8e791710fa630743e1876f035a0da42908bfb07423bca97bc0b717094bd60598b84a5e70e8c7c551c3875a470a978c501084d4bbe2458be8a5db0fac91e52eb891a050c26352e980121ed43cb80d4a5cf08dc04f52e585a21a8a696c50b0981326e64d8d2ca5c70ffc1cb52e1938e47fe8ff8e8e9b5b10141ea4c9b9b5a02cc64d52df8f861f4a254c4a907a94b76224846ca5b7011487452d9808601b244ac47309451b963bd88950dc943be02290ef00d93a3e0958e8ea58308c42f752bf9f221e1c3cf91369b5b4b0495f8199230e34b405587571b594b0695f81991a5a0fc496052d78cca3c2a875c12b21d54b560199170a5a719ac34f4fc98886129c7e452d18756153480052cf86d211cc1f987a089d713ac399517183c245c2966c3eb230d4b2e02590bea5930eac8dd52c787be0eac2a3837ca58b12841f692c39e460fa2960c0ab1b594afe05b8d2ca29b0fec8a6509987be426292ec03b07460dea838c1e100664972425c3e51095047608e9070a57b3c340d252bb8856116a892c47322494ade2da861f0bad186e31688808c2b186c1e5861482ef4adc0bb889aa5730f9c049504380ca410a85fc3f3217d339e07480fa8c23183430883d48fcf)))) (q (q (ReplayFast.packedGroup 6 0x149e37c85e88777151c91143538066518a192c48726d90c4612d80a6857f0564747847f2869066e09b8281043e1b5c1884181818600cc05780f9077606046a08d3d0272066c15f82290a8e17a4911850d123a25244cd83270346259215fcd43287a16d469e83f51a2200cc025836901120afc4078ceb1a7e124c0b4840d0f9e4cba0cdcd3d027200cc1dd8d41070617cc0cc814f0502066c4894181818600cc1dd80af01f20e0c2f983251a82151c9918181286e0664140894112d2259c1a98d4706ae098c4af43538b96126c39c86f90c6a25b443b88750cbe1fe442885310c721b82192c0af01f200cc6a18353064a04a40958ceb0a4e414469f4527806605a48e681c31a220b543bf821b0fa25122192c5b507ba012c1fa8369064a18846a386fd0a5e34fc746814319d603042938d108a5f0da422692cb21162024675882f17de4baa293c18b011200cc02583f506d21db43b788050fa648f42fc93548903403c1ee84fd097e1d9422187210cad0c96490814319d60304a1e88b90066253c1928d1112d2062c83b876b03422cc21a9c033077635046a181990502087c1c185f3033608d44a0419b852219dc0c040c3a8be066c06183830be602bc07c8c3302720d4c2408c370762189c4c544818a8e488c2868c3d0c52267a1a9cc33087e03e40a78c2d122e246414083b106e20604489419ba8be02bc06183df070617cc07c819b04521c149918c37076215744c492610ae217042f7419b815e03e406183df070617cc616813705020d4c1d88547185608640c08969122625944a08629096612e461e83810bce13f412c8019079630d4053844d2252258a0c0d29305220a2416185a90c820a6c2bc40c3815e030c61c8b01160a30cc09c8623006a0fd421f8413103a206c40f8fb70f2e200c41684a50942035406e846f0db61b3436a8475001209fc1c48fbf0cf6158444440c3815e0f7461c80c3015e17741fa86230826207c416881d0fa23e0c6168b051602126c9e386c90302309c24692eb0872119c2268c35081a05a49978c2a83030fd43118413103a3e0c9e2852f0a4e4f1c41287bd0f2e206c01a8369010e04ac06091e301a61ab4240827f03361b94429876b00aa014c0c0877081872c14580849b043e188c1fa836917da104c004800f103a206c7c1938310064f1c9e286ad217e1b7429380c2a8cb151c1bc53238452151c991435387be2584148854f0cf20de20c0c35302ae0602997c18b26aa473c11b82d5265e029aa31c3f523354f6e10c93daa8c3124c0b48120a8bf02bc618545d80660eea9edc2d7289145d623c812f2771203e1b48473101e4b2a187c6d7061d1fde36a93da8bbb086c61545938aba187c0f0852b0b26499a1ddc04b03c20eea188c3110fee17727b9cfbf1ee6175a892d125106d0afe044917483cf0afc0f3545b827a1b7c25251ad88e646b2a2cc43f123111ee1f5862d0826207c416881b10060da440e914f1f0616e404491d908fa11ec226838508ce11b42ad84410afe1a442eb85d5043a1b92a2bc21d1a3d40e61aa9038a48b086c9224bed88262fb452c545587820dea426c84d1d1d49162dc852b0c5a4912a29c03b1f2d4cee3488ae2909b4cec3d6884ca8a340d441b544f9a760a043488a88a71f4e3c86848718b7621c4888458b8b1606929c7c807271d5136326870894b300d409b944c943b291450e81a114b147fe8ff841aa89b0a04069544b81d21182a24c18b2601511e14081aca8435084069544590c64f12a21c21b21b5073e046824b039d211e2268159267611fc0968845108e1e9440394210219510610e93eaa87f3f04085543d843634425a0cb41167a0ac25a6cb4f169a0ac2a1dc03927fd50e668782191a3d50de6888219033150d63d2884509b550ce5a6821916a150c638a8d0aa85f0fbc1f68d56a85b18c46b2542b8c62104a7b1c6431ec5413634e82d3052218fc339904ca85321bc2ff542781ca05d2568c705276d289e18d81248e071bc43814a25944a2b445668587144d043e085810f00220ef4109430f86ae0c3aa12cbeb0249508e1fe906ea5c707cc0f582b0912f055444b907286270c4c0934e9b9d3618a464d43a780b60e9c97149db8502276aa10c009217d507e1408a4684ab0a6c12a53d3880213ec9e9541d84ce095614c8254a8370ecc1da8111822200441095419845217a438090c8a82f05646b75415a64a0b8c42c85c30bcd488e1149222a8270f3c263541187de374aa07c5790b513ffe27d8ffe87530ea41cb540d846e0764133540b9e06206c20a51d787fa11fc0b091d6a81328bc5198745143d501e2c290daa80b057c8a9540385a203ea9bdc55726f54fee77e8210849309249fd54018d0e1a0c2d753ff84e209d40dc53fd82a2454a9fdc24d05611a4e31d86930fdd4fe678285f909914fde0f090daa7eb3c44351866b098d4fce3c38fa0a7e31e047d0502580c207ac2b79024a087410c80853ef8442050c85a8710a7db088400f826706c642da0ebc05f03ad4fae16b91cf0022042a9f4c36304cd4f9e35685d886231b5c1ab8310a7cb12641ea4ec98d920caa763c7391d9218ac76352538442494a9f1c56713da3bfc3098f6108ba1934399536f8daa4dba9f0c22104cd3b2630f86211d9123a633b88e8a7bf016c1cd53dd8c9a1c1a9edc5b50c4217529ecc5b50c3e) (ReplayFast.packedGroup 6 0x228c07880f908ba10c4215836f0a0a26121b7c3dd098e17e48f641c58c46494441188250f7a21bc0bf904526fd05be0578c31018634bc018816f0b9617cc057808d2656102403081c516be350469e861f027211f407c843f0d66228c1888259124224ec4c589950292053c0f0837106e60dbc07f849319fe0f548c782868d6705440b48ceb01821e8c83a447d9a7a04e47fa433ba3aa22d44589124838b10240b785f3015e02346a0861f01f211f424391c5135a05a4675812b02de02bc2f98d410c3e03e423e8409011a121c8e289ad02d233ac060815116c22d7403080310b6a1c5c1ce85571e7614645988eef038a05fc3da87bb0f6e1e5c3d2886f0f020354069906b02163dd430080732006199421d8279056e1acc19d81e10016011c67f87ef008206fc31d85210a2126b6030840911460c44123893b166226b42c08587133e26a44d784fd1e511c5e05780f91e5911f66a0861f16be0f7403084092656172c2f9808d08fa04a409b812b033233ac24691c50e2e0e7428c8b310b920a6c326863f0d721af435291310a1620561b187628e2f34fc1ee85f31e9a2fb440a86fd01e24234263447d9a7e35045b08b5d00c210242f9847d073a155c83b871702fd41de204808d02a205644518ceb048e12345f7cb3123891c5e1fc861f006216d43da87bb0f6e1e5c4378781226e18042ff807320064c4c332843b038e1c6438b81e30016011c3f7863b0a46144223ecd3f0c3e2d845ae85b50b9617cc7a6847d102b0184204808d062224ec49881e117de33fc02093a688fb11241fc803102a203c40bf845d0f6a1ecc3db84290f2e20cc3c0882d226e136426e807320064c4c236866508fa1c640ed82b70016011c2c685870fde205431d4b318a3215ca34cc6430ca210ac2aa91ec82df172c06185f3011a2d8c5af8d2f0742102403093bb073215940b78129027204ac69e8ceb07ba12348e285c90c9a1ae43619131098e049409184e501924232169c64d0b9105be05780c31a5e102403083a127760e642b2856b16be2d8c34c8d3d20ee116422a80f9087e41f442f816f11460c4412582b116621a7416987210b6219dc32b416f90be05bc2788ee9166141f669e8d470a1a1b544c99229134541de69e8ff5815e16d469f83f908e6344404480f90a0a22d489f91d49e0f05fc97c88330f651a6605780c31a5e1024030808d07424eec1cc85650ad62d7c5b185cb07ba3c1c22c845501f23fd46a384fd0d313fd6204808d090e47141ee806107420e642b293bb0b9617cc3108f2d114609742e4897f0d721af44d8873f13653cb6272899e9e0f02bc2f980c31a5e1024030808d07424eec1cc856508922d7c5b18d3f07f203e47a68bed17de05fc3da87b30f4a20cc74784d909ba33ac2388713238a368497a81269b430f74030840907420e642b593bb02ce40440788ee90d3a0d9422e8da105a61d8c32180410dfa0a425f7c409011a05440ac8ceb091a049c97a91c497db34fc2f98d470a161a5c38a89a48d33217c34c86570d721202108c2f30421228635888a096630ac434e85b10ec60b4c2a6854b1f3a0a423fcc54d0ff12c1612e93c29603188c1f785b526fe17fc19f84d10e2a1fa40bf81850ff604dc1ad4ad1834206749e2499b830e05fc15d83371e0d26263f7848492cf1b641ab875092c715148fe491b9e5a498479d81bc91734654865488da852202a444c3c9098d0e3e10e838e818702ac0614877a3b24c1243ac62306a50e3e31186df279e104a1a9c04b20f9073e10c941e818702bc1a98c310186221c6a040c386a6030c1c781ce90ab2424133438f83ee2d7c5b180410a9a4864221838f025204dc095819919d6088414382df091a42d4092438f8ff2010490c8443087202bc07c8c31011a21541108875081a121c8e2887702d24c24011838f221121de0cc8d1119d6051c16b9379122921d61c18d3f08b6113448d84b3132d073e1a98d3d0be60e0c0618b5f16c6073c6a1854d027207dc0578c3101f210fc43a82210332053c36f8919252e249243ac43f02722156018801f04f203743cd8783038521460b480a68ff301041ee837c8a1f124c0b48ff486a70e0c057850f06a630dc31380f90762262a3d8c2250aa217a2287c0c306a6143a29ac8210831143e05785f307062c0c58381cf1872188c2bd83f506d2025407c8413103a206c40f88251f6e20b43de850f0f6230ca287c0af18560fd41b48623082620748a78471103e20b4411886f1f0616ec2a68041160a2c0c5808b0703ee15ec0cb808d243210e4221846708de1124225844d186a10348e287f9187a143c10b821d037a30b40c89253050e447c35e84f88a1f188c9e285d90a6a1cec28785fe8ff313f44cf47b1827210fc8ea9365030e05fc252846708de0af419b80df02c61b6c36a867b111a1ec232fc3dd2056010490c85210a86175480791aa8a6b188c9e285d90d5a197c3bd88550a691f3e311862719851b9636484a4839f153402081f7015e089484c910d246a41ec0de8fe9216a19e448480f90b82432c0c882670af210ac05181ce8dc33edc25242c7876242ca0e7c5a901ea0b1c0e746dd843230aa31cc363271918d61f18ad08187030c67f80af06a630a22fcc52124750d4e1fa81818062466a061c0c306a606022eecbdf10c64dba298c48925dd14be801916b24a1)) (q (ReplayFast.packedGroup 6 0x82c78988d30f521e3c1df82090139082e10b8479025e055413982710416081c81a8097106e0d4476484a280ef09cc4688077141d281e03b8a06a1cf3c0c780889693372ca4188899b21ce44260a8827304ee2cd459e815f024e124c5b750e7966a2cf45b383f1011e303485ac13921e9303679980991606010ca294beb85420a941398277023e2fac985499b86222ca415082a504e609dc606899b091a04a4093815102f2439c59a82a105460a5c15283f1169a2e1c11e90f50139303615182a1052e0a945a04bed844a24e25d8c27504e215440e04b2986222ca2580d0e902a22c025d6c2d714092ca6059822b07ce022c01f8be71f2e04a40218b2907660fc41f783ed16162f0c5d890a50b7e2e5483d91b9237e2ed45d686c91e3e20f42514b29807e022c7cb8043016609cc13b8c0d161642d4588920710363c0c874809917da2ca285acb0b007e022c7cb804302aa422e04c907d9e06415640d9206981b00fc0458f970086462a580c27304ee2f445808c0c9eeb102c98b4b8d83ee4ffa5bbc411017524e60fa943a8bf3208c20a4311815e3dd40558b03011a09d413b8b8d00c200b40208b45015e0a9414b808d04ea09dc5c68061005a03dc204865504e224e41d089f108ba17e44b088a30622096449a819d128924e649c8b76927b0f7c1d094649273010432282a3052e15ec352820503c224e41ba89349273078449e89390b1224ea5c6cb5720fa1044061804b16de2e1c801824f0efa1e04401881f20aa4bb4440862f0aae3be45c6507d815e2c0a816c3e321ad3dd67ba80ab272a0a8c1508297054a1e947478b409eeb40b47ba9077938e20747db90678272475282ac41116ae2dfc06192ed170e41162ab9043849e103c2df8616a05b09cc13b848d1336049c094815102fe3ee47fac821138d3dd60558b669e5b09d413b90549e1705044cd4da18062486a5f6c1511603124c093407b8286266a03bc07700f63e5a568c233257126b6060906c9337123498548b5922602444a048b19e0249623ddc22903ee152491a8327003d1e8e1f190c90dfe17a238bc2210e0a48d22a2c54521791ace133829b054e0d9a34cc1e100e519969ea8c9089a30c1c0c34007800e00348f1443ba862340a1b7c52120ce12fa0f9d14700e507ae0308409265607ac0f9836e86e71ecc0bf436fa23e0c42135c259114507163b487650d3a1c9c158416f80164c020b6c0c3015e05b4617816d02de0fbc0618031038a14bc20a800b0086001c004800d0092011c40e881b103e20948f18f830f2e1f443c087bd08e201cc1358d31056f04e47fc426b881a16d405783dd04d604a40958ce902d2048c9138d0e84d72d545ac80d301aa2b4421c8cfd133601042bd83b106f50716061816d02de00c45aa8b590c4616d40578d3308362074411881b103e20947c187970f4a21bc3c0882d0f7a3a3c67480f90a5e01cc0038009001a478c8ec8d3107ba071409b8d1f04d61ce437e92eb087203642378ad102ee0adc2c38b0084d734cc2f98d3b0a161c549db8f5f13490716311841b103614bc003800d23c6011c024881f0f0201cc41287bd105a208c437881d0f2e3e0c01883ef0b6a05fc98984d1099e2b442ff846d0b0e266a0b6c16f0c4602bc0b6826b01f20dcc0308409015e49440e2881f104a155c41687bd07320dbc1d08c3686e702bc095843b02d2309a19dc3a10ff10b4e94a832a84d705b42da80af01f230d41358c330a0a04e419d426b815e05b40b78c35160603e431183ef24a2207440f88250f4a20b43de8e8f184e0b4c61b836f025204dc21d8c2d18564914614804104d6142c4cf436f80c2102431181c502fe11f40a8831112750b4e0578c3524a220743d28e8f184e208c4378b0300c21024995862307de16d41d083990aae17fc0e287130e2a10ec6d08c3c84d70884995808d06c61bf4199832f050a046c821416d82de188c057826b01f205b41b98139025610ec0b48cec82db02bc03080f906de102431185cb0be602341ee848707aa49441b9881f025204ac21d8781105a05a40b68cf100e6078467180410cca0e7479d8519005a0b4c0674665890e1124272902d08cd17e6204920527750dbe204862307424eec1b99205087509ae0b780610812188c1f785b5015e0dbc07c92511046206c40f882510de1e0441687bd0cfa0dcc09c826b0a0a352c6a48b65116a22c4297807303c6478c580847d8aae161c96e839c84d705bc31180af06de03e41b9843b24a2207c3c0882310de206c204808d08fa09ac80191c5000e003423891e28877228c12e893102f625fa135c0610812172c2f9826b073a03c422e864d231d09ae928881f0f0201cc41287bd02a2061415d881b2006001c00691e3008e012424d8373025604dc1f786230b6a208c437867d105a155c1c6851926fe17fc19a86b104d6354c5b687e9052a1fec408835b08764ad2135c6230b6a0fbc2ff867d0b9617cc58084cd04d64bd44ba447d80c2102431185cb0be602349dd839924d23d342ab802d26fe010411b8699246e228a1b9c3ef0c4616d4928882310de19f441287bd103e1e0440e87971f0600c415c817f030e054419b88a304b2400c89b80732626253c02480470576199456882ff1e150dbe0b780610812188c2da80af07424eec1cc855724a2071440e882302523e0c437937f046e) (q (ReplayFast.packedGroup 6 0x1e124e7c9cf243d34a621f8fe122424e8a4e7cd29139d37f601d854d03fa0dfc00f90891f3d36a6018906e9a5337f469492071b5134a60558d289bfb34a497c8e9707ba206c7818e3b0fb202ac0a08da91bfa0fc48964e3b903e1e0471d80331f424c0297ccd2925f238ec019921b260302ac6d452f987c21f640948f70992f19d422349cf939e325a97ac0510e46102c857c6190c2608dc2ab90ae9f2b0fc47ca52ef87f6021478187a1001a43a296ece8f0256440a692c62326fd324e6498d24a5b30e8c02d81fd0a9a3e7c829d2f324aa0f0482952bf875e3eaa44bc81d112e206a649c0b3192515160aa89bc8a7314e42a25205807e2c426d2c56d1785324e9028199257e36946d08c92a57f02ac69248938742224a93fc033243548f6427801916213dc60188f70a47719442aa52378c263d847fe52278796179a902c0b71a4947f6019804b236301c478693f68c8319443208446a3570eac8f2519b88ba0aa4171518f81e2049a031c06301920e5c0788710a2cf0e548acceff2119451e272908ca27f3db49044fb1a4ee3ec4898c61f0aba16d41fa860095fb2bec5558ab195f62bf2556cab115562bec5564ab18e821d1439e8ab095fb1d2c57e4afb8e9a1d0c57d4aad8e821cec5564afb8e922bea892c13921ed182e30581d31661442697983a300b6191c5e45101a7321052873c41d2103207c83ec7810ead41ce0a0822b007e024a7cac41521863e52458c8b1106d40fe2908922a06b248c5f385e5098d40c699684c49ff300ec7c5837b0cea14542aa4fd38b860f2c02d925d17763f0e21583969b5b000409c80091ff1361e0a791cc9a0b124c0478dac98f3361c6828031016631e2789c2331495393e1158be69b0f3c4c6828e4f016631e490d80ab1b0d3dc621f92be912f1e9478188969e2702dc6824ec9a30a471274dc01900ca424c1be4e9586ae4cfa60bc3630ec930460b484f6981b123c24883cf08161c8c8df85eb0c261bcc8ac4bf981162a145f8cfd3173d2f961198bd58df646fa5e8c4ff23c92f26979905b24b908b609f822c93cf0f8c8b3451b83a2146c2ba49d982aa454a4ebd03f0bb50c061fd844d210248220e5c66b03950bde18082f713ce275c17789d893cf0bfc17a89e6978f2f1c552874515d52f1e3a6874115512f0e2e0851e97772fa49794bb5993618c474d4bb1890e41e47b88800973f0f748dc4b9b8272352a273c03922020202270c4e709c20f525cac551008206f25c6c3e30df246fa3ecc03d23611eb633586a282231eb43ec811096ff01842048398802f062c16b80350182005400b903096a3102c7e14b4d844a07dc2a4801e965b45f489e4275811a09d413b927e965316fc1f191b8964b0b5c1064b1b8fd21fea58bc03124012c461ef854707420df250dc28114352c2e59a815522112c0639b876093d70ecc20c49e587be151c2f3499ba0fa3c12466c13f17d50c4677e9354812f00fc1188bb080ef0c4404b8077119a02cc59a4037811600da466c077177619541528b0b166a266c5da89e5172a27ac3178623178e2f0c5cd8b01074227b422e856700662334391877f0c2a1f449d64b0185460a9403389f3811600fc7cb49eb80ee2eec59a899b176a27945ca8b0b0066022c13a8277083a207c3c0803f25b200b24f2c223007a2e324cdcb0b166a022c13a8277007e00b402189e5173618b413a827125aa2e5411193ff03820994290899a93cb3a54432499b8b7209cc13885d70baa0874364832b173d233696c884e917b01a405d420984e609dc9d04077841202cc82a8f03133601dc1f888bd164a01145808f32917b01dc104899b13ca415404583f10c9e191414b8275054a09dc466813f01ee1c3c45e8043007e00b245ecf03010a09cc13b809921d20544093847109262f945f88c170b721b7c45e87a0919b01dc46649e597d62f445ea864f0c8a09cc1388be7044e098c3878bc90dbe04ec4f589e505da27ca507c18b140f00d4a23499b841201dc78580b3119b3684588420980ee0fc459e9109011e2fac09488cd06e501de1f8807704122d9c1dfd0e720a908260aa83f1010a082409580c1140e11e48369073001a1ea47808821077e20dc4cd8418806f00dc7964a07a26a02cc59249b99f6e0fc4042812f08f210643f6899b8b9a128a104cc1101160fc4060913520da2cb402880371e5a2fe203bc2a1054a04040b88077041244d40598b2c841308240599135162d08261048939828a234e1138be6841302cc10448cf831600d4834420982aa0fc410482d716363ccc3c78fb9115304ac0bf420982aa09cc1048b1b1e661e2c3d288a9025626e2454c1290182042a104c12d043a26e40488a0480ef0a84152810102e2055420882a3052e2dfc1048b4d00ee02ea104c2a1054a0a8c14b8b4d05420a94080817102aa10444548209017522a614b82a501f622a2104c20904422d140c5803520d22d5c02d94528413055449c8b450436281a04bc31105460a8414b82a504e609c4594899b020205c459a8b4d07e205545bb820900ee08a43828331065604a41a88097030608dc3d988cf119b3c0c606407796a20b5c03b420997da2d140aa83f105420a5c15282a3169a04041398b67025e082446982d716a208a44668a0691a728144dc820b84520532104c47902aa0a8414b82a505462d3404382732866) (ReplayFast.packedGroup 6 0x186a601c143232d2fae22a839c97c3100424783d497970e7c859406580ca15bc1cc4b419fb6104a59ec40f09592c2e216844681c7038c07d47f9875e1fe2581c5b9043a3fea57ec0450a5d2a0e3169070895b12cc25684bd1fa129262df931e948716d430f8f72895f11142574a1b8b7e14145a8850c84d309a419b8f09050512a625a84a88eab1d548de49f385961a821b3c3451ff90d061b392990682048a141c66106060a0a4dfc66b25c919b633690b081e703cc8fa48cd8856290a08cc42f0232033a32ad3f51ebe17b2329c6df278d193e10c94488c8b43641f285512132461425e92c089bf10e481f414584660514382903086eb0fc41f78cde8543030488242978456423a13bc1f7003d09d63a58749135d09ce139827709262a0a138c7231ea903de06093a2806f01dc01b8b5f016203da104c3ad07560a8c14b804106ea081432940f780ee00dc5af80f7073e2d5c59a83f7075a2c0c5858da881ef01dc01b8b5f07ae0a8c1508297054a02c459a80f726ca2dbc05c8b0302f24b6c58582090f162d043d2847f20d503de03b8037161601dc01b8b5f07ae03dc1bd803b16062cd4022801916ce09cc13b8271027249e41ff90f70f6a109c1cb8b6f0f4a137c2729075024e2cf2138cb0b166a2d5c85a915281ef19543228446806f02ac01b89f305460a940598066806f00fc13a80f7016e2f8401b88cd0332086410e8bdb012e301a01bc03f04ea2e9c01b8b1f226a2f2a07bc2710c9e00fc13a803705420a5c15280b701222e9c5f58bcb02e203dc09581551219193e01f8275006e0a8414b82a5016e2e9c5ff8f0b149109c601f8275006e193c322827304e2126c4df8be7016e2bf40cc8a1b012e4ffc3878265149d2bf65d382a1052e0a9409f8a49979605c407b81551251286e5ed8037163e00fc151829704e206645248c071622081460181e1143529260cc849b0c9e191413885cb0dbe1c3c1408a48937f126c01f82750c9e191415082a5044e08ac38780b7012206645d38c0717d604ec36f8bcb02e226fa3bbc81b138d0426042821b03161ddc084876f0f161f4c04c8107239d2ad65568afd1569517e1ec93648ca715ec329864505460a5c1cf86a50aea28d2a25c3ab0a8e16aa885c81d24993bf677e920293f3213c00c83a113da0f142e3837b06fa10ac81141098fa2062c8a7876d0212473a4fbc54f2215270e4fc89c30b1e27da7adcf5b025e338c10d8cf2a88f0d1439946498c92111aa22cf030f2915160978544937f05544df43d387a600b2a1ec48d0912033aa12c3df070126f6265944b137928e624684be90b7216c51c541387ce179a444c3c111114dde0c986569fcf0f041e184f695e701942039376832306440de4af1878a504a567cfe703312b2e1e0839895934f7c1cb84071e752b1e2a485b090b7216c5678589159928f603f82c894732b2c56385831591047ea12811e946b28d451e8af314722bc24fdc6231db126f64de89fb09aa280a9d1c031087e4e8aa1dc6911451226644090c324110dce0aa889906e50c060af847306013e1e0af90b525b50d361e784f91f0e18341a684ff0e6150de2e383d4a28345048b8c15f08e60fc43c5881d108a02748b88418a86b2104a19c7bd02fd17362e688949fab13fc7ea52e982be43dc974817ea3bb021478187a1013211c48ee543187ee482497a8449079e41e29fbcf61237942be02883f7215d41b634f8f290cce179a7c7c5bf07ca0504246822b1f1e43842f649b987e20554836809900261e2c781881b1371145e28b802ca7eb1af439753eba07a271432b867903813cd679a82409e3b02342078f1ca7cb14342875061a0c2105244dc2cb27e9222e25c83230e19197632e889b1bf2222a0d7c03300d5069e0d78005034d4c363d287d127d53f0616b930d03163f048e7484787e6211a8fece2102be35da7d8c23d1f613d0631f8f4095172a2c1768aa693af3edc7c189d695df07848fe4a3b80664fda407cfbd0425192e1f9880e8a3b166c30a4195832a1944325851d27c928e62c28a38946f057c0aa8e1e946b28d45778a370afe28ea577c58d0b0e2bba8f7d1ef0cf528d62c785830b1228d2741c3ff07a90e4e7a6802d072603cc2304e2b993638ac16b8e82a8530584520510ba2ae442aa13c1111081507e09787b9a20a0554001817f0f723e829f8d15716394f561f883bea79f49c490353bb8b7e102c85d53a5825e3f729d0c3df24b94e762109426a3c7478c9ce4d29818211e40188d28a73351149284f7182723dc29cacfc7173d4e3601893f110754dfe10d9048a6db057c0bf536589f64d862008426a62f094c77a5313892e1254811530b84fe0a04982c337155d47be8f78632a12f0d3484b4a6f8e8a2bb2185c30b05fa29ba57dc3c907961b1a557c35b1eb2226a539c2ef060e0bfc5394aab955a2aac57d8aaea603273c67d821b1a194bfe14d82ad01f94be64e3917d21d1442601d9108a5bb43a48be841a97770f7c5dd527580760e8c02d8080a0e7056496e4aad8e262ab20f6c3e720e5075e0f681d69d8f18bc7635235811e4bfa51fc1d3147d2f961f38be4a28f102c9d2511d844a48d27e4c0f1228d03b6076911c980f01dc60344af895e3f223bbc0890eed18161fc8604a4bf04dc93a521f8062497a89bc031226d0a1e9b082869d2f1af41ea4e3b8eea))))) (q (q (q (ReplayFast.packedGroup 6 0x534e89e917d24a1416682c881ca487148492154d1903a3edca4554cf8b7e4bd2a66d1f51245532e7e884af098d53261f08f1d12c612242458be922c54e5e9cb8b02a8cb1b141735249802a492282cc7970f8241629b9c7c126e5084610893c6a66f40ac1ee840f011a0df41bd8543167a12bc99b541390764fde3cc80d6a70f18b463c50d5a1aa042a4b1c5bf07ce3c74207808b16524e1c4b18563282642849fb9464a98f1bf48d354c58c5e1b5c94788808d0b1a1c34249898d5a2622a61c227149553062df840f208647a42b19386a97f1c8ca5954bd84323bf23acc78721bd184610c8a0e80df012c40d881f218252cc3c083c90816184435a806f03b2099c3ac9446a9770ec45fc54b9a1f613e2a5bc3b1150952d61a287592379502ea059202962f08f458b54b380963c0c401920326f64bb2a58d11f221d21561128b4d223a07dc1278854a9531224221922e8907121c241515b8316086c2dc915b26a91b96491843907ce2f9c2f781290dc9518e1ef8f19237e0234127840f20863c748fa86b91e5e2fa4156829b054e125496e538ba2d6271a9c3c5bf081e02341f1946321554d5e36f85d91f6a4e5a932c22b04a13bf611e8efd209147460de801f032619e432b426fa27634fa136c26d04de1daa2cec679295107360e6859d1e5d41ae11e8a00863f2f9c18f892293d725f40bd891c90cf023c24b914a893f19d47f743a7874e49948e1900718423d1493a43b5a3a241aa161c43f28b50a2e21c925483ab1b5431780dd087207542ec83b5077a10647ec849e83ab219c7c68f23104627ac24f40dd8c5e248c290938b2761035e06e800301ad06d616181b5051507460e881d500591cce7fe8e970e65485e1f59216a5bb05d488752c18b021322121c3f724da454c782815d048547de3168c07113247dc06f92c09d373e0c95b439587fe0f5c1cf83971d360e52960c33d04850a0e1818282a2df0fac447916ea18709743b14f59a5ba17d60af85f487130fac90990c307112f6e0598d3695a33b5c754855d1db91de67ca8d548dc702cc663467b98ce32e49ea8c508cc301dc5ed42838cc20a0c3bc86e2827f04fc56842bd8cb60af47ac867aa1231ad43339090a523342410c8d1aa443117c07884f68c6f00c49c3458f8b8618da0f3c58f03cd19161149290812f025c3224d2987ce4b02564c05b15910c2e183830a95631d145584133826634a285cc3f326ad3f562008fd48a7b14f485c51938a9a48827ffc4032375222e1ec8ffe8ebf1d7c445425187be464a0ebc25103ad1d76333875ca00f0eb48034065880e0192826c299209907169e581c4a5eb0fdc97a531180024c42997c21b265d4f8e20393e2a68f188c9a34fd3878a3f4a606c3c31819402ea00900a9bfb0ebc6fe503587ba40d25d8c4fd176152be01880d2a82b0f8ca0a4fc580663f127e7c12b1f9d4e0e1b49382a66b0f3c99a54ad827606daa55c319113913ae1a784eaa9530b0c1474283856a0a0a883c449220d51063d287d12881529e781880327f15296781913ca94719e41485081a102484a557c2b5155d5286860881aa93f10340469437892250da4fbc3df13ed52760f790868753016c1d4549b90363c0ca4a8a00a9330c449015497a27a344aa49d4931a9d525611e8d12a9273c2468954919052119aa47c03b0786123c7c58c9706f53fe61e28ff8a91b023c246902ca89b190ca26548b88f204cc7f054898b7e100c30c54879f724cfaa42d03110394c3e9878d32a8570fb4a155483a90215c29b1c13726c552062019171a2e23cbc309475d8eba27ca52eca5b14c21d0452e547fa3ea0f7c1be547d8d222b022d7c2030b5d515602d93df24c600ec07488cd28a951ee2ba85770a321cb42058618a8f309345a853f3a5964fcc406526f87d6119c937841493db0e844f64fbb87ea3eeaa3bc4bd20fd3d667ac946ca6c704e46914057811e015c9b154758162030a608c493081a3042a39c0e901ca13e2a38c3af074615d2a37ca850c82416a809c5e5202551b619a835a8cd319a42f444c5890e1312335c66b13e5443e88780a6a8d70b2c3d641d38d0e074c158546993b2511487551718c26074c30c45f787be15442f54585957e28842c28abc8beb11cc1f8808522e247642fb85f5013a4a1c26d546787e2225c20c41e9866a071c15d81e8a8cb16fc30946378dce179a299c5330c6e14da803c03b200d518e4b18f1ca89308bc2f44f2d89161ae4263464795c62b943a48aa287a30f7492e8443088a4bcc02d83a300760f241e8848b260e3cb43238656a7ff3ca49699218a7470f7401d83af24820dec29d854b0886403c38184c4911b1574446930ea66f110c8079336a60f1a2434383948a6314c498353658d2211b2972c43908dd147e1ee84890916408c1bc844507920f3c80785650a3e00941cc52c5808240ac2a688a524324ae6807929988863f1c8e245e3853a0a640bc45df8bbe178c1ea51f5a2ae4eea8d3c48709fa2ec425f519d8b72086c2eb5105877a175285ac13f11a53ebe35c8faea1630f9404941e7838e079a845c3d706f141d62df83db20d941c61f8908aa0633edc3f691a70945406e11592b898df02ac6be80b703320fc40598c6f008a462a7fdc03323393dce2498120821300d406081089e1711cc9624f09847a086c80d4da9a30a4282603d15322fa) (ReplayFast.packedGroup 6 0x7543af8c7919b63fec0578c368ebf544ca87829703aa484c1d7939104060fac20a881d0fa23334667821b26aa08dc98282eb0dbe04ec11a8a57139629543af8266a60b0fac20a88250f7a207c416881d1f6e04e421f879f02fe061c237914926094f96a838126a72302bc909c29703aa484c6128ffb1999484ea89950f052e07541f583692a2a093c9098c29082a207440d87d110664f949c88c26a7cb3edc1b4812f08f23fcc85c93b90b6630d45a88c3ca7234f9461a847327214f96207816909264cbc6155213849e0fac1b49213103a206c40192ed0be2155c224901d0c2a16cc7f98ffb082233e4671808923b2340c39193e4aa2b10440618c3b1ff63422a89c29703aa335ca8980af1865544e7fd8d00aa1f0a5c0ea950f19b954460768126aa1f341c7fd80af1871543685a8c6eaa1316e410e900ca0831b7c20c881d1f6e3e0c8205507817a00d415b4f9182723e42a82c53b00ee104482f840b0b8e3e9c24f90fca9fb20744128fb70f2e1ef4a19c4a523c3035c1818186a10350cc4124f9185021e7a523c0a91b11278e523809113c53dce4ec81551ee5075605981d49647004450341d59646478484094fd1f22541c85a81d51e12494440e8f830ca631fa0ead0b507d6075410f86df0276481c830881d087240fc4eb500d8dbe00fc1f08a8506fa10e4290900d28b5075664c8c7f043616e40ea881919365414649550780a226e4a838c691e123162a83c0511372316402889b9043616e40ea881918d6318ca82c72320cb481c832881a903302141f5836908e62064a024f91a9fa0144a839505198e42d44e794bd19111e7e21f8f910f3e035aa83c0950cf5541685a89cf22a232fc644821907c21044249905f081616cc903881b29c24192a7ecc7b07d601444dc8c57216a31bc9b3c13b0dbe10fc83051e19646467c8f093668ca7087c32954ed8822030c62051e187d653b48f054f3849e1a12a76d4f329d953e609c8fe09f5b1b7c7d654f39f6e0fac1b485b91fe602ac61f90b505863112a76c0ab188553a60558c528cff19fc3408384a22b11d488a537b815631029b3d19f1c6702ac6284b278872516a591d3671c663fec65c920716462c9c1f5881d103620943e08f030f7a2764782926d18c242d46488c85043e04dc140818b006a4dec0c351eb881647ac7d254df8822102c0e1877d2966430439183cf29bd525e02890169c6701441f58369082231d472b92f91caa38cc72c840b240e206c40194b3218217c439185b3089214348ee4e33a9a638ca9b3d3671ff64fe60558c4aa6cf02ac6c1530b8186331a596c5bd0fd90a5e14b8b2d016602bc8698cdb07be4c2ca7e8d5ca61702bc0598cdb240e42fe40d8f03217d441e18c8266965b0a5c8838b2d186e012c909881b10064bb42ab930b1aba16fc8218cdb25f243042058d52a617484c40d8f030822030c66d90bfa27a345a596c297220e0fac59685bf217e094421f822929f230b285fc5bf0096484c40d880325da155c8218ffb1006333485f94e8965b0fac208930b1876030c6158415165a3092985c4112426206c7818ffb1a12030c666913d19f1441e03b808b04560f9c88380ab1e3249948cf8b2b189e47d402892f91979441e1f58411220e31e41d8841510363c0c40180ab1ff6331462793f92471441e11583eb007e151c609cbe7284a17a4607c129071310e4a764297852e02cc0578cd700a20e246a7921310363c0ca4b429788220a5c6808c33006641440e18d490efa1e04401881f25da10742ab8c0f1a9e16fc20590432182335a607c0c3294e335a14bc077011608ac1f382971e32499463c8c0f196e00cc82891f51da10a5e208829718f23b6465b8033018654140e195091b910a5e055930b00a20a5c65d8c75007e151ca128c85087252f489e8c910f1642d43cb94f2852f08ac1f5950700664d9c01f854720f6509414b85e9163a19c48a881c3083a41bc3be815102aa200ca538e1d2412304c76a90b5220e4cd2a85c1c32a13540420e55079cb22c5c719530b845637346258d83007e151c5f3804b00665094094806d08721dfc3c187810f2e3ee4417881f01ae05fc0c3846f17be4c2a982c27f26090e262df838919ae53bc40d92128713410c2ab83889e37102c35c8f1aaa0b32dc0259016aa07400ca80d4a70ef953fe8028c4aa9fb45449ea8d5321ca33c2585c54f161553ee40d841ca9f304ec83086c913c953de140843f01ad53d614080d6a9e73184a78c03521d52f0e2b18bc2a9df014497c90c1081635229b9c18b26e61dfa78dc40b23d23c6c1ea51d38276474c44a54ed8d924182a75cccd00a24be4a74d0c10816340aa03c6c911293fce0438ff2917f0a0445f4dfd9fd237f22bec57d280d539e01d81f529c90d264f3834906e236a27ddc0511f750d261ef83491f1553961ee82252132154422191850bde1bb48e854e384424fa2377c2290dde46faa50d4a1240d538639194df8a1a223a844c3af040600ec2a681bd24aa06fc1109088a9bb1a1c34185aca9b72fa485054d9887250927dec5b926aa3ef477d54d78e4614127b9d30d0f150c4e24983131ee53eee11e85bb1f75438658e90e0a6f707a40d250a38432412277dc62d1df5162e2c58a0ea0cb3c94401906526f6132242ec85d21454e5e3169396a1c70f940a080cd21c55356222854b1245)) (q (ReplayFast.packedGroup 6 0x20cc0b58ffb01ba02ac62690b9187e42d46be416b81ba31e432e83af150a10e40b589dd889a49ba32ec3eb082a207c3c0900526f502a606e83e501160fac03b8411015219748a889f51dc63064a6a8a37197e0ebc9208a850a7610e42218035201e195ca348fc71c420f540a089dd13b528de04a8033038641bc3bf815102aa47f43cb8141216a4c2c38849f5a2a200fc1f5841124ca3c4c64989f5016632f24fac06900660ec48378a3701f205049be49dda7461c0c371c2df0a161c7c57d465d98f249948a88e5a8153037403b86e30cba27747718dd522be02a466149dd807e037403b84111e2627d45238dcf1b4e11344238d750282123481a8445257604dc140829113b9291e03b841101522caca6449f580d2457c60a8dce8cbb037403b86e31ff6499405594d507ca01dc2088dd1177e314422683af24822a1429d92e108864aec6bb8657156e260c0a086a90a1612c49a58d21280627d439c8abb14f62ae409b865c8dc731e4371913b14aa434c52346e39cb6292c6c240dd87ca022c03b848708162e6460d8b15007e530c7fd9207103a206c3e08f031006223c4ec9153241213f40a884491f4e13e45fc84af113a486499c852101ba4e446f886e31bf50376208818d18d6087c36b80dc962b022c243807718f200fca6a9391298631bc6d08c6d162a08749ca813708863dcc8718c5698372e6403b8c1b184600fca6180b301162ca42438cc319122cbca6a818b006a41a49ca8c670886438a611cb9918360144042808b08162ca424383eb06d201dc2088069006600fca6189cf038641bc3bf877d0f0605444018fb91f4e48245fc844907623a546114c1b81162ca4243807718f22f74a6a8bf9272a0ebc2218c7b226a37a485a90e29733306c5cc8ffb007e02aca6180b31af94e461d7820328022fe26becc4f01f253546be4e85820e22a25ccc07718f2467c9bd80af075e2e645fc4c1b81162ca403b841127223a146ea8c1b17f202a41d84e8581162ca403b8ffb29d202bc74254e981162ca47194e85875e2efc5fc4c238906022c59484871d0a308ca6a818b272a1db422180bd086d4e460458b2901563622087c7a50fa2043a84fc5bf213d41967eb8fc4982b3054a644a5598f6310458a8962949716fc4b1840f23d1194e02b865314aa292c8328f091ff6481c40d8f0313b202cc31180f9007e321c62c94d5028242d4940829118fe098c7a1506581660144a69852f18d9292e0598a55149600fc7fd841101f2030c62794d5298635f662282911983087c14081371169292e52a85b50c460f9463c8875007e53b49208521015249449cc881d104a085c7c187bd17ce292c2ea812909a235f252aca5520ca3fec0598cc08ebf1d7c9034cc1a2a2481c660881d1036121c3cb8f0313b2454c6348151028242d40909285193141960289207103e1e048018efd816631f252aca551ff602cca744a5587d6362c20a881f0f0240140548c7c8dc7086c507465380ae194c52a86e320ca02cc028917d007e3bf45259281139e319c4ec80c10f1643ee3cb8a589dfb085c77e8c8893b7273c148813713b541968328ee5806243ea371c3eb1cbe454477284870dc600cc7d0877f20de1e5c0a881551c5a050485a81212617273c942c0bd14b1484e10b8efca0cb02cc63d4a5580ae194c208906514aa02cc8cc81ed18f20ec46328a85006a10e4a344a5594aa45f601990fb9f4245aca855065a0ca02cc8cc8cc4a0cb0fac52a803320de05548cc81ed1c5129568cc8c78944312cc491475fa2fa2762329c6530ebe3fec51080b318a1288620880af2615266e3cb8fc48ebf194c2088d890186397a329c653015602cc8cc8c4e8ca708ac03480f907ca10448cc83b1007e2f9c1bd84b313090a5e2a3852683ab121c20683d482d702a46c2411f9bd6030c6b3405788220a5c0ea875f24264e44329951500ae14147fd8051133645448388c3516e22db468a815b0436354c10183af144229540f482631539015e02889b921f6124c2059515133608dc942872316a216cc02b8d170436419202bc99b046e102c249928516a20f14391809500ee546401d8203075e5004436951b0c2a08d4895924106f60d8c02b903b204654143b1842f02d60ca418d811ea50b10442869285240d546e10182670c2a0d941af85692256015c15855199ff60fac615821b0b724a3c8328723187943ee2089151240e33bc40d840b1e06200c8608f0509920f3c11b8557111e43ec30a5517877a4ee2a8ac051137210446719151240e340c40d94e188164f9624993059e06200c4478f050992143411b85571df1194e3af921327220a5c0ea86532a293d6610f86df0276275a329cf5924a220747c1865326093d6602889b929c23d642498d1b240e062c10d85b920e220740a887970fa2084c16a93e4aa2b3424a89d4d319f13d6602883691eb23c242dc88191aad3d6668d8f591a294a3e31786d5251e1062a87cc3b1e1230aaa70ccf51e1233929c8c75f052e0754208939122a2481c6a4881b08163c0c40189d922a6482467681510892124ca49d4e109f10c461888f04a7230a5c0ea8d012426524c3af52138ebe014414b81d51a9a356c6838ffb187200ec1d7921322a2481c9ea90711aaa206c67981510816124c86083c5248254141bd52139ac2295e903881b1e0644f468c475f852e) (q (ReplayFast.packedGroup 6 0x492c20a881f0f021eea46bc43f29f921d60558dcb249637222b0cfd721d508c602b85610462235c43a89db13ba494440e881b1f6e3c0c782913d046e27d468b81f5008215341d7837f0872516c686822127d204e48a48d1c93eb494440d8f03227a188c1a98c2a93bb015c6ae919f0a9a30ec0fe813913ba34ac110801f04f21e7a4eec3af0a9a495421c813907d61b7c83049db93b621d666b8cdf19b649442a6881d1f6e1e5c43a8c25075e07f492a843928b63344110801f027209e406b49db9a9e534c68948d791ae0f844ed805113ba26e44fa862324a2207440d8fb71f063c0c89e8df1045a23d473249f58166469466249dd9db2188c0598353196d276e1f083eb06d2375c6e48623268e10646ba881d045a3edc7c18da711eb0abc26f945a91af0fac20883e10a9a4afc7d583050872235c02888f51372105440e881b103e3edc781878128b63c1411b89db29a6088c0fb87d9031a04a485a93e9229237da4edd2bf07c2400c0bb48f5a57e23d431194d306a6321247ad19f1975235e2a683e1060a10e47d592bf07d6104446b8415103a3edca2d934d11ea188c0c690b506a630fa47acd79216a36aa46bd2bf1b9a21d462542318ac2015c1f5823111ae357466d90bf0829235e46b8d6114ae337246bc411148d196e8028c24846308c432d8dd500a202cc8d28cc284630fac95f8231082a206c40f8f030f021a4c3dd8051227a400c64447bba57e4014628469387d6105440f8781200a331a32dd0b3016610441d842318a9a00f411890d9223a2d340fb87bb12124a7c0c8941c8be317a437990c88ac31584055841102da467c0578c3a8ac302ac208919f0ac2030c6ae45618822158451b45af88ee0a0a2b0c41121a6030c61d42af8dbe44147d640dd87d6105440e8fb728b6207c4168139229203743cf417798d208b464c40dd82ee11ba02bc3eb00ee015c05480dd0ac2105440e881b1f063c0c1578c7916f63fec1ee8c37015e336c8a889d922a6354c6788151090e102c447808f20be200425785b31a2e357c906821b0c5e3f92157c3eb00ae02a406e8561082a207c416881b100617c4157865b07ba3fec349803b075e0dec21c88310992155c237868b0b5d20c64ee8cd8855f0fac20a881b1e06121c20583dd16ee00ec1d7924106f60abc59c93fd1f4d0abe221854b0a76102c03b8bf10cae3f1c47587290c3212c412c88f511de174c46b42ab855e0aac0b88fa68be30fac02b80a901ba158420a881b1066200c03b808d081e17c441880af1ff6103c1f58415103620cc401881d0fa230d422690b9070a309c2ab848d18564d54997823702a21374389861490630f745a48d03259642e46148ce300760ebc920848d06f6152c94c45f1811a01dc2f880af1ff60fac20a88250f7a20743e883691856062c10d914f26aa473c11b82d526663a1461345f187ba2d245f8919f13ea30a22b0c5611ab60f8c2f88cdb22a2354c872875f19e117c61f1808d1e3a2ca42468d5325c233c22b0c077082215842f888bd0d26434c66e8813a2a23552349cc3522a2309232dcccd0ca7454468145f180ee10442f883dd1ff6291c5c18cdd1a3230e40c5803b075e49041bd854b088600d483490ff19e517c65238d068ac3023420794c11706341c1ee85611aaa457c61c803b075e49041bd854b167a12bc9d189da8ac30f745c18095011a2fc42b089f502d515860468b8317e2103c1ee8d1903160224a4f83eb06d2012c01981c30efe1df43b688030be2112412780bd090e2e0c21b90232432006406080a702d233ca0b5cc39184a023459440dd8152015c06e816b0ac2120466d94d31a2d158606e8057015205ac31183eb082a208c43785b50cfa207c416881b10063c0c40e8f8306d2194c349808500a245444ec920909924e0c225856114aa0f742da8623093600ec1d7924106f6148421c85d50d5a204c01a826d08de196c4184a559ff6543a349cffb07ba120461292410a424e64346c21b199d194e240951319991206208816c82d70fac20a881f105a206c401881d0fa21e5c03b8b8b1a1235747fd83dd187600ec1d7924106f614ec2a58439006a403c237846721d61a2c2268cf51aae05ac66f84c90aae16ba0b5c169081a4cbc68d40dd8152015c03b80dd22a205ac6b08b8316fa2e046ad8d071aaa45f41ee8c3900760ebc920837b0a76152c21c844320461aa43298d6309fa1ba42408721157e097456285fb14c9194e1f58bdf1036207c7818803105a454c782926d24121324237815d047e112c2b0868d0d2505ae8a8805100ee0f8c0b58a550ca62dec6a98a7b1abe279c37c91850bda484c68b4a7ba17e2f7a329d17d00a2434c2a3865294ab31e48698ee5185105ae04a841102d602ea329d325185a52f461540dd8152015c20880dd0ca629546b080c319b929562088a550186336c66c90d322be309252ac16b1aae457c61d46538822194c66d8cdd148f434c05d46538822194c51bc0c31ac127d601d83af06f5194e0578487011a10341f183d500ee10440618b8b1aba30ec8c293230096279c69590031aca0d5ca43878282d7434c6ae40dd882234240618ccc8153015c32980dd015205ac8a892071ff6207440d87971e0627648a981510166318c0a090b50e224a14649416ba2a2481c40f87810eae02cc63b40a9816602a41f584151036) (ReplayFast.packedGroup 6 0x1bc1c181cf00d207244288411146e06448108e26946f073c0258851039201bc8018031240208dc3c18fb904464a0c04a8a37139e389c0fb826706a24cfa037c383039e012c03481c910a21044054857b00de00c480188870efe37ac3cb87c1007e458c0f094c30a4237fc53fc28114b227d600881aa80df0e0c054857b039e01a403b81c910a210440378de917ae00d40f082fb133752ec710406f870602a40e781c910a20f94045822b165216fc8df8b8d006201bc87789e11c491d7e10c8aee839f07240e780b3015630fa0e7c8510392022c02881cf0166319c4fa92f92366318c5948c68839f02cc42881c9070602a41f28c67045631640e78c69063f189c46741cf98ae3c642df91bf171a19bc9458c6b0522316c31881ce8393467c42889390ebe02ac0598c43063e1d7c05580b3188a2c24586821d05ae072430d881d000a1f440b791b28393214418f875f133602ac0598c4516122c341f58383189e06442f981c8933702cc1c180a90c36207c3c0881d0f8202ac62189db1882086c2958a0e83931054002c2d7043a16e4095881d10361f44986929d0426055c0a981c9000a3cdc13e925e90bb3f2c45444bd8b72086c77d431f8166214458a84bd10ba15ec20883831c660c7c21c94b690bb04ac06089d9226a21743c68f03197e201c40d92772412278466384490906332225ecb150af621442088383016600fc57d91630156530c2a782910ebe12f453f804b2006221c3bf8d8b133636aa53fc57b070649842088c53188229fc62244bd90a22c543af803f298608ac5f380ab0706104457d80c101660f940458b29237e2e3425e8a85031a2c9c025900320e61dfc87d8d84964f313462a863123fd29fe140855d076229fa58ac85107ca10441c18057007a02ac0598afb0ebe31446ea831f0a9a415a57dc0b32332408255dc99f00fe2afa55cc54d17e20e0251bc08b1652492c6ba8f951c3d27d61c18c6524960642428c0b310a121d6416846e90a30e0c06e817710a2186c316881b103e3c0c3c080ab29fe27641a98c6090a30e0c06e807707c205dc04588751c3631841158887015638746b890a510a23c6243ac38301ba01dc01f83e102ee022c2088875044602ac3ec814b13ea41cc89a88871b8e372c5d78dcd23ea28da4fac57b07060b1c65c48cf8aba3eea43ac38301ba01dc0bb887502ee0e0c06e8077011602ac4679073063e44d44438dc70872372c5d794cd1b99233e63a88cf27f121d60458c851cfa2f8c839831f110e39e421c94cd1cfd1dce028877284e319b413847738ede1dcc1de925a82ef0fac2088369070627d41f080dd016610542bd881d1f6e3e0c0558ab91576215431688750b7249148a78471233e30fc62b932900a241c4a69889902ee0544224840b09f21c8c8b18c6b0a424f5a43ac62d10e92aee8cf8c66957302ac1f58415103a02cc4fa836908f24f5455c914f233e310a55cd19f0cf529ee01a876e93eb0fac1c18a7b01ba105440d8803233e08ac055807701660f9c0458c3f1626014497c927713ea31a48fa8f1894f708ac1f383eb06d2021c23c8be70252521420a4a658706037233bc6771245295ea68841494ab00d48c04a47a9a2105a51bc5bf0cda102c2f783d5064e1c04247937703811dbe09880c1010e062c16b876f0f4e3fda42ec05110b927d60598c6293bb0fac88049db98de437c62249b9843228ea42ac62d11e921466308de528ba318470e8de517a600cc8fa81e105f6385a336c40b286d064e24883d4832300f4941854d044607dc13b81bd032219b40c9940e903310344284561a16212cc4a4431f809600c42b0900284630d4c62240dd80ae08c418f89db0716037405790a51a2e336c6ad85b900a226e440c8cf11aa6124c2058411240e4c1440d40dd8a9a0ebc869924124aa0f041e28439015e52840cb80dd19b90e2e02b8231063e1044878838a8f77102c24990fc8717015c118831f0716467c61b438b87d6105402b8231063e207c3c0865b00ae08c418f89db0f76153440d8803103a3edc1f583690822103c0fb824f10aa155c9768c2b011216e48a791d91fe611c461a8c2702d24ccc77a802300863fa4090838b29564e7a42ac24f03ee153480e85a90b560f149f68305164e06323ddc81f0f02015c118831f0cb6207c416881b1006015c118831f03ee215461c92ed0aae40742a687ba93b7015c118831f13b6335c4ee8c3320aa335c6a5854d24820f14a7749dd80ae08c418f89db19ae481ca4b8cd693b702bc02b8231063e352c1f58c33082a15340fb881b103e200c41692ed0aae40743ddc5a9078a1a2c9728304863f02cc18f87bb13ba0fac4fa89db082a01444dc8411103e1e0451b83b12a1128de51b90b52006325251bd00318c927d64ee805113ea469464349f5863e276c3dd49dd863e1eec05980ab13b6467c62749db8a9a248c21c819701b921d61a98c58863f1eec43a805125f202cc18f8ed1196e0d4c3178edb0e4652cc82a487590ea02ac6e44875a57e02ac8cf8c4a8f771eec43a89dd07d6276c0288415103e1e0480180b3198527763dd831f87d6153420a881b1e063c1411b822303ee09dc18f826690eb21d476b83e700a24be476890e50ebe386243ad24b257e32e48a88ed30062537a3ddc3eb10ea02ac3dd8dd513b716fc86c85512132303c69447bb87d6)))) (q (q (ReplayFast.packedGroup 6 0x337a120c61b1036200c411886f103a3e0c31683eb0aba49dc2da91b3099a4f643fb91310bfe0154366833f0e3a1f7c120475f9336015c3af8c391a9a02bc66e88550c4e18c46b08d630ef22206400848302a2112489f915290ab015c0578cdd10aa358402b8051273635542058487133615ec440889922de208c40d844909fa210c7818d6322a62764348815119e60f7401d93ff09f2417c3898ff90e9e1d4c03f827490ab015c0578cdd10a301448d9899a8ebf266c3af899b0c5a14ac30d881d1f064674411877503be206c4018057102f205c44c84c90d02157c5a591f6902f266c316852b0c3620747c1919d00ae30ac4cd862d0a56186c40e8f83233a015c0578cce83bf077c34a85968ebf186c411877510de20747c1881b0a5618b41f5855d271e16d48d992b727b244c480c85ff000e087c348868f0d620cfc8f8871c899b186c40d8803104621bc31683eb0aba16d48d990cd0bfe133400341a987d64e6c226841d0016000440e881b103e1f04401882d03520e14290857f08ca483a396c80324121124781915302a2102ca4946d18da2205a349c6230c52358a32ed13b19b107c620681f1040252c21afc35f276916167ca8c3489d31c4c71c438b8cf2111a145c6f30bcd08b63178412831b4c4c917902281331484145406f8786123c811924080af026401f805704464a040374057813200fca61838307ca022c20880570af601bc246928103da02cc13080ab22c63d041d88a85088a416c28a851307aa2894352829905c64ce42f184e90b0905de2079337023e0ec206cc4b113c9026605980d914ca05dc04c80ab031a4fe46e590a5110e37320c6c0d9070629942bd8411058e01445328177013232e43af80312006525c3be89e121de3b7ca5f8ed282ef02cc04c838310a2037430d881d1f0618b42bd8411216a0d4c6488c850b7208747f29162813302cc0c680d908220e0c055838b0af605dc8cf8099058e314204cc41107d60e0c20a881b1006467c781857b280a014404c920924ee054422482c707c208b403b808b08220e0c3498b2f197e124c336840b09f2458c44e903d04630334093418d81660f8406c83eb08220e0c1c5861b0c5a05dc40e881b045a3edc7c18f031006215405587d9031a08c40948a85280a014404c889924ee10e46498151089245242498c9b233e3264136c40b123d072639686188357125409240db88e649c420d40d9816629940e480db01b201bc0558c4b22da437ca2e81e11b961dfc6e683e704561e5c3e08f190a4200d485a8be71b4604a414089f5295d036e06c8a650356072405983eb070601bc20a881f0f02437c40e87971f6e42d42bd803f07c238cc80d822b025202ac4ed8035050209b462986272366157400480db0872248c2a7926105222a3a136d0e5237e501c62641c981b202cc32e41ab94ca036403783eb0c3618b440e8fb71f0623d40d59245216a02ac6c641ab94ca186c40e8f8300de18b47db88f52a19064601890ee81b303641c180dd00a201bc01f8191039209b43af90b50166406c09481ab236632ea0d5c03500a2221c3ab81e11d321dfc14087970f82487c06b8011087240fc0d5475f8af60e0c76e8ad10c4e3eec73e426d8392064401f83e107060374028806f1f2a42d43af826c83a30744a3841cf850200d40e747bb806a1d5c0f092bc8ebf4394059822b20363c646498cb50252148401a828104ff1d5c0f0877f243e1f044fa426d80de03640c881c9216a0e0c06e89cf006a0a0473e818b0432481c0e7c81d10361f0440181a52582281a0e4c19107c203641c180dd00de395c0e48e5521ca396444380b318e9072602894050f1a1e04059900318e9064606c838301ba014403783eb20e2105497c91b302a2208c40d881f1086200c3c09209089206447fd90b503923e440598c98839342d41c180dd02a2208c421881f0f0211240c883e11f22324c87289ce832301448d983e1200642d46378efd0392396c0c88493081618c427c87231cc1072605990e518ed064672d8493081613e4389872312ce398206cc38301ba014431692170abe2264224861b10461dd440e87c10f2e3e0c6038151103646cc97c806f0822064406c8e590f7639520c8c06f216a014431692170abe186c4118775103a1f043cb8f831f6e226440d91b310aa0364637406f87d6072403780ab0166060461f411fa05622942a692b9070102a69228c5880df01448d2806f00a20724428838301664be463180a918d246cc0c88c6481530f940598b13007a01dc0458411070652ec5898ab880df014403781c90706047c054861b0c5a46cc40e88231036226490b8deb1f061e5c3e087750abe036208fc05100de072442883830be602a497c861b0c5a301c40e88231036209444c921702a23e0c3cb87c10eea1ef42af803f298603646ef8de710023a546f640d98d023c0c028808506d200d4295826d233a090c13f81df0356165c008846301b101be0e4885108220e0c037811f01562bec6bb411f80de073c0e488510822266c584875f023e51740558d78961302ac6bb4a37850208640d2475f87ca08ac2df8f19015635a498f85211ace1d7c6b5499b8706015a037c1cf03922144208838300de28dc4cd8afb110e38b24cdca370af60e0c0e7806900ee0724428841116122f5c01890ef13352c26852806e946f) (ReplayFast.packedGroup 6 0x105440f882d20e205740ad881d170a2e2404283690afa346a2d7c26d039e01441c180dd00ae1aa41c185af01b909b60e780510706037402b84110c764be41368d4d1a92186c603881b02aa5384676426d870603740e783eb082a206c40184c90abe156c33f881f105a2074028907102ba056c02b863b25f202141b4826d1aaa2db468a857d894e453c23a84eb087909b60e783eb082a206c40184c90aae48242248f031e0a08dc02893d500ae18ec208836908163be4396850d0926477467985b919c9073e1c180dd00ae0fac2be8cd7082a20743cb81cf00ae15f466b875119ba0fac20a88250f7a207c416881d1f6e015c09c843f02fe3f848a48467106205442388ce1089209b23a8c38301ba015c2be8cd70b5f172c1f58415104a1ef440f882d103a3edc0bd8197027210fc3cf8fe1030e418495a85ae8afb467c2be471d818613322bec38301ba15ec0bd8057082202bc2be83b101f218b44c546d382721282354d1b31a9d1a5631686311ac514a636d85290ba918ee852817a8b0b0f8c84f4583811a0f740208b0702ed160639490ae8aff015c2c2457d876242cc61c448b88f24e4a228d251103e1e048028057184a534c615438585be048a1a4c44321310906a7390208417121c76441df803a48420c9c5c3032505ee0b5805702f630a4025899b0482341c80b861a82f7266c02b816b0482341c30d881b10063c0c4118843103a3e0c7db862d16922d1410581df1a0602bc6668051180e47044ec889909920544954823719c611242ab861d0e261c8c685817b1a021a443a9874f07ba2fc41ab86c925d633ea0bdc6d50e9e1d442bf817b2a2e1752120d19f0416015c0b585bf07d6105440d94eb00ae05ac0578c2883bf05ac02b89c710363c0ca0281de841705ac4cd80571a1246d48d98c2900a2077e0578ccc8353062c51b416b933605ac96690de82d7266c1f5824102d6105440d881f1e06200c41681a903be082c78284c9046e114424d841114362aea105c1a9015e015c66781a9015e015c12081df0b7e266c0b583df041618c4670864519a20fac20a881b100620743e887c1031608641a48cd921ca3dd4665823716490d261f5844d13ba0e14000857c841700ec1ef8057015e2ce41f58415103a126c03b83690916336420590e51996021c23c812f0692232c105903089170e0c1f58415103620cc401849b0822132c239844d13ba14141c284d715b6010c47d85570e2603b422d8615005a19448aa41df933605ac1f58415103e20b440d8803091613240ef84518b0610f621f846e83bf266c0b583eb082a206c401848b24ee015c12081a91e06454c782833d2412114422584c90ab6157c1ef87c3010a20741b481df094e346a0efcb89082a207c41688230eea13ac2c081df0ee2214c21e846e8b0313ac29092e5241913ae34a868f0375129e23b8b2c891706a4057899b02d60fac20a881d0f2e015c0e7c1cf19bd0d261ef8fb71fe64d342d984392176455c90641cf9b5a46ca0d4c16b07d6105440d88030482015c1ef81a91876073c61a90e514ae309a0e7c05707d611347ca8385208a30920d4c99b07d6105440d880300ae49dca3a8c2482d709044cd857b00ae10441c181a918660ec40b581cf18760d2461a8b29299e006c61e93ff0d2223ca1a4cf9502d5073e4cd80570aba189c7dd8c2a82d706a41c18411133615ec1d88057048230cc1f18b070b9601dc61281cf1e3a05ac2458489186a116c2268ab7094e2fa41bc41cf811a06a41c18411133615ec1d88057048230cc61d855d0c4e4e3c61a840d090e42ec2e08571159906a612081a9039e266c02b88511a9e0d243188d51299e3e546a443498b7e014402b939b1a92102c86094fa839f0f8c4cd8057069216fc98f85810c62073c59490e5299e102c67b8c9b1a3a42bc0aa82d7113a1ca446f84eb11a1073e1a485bf263e266c8a880571a2a062c649821907d6073c20a4581869216fc98f899b00a2015c9cd841d103643042058c931a2a08640c581ce86930f8c03b899b00ae0d243138631171635948a88d5709fa279c22291850c8a4284695829106e20a0453e434980a2021403b899b00ae0fac1b4939b00760d24243841d103a208c40d881f0eea3c0c401882d22a63c1493692772412132419e87c317162e24224844b0ab6157c2c08d65256a10e422094250a42077c12187ef14aa18ec05e86a922d1160627e8aba869301444cd80572366355a0d4c2411336015c1c180af19ae0f8c0d486270c62133467085bf0df22e3484f8645199e469c10b852119a2062c66c80350502281c09b87bf0f8a200c3cd9420835309040578057069216fc98f8ccf19a208640d48cd91652236447d826309fa23941ab8ce08353266c20e881b100620743e0821907d611340d483850b02283a1a4c057015e2ce403b899b0af60e0c266855d271e33641a48ce10d221074411881f0eea20b480c8521241e10e495a46cba34e3382120c99b00ae1d7c1208c39015e337402891b31ac2481c7ca881b1aaa3c0c40191531e0a4824264815101be08dc19e84490896155c2ad855f0c3a1c4c3918d630d2218c40578cdd240e208c4218b8116fa1d3c3a986d30d96214c1ac87708c3b102c27c83cf0c3909063af899b00ae18b430d852b103a208c40d8f830eea200c8ce81df0482205a266cc3b015e)) (q (ReplayFast.packedGroup 6 0x47a41ef9043011a47d41ac822d1e5e0ab414d92dc863f0f7c78c4243935a378a0cac499032a10d4016424180a60904121831e86a74b9449142438482090c11590a506a50d56025876e8487090466d83550486333401a8441184a078486f877f0f820d4c1148cd126ea333a220c053017233521acc08f1fc60f52120c2410162014c0558d4284830d5412180ab070602c4057805318623504688803119fe437c0f0818b0efe1f040d28281048208a40cc4355842e014c1c1824304820c7c1a9c03700a60f7c2df8f19237e14842a7853f06a6022c5f380b3016e3c6c0948dbf189236046de803121be07843bf81f30f2e1f040ac8d6f216a29fc0cc43538b7e0f7c01b805306d20e0c66a8b3919b6333405c9481184a1ad402590df17d21dfc32e85bf21ca2f848fc808314aa333a120c03701560904821868728c5090e02990a5063e4294121431f99ba02dc6e04243815609060588d42845b0a9c7978f6082f718b44fd4107a05600dc2a89021069208940fb88b920f503762a8822c80af15346fe405380ae104402980950176014c02880dd02f6015c3fc8241020e534c8d98d16820f014c02b80dd02f61fe4028824125f207d4083849b00ee0fac1b48b89170a2e2c6ae92070c5a301c90b855f1132207440d882502a2056c0ae815508963e0c78187bd19ea048c695933f06aa090c3f785b9229e08749f384848483015c06e817b0ff2014c028810700ee090418f91b31ab50c7e3fc94e716f60c7c5a742419716539c6b041818baa0156183933e80a7041c06e817b00ae09040c08cdf00a6336c3fc845080a7015c083818119be0904928881f105a206c40188230eea21bc40e85b50c462ccc59b817b008203741f5855d226246cc86685ff067e002c02a8053000e112c35883530a42148c90c84eb25c90d4e2c883178a2213aa0c0c10700ae0fac20881810e39090606e83dd02f601dc02b841107060c5c59c8cdd213246148418240862f05ec020810701ba01dc02b84110706030c0578b8b1ac240840fb94e4845b1c14a24417787c64bea08fc21d199d041e06e817b00ae0fac083811f00a205dc0f287f9231615fa0f2d1511aa505de0bb811f00a203740bd902b008201dc02b83eb0706121c0f288a50ff2153490c8443176208b4317918b187908b6205805107d6105c8e0881b046e3c0c4019153241213240a884490aae3e9c7ef861c83cb041c02b8b7b02ee047c06e817b205601dc1f588811abe08b440d8f03100627649048cf10892073a0bbc11f012a03740bd81070c76015c2088d5b0ff202ea08fc0dd07ba05ec020807700ae10441c181770ff2153490c843903ca0c5c046840f0b06047c02589dd16e50c5e02b883083cb03740bd804102ee153490c8443114a015c03b863b020e07941ee902b07062ec418b862f19c22e3ca4f8656862f03740bd81770ff2015c1f58417103e1e0432d80dd02f605dc1f5805700ee105c40f8781070610443fc90050b0505de02b817b00ee037408383dd008210441c18cdb16f60234057817683cb0f740208b8319ba356c046840f023d041e31d80dd093601dc0bd805707d60da4083805103ca0c5c316861b180e4be444c9217103a20940a8815b02ba05545b88b6d16e6157c7c187bd19de0d4c61a844b03ea34542dc914f0246324c10e933f0bb20d544c44123891a0f74020822102864fbc38881230a8600ac06682df27d50c5e02b881283cb03740bd902b020e014431d849b00ee015c1f583690996121c440840b0d2a079430d8c072382226490b881d104605440aa823708921a042ab855b10863e9c30e8713039e2cec67b8ce50d22112c8a7874f0d5a1b4440841cf890e0f740e741e581ba041c440848707ba05ec815863b00ee015c5c18d6313c2206c781880313b248246798449039f023c87f8bf1245d041e31d80570afa3374667810719b22ccc59b847a820f03742be80570c763374667861b103a3e0c1ee85b90c5a0e0c0838cd1043a176436486d70d95041e0bd822101ba15f402b83eb0c763374667861b103a3e0c1ee80410b720da404487ed08e220943de87970c5a15ec1a98c2503ea073c014808f254e06e4665852104f24a5409588a90baa035c0c38151020e1b2421c8801098e338418b88e0839f015c06e83eb02f615f431d8cdd199e186c40e8f830c5a0d4c1ee902b0b720da404487ed08e220943de881f105a208c3ba8b3316722cdc03b819717e24e540e783050852338429092b50d22175422085910b2e1b24356855b0abe131c3bd81290f96061c1ac81e48afb05ec31d80dd00ae0fac046840f015e1cb4020902b0ea2186c40e881b100619fc2be862d06a63e0c31683eb06d230b42d78c2a8afb18b406e817b00ae0e0c1a9902b081e023403b8c35160e4b842be8c268ea30f74020808d00ee10441c18b8302ed1cb6057808d02f618ec06e807700ae10441c1872d173e16cc354868917062d3c5a98483043a53145c7472d80ae18ec03b80dd011a073c34a80af02f610441c186a906a62c1a354c08d07ba01040bb45af843a453c2388077238a16cc2e285d70a42486495c8aff16e611ec5a7457d891a050c8e285c51f8e4ae4066843722520482136c7390a15073e2058487090613f437e86891fa103761c180dd039e014402b85af04da46cc6b0862d242e157c2ad83eb1a9e) (q (ReplayFast.packedGroup 6 0x13a4019851107da132c04684070b7e093c4518e39069e0f7c85d873308e219141218d23108a344c3e081a88cb7491c6a544e984fe144433f8d4884ff196c13f4243849e090c451427f8a2213a413f808d080e16fc12792470c32228c3308d5289af112426b427f89d2144434081e1011a101c2df824f04fe228c30c834f02a20f7c85d84ef1ffa1914649813b03e51a0628884e900fa196c61a867f811a101c2df824f11461864330c4ef2175196e28884e90a0711cc1f6824f1146090c4248ff489d313a428885030cb648f46d08cda8cb70f7c32d8cd921ca04cc665465b83c200cc1f8918723cd140e288923d09d200cc281921b19b5140e4e3881f0f0220743e084cb07be00cc2df81e10896479c005865b0c8a140c670465b99a228dc66744e980fa30942748c3507be43949ea8c2689d301f42748c248c3b1bcc32b856d0c2d13a603e8511247a30dc1ef84cb0b7e13a461e85038c621a44836850315c513a691e8c3707be0fc42df8645185a13a4615458384524892288c51100fa090461782411a6201dc30e8d33263209045ad808d07be47d478c8217045209842c1461d84fe34d41f685bf20f6279411486c91a3e04ec961889484ff11cc1f6824f0896010c4e38ef504fe206a288c07d0482144230dc1e123cd1796022844a8a2330bc6d08cd288974e2c78f407d815e02cc03e41b59a821a446a3407d836a144403e948d0bca186a0dac07d036a112c330861c889701f452481b50bca066403e8b290a2252342258147117d06d603e8a490a2201f4a4683e300b649741d184431de2051c77581b48c372924567454582aa15140488a0885ef1a3c6fc882680fb02cc2f28511238e350432d807d006e186a03ec51107be49741d191c70fce05340da928900fa270a0dac5e50332144420383a3260e016c77883df25e614fc92e803b24ea06d41308265006e46fc17b86bb093d196e2df8511080e023c02d83df28a6196c85d45e58166179232ec7b50f661e9478191da8cb74bcc1d193071fc5187632d85108bcb14442f2861d00ee196e203948d090e0aac1f1925d25e61114221853f0cae1bb439491bf04b238e230ec5110bca0f8c02d925d07460f442218ef1205a3bac45645e580ee186c28885e500ee187231dcdad24051876203805b0b7e0f7c01d925d25e60e8c682853f1de24c1c3f3814d093e51fc463850d14361b9c12c91be8bcb144428283a311d6179230dc511080e016c1ef925d25e60e8c29f8ef1260e1bbc24f45e5880e16fc1ef925d25e62c2c85d45af87be0d64979458b826e05fa2c1c2411a3e34ec1ab8d31027616fc12c82630b06102c8728619029a13844f745839a760d5c69886d90a1234cc5538a1f23a617940d08aa08a23434c12080b30a22160c5248d2f19a633a49ea8d308b070904059851119fa334c68f8ce9006a0a040aa925f0f6a22a2288c511016609046978a49011e02cc120858309264eea2c1cd3120ee34ca2bed43919f9144612080b31a5e09040598cfd0b7e0f7c225905f0a22334c1ef8241016616fc2be906d0a1634d4a278d1e8afb343c68f8d31026e16142be85210c2115fe09b8d1e8afb1f147dc855fa6da34ca288c5230a21156e0ca849908622bca2a0c4731fb6106a23dc0c108f5148e1f683f11b65144668f8cfd1a1e34d42748d3289d711cc09e8b40819f193406741ff8b7e102c60683d4836b07fc0da90c7284913a609e8473087e47545a0883f0f8e12160c58219050200d42c5447b9162522a225c3df052219e42a7920c86ab0b7c196426f8bd22c7489942418b7e014c01b826f011602cc05583e704563c648df866f0896492c01e85410482530c78d8b8d1f1e06641aa8dbd1b8a35bc1ab8fce889709bc1f380ab0166022c02983690b7e11ec120931f23723e3c0cc83551b0231246de8d911ade00cc025844a86ab014c028835488f74994137444b88fe1dba1aac44b0f161e343d2878120064c52137d0a50b7e09bc98f824104520942137c05306aa11ec12083df21a643941378c3088f70d5404780530b7e0f8c24691b91e3a34fc8a88cd486ab014c675847b00a606641b48cff1a22121469e8035015e11e41aa8c3088f716fc1f1847b237202340298199090b021c1b48cff1a22335401a80c105ae062c10c877288f700dc1c1848508f610d6127840f1c720f8c78e808d0b7e10d42c285e70e6612ac1a7942500323bd2242c037298211ee0298cd500a606641b4805119fe34fc688847f14f51146119928a86cf0f241b3861887730ee4479444181e6118213fc8330487103c0a880a309d2136a120c053048609fc65580311d7216fc2e582411a7a110472581e121be1df4860840b05f63ada220c3e7045646fc78c866f011600c45ff85bf0a823c6c8778eb684ff090c02980b31a790346068876a848700dc1ef844100a2014c1218c051a82022c1158f1923ea44947604243806e110422890a507be01441fb805304fe090c242822b08f63c62242c9ad19d511ee02883f700a600d44d68ceb18be2f3c04591f521de383213fd0a507be014402990e508f600fc11590b520363c640cc81290a4201440298485050209fc8928cac84ff00d413f4485a24a393223dd1251a7d114602980b307be01441fb89ad19d643941808d3e8897014402990e913b23832220c5cb048110d6207824f0b7e) (ReplayFast.packedGroup 6 0x7fe120844b018a009c0b081a98b7e114403b8a4b01162ca47c781a909d2057c8bb4161818a29242258241004e03140b0807d18e202ac7c78d7f226a37820b0c0c51492112c01380c500fa09040458b2907ce02ac7c7822b237e05cc11d8ca118ba311c0b081fe847700cc11d81e103520bec274d0731ad9112e0138077018a06ee04583e721ae101c59485bf045646fc8f48b8d215215b491b40c5804e090406281bb0466112c72084e904a231e2274cbe51c922f641198077011616fc4f0881d1f6e1e9401f86e5027e47d46f08e8f1c85112e01381bb046601dc1068194886f10fc2a041bb848203140dd807d18e2009c0558d7f008a01dc06392f91c8510d636282e2837706ec0138be7080e0c7c1f380770b7e47a41ac814a837708ac01340c580ee03140dd828b804e08cc106c3e70b7e022c20583d5091e3c648f489f68377009c0628be5046601f4120820d03763284654828b04a2328a145c631083600fc40e813f0f4a3a3c62e420d804e03145f28233048206ec1068ea51d5a0a2c1288ea6851750ac13dc81f0f021a62106c027018a08cc12881bb004e0314120820c84773abc8398e04841b08cc5f3812907ce02ac8df86c90a46105440e881f1f6e1e0444a861a8377009c0628077032b022c1f390d7080e2f9411985bf0dde46fc8f492370e0215b48568657007e10b40898391150903160a680c500ee009c03e8241032a327c063824100fa009c65081bb188d08160b9815f03ff31746468c8104323d1c5d641bb87ce08ac8df86c908e62f9c09493ce832b01dc0138195018f0f9c2df808b08160f54336822b23d2031a0d4cdb322fe380a0cac02707ce08ac78c8241018a05340ca92650a42148c0d486111b1e39b42f28e6a83531f1c2fc41959b3e324c022844b24ca3a220a6c0ab004d04d69ea8c64818f07fc063411d8f324c42089c4070ab5031e2f58f5726590316013807d018a101c2df91e90456031c04583e721ae01dc20385bf23d208ac99686b90bd619bc38581ff093210c4579842d1c9e04a436480ab08e200fc542819500860e4430b8613046e1c4c08983f124061e2c3c78fb71092128c6308cb502c2136a089cc3f189a056427840c787ce031c2f540c5804e393c094923d004e022c1f390d700ee101c2df91e904564cb435c85eb0cde1c2c0ff80ab0d92044c24c843115e610b4019852108e200fc542819500860e4430b8237240204740628d711b26368c3df8219275d0476251883b1e461e044108f1f138e160a089c5bf23d2031e03b8358818b37246c989b91b45027e1a791bc804f009c04f8cfe804f090404f8d2f247a027c03e8c31018a35040f08033004e027c66a807d291a33ac5b18c3116be18740638d3e818b009c01b8510804f101c04f807d0b7e00dc8f48c311a8200cc0f083df018a085c78c853f0a9e044c8fa9157004e344410c819917aa1bbc0da906d0cae23cc22a81a88227027c2df8407006e47a41ef8f1906b233ac03e8c311a7e044c66a80c782c20fec52040c5813e0f7c03e8c311a8207840198d3d080e16fc8f4811d09d2417c66a8ceb018e03148f340c787be00dc2df822917aa3c640da906d11b647d2062c77f0fa21f043d2877d03c200cc5ae8b61033204d4688818b05ae28ec9d79259034a084c2968525047208ec06280c704f606ea08ec09f00fa30c46a081e11a7e044c66a83fb03c200cc08e942919d504761ef8033080e16fc8f4803706b23c641148d1123ce4dcc0cc411387be027c69e84070b7e47a401b807d011a0184821824f1e3a3bd42b7856d1c720d3c39986450332047409d8d11022633ac0ba814d05ae0a7410289c082270f7c08941bb8b7a06ea0d4c371086d044e1ac828b2159027e120809f0d1e33f204fc07d048210d4617843500fa01dc0d48511184a0fc45248c2d291a309c5838c2b0316086416b861d186a058423f8503046e08343ea87d70f521e440898009013d140ea468c27149230b403b840718560b5c58385bf0c2e38e42b68ef70a0640bc4684503880e0f8c2df850321ad187652485bf1652121c32d8661004e153c29f928d0c3a1bb49b54435835201dc34784352982090466980330cfe43bc699467f84822d6c03b85bf1652006c014867e886b1a3c1208d35086a334c0f0803323ce1dfc3e081a91492343c2be93751a3d10d634781a900ee023459484348d1f1a3c03e80ba8d1f06a403b85108d0301cc8b589e08cff27942a386ff0dda48645e191828c3700cc6d9861b1d5d198632d8b29004e101c2df91e91c72185c394856d0a9e187232dcb290052009c20385bf23d20f8c2f386ff0dda369430ec4870cae115422184368b0748f46e74511880e16fc8f483e3011a410c78e856d0a07122485e854f215506a603e81a9185206a468081a90a0636846664503848206a467e85030352090467e867f1a0513a620384e889e30fb47b5841489df1bec3b244e9849e3c7445184ef1c7109fe1678582848713c41ce41a98a2201f413f8c330352335c1f8804509d2090c6a4804507e200cc5b5840700ee16fc0f08f1f14821df43c081611e06207c676809b2856023c11b8d5121760f7c1ac9145092e125430e4243808a0fc412184e99a963ddc11b940a848701141f88f1f0efa1e04781881f013608dc7ba89e11aa106a613f85110cb601f413f8c3303c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1abc389834705961afc2f5426d828a1ce400b86290c622ed413685e51ebe0c8c6ae81ed059d0c8e31486310e722ed41ab85bd064617dc52e8c7904323a022dec7390b7a21f47a5875d18f2502453b819d1aba08ac52845e58e7219ac9c085e48cd718c4314873904661b9476c866b0dce2bb43a38aea8dcf1cf43a08ae88cd719ac4f9854f26391b9611983ed07be1ce423986d90276128c4808aed120620dc3a087a115d216cc4f986d18a9e179a365c73915ce4e047af85e48d5f1ce4357443184c610c235fc73904c61abe21885e58bca08ea356d2911a551a8618a867f864617e602992b31a720e842fc461ba7ea3d7c4f2432384c6058218ac263046708cc5378aa6828b1ce400b8229028a0c5438a850b0c350c560a283df0e72005c1148655062a142c33f431580a605141ef8739002e08a432a850911f223f418a907b0b6621dc75583a1157d0c561148a5b0e720c8c1b0825d04ca29a451785eb068e0c8418a8a87221a2a5c0ce82071c6d17ae4f98f650a9e17a2191c7390862058438086a1029b0b444cf41458e72005c3148631029a4c8c0a28d5c829b18c43148017029a42d40598053059e48147558e090266329a167d0731c51053639c850907be005c1148655029a0d443a5874502c22bb47c089a4829b1ce428483df002e08a432a85eb0c6218a41148d5d20f6151c2f4814d04ff04e46a7414d84fe0c8c959814c84ff1c04114873902c227bc13f86830d460c7416793350146099a2f5c7390a12005c1ef87390452195435685eb0a8e17a419192b31eba0532356c62907be1ce4114865502c208cc5288aa70e021a7c78890b70a8e0a7414c925314ee2a840ba81a3142205646f5427f9e22095413f46958bc242aa347cfb910422f7a33fc2290e0a4cb41f18739097e0d1ca3584308cd30d5c36c934e85eb2a6c17a8a8c8897112c0b98a16836f057c96d90f3036d186e39c861b15ce0d447af92a1047619a41334661802e351232dc65514c1191e9958bfc8c3b4fd439786bf07a90516285814489af334467d90491a1905161f1814488ff1024030871507da206c23f8605106608dc2ab88a323be0e7223fc40900c218a41fc87151046206c302886f1066155c80f839d077a135a08ec28108fe1dbc16b81311fee04743d3461b95ce4e045514617a50e475a2fbd0990bee1adc83f45f9957e2a743a28ac4853f0a7c8e481b28bd718c43148d5c886b10d479f808f07a9179639a872f053218fc35045bda5a64262129c3c1244d072620782530391160e99593a884834de412043c9879248da1b3c3cf06cd129e04484a683a300ec0e8406f892201ba2b7c08914a9156e5f694e68a8b122487143f587ea223215ec749057914b6243948e84671d2c119405783fa015a24fc689093d149610d8fbc8a4741d400b448f891e445a0ffc5c703fd032e24780ca82d7065c0b5451f80824faa288c49b1eb5140e289948284d30ad413444f1854e51ea1e5c3a10a3d0d361e5834c89d3086c7e0445787463f4a065c0cb08ad07ee85b8f1103f6007a24ccc931e1606621c5cac1153a1d0c56241df8716077a228c45b1341112e0af9416868f2b8c1a38ae488632b9c572873f15450f9e3b494d70ec50e4600e9352868f1cec57342fb9efe0482145cff10331090644e83471e7d08ee323823b15d21d34553423b8e961d1c55242338e7a2aa2106c34f0e65081652f8a4505f229320ffc49126d506ee0b3931683671a2499041a983522a2c54c41a983520c0c17c8a90835329c41798a76832b10ac1ce4161978e2be45718743154505364ff87411405039e4f489cd05de27ba03ec07d149e0c2c53c82f51525031e5568ab515562ac43a38ab2818b43842f4407d86a229cc5274017a14a005a013c1b3253e17a200bc0171492090406380c517ea2fcc013801700fa258c073407d818a090406380270116005c5948e9f00fa327471f80331d4207840a682fb1b5d039e06281990482031c71f8e67043236bc013808b002e2ca474f83e7045646fc7c7815f1e8e38040b98bac802f005c9328026802f031c06282411d3a005c0628241018e05346d780c500fa09040638c9d008a009c1198bf3027243dc1068e9e802f031412080c71d42399c0a68daf01ce031c06282411cce3804044807d193a36bc02281991c7e3a7410c801681cf031403e8241018e327471f81e1018a090406385bf004e0f9c82f8e9f033238fc10c807d193a00cc1158f190a42436c3df8f0325b5031e01380e7018d044e198832f05821aba073c0370375031e91e80c5004e01f40738b1f022603140cc807d01ce05346248b2118e62c7c013808b07ce435c1158f19018e3f8c6568c8328ca05cc0af8feb04322812073c0c5004e0f9c01b80ab01ce392c6c08161032a43941508de282c3009c01b808b07ce101c11585bf23d23c6486b8e4f1fc6052a073c027006e039c089c28b0329039e0198027006e02ac04583e7080e08ac8df86b921ae03142df8199018e058424c8431085a00fc542811302e60e4428286170c26096c84880e721de141475b8e731c1a08642a240e781ce36fa0b0c027006e0f9c1158f19080e16fc8f4808b1fc6435a062c02700fa0904062844b02c207fc0d48c7083ff0314013816100ee292c225807d048207fc623808b165232842df845107ce3e3c1158205237d) (ReplayFast.packedGroup 6 0x80488f845c8bfb0e8449e8547039616c22f8c3df27e242ec2fe860b0a1a0e7422a89f70be117f61ef819309ea42ec27b845521961cc44fb86f30bd103165888547003a031224cc4092656023424d83df086a049485d801d019a170c8658be9070210e433c922913be126224bc8c9118a059c0b483ef0be611c424b8737140617ec2fe9178886b0b8c36184348e93154413747459b9e09ec6c247439f6e516a3a0d1431a091cfe43185d48e7b49447ec945a8e7710e425286c90f6116661d083df127a2c442a382290b320064399d08f1f865062396c3b10e591cbe6938c79002a33c2396d46f1de51c769cb8d0e8e37151c01f822b18251c2e86583588e0309842f4410d82fe1ed43db87a50f02444c08640db8daa18bc06d46ff80da48540bf46efa7ee1f4a373cce325aa339229ed193078a14f42a681f70742537460e83c1044209dc7f480ff072e19e47f745378dce101c1d093070a6d19ae4e388ed0cd51b9e20583a113da159c983845908aa27e43098f610e523ba481185aa8dcb345c3728d0e8a6f0e8444985368dcb0e842b3854d03ee16aa341c6831f591a363468ccc8db7363c96a8d7e8d9735e400b8d768d8b36e400b8db6894704e4a09945a871f20741b6cfb71f0623d200ac4790b7602249ed82190fae00543f5436b87de0e3a16cc5b508f20fbc92891e3103a206c1b6836b1f6e40dc25182d90db61b1213dc27b236d1b1636687f28d7f054493c46bb843e4102357c83720cd1a8623992ee8d0f10fc4c0468385ae509a33fc62d21cd19ae8ec881c8cc7087492446619e5606f2327c2190c9e444417993688487159c1218614877b18b41de465b8d8a0f5232ac0531a61112e1d1805b1f364f7c466844a8c931b7c1de45bd87da16f2323c0531a6918f620292628c2f185c867461b8de21c0c24f868727bd139e1d781fd0a9a30742d890b7137e139a1ded3571f6a0ef493884128bf3014c6d8436f87ba0dbc90c453387be00ec86983a324ba4bcc02d854f088e10ac29983cd072d17de93085710c820e022dec3f1282116de0298d3a830716f4580404f87f611cc787804f106e16d4977404f82be11cc787813b106e2104781883325de1ef4874926d013a136c2db8183009e1c6c19f90388bd718b455f439b8d0e0e6a2f2c3cd0a263e6a275c43f09d50a9636f80da8547014c6694067854a0a8c0338f968bc7101c9b845bd8ed20d143b0459d80a63aa22a2d2350b8a0f84203848d01164a0c815914b257215122ccc63d0c9114de4fc93e28a67016c217842b159200b2225c3c124b910c6321923a86ff04dc7a443498bc63dfa1a3c3af068e49d41a48f4507524f7c1e0859924810d2601d925d06fe0f0481d8f9a868f016c1d785a50b3e2b2c92040819e9e1674040432381f2267a190c439226d0c561d08567080e45644f6430981fe127a17acb2314b10b3e934839284bf1f1c3c2807284af1c3c79e9028846700dc112902b0629079e2a389e5230a4c720dbc233028a06dc16786ff2646066400b87390c36151c2bd85cb05ea089414883090e2a2b9c56f8a8d06422bac0b0825f04ae28cc53681a103ce1f342994321a5663c44554829905da216454d43098e72394c1408965151a2a1c7c0874115110bd61198145036e0b3c99181992332005c39c861b0a8e15ec1ef85cb0cc21c5456f865b064605849d5890905e90b3e01b854713ca17a498e91850d06465412f823a846705140db82cf0e2a005c39c861b0a8e08cc56f83090452089411581990642097c8f98a33151a068467f43218e720584554866725261c2c54686bb05da2a6a184c145036e151c00b87390c3608cc167871507be41ec32d85c306120c8401f901b124602aca3b90b508950c862a38adf0e720c847a983468643151c56f857b0e72172c191816106420d1e54681a319fd0c8e95990b715522a34776866303461f9442b85368613151c39c8b4d0bee07ec1908160859f434c330803f203602ac0948322846744742f4822903320b3c38a8ae715be2bb411987470db2097c5758e4b14664a4c0d08a8c859f08ac33041b78e72005c1848f5f059e02cc01f901b015604a40a2801706461c5422586cb216a18940cc8caf036e36fa191c017196644bc6e1431587be15441a490c88613005c167822b0bd2153c1ef87390caa0c2435789f3068d0c262f4854f07be1ce432a8309046627cc37342cf859e1c5400b86cb059e05143128d4086130f7c39c86550bd208cc576854f0e8e27cc57542cf828a1982136c3cb127a1024764414da45224f20a2c0770e72005c0a2814d21a6151c30d850b04da2b9c38a805306120b3c8cc80bb0c8e19fc52d87a306921ab2184c4310bd109b639c814d0a16005c30d814504da18a416791990d4217e40b08a5d04ca0c8c35642cf8a8e01dc1ef87391ec60b3c0b0826504c646542fb8a5d21921ab43388922859f1ce47b1854700ee0f7c341866725663e04864822b1a560d5c4be426d802e1ce430d85470bd2142c18a414d8e72005c136814d0e2a142c365414d84da051439c8017059e3d7c285814d06122b8c0b0826304ca296c517832323e62a1c0ce869118f10c8e2a890990fc6007a184c6ff0e721a7a0a6c6c90e7205340b0826304ca296c2fb8a2f23e62a1c0ce8e3d1cb20c2406d414d829a3d92167c01704da1ce428587390d96)) (q (ReplayFast.packedGroup 6 0x3cec3058b310a3200b445182ad0b9205a406744658a42163423283048b9b12046848d5d0c5a17c22ccc599006e172c1d08b7f0aca1024046932b079647144f880f90b92150432686c31aae117497080f1268a33d22ccc3a1067603e44f885411a12346c10d8945130a096499e45418c46262a21bc0370a8210446a685cd0b3210dc6a586491a0242642a884390a0a107440f8781105a01cc237858d15b919262cc8d4b086e17c60f090628b9b0f7c995840900c202340c98599086e352c20e88250f0e01cc34c81d91a02010411290990aa22e548e88f3b17d516661d089f10de617f412d88a28a8310440b68d4e89d72c5c73744999f4a08ca24bc3dd162224f400d918507a90156311841b104a1ef42da939900aa0a921cdc689073511ee3498d6088ef376c3138dd4853f08942a882330f62423c14f4475806643ba0a2c1450c4e50b20a2c4111aa605146af44539b9a189c6e444379a9e189c6a543bf99e241cc6a943b58a8e24f41d089e504a64c1c8c2438f898e22240d9900e826303040988281243d0db63ab8cdc85ef00cc40e881f104a1f443c087bd26aa08dc37f42c7825e11e410e86828007000c0049188856b40f414342a58e7e107206dc47d133900567b8801501b602ac06240db818a0a940298c4701b64f5462e40db988e0fc42088017194a42d49b38c8c809f04ec06d804e854b014c1529327018a329c6238c5d056a32943119466856b1c6c651862728cd0a960628053216a4c9c6538c8d054a3294311838f24a10a966238411216a323438d8ca3236e20743e88c8121460b1c63840e79e061d4a062c053185d00567b8801501563dc42088037018a17cc00b80e7184e01341b640e7802a01841278ef50822005c2f9803702d230d40268139086d03167b88015006e031415280e70936166461d83ef184e30dc3138a4681cf11ec61640c5882200dc7b8801508120184995808d09360314073930902d2228c12585f1054b0a9461d40e7802a00dc61d80e7054b104409ac16d1871039e24d859907de30d461b84730c4e10fc09c8b40818b30ec24d9363029e1204062816901f2228c6c3824b05c603fca2c40c59872126c0a793630936104428280c502ce028c4e98497093103161ef8409114627f4125825d04b2189c21a80c501ce325200ac037002a2ddc15a853705ee04d4627862d054a063c85a8c3f06db3ea4a4542a585ee14dc627862d0276192410e8c42826b0ad417b853706da089c85a8be702520a943168134854b14dc15283f1083220943de881f105a20747db849b0822519c21f818708de4ad425283510d1631ac1c4c6c907cd0db61f882b505ee14dc09c836d0c5a1dbc20a436d8272126c2088419103a207c4128fb71f0620b43de88f5087e4524252818708de326c36483510d160f9a17bc411002e126c17b90b50cf50bde208801718a2104400b89cf0276235c90342b598a60ad417b862d198a0e84542843906da326485a8c6908f205541da934c86db542464542f798a60fc417b90b506d90bde17b8c9886db0efc63442f798a60fc415a8cc7007e406c094836d18fa0bdc9028cc5090a322a1b6d09907121ec217bc7c71046481a15acc5307e20ad41b68c99216a519c63442b598a60fc401f8cc7240a406c662812928ce1064634881d103e42d43e0882d1932322c15a8c7d213210e4a7e42b5850208640c580350c2206942c6843c854b519c63242958b9a1a82026cc3b0a6e30e43168c36802b2ddc1f7801505d6089c85a8be702520a54026862318a2114c633404d87de0a9420c881d1f6e0bdc1f785b50832208c437867d104a1ef440d8f03103a1e5c7db9467161e013214ac22717ce04a485a82eb07de0e0c2e59205052a132c15a8627189e3194229c47902aa19740bf42b5883220747db82b505ef522c61f42b58832207c416881b1e0620747db946724da319421f8fe108ce10f495a84a508ea11dc17b8452852b481414a86270ebe313a14ac411216a4ca41138be702520f841f7849b0832207428288f911fa40c200acb7707c20fbc39d8295056a188c3e789cf18ce464c00a42b5854a0ad41b6c38f08310ad60c7946718b50a96628946718cd0a565bb873b054a0fbc24d8139056a106414a881d188a0db462842b587c217cc3e783a11de62a1429d8740852b0f8468285b307de106440e8823103620947db879710de3c0c3de867d09d62c644e7804d87de49b421f817f01ae061c8a4815d056a0d6c3fe804d052a08fc90144eb87de235c20c401598f6005464442a589d631146268c510276188c15244eb87de13ac1d08a850872150431189cf197e04f48a045418936106440e8fb70a8113ae1f787cf083220747db8f8309d515062a086650da5150609e8541094a1b7c65f44eb893613ac33294f889d723d42758cbe8e77481401f901b02520fbc20a876f0c4e1cec46b8c448edf235c64a473b807e406c09483ef08321dbc40e90991f6e1cea3b7c3ef08321dbc46b8c6e8edf206c781881d0f2e00d446b8c7f056e08f4004809a8ec3325463c90a3190d1d7e65e87771e0632f43a9c15f0ea61a823aec6452446153c865447b984e11ec61547018bfa053438047539d2228023a8d3070e15196e361865a8be316642f8474f99e641cc6aa470b87be153c38546f3874227c40788b7f0ad64cac49e85fd0856) (q (ReplayFast.packedGroup 6 0x25841408daa81c30e847798405260e2a1422190230116121c8e286b70d86038435e85b3007e530c2a58fab052214843119251103a3e0c9e285d5042e2f9c2598e931f6611647bd8171054e0d0c077830b19361a8c1c541b387423eac0868623247104366e6927f1cb1038654283e102824ce42628e8d232e3f24011819e819f033c00a8b7703661044070803700a62d6c3548cfd0066104400b80531a6e2d645aa80950be6043469983ed138e462440e881f0092011c3e8878100e607748ad8d0e821b00cc208801700a634dc1278d0f04a605440b48ce90256043417b83b30829094e208801700a634dc77a8801008634ec036916b2761079e140894081c3093c45181512656224403083dd081e02342088017006e079c0708b7d170235546ad80f90e9e12340dd8165238a16cc2e28253008240ac81292e322964ae421480cd245e0c1401684490a4206240d8828913c2421c6b1428987da207440d881f104a20cc3c0882d0f7a137426c8073200611f423681850d620ce40ed8047062d094e2088017006e079c3a7848d1122356c12788a302a24cac1ee840f011a341c14b81e10c6207cc6b18129026e273c37e94ca81c3104401b81e71122093c4518151265601841ee840f011a03e4129862d054a01048159025083a20747c180e1091a06ec0b291c522964b8c2d98443019a0c1432f802d0a1606c484340e18c5a107441287bd103e1e04410824f1146054404a85f300e606140ed81e305ca0fb400180e120e62cfc59d828885cb22a467742a5849e228c0a882530c5a0a5e20e881f0f02400c0238049104a1ef412788a302a202542f9869900e606145a38b4303c60a263d5895a84a7093c04a85f316f22dd46a983ed138e00c4001881d103e2094410918901c21f443c087bd1a2e0124039858b030a076469383510576456c9f08c7883cf093c45181510822005c0b4825303ce33ca129c08d173e17142d983dd049e228c0b4932b17e24d44448815100c2103c129862d051240ac81281eb060a52c429082a50d920e3c0a3836127c10a260a882530c5a1b9c42e841c84a733c40f3c031025622a40868fb907660fa20d9c0531a62224420880171a9a352c316824f00a634c4451815116ca2da404a85f3083a207c41288210f021ef4039817f030a076c0f181b31a9214141f6800301c21eac53440e1808e113c07041b3849e228c0b48f5c8057008c01580cd0366147a067c01516ee033c01b865505ca1044083805319fa34e40f3827b1a69079e208810700a633f469c8b5b07ba4c8c2a3857d01f2347c14082e91a761be414b90a10b1e079c129918509fa0e0400c826104b2098c82680a7051246bc4b4896f0bf6254a174c62906ae253c131897e85cb10440298d3702da34e2169cd3728ba341a0a2c44d292103ae0298d36819f2ddc00a8437019e03aa08ec3dd088a110c8c290bd238a14fc25585e681d700dc1e580eb2656120411980eb011a102499583cb01f204746ab8d091a3635740f0869925c21a043bf878119ea35943e0881f0b9a10740a184851a550476208811d0a1605144cf411d823a4cac204808d091a47148c281770b860f7437c85cd02520b4c313841d103a207c41287970f021ef480180090d3233ec0c394af060626c2169c129081231e468b8d270502086414782d305320d9421a87370ec64a544b6895f05e62572169c289128225b4131825912be228c4a982f305ca46bc2fd8a74851f10744d8881d104a1f443de864e823b0f749958409011a10441df811d04521c1429891c50b86461425f850b24460d8c2a7828f05321cdc17482d30ec50a3e352828f0ec64254195411d8c4e16649958409011a051c2e6811d08fe27822e6c3dd0df217342638f2d15e21224a6d45cd888a110c8c290bd0a7e42822ccc5f11a0504766ac8d0b1a3a33dc64d81e1006604c4006811c890335846ad86271aaa107423f88250f7a207c4168781104621bc5c08b7d285e1024030807303c611f468c86050b761c643008237114605440bf8185026e51b458d9002879703ac204808d090e471499583cb230a42644f3851902a205a42cc8d091aba12046b245998b32189c20e881f104a1e043de869902fe04ac671459999e2357c34788a88a3310240468487238a4cac03088a304b2182c1ce845513ee1e8a240c1e10d010f2e204808d090e47142d980611ac2356c1f78627083a208c40f882510de1e0441687bd00e611f43008237114605440b4817f025633ca075c3dd2656102404683a106760f2c1368b7f13e247142b280eb0b92193431f86b90d86117414e80f1051e228c12e8259065601f44e7432f9322255c2fd898a838b3d348c7845c81d7023499583a104da03e407540ef89fa217c0e240eb930a13f423d898a819f10dc01b85990b961024030808d019e50bc2e6804109023574604881f104a1e0441687bd00e60764324839d1e7600b407588a304b21982075cf3b0082054407780eb030a05fca1e8351025204dc8e28d2b0a32088419786f10b9119266ae84490c924d946b24649808240ac1ee932b081201840468f4d274e403c8e285c90c9a1ae435e845d053a03c435290c31145033e2e5932b081201840468487238a16cc2e6804109023574316841d103a207c7c1882d0c921124067464988da119c34884391aca13f432f40cf873a) (ReplayFast.packedGroup 6 0x50494087d904c631e4637802b0c5a3d0a086c037080e14dc01f94c307c202ac2f9808b1b42043481582230fb2054c316817b02ae35a46b58b910b720874256841d2486248a0abc129007e530c29b80ab01164b840ab8d8d19262e842dc939517e2107422a8923103a209424185211f061ef49ff8c9b0baa09d40c3415782ae087416b894282f751949bc902682af101c0458b9d1b2a12b45cf9395083a248c2d98455103a14842418f831b3a17520a9cd75176e365c6d38bb325c2001410e89491b9e4ec427e8dd8826308744a7410d98f231bc5cb8b931ace35ec3168005083903be01f94c30a6e02ac0458197005603e493f80ef02824a04130810d0c5a078449d410d86fe369a077c0ef25aa1a646c690651ad103be6ba8da71b2e03bc16b8281173e4de44ae40ef9b4e365c2748dce808f14dc1f0804701de088c3ec8129021a04c485a80f91b42368c6e48d93043a18b44a741319ae219fc70c410d87c2022c89a8baf1b9218b401892e10182371c336841d103a207c3cb8781295e43ac0398279087207641c8848f138903be6c1867f18f10386096815522e651043c540478a6e00cc02392d524363722023cd93150639ea001c0cf0156000a015c291088a19da001c0cf002a00ac01f841101de530c0298003008e3ad47458db9020e46640f680451c8e3ac40708e08808f014c20880471b6e041c8cc8d7f04f636d2023c053008e07b4275404780a6104489a8e07020e46646f0827b1c09000e029803f298636846dc8d9f07de000c20a881d104a00c409b8f830f2e1ef402340ef8bf2014c755803124ae39a202ac35f02e100ae0678015005501260aa90f52259011e0698289030d00ae045803707c200fc02a802b2986043407c80ef0262088c3ec928102520a7c23b89cf1bb62ee45de8dd51aee0fbc83980c1083a374440e8823103e209420284870f2e1f444378781105a1ef41ea94af200601cc0bf81870b6609f417682ff0016010c024804708fa055c1098f350c0104c601f94c30262406c0f6812902a6375c6d58d8b1af205be832869882a7054c63c8c6f1ace189c060841d103a207c41287970fa21e043de8d7b295e400c0c382d705fe05ba0a9c27b1b4e35d47e2879d0fae4f6c6cb413188ee36242f88dd4821b00fca6180f901de04c41119281053e043489a8e2c821b00c4086413181de0fc401f94c3026207b40a9803120de3e840aa877f0f0237fc6f58e290f82207c20e84851be9054e0f6803107e241bc7d0925702aa1e0440f841d0c4e37c2098c3f12986273c018906f02aa04c47738e2d1cbe078409b814125020984487413180623e843bf879707e241bc0a894c3139e495c08681410e2202f452c8e34821b01141f8806d20de1e040aa881f236e389a077c03f298646641d08fab29aa273c5428291074225844c284b10966263c186891681c30784098402b807e038401584531b92372c20e901b103a207c09487970f021a646c18321213100ae070803f07c2022c1f880ef1db23b74115901b025244bc76a8405032600c489a875720de38743bf878102a242d42498d050f82207c74c85c11cfe278420e8ee1090a396484c802b0e921ec4393922908aa13e2077c0e10062011403692570f02207c20e86271cf503861d092051f563b746e58e570066495c73e4055807e0f8407085bd021a530c077805502a6088c9408da11af241cc6e941538b7a05ec6c58dab1bae078410f8281026e000c82c841480ab00fca6183e10366088c3ec928102522bf431185b524a2208c437867d104a1ef440f882d0f0220743cb8f831036065c001807302fe061c0a98fdd1aea35ac8018055000e133c23241539b9e35cc64981db02a652bc17f82690bb106ce57e874524a220743cb8f830c4616d4a61800325c20a5c13d8c6f1ace3e4c31b417b808a486c97c80331cb903be01f94c307423eaca6a829101f21504018921b01de362a086c0e10b7a078c0bd84131036207c7818781021a094c6e692db1da904360d9810c83c70e847d58ef3150a148421c810d24a24e6440e881f042e1e5c3c08be7025244da0eec21f2731038601f808b006e132c20280e103ba530c24391c503c6088c94082b9178236846d58bc51bae35e4316841d000a366a15cc405090e0f843ec8129032e022c8e285b307de188c928882310de19f441287bd103e1e0440e87971f06000c0bf8073030e0cdc15d852f057252bc02480470fd209a43f093c71dda17520f1c03f2986078c018921b1b1636ac6eb828103c214ac10f80731e1a069a0f1c5b3007e530c928881f0f021d5c0f142a5843e3bea0f1c3ef0c464944411886f0cfa20943de881f105a1e0440e87971036000c0399003008601240238007052e07840f1847d18de2e4c2ff8601267e0cfc1ab88a0852f31e452c8da683bb05ec0ee82531b423732129c3e10fb204a40cb83ef0b6a494440e8823104a3e0c3cb886f0f7a19f412990b515fa368c001933f295e0a2618182ff278d094e92888250f7a207c3c0881d0f2e0fbc094814b05d61d5c5d58d711b92000c018852f00e605fc87594af0092011c0f1815725ad07760869251103e1e040d9c7571b0609ec6e440e1836603e41d08ef3080a4c1c54284432046022c24391c50d6e1b0c01f94c30a963eac14880e101de25844b8898f05f231ba077c0332436)))) (q (q (ReplayFast.packedGroup 6 0x16e4163404d881e093c03082431145011e431919c802b14842c68352800b0f7442789ed07420064010868906f62fc418a4003800600540028047009a02a406280530822458c29080171946329431680e10156311a070c411002e329401f94c3191a0fc407782232502320462e85b9043a038416b85d70016203a077c03f2986323409b802b18e2087c14089e2818b104400b805301f20f7465280c5044615343ec8a210ba1031601f94c3191a00ac07740a9818a02ac029841122c600fca618c8d0152041c2a7829118e20a041d880f912c1031605580c481df044463840c5a33200fca6180530153329c6238ca5191a494407c8825026e1ef40bf818702be05541a8835719423174654814109fa27aa026c003000a0312023c053193d00160018015082200dc023803f009a530c0778017015603e40028b2f139e314409b8c8901521514633815501820b5c0bf8fcd021502a64e7802b022231ea002c03f2986101c055853707c202a43ec822301164a040bd902b01f200146278c3f0c5a055a002c08b000a319462c8b1318b612b431683f10b7208744919243082d02a629b80ab007e530c01580f90152063c0888c40815300fca61802b01f20fc400280a902824a04131811d021a31bc9228c94821b04347a18281270d0476636811118fd00161f88155025605fc00287b5192a510464340a998ae02a463240ef808e00fc01b801500060134a6183e101de0cec05582230fb24a04094811d053e331c6288c670f9e0554840841c823b0f8407787d9025200fc111928101560cec09880f9007e530c92888250f7a05fc09a8155031e04746214135807e4a0462c8c5b023b087408e8561207d04762da862324a24e6440e88251f061ef40c040ef823a03bc01f94c3005603e409a8c99022231f209ac03f298600ac07c81b3026a31ec63c80ab03da189c620815318ad06ce01f94c3031e273c64a81ed0c4e316c0a9c41d02aa217209ac03f29860446140810d826e244c4b28141097202444b68941060e0bf44af8f5112b903be01f94c301de331464c8c7d191614ac08640ef8b6a494440e8f8301de063c0558c4f054a3102077d251104a1ef440e87d11f0616d41f7876101de31b46378111047a084499f40ef8a5649140774131998a314c63483f102aa001208ec03f298600ac07c919907422a140988c7b023a273a098c3a11de61484542803f298600ac07c80ef02224e6464c8c7d023b04dc14089650966244a088c21b043a31ba077cc8b18da077463f404d87c201340558537189632dc07782230fb2321409483f10822005c65c862d01f2302441287bd02fe055463090b502623242077c04d0a6e32dc0558c4b18ea0fc4208801701de32e2086c4bd0f921842077d2451909013665d804d07c2464c65b86270fb204a40558c4b083a207440d88250fa23c0c3de817f030e05540af8c61196a42d46828c910b66321411e920300160854177820e809b02ac65d8c751896013465c9205196e189c01f901b0252107440e88250fa21ef40bf815518c242d464890a31909013663a8cbb189601349288c91104a42d43de8c61019f0554454404d843e4e64290852b1de60e8465b4047800600dc0238b77049e228c0a8932b00c214dc20880170be60134067841d104a1ef4454817f030a309c09b83510376059461692e327c1033e6148c370822005c61c841d103a3e0c25e8c2a808f00dc00a80031866011c612808d160e033c61c826d186e30ec07c8627081208cc6148c2b083a20943de80ef186a0474970847f184e30f40bb86f90b9a30b4094828e81df0234583826d0a3205440b488a9184d033e61d84110b9604d203cc93d09620ed2023c09516ed001642e8c08800700540678003008e104400b85f3007e00142ce94c3139e014c09b80791c0e44d405586c480f300fca6189cf07c212340a080790fb20a44722828101f2244a002c03f07c217cc2088da101de530c029810d22c614840a980ab04461f645d28ba31b3e363c6da9281025216e410e862d1ada175c00282d710d6105c1d9811082a7043402980ab0db636d2086c053007e530c07c80ab1b3e363c10e810d044615342b08922821b00ac07c80531b3e35fc6c781370502086c45a40ef815617e2023c003019e00542038411002e022c01b83e10a6e011c08680f901de06cc2469235028217143ec807917ba054a0d9c03f0822005ca6189cf07c202ac2f9808b03661f640bd812903b637543658d9905ae4b844bb8dd109fa4ffc6ee869112f1076e208801707e201140ed8e2721ee00c43ab8e2120de1e040a8881f1002278471741db87e201220d9cd89226a37a2077c407007e530c29b83e10156104400b85f30116065c077848d246a050494085c504b21a1403c81538aaa4ae44914079888a01e426340ef8066273c20880ef1baa1b2c34c828124be1dfa077c033139e0fc483781551c4e37cc0c580ee821b14dc01f83e10156101c20880170116372c76b83f1021a395c11187d9025200c489a87571c364804877906f0f061e0485a82371da605447dc881f0cda341424989e104ae171476f81870e463be41a8826709f21d8c2d08f38821b104400b85371dae02ac6e5804507e23c7c3be8f031cfa062c8968e1b216a273c077c21905021eea023c0370a6e00fc1f080ab008e530c07780f9021a) (ReplayFast.packedGroup 6 0x2f220c7c18f0c46000c00383dd24ba00ec1d1805b0ff202049798443073600dc8118521087202cc057847b19ba341c01a81bf19e606cc4e78d19022b045485141b38dd20d8c0a18354831f000c00380b3031e000c1ee925d00760e8c02d87f901024bcc221839b006e408c29d8439015e0fbc66e8d07006a06fc6798d190366085c10c89cf0c3606020dfd0eb17f6033a0d9c23d21f221c40af85570c7a35520c7c00307ba497401d83a300b61fe404092f308860e6c01b90230a4210e405785b52732494440e88251f061e5c3de85d50d92085c0c781812602087c10e8cf8831f063c10d8ccd019e338a0c7ccf929e233920c0c14305be0cc2003c003015e001a098c54d2011045696f8610800f04540038053000602cc6984007800e04c209acd1f19fa428c6874007822a001c09a800301660a8a09ac0030166014c00190d31a6a46dc40e881b0f2e3c0c0298d0f047a18ea08ec7d100a60472003c0070263045400180e780a602cc69c4007822a001c00680531a6e0a8c928881b00a6039c6994007800602cc0038623022a03aa087c351030d001e003800d8166000a003c115021e014c669946707de106440d8f03104621bc40e87d11f06014c5ac8b551a6e343c69a85b506d608f483585291a4a480c0ae8559001600340038215094e4452087c0530262334c00183af0a9a3e2c1e183c1183a080c1f7841910363c0c411886f00a634dc68785b5047a41ac300860302a2155c389810f09f104c61f78419103a1f440298cd3023b33f4687823d26aa34da08ac1150239046e0669022822b000c0598115023614cc6b0411b8236000c0598115026214cc0014131800602bc6aa8cdd01ce206c20d85f5001a449208dc0030166046c6a7811b022a101400180b3015e01dc1d1805b073601a41ba84cd1ac2115c2d79207112e33d208dc11b023b000c05981150a66353208dc0030166045409a811b042e000c1d1805b015e43b484e8405072e112403b8cdd023a346431385bb047a356c0989089105606249e8417b8536038a09ac00301660fbc1d1805b080a0e5c22a80af022a01dc1cd811d0c52189c09a817b1ab6357c68b845707be1d44322872e82f7000c1d1805b080a3e6c08a813518423e7c1cb8459016602bc03b854703021a4a09ac627000610141d1805b072e02cc05780771f160f7c3498d5b040605ec6738f9e823b0fbc0018f9b0aae0e8c02d839b083220744118fb710de047422b93a10b5e10e49a68ce502ae4d7a08ecd1919ba16ec11e8600822b000c059811d1a9e047400180b3022a04d43118d4919ae057ca4d841a823b04d408a818f000604541d181350166047496c9251103616d420885050366039c66780890cd506ce2f58d52831f16f400180690166355c266815f027205fc3da87b31f723edc14a8534823b04d408a85bd0c461064411886f103a3e0c7db881b000604740c780b30366039c34641b39a06345425e8d52831f000c02d83a300764e642908f8b07820f1c7cd82cf072d047631185cb0006016c1d1820301663e7c08e821702a614843fb82af25464c049f482371a4a155ca2a415380b60e8c829411d8006080c2e583a3273214841a385b0822b000c08e81151a9e0454001811d026a054c001811d022a04d41ba83a300b610141cb84490236085c1108d2b208218b46ae8c1d026210e43a1882a82a7346c2dc800319be0dd41d1805b080a0e5c22c8f9b00ee172c01d8d092256086c9478d6502a618b46ae82031f3e060607d817b840610147cd85650ad60e8c02d839708aa11641cd829904aa1a74a4e85b1046a408c7ce87211029054e20c9467103a33d43cb808f2a0e00b208ac1150c460fbc2da8003080a3e6c2ab811d026a335c928882310de5254300411582a6085c08a811b80060e8c02d8405072e11647cd807703ea43b408c85130a9a4d6c2b941198746016c202839708aa0e6c01d925501fe474208ac153042e0fbc2da8623000610147cd8557023a4944411886f0bfe1c4c300833f104a1ef440e8f830746016c1cb8455026a172c01d8411225605ec0478493023200b4951850d0fee13dc2908151022a046c92a94ad24520204198930082f716d41f7862324a2208c437867d103a1e947db881b0b9614440ab80871ece122c81b820705b1055e665823d19c9046600184051f3644ac0a982170aae16d431183ef023a4944411886f0c0208dc40e8f831f6e0e8c02d839708aa11642e5803b011e00b408c92550a42308415793e92601046610b85cb000610e491480810e7a4c041b1811882a70fbc2da8623000610147cd855700ee0474928882310de17fc300833f0996177440e8f83278e1aac44f87f107464e64290925508721b7c36686c90e261f447db805b072e04d49a682db02a6135c0e5881502ad046619581190665055e6708d0b209234720a9c3a31f160f1c92a805b080a0e5c22a8f9b023a00ec0fa81df005a062479d82130a7a343209ac0af000504c61d181fd0a9a30742d88439209504761d1805b080a0e5c22a8ef3192e2a12088c0ff088e172421683d4821f072c2d6410d9e763bbc2b981bf037a0a6c33c822f0519042e16b8155021e1e2c8b9800b001250fc1094107890e102c15584fd09062004391845908aa05c493d83430ec903be31386291d6503869878d52818b0b5c10e941a8153)) (q (ReplayFast.packedGroup 6 0x1a2c1a883891a75013e0018007001602cc0408411015e352c66b86551a2618b490383a300b63bc42dc881d103e11247c1882d08ce11b421c868b0d2249546a8852106c60e242ea40478006002c0598081082200dc0578007002e00ec02383a300b6101c0328ef11ff20e6c7cd84490aae15b45e483c703b644ac079802d072610cc0278c7919b6345c10d83f10b724a3c6af836328f23e740f782b107ce015e1689274809f000c0598007015e18b40278ccd199e14ac25e852510ca08dc41a8b5101ce1642027c3f10c5a048c2094047800602cc0578647008e0fc4029807719f9011e0238cd2801b057c783400b800602cc0038081082202bc00b800b1a9a337407583a300b63bc4224816a8017000c00580b3010200dc0578007001a14dc2a680570caa490427383c504b2014c5a88b5516b2334c68f804f1a65003600180b30102001c057800d01320e8c02d8ef10892043c668816ba40e048e40f882d24e5043e00180af010202cc00686df0276043c66d811f0779043e00180af001602cc040800d01320e8c1c183f102761b7c00380030166481c830881d08723edc7c192550a42275c157821d0c5a1b9204cc09900a6347a04cc05319a6048c69a400d800e000c6a58cd71a46344c32a862d240e16e410e83a300b63bc440e881f08923e0c41685d70132119a005c00d0015011e6668ccf07d64912005c411000e005c11a80810006002c6a689cf1a0e346409d80eb04320e8c0a789ca801702042088007002e08d40018037001614dc1d782030caa05ac36f81bf00a633f4687857d008e043c29085b125261d6c50e410f8b721b7c09d8f590bb61ed4430810f1e4a4eb413340478dbe04ec0a789d0801710440038017000602bc0c28cfb1a1a002c6938cd1240e14ac0234185800602bc04081db0822001c00b818500b60e8c778803b080e3e6c895856d17920f1c1c980f31ff200dc36f813b03720e8c02d839b16a251e412481ef24ea0b440a789c30359076e6a58cd71a02344c1f89244837f1044386850d15ca18bc2db41b98e1a143456141ad98f2069e21f82810945061600180af0caa05ac0298cd31a6a33f41f8862d0d7505ae67d816b1a3d06063e4919c82470fc438e40cf8c5a18bc6af4081800600dc057800700760f74040902b03ea033c1d1805b07a24974979840724ea3bc498384430a86127c7a28ce72296219c3948299058a3dec01484f7037212c4110843503fd033e0018081016607d401b80af00a62d6c66981810442481c40d88251e061ef40678ce9024605445008185046e0d44133418180a6000c04080b30ff202bc0018411000e005c68f8d3719a6343c69a85b9043a18b4903881d104a3e0c3cb87bd0bae1764290920f087204dc8f040818822001c00b8003010204768e381b281030f740018411006e02bc003803b0102530c0298b5b19fa334c08e83af248214ec1bd854b0872110c7e3803520461c0c0df8ce921fe4edc371924e823b000c01d80812986014c67e80af19a60fc42088007002e34dc03b8d3481cf1a44670408187ba000c01b80af000e00ec04083af040649041bd854b280210e422180b300a633f468f8cd3050200d409b81bf01ae33a43cc90ff0f6e157a040c003015e014c0598411000e005c69b8cfd1a6a334c1f88077a48a343a005c9cf0c5a349a003c0770006001c0ed80e6800f01dc003800300a606b40d38007000600ec1ee80770016530c02981ad023a0ebc1bd84430872490429d803700d2133469c8b8b1a12016c30d9023006a02040df8cf50286060416f8263065906b6001803b000e002ca61807700a60772005c0030166014c03b80070006078c00581a78ff207d40bd8eb08017078c03b80530006001c1ee803b023a0ebc920837b0a4210e400180af178201a42668d61171234241ba8d2b043e04dc140803501ae1e743ca87990f8e3c0c3db81ad034e49b499f800b03d2480a0f1c07700a6000c00381dd8af607740fa8d3902f70f7492e92f324ea150c0bd41dd8af601dc0018007036634e208ec1b31d6101de029807681df43141488445241d01de001811d0166076c003807716b6156a03bc11d000e076c0778521000602bc869807703ba189c0f141dd9b6a31e473681151d1101de00180b321a601dc3138d3480ef000c05980af083a207c412882d0f7a334c03b80cf02ee33a203bc439000602cc03b90d307ba2d6c69a91850c8a4ad469d40ef81de07740f1c003016602bc88587d103c503be001920f00ee434c31380ef17ee36a20f1c13519a50776001920f016601dc1ee8705045217bc5ad918483b701dc001800707ba0e8c02d925d073646142218bbb0dda063e979853f24ba434c0bd927504c217b20bdc3a30076076c0bd8ce701d20a6c2b9844a82f7016c9ef839721260f340bd411d831e000c5ed818f0006047405980070c46493440e881b104a1f4478187bd000602bc66980cf19d2343c5ad8003015e334c0fa85b5006e08f4835920302a2002c0919457041d047600180af0166334c903811d1039063e001800707ba497497985210746016c059803b031e06cc0fa90ed03b6077447481b9042e096400180af2732356c66e8d190c4e08f453341dd8442038a0edd2691d0e2b22071c1db079a10147a28ac903f2038a0edc05b072e49a40fc8ce683670f7497991090bca) (q (ReplayFast.packedGroup 6 0x33a43609510823347ec1b58c2f1a6a34dc69d803302310dae0bd803327a61df47d0417b986e30e461e8fbf0a561a440bd40eba3f613ec200848705ea03ac079803300da1df44478d350c3e34da079cc370c3e30e2075c4fb05ea47ec0758c2f1a6a34dc0198f1f0a5603cc3bf868b0f2e1f0431c81151a3d03ae17a91fb27a61df40758c391e3e356a075cf0901d6345a17acc7919fa03ac683428b817201fa0c7c4fb098905ee4058775203103be6a9884d19e101fe03f81bf01de0d5c0bd8031067609ec1a9913d0f12070a0bdc1bf00fe0d5c1088353008a0ff411e809b0f161f449bf90a306be4c8c0cc40ef81de1fe403f40ef80fe06fc86980ee823704dc14086ef2145045610f82f481df0d7c108836b03fe0f741d7803b24820dec290854b0a76110c807865706a6086c08a90f9033205440aa835502860e1203fc1bf00fe0d5c02283fd02fa0d4a073c09b20fa1e3203fc07f03fe17cc0fa855b02f6039a03fc21104060dac0df81ff0be6046c03f80ef0e0a0d4c0c781b304f5063e1ee8457031d06ce93b8f6d227903be10881b3023501fe0cc828b07ba0844101836b03fe17cc03f86f906a6086485190f90fa6057c403830924ee279c13d9185031d01fe01d81b527fe066410880ef05022a0403f896a823706fc1fe8357008a00cc7d0877d1e06046c04d41b38366039e073827a85170844101835f036614ac10f827b00a2290a001c003051506d600181b4876b000c567439b800647ba1c7c00317990e2e0018eca8713000c5904375800630020ccc00303310dae0018b5e86cb000c6a2435f8006350a1abc00318610d560018cea86a7000c68843478006351a1a1c00318150cfe0018ba88673000c319433380063b12198c00319610cb60018e508657000c73b432780063b32190c0031a790c5e0018eba862b000c75c430d80063afa185c0031d6d0c260018d3e860f000c65642fd80063b0a17cc00319650bde0018ebc85e7000c76742e98006383a172c0031bdd0b6e0018d6e85b3000c70842d18006384a167c0031bc50b1e0018e0c858b000c70542bb8006385215cc00318bd0ad60018e00855f000c65742a58006320a151c0031ce10a5e0018e72852b000c73a428f80063642146c0031d3d0a260018c9c84fb000c71f427b800634ba13ac0031d3909b60018bf484a7000c751424d800632aa124c0031c99090e0018c72845f000c71842138006392a108c00319fd081e0018e528407000c6a041ff80062d8a0fec0031b8507e60018dbc83df000c6df41e9800636020f1c0031b7507760018ba683b7000c6d741d3800631220dfc00319a906e60018dc0835b000c6e241858b6a0ff411e821d05ae4fec04d417da0061df411e888482d7101424383d482a7190418441238a56045208dc003047a344208cc69101e5043e93b90d119b103ce0f0852b00e238ec2cb40eb81d63ec46128593199903ae615859319f1039e0018d411a8633547d88d1081cb04eca7b40d382fa2fec06940cf849a13c49e0409999ae353c6988fb11a250206401920a80eb0aa494d4065843e4c0202bc3a300763ce402b4053881e05a4a5c850e808f0f74a6340438472026a005c221001500a608c81528017016c1d18ef101d2101c7cd856d07360f74815925d01f64ae401481f8800f016c1d18ef101d2101c7cd856d07360f741e888832056497407d849f25723d1414c8f7d0b8e1ca421a84f709621b1a001c0030166104401b8007002e010c005853701d5002e2088007002e0204001800b0166010c6a680af19ba00dc02383a300b6101c7788f9b0ada481c40d881f229a20b46aa8455087a005c5c1868b2556358c1b18f9d07cd011e2088007002e000c05980eb0087000c00580b30102104401b8007008e14dc1d782030caa50040218221114a1534273813127d249042d592531fd20d8c1e083c315ea0924876805328e603942828d3302721d9419389bc8087000c0238007016600dc29b80af054602040018007008e002c0598411006e14dc32a82030af6005c01d806907e2014c5aa8b5919fa343c2dc821b251e34ec1b193d519d2023c0328023004a010ca4c823700ea02642828d33088225f449b8997089e07a204cc3af0406500403780778e46080c9f48b511df20f14920903b102a0ca451340658a6e02cc1b18d0f0b720194699815f08e64bbc3d9927880cb0ebc1018f9f0a6e343c67e9401081601bc3919473009e08dc124935511c61f543648f23027240ca027c40b075e080ca00803b16a23be443683c52256490408d83d2808f000c00580b30102104401b8007008e07d4027806516f6191c1d1805b080e3bc493a8f9b01d215b403b80cf29c60d8c126860f03a60b4440a87671f3a11542824077800602bc00580b30c8e016c1d180071de2112466d83f101020bac20c881d103e20947db8797105a1ef45cd843f02fe061c234914901ae05745574065809e002c0238221000607d400380b3010200dc057803b0c5a019459c8ccf011216e40298cd30746016c778927511e2112443b841d19b2207440f845502323e0c41682b50a42154c23687290baa28b434886c9102a3382032c62d07e2001c00180650832016c1d18ef10892048c027406587e2013c00180b30102001c208920700a6207440f88251f6e20b43de8139087e10f40c3914920c2) (ReplayFast.packedGroup 6 0x2cc09183e50fb20504094928303320ff4045816f080a05ac24382ab026a08f407385b3012e03bc10e812c81cf0ae402280e682df05bc8979135058d05be15c8373060d048e1f287d90282088c01e85f30762246c54284390966048c14483b70569048e2ae8abc81a7048c06980b3007e02dc0f694c303de074c0f482db02de0662069c0b3045603e401f80b703da530c075802b03322f9c09480d302f201140cc8f1f0efe1f44851813481a70ae40aa8035050203040f380d314b20bbc86a4123824602dc0cf80b303a606e401f94c30332087c0f781e10a5601cc74d877e833f02dc0f44123816602dc01f94c3033203e4015812302824a0412c826304c206cc0f2819f06620cac0f0823d1265079607c8295050208f44a9419f81f2067a0d9cc79065a067e30f8f42824703ac096813502460abc0bcd13505d104d6152913505c904b6198913505b103ae1679135048501d6031832101d64b440318cd701d601d46a583212166344c1cf81b31a6102660208395073e48cc22a8c97200101d603180eb06424b440318d4d00c6352c30f85b501d6335c1fe83210be6010403a8c33008a02641ca9233089210e4689823d01361e443c6886f0f0220b430080730b0e11aa04cc0631a9617cc04c40eb80c6340466b80eb025a04d46a4815f06420f6c5b38b6b21a64b1c2a3810b075630cc6898019005e44bc87c93f326c6085c3998d30826b0c8420083db07fa2d9c5b590d3258e151c0858fd525920eac6198d13003200bc21c8045047a026c08d878d1a461e04a0c81c30856067c698412d80c60c8466b812d1a9202e423a8c32825b0c846a585f3017230cca2e80451e3e34c43c1839f072a20bc916844926ca3542075c0631a0203ac66b412587fe0e648b38019246503ae6a683fd00ea30cc0228d1300ff08f478b937e80eb02e4190406380fe018c0758b39046601d2075c07507b217cc112812503ee152488e90830e2e149c0fd85c1158e16a41d280ea824b049405c85f3021e03840188134824b01d4243840109f61262075ca3f0d6615e203ad2d100ea03ac66c8cdd017217cc66d8125021e334a092c61f184a16d41fa871519c2140419140eba5a201d405c82f519ba336c30f84fb0802121c2da8c250be6334c2ae83f50e2649f427980f108be193432885c90ae2471495888b680eb4b4407580750be6043e1ff839f200201041ca92330a8610ac22e82ad0ae63bfa075c2f500eb4b4403a4079986a30b44238c2680eb02e403a811300f247ec1fe809b0f1a1e04403810f01d5044e0f28d3480eb02e427d8079080247ec1fe809b0f1a1e04403807508924824075d003185d01d624385f309e613d4389834f01d64714047817100ea2372075c3fd01361e343c085b324d6400c0794079847a30ac68788871a2d01c60af817880c701fc145807100c6333461280eb19a60ffc08983a500f246ea089c06300e2333461280eb19a6336c1ff839f237603e4280898b0c4a3382075d45d19b603ac66c844d2596202441784670872042e1d58547211503aea2e812519b5018e03883d901d60ffc0858063074a517c8dd93b3022600cc0964215a1de41bc0bcc15519dd04b607c804507fa17cc7d088ad0efa1874781905d065d01e601b807882272d1403c4063821601c407582f5078e0ffc1fe85f3073e0e548dd80f908923d3428080630d2e0784197825b1269042e03880eb07fe0ff461482f5186a057c08583a5276630ac61e85bb047a062c87c809d0c2e085c36e878b184e30b43e893250e0a050c10a82d50225042e07582f5186a057c1ff85f3073e0e541c291bb01f214844968fc9247d03be096810a81d703ac077836b006604d68778fa11a661df4781913d1a2903be0778125880213ec96440ef81de0dac01990ef1a6651746a940ef87fa13ec07780331f4241bc3bf877d02aa1f449e98ce90c6a04d2077cc7919fa06cc67c40eb985203841ec83ab0a8e4c8c6158379185a10e408d40e1985e30dc0d98c2a80e30f642f980e1199a33740758cd900e20ffc07783a5276633843108715024a108439a8ad481df03846668cdd01d601c466d861f073e48e2038ccd9184a00cc2f98cd3089a164c02592cb19b62024406882f0f0e11b4038868b03b20eac80580f9055a11844c140eb81d6046466d40eb984a164c17a8cd281c30f6407580e107fe03bc1d293b302f2109c07c82dd006643bc1d283ff276635546ac862113150b762f98d071a06342c21d815f0c4226cc529893082f317cc61c8c35187a188438a80f9024b22ec30e89b281df038407583bf073e03e41e3803321de0f2c6aa40639aa644bc0778129026e12340318711024a349c16e8178879700cc8778d530c3e262a1e3c1911a050efe61b8c39185214ac1c2c3ff07b217cc1cf839501f24bc461a8c370be630f434b86910e2a26dc79489aa81c303ac070836b23f60eac07c8385077b00cc036898b21de1df4a538d32870b03e461c8c2f186a11340af83850c4230f4280892f2252265a1c2c999225224c20bdc983225224b2070d1fb06d605ec019806d21de1df440180e082f747ec61780f3186a11340bd815f0a0228548948ada86d7194c67e40eb81d60bd627d83d9073e4d82075c0eb02330eaca2f40eb89f6100424385f301d60bd408c80f300663e84a11877d02a205544478fb309ea))))) (q (q (q (ReplayFast.packedGroup 6 0xc008800300d203e403f80e307fa025403a80f3093600dc022843f224a04e4088815102ae09dc36493030bd209e411e809b0f161e343cb87d10f02035c824819d035d09e62a385f319ca345c68a8b4f0e16517468784550729055e04a822904b2053c4888921047a055c2fd8d15239a2274493401187fa025403a80f3008a338c67c8031224a04e42dd823d1a06044404d849302a21e2c3cb87d1056e02f40089359024d09de022843f02724d3c2528351106e20ec7818781013650340d740e1847a3e1203fc0e1016e000c03f804507fa1d5c3be8f0323520caa098c6df027600cc7d0877f1f6e3d6426f84a480ff000c070813100fe039c12dd0b503324e3416142558332088c2a6892304ee10e413c84a2847f0ec45429297131d039e1fe83e10fb204a4088815b032e03cc034838f087e039c3ab823f0efe1e0c7db87971f72129406b8269030d01fe24d806901f216d403f90b5033204ec36f818504aa0e845428ef3201a10e407f90c5269e3cf417f896c84ab069c01c8c78830b00c416181a71076468c13e407f87fa03cc034804501d601fc172413180060f8402283fd02621f640c28141043f05f41514185830a4a0c89a82c4830b011403483fd033204d411e818501cd04c60018045012a03bc109807f05450386001809500ea126c070813106be4b446ad85f3012e221c69b413181c2000c07192d1012a01d424d80690be603e404b80990c3e02a2071c0e30005044687a8f3281e704bc02440e18006025403a806901f203840718099008a03cc1b6843f027244943bf87831aaa3edc4178fd5094a10f43a38d6281e7000c03480f9012a01d407080e301e6026424d8029008a17cc31081111a1601fc68e4111874a261421188ad07fe026424d8fd5024a159409881110d0d04c62a586f70237261c2e7898e81e7025403480f9013203cc08786211a6e54041b640f387563f54079410f808a540c69d40f3808a0ef41b540e380d243c2070c00300d203e404a8075117a011404c80e107fe038c6ad83d7073e449431284271aaa13fc6b140e387fe187c3108c791abe0f5c1cf842709fe0f2a070c0a90c3e0b4a054c0452a0634d204cc98b084a267a014c14f26c6245c212891c801b04bc0aa94512699000e2f98003001a126c01480b701724b440708097a5a202640874029800600340148357007a088c21f813906b2025c0fb91650a9a007c14482a504f244f4a2280d6812f066407c849b0be60abc01c8331213215441528641021a08f404b826504b6426c49f895505fe254a04bc551012e443201cc139087e16d436f82c30946187c9a7883f05fe21a2014c1f50072126c04a85f3016607fc21f81390052434c1d7854d183a0d4c92081df01fe08f41e083c3015208841438131085609e41d480d704f652943ca40a9893603fc1a9835f027206640a78f3d0dbe02a44ea892506aa095417d4029816607d401c849b0be6080c014835f07be42742a8910d0bee025e94a8a34805302cc10181f5007200dc24d85f30c3e0d4c467827b0746016c93a935d012e066411080e3005249748498aca812f0b0c7cc8b02801b025403a80b7007a088c059824d0712530c94080d3043e025c0cc82b9026a01440c2833080070d3c00180b9016e00dc1eb80f918522c1c21f813901e60034963810b0a8e0eac00c8c2b023630b41149419211e17a421586c9072e129461791392279003609c843f160e00dc1eb83fd0be630dc615811b185a03841cf83ff072a11240068c35245a115461e94190c4a22ec4fb40f3827210fc614803501f2126c1fe8085187216d40d18c3d01e63f5461a9191210a004c89140f3987230a40798c37132a14ac320905b1351000e1a7800304860d5c21f83590332046c1524359a16a0a8415c400389360ff41ac80b321a60f7c2998211040609ec21f813924ee1574402880b10123edc3cb886f105e129400192b508de1b2411483470d1617b41b1876306a616cc389823d0c0d0d66059835f04220d4c01a823d26aa1f4c3cc82b7001201fa0d1c1390b6a188436a9149107e20ec7c6879926de17540d180d6869f025403a80ef016e01d4059824c81ef10fc07b91210949095e0208256853f00c406a40dd81ba0a7a197c3f322b904961cf8124836f132c0db432d879e0f220bcc179237d0bbe24a922e85c3522400b42dd9ffe005a167c17921c90a56047808b025633bc046815f19950a4622292b885170f7c1ac4233881a52c2112c041266d077e21781de83834b4c7948304837b06f484d81c0843f0a2419d824c81334b4404c407f87fa01fa0fdcad311de1ae43838e630a960de20f3c3d7084d07963b390970ed106ce085907b13ca03fc114907e828b30dc6a98d35259610fc0a2419f87be1d72001c00329ea06620bcc3db002d05ae0a0819902d60dfa077c07501a602cc077416b87ca0a443398679268103be05b80ee824702440f340efa9aa00fca61819901de050494080f9052209641bf80f9033e08ba077c03f298606648cc83fd01d604b409a821f0b6a08f49aa87d70f2203bc04d80450571034e06980b7024607bc1f280b303a61f6444381db01f2050416d928303320cfc111808b012e06e4147821d05ae250c9bc82e102d624a40ac81f8824702cc09180b707ca0abc3ec814102f1048e05b8122833f04dc11e89108247) (ReplayFast.packedGroup 6 0xc402290ef1a91011601080f9186601ac20183d7008a340489a875719da1df404784930cda026c03482210051026e1eb9361111e0e7c698406989fe02a2022cc33006203e402280691a963c7c0f0852b0efe1f04a218d1280d300c402283ab01c234c41b483f7038641bc01491350efe1df40a88ced1e06124c7828d13046e086c2b78945017a098403f4021816e008403480f900d600a41eb8037013503be95a904f2291026e21f8b0708060a8404c8c27011e124c01385c5013630f439184ff06c61d94279899308563e7204dc43f02721b548a4934f10761d3443a4069804201ac07c802901360884020804507ae03bc034839f24662f4407f80a880d30f5c034843f09fe2f44079c99306e21742077c22108060fdc05f80a90e4613fc1b192f50ece0f3c34584f30892010a05fc5c70b0102a604c8041015210942e889490aa6174c38389a281530f5c9b0837b128a398c2e9898e813701ac01080f900520bac054809b07ae0e7c9b08bd108060264456866d017e17142b684e10c2502fe1cf86871cc6416c08d409b8062100ca0f8fa10f063ee404d8ce900d249e4249872309fe45ea04dc0311f421e0c4178fb90efa200c781877f08060f5c042836907ee43047829209099216cc1e785c70b8a08dc2ab87ed111e3be4212809b13020de42318f291319026e82d809b25a6216a054c03107ae01ac01080f900520bac2018037075603848f28fd500d23e843be90c10b6602a409c80ee81530fdc456866d115e15ec0428fa120de1dfc3be878302a21fb478188031f7220bc8a38f052412112404d818d06f1026e21c8e6308de263c24e82bd030d01a669d8139087e1d5c41e9148804301ac0108c3501e61aba010c0f900d601140148069004205140549125008a2dc46998d1507ee04e421f875702221dfc3be878302b63edc3cb8f031f72129406b809b030e08e413440a9808a00cc78f81e10a5643bc054402188060f5c01b839f084e141c09283630ada02fc020822120020dec008867508723bc42238021085a3a0c305860904ce07642d288150d9201cc09c86e10efd02fe1e3803321de354c295843f130e416c4c04069808a4b441d580e106d6449401980f91a6602fc1b483f7038604e43bf87831a2a245c3cb914f1f72086c2388069128903ce0af840310660cbc617839f229902fe6998cef07ee03ca054c77f0f82510c68a406b800602dc6a780a907ae000c61d804501f204e421f83b719ea023c01385b3017e01ac6ae875701321dfc3c1862b1f6e20bc6b284a5087a13fc1b193c880d700c409c92d11faa34246b286d5229220fc41d8f8d0f021e6403580d7034206742ed40bf827234ac0a786df034e249468486b704ad02a600180a9016e353a054c0b70006355c7c38c3a8017043400580a9049a0d5c05f80f906b2066436f823e817f0d640cc8255034e090a054c00b02a602a413a840b226a1d5c16293e50ef902a60058153081600dc05483b121e2022c1f08a851de619b421c867501f21cb43208447130a088c3ec849f085a14344a281290e46262c27c85d302a250d425240a9801615ec878810f015204c41fb82eb044e2f9c094843f0eae04443bf878302ba3edc3cb8fb9105e452406b8187155e10f2005c153006e0384005824d06ae022c1f0866d01f20d640cc86df034e090c111825702ae0a92005c00b062a0dd4190808b07c219b407c91350eae0b143bf90b50f2e1f040cc82a3043a024c109822304ae25144a58371246240f2049c52b0229002e87883e1007e002c09480928017096c0a581350f7201141c7843f00623e843bf877d0f063edc3cb8f031f72128425282b701ae05fc0c383b3017e002a0a5d1350066011417481e10a563c7c3bf87c1288604d2098c3e10332052c3ec813101d5055e10e895082a7054c0ab817d000209320bec045225e4b6c094878d0f0205f418a832107c21f6478f821282fb44bc09480950276066446980ba82af0c24185830704b6507c163415381c2054c0ab824d06020a220abd12f25b604a43c68807259609ec13a83e1007e024e049813b044e06620a9c309051a0c2c18383f701e60b1c087d0b5021e0662086c00305f20d9408682f6821f09540c2410d8006096ca0f82d081df052448b40e7811e050c27d888b23d62fc2070c0370a6d010e1c38809105e11b2005c04304d1001e0fa92750016001a054c2a1056901fe09081270626441a034c2b7017a126c0a7817f06324bda000c43f0272449400092e8804f100478a4025a15a3a0a008c39f07ae48cc0a9837c8007000c03f83fd0022022c05b822b17ce04a405490990aa2038424d811102a2039c01290b503ee2d347f481df04de0a64013402580fe004405b80a92166000c03483b101c2126c84c84390aa208ac5f38129225e00fc02283fd0be6039c32090b5021a06640de8189004a03bc2dd823d01361e2c3c78fb70fa23ee425284d1041d03be14b9003080a1e0c1ce882f089249ca070c01100fe025407080e3a332034a070c011016e000c02283fd043d02a60018011016e02a4022806901c200cc7d083fd0efe1df43cb8f03013608f409a90b501ca0662070c04507fa05f411740a9808a0ff404a80ef04260a8c01980e0802301fc00180e3002242cc96887b1073e025403a849b00d203e401480990df602a4312810e8023)) (q (ReplayFast.packedGroup 6 0x111a000c00100b6001a000c007059e16fc00b83db011e100c1ea8495091a01a402b813b00d600048f48c3516de0a2c2f386c900da34cc860877d106e070c252802f29b101b600b83db0b7e179c914923e80d716fc00b83db011e100c1ea848d092a0192034c05705d6001c2df801707b6023c20183d5091a11c41678d49000e057c03487b326c64db2034c3fb1e0620cc04e84db046e1c4c1704065a386401c2a7844680af001c02b805b816e005a02bc007059e016c02b80011925016e02a80070b7e005c1ed808f08060f5424682cf00ae324c9b1912f1921015e00385bf002e0f6c047840307aa12548f480370516506202ac00700a302e400b40498006002c67a83731aad00ee0aa815f1c45002e0958cf4800f002c003803b016e02cc01f94c300060be41f280f9226a0b440a087d902d6081a01dc007001600840018365017230ec07c803100060d9405c8c3b09f63e843be93d31a720e7c4c240218006355c0af80950042064461d40219aae0d9480383ad074e4aec69c844d02f60d245094007800e02cc01d800701f200dc005803f298606640108049026e05ba024c03f2986022c940822304b21a14024915100a2101c00292350b8a0a444919127268501460b5827c809305ac1244021801600fca61819901f200dc1f2808b012a121c205866d008604b415582e7026a2fe45f8892300920ec408393ff202a12fc010815505ae25e4495897308c613944ba402185760ba436b80208093002c01b808b012a121c205804305562fc44918bf907ca04d4336803f298604b407c92c52046168c01580eb0196012427e8055100101260cc821d07ca405409184c680870f94045866d007e530c94082590d0a2fc4491884b268613f480a403b816e001e0248037001602e401d8007023900ee13d803b22a20c2201dc27b00160f7401d835f006e02541a9804306aa014402d8483008e200402b91a680b7080c1aa8155012a0d1c9ff81b50c5626bc7bc8a1880a301441fb83690ff20424108404384f601441fb83dd007607fc047905f17e21714907837b075e010c24184fd100203b4a18815103a2203477c879325cd010e101852103fe023c5f883dd0cda0d1c0da862b00861124a5481cf138a19bc10892eb0336066202bc0f102e2117c067944c8093002c0248c3900620d7c87787571aaa1df4a2f93d3073e34da024c095009202ea027c52b043628ea024c0f9001602540278049073e517c0b980711259012607c800b00ae0fdc024814700b601e4018821480b70f6420184fb111613142228bb1017e1c2202bcc2f226a33a2024c04900ae454461a913519dd015e1c1804727a61df43ab8c3d00ca30da024c3f70232454461a8cef02560122027c08f091a013c02b805b01c20bd4201808f07b212341ea85c7006e0e7c2139307095e48cc91f8019008210c41cb919b03890196315809880b7100c1ec83d50b8a16cc6178d0f16b62d5c2bf8d1f0eae0a44897821d0efe34cc7c187970f8213ec08c8d35012633f4020836e80af100c04783d9091a0f542e285c70706015c0328113006e454402d8c3516e60dac1488757138a1df404082ee80cb014420183d907aa171c27d91eb006e2fc444093d31fa21df438490152056486411a802f129201b40328c2880af0e0c08c92d1075608d41b580651289013e02b804f01c201ec201808f07b212341ea85c5073e4c1c14892eb246647b438180410861013e617804f032234ca02bc14300f6100c04783d9091a0f542e285c707060fdc02780570226454461a8b7300b60a4401883c720de27140a880cd0e21016e2958c351a2a086c577405780a20da41c1814300f6100c04783d9091a0f542e2808525a20eac1b59151186a2dcc68a803105221d5c0c58917130203443be404f80f6039a022c00301720d92010c6911369003635c82568017002c00680b901660c82006c00b001a02e4059835e801b002c059800b017207fc0018365006e04e421f8001061200840fa80450406003413d83a300b649d42968ef101d203ec22a82a100ae0d5410181ff1386288c0a78553207a3f1c223872905be1b1c37592af036a2b62006c00306ca0d4c2dc840b087e04e41fb800d006a0d541a384930e4601a422484f902a2013a034d20900b320a4939404fa1ea454a022c1f5081600ec1d78c1d00de153427392410b621c8c1e281cb0d3a51e427c8f7f00b100860228020806b10fc09c80ee8043000c1b2840b04220a841aa808f006a008413d4035806a00ec1d1805b1f363bc48958449005a02f415b8797105649ca010c21100060d94150835506a6086c0c585b9011e080c01a83f700a20c440108c8f046e4bd43cd8ef90b8a3fe415b80bd03a101160018365006e038413d81ff00de08440d38199006a10fc001836528d20d541a985b9043600841888237009e008c03b402180a20fdc1b4800306ca102c21f8139068e143436a9149269e20fc41b883b1f1a477441685d908921d34234400b8016008418b80b71a990086005802106be0cc4a0f82d9216a066409d843f0eae1dfc3c18fb70f2e3ee425280e501ae061c36786d90505008605b800b07ae30e4a0f8cf3011e000c6b0809501f20db404c8139087e00043bf87831aaa3edc7dc882f0cda009c2529279030e49cc0a8874b08920d3443f8d628017002c05b80211866) (q (ReplayFast.packedGroup 6 0x4e03a8112801f035c1cf814b021e0ffc07480d1024600bc29b8113001e03fc5888547021600641cb842b0e01003e06b803300d604347ea80fb027210fc842883710761e6406a8013001e4e22035c43f034500be09181530296043c08880e903c2035c1cf83ff01a201cc3c287830eea3ee44178021245a03ec09293a50aae0474035868b08de00bc2ca406b829a055449a8a2325fe01ac849415595ee262c2c4898700d630820a6c155145100860a5810f022203a40f080d7073e0084086814d0d22055657b898c82a7052c08780e901fe044429581e1006601cc3bf87c12886041a0a6c11101ae0e7c010943b0219052e05c80d6829302e40874147813603ac06780f9198101b60368352828b08643ee400385220f742e280028283093c0eb81f727c20d841ae823281774cac13640938176024a09fc08d03a904f608d80c1033204dc04d80d901da05cc74781590f4e3c043cc87b3295e4e1418182ed05fe088c5058f471409005624d800080131f143e3879b0f0a296400481ae8003000400a411f8002047a09ac00123f104c6000833e825b00040b1412b80020912091c00119ad04760008cca8237000416d41198002334208ac00119a5044e0008cde8223000466d410f80023092086c00119c104260008b38820f000466740ff8002337207dc00119b103be00081fc81db00040fc40eb800207a2074c0011999039e00081e281cb00040ee40e18002076a06cc00103a5035e00081be81a3000459a40cf800206e2065c0010359031637e92eb064a05d2034c40d011a121c1ea91a109f213f430680690e6102fe0958354817702bc04d40b3a2063a3a054c001051d027638a83f9057d026e00080b3037d0266000849b0be6005204ac0010b720a3a049c00103a602ac1ab40858002005c00a40818c9a1244034922109e501a62488e96804b023c0124039a30a4c7a00ac07103c6020400a80b3216a074c09982da802b020403881e303fa00540cc81b9034e07a412a803903dd005603881e3033204f421f8081045602cc0e980f9006201a40e181db240a07bc039913703b207843cb81e9105615445ca843d002a3cec2c389a6810306fc038c07101560c8203dc2eb05ae016c48a4071815601c403cc35f02da0d92038c07700e200dc0308409265610fc09c807b07be020440c8d05049601e2040c365015e03e42828309132603fc04091af134a1c541a386fb182d020618488a3036e092c12e83470e6e13ba03dc0af01f201840a7891d1232141407f81691032411c6c3407980f214341dd819f0c1606549184079811a10241ef81932656143c6088455033e1cc203bc365018609ea038c0af06ae04cc1aa406f85fa030c146406d84320842035c5bf23d20a2a033c0c50cc50196114831e80b74de4a3283d480af44ec13e40518dae1b7c186404987ae46aa022c64327b900ee81594a90cad00be21c8521211500869698f29247d006e29581e1043646c2005ca2f1e622b8a003c18b04364582001c08f091a0f52000c0070002006c00580b70005002e05980078016006c00080070292051c382802f00060084a2f911906e24c92010c00100360122001c00305a244d417c400b800e393c001801b0002002c01080030036014407c8045000e0f7c00088a7006e00ec2008487031e42ec382806a807702540b9803b12190146022801b0002000c1d6945f0016006c0008003012a05cc01d89ba808b006c02b402f80360112010c00319ea0a846a7401b800e016c0038001003605247ae80290042014407c8055005e148c032402f802e0f6c2df802f114e2f82032c0370b7e005c20191e907b6229c1ea91f527e2422c12c842505c213b44d04055802e100c2df8f75245a1c8c1cf86130a06096418f4051802e0f6c2df8065075a230c5f04029802e100c2df83ab04a2151c96489e504c216c43ad81b280430254000817300363d740a4800700a203e4038890c8037001c00b805501f2006c59484fb1165006e0038021012a000402a806701f205cc03681470035008600b84030b7e042c06c92c88037005c20183db0b7e148c0108029003601bc03b8381096222ca03bd171045a46f2037c017073e48cc25882dc8053005c20185bf238a12a4014848909561142010c0370b7e005c20191e907b605e42f3853f0a9e090480783d5098e0dc41318261115600844738e2b19360bc44e1406d9492001a033c0170b7e161437c8501277a0dc498f84c28053005c20183db0b7e0f54254832d09564f3416e402191820a5446a4001800e008401f813f0002019c01480b700060bdc0cc82f900623e84034c43f02721dfc3c18fb70f2e3ee4a194067800e07b4010402981660082013c75910190086013802109260004034806d000e100400180f91a9e30ec13f843f006200a469c81c301321dfc3be87831f6e223c7dc84a509fe061c3a58d64805310041ef8003073e48b46b2936100524b1c0858019072e115427185fd0396053413280c680530e7c6a7843f170e2e2c1ef8395002211544c0802906ee5062013c0210926000c0008069000e0f7c047809501f201b4200802709f64b2431a945f073e01ac60f820900cd01ae20084fb1f4a461403591190d5a17844a4406d80d243c2010c001004101ae1ef90992166461420f83d480d30004022405780060d92017d2290da2) (ReplayFast.packedGroup 6 0x124c0b4800f00422064127824b0156007409091cd019a00d40028015081a124c0b48fa704e60f8c0c98f69282900d603c8004803b0014007802110324c24125825d028606640028015081a124c0b48fa704e60f7421a806900c6049c9a2845f003a0e8419d837d06f6528c29d804900f90086002840d092605a47d3827300460064030805d28c2049c0a180a10026008400a8005081a196c09f8143092605a444e8c1109f212cc22f83810ca2151c2e44021802a000c44e83810a3a0dea009c005004651840a181690926049c44e84b71fcd00460028819049e00d2007c0b1000900360f0825e800b01ac06b800501360084205800d01ce0f740548017019e0394045803d007e003c33681992432087409b80430236016c16b80131ef64ab4008807a80270664002809b0042005c067800d01ce200407c80cb202a1b5c4bd40118122250a007c0050042003407380e5026200545f84005802203bc007800480230014008801301d5011e2958181009d004e00b800d01ce004c067403d801a24e40734011801a039c01e822325064a0409e400d800a003402390b50266046a006c021002e033c24d81990dbe004403980d701160f84111807501da102c006809b01f2254203ac07301ae088c1f0808b004202a40448017019e02540cc80110dbe126c265934901c2101c006850514bd01ce07580210332005c0d380ce8023005c00880ce80d702dc0024021800a008400280b701dd019697581430e0652a406691290e21018e0b482308053024c0588029000901662e2857480ab1ec4258909880931ae47904029805202dc023c09b01b100d60588000805f199c383402b82b202ca014c0ad0125009e204932b1d9100960558021016e005c0774021816e003a00ac08b011a0012007c5f3002a003a00dc28100120512007c00f019e038c0734011843a02a2007c0b70be6000405b801101d6088c00780d9006200f41f29281250642c408d8129010e03040699193231a15340708439037a0a7c02581890f2a0da43b54011816e00440738013807e530c0cc81970056172c0a34011816e0262007c0b50135001606b8021001e13fc200801b022a0044089801301fe00141eb92d1245604441d6861f0aba2b844cf92ff0aed003e00d81150022044c0078123002603fc00280d701f611cc226804125a2044430f855d21a220149c18083120a23dc28d83928037035c0028011001e025a008c0d70172003c09180d70036008427f80fb08e6004c07f810f002204541b483f3259620148a781068023035c00d8021000a01041eb84ff01f6003c091801301fe0344084839f024a10fc80085130aa6041c04485b9004e0474012801101f2182409c8983115e26442699190804f4d3441c93a48043043406b800525a2044400980ff001e00d4091401b81ae006c20181e68037035c1d6810f001e048c1cf8115000a0f5c201801301fe041c04485b90c9603ec0138723003600a40478493010241e427b80f1005e0884010402f84ae09c451e89a28053035c1d6800f0246009c08781070112004c07f839f022a16e432580fb0e46006c017811c804f035c00292d102220f5c00980ff021a0704315933a8043035c1d6800f0246004c07f80f9087e03ca00dc01301fe003c09186c90dbe1d941b181188027001400990a50225004e00280d725a2044406b80050172043c5e588870229003e24d8013004204540a5810f0096001406b8107004e03ec24384fb0082429407f85b920061dfc7c1800f1762011c08c811f06dd003e00780d7004e006c07d40278296043c010913b02290086010810d01ae100c007811107b2001406881090d2201041cf81c124662b041dc84ae8043035c1cf93bc80370434010800f02221a4400d4021a5a64a9488c401b81ae13ec007811115c623fc3158b2901fd003e06b92d1000b035c00281150036044400780fb01d202e408780272595006e06b8149001e03ec00d811300ea001408a844d00b24c6a00dc0210246006c083402181ae100c0028115001e03ec22683f301a2042489d884d021e0474803808f0005006e04480d7000a045400780fb093600a407f85b90c964b3c0878837200e10e409c9084801f008407480d70036085c00781130172041c087821b01fe2924167817902460474364802f825e03da007c075001e052c087400f8936035c20083d7000a0454074803328ba04441d58fd526c20434007877d1006499c2ab802f01fe1b5431081fa805f0eac2a3810b2896169c10087ac8037008406b8005022a03a400d8111075602e47ea810f28be0434019800f02461dfc7c1802f02264dbc07f822901f22512017c005022a03a406b80210036044405c810f00660eac00787831f721dfc3e88fb728be048c0258fd5021a0da4014810701fe02240c59175239e1db408e82d5017a124c35f81268037052c0878107000a0454074804b00662bbca2e801b0a42044c03280fe8043035c002811506d203a4010812300ea13ec0898049020e0444044818b0172043c0258033001e006c3bf80ff0eda0b3c09a4021887e0464002811501d2035c01080ff0172043c01981c3107a516a010c13b004219a4086402181ae02e40878005022a03a47ea805502225174089400f81ae02e40e1810e800b035c068839f001e00bc0898005277a0082017c063001d)))) (q (q (ReplayFast.packedGroup 6 0x1400a840f091a00dc7e84021a662001200cc011000a003c00c8070803f00840024019800a018c00c800f0012142401b840f002e093c342805b06ce007c30a86190ad20f1401c8263005900e6004803705620d740a78340805b0024007829906c20b043868199086a08141a9821d06bd007e002800f006e093c342840f00b60024a23890b068a52d40168ee906c20b040cc8263040a01b42a6801e805f030c129402d800a1af401b840f203a1cac2b48042804705b41934019800a003c00485090af600dc05780010be6103c00b824f0d0a016c00c90b7005a472c4cf895912fa259401189a2805b0014207802f0d6a00fa011c33506061d2c01e4019800a003c01b8001049e1a14207805b002e002428480af003208ec0b08045237a1ad422e84210e0e19c44d04019800a003c00480ab068d0026002800f006e1ce40088009000214142f9840f002e093c342805b00c600b400c8039004615ec027885f1eaa1c94774804304ce0acc34e803b0ed2118479e870f145619640298aa514d62b8c19a81c7067204ac3ed887280a70e6c56d846315ad013e0028199002e02bc97f823500da2522011c00f0012000400c8063002e008c0144039800a103c4364019800a003c01681990022002401b8001049e1a14207805b002e141401c8061114640940dd901110be4b8c9e182670076006494a869b03521c3c3aa803f8b8e186200cc005015e1da43b3871f1e7a1c3c321801880770014207886d0ace1a742d490130ed100e6002800f001200041278685006e00b4008840f00b6005c28280af08c200e443681d710be3d5439280430d3a1da479e921c807300140cc80af007e0ec401c82c9130900e600280af27862a7454a82ed14fa43744c2402d800a003c01b80090002093c342840f00b60d8c01688a300724f840fb803f25c500e6002800f00120004127802d1146018c01d8039000a003c0048001081e093c0168011006e1a1402d88a308c20d8c17580630be6141439c8101009e2a7c5318aa301be0cf419c88730f5e01cc096404f800a02bc19b804f14d20ce443d87ff06b6014c4ac404f800a0cdc057803d009e04ac3ed87fb28da267c029c2b301f9013e00280af038e28bc166899e80770014016836305d6003c00880090002093c2f985050e7228545088a0d066a00ec01ec33910e621ec3ed87ff02560a4ca36403b800a003c0048001049e00b44518063007315ec029402d800a00a4007800900c600b41018167000200dc1278685081e016c00b803927d24b8c006403980520884006402d800a00b437b86eb02ce003c01b80090002093c342840f00b63ba49f4805f06360ca406681aa805b00b4002800f001200040088063112205440148321061246b413d402d801e00241b1800107ce018c00b8029252a045c1108023840600361af835304220034027401d815600d2004c015000a003c011801d091a004401b80af005203e40168055001200f425980270072528c037819906fe015a016c00500c6003c011807880130074007802502ee01540cc806d000a003c0bb8199003a0154012802300520d941a982110062030c140818b04f624f410181e100120692011c005002a003c057840f091a47142e285c707ba03e401b824f0d0a000c02d80ab002e0044014835f06a6008c0308891114606ec1018151018a066409b858b043a07cc3db81e1105a084423e8225138a0c14020803b071a033401681b11299008e00a8005091a0f741a9801706be0c2420791c50b8a000c23086a904f60194108844d046a086c4a3401d802a00140078037003a093c342840f00b6018c2468011015e00a41ee80031fa2471407c84c10dea3f1c09494a908c2018444888a302a2080c0bf89850f6e07cc1c6882d01b500760028063091a003c00e92fd00f10076002800f003a02940a8812900c605fc3db882d00f20054246801107c61be41ea8a390b8610e49df8182803b001402e800f028602bc07c8063091a0044035812700463d3400e806f132e01ce226827a803b001400a80370812228c1ce824b048e097400e8bee80d7001484a806b1146092c582406b800a1184037892f134a13544cb405d800a050c05780f9091a004414e82a9055a01740b280c901ea0164035911b08b501ae0028037160a160a031c0ab0009017e00286571f8e158c80e405b800a0a741548165221d016600281652689014e0078017000f00a41af827b04060844003835280870014808910e807f0014153887900b24f0201ec0050176030ca798342804302ec0618342803b07949e58fec803303e44e44013863a429a008c005092605a420680af00260044011801900c20174093800f00e2093c029845f1ede193401083b1007a0d2c00e403d8c3218541e2859b07010086002801300220174030800f092601c4029845f0ca2190c12780ab00be00842ba8ef90a1a1a7c1a3947d04050086002801300220174030800f092601c4029845f0c9a093c7b7802300320dec1e281c9003b00140b48493024e10347d3827303e201fc1714013800a02c40028015003a02bc206849302d23e9c1398021014e228c011801900260ec4093813f0cb60df41bd851517e2082c2e44021802a0014206849302d23e9c139824b04b200841f1820b02ee10d4031870b0f45008600280ab000a093c03c401d800a) (q (ReplayFast.packedGroup 5 0x1ce400b8025004610240ff8037114609ac125825d000e00041f1813f00d2064c2e084550e621e8c29c8f29003d001e39c802c80070014031800f006e02bc01a80030012001c00e81ff0d520012003c0630026003c00340098006018c00780170045000e00a8005006a1234031800f005e004c01b8003004e426401480310332080c108835303c2006a001c005002a0184008824f1032003c01b932b0812016c01a8003091a00bc0098009015e142c07c8fd1289a4a944e44011800a018c0098009001e02bc00c80210022142c1914035800a003c01a801700e100d6031800f00120d1c0078009002600bc0cc8063006a014438682030c5614345724035801e018c1af402f800a02ac007802f00220c22017c00f005e09ec89d8028805f0014017800f002e004c004802901560d1c101835f0c5600e4110803480730d4c00b835f008e084201ac005002a00bc00780ab06a6005c1af85b900120d1c00982030c56093c03088191146054401b840f2656016c0dd8041204a4b8c2c18361050a494c1c881170a4219bc28b86c9215a00d43da8f830ba900d600280152656103c93c817f064204a41ee80031a5900be002800f001202ac1a38079002200b6184850b036d008e03b800480433b1c1c5862506650076002800f0039004e00280210026008c00780090022142c0378063036e01e2011c0050012003c01782f2803f00540638161096a012200cc0050012003c01182f28027001400983a113e1004e00280111e9a10240108019003e092c016803b0146123409380130e2100b60028f4d091a42340b280590e22050c25d8434803f00140088f4d001e1024010801f003200dc02d88a308ba42340b38ee9006a15ac2c18039005a00ea01cc0050032003c2048021003e123401b8496805b193432180090e1200b49124035802a00140078021003e00dc204805b1146059c774801900c6123401c803b0bbe00d201dc009001e0044285806314720f8c01a40398c860064004800f0022142c0318021003e00dc2d486a30596099c01c931d006900e600a86510d2a00b632686430e12241c6014021800a0024127802100c2159c45185e31e4e1852010c005002a003c01b824f0d0a103c02d80190156005c2468009015e004401680390c2a18642b483c5007600fc010901108c2142c01e80f906c23ebc4d0403f800a00ec127800900321234008802d007202ac00793ab007b142c0b0834680770014127840f001200642468011005a00e430c85c7078a1854342800f002e00dc333859f1f8e1c2406681431806226c48382668073242c04f8020805b001412780090022006400786850a16) (ReplayFast.packedGroup 3 0x1c1a380af0052000403c835f009a080c0da862b001214341ee800d038203e44d7400995c628c44cf4007800a00a40008079049e228c0a8835f00060d5401b8007061201341a98203001a07aca7183b5033251043da817e800300540028025002e00dc0118001068e00240428487004e279a004c0250612001e0018355017e00aa000c017004a000c1aa8365000202741844001800a005c0128023081207fc01b8001090e125c0028025002e0d9410186250e7206d4057800107c604fc003802300122cc414d92ff0d4e26ba004c005004a06d41018017000201842048029073a0374272821103c2002a003c005002a))) (q (ReplayFast.packedGroup 2 0x1e941aa83b503320b5c10e944100ce0c3c0a8832110020d1a004c353000e00a413d800106be000c1aa82110436062c019804b06d2021c0e1877f0f061f443b68fb9239e0414081817e800f001400a800100f2093c451840906be000c0578007068e00249ce850b133e18ac10185671f46083430a4009800a) (q (ReplayFast.packedGroup 1 0xd540ff8037015e00a482881c306121dfc3c18fb71f72002c0a083b10d520c840978479030e4ee49a68351068e10e49f08ef9039a3e22005c7f50fa2) (ReplayFast.packedGroup 0 0x140588005015600a4018800500120d4c0038023049e09ec000835f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35583 : (runProg 6 (evenMask 217) (s35583,get4 s35583 0) p35583).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4161 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [58] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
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
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h10 h16 h24 h36 h38 h44 h48 h72 h74 h85 h88 h98 h108 h120
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u44 (R u16 (R u10 Z578 10) 16) 44)
  have u80 := (R u16 Z777 16)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s35583 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1033 88),(R Z5176 u48 48),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u101 Z1986 101),Z6608,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2829,Z7362,Z2829,Z2829⟩⟩,⟨⟨Z191,Z3837,Z191,Z191⟩,⟨(R u10 Z1324 10),(R Z5614 u36 36),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u37 Z2294 37),(R Z6809 u85 85),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7628 u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z618,(R Z4665 u48 48),Z618,Z618⟩,⟨Z1512,(R Z5953 u6 6),Z1512,Z1512⟩,⟨Z2475,(R Z6953 u6 6),Z2475,Z2475⟩,Z3202⟩,⟨⟨(R (R u16 (R Z800 u12 12) 16) u48 48),(R (R Z5012 u12 12) u36 36),(R (R u16 (R Z800 u12 12) 16) u48 48),(R (R u16 (R Z800 u12 12) 16) u48 48)⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z6091 u6 6),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨Z2651,Z7087,Z2651,Z2651⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3692,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1132 88),(R (R Z5375 u36 36) u48 48),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u72 Z2046 72),Z6701,(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨Z2861,Z7389,Z2861,Z2861⟩⟩,⟨⟨(R u72 Z332 72),Z3883,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u91 Z1383 91),(R Z5732 u48 48),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2351 u38 38) u48 48),Z6851,(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,⟨Z3100,Z7772,Z3100,Z3100⟩⟩,⟨⟨Z666,(R (R Z4917 u12 12) u120 120),Z666,Z666⟩,⟨Z1539,Z6000,Z1539,Z1539⟩,⟨Z2541,(R Z6984 u6 6),Z2541,Z2541⟩,Z3240⟩,⟨⟨Z898,(R (R Z5039 u12 12) u48 48),Z898,Z898⟩,⟨(R u98 Z1847 98),Z6128,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2683,Z7120,Z2683,Z2683⟩,Z3427⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3749,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1169 u24 24),Z5431,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u44 (R u10 Z2133 10) 44),Z6734,(R u44 (R u10 Z2133 10) 44),(R u44 (R u10 Z2133 10) 44)⟩,⟨(R u121 Z2932 121),Z7533,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4146,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1421 91),(R (R Z5771 u36 36) u48 48),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2377,Z6876,Z2377,Z2377⟩,⟨(R u121 Z3144 121),Z7808,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z706,(R Z4953 u12 12),Z706,Z706⟩,⟨(R u91 Z1580 91),(R Z6040 u6 6),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2574,(R Z7012 u6 6),Z2574,Z2574⟩,Z3269⟩,⟨⟨Z934,Z5076,Z934,Z934⟩,⟨(R u101 Z1889 101),Z6161,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2732 101),Z7149,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3810,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R Z5493 u48 48),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R Z2221 u108 108),Z6773,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2953 57),Z7565,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z534 u12 12),Z4502,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R Z1494 u85 85),(R (R Z5843 u48 48) u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2411,(R Z6900 u6 6),Z2411,Z2411⟩,⟨Z3179,Z7842,Z3179,Z3179⟩⟩,⟨⟨Z739,(R (R Z4981 u12 12) u36 36),Z739,Z739⟩,⟨(R u88 Z1643 88),(R Z6071 u6 6),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2606,(R Z7034 u6 6),Z2606,Z2606⟩,(R Z3311 u120 120)⟩,⟨⟨Z1005,Z5121,Z1005,Z1005⟩,⟨(R u101 (R u98 Z1938 98) 101),(R Z6418 u85 85),(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,⟨Z2788,Z7311,Z2788,Z2788⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3647,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1046,(R Z5215 u48 48),Z1046,Z1046⟩,⟨(R u101 Z1997 101),Z6621,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2843,Z7368,Z2843,Z2843⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3858,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R Z1354 u74 74),(R Z5635 u48 48),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u101 Z2307 101),(R Z6815 u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7701,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z637,(R Z4714 u120 120),Z637,Z637⟩,⟨Z1517,Z5957,Z1517,Z1517⟩,⟨(R Z2485 u80 80),(R Z6957 u6 6),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3206⟩,⟨⟨Z830,(R (R Z5016 u12 12) u36 36),Z830,Z830⟩,⟨(R Z1788 u36 36),(R Z6095 u6 6),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2658,Z7092,Z2658,Z2658⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3724,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1136 88),(R Z5379 u36 36),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2064,(R Z6717 u6 6),Z2064,Z2064⟩,⟨Z2867,Z7393,Z2867,Z2867⟩⟩,⟨⟨(R u72 Z380 72),(R Z4054 u12 12),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u91 Z1388 91),(R Z5737 u48 48),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2358,Z6855,Z2358,Z2358⟩,⟨Z3105,Z7784,Z3105,Z3105⟩⟩,⟨⟨Z671,(R Z4922 u12 12),Z671,Z671⟩,⟨Z1546,Z6010,Z1546,Z1546⟩,⟨Z2552,(R Z6989 u6 6),Z2552,Z2552⟩,Z3251⟩,⟨⟨Z906,(R (R Z5043 u12 12) u120 120),Z906,Z906⟩,⟨Z1854,Z6140,Z1854,Z1854⟩,⟨(R Z2695 u120 120),Z7125,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3754,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1181 88),Z5441,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2170,Z6740,Z2170,Z2170⟩,⟨(R u121 Z2937 121),Z7538,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4163 u48 48),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1426 91),(R (R Z5775 u36 36) u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2381,Z6882,Z2381,Z2381⟩,⟨Z3158,Z7814,Z3158,Z3158⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R (R Z4959 u12 12) u48 48),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u91 Z1591 91),(R Z6048 u6 6),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2580,(R Z7022 u6 6),Z2580,Z2580⟩,Z3277⟩,⟨⟨(R u27 Z947 27),Z5091,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u101 Z1895 101),Z6250,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2748 u85 85),Z7159,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3496⟩⟩,⟨⟨⟨Z141,Z3816,Z141,Z141⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5568 u48 48) u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R u44 (R Z2246 u12 12) 44) u48 48),Z6777,(R (R u44 (R Z2246 u12 12) 44) u48 48),(R (R u44 (R Z2246 u12 12) 44) u48 48)⟩,⟨(R u121 Z2974 121),(R Z7599 u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4546,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1499 u85 85),(R Z5850 u48 48),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2417,(R Z6923 u6 6),Z2417,Z2417⟩,Z3187⟩,⟨⟨Z765,(R (R Z4987 u12 12) u120 120),Z765,Z765⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6079 u6 6),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2627,(R Z7055 u85 85),Z2627,Z2627⟩,(R Z3316 u120 120)⟩,⟨⟨(R Z1014 u24 24),(R Z5131 u48 48),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1958,Z6501,Z1958,Z1958⟩,⟨(R Z2801 u120 120),Z7317,(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3663,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1066,(R Z5261 u48 48),Z1066,Z1066⟩,⟨Z2011,Z6662,Z2011,Z2011⟩,⟨Z2852,Z7374,Z2852,Z2852⟩⟩,⟨⟨(R u72 Z287 72),Z3866,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1358 u74 74),(R Z5656 u48 48),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u101 Z2316 101),Z6833,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u44 Z3069 44),Z7708,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z643,(R Z4907 u12 12),Z643,Z643⟩,⟨Z1526,Z5966,Z1526,Z1526⟩,⟨Z2511,(R (R Z6963 u6 6) u85 85),Z2511,Z2511⟩,Z3210⟩,⟨⟨(R u65 Z859 65),(R (R Z5020 u12 12) u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1801,Z6108,Z1801,Z1801⟩,⟨(R Z2668 u36 36),(R Z7099 u85 85),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3388⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3737,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1140,(R Z5400 u48 48),Z1140,Z1140⟩,⟨(R u121 Z2102 121),(R Z6723 u6 6),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2876,(R Z7493 u85 85),Z2876,Z2876⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R (R Z4093 u12 12) u48 48),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u91 Z1393 91),Z5750,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2367,Z6860,Z2367,Z2367⟩,⟨(R u57 Z3117 57),Z7792,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u10 Z677 10),(R (R Z4933 u12 12) u120 120),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1551,Z6021,Z1551,Z1551⟩,⟨(R Z2562 u34 34),(R Z7003 u6 6),(R Z2562 u34 34),(R Z2562 u34 34)⟩,Z3259⟩,⟨⟨Z916,(R (R Z5052 u12 12) u120 120),Z916,Z916⟩,⟨(R Z1869 u108 108),Z6150,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2699 u120 120),Z7139,(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3767,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1193,(R Z5457 u48 48),Z1193,Z1193⟩,⟨(R u44 Z2179 44),Z6745,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2942 121),Z7543,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u10 Z466 10),Z4206,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨(R u91 Z1430 91),(R (R Z5783 u36 36) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2398,(R Z6890 u6 6),Z2398,Z2398⟩,⟨Z3169,Z7833,Z3169,Z3169⟩⟩,⟨⟨Z724,(R Z4964 u12 12),Z724,Z724⟩,⟨Z1606,(R Z6058 u6 6),Z1606,Z1606⟩,⟨(R u98 Z2586 98),(R Z7026 u6 6),(R u98 Z2586 98),(R u98 Z2586 98)⟩,(R Z3288 u48 48)⟩,⟨⟨(R u91 Z977 91),Z5100,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1902 101),Z6270,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2766,Z7164,Z2766,Z2766⟩,Z3519⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3825,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5591 u48 48),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2276,Z6797,Z2276,Z2276⟩,⟨(R u121 Z2978 121),(R Z7606 u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4575 u36 36) u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1503,Z5854,Z1503,Z1503⟩,⟨Z2427,(R Z6928 u6 6),Z2427,Z2427⟩,Z3194⟩,⟨⟨(R Z771 u80 80),(R (R Z4992 u12 12) u36 36),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u98 Z1752 98),(R Z6083 u6 6),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2641,Z7062,Z2641,Z2641⟩,Z3323⟩,⟨⟨(R u88 Z1022 88),Z5142,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u37 Z1962 37),Z6514,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2805 u120 120),(R Z7328 u85 85),(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1100,(R Z5307 u120 120),Z1100,Z1100⟩,⟨(R (R (R Z2035 u8 8) u38 38) u48 48),Z6680,(R (R (R Z2035 u8 8) u38 38) u48 48),(R (R (R Z2035 u8 8) u38 38) u48 48)⟩,⟨(R Z2856 u120 120),Z7384,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R Z322 u8 8),Z3875,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1379 91),(R Z5691 u48 48),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2325,Z6837,Z2325,Z2325⟩,⟨Z3089,Z7721,Z3089,Z3089⟩⟩,⟨⟨Z650,(R Z4912 u12 12),Z650,Z650⟩,⟨Z1534,Z5985,Z1534,Z1534⟩,⟨(R u121 Z2525 121),(R (R Z6968 u6 6) u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3231⟩,⟨⟨Z885,(R (R Z5032 u12 12) u120 120),Z885,Z885⟩,⟨(R Z1814 u97 97),Z6116,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2675,(R Z7104 u85 85),Z2675,Z2675⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3743,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1160,Z5405,Z1160,Z1160⟩,⟨Z2117,(R Z6728 u6 6),Z2117,Z2117⟩,⟨(R u57 Z2923 57),Z7514,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R Z4105 u12 12) u120 120),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u27 Z1398 27),(R Z5765 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2371,Z6871,Z2371,Z2371⟩,⟨(R u121 Z3137 121),Z7804,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u16 (R u10 Z684 10) 16),(R Z4946 u12 12),(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨(R u27 Z1560 27),(R Z6032 u6 6),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2568,(R Z7007 u6 6),Z2568,Z2568⟩,Z3264⟩,⟨⟨Z930,Z5061,Z930,Z930⟩,⟨(R u37 Z1882 37),Z6157,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u37 Z2710 37),Z7143,(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3778,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u72 Z1230 72) 88),(R Z5488 u48 48),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2214,(R Z6766 u85 85),Z2214,Z2214⟩,⟨Z2946,Z7555,Z2946,Z2946⟩⟩,⟨⟨(R (R u10 Z483 10) u12 12),(R Z4354 u120 120),(R (R u10 Z483 10) u12 12),(R (R u10 Z483 10) u12 12)⟩,⟨Z1469,(R Z5799 u48 48),Z1469,Z1469⟩,⟨(R Z2404 u48 48),(R Z6896 u6 6),(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨Z3174,Z7838,Z3174,Z3174⟩⟩,⟨⟨(R u16 Z728 16),(R (R Z4972 u12 12) u48 48),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u16 Z1625 16),(R Z6067 u6 6),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2595,(R Z7030 u6 6),Z2595,Z2595⟩,Z3294⟩,⟨⟨Z989,Z5116,Z989,Z989⟩,⟨(R u101 Z1933 101),Z6368,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R Z2777 u38 38),Z7169,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3525⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3830,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1307,Z5606,Z1307,Z1307⟩,⟨(R u37 Z2285 37),Z6802,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2982 121),(R Z7618 u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R (R Z4657 u48 48) u120 120),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨Z1507,(R Z5870 u120 120),Z1507,Z1507⟩,⟨Z2434,(R (R Z6946 u6 6) u85 85),Z2434,Z2434⟩,Z3198⟩,⟨⟨(R Z775 u80 80),(R Z4999 u12 12),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R Z6087 u6 6),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2646,Z7066,Z2646,Z2646⟩,Z3339⟩,⟨⟨Z1029,(R Z5154 u36 36),Z1029,Z1029⟩,⟨(R u37 Z1972 37),Z6590,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2813,Z7345,Z2813,Z2813⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1034 88),(R Z5177 u48 48),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u101 Z1987 101),Z6614,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2830,Z7365,Z2830,Z2830⟩⟩,⟨⟨Z194,Z3840,Z194,Z194⟩,⟨Z1329,(R Z5618 u48 48),Z1329,Z1329⟩,⟨(R u37 Z2296 37),(R Z6810 u85 85),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7629 u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z624,(R Z4667 u48 48),Z624,Z624⟩,⟨Z1513,(R Z5954 u6 6),Z1513,Z1513⟩,⟨(R Z2482 u108 108),(R Z6954 u6 6),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3203⟩,⟨⟨(R (R u16 (R Z801 u8 8) 16) u48 48),(R (R Z5013 u12 12) u36 36),(R (R u16 (R Z801 u8 8) 16) u48 48),(R (R u16 (R Z801 u8 8) 16) u48 48)⟩,⟨Z1765,(R Z6092 u6 6),Z1765,Z1765⟩,⟨Z2652,Z7089,Z2652,Z2652⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3694,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1133 88),(R Z5376 u36 36),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u72 Z2052 72),Z6708,(R u72 Z2052 72),(R u72 Z2052 72)⟩,⟨Z2862,Z7390,Z2862,Z2862⟩⟩,⟨⟨(R u72 Z334 72),Z3884,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1384 91),(R (R Z5734 u48 48) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2353 u38 38) u48 48),Z6852,(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,⟨(R Z3101 u108 108),Z7775,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z668,(R Z4918 u12 12),Z668,Z668⟩,⟨Z1542,Z6005,Z1542,Z1542⟩,⟨Z2542,(R Z6986 u6 6),Z2542,Z2542⟩,Z3245⟩,⟨⟨Z901,(R (R Z5040 u12 12) u48 48),Z901,Z901⟩,⟨(R u98 Z1848 98),Z6133,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2687,Z7122,Z2687,Z2687⟩,Z3441⟩⟩,⟨⟨⟨Z88,Z3750,Z88,Z88⟩,⟨(R Z1170 u24 24),Z5432,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u98 Z2148 98),(R Z6735 u85 85),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2933 121),Z7534,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z4150 u36 36),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u91 Z1422 91),(R (R Z5772 u36 36) u48 48),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2378,Z6878,Z2378,Z2378⟩,⟨(R u121 Z3149 121),Z7810,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z707,(R Z4954 u12 12),Z707,Z707⟩,⟨(R u91 Z1585 91),(R Z6045 u6 6),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u98 Z2577 98),(R Z7013 u6 6),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3271⟩,⟨⟨Z935,(R Z5078 u36 36),Z935,Z935⟩,⟨(R u101 Z1891 101),Z6162,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2734 101),Z7150,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3811,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R Z5535 u48 48),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u44 Z2226 44),Z6774,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2955 57),(R Z7580 u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4506,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1495 u85 85),(R (R Z5847 u48 48) u120 120),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2414,(R Z6918 u6 6),Z2414,Z2414⟩,⟨Z3180,Z7843,Z3180,Z3180⟩⟩,⟨⟨Z750,(R Z4983 u12 12),Z750,Z750⟩,⟨(R u88 Z1647 88),(R Z6072 u6 6),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2621,(R Z7035 u6 6),Z2621,Z2621⟩,(R Z3312 u120 120)⟩,⟨⟨Z1009,(R Z5123 u120 120),Z1009,Z1009⟩,⟨(R u101 Z1939 101),(R Z6428 u85 85),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2796,Z7312,Z2796,Z2796⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3649,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1051,Z5220,Z1051,Z1051⟩,⟨(R u101 Z1998 101),Z6624,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2845,Z7371,Z2845,Z2845⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3859,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1355,(R Z5636 u48 48),Z1355,Z1355⟩,⟨(R u101 Z2310 101),(R Z6816 u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3052,Z7703,Z3052,Z3052⟩⟩,⟨⟨Z639,Z4722,Z639,Z639⟩,⟨Z1518,Z5958,Z1518,Z1518⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6958 u6 6),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3207⟩,⟨⟨(R u1 Z836 1),(R (R (R Z5017 u12 12) u36 36) u120 120),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1791,(R Z6096 u6 6),Z1791,Z1791⟩,⟨Z2660,Z7093,Z2660,Z2660⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3726,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1137 88),(R Z5383 u48 48),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u121 Z2093 121),(R (R Z6718 u6 6) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2870,Z7394,Z2870,Z2870⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R Z4074 u12 12),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u91 Z1389 91),(R Z5747 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2361,Z6857,Z2361,Z2361⟩,⟨(R u57 Z3106 57),Z7785,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u16 (R u10 Z672 10) 16),(R Z4925 u12 12),(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨Z1548,Z6016,Z1548,Z1548⟩,⟨Z2554,(R Z6990 u6 6),Z2554,Z2554⟩,Z3252⟩,⟨⟨Z907,(R Z5046 u12 12),Z907,Z907⟩,⟨(R u98 Z1856 98),Z6145,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R Z2696 u120 120),Z7126,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1182 88),Z5443,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u44 Z2172 44),Z6742,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2939 121),Z7540,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4174 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1427 91),(R Z5776 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2382,(R Z6885 u6 6),Z2382,Z2382⟩,⟨Z3161,Z7815,Z3161,Z3161⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z4960 u12 12),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u91 Z1592 91),(R (R Z6049 u6 6) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u98 Z2581 98),(R Z7023 u6 6),(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3279⟩,⟨⟨(R u27 Z954 27),(R Z5092 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1896 101),Z6262,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2753,Z7160,Z2753,Z2753⟩,Z3508⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3817,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5569 u48 48),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 (R (R Z2247 u12 12) u36 36) 44),Z6778,(R u44 (R (R Z2247 u12 12) u36 36) 44),(R u44 (R (R Z2247 u12 12) u36 36) 44)⟩,⟨(R u121 Z2975 121),(R Z7600 u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4562 u36 36) u48 48),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1500,(R Z5851 u48 48),Z1500,Z1500⟩,⟨Z2418,(R Z6924 u6 6),Z2418,Z2418⟩,Z3188⟩,⟨⟨Z766,(R Z4988 u12 12),Z766,Z766⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6080 u6 6),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2630,Z7057,Z2630,Z2630⟩,Z3317⟩,⟨⟨(R u88 Z1016 88),Z5136,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u37 Z1959 37),Z6502,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2802 u120 120),Z7318,(R Z2802 u120 120),(R Z2802 u120 120)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3665,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1067,(R Z5269 u36 36),Z1067,Z1067⟩,⟨(R (R (R Z2032 u36 36) u38 38) u48 48),Z6668,(R (R (R Z2032 u36 36) u38 38) u48 48),(R (R (R Z2032 u36 36) u38 38) u48 48)⟩,⟨(R Z2853 u120 120),Z7375,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z298,Z3868,Z298,Z298⟩,⟨(R u27 Z1364 27),Z5661,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2317 101),Z6834,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u44 Z3071 44),Z7709,(R u44 Z3071 44),(R u44 Z3071 44)⟩⟩,⟨⟨Z644,(R Z4908 u12 12),Z644,Z644⟩,⟨Z1529,Z5968,Z1529,Z1529⟩,⟨(R u121 Z2516 121),(R (R Z6965 u6 6) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3211⟩,⟨⟨(R u65 Z866 65),(R (R Z5022 u12 12) u48 48),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1811,Z6113,Z1811,Z1811⟩,⟨(R Z2670 u36 36),(R Z7101 u85 85),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1141,(R Z5402 u48 48),Z1141,Z1141⟩,⟨(R u121 Z2106 121),(R Z6725 u6 6),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2884 u24 24),(R Z7495 u85 85),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R Z4094 u12 12) u48 48),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1394,Z5751,Z1394,Z1394⟩,⟨Z2368,Z6861,Z2368,Z2368⟩,⟨(R u57 Z3124 57),Z7793,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u10 Z678 10),(R Z4938 u12 12),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1552,(R Z6029 u6 6),Z1552,Z1552⟩,⟨(R Z2564 u34 34),(R Z7004 u6 6),(R Z2564 u34 34),(R Z2564 u34 34)⟩,Z3260⟩,⟨⟨Z918,(R (R Z5053 u12 12) u120 120),Z918,Z918⟩,⟨(R u37 Z1879 37),Z6153,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2700,Z7140,Z2700,Z2700⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3769,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1194,Z5462,Z1194,Z1194⟩,⟨Z2196,Z6746,Z2196,Z2196⟩,⟨(R u121 Z2943 121),Z7544,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R u10 Z480 10) u12 12),Z4207,(R (R u10 Z480 10) u12 12),(R (R u10 Z480 10) u12 12)⟩,⟨Z1446,(R (R Z5784 u36 36) u120 120),Z1446,Z1446⟩,⟨Z2399,(R Z6892 u6 6),Z2399,Z2399⟩,⟨Z3170,Z7834,Z3170,Z3170⟩⟩,⟨⟨(R u16 Z725 16),(R Z4966 u12 12),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u16 Z1616 16),(R Z6060 u6 6),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u98 Z2587 98),(R Z7027 u6 6),(R u98 Z2587 98),(R u98 Z2587 98)⟩,(R Z3289 u48 48)⟩,⟨⟨(R u91 Z980 91),(R Z5108 u48 48),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1903 101),Z6272,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2768,Z7165,Z2768,Z2768⟩,Z3521⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u36 36),Z3826,(R (R (R Z167 u8 8) u12 12) u36 36),(R (R (R Z167 u8 8) u12 12) u36 36)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5596,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2278 37),Z6798,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2979 121),(R Z7607 u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4578 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1504,(R Z5857 u120 120),Z1504,Z1504⟩,⟨Z2429,(R Z6929 u6 6),Z2429,Z2429⟩,Z3195⟩,⟨⟨(R Z772 u80 80),(R Z4993 u12 12),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u98 Z1753 98),(R Z6084 u6 6),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2642,Z7063,Z2642,Z2642⟩,Z3325⟩,⟨⟨(R u88 Z1026 88),Z5146,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u37 Z1969 37),Z6570,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2806,(R Z7329 u85 85),Z2806,Z2806⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1102,Z5314,Z1102,Z1102⟩,⟨(R (R (R Z2036 u8 8) u36 36) u48 48),Z6692,(R (R (R Z2036 u8 8) u36 36) u48 48),(R (R (R Z2036 u8 8) u36 36) u48 48)⟩,⟨(R Z2857 u120 120),Z7385,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z323 u8 8),Z3879,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1380 91),(R Z5692 u48 48),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2329,Z6838,Z2329,Z2329⟩,⟨Z3091,Z7728,Z3091,Z3091⟩⟩,⟨⟨Z656,(R Z4913 u12 12),Z656,Z656⟩,⟨Z1535,Z5986,Z1535,Z1535⟩,⟨(R u121 Z2529 121),(R (R Z6969 u6 6) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3233⟩,⟨⟨Z892,(R (R Z5036 u12 12) u48 48),Z892,Z892⟩,⟨(R Z1815 u97 97),(R Z6118 u85 85),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2676,(R Z7105 u85 85),Z2676,Z2676⟩,Z3417⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3745,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1162,(R Z5408 u120 120),Z1162,Z1162⟩,⟨(R u44 (R u10 Z2121 10) 44),(R Z6729 u6 6),(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,⟨(R u57 Z2929 57),Z7519,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R (R Z4106 u12 12) u120 120),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u27 Z1399 27),(R Z5766 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2373,Z6872,Z2373,Z2373⟩,⟨(R u121 Z3138 121),Z7805,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 Z687 16),(R (R Z4948 u12 12) u120 120),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u27 Z1564 27),(R Z6037 u6 6),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u98 Z2570 98),(R Z7008 u6 6),(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3265⟩,⟨⟨Z931,(R Z5063 u36 36),Z931,Z931⟩,⟨(R u37 Z1883 37),Z6158,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u37 Z2716 37),Z7146,(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3473⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3780,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u72 Z1233 72) 88),(R (R Z5490 u48 48) u120 120),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R Z2217 u108 108),Z6768,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2947 57),Z7558,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u10 Z484 10),Z4358,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1470,(R (R Z5819 u48 48) u120 120),Z1470,Z1470⟩,⟨(R Z2406 u48 48),(R Z6897 u6 6),(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨Z3175,Z7839,Z3175,Z3175⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4975 u12 12) u120 120),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1628 u24 24),(R Z6068 u6 6),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2597,(R Z7031 u6 6),Z2597,Z2597⟩,Z3302⟩,⟨⟨Z999,(R Z5117 u36 36),Z999,Z999⟩,⟨(R u101 Z1934 101),Z6370,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R Z2778 u38 38),Z7170,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3536⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3832,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1318,(R Z5609 u36 36),Z1318,Z1318⟩,⟨(R u37 Z2287 37),Z6803,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7619 u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R (R Z4658 u48 48) u120 120),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z1508,(R Z5871 u120 120),Z1508,Z1508⟩,⟨Z2463,(R Z6948 u6 6),Z2463,Z2463⟩,Z3199⟩,⟨⟨(R u16 Z780 16),(R Z5000 u12 12),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u98 (R Z1760 u97 97) 98),(R Z6088 u6 6),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨Z2647,(R Z7082 u85 85),Z2647,Z2647⟩,Z3341⟩,⟨⟨Z1030,(R Z5165 u48 48),Z1030,Z1030⟩,⟨(R u37 Z1973 37),Z6593,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2815,Z7349,Z2815,Z2815⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1039,Z5210,Z1039,Z1039⟩,⟨(R u101 Z1995 101),Z6616,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2831,Z7366,Z2831,Z2831⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3841,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1344,(R Z5625 u48 48),Z1344,Z1344⟩,⟨Z2299,(R Z6812 u85 85),Z2299,Z2299⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7631 u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z630,(R Z4693 u120 120),Z630,Z630⟩,⟨Z1514,(R Z5955 u6 6),Z1514,Z1514⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6955 u6 6),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3204⟩,⟨⟨(R (R u16 (R (R Z802 u8 8) u12 12) 16) u48 48),(R (R (R Z5014 u12 12) u36 36) u48 48),(R (R u16 (R (R Z802 u8 8) u12 12) 16) u48 48),(R (R u16 (R (R Z802 u8 8) u12 12) 16) u48 48)⟩,⟨(R Z1786 u36 36),(R Z6093 u6 6),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2654,Z7090,Z2654,Z2654⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3696,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1134 88),(R Z5377 u36 36),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u72 Z2055 72),(R Z6713 u6 6),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2864,Z7391,Z2864,Z2864⟩⟩,⟨⟨(R u72 Z335 72),Z3891,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u91 Z1385 91),(R Z5735 u48 48),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2355 u38 38) u48 48),Z6853,(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,⟨(R Z3102 u108 108),Z7782,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z669,(R Z4919 u12 12),Z669,Z669⟩,⟨Z1543,Z6006,Z1543,Z1543⟩,⟨Z2545,(R Z6987 u6 6),Z2545,Z2545⟩,Z3246⟩,⟨⟨Z904,(R (R Z5041 u12 12) u48 48),Z904,Z904⟩,⟨Z1850,Z6135,Z1850,Z1850⟩,⟨Z2688,Z7123,Z2688,Z2688⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3752,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1173 u24 24),(R Z5436 u48 48),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u98 Z2160 98),Z6737,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2934 121),Z7536,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4161 u48 48),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1423 91),(R (R Z5773 u36 36) u48 48),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2379,Z6879,Z2379,Z2379⟩,⟨(R u121 Z3150 121),Z7812,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z717,(R (R Z4956 u12 12) u36 36),Z717,Z717⟩,⟨(R u91 Z1586 91),(R Z6046 u6 6),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2578,(R Z7014 u6 6),Z2578,Z2578⟩,Z3273⟩,⟨⟨Z936,Z5089,Z936,Z936⟩,⟨(R u101 Z1892 101),Z6163,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2738 101),Z7151,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R (R Z5544 u36 36) u48 48),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R (R u44 (R Z2244 u36 36) 44) u48 48),Z6775,(R (R u44 (R Z2244 u36 36) 44) u48 48),(R (R u44 (R Z2244 u36 36) 44) u48 48)⟩,⟨(R u57 Z2956 57),(R Z7584 u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4538 u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1496,(R (R Z5848 u48 48) u120 120),Z1496,Z1496⟩,⟨Z2415,(R (R Z6919 u6 6) u85 85),Z2415,Z2415⟩,⟨Z3181,Z7846,Z3181,Z3181⟩⟩,⟨⟨Z761,(R (R Z4984 u12 12) u48 48),Z761,Z761⟩,⟨(R u88 Z1650 88),(R Z6077 u6 6),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2623,(R Z7036 u6 6),Z2623,Z2623⟩,(R Z3314 u120 120)⟩,⟨⟨(R Z1010 u24 24),Z5125,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u101 Z1940 101),(R Z6430 u85 85),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2797,Z7314,Z2797,Z2797⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3651,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1063,(R Z5228 u48 48),Z1063,Z1063⟩,⟨(R u101 Z1999 101),Z6654,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2847,Z7372,Z2847,Z2847⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3860,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1356 u74 74),(R Z5637 u48 48),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u101 Z2311 101),Z6830,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u44 Z3064 44),Z7706,(R u44 Z3064 44),(R u44 Z3064 44)⟩⟩,⟨⟨Z640,(R Z4904 u12 12),Z640,Z640⟩,⟨Z1519,Z5959,Z1519,Z1519⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6960 u6 6) u85 85),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3208⟩,⟨⟨(R u1 Z842 1),(R (R Z5018 u12 12) u36 36),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1799,(R Z6098 u6 6),Z1799,Z1799⟩,⟨Z2662,(R Z7096 u85 85),Z2662,Z2662⟩,Z3385⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3727,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1138,(R Z5390 u48 48),Z1138,Z1138⟩,⟨(R u121 Z2096 121),(R Z6720 u6 6),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2871,Z7395,Z2871,Z2871⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z4082 u12 12) u36 36),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u91 Z1390 91),(R Z5748 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2362,Z6858,Z2362,Z2362⟩,⟨(R u57 Z3111 57),Z7786,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u16 Z674 16),(R (R Z4927 u12 12) u36 36),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1549,Z6018,Z1549,Z1549⟩,⟨Z2556,(R Z6991 u6 6),Z2556,Z2556⟩,Z3257⟩,⟨⟨Z908,(R (R Z5047 u12 12) u120 120),Z908,Z908⟩,⟨(R u98 Z1857 98),Z6146,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2697,Z7127,Z2697,Z2697⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3757,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1183 88),(R Z5447 u48 48),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u44 Z2175 44),Z6743,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2940 121),Z7541,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4194,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1428 91),(R (R Z5779 u36 36) u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2394,(R Z6887 u6 6),Z2394,Z2394⟩,⟨Z3166,Z7816,Z3166,Z3166⟩⟩,⟨⟨(R Z721 u80 80),(R Z4961 u12 12),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u91 Z1597 91),(R (R Z6050 u6 6) u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u98 Z2583 98),(R Z7024 u6 6),(R u98 Z2583 98),(R u98 Z2583 98)⟩,Z3282⟩,⟨⟨(R u91 Z971 91),(R Z5095 u48 48),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1897 101),Z6263,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2755,Z7161,Z2755,Z2755⟩,Z3509⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3823,(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5571 u48 48),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R u44 (R (R Z2248 u12 12) u36 36) 44) u48 48),(R Z6793 u85 85),(R (R u44 (R (R Z2248 u12 12) u36 36) 44) u48 48),(R (R u44 (R (R Z2248 u12 12) u36 36) 44) u48 48)⟩,⟨(R u121 Z2976 121),(R Z7601 u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4563 u36 36) u48 48),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1501,(R Z5852 u48 48),Z1501,Z1501⟩,⟨Z2420,(R Z6926 u6 6),Z2420,Z2420⟩,Z3192⟩,⟨⟨Z768,(R Z4989 u12 12),Z768,Z768⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6081 u6 6),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2632,Z7059,Z2632,Z2632⟩,Z3319⟩,⟨⟨Z1019,(R Z5138 u36 36),Z1019,Z1019⟩,⟨(R u37 Z1960 37),Z6503,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2803 u120 120),Z7319,(R Z2803 u120 120),(R Z2803 u120 120)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3666,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1068,(R (R Z5294 u48 48) u120 120),Z1068,Z1068⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),Z6676,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48)⟩,⟨(R Z2854 u120 120),Z7376,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z300,Z3873,Z300,Z300⟩,⟨(R u27 Z1377 27),(R (R Z5665 u36 36) u48 48),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2320 101),Z6835,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u44 Z3072 44),Z7710,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z645,(R Z4909 u12 12),Z645,Z645⟩,⟨Z1530,Z5976,Z1530,Z1530⟩,⟨(R u121 Z2519 121),(R (R Z6966 u6 6) u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3219⟩,⟨⟨(R Z878 u85 85),(R (R Z5025 u12 12) u120 120),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1812 u97 97),Z6114,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R Z2671 u36 36),(R Z7102 u85 85),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3412⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3741,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R Z1146 u85 85),Z5403,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u121 Z2109 121),(R Z6726 u6 6),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2885 u24 24),(R Z7498 u85 85),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z4095 u12 12) u48 48),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u27 Z1395 27),Z5752,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2369,Z6869,Z2369,Z2369⟩,⟨(R u121 Z3132 121),Z7794,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z681,(R (R Z4942 u12 12) u36 36),Z681,Z681⟩,⟨(R u27 Z1558 27),(R Z6030 u6 6),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2565 u34 34),(R Z7005 u6 6),(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3262⟩,⟨⟨Z924,(R Z5054 u12 12),Z924,Z924⟩,⟨(R u37 Z1880 37),Z6154,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2703 37),Z7141,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3775,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1200 u85 85),(R (R Z5466 u36 36) u48 48),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2207,Z6747,Z2207,Z2207⟩,⟨(R u121 Z2944 121),Z7552,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R u10 Z481 10) u12 12),Z4210,(R (R u10 Z481 10) u12 12),(R (R u10 Z481 10) u12 12)⟩,⟨Z1447,(R (R Z5785 u36 36) u120 120),Z1447,Z1447⟩,⟨Z2401,(R Z6893 u6 6),Z2401,Z2401⟩,⟨Z3172,Z7835,Z3172,Z3172⟩⟩,⟨⟨(R u16 Z726 16),(R Z4968 u12 12),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u16 Z1618 16),(R Z6065 u6 6),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2589,(R Z7028 u6 6),Z2589,Z2589⟩,Z3291⟩,⟨⟨(R u91 Z982 91),Z5113,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R Z1904 u97 97) 101),Z6282,(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,⟨(R Z2774 u38 38),Z7167,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3522⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3827,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5597,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2281 37),Z6800,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2980 121),(R Z7608 u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z560,(R Z4582 u36 36),Z560,Z560⟩,⟨Z1505,(R Z5863 u120 120),Z1505,Z1505⟩,⟨Z2430,(R Z6930 u6 6),Z2430,Z2430⟩,Z3196⟩,⟨⟨(R Z773 u80 80),(R Z4994 u12 12),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u98 Z1754 98),(R Z6085 u6 6),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2644,Z7064,Z2644,Z2644⟩,Z3326⟩,⟨⟨(R u88 Z1027 88),(R Z5149 u36 36),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u37 Z1970 37),Z6572,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2808,(R Z7330 u85 85),Z2808,Z2808⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1104,(R Z5320 u48 48),Z1104,Z1104⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48),Z6693,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48)⟩,⟨Z2858,Z7386,Z2858,Z2858⟩⟩,⟨⟨(R Z324 u8 8),Z3881,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1381 91),(R (R Z5710 u36 36) u48 48),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2339,Z6848,Z2339,Z2339⟩,⟨Z3096,Z7770,Z3096,Z3096⟩⟩,⟨⟨Z660,(R (R Z4914 u12 12) u48 48),Z660,Z660⟩,⟨Z1536,Z5987,Z1536,Z1536⟩,⟨(R u121 Z2532 121),(R (R Z6970 u6 6) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3234⟩,⟨⟨Z894,(R (R Z5037 u12 12) u48 48),Z894,Z894⟩,⟨(R Z1817 u97 97),(R Z6120 u85 85),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2677,(R Z7106 u85 85),Z2677,Z2677⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3746,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1164,Z5409,Z1164,Z1164⟩,⟨(R u44 Z2129 44),(R Z6730 u6 6),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2930 121),Z7520,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z406,(R Z4115 u12 12),Z406,Z406⟩,⟨(R u27 Z1401 27),(R (R Z5769 u36 36) u48 48),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2374,Z6874,Z2374,Z2374⟩,⟨(R u121 Z3142 121),Z7806,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u10 Z690 10),(R Z4949 u12 12),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u27 Z1570 27),(R Z6038 u6 6),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2571,(R Z7010 u6 6),Z2571,Z2571⟩,Z3266⟩,⟨⟨Z932,(R Z5066 u48 48),Z932,Z932⟩,⟨(R u37 Z1885 37),Z6159,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2720 37),Z7147,(R u37 Z2720 37),(R u37 Z2720 37)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3795,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 (R u72 Z1235 72) 88),(R Z5491 u48 48),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R Z2219 u108 108),Z6770,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2950 57),Z7559,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R u10 Z485 10) u12 12),(R Z4394 u48 48),(R (R u10 Z485 10) u12 12),(R (R u10 Z485 10) u12 12)⟩,⟨Z1476,(R (R Z5839 u48 48) u120 120),Z1476,Z1476⟩,⟨(R Z2407 u48 48),(R Z6898 u6 6),(R Z2407 u48 48),(R Z2407 u48 48)⟩,⟨Z3176,Z7840,Z3176,Z3176⟩⟩,⟨⟨(R u16 Z732 16),(R Z4979 u12 12),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u88 Z1634 88),(R Z6069 u6 6),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2600,(R Z7032 u6 6),Z2600,Z2600⟩,Z3303⟩,⟨⟨Z1003,Z5119,Z1003,Z1003⟩,⟨(R u101 (R u98 Z1936 98) 101),Z6392,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨(R Z2779 u38 38),Z7171,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3539⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3833,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u10 Z1319 10),(R (R Z5610 u36 36) u48 48),(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u37 Z2290 37),Z6804,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7620 u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4659 u48 48) u120 120),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1509,Z5872,Z1509,Z1509⟩,⟨Z2464,(R Z6950 u6 6),Z2464,Z2464⟩,Z3200⟩,⟨⟨(R u16 (R (R Z798 u8 8) u12 12) 16),(R (R Z5005 u12 12) u48 48),(R u16 (R (R Z798 u8 8) u12 12) 16),(R u16 (R (R Z798 u8 8) u12 12) 16)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z6089 u6 6),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2648,Z7084,Z2648,Z2648⟩,Z3351⟩,⟨⟨Z1031,(R (R Z5174 u48 48) u120 120),Z1031,Z1031⟩,⟨(R u37 Z1974 37),Z6596,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2821,Z7350,Z2821,Z2821⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3645,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1044,(R Z5212 u36 36),Z1044,Z1044⟩,⟨(R u101 Z1996 101),Z6618,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2832,Z7367,Z2832,Z2832⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3854,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1351,(R (R Z5634 u48 48) u120 120),Z1351,Z1351⟩,⟨(R u101 Z2304 101),(R Z6814 u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7697,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z634,(R Z4710 u120 120),Z634,Z634⟩,⟨Z1515,(R Z5956 u6 6),Z1515,Z1515⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6956 u6 6),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3205⟩,⟨⟨(R (R u16 (R (R Z803 u8 8) u12 12) 16) u48 48),(R (R Z5015 u12 12) u36 36),(R (R u16 (R (R Z803 u8 8) u12 12) 16) u48 48),(R (R u16 (R (R Z803 u8 8) u12 12) 16) u48 48)⟩,⟨(R Z1787 u36 36),(R Z6094 u6 6),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2656,Z7091,Z2656,Z2656⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3718,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1135 88),(R (R Z5378 u36 36) u120 120),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R Z2058 u120 120),(R Z6715 u6 6),(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨Z2865,Z7392,Z2865,Z2865⟩⟩,⟨⟨Z352,(R Z4050 u12 12),Z352,Z352⟩,⟨(R u91 Z1387 91),(R Z5736 u48 48),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2356,Z6854,Z2356,Z2356⟩,⟨(R Z3103 u108 108),Z7783,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z670,(R Z4920 u12 12),Z670,Z670⟩,⟨Z1545,Z6007,Z1545,Z1545⟩,⟨Z2548,(R Z6988 u6 6),Z2548,Z2548⟩,Z3247⟩,⟨⟨Z905,(R Z5042 u12 12),Z905,Z905⟩,⟨Z1851,Z6138,Z1851,Z1851⟩,⟨(R Z2694 u120 120),Z7124,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3753,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1180 88),(R Z5439 u120 120),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6739,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2936 121),Z7537,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4162 u48 48),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1424 91),(R Z5774 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2380,Z6881,Z2380,Z2380⟩,⟨Z3155,Z7813,Z3155,Z3155⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R Z4958 u12 12),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R u91 Z1590 91),(R Z6047 u6 6),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u98 Z2579 98),(R Z7015 u6 6),(R u98 Z2579 98),(R u98 Z2579 98)⟩,Z3275⟩,⟨⟨(R u27 Z941 27),Z5090,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1893 101),Z6166,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u101 Z2740 101),Z7158,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3495⟩⟩,⟨⟨⟨Z139,Z3814,Z139,Z139⟩,⟨(R (R u88 Z1249 88) u120 120),(R (R Z5547 u36 36) u120 120),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨(R (R u44 (R (R Z2245 u12 12) u36 36) 44) u48 48),Z6776,(R (R u44 (R (R Z2245 u12 12) u36 36) 44) u48 48),(R (R u44 (R (R Z2245 u12 12) u36 36) 44) u48 48)⟩,⟨(R u121 Z2973 121),(R Z7597 u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4542,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1498 u85 85),(R (R Z5849 u48 48) u120 120),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2416,(R Z6921 u6 6),Z2416,Z2416⟩,⟨Z3186,Z7849,Z3186,Z3186⟩⟩,⟨⟨Z764,(R Z4985 u12 12),Z764,Z764⟩,⟨(R Z1655 u80 80),(R Z6078 u6 6),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2626,Z7054,Z2626,Z2626⟩,(R Z3315 u120 120)⟩,⟨⟨(R Z1011 u24 24),Z5127,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u101 Z1941 101),(R Z6441 u85 85),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2800 u120 120),Z7315,(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3661,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1065,(R Z5248 u36 36),Z1065,Z1065⟩,⟨(R u101 Z2000 101),Z6660,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2850,Z7373,Z2850,Z2850⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3861,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1357 u74 74),(R Z5643 u120 120),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u101 Z2313 101),Z6831,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u44 Z3066 44),Z7707,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z642,(R Z4905 u12 12),Z642,Z642⟩,⟨Z1524,Z5965,Z1524,Z1524⟩,⟨(R u57 Z2490 57),(R (R Z6962 u6 6) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3209⟩,⟨⟨(R u1 Z849 1),(R (R Z5019 u12 12) u36 36),(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1800,(R Z6100 u6 6),Z1800,Z1800⟩,⟨Z2665,(R Z7098 u85 85),Z2665,Z2665⟩,Z3386⟩⟩,⟨⟨⟨Z35,Z3729,Z35,Z35⟩,⟨Z1139,(R (R Z5399 u48 48) u120 120),Z1139,Z1139⟩,⟨(R u121 Z2100 121),(R Z6722 u6 6),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2873,Z7396,Z2873,Z2873⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R (R Z4083 u12 12) u36 36),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u91 Z1392 91),(R Z5749 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2366,Z6859,Z2366,Z2366⟩,⟨(R u57 Z3112 57),Z7787,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u16 Z675 16),(R (R Z4930 u12 12) u48 48),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1550,Z6020,Z1550,Z1550⟩,⟨Z2559,(R Z7001 u6 6),Z2559,Z2559⟩,Z3258⟩,⟨⟨Z909,(R (R Z5051 u12 12) u120 120),Z909,Z909⟩,⟨(R u98 Z1860 98),Z6148,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R Z2698 u120 120),Z7137,(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3763,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1184 88),Z5452,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u44 Z2177 44),Z6744,(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨(R u121 Z2941 121),Z7542,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z455 u74 74),Z4198,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1429 91),(R Z5780 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2395,(R (R Z6888 u6 6) u85 85),Z2395,Z2395⟩,⟨Z3168,Z7817,Z3168,Z3168⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R (R Z4962 u12 12) u120 120),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R u91 Z1598 91),(R (R Z6052 u6 6) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u98 Z2584 98),(R Z7025 u6 6),(R u98 Z2584 98),(R u98 Z2584 98)⟩,(R Z3285 u48 48)⟩,⟨⟨(R u91 Z973 91),Z5096,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1901 101),Z6264,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2764,Z7163,Z2764,Z2764⟩,Z3517⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3824,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5587,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R u44 (R (R Z2249 u12 12) u36 36) 44) u48 48),Z6795,(R (R u44 (R (R Z2249 u12 12) u36 36) 44) u48 48),(R (R u44 (R (R Z2249 u12 12) u36 36) 44) u48 48)⟩,⟨(R u121 Z2977 121),(R Z7602 u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4574 u36 36) u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1502,(R Z5853 u120 120),Z1502,Z1502⟩,⟨Z2424,(R Z6927 u6 6),Z2424,Z2424⟩,Z3193⟩,⟨⟨Z770,(R Z4990 u12 12),Z770,Z770⟩,⟨(R u98 Z1749 98),(R Z6082 u6 6),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2639,Z7060,Z2639,Z2639⟩,Z3321⟩,⟨⟨(R u88 Z1021 88),(R Z5141 u48 48),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u37 Z1961 37),Z6504,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2804,(R Z7324 u85 85),Z2804,Z2804⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3668,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1095,(R Z5297 u48 48),Z1095,Z1095⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6678,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R Z2855 u120 120),Z7383,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z321 u8 8),Z3874,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u91 Z1378 91),(R (R Z5689 u48 48) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2322 101),Z6836,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3074,Z7720,Z3074,Z3074⟩⟩,⟨⟨Z647,(R (R Z4911 u12 12) u36 36),Z647,Z647⟩,⟨Z1532,(R Z5978 u85 85),Z1532,Z1532⟩,⟨(R u121 Z2523 121),(R (R Z6967 u6 6) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3225⟩,⟨⟨Z883,(R (R Z5029 u12 12) u48 48),Z883,Z883⟩,⟨(R Z1813 u97 97),Z6115,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R Z2673 u36 36),(R Z7103 u85 85),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3742,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1148,(R Z5404 u120 120),Z1148,Z1148⟩,⟨(R Z2112 u97 97),(R Z6727 u6 6),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u57 Z2916 57),(R Z7499 u85 85),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z4102 u12 12),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u27 Z1396 27),(R (R Z5761 u36 36) u48 48),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2370,Z6870,Z2370,Z2370⟩,⟨(R u121 Z3136 121),Z7803,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 (R u10 Z683 10) 16),(R (R Z4945 u12 12) u48 48),(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,⟨(R u27 Z1559 27),(R Z6031 u6 6),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2567 u34 34),(R Z7006 u6 6),(R Z2567 u34 34),(R Z2567 u34 34)⟩,Z3263⟩,⟨⟨Z929,(R Z5055 u12 12),Z929,Z929⟩,⟨(R u37 Z1881 37),Z6155,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u37 Z2708 37),Z7142,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3776,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1229 88),(R Z5471 u36 36),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2209,Z6765,Z2209,Z2209⟩,⟨(R u121 Z2945 121),Z7554,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R u10 Z482 10) u12 12),(R Z4330 u36 36),(R (R u10 Z482 10) u12 12),(R (R u10 Z482 10) u12 12)⟩,⟨Z1455,(R (R Z5798 u48 48) u120 120),Z1455,Z1455⟩,⟨(R Z2403 u48 48),(R Z6895 u6 6),(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨Z3173,Z7837,Z3173,Z3173⟩⟩,⟨⟨(R u16 Z727 16),(R (R Z4969 u12 12) u36 36),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u16 Z1622 16),(R Z6066 u6 6),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2594,(R Z7029 u6 6),Z2594,Z2594⟩,Z3293⟩,⟨⟨Z985,Z5115,Z985,Z985⟩,⟨(R u101 (R u98 Z1932 98) 101),Z6284,(R u101 (R u98 Z1932 98) 101),(R u101 (R u98 Z1932 98) 101)⟩,⟨(R Z2776 u38 38),Z7168,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3524⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3828,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5601 u48 48),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2284 37),Z6801,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2981 121),(R Z7609 u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R Z4633 u120 120),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1506,(R Z5869 u120 120),Z1506,Z1506⟩,⟨Z2432,(R Z6931 u6 6),Z2432,Z2432⟩,Z3197⟩,⟨⟨(R Z774 u80 80),(R (R Z4995 u12 12) u48 48),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u98 Z1758 98),(R Z6086 u6 6),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2645,Z7065,Z2645,Z2645⟩,Z3327⟩,⟨⟨(R u88 Z1028 88),(R (R Z5153 u36 36) u120 120),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u37 Z1971 37),Z6588,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2810,(R Z7331 u85 85),Z2810,Z2810⟩,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1113,(R Z5366 u48 48),Z1113,Z1113⟩,⟨(R u72 Z2044 72),Z6694,(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨Z2860,Z7388,Z2860,Z2860⟩⟩,⟨⟨Z326,Z3882,Z326,Z326⟩,⟨(R u91 Z1382 91),(R Z5725 u48 48),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2350 u38 38) u48 48),Z6850,(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨(R Z3099 u108 108),Z7771,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z665,(R Z4915 u12 12),Z665,Z665⟩,⟨Z1538,Z5998,Z1538,Z1538⟩,⟨(R Z2537 u97 97),(R Z6983 u6 6),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3239⟩,⟨⟨Z896,(R (R (R Z5038 u12 12) u48 48) u120 120),Z896,Z896⟩,⟨(R u98 Z1845 98),Z6126,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2682,Z7119,Z2682,Z2682⟩,Z3420⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3747,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1167,(R Z5412 u120 120),Z1167,Z1167⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6732,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u121 Z2931 121),Z7531,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4138,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u27 Z1403 27),(R (R (R Z5770 u36 36) u48 48) u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2376,Z6875,Z2376,Z2376⟩,⟨(R u121 Z3143 121),Z7807,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z705,(R Z4952 u12 12),Z705,Z705⟩,⟨(R u27 Z1571 27),(R Z6039 u6 6),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u98 Z2573 98),(R Z7011 u6 6),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3268⟩,⟨⟨Z933,Z5071,Z933,Z933⟩,⟨(R (R u37 Z1888 37) u38 38),Z6160,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u101 Z2729 101),Z7148,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1238 88),(R Z5492 u48 48),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R Z2220 u108 108),Z6771,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2951 57),Z7564,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4486 u48 48),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1483,(R Z5842 u48 48),Z1483,Z1483⟩,⟨Z2409,(R Z6899 u6 6),Z2409,Z2409⟩,⟨Z3178,Z7841,Z3178,Z3178⟩⟩,⟨⟨(R u16 Z733 16),(R Z4980 u12 12),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u88 Z1641 88),(R Z6070 u6 6),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2604,(R Z7033 u6 6),Z2604,Z2604⟩,Z3306⟩,⟨⟨Z1004,(R Z5120 u48 48),Z1004,Z1004⟩,⟨(R u101 (R u98 Z1937 98) 101),Z6393,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨Z2784,Z7309,Z2784,Z2784⟩,Z3540⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3835,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u10 Z1321 10),(R Z5612 u36 36),(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u37 Z2291 37),(R Z6807 u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7621 u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R Z4662 u48 48),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨Z1511,(R Z5878 u6 6),Z1511,Z1511⟩,⟨Z2469,(R Z6951 u6 6),Z2469,Z2469⟩,Z3201⟩,⟨⟨(R (R u16 (R (R Z799 u8 8) u12 12) 16) u48 48),(R (R Z5008 u12 12) u120 120),(R (R u16 (R (R Z799 u8 8) u12 12) 16) u48 48),(R (R u16 (R (R Z799 u8 8) u12 12) 16) u48 48)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z6090 u6 6),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2649,Z7086,Z2649,Z2649⟩,Z3352⟩,⟨⟨(R u88 Z1032 88),(R Z5175 u48 48),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u101 Z1985 101),Z6606,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2827,Z7351,Z2827,Z2827⟩,Z3619⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35583 ok35583)
