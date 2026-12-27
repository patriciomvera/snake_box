import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s38947 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3277083) (lf 999907975236206606) (lf 155655)) (node (lf 7181131821) (lf 878307492936286266) (lf 15838576720) (lf 7181131821)) (node (lf 5436465167) (lf 125357748256868) (lf 5436465167) (lf 5436465167)) (node (lf 13429788193594314407980) (lf 1062977063395098728) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14161207443) (lf 3260753) (lf 990873288056635412) (lf 14161207443)) (node (lf 93696104730989123072213014) (lf 1135030264486920288) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1794139) (lf 107756703342604) (lf 1794139) (lf 1794139)) (node (lf 9224480056518695862450) (lf 999889283538255880) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10404369013426501148690) (lf 3539325) (lf 8781641055673546145818) (lf 10404369013426501148690)) (node (lf 35738221912093) (lf 7822284264148849655836) (lf 35738221912093) (lf 35738221912093)) (node (lf 8265145767599913156766) (lf 1112496870435356698) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926889492541) (lf 122052099031052) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1008911880251736216) (lf 1116979578335592478) (lf 130854501072956) (lf 1008911880251736216)) (node (lf 1630403) (lf 123152819290156) (lf 1630403) (lf 1630403)) (node (lf 131407277777123) (lf 1112516664463523908) (lf 131407277777123) (lf 131407277777123)) (node (lf 70926889525313) (lf 17180917772) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1204363) (lf 3195179) (lf 17180917774) (lf 1204363)) (node (lf 59926403915789) (lf 954870336271843392) (lf 127558113624156) (lf 59926403915789)) (node (lf 5839167571) (lf 1035953266137808996) (lf 5839167571) (lf 5839167571)) (node (lf 61030076833839) (lf 107756703023112) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 99516339626131) (lf 3162463) (lf 8707863083279293595668) (lf 99516339626131)) (node (lf 3825639465) (lf 1135033563021803622) (lf 3825639465) (lf 3825639465)) (node (lf 14698569883) (lf 140754065293324) (lf 14698569883) (lf 14698569883)) (node (lf 16980549861) (lf 1044942872669356040) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537050976269) (lf 109961364463640) (lf 107763145932836) (lf 33537050976269)) (node (lf 106115557138589) (lf 1026906484464451612) (lf 106115557138589) (lf 106115557138589)) (node (lf 140752589668572) (lf 891811143516471332) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224719069) (lf 84667764260876) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10773348927599102173218) (lf 1135014319756378152) (lf 990899676335702084) (lf 10773348927599102173218)) (node (lf 12027736546106338197510) (lf 7822284277342989189172) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528037642343) (lf 1112510067527876678) (lf 66528037642343) (lf 66528037642343)) (node (lf 141304224555201) (lf 738671705165299726) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2617368583) (lf 3391803) (lf 7305604288900155785236) (lf 2617368583)) (node (lf 1581225) (lf 123158725681248) (lf 8781650099156684619868) (lf 1581225)) (node (lf 46734814781461) (lf 84665818103816) (lf 46734814781461) (lf 46734814781461)) (node (lf 70926084202601) (lf 5368823816) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 5838725143) (lf 3539303) (lf 7231970438291049119770) (lf 5838725143)) (node (lf 16711622809) (lf 702645112269930520) (lf 16711622809) (lf 16711622809)) (node (lf 12839492374438441811996) (lf 135804450734094) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 13872528070710259515496) (lf 130849266335752) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 17044242358287) (lf 837755301926486044) (lf 1071946878650286116) (lf 17044242358287)) (node (lf 4228243487) (lf 900825489865179176) (lf 4228243487) (lf 4228243487)) (node (lf 59930162274341) (lf 1071955128611618852) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023726687) (lf 891816085010481164) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1368103) (lf 126453166161964) (lf 9445723865418042146884) (lf 1368103)) (node (lf 127556839325892) (lf 1035937877941076026) (lf 127556839325892) (lf 127556839325892)) (node (lf 136904835899561) (lf 140746078945331) (lf 136904835899561) (lf 136904835899561)) (node (lf 3514795) (lf 10334978062) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1215997190170861574) (lf 3260741) (lf 8117414150532183326740) (lf 1215997190170861574)) (node (lf 93091568025198314593337380) (lf 1135023667417153620) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 990909030104334484) (lf 122052099334152) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 811091) (lf 1071938082556772360) (lf 811091) (lf 811091))) (node (node (lf 1261038683667218440) (lf 3424627) (lf 8781541976481743814682) (lf 1261038683667218440)) (node (lf 1126003273486450842) (lf 864776894657429532) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 69825498701911) (lf 891794098066341908) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389615675) (lf 1153043558988234760) (lf 8389615675) (lf 8389615675))) (node (node (lf 12953313437) (lf 1116999920441557020) (lf 9445804912619148918820) (lf 12953313437)) (node (lf 1441222253865320508) (lf 98963563118636) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 128108474179749) (lf 1062952874139287612) (lf 128108474179749) (lf 128108474179749)) (node (lf 9408965512754617893054) (lf 999907975236206604) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 57727112224777) (lf 107214061568046) (lf 127556637229126) (lf 57727112224777)) (node (lf 1794255) (lf 1135012667536048192) (lf 1794255) (lf 1794255)) (node (lf 1007723) (lf 1044956066809086003) (lf 1007723) (lf 1007723)) (node (lf 3260687) (lf 891816085010481166) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548883) (lf 3490079) (lf 1153030364848504846) (lf 548883)) (node (lf 1342104577880981538) (lf 1008908580441292858) (lf 1044956066809086032) (lf 1342104577880981538)) (node (lf 7449862223) (lf 136352864600176) (lf 7449862223) (lf 7449862223)) (node (lf 1135037413930598604) (lf 1153049056546455603) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 15944596496403) (lf 3391829) (lf 1153002877057892372) (lf 15944596496403)) (node (lf 1515671) (lf 1035953271707844708) (lf 1515671) (lf 1515671)) (node (lf 6241869851) (lf 108859637678092) (lf 6241869851) (lf 6241869851)) (node (lf 8121131093) (lf 1153011673150554120) (lf 8121131093) (lf 8121131093))) (node (node (lf 6862900449933387776138) (lf 3473791) (lf 9445777885523826507802) (lf 6862900449933387776138)) (node (lf 68723570810925) (lf 954873082634993692) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371950412022486253726) (lf 10335739930) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 114852675792889672658419804) (lf 693635708220506124) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 811043) (lf 810740301231980584) (lf 8781641074365243818044) (lf 811043)) (node (lf 1459221260487139394) (lf 136347495825452) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 128108608413863) (lf 1071964471440556100) (lf 128108608413863) (lf 128108608413863)) (node (lf 70926620958785) (lf 1071977664975962124) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1597587) (lf 3440943) (lf 1071977664975962126) (lf 1597587)) (node (lf 7449468967) (lf 1026927930309902400) (lf 127558247841886) (lf 7449468967)) (node (lf 6107586579) (lf 1135043453861691504) (lf 6107586579) (lf 6107586579)) (node (lf 110621361578709332567638062) (lf 120952453169160) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 6641530511650192507012) (lf 3375457) (lf 9445777882225291624468) (lf 6641530511650192507012)) (node (lf 4362543129) (lf 138547794247792) (lf 4362543129) (lf 4362543129)) (node (lf 68725987057755) (lf 135800692178958) (lf 68725987057755) (lf 68725987057755)) (node (lf 16443547829) (lf 13288128520) (lf 16443547829) (lf 16443547829))) (node (node (lf 10537361557) (lf 83572212760600) (lf 8781532974780047196196) (lf 10537361557)) (node (lf 1135012671898730676) (lf 1116978477548830748) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 15504023779) (lf 135800692539428) (lf 15504023779) (lf 15504023779)) (node (lf 141304224522429) (lf 1044919782924828684) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 125905424130211) (lf 102263909990444) (lf 1071964470836330564) (lf 125905424130211)) (node (lf 127008023060679) (lf 954873084245606452) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454227497) (lf 1153057307581481030) (lf 62129454227497) (lf 62129454227497)) (node (lf 9482770506747171569856) (lf 81369229328398) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 108862792450183) (lf 3277117) (lf 8559982885914686996500) (lf 108862792450183)) (node (lf 483379) (lf 13422911600) (lf 8781713149551467921500) (lf 483379)) (node (lf 12544200348022960848916) (lf 103366105989128) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 62129722695761) (lf 127550328258568) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14429659287) (lf 3244397) (lf 8560136011600552755226) (lf 14429659287)) (node (lf 4094124059) (lf 109961364242456) (lf 4094124059) (lf 4094124059)) (node (lf 139103322218701) (lf 135805256138766) (lf 139103322218701) (lf 139103322218701)) (node (lf 13872528070710259417144) (lf 15570108424) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 52231030431771) (lf 109961632899100) (lf 127554355527716) (lf 52231030431771)) (node (lf 17114341567) (lf 109962437984296) (lf 17114341567) (lf 17114341567)) (node (lf 107598678076773038304034852) (lf 882808889044140092) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 141304358985967) (lf 1071960072789655564) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 6912548903) (lf 136348770959404) (lf 9445732872617296904260) (lf 6912548903)) (node (lf 745551) (lf 1135009369001164858) (lf 745551) (lf 745551)) (node (lf 1049465172316979368) (lf 15570722920) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3211529) (lf 846766893925957646) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9961593105864873598982) (lf 3211591) (lf 882786896194338836) (lf 9961593105864873598982)) (node (lf 101716973625493) (lf 1117010364661170262) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269653250196) (lf 135805256138760) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2007267) (lf 882790193923571720) (lf 2007267) (lf 2007267))) (node (node (lf 1269787) (lf 3252619) (lf 1044919782925271066) (lf 1269787)) (node (lf 35738222026797) (lf 1134992876326191132) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825364451359) (lf 1044916484390150164) (lf 69825364451359) (lf 69825364451359)) (node (lf 16980599003) (lf 1071986461069115400) (lf 16980599003) (lf 16980599003))) (node (node (lf 1843359) (lf 1144021518205829148) (lf 8560172059089269456956) (lf 1843359)) (node (lf 12953559225) (lf 102262098051116) (lf 12953559225) (lf 12953559225)) (node (lf 134705543946405) (lf 891820486345408580) (lf 134705543946405) (lf 134705543946405)) (node (lf 70927023841377) (lf 1153030364848504844) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 11342766245) (lf 878304193998700596) (lf 8560280150977884684358) (lf 11342766245)) (node (lf 1925315) (lf 9372081002112122585152) (lf 1925315) (lf 1925315)) (node (lf 16040943843) (lf 1062970466325332060) (lf 16040943843) (lf 16040943843)) (node (lf 3391763) (lf 1071960072789655566) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 127550328799246) (lf 1138821)) (node (lf 1342130966965370914) (lf 107214866874426) (lf 1044957166320730192) (lf 1342130966965370914)) (node (lf 16040714439) (lf 1144030862041284692) (lf 16040714439) (lf 16040714439)) (node (lf 1135037413930598604) (lf 1071986465699643500) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 29139004497941) (lf 3408215) (lf 129752305074196) (lf 29139004497941)) (node (lf 1466519) (lf 1117018065000661092) (lf 1466519) (lf 1466519)) (node (lf 8255135771) (lf 2023436) (lf 8255135771) (lf 8255135771)) (node (lf 8389566517) (lf 1044938474622779400) (lf 8389566517) (lf 8389566517))) (node (node (lf 8043618172539877081226) (lf 9329049667) (lf 7305757420083579682852) (lf 8043618172539877081226)) (node (lf 95509714830349899919622172) (lf 1117002669220626460) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 70925010329681) (lf 1044919783932100634) (lf 70925010329681) (lf 70925010329681)) (node (lf 114852675792886373586534460) (lf 9932275724) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 24741763391523) (lf 109962438205480) (lf 108864805060676) (lf 24741763391523)) (node (lf 8412670172896167502018) (lf 900825490267832366) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9076870068535266394278) (lf 1153029265337278532) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304359002361) (lf 1071978764487606284) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 13221666949) (lf 3473717) (lf 1153043558988234766) (lf 13221666949)) (node (lf 61027123585039) (lf 1116998270033264704) (lf 129757942218856) (lf 61027123585039)) (node (lf 14295916691) (lf 12013461512) (lf 14295916691) (lf 14295916691)) (node (lf 140203773255855) (lf 130849265778696) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 7822230220957683957892) (lf 3391845) (lf 6936714446720102334490) (lf 7822230220957683957892)) (node (lf 8120639513) (lf 1135043454868357240) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057749) (lf 5369126926) (lf 68725987057749) (lf 68725987057749)) (node (lf 1040503) (lf 1062958370958917640) (lf 1040503) (lf 1040503))) (node (node (lf 121506572230805) (lf 711654512359882780) (lf 8191246171619522560036) (lf 121506572230805)) (node (lf 1135012671898681500) (lf 9372062967922403770396) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1876069) (lf 990882084149420068) (lf 1876069) (lf 1876069)) (node (lf 139104127525053) (lf 891802890870751244) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 125905424130181) (lf 107215269134380) (lf 127556503011396) (lf 125905424130181)) (node (lf 8486466157489772093634) (lf 1008905280094470196) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282196226605860044840) (lf 2023504) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3162371) (lf 1044916484389896206) (lf 3162371) (lf 3162371)))) (node (node (node (lf 145138219417609) (lf 3408193) (lf 7305649324896429572116) (lf 145138219417609)) (node (lf 1532083) (lf 138551888011388) (lf 9445777922907221852254) (lf 1532083)) (node (lf 121510330785989) (lf 5369126920) (lf 121510330785989) (lf 121510330785989)) (node (lf 13577380161132323209296) (lf 846758097832804360) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 14429708439) (lf 3309935) (lf 107762474844186) (lf 14429708439)) (node (lf 8254873627) (lf 7084306414808068325404) (lf 8254873627) (lf 8254873627)) (node (lf 8265136760400524181660) (lf 140749501890574) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1153058410315284712) (lf 999920069864292360) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10551960982613777367054) (lf 1008892087766876188) (lf 8191345250811324891172) (lf 10551960982613777367054)) (node (lf 12819226783) (lf 9150611973642008690728) (lf 12819226783) (lf 12819226783)) (node (lf 130307497681093) (lf 16577429564) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304358756543) (lf 999906875724562444) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 15503515811) (lf 139647305891884) (lf 8781713136357328388164) (lf 15503515811)) (node (lf 876635) (lf 109964048597056) (lf 876635) (lf 876635)) (node (lf 1925227) (lf 15838666860) (lf 1925227) (lf 1925227)) (node (lf 3195149) (lf 11006148622) (lf 3195149) (lf 3195149)))) (node (node (node (lf 5570207763) (lf 3162443) (lf 8560172037099036901396) (lf 5570207763)) (node (lf 134702322458773) (lf 1026943873429831776) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104419007622332438) (lf 135805658841096) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023635) (lf 1062934181702746120) (lf 2023635) (lf 2023635))) (node (node (lf 32437673615379) (lf 3449251) (lf 120956614574106) (lf 32437673615379)) (node (lf 33539064504349) (lf 8264952078723155656732) (lf 33539064504349) (lf 33539064504349)) (node (lf 105785658223678075989245982) (lf 1062947928283119636) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 17114816699) (lf 84664140283916) (lf 17114816699) (lf 17114816699))) (node (node (lf 15100780697) (lf 878300893987373086) (lf 108864268189756) (lf 15100780697)) (node (lf 1581241) (lf 105560632983596) (lf 1581241) (lf 1581241)) (node (lf 9003056068993060733092) (lf 13153894451) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 70927023808577) (lf 127550328799244) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 15637749925) (lf 1008913530995081268) (lf 8560289158177139441734) (lf 15637749925)) (node (lf 8634058124478226382986) (lf 1135023667752697940) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 62129722712165) (lf 1044957166320730163) (lf 62129722712165) (lf 62129722712165)) (node (lf 3408153) (lf 999906875724562446) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1138823) (lf 3424553) (lf 14898937870) (lf 1138823)) (node (lf 4094009357) (lf 1144021520219095098) (lf 1071984262045827152) (lf 4094009357)) (node (lf 184724396580942) (lf 1144037459111051360) (lf 184724396580942) (lf 184724396580942)) (node (lf 62129856929839) (lf 81365202731016) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10182836931263069331474) (lf 3539287) (lf 8560280123490093989908) (lf 10182836931263069331474)) (node (lf 1368215) (lf 1144039662764933220) (lf 1368215) (lf 1368215)) (node (lf 14832853147) (lf 127550328561676) (lf 14832853147) (lf 14832853147)) (node (lf 16980582645) (lf 107757508788232) (lf 16980582645) (lf 16980582645))) (node (node (lf 51129237069845) (lf 756688309610414104) (lf 8707709969688055742500) (lf 51129237069845)) (node (lf 139101174472891) (lf 1008892085954936860) (lf 139101174472891) (lf 139101174472891)) (node (lf 141302345490653) (lf 846775147242684452) (lf 141302345490653) (lf 141302345490653)) (node (lf 139105067180253) (lf 1153002877057400844) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 55528894308389) (lf 1026927928699289640) (lf 8707755023276515573828) (lf 55528894308389)) (node (lf 8412670172895966150788) (lf 9150593962542034059310) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 13288128563) (lf 1908841) (lf 1908841)) (node (lf 141304358969537) (lf 1071986461069115404) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1543577607) (lf 3424567) (lf 1153051255569743886) (lf 1543577607)) (node (lf 130854635823270) (lf 1144019867797536832) (lf 140753327095916) (lf 130854635823270)) (node (lf 8043744303020015894674) (lf 16575987720) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1144045712696787118) (lf 90162369511432) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 2080579607) (lf 3359079) (lf 90170288537626) (lf 2080579607)) (node (lf 16711622837) (lf 1144052853146370172) (lf 16711622837) (lf 16711622837)) (node (lf 12839492374438441861204) (lf 1466382) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2089207) (lf 120952453726216) (lf 2089207) (lf 2089207))) (node (node (lf 14832607389) (lf 107212853051420) (lf 990882084149657636) (lf 14832607389)) (node (lf 4362592287) (lf 9150593953745941037086) (lf 4362592287) (lf 4362592287)) (node (lf 59930430971973) (lf 1044933530847346724) (lf 59930430971973) (lf 59930430971973)) (node (lf 9445872513899808129212) (lf 999889283538255884) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1026913085091496068) (lf 117657073008684) (lf 8191345268403510935620) (lf 1026913085091496068)) (node (lf 8486466157489704943750) (lf 1135006070466281524) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835915977) (lf 129749620490291) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293443) (lf 846761396367736846) (lf 3293443) (lf 3293443)))) (node (node (node (lf 147337511141389) (lf 3547567) (lf 8781388850795878055956) (lf 147337511141389)) (node (lf 33538930286629) (lf 1026937272601968724) (lf 9445804950002544263272) (lf 33538930286629)) (node (lf 121510330671253) (lf 1466376) (lf 121510330671253) (lf 121510330671253)) (node (lf 958515) (lf 990873288056143880) (lf 958515) (lf 958515))) (node (node (lf 13745439023113) (lf 3457393) (lf 8781532969282489057306) (lf 13745439023113)) (node (lf 138001528610971) (lf 756690506821730332) (lf 138001528610971) (lf 138001528610971)) (node (lf 9298167940976408625308) (lf 882803943187972116) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1153058410315186360) (lf 1153042459476590600) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14966579351) (lf 85771236016156) (lf 8707863092075386617892) (lf 14966579351)) (node (lf 1581121) (lf 837768490630152236) (lf 1581121) (lf 1581121)) (node (lf 130307766132933) (lf 1044938474622779443) (lf 130307766132933) (lf 130307766132933)) (node (lf 9445881521099734106334) (lf 1153029265336860684) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1384489) (lf 864786795295408174) (lf 999907975236288582) (lf 1384489)) (node (lf 1794253) (lf 9150593972437638709312) (lf 1794253) (lf 1794253)) (node (lf 7449960547) (lf 15972884590) (lf 7449960547) (lf 7449960547)) (node (lf 3326221) (lf 1062939679260966926) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10134659219) (lf 3342667) (lf 8560181044298291658772) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 1117015862219309152) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951430) (lf 7986069516) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056371) (lf 891802890870751240) (lf 2056371) (lf 2056371))) (node (node (lf 10404224882845128286226) (lf 3219847) (lf 130852219371546) (lf 10404224882845128286226)) (node (lf 68723570860061) (lf 900822190524940316) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202833862863) (lf 1153019920830693396) (lf 140202833862863) (lf 140202833862863)) (node (lf 2072701) (lf 108856348885004) (lf 2072701) (lf 2072701))) (node (node (lf 1581209) (lf 954870333990141982) (lf 120958896275516) (lf 1581209)) (node (lf 581699) (lf 125357748158508) (lf 581699) (lf 581699)) (node (lf 57731273482311) (lf 990899682174271556) (lf 57731273482311) (lf 57731273482311)) (node (lf 70926889590897) (lf 14898937868) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 3154485283) (lf 107214464221236) (lf 8781695123058330501190) (lf 3154485283)) (node (lf 1695823) (lf 123158725001312) (lf 1695823) (lf 1695823)) (node (lf 68727060930605) (lf 1071978769118249054) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522841) (lf 1153029265336860686) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 286727) (lf 3293467) (lf 1044943972181000206) (lf 286727)) (node (lf 3959808035) (lf 109963646165050) (lf 15972810832) (lf 3959808035)) (node (lf 6375989319) (lf 1117018065336205412) (lf 6375989319) (lf 6375989319)) (node (lf 13429788191944845590572) (lf 1071984266676387944) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14161240211) (lf 3293521) (lf 999880487445594132) (lf 14161240211)) (node (lf 1515699) (lf 1144037459983581280) (lf 1515699) (lf 1515699)) (node (lf 6376104027) (lf 107764152565772) (lf 6376104027) (lf 6376104027)) (node (lf 2007157) (lf 1044925280483049480) (lf 2007157) (lf 2007157))) (node (node (lf 102814874558611) (lf 3359103) (lf 9445723842328297963546) (lf 102814874558611)) (node (lf 68723839311917) (lf 8265006121918684200988) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918371161194654) (lf 84667764465690) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889361469) (lf 127550328258572) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1335331) (lf 1134993976845107230) (lf 140750105870396) (lf 1335331)) (node (lf 1728707) (lf 1117015860944044076) (lf 1728707) (lf 1728707)) (node (lf 128108608643271) (lf 1062957276212330564) (lf 128108608643271) (lf 128108608643271)) (node (lf 70926889394241) (lf 999920069864292364) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1335435) (lf 3244331) (lf 999920069864292366) (lf 1335435)) (node (lf 59927477723149) (lf 1008911878976176192) (lf 129757136912476) (lf 59927477723149)) (node (lf 6107603027) (lf 9150621013826612281444) (lf 6107603027) (lf 6107603027)) (node (lf 69826438324271) (lf 108856348868616) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 99516339658901) (lf 3211615) (lf 9445732846229017837588) (lf 99516339658901)) (node (lf 3825639449) (lf 1144040762276560998) (lf 3825639449) (lf 3825639449)) (node (lf 16846119067) (lf 98416222961678) (lf 16846119067) (lf 16846119067)) (node (lf 16980549845) (lf 1062957271447273480) (lf 16980549845) (lf 16980549845))) (node (node (lf 51129237020685) (lf 109964250251288) (lf 8117450188125295378468) (lf 51129237020685)) (node (lf 139101174472885) (lf 9150611967044938924060) (lf 139101174472885) (lf 139101174472885)) (node (lf 6913040483) (lf 1112497970618089508) (lf 6913040483) (lf 6913040483)) (node (lf 141304224719037) (lf 10334978060) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10773348927599370608674) (lf 95666840125484) (lf 999906875724660804) (lf 10773348927599370608674)) (node (lf 12027736550504384708614) (lf 8265006135112823734324) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129454243881) (lf 1112511167039520838) (lf 62129454243881) (lf 62129454243881)) (node (lf 141303956119745) (lf 846758097832804366) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 4764852231) (lf 3440955) (lf 693635711844433940) (lf 4764852231)) (node (lf 12886327464) (lf 125357748936804) (lf 8707908158857985982556) (lf 12886327464)) (node (lf 64327672045637) (lf 98416625664008) (lf 64327672045637) (lf 64327672045637)) (node (lf 62129856913489) (lf 114696) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10268893331) (lf 3309929) (lf 7305757414586021543962) (lf 10268893331)) (node (lf 9150449853405299277976) (lf 7084360455804573614104) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103322218715) (lf 122057803939854) (lf 139103322218715) (lf 139103322218715)) (node (lf 113643749955258445950943288) (lf 140746078945288) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 52228882915351) (lf 878304192388087836) (lf 1153011673150914596) (lf 52228882915351)) (node (lf 8523341871) (lf 954873083440300072) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076773038304280644) (lf 1153019921904435236) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 115457138711704186634747966) (lf 12616957964) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 2751782947) (lf 9329049644) (lf 8560289157077627813956) (lf 2751782947)) (node (lf 15570903238) (lf 109963645943866) (lf 15570903238) (lf 15570903238)) (node (lf 136904835670185) (lf 140746079264848) (lf 136904835670185) (lf 136904835670185)) (node (lf 3547567) (lf 999883785980035086) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1216014782356905990) (lf 3293509) (lf 8560136008302017871892) (lf 1216014782356905990)) (node (lf 93091568025198314593337364) (lf 1144030866671910996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653364884) (lf 122057803939848) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 111830139851395718072385586) (lf 1153002877057400840) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10268893333) (lf 3473779) (lf 10335420442) (lf 10268893333)) (node (lf 1126004372998078618) (lf 109961632120860) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690001951) (lf 81369229582356) (lf 53332690001951) (lf 53332690001951)) (node (lf 8523833403) (lf 1062977062656868360) (lf 8523833403) (lf 8523833403))) (node (node (lf 1302681) (lf 1134992877333479452) (lf 7305793462074738245692) (lf 1302681)) (node (lf 1441222253865320504) (lf 1135006070465789996) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 134706081079493) (lf 1112518862949941308) (lf 134706081079493) (lf 134706081079493)) (node (lf 2105473) (lf 1044943972181000204) (lf 2105473) (lf 2105473))) (node (node (lf 57728185999369) (lf 1116999921649516590) (lf 129755660517446) (lf 57728185999369)) (node (lf 1925327) (lf 1144019866925006912) (lf 1925327) (lf 1925327)) (node (lf 16040960235) (lf 1044956071842349148) (lf 16040960235) (lf 16040960235)) (node (lf 3293455) (lf 12616957966) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548899) (lf 3178789) (lf 655374) (lf 548899)) (node (lf 1342130966160048162) (lf 1008913531397734458) (lf 1062970465587003472) (lf 1342130966160048162)) (node (lf 6375989263) (lf 138551887888496) (lf 6375989263) (lf 6375989263)) (node (lf 138554371817700) (lf 1153049059969204328) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 29138736029715) (lf 3473749) (lf 120956211920916) (lf 29138736029715)) (node (lf 2023609) (lf 125353654616164) (lf 2023609) (lf 2023609)) (node (lf 8255168603) (lf 417804) (lf 8255168603) (lf 8255168603)) (node (lf 8121131061) (lf 882808885621522440) (lf 8121131061) (lf 8121131061))) (node (node (lf 8043492070650799079562) (lf 3309953) (lf 8781713113267584204826) (lf 8043492070650799079562)) (node (lf 68723570810909) (lf 1008916278163537948) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843297) (lf 16577151002) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658419772) (lf 846758097832804364) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 11208532131) (lf 837761898996252712) (lf 8707908141265799938108) (lf 11208532131)) (node (lf 178126521409602) (lf 138546787516460) (lf 178126521409602) (lf 178126521409602)) (node (lf 131407143526599) (lf 1112519962998456388) (lf 131407143526599) (lf 131407143526599)) (node (lf 70926084087873) (lf 1153042459476590604) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1597603) (lf 3375413) (lf 1153042459476590606) (lf 1597603)) (node (lf 4228243471) (lf 1035935129564659776) (lf 129757271130206) (lf 4228243471)) (node (lf 102157552558725185994768402) (lf 1144050653250650224) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140203773485231) (lf 122052099014664) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7822122132367603810436) (lf 3490145) (lf 8781713109969049321492) (lf 7822122132367603810436)) (node (lf 8120705081) (lf 138551552344176) (lf 8120705081) (lf 8120705081)) (node (lf 53332555816989) (lf 103366105989134) (lf 53332555816989) (lf 53332555816989)) (node (lf 16443416757) (lf 990900775847247880) (lf 16443416757) (lf 16443416757))) (node (node (lf 12684861595) (lf 107212585173016) (lf 9445615761434799013924) (lf 12684861595)) (node (lf 9298023808194401697948) (lf 1134992876326748188) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15772475619) (lf 11006271524) (lf 15772475619) (lf 15772475619)) (node (lf 139104664527069) (lf 1153006175592333324) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 125906229436579) (lf 107214866432044) (lf 1153029265336959044) (lf 125906229436579)) (node (lf 127007083520135) (lf 1008916279774150708) (lf 127007083520135) (lf 127007083520135)) (node (lf 66527500738601) (lf 655411) (lf 66527500738601) (lf 66527500738601)) (node (lf 1157564759124213952) (lf 9932275726) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1188972293469052934) (lf 3309885) (lf 8707556838504631844884) (lf 1188972293469052934)) (node (lf 417827) (lf 13423370352) (lf 9445795936206219739228) (lf 417827)) (node (lf 12544308438262509879316) (lf 108856349188104) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 70926084186193) (lf 129749619949576) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10671546515) (lf 3309933) (lf 8781496940485470027802) (lf 10671546515)) (node (lf 8254890043) (lf 9150593950447406153752) (lf 8254890043) (lf 8254890043)) (node (lf 139103322218653) (lf 129754385448974) (lf 139103322218653) (lf 139103322218653)) (node (lf 141303956283625) (lf 15838576648) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 52228882882575) (lf 109964250284060) (lf 129753378816036) (lf 52228882882575)) (node (lf 12819325103) (lf 1117002670025932840) (lf 12819325103) (lf 12819325103)) (node (lf 130307766132963) (lf 12616958003) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304358985951) (lf 107757508788236) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 6912598055) (lf 136352529055788) (lf 8707908145663846449220) (lf 6912598055)) (node (lf 876623) (lf 1144016568390123578) (lf 876623) (lf 876623)) (node (lf 9150634525732254580904) (lf 15570231400) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3227913) (lf 882795691481792526) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204243) (lf 3227975) (lf 107762072190996) (lf 1204243)) (node (lf 103915996881045) (lf 1135024763170685014) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 129754385448968) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 84667764260872) (lf 2007251) (lf 2007251))) (node (node (lf 17044376608787) (lf 3375481) (lf 1062934181703188506) (lf 17044376608787)) (node (lf 35738222026781) (lf 6862999529118679597084) (lf 35738222026781) (lf 35738222026781)) (node (lf 105785658228184424664186958) (lf 1044933529773604884) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16980598971) (lf 1153051255569743880) (lf 16980598971) (lf 16980598971))) (node (node (lf 15101075615) (lf 756691608145297438) (lf 8707746011679214305340) (lf 15101075615)) (node (lf 1581245) (lf 1135009369000722476) (lf 1581245) (lf 1581245)) (node (lf 9003074085041039229124) (lf 1112497972765573188) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 70927023841345) (lf 655372) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 128104447402149) (lf 878307492533633076) (lf 8707854103567829532742) (lf 128104447402149)) (node (lf 1925339) (lf 1008922878186094676) (lf 1925339) (lf 1925339)) (node (lf 16846282987) (lf 1153042459476590643) (lf 16846282987) (lf 16846282987)) (node (lf 3227925) (lf 891820483057057806) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 130849266335758) (lf 1204357)) (node (lf 4094009381) (lf 1116994971498381370) (lf 1071978764487606352) (lf 4094009381)) (node (lf 16040845519) (lf 9150612004428334268512) (lf 16040845519) (lf 16040845519)) (node (lf 138554371768524) (lf 1153057310131617900) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 46731190542357) (lf 3424599) (lf 130851816718356) (lf 46731190542357)) (node (lf 1564839) (lf 1135032459752079460) (lf 1564839) (lf 1564839)) (node (lf 14967087323) (lf 122052099334156) (lf 14967087323) (lf 14967087323)) (node (lf 7852564565) (lf 1062952873400696840) (lf 7852564565) (lf 7852564565))) (node (node (lf 1286173) (lf 702645114081869848) (lf 103365099356196) (lf 1286173)) (node (lf 95509714816837451367415836) (lf 1135017067730141212) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 70925010313297) (lf 1062947928685772826) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224768237) (lf 990873288056143884) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 55528088969251) (lf 109964250382376) (lf 8117459212916736180292) (lf 55528088969251)) (node (lf 7822338331541218279556) (lf 1008916279371497518) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076843046387410583718) (lf 1153057307447263300) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304359002337) (lf 1153043558988234764) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13221798021) (lf 3506485) (lf 1062977062656868366) (lf 13221798021)) (node (lf 11142328850567594819598) (lf 1116999922857476160) (lf 130857453863016) (lf 11142328850567594819598)) (node (lf 14698602707) (lf 98416223772692) (lf 14698602707) (lf 14698602707)) (node (lf 1144045712696983758) (lf 140746078388232) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 7822230220957885309060) (lf 3424613) (lf 7231862351899992031258) (lf 7822230220957885309060)) (node (lf 12953526453) (lf 1135043458626453624) (lf 12953526453) (lf 12953526453)) (node (lf 53332555767837) (lf 12013142030) (lf 53332555767837) (lf 53332555767837)) (node (lf 974951) (lf 1071965570347876360) (lf 974951) (lf 974951))) (node (node (lf 121508719730843) (lf 756690508633669660) (lf 8707755005684329529380) (lf 121508719730843)) (node (lf 1564735) (lf 9372080982320913285148) (lf 1564735) (lf 1564735)) (node (lf 59930162520133) (lf 990890335318802468) (lf 59930162520133) (lf 59930162520133)) (node (lf 9445872513900345131228) (lf 90165322481676) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 125906229436549) (lf 13422911532) (lf 129755526299716) (lf 125906229436549)) (node (lf 7896134315035445444742) (lf 9150593965840568942644) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282196226605860028456) (lf 120952453726259) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3195139) (lf 1062930883167813646) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1269899) (lf 3440961) (lf 738671708118220820) (lf 1269899)) (node (lf 1466531) (lf 138551888470140) (lf 8781713150650979549278) (lf 1466531)) (node (lf 121510330785941) (lf 12013142024) (lf 121510330785941) (lf 121510330785941)) (node (lf 1007733) (lf 882786895388639240) (lf 1007733) (lf 1007733))) (node (node (lf 14429642887) (lf 3342703) (lf 8117450182627737239578) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 900812294920142876) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976811344028) (lf 140754065293326) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9445854497302812360888) (lf 1044956066809085960) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10671579287) (lf 1008913529384468508) (lf 8707854084876131860516) (lf 10671579287)) (node (lf 17114325167) (lf 1035920280788975656) (lf 17114325167) (lf 17114325167)) (node (lf 130307497681061) (lf 990895284127760444) (lf 130307497681061) (lf 130307497681061)) (node (lf 140204578824415) (lf 1044942872669356044) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 15503581351) (lf 139646432993324) (lf 9445795923012080205892) (lf 15503581351)) (node (lf 1486246157188972610) (lf 1117002671636545600) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 7449976939) (lf 16577822828) (lf 7449976939) (lf 7449976939)) (node (lf 3244301) (lf 990882084149297166) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1812127763) (lf 3195211) (lf 8707745989688981749780) (lf 1812127763)) (node (lf 6936804533563976614036) (lf 123154631360608) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609976631495) (lf 140754065293320) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023603) (lf 1071941381091704840) (lf 2023603) (lf 2023603))) (node (node (lf 50029859659795) (lf 3473785) (lf 122056126218266) (lf 50029859659795)) (node (lf 68723570860085) (lf 810733702350274588) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025195735) (lf 1062930883906732052) (lf 123710025195735) (lf 123710025195735)) (node (lf 16846250171) (lf 90162369511436) (lf 16846250171) (lf 16846250171))) (node (node (lf 1581213) (lf 837756401438113822) (lf 8117459208518689669180) (lf 1581213)) (node (lf 17248559289) (lf 1135012667535654956) (lf 17248559289) (lf 17248559289)) (node (lf 9003074083391570215076) (lf 13154803780) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 70927023743073) (lf 130849266335756) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 128105521160357) (lf 1026919680415924276) (lf 8707863110767084290118) (lf 128105521160357)) (node (lf 14832738501) (lf 1144030867007455316) (lf 14832738501) (lf 14832738501)) (node (lf 62129722712109) (lf 1044957171353976926) (lf 62129722712109) (lf 62129722712109)) (node (lf 3424537) (lf 1044942872669356046) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204359) (lf 3457321) (lf 15570108430) (lf 1204359)) (node (lf 7315365933) (lf 109964048818240) (lf 1153049056546455632) (lf 7315365933)) (node (lf 184725470322766) (lf 9298276029010826690656) (lf 184725470322766) (lf 184725470322766)) (node (lf 69826572574823) (lf 84664140267528) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10182981059645553156114) (lf 3195229) (lf 8707854076080038838292) (lf 10182981059645553156114)) (node (lf 9076653869361316282518) (lf 126456924340326) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070931) (lf 127551335628812) (lf 14967070931) (lf 14967070931)) (node (lf 16712114405) (lf 13153894408) (lf 16712114405) (lf 16712114405))) (node (node (lf 33537051025421) (lf 83572212203544) (lf 8781496945983028166692) (lf 33537051025421)) (node (lf 103916399665309) (lf 9150593952646429409308) (lf 103916399665309) (lf 103916399665309)) (node (lf 15101321437) (lf 846766897885577252) (lf 15101321437) (lf 15101321437)) (node (lf 139105067180221) (lf 846761396367736844) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 55528894341157) (lf 1035935127954047016) (lf 8781541999571487998020) (lf 55528894341157)) (node (lf 1630279) (lf 7084387492795500675124) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 13289021510) (lf 62129454243941) (lf 62129454243941)) (node (lf 141304358772929) (lf 1153051255569743884) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2617319431) (lf 3473719) (lf 1153052355081388046) (lf 2617319431)) (node (lf 12953444521) (lf 1144021520621748288) (lf 140753461313646) (lf 12953444521)) (node (lf 1744981) (lf 12012601352) (lf 1744981) (lf 1744981)) (node (lf 1144045712428351662) (lf 103358119657480) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1677910023) (lf 3408231) (lf 8117306067439661121562) (lf 1677910023)) (node (lf 16711688377) (lf 1144052856904466556) (lf 16711688377) (lf 16711688377)) (node (lf 12839366271999406669852) (lf 974862) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2023655) (lf 122052099571720) (lf 2023655) (lf 2023655))) (node (node (lf 121508719730837) (lf 783712106397941788) (lf 999889283538616356) (lf 121508719730837)) (node (lf 8523358271) (lf 1144001175227334686) (lf 8523358271) (lf 8523358271)) (node (lf 59930430971941) (lf 1062939679261089828) (lf 59930430971941) (lf 59930430971941)) (node (lf 9335178535360133824700) (lf 1071946878649925644) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8412526037914533249156) (lf 123154631229484) (lf 8560280149878373056580) (lf 8412526037914533249156)) (node (lf 128106595147973) (lf 1144013269855240244) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915945) (lf 129750358917200) (lf 136904835915945) (lf 136904835915945)) (node (lf 3318163) (lf 882790193923571726) (lf 3318163) (lf 3318163)))) (node (node (node (lf 147337511141389) (lf 3178821) (lf 7231970434992514236436) (lf 147337511141389)) (node (lf 33538661720085) (lf 116561319690324) (lf 9445804952201567518828) (lf 33538661720085)) (node (lf 134705007206549) (lf 2023432) (lf 134705007206549) (lf 134705007206549)) (node (lf 974931) (lf 999880487445102600) (lf 974931) (lf 974931))) (node (node (lf 31337759285257) (lf 3482023) (lf 9445615755937240875034) (lf 31337759285257)) (node (lf 855787295844221082) (lf 9150341751067296202780) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1826911) (lf 882786898811584532) (lf 1826911) (lf 1826911)) (node (lf 2056315) (lf 1044957166320730120) (lf 2056315) (lf 2056315))) (node (node (lf 14966841503) (lf 85769423708188) (lf 8781650068370359042084) (lf 14966841503)) (node (lf 1441187619047702584) (lf 864790088797028396) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 130307766132901) (lf 1044938479656304700) (lf 130307766132901) (lf 130307766132901)) (node (lf 9445881521099734106302) (lf 108857020432396) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 22542605918217) (lf 109964250431534) (lf 1153030364848586822) (lf 22542605918217)) (node (lf 1925325) (lf 9298167925027583557696) (lf 1925325) (lf 1925325)) (node (lf 8255299691) (lf 16577839214) (lf 8255299691) (lf 8255299691)) (node (lf 3162383) (lf 1071946878649925646) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10403094675) (lf 3178833) (lf 8781541973183208931348) (lf 10403094675)) (node (lf 9002857884217955877012) (lf 1117015860944044099) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951382) (lf 90163376324620) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1859795) (lf 90165322481672) (lf 1859795) (lf 1859795))) (node (node (lf 10404368998033204142098) (lf 3391869) (lf 140747824168986) (lf 10404368998033204142098)) (node (lf 35738221977645) (lf 837755300114546716) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202833862815) (lf 806234503587856410) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889607277) (lf 5368823820) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1843353) (lf 1008893187278503966) (lf 122058407919676) (lf 1843353)) (node (lf 680003) (lf 13422690348) (lf 680003) (lf 680003)) (node (lf 61029942616135) (lf 999906881429028932) (lf 61029942616135) (lf 61029942616135)) (node (lf 70926889590881) (lf 15570108428) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 3959808045) (lf 1135014320561684532) (lf 14764703824) (lf 3959808045)) (node (lf 5436465223) (lf 1117015866312949856) (lf 5436465223) (lf 5436465223)) (node (lf 68726792429613) (lf 1153057309192093790) (lf 68726792429613) (lf 68726792429613)) (node (lf 3162395) (lf 108857020432398) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 548871) (lf 3359007) (lf 1062958370958917646) (lf 548871)) (node (lf 7181033507) (lf 109964250529850) (lf 17180917840) (lf 7181033507)) (node (lf 7449731143) (lf 126457259884646) (lf 7449731143) (lf 7449731143)) (node (lf 139104127639781) (lf 1071984262649856104) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 7748434236364146507923) (lf 3342673) (lf 1044916484390387732) (lf 7748434236364146507923)) (node (lf 1564857) (lf 1144037463741677664) (lf 1564857) (lf 1564857)) (node (lf 6241869907) (lf 107760126033932) (lf 6241869907) (lf 6241869907)) (node (lf 8389599349) (lf 1062939679260966920) (lf 8389599349) (lf 8389599349))) (node (node (lf 102815008776339) (lf 3383707) (lf 8560289133987883630618) (lf 102815008776339)) (node (lf 68723839311901) (lf 864776897878818844) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918371161129118) (lf 10335182874) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 68727329366109) (lf 130849265795084) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 303139) (lf 1144001176099864606) (lf 8560280145480326545468) (lf 303139)) (node (lf 1859779) (lf 1135030259721961516) (lf 1859779) (lf 1859779)) (node (lf 131407277777095) (lf 1071964470836232243) (lf 131407277777095) (lf 131407277777095)) (node (lf 70926621089889) (lf 1044956066809085964) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1597579) (lf 3309867) (lf 1044956066809085966) (lf 1597579)) (node (lf 1433647) (lf 1008913531800387648) (lf 130856648556636) (lf 1433647)) (node (lf 5704933395) (lf 1117018059967430756) (lf 5704933395) (lf 5704933395)) (node (lf 110621361578709332567834702) (lf 5368807432) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 117110136316053) (lf 3318163) (lf 8707908119275567382548) (lf 117110136316053)) (node (lf 8120639541) (lf 136348770959472) (lf 8120639541) (lf 8120639541)) (node (lf 1810525) (lf 98416625664014) (lf 1810525) (lf 1810525)) (node (lf 16980549813) (lf 1071964470836232200) (lf 16980549813) (lf 16980549813))) (node (node (lf 51131384569877) (lf 1008889888743620632) (lf 8191237164420267802660) (lf 51131384569877)) (node (lf 139100905971869) (lf 1035913683719208988) (lf 139100905971869) (lf 139100905971869)) (node (lf 7181475939) (lf 90165322604580) (lf 7181475939) (lf 7181475939)) (node (lf 141304224653533) (lf 990876586591076364) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10773348927599370633253) (lf 98965375057964) (lf 1044942872669454404) (lf 10773348927599370633253)) (node (lf 98531217821735768159698950) (lf 864790092018352180) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500754985) (lf 1112516664597741638) (lf 66527500754985) (lf 66527500754985)) (node (lf 1157564759124410592) (lf 882786895388639246) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 13355901063) (lf 3522875) (lf 84672327663636) (lf 13355901063)) (node (lf 1466419) (lf 126457260105830) (lf 8781695135152958406748) (lf 1466419)) (node (lf 51132995510293) (lf 90163376324616) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926084202577) (lf 120952453185544) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10671562903) (lf 3178861) (lf 103364428267546) (lf 10671562903)) (node (lf 1531963) (lf 900818891721572376) (lf 1531963) (lf 1531963)) (node (lf 139103322218709) (lf 135804584968206) (lf 139103322218709) (lf 139103322218709)) (node (lf 13872528070710259515448) (lf 14764703752) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 34636696870927) (lf 864776899690758172) (lf 120957285662756) (lf 34636696870927)) (node (lf 12953575611) (lf 1026930677478359080) (lf 12953575611) (lf 12953575611)) (node (lf 107598678076773038304280612) (lf 1153011673151234084) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 115457138711704186634616894) (lf 990895278289027084) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 3154452519) (lf 7516741676) (lf 8707863109667572662340) (lf 3154452519)) (node (lf 15570903236) (lf 1008908578629353530) (lf 15570903236) (lf 15570903236)) (node (lf 1117020816129425608) (lf 140754065293392) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3383707) (lf 1044919782924828686) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1216014783430647814) (lf 3342661) (lf 8707709960891962720276) (lf 1216014783430647814)) (node (lf 103916265447589) (lf 1026938372113596502) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098995421161226388) (lf 135804584968200) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023669) (lf 738675003700232200) (lf 2023669) (lf 2023669))) (node (node (lf 12416393365) (lf 3506547) (lf 990876586591518746) (lf 12416393365)) (node (lf 1548349) (lf 85769423519772) (lf 1548349) (lf 1548349)) (node (lf 69825498701855) (lf 9932529684) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114833147) (lf 1071984262045827080) (lf 17114833147) (lf 17114833147))) (node (node (lf 15100797081) (lf 1135014318951071772) (lf 107764756545596) (lf 15100797081)) (node (lf 1441222253865304120) (lf 864793387331960876) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 134706081079461) (lf 1071960077420576828) (lf 134706081079461) (lf 134706081079461)) (node (lf 70927023841401) (lf 1062958370958917644) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10920940896786378440740) (lf 1135002772938129454) (lf 130855172161606) (lf 10920940896786378440740)) (node (lf 1695883) (lf 9298276011418640646208) (lf 1695883) (lf 1695883)) (node (lf 15906726115) (lf 1044956067815817308) (lf 15906726115) (lf 15906726115)) (node (lf 3326223) (lf 990895278289027086) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1161964990027153414) (lf 3195173) (lf 120952453726222) (lf 1161964990027153414)) (node (lf 1342130966965370924) (lf 1026922978950807610) (lf 1071977664975962192) (lf 1342130966965370924)) (node (lf 7449731087) (lf 139651399532656) (lf 7449731087) (lf 7449731087)) (node (lf 130307833233612) (lf 1153049056546578536) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 46730922074131) (lf 3490133) (lf 122055723565076) (lf 46730922074131)) (node (lf 1564851) (lf 125357412712548) (lf 1564851) (lf 1564851)) (node (lf 6376087579) (lf 1466380) (lf 6376087579) (lf 6376087579)) (node (lf 8389566565) (lf 12616957960) (lf 8389566565) (lf 8389566565))) (node (node (lf 8043618172539944263818) (lf 9328681004) (lf 9445804907121590779930) (lf 8043618172539944263818)) (node (lf 68723570745373) (lf 1026930676673052700) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332690051153) (lf 1044919782925033498) (lf 53332690051153) (lf 53332690051153)) (node (lf 114852675792889672658288700) (lf 882786895388639244) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15235063971) (lf 864783496760524840) (lf 8781695117560772362300) (lf 15235063971)) (node (lf 178127595151426) (lf 139646433361964) (lf 178127595151426) (lf 178127595151426)) (node (lf 131407143297191) (lf 1153029265336860723) (lf 131407143297191) (lf 131407143297191)) (node (lf 116061638510497148659695712) (lf 1044957166320730124) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 1044957166320730126) (lf 7158066364012550996100)) (node (lf 7449468943) (lf 105562445316160) (lf 130856782774366) (lf 7449468943)) (node (lf 14430150867) (lf 1144052852273938544) (lf 14430150867) (lf 14430150867)) (node (lf 140203773452495) (lf 127550328242184) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7822230220957885309074) (lf 3514795) (lf 9445795896623801139220) (lf 7822230220957885309074)) (node (lf 3825541145) (lf 139647305891952) (lf 3825541145) (lf 3825541145)) (node (lf 68725718605909) (lf 107764152565774) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023543) (lf 999907975236206600) (lf 2023543) (lf 2023543))) (node (node (lf 14832345243) (lf 1134990678310223896) (lf 108862657576996) (lf 14832345243)) (node (lf 1135012671898730652) (lf 1144000075715706908) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15504007331) (lf 12013830180) (lf 15504007331) (lf 15504007331)) (node (lf 139104664527037) (lf 846766893925957644) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 99517145063557) (lf 105562444922924) (lf 120959433146436) (lf 99517145063557)) (node (lf 127008023109831) (lf 1035937877538422836) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642281) (lf 1466448) (lf 66528037642281) (lf 66528037642281)) (node (lf 1157564758855778496) (lf 990873288056143886) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 145137145552902) (lf 3350935) (lf 9445426601454356086804) (lf 145137145552902)) (node (lf 417811) (lf 136352864755832) (lf 9445804943405474496604) (lf 417811)) (node (lf 12544308434414017740820) (lf 108863664209928) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 70926084153425) (lf 140746078404616) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 14429642899) (lf 3342701) (lf 7305793443383040573466) (lf 14429642899)) (node (lf 67624059232283) (lf 1143997876692451352) (lf 67624059232283) (lf 67624059232283)) (node (lf 139103053717661) (lf 135805524606990) (lf 139103053717661) (lf 139103053717661)) (node (lf 136905641238713) (lf 15972810760) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 52231030431759) (lf 954848892238331932) (lf 130852890460196) (lf 52231030431759)) (node (lf 12819325087) (lf 8486529186987256873000) (lf 12819325087) (lf 12819325087)) (node (lf 128108474425541) (lf 12617932860) (lf 128108474425541) (lf 128108474425541)) (node (lf 141304358887647) (lf 13153894412) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11745435815) (lf 138547794247724) (lf 8781695121958818873412) (lf 11745435815)) (node (lf 745539) (lf 954873085050912832) (lf 745539) (lf 745539)) (node (lf 1117020816129196200) (lf 15838576691) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3326217) (lf 891802890870751246) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543675923) (lf 3293511) (lf 8117450179329202356244) (lf 1543675923)) (node (lf 134702859460773) (lf 1026943869671735392) (lf 134702859460773) (lf 134702859460773)) (node (lf 52232641470535) (lf 135805524606984) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007219) (lf 10334978056) (lf 2007219) (lf 2007219))) (node (node (lf 32437673631771) (lf 3408249) (lf 1071941381092147226) (lf 32437673631771)) (node (lf 68723839311931) (lf 7084360458003596869660) (lf 68723839311931) (lf 68723839311931)) (node (lf 105784551419033653416149022) (lf 1044916485397217300) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17114816747) (lf 1153052355081388040) (lf 17114816747) (lf 17114816747))) (node (node (lf 1286297) (lf 86870747086878) (lf 8781532987974186729532) (lf 1286297)) (node (lf 17248559293) (lf 109964048203820) (lf 17248559293) (lf 17248559293)) (node (lf 9003074085041039229092) (lf 107764152664132) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70927023808625) (lf 120952453726220) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 15637749927) (lf 109964250480692) (lf 8781641079862801956934) (lf 15637749927)) (node (lf 1794187) (lf 116561655234644) (lf 1794187) (lf 1794187)) (node (lf 1126030764565946594) (lf 1153042462899437660) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3277077) (lf 107757508788238) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3375401) (lf 140746078945294) (lf 1335429)) (node (lf 3020201997) (lf 1116999922454822970) (lf 1153043558988234832) (lf 3020201997)) (node (lf 130856783569094) (lf 1117015860944175200) (lf 130856783569094) (lf 130856783569094)) (node (lf 1957999) (lf 1153057310265835630) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 3473751) (lf 140747421515796) (lf 46732801155093)) (node (lf 1564823) (lf 1135032463510175844) (lf 1564823) (lf 1564823)) (node (lf 14832853203) (lf 122053777408012) (lf 14832853203) (lf 14832853203)) (node (lf 7852564533) (lf 1071960072789655560) (lf 7852564533) (lf 7852564533))) (node (node (lf 15944730714125) (lf 878287699444989976) (lf 8117414159328276348964) (lf 15944730714125)) (node (lf 95509714830349899516968988) (lf 1144024266984898588) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1585337444088922204) (lf 1071955127940530202) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 141304224768221) (lf 999880487445102604) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 29140078370853) (lf 1008913530189774888) (lf 8191246189211708604484) (lf 29140078370853)) (node (lf 8412634141899923931268) (lf 1117002670428586030) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266164902) (lf 108863664291910) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304359002305) (lf 1071984262045827084) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1105927) (lf 3359031) (lf 1071984262045827086) (lf 1105927)) (node (lf 16040452263) (lf 1135012668542779456) (lf 140753058660456) (lf 16040452263)) (node (lf 14430134419) (lf 135802974158899) (lf 14430134419) (lf 14430134419)) (node (lf 1144045712696983726) (lf 81365202747400) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1237015) (lf 3457381) (lf 7305649328194964455450) (lf 1237015)) (node (lf 12416622761) (lf 1144050654123114616) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057693) (lf 7986610190) (lf 68725987057693) (lf 68725987057693)) (node (lf 974935) (lf 1153030364848504840) (lf 974935) (lf 974935))) (node (node (lf 12684861589) (lf 85771235459100) (lf 9445624768634053771300) (lf 12684861589)) (node (lf 4362592315) (lf 900822190659158046) (lf 4362592315) (lf 4362592315)) (node (lf 59930162520101) (lf 990882085961695268) (lf 59930162520101) (lf 59930162520101)) (node (lf 9445872513900345131196) (lf 11006148620) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 810740302977712260) (lf 13423370284) (lf 130855037943876) (lf 810740302977712260)) (node (lf 8486430125394151096454) (lf 9298167918430513791028) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835916005) (lf 122053777408080) (lf 136904835916005) (lf 136904835916005)) (node (lf 3227907) (lf 1153002877057400846) (lf 3227907) (lf 3227907)))) (node (node (node (lf 17985404941) (lf 3506497) (lf 90169885884436) (lf 17985404941)) (node (lf 1466515) (lf 139651400097918) (lf 9445804944504986124382) (lf 1466515)) (node (lf 117112149942421) (lf 7986610184) (lf 117112149942421) (lf 117112149942421)) (node (lf 958563) (lf 81369229328392) (lf 958563) (lf 958563))) (node (node (lf 7895918115861830975622) (lf 3375473) (lf 8560172040397571784730) (lf 7895918115861830975622)) (node (lf 105016045559963) (lf 8412471988117571960860) (lf 105016045559963) (lf 105016045559963)) (node (lf 9298167940976811278492) (lf 846775146168942612) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1153058410315284664) (lf 1062970465587003400) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12819095707) (lf 1026906486276390940) (lf 8781641061171104284708) (lf 12819095707)) (node (lf 17114325151) (lf 9150620980841263448104) (lf 17114325151) (lf 17114325151)) (node (lf 125909316706469) (lf 990895280101228604) (lf 125909316706469) (lf 125909316706469)) (node (lf 140204578824383) (lf 1062957271447273484) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 15503515783) (lf 139651063988268) (lf 9445804930211334963268) (lf 15503515783)) (node (lf 1695949) (lf 8412724209487914467392) (lf 1695949) (lf 1695949)) (node (lf 7315742819) (lf 15972810803) (lf 7315742819) (lf 7315742819)) (node (lf 3260685) (lf 999889283538255886) (lf 3260685) (lf 3260685)))) (node (node (node (lf 5570256915) (lf 3260747) (lf 8781532965983954173972) (lf 5570256915)) (node (lf 9002857885867424759972) (lf 123152819290179) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 3422666764) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056419) (lf 846766893925957640) (lf 2056419) (lf 2056419))) (node (node (lf 50031738740763) (lf 3539321) (lf 127553684439066) (lf 50031738740763)) (node (lf 33539064438813) (lf 9297969746852769595420) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202833862875) (lf 1112518860265586708) (lf 140202833862875) (lf 140202833862875)) (node (lf 16846119099) (lf 103358119657484) (lf 16846119099) (lf 16846119099))) (node (node (lf 1843357) (lf 864777999202385950) (lf 8560181066288524214332) (lf 1843357)) (node (lf 2105537) (lf 116561655005228) (lf 2105537) (lf 2105537)) (node (lf 9003074085041038983332) (lf 13154312260) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 70927023743041) (lf 140746078945292) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 15637881001) (lf 1026927929504596020) (lf 8781650087062056714310) (lf 15637881001)) (node (lf 15906480325) (lf 1026943873765376096) (lf 15906480325) (lf 15906480325)) (node (lf 68727060930661) (lf 1044957167327445086) (lf 68727060930661) (lf 68727060930661)) (node (lf 3473689) (lf 1062957271447273486) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1335431) (lf 3506473) (lf 15838576654) (lf 1335431)) (node (lf 7315234829) (lf 109964048228416) (lf 1153052355081388112) (lf 7315234829)) (node (lf 1513271053890756686) (lf 9372063005305799114848) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856897071) (lf 90162369495048) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10182981059645553180693) (lf 3277149) (lf 9445723839029763080212) (lf 10182981059645553180693)) (node (lf 1515577) (lf 1117019160754192486) (lf 1515577) (lf 1515577)) (node (lf 16846151899) (lf 135805256138764) (lf 16846151899) (lf 16846151899)) (node (lf 16712114389) (lf 990899676335603720) (lf 16712114389) (lf 16712114389))) (node (node (lf 51129237069837) (lf 878304192119652376) (lf 7305793448880598712356) (lf 51129237069837)) (node (lf 139100906021045) (lf 9298167905236374257692) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248821471) (lf 882803944261713956) (lf 17248821471) (lf 17248821471)) (node (lf 139105067049149) (lf 882790193923571724) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10773132750418941878306) (lf 107213658914856) (lf 9445624786226239815748) (lf 10773132750418941878306)) (node (lf 12027736550504854511682) (lf 837768494254080052) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 66527500755045) (lf 13288529990) (lf 66527500755045) (lf 66527500755045)) (node (lf 141304224751841) (lf 1153052355081388044) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 4764803079) (lf 3506487) (lf 6936669407425293664276) (lf 4764803079)) (node (lf 1433769) (lf 116561655914580) (lf 8560289170271767347292) (lf 1433769)) (node (lf 51132995625029) (lf 81367283171336) (lf 51132995625029) (lf 51132995625029)) (node (lf 70926084202605) (lf 107756703039496) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 5838675991) (lf 3424615) (lf 8707601877799440515098) (lf 5838675991)) (node (lf 12416524441) (lf 7084252369413516525592) (lf 12416524441) (lf 12416524441)) (node (lf 12839492374438441861148) (lf 2023438) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2023639) (lf 127550328799240) (lf 2023639) (lf 2023639))) (node (node (lf 990895282651873428) (lf 810733704162213916) (lf 1044925280483409956) (lf 990895282651873428)) (node (lf 4228341807) (lf 109962437427240) (lf 4228341807) (lf 4228341807)) (node (lf 57731139018789) (lf 1062947929356861476) (lf 57731139018789) (lf 57731139018789)) (node (lf 9445872510601273245884) (lf 1153011673150554124) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1026919682161262724) (lf 125353654517804) (lf 8707854102468317904964) (lf 1026919682161262724)) (node (lf 127556839325892) (lf 864793390553235514) (lf 127556839325892) (lf 127556839325892)) (node (lf 128108608430249) (lf 130853897093200) (lf 128108608430249) (lf 128108608430249)) (node (lf 3326211) (lf 891797393312530446) (lf 3326211) (lf 3326211)))) (node (node (node (lf 25840603750407) (lf 3195205) (lf 7305757411287486660628) (lf 25840603750407)) (node (lf 64325524299813) (lf 1117009265149542484) (lf 64325524299813) (lf 64325524299813)) (node (lf 134704470204565) (lf 120952453488648) (lf 134704470204565) (lf 134704470204565)) (node (lf 1007715) (lf 1044916484389896200) (lf 1007715) (lf 1007715))) (node (node (lf 1261038683667218452) (lf 3359091) (lf 108861986488346) (lf 1261038683667218452)) (node (lf 1126004373065261234) (lf 810733698323677212) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332690034775) (lf 1112496870032703508) (lf 53332690034775) (lf 53332690034775)) (node (lf 8523849851) (lf 1062971565098647560) (lf 8523849851) (lf 8523849851))) (node (node (lf 999903581552459926) (lf 107212853608476) (lf 8781713118765142343716) (lf 999903581552459926)) (node (lf 11806492703664705601592) (lf 109963242799148) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 134705812644037) (lf 1044938475629772860) (lf 134705812644037) (lf 134705812644037)) (node (lf 9445881521099733975230) (lf 13288128524) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 57727112241161) (lf 1008901983371526190) (lf 120959567364166) (lf 57727112241161)) (node (lf 1679499) (lf 9371954901322555981888) (lf 1679499) (lf 1679499)) (node (lf 909419) (lf 17180917811) (lf 909419) (lf 909419)) (node (lf 3211535) (lf 1153011673150554126) (lf 3211535) (lf 3211535)))) (node (node (node (lf 14161191059) (lf 3211601) (lf 9445624759837960749076) (lf 14161191059)) (node (lf 516153) (lf 1117015865977405536) (lf 516153) (lf 516153)) (node (lf 1108003719927611542) (lf 98417296834572) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1859763) (lf 11006148616) (lf 1859763) (lf 1859763))) (node (node (lf 10404369013426501156891) (lf 3416479) (lf 8191345245313766752282) (lf 10404369013426501156891)) (node (lf 35738221977629) (lf 9297996768450533867548) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202699579551) (lf 846775146571595802) (lf 140202699579551) (lf 140202699579551)) (node (lf 68727732019293) (lf 114700) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 15101075609) (lf 1026907585788018718) (lf 127555966140476) (lf 15101075609)) (node (lf 811075) (lf 136352864600108) (lf 811075) (lf 811075)) (node (lf 108203214782563847118798886) (lf 1112511166905303108) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 70926889590849) (lf 15838576652) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 7181033517) (lf 1144021519816441908) (lf 14898937936) (lf 7181033517)) (node (lf 6376005711) (lf 1135030264822464608) (lf 6376005711) (lf 6376005711)) (node (lf 13429788193594314408036) (lf 1062977062656868403) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195163) (lf 13288128526) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 286739) (lf 3440927) (lf 1071965570347876366) (lf 286739)) (node (lf 7181131823) (lf 954870335869190202) (lf 999920069864292432) (lf 7181131823)) (node (lf 5302181903) (lf 1117019164847833190) (lf 5302181903) (lf 5302181903)) (node (lf 139104127590605) (lf 1112519965414375528) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1220629) (lf 3342675) (lf 1062930883168305172) (lf 1220629)) (node (lf 1515687) (lf 1035953267949748324) (lf 1515687) (lf 1515687)) (node (lf 8255152219) (lf 135802839924748) (lf 8255152219) (lf 8255152219)) (node (lf 8121131109) (lf 1071946878649925640) (lf 8121131109) (lf 8121131109))) (node (node (lf 120409073901723) (lf 3441023) (lf 8781695098869074690074) (lf 120409073901723)) (node (lf 33538661785629) (lf 9150449837458353291292) (lf 33538661785629) (lf 33538661785629)) (node (lf 9371954918370892693662) (lf 12013748250) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 68726792364093) (lf 140746078404620) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 319523) (lf 92368305225768) (lf 8707854098070271393852) (lf 319523)) (node (lf 1613893) (lf 1144037459110920236) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 1071964475467087940) (lf 131407277777063) (lf 131407277777063)) (node (lf 70926621089857) (lf 1062970465587003404) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1335443) (lf 3326251) (lf 1062970465587003406) (lf 1335443)) (node (lf 3154436111) (lf 1026926277485690944) (lf 140752253354076) (lf 3154436111)) (node (lf 6107619411) (lf 1117019159479058534) (lf 6107619411) (lf 6107619411)) (node (lf 110620845065368920025317422) (lf 98312) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117110136348821) (lf 3342687) (lf 8781695095570539806740) (lf 117110136348821)) (node (lf 4362543145) (lf 136352529055856) (lf 4362543145) (lf 4362543145)) (node (lf 53332555817045) (lf 98417296834574) (lf 53332555817045) (lf 53332555817045)) (node (lf 16443547861) (lf 1153029265336860680) (lf 16443547861) (lf 16443547861))) (node (node (lf 51131384569869) (lf 1026904287253135384) (lf 8707745998485074772004) (lf 51131384569869)) (node (lf 864795044787683484) (lf 9150620974244193681436) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 7181492323) (lf 90167940087844) (lf 7181492323) (lf 7181492323)) (node (lf 141304224653501) (lf 999883785980035084) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 99517145063587) (lf 107214463729708) (lf 1062957271447371844) (lf 99517145063587)) (node (lf 127007486189767) (lf 9298023803242437673012) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642341) (lf 1062958375723958342) (lf 66528037642341) (lf 66528037642341)) (node (lf 1157564759124410560) (lf 891794094777597966) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 13356032135) (lf 3178813) (lf 8117261028144852451348) (lf 13356032135)) (node (lf 434227) (lf 126457260564582) (lf 9445777921807710224476) (lf 434227)) (node (lf 12544308438262509879364) (lf 98417296834568) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 70926084186217) (lf 122052099031048) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10268893319) (lf 3195245) (lf 8117414153830718210074) (lf 10268893319)) (node (lf 4228358203) (lf 7822284261949826400280) (lf 4228358203) (lf 4228358203)) (node (lf 123709890928797) (lf 127555362160654) (lf 123709890928797) (lf 123709890928797)) (node (lf 13872496543863466164280) (lf 14898937864) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 52228882915343) (lf 878307490923020316) (lf 122056797306916) (lf 52228882915343)) (node (lf 12953575599) (lf 1035937876733116456) (lf 12953575599) (lf 12953575599)) (node (lf 107598382910851810972958756) (lf 882808885621522483) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 115457138711701987074490430) (lf 1044938474622779404) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 2751782919) (lf 13087146028) (lf 8781650085962545086532) (lf 2751782919)) (node (lf 647235) (lf 1035930176393625658) (lf 647235) (lf 647235)) (node (lf 1117020816129425576) (lf 15570108467) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3178761) (lf 1062934181702746126) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1216014783430770703) (lf 3162439) (lf 8781496937186935144468) (lf 1216014783430770703)) (node (lf 103916265447573) (lf 117660831318102) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002017000365523092) (lf 127555362160648) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056437) (lf 846761396367736840) (lf 2056437) (lf 2056437))) (node (node (lf 101165338640532) (lf 3539315) (lf 999883785980477466) (lf 101165338640532)) (node (lf 35738222026805) (lf 1116978477548273692) (lf 35738222026805) (lf 35738222026805)) (node (lf 52232909938719) (lf 9933086740) (lf 52232909938719) (lf 52232909938719)) (node (lf 16980599019) (lf 1153049056546455560) (lf 16980599019) (lf 16980599019))) (node (node (lf 1581215) (lf 1144000076588236828) (lf 8117450201319434911804) (lf 1581215)) (node (lf 1581247) (lf 109963645501484) (lf 1581247) (lf 1581247)) (node (lf 130307497435301) (lf 891820483057057843) (lf 130307497435301) (lf 130307497435301)) (node (lf 70927023841393) (lf 1071965570347876364) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 10920940896786378440712) (lf 837768496066019380) (lf 140750776959046) (lf 10920940896786378440712)) (node (lf 1794243) (lf 9372062987713613070400) (lf 1794243) (lf 1794243)) (node (lf 16846266603) (lf 1062970465587003443) (lf 16846266603) (lf 16846266603)) (node (lf 3358995) (lf 1044938474622779406) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 122052099571726) (lf 1106053)) (node (lf 1342130966965354530) (lf 102263910432826) (lf 1153042459476590672) (lf 1342130966965354530)) (node (lf 14966972615) (lf 1144050658216755320) (lf 14966972615) (lf 14966972615)) (node (lf 138554371817676) (lf 1153057309863182440) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 46731190509587) (lf 3359063) (lf 127553281785876) (lf 46731190509587)) (node (lf 1466535) (lf 1117018061242564708) (lf 1466535) (lf 1466535)) (node (lf 6107586587) (lf 974860) (lf 6107586587) (lf 6107586587)) (node (lf 8389566549) (lf 990895278289027080) (lf 8389566549) (lf 8389566549))) (node (node (lf 8043618171440365453450) (lf 102263910064186) (lf 7231970443788607258660) (lf 8043618171440365453450)) (node (lf 95507501207548606221221916) (lf 109961632677916) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 70925010329693) (lf 1044933530176258074) (lf 70925010329693) (lf 70925010329693)) (node (lf 114852675792889672121417788) (lf 81369229328396) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1351717) (lf 878307491728326696) (lf 891820483728162884) (lf 1351717)) (node (lf 125908377215173) (lf 1144050653250650156) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870068535266394310) (lf 1153029268759904324) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 116061638510497148122693696) (lf 1062971565098647564) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 11074183301) (lf 3424565) (lf 1071978764487606286) (lf 11074183301)) (node (lf 61026049777679) (lf 107215269527616) (lf 140752387571806) (lf 61026049777679)) (node (lf 14698586323) (lf 9372081032898448162936) (lf 14698586323) (lf 14698586323)) (node (lf 140203773452463) (lf 129749619933192) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7822230218758660702340) (lf 3375461) (lf 9445804903823055896596) (lf 7822230218758660702340)) (node (lf 8120639529) (lf 139651063988336) (lf 8120639529) (lf 8120639529)) (node (lf 51133398294557) (lf 135802974158862) (lf 51133398294557) (lf 51133398294557)) (node (lf 991351) (lf 1044943972181000200) (lf 991351) (lf 991351))) (node (node (lf 103914386186389) (lf 1135014318682636312) (lf 8117459195324550135844) (lf 103914386186389)) (node (lf 1135011022429913244) (lf 9298275991627431346204) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 8634112179769926238370) (lf 11006828580) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 139104664395965) (lf 882795691481792524) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 125906229469349) (lf 105557613084716) (lf 122058944790596) (lf 125906229469349)) (node (lf 127008023044231) (lf 109963243290676) (lf 127008023044231) (lf 127008023044231)) (node (lf 13282196226605860044900) (lf 974928) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 1157563659344150720) (lf 999880487445102606) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 145138219294726) (lf 3375425) (lf 6936714443421567451156) (lf 145138219294726)) (node (lf 1482931) (lf 136352865214584) (lf 8781695136252470034526) (lf 1482931)) (node (lf 12544308438262509764628) (lf 135802974158856) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 13577380161132323242088) (lf 693635708220506120) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10671546503) (lf 3285391) (lf 882790194729222170) (lf 10671546503)) (node (lf 4228341787) (lf 6862945485923151052828) (lf 4228341787) (lf 4228341787)) (node (lf 9298167940976811344076) (lf 130853897093134) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141303956185273) (lf 17180917768) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10551960982613777399830) (lf 954870333855924252) (lf 140748495257636) (lf 10551960982613777399830)) (node (lf 17114325179) (lf 1026913081534218280) (lf 17114325179) (lf 17114325179)) (node (lf 128108474425509) (lf 12617441340) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304358887615) (lf 990899676335603724) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15503532199) (lf 138551552344108) (lf 9445777908613570691140) (lf 15503532199)) (node (lf 876611) (lf 1008916280579457088) (lf 876611) (lf 876611)) (node (lf 1117020815994978472) (lf 15839158380) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3178765) (lf 90165322481678) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1812111379) (lf 3342663) (lf 8191237155624174780436) (lf 1812111379)) (node (lf 134702859460757) (lf 1026943867054456899) (lf 134702859460757) (lf 134702859460757)) (node (lf 12618104422856248672278) (lf 130853897093128) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056439) (lf 990876586591076360) (lf 2056439) (lf 2056439))) (node (node (lf 50029859676187) (lf 3424633) (lf 1153006175592775706) (lf 50029859676187)) (node (lf 33539064504365) (lf 900818891990007836) (lf 33539064504365) (lf 33539064504365)) (node (lf 105785658228184424664121374) (lf 1062930883168067604) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114816731) (lf 81365202747404) (lf 17114816731) (lf 17114816731))) (node (node (lf 12953297049) (lf 783713205909569566) (lf 9445615774628938547260) (lf 12953297049)) (node (lf 17248559293) (lf 1008911876090232876) (lf 17248559293) (lf 17248559293)) (node (lf 8707908163813707907236) (lf 135802840023108) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 70927023808609) (lf 122052099571724) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 12416524453) (lf 1008905281906409524) (lf 9445723866517553774662) (lf 12416524453)) (node (lf 1925259) (lf 1117009269243183188) (lf 1925259) (lf 1925259)) (node (lf 1941613) (lf 1153057309057876060) (lf 1941613) (lf 1941613)) (node (lf 3375385) (lf 13153894414) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597573) (lf 3408169) (lf 14764703758) (lf 1597573)) (node (lf 7315234853) (lf 1135009370007896122) (lf 1062977062656868432) (lf 7315234853)) (node (lf 1513271053890756686) (lf 1135030259722092640) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856929895) (lf 939622408) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 46732801187861) (lf 3490135) (lf 8191345242015231868948) (lf 46732801187861)) (node (lf 2023615) (lf 1144039659006836836) (lf 2023615) (lf 2023615)) (node (lf 16846135515) (lf 135804584968204) (lf 16846135515) (lf 16846135515)) (node (lf 7852433461) (lf 891820483057057800) (lf 7852433461) (lf 7852433461))) (node (node (lf 33537051025429) (lf 711652313336627224) (lf 8560136017098110894116) (lf 33537051025429)) (node (lf 106115557187765) (lf 8412724189696705167388) (lf 106115557187765) (lf 106115557187765)) (node (lf 1585337444088922192) (lf 1112519960179884058) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 141304224768189) (lf 1044916484389896204) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 55528357437477) (lf 1026913083346157608) (lf 8560181070686570725444) (lf 55528357437477)) (node (lf 8412670170696942895236) (lf 1008901981559586862) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870067985174806694) (lf 135802974240838) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304358969569) (lf 1153049056546455564) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1006706695) (lf 3408183) (lf 1153049056546455566) (lf 1006706695)) (node (lf 16040583343) (lf 1135014321366990912) (lf 130857722298476) (lf 16040583343)) (node (lf 14698569875) (lf 12012584968) (lf 14698569875) (lf 14698569875)) (node (lf 1076488969238724782) (lf 84664140283912) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1677910035) (lf 3539301) (lf 738675006653104154) (lf 1677910035)) (node (lf 12416622745) (lf 1144050657881211000) (lf 12416622745) (lf 12416622745)) (node (lf 68725718556701) (lf 417806) (lf 68725718556701) (lf 68725718556701)) (node (lf 2040055) (lf 655368) (lf 2040055) (lf 2040055))) (node (node (lf 14832345237) (lf 85766403620892) (lf 11006509092) (lf 14832345237)) (node (lf 4362592303) (lf 109961766895646) (lf 4362592303) (lf 4362592303)) (node (lf 55531981545509) (lf 999897534573559844) (lf 55531981545509) (lf 55531981545509)) (node (lf 9445872513900345000124) (lf 990882084149297164) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1026919682362613922) (lf 116557561364524) (lf 140750642741316) (lf 1026919682362613922)) (node (lf 8486466154191170060422) (lf 1116991671688364084) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608659625) (lf 127551335628880) (lf 128108608659625) (lf 128108608659625)) (node (lf 3252619) (lf 738675003700232206) (lf 3252619) (lf 3252619)))) (node (node (node (lf 17985536013) (lf 3522881) (lf 8707601874500905631764) (lf 17985536013)) (node (lf 1482805) (lf 1008922874092453972) (lf 8781713156148537688168) (lf 1482805)) (node (lf 134705007206597) (lf 417800) (lf 134705007206597) (lf 134705007206597)) (node (lf 958547) (lf 9932275720) (lf 958547) (lf 958547))) (node (node (lf 1253401) (lf 3441009) (lf 8707745992987516633114) (lf 1253401)) (node (lf 138001394393243) (lf 8486258964412544385052) (lf 138001394393243) (lf 138001394393243)) (node (lf 9298154428528259072156) (lf 882786895388893204) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1121531563521933496) (lf 1071977664975962120) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14966579355) (lf 1035913685531148316) (lf 9445723847825856102436) (lf 14966579355)) (node (lf 9371810785588751483038) (lf 1116985074618597416) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 134706081112293) (lf 1112510066856788028) (lf 134706081112293) (lf 134706081112293)) (node (lf 140203773386943) (lf 1071964470836232204) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8486285992611741450374) (lf 810743599766863918) (lf 13288210502) (lf 8486285992611741450374)) (node (lf 1679555) (lf 1008911877164236864) (lf 1679555) (lf 1679555)) (node (lf 893035) (lf 15973376110) (lf 893035) (lf 893035)) (node (lf 3293453) (lf 1044925280483049486) (lf 3293453) (lf 3293453)))) (node (node (node (lf 82814444134824463330082835) (lf 3293515) (lf 9445615752638705991700) (lf 82814444134824463330082835)) (node (lf 9002857885867424759956) (lf 123158389456992) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 12012601356) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056403) (lf 882795691481792520) (lf 2056403) (lf 2056403))) (node (node (lf 50031738707987) (lf 3187075) (lf 129752707727386) (lf 50031738707987)) (node (lf 68723570860077) (lf 7084387479601361141788) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202833862871) (lf 1071955127537877012) (lf 140202833862871) (lf 140202833862871)) (node (lf 9372081034554964132026) (lf 107756703039500) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 15101075613) (lf 109961767116830) (lf 12617121852) (lf 15101075613)) (node (lf 565315) (lf 123158724870188) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 16577495108) (lf 1892455) (lf 1892455)) (node (lf 70927023611969) (lf 14764703756) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1044936279962468516) (lf 98965375549492) (lf 9445732873716808532038) (lf 1044936279962468516)) (node (lf 15906611405) (lf 1035951073020133472) (lf 15906611405) (lf 15906611405)) (node (lf 62129722662957) (lf 1062971569863491678) (lf 62129722662957) (lf 62129722662957)) (node (lf 3490073) (lf 1071964470836232206) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597575) (lf 3162411) (lf 15972810766) (lf 1597575)) (node (lf 33538124849165) (lf 109964250579008) (lf 122060555403356) (lf 33538124849165)) (node (lf 184725470445649) (lf 9372081019704308629600) (lf 184725470445649) (lf 184725470445649)) (node (lf 69826572574767) (lf 103358119641096) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117108257235091) (lf 3342685) (lf 8560289130689348747284) (lf 117108257235091)) (node (lf 4362543157) (lf 1117019164512288870) (lf 4362543157) (lf 4362543157)) (node (lf 14967070875) (lf 130849870561292) (lf 14967070875) (lf 14967070875)) (node (lf 16712114357) (lf 999906875724562440) (lf 16712114357) (lf 16712114357))) (node (node (lf 51131384569883) (lf 878307490654584856) (lf 882795692287361060) (lf 51131384569883)) (node (lf 139100906021021) (lf 9371954881531346681884) (lf 139100906021021) (lf 139100906021021)) (node (lf 17248821469) (lf 1112496871106445348) (lf 17248821469) (lf 17248821469)) (node (lf 141304224719085) (lf 891797393312530444) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10773348923201055662114) (lf 1116999921246863400) (lf 13153992772) (lf 10773348923201055662114)) (node (lf 12027664488512300269574) (lf 9297996781644673400884) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 57731273498665) (lf 16577511494) (lf 57731273498665) (lf 57731273498665)) (node (lf 141304224751809) (lf 693635708220506126) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1543626759) (lf 3522871) (lf 7231817312605183361044) (lf 1543626759)) (node (lf 1581231) (lf 117661167542358) (lf 8707863122861712195676) (lf 1581231)) (node (lf 51132995624981) (lf 98416222961672) (lf 51132995624981) (lf 51132995624981)) (node (lf 62129856946257) (lf 108856348885000) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5838659603) (lf 3457383) (lf 9445471640749164757018) (lf 5838659603)) (node (lf 16711622825) (lf 900805697581842456) (lf 16711622825) (lf 16711622825)) (node (lf 12839492372788973043740) (lf 120958292295694) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2039929) (lf 129749620490248) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 878300893853155356) (lf 1062939679261327396) (lf 1302559)) (node (lf 8523341883) (lf 900818892795314216) (lf 8523341883) (lf 8523341883)) (node (lf 64328745918533) (lf 1062939679999754276) (lf 64328745918533) (lf 64328745918533)) (node (lf 2089087) (lf 882808885621522444) (lf 2089087) (lf 2089087))) (node (node (lf 1026919682362613892) (lf 125357412614188) (lf 8781641078763290329156) (lf 1026919682362613892)) (node (lf 13490503876) (lf 9298023806540972556346) (lf 13490503876) (lf 13490503876)) (node (lf 136904835899593) (lf 130849870561360) (lf 136904835899593) (lf 136904835899593)) (node (lf 3416479) (lf 84667764260878) (lf 3416479) (lf 3416479)))) (node (node (node (lf 43433863667727) (lf 3227973) (lf 103364025614356) (lf 43433863667727)) (node (lf 64324987297813) (lf 1135023663659057236) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653364932) (lf 120958292295688) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1007699) (lf 1062930883167813640) (lf 1007699) (lf 1007699))) (node (node (lf 10330428896601853558792) (lf 3391859) (lf 8560181047596826542106) (lf 10330428896601853558792)) (node (lf 9224227824150620029082) (lf 837755296490553372) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690034719) (lf 891794094777851924) (lf 53332690034719) (lf 53332690034719)) (node (lf 8389615723) (lf 1071978764487606280) (lf 8389615723) (lf 8389615723))) (node (node (lf 1302685) (lf 1116978478823964700) (lf 9445795905419894161444) (lf 1302685)) (node (lf 11806492703664705601592) (lf 1008905279020367916) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 134705812644005) (lf 1062952873400696883) (lf 134705812644005) (lf 134705812644005)) (node (lf 9445881518900173848766) (lf 990900775847247884) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 31338833158153) (lf 1026916381881040942) (lf 122059079008326) (lf 31338833158153)) (node (lf 1695939) (lf 1116998268758130752) (lf 1695939) (lf 1695939)) (node (lf 876643) (lf 17180917879) (lf 876643) (lf 876643)) (node (lf 3244303) (lf 882808885621522446) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10403111059) (lf 3244369) (lf 9932767252) (lf 10403111059)) (node (lf 974871) (lf 1135030260728823904) (lf 974871) (lf 974871)) (node (lf 1108007568553853078) (lf 90167939727372) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1728691) (lf 990882084149297160) (lf 1728691) (lf 1728691))) (node (node (lf 10404369013426366930962) (lf 3441021) (lf 8707854079378573721626) (lf 10404369013426366930962)) (node (lf 68723839311925) (lf 900825489059872796) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161194702) (lf 882803943590625306) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926889492573) (lf 120952453185548) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1843393) (lf 107212987826206) (lf 129754989428796) (lf 1843393)) (node (lf 1614019) (lf 963886874261880876) (lf 1614019) (lf 1614019)) (node (lf 108203214755541699262988326) (lf 1044942877702815812) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 70926889525345) (lf 15972810764) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 7181017123) (lf 864793392365174842) (lf 15570108496) (lf 7181017123)) (node (lf 7449747535) (lf 1035953272043389028) (lf 7449747535) (lf 7449747535)) (node (lf 13429734148749317144620) (lf 1062977067421630568) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3244315) (lf 990900775847247886) (lf 3244315) (lf 3244315)))))))
set_option maxRecDepth 524288 in
private def p38947 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e7e1f183eb0a014c26066847aa5e31ae41a793088ebb1ae43ae4ab18dba1ac43b3861f0e852aa612780a3056e09da16dc05304a20b6a51cd2f1155228d43b28a3895531dc43be8ab8954b2aa45188ab10f022a929c0c22725a14c9e0c2927ca5df01343edc7db11ee1f1a53cd39f27024c9c9778a78a7430a24142815ca73f05a44ba89830efa26029cec51b09a921e643c83d2a737217443e539980ae4e5e20c93958fb2213444242db869a0b6a36ac6b70da94e4e4d480ed12d94b0635b92c0a723015c9c7c7d3009e1f2e47487caa71b08b44d1538b927624d40fd8940a71323e446353878ec64a642344ab58eea2ad294cc6b725312ad63c38ab4a70b4c34131498585824a62062c0250046004400c83e501920312169c24905a525ce19a833b12e64cfc4c25383909e240e4828902a7034c9c518537f8d6e0afc369537d891a051c07d537b80de03ea9bcc16902ea24c29bbc7dd10bb23e442e53758e6213529b9c0fb26e34a143e7536da6da0152960c5c325814dbe068842d08f94db61c5936b8fb22134432536990d623a43ef4901914223dc43d485790ae2164480482f91e220ba9b3c09504c54d769ae89d0a6cb06bc1935363823a40fa9b0c05326bf0c7496c535d935a1dc44e4535b839e164a9acc1af0c194d5e428835a905b257c3b689668f7f1efc4168262a6ab152c34044718182108423852ff8d6e0afc97f535381224c5698a8262a6831adc2e086d2a66f1adc97f4a83954a2ad43b98a7894e719dc39b4a2386a618da3fbc7f714e62a943c48a2c8fef1fdc541878514452a0e3c3878914e511a65418468a66b4cdc3c2876f1559223e357868924ee1b1c9a0888ea5230794140929110294b160a78281258a201a541d33515054d460939062a69f0494792534d8ef2270a99fc34f267d098e1238262a6971ae43728758a69323f44445347928a1e1c4ac5345849e0c8c15986a504ed4d0e2d68a48a68324144754aa995521df43bc8a2c95532aa43c38a34a6034c0406e481b91b6206a99fc05304a21bc41714a6b817a02e453584fd13052a0e51c878915054cf642988ef91e223ba99dc053222a42c408e8f2ca6731a8439b533794e61db4541427b849e09ea99ac76f0ee2288a999c0532637094498d53318dca1cd2997c81b11b623ca996c24f056609da995c323135a1e244dd5329a61623b2993d32714fe1df451153278ef61e2451a532593761dec4e644fd86aa13f2991d03d023a4182990c6a50e6d4c7e35286e50e6d1f0e3e18856a63b04547c147f391e21fca98dc34505b513f602980d109f9225644a88bf91b622fa98cc6b70d364c3c14386d2a62f1adc34f82b90da54c5698880dc91bb23f43f847c58f8a2374331531387da0f7409c84d0a6234c2c3f8530f8a52164a986c851261723f441653098de21d7241ac7c5106a0a02983c853103323c440c48b9920a22e2982c0dd26070a0494887eea6031fcc4788852a5ff1a6436948d991b6236297ec67905354bee3728680a5f3213c1ad52f78d720d4c3ae875f0cf208d414d47f794621e2c53c47c18f821fda27ec4fd02b949c61289270a5eb094435c86f10d014bce9798197032a27ca979c9bd0332269213ac24f04e909e61278278a5e32ac455a876b146149c63789270a5df1e0c55852ed832e0792975c8b9120a2052974c21d0bae1802973c905111d4b96372875aa5c7030c07352e18192039a96fc18b03ad1fb646787eca5bb10b423252db8932042a39ec15502a6043c12882dd0cde0a6a139c24f04e51ce639e86670e714b6612886eb05c14b5e35e80c9085a11ea96ac6b70d364aea969c25105b54b3635b92cca5a30cdc1b182812522213a95ac6b725694b3e35d81d10a5a16422bac6670cee118a2b7c56f0cd215d2966c2bf0d3a1b5a965cbdd18321e1c60e52c9850a0a4c0fb4c2997be30a43b58c2aa58f04dc22c84d091931a9c2b548c38f360d243ae47bb8f76230a42fc8c9105323a442f46d985761b62119c233050220a4962c8f110710ed61c083b4a5871adc960c2bf0db111a655a8a790eee28c2230c4610cd611a295fc6670cee117a95ec1cf0b294aee15f86d6818b0314061850107da00b295cc0a508c94ade16086d8a56b0b0436b52b383a614a42c852b18d361b4240fc8f7103d4abe1bb853907194ab63ea92ab919e2272954c3770a820e32953c1e1009d20963dd8824a54b0e343dbc7b710bd4a8e1bb838d03464a864318811914a204294fc49b0d01208647c8820a5034a04410529d893e0fc293ed27d00ad4a6e01e804ea5331a6436a489188de198c448929791fa237a3dbc7b70fa6015a433c8f710cd4a5640688f90f914a4e140882b2523241441a528f8086019293ac3550dca49d2946c06525170f2c10552898f9e4a1e47b87daa50b23dc3fd52838ffa4a0647c87dca4ff232c45287d6a4fb067c407c7d311d2203a93dc53b0bfd49e642a88ab915a22aa93bc42108dd49d635c84fb0f261d72939c4130c7549c61a782e2a4df0d3c37882dea4cb1a4c2fb9264a4db06a40d8802ca4d70ce41b14c278d7218bc5abc1d30b2d2d565ab8c270b522d525abc59b0b3e2d5a934c59b1811499e0e785908b7b073c2de83a90b2549962cd85230a89498e14f824703360bec130526183ea07b414d525f853e0b9c1ae525d8a4615f2360c6af0d81) (ReplayFast.packedGroup 6 0x6143de8878a8af50bc1c654558416209c43c545387d618ca9dcc18d277151462d4804ea89f04a4a1a544d845a082aa25c57708d60e92a24c48310f1511e0c5802ca88b122407e544388aa1a02a20c12300b550fe0188398a573162c297456982524ae2236c5550ad21a0221fc49f11e110ae222838880e310fc2368071085550f63a687aaa86300bca18543ba50a122407f8009107150e624493e6a86f15ec1d0486d8742189c2ae886ca86b01ec085542d87e600c422c8398a7eb056414d53dd87764e929ddc41127754f6e01b8062a7b3038c072829aa78f10441d953b98a9e4ea62c0852ea74700dc03252b980f602aa952c6f1069e0b7293bc14726fa00040315269804e02a292fc58507694976032800304151cf6029873c92170feca0b490587f6106a47ec37727e923ee3b186d491f30ddc95248f788264f6a478c413277123a620993dc88e31ad423848e78d664e8a472c6ab2571238e359925c8aff1acc2bf457d8d6615f21c5c37707150e261bb8388871b0ddc1c6446f8d6a11ba470c6b524ed1b1635786c48d931abc36446c38d5e1b0a363c6af0d8d1d1635887448e8f1ac43a347438d621d0a1d2c37907490e761bc839c87470de41d143a186f20e8246fc59d24d109861238260873f0de41cf48db866a497a459c25127b122b620893a890b3104c9e3484590b221123fcc8590ff121ce47888728fd323c43f4484d91e222ca3dec84d0f79209e42688269027213440947e5909a1f9241ec8f91079003647c800c901b23e44064897915a225a446c8ad111922d646d88b4916323f446f47b391fa1eca452c8fd11f5228647e88b0908323f44204077920a01da402c9051009221e452890a9097229442547b591d21ed2435c8e910d520e647b88388f6323dc3d8487791ee2282331c8e70cc521d6472866290e72384331487191c6198a215c88708550f4e43a83d2907b21cc1e9483b90ee0f4a41cc87107a50a0641e8280906f20ec14047e990720a023f3c837050101de3f380768f671fa403b400d8f6600323dec7bd00191ee63dc800c8f6b1ed400647b18f620032947c407251d261635b898495630d0c558535b8d764d6a984c43526114b9635c92e4a6830afc9a0439786fe0e5a98cc5b526314c3e35d930e91871ae446152db80a64b6a95bc6b7256d4ac635b92b08db31adc36c52bb8d6e4aea959c6bb25654af635d92bc821b014c086410980a60422087c053021d0446029811087730e041dc43b187020ec23acc6b90eb10b8e12882e285c3094417047618d721d823adc6b90eb5042e029810a88730e0c21c46d78d6e1b5a369c6b70da51b4635b86d087270dfc1c9475f8d721d7a042c255010909de12782768b271aec2c94b578d762d5a2cbc6bb0b2d163e35d858ea4c71a5493152678d76499a2c8c6bb0b21165635d8594876f0e041db43b387020eca297c3850a5d0e461bf839087330dfc1cc439586fe0e522dec6bd0b7911e635e847888f71af423d447f8d7a11fa33ec37f285919ce339867ca74b0dfc9d24973867225ca96ac5c125a950ce21d84d0a6e70454037937300b5075e2c681d6a8630a6c0728269015150be42e87c8a85b00cc1f984570ad20e62a15c41107e1503e24b940e91a30f541f084d08abb2294468454d8a9a1574340542987e6509e1bf83c30729232e2eb821d119550963a08628a84700bc0dc542180860de43e487dd10d20134027806300ca0e7c05e8341283f0714a0d52a584421504952541d8aee1722a0dc04f009a0ab494854198826124c28d8500a5d74bac0f247cd909a1f32a0bc41b282b21f4a09c7d100a9504638384bca52f0a043319297106d06fe0f9829a836f06fc00a81b6a81f1254340483f8502216441f47fd91f21ff2a06c027015d502e36587aea8130efc2e454078f921f4647c87d0a80b0e0c1f8526f86fe00cc1ca516fa2ce1bfc8b748cf84a249ba1e3c3c9078e111425f838b113b22744678860a1fb43f47c1811f1e4d43f608d812721f9500e377875ca8031c1c30042df84a20d3416f48bd91e222f29ffc12724154ff607f8007041d4fee216868091bf237c33153f9859243ba9fbc01d037120264568808a7eb14e495253f389764fc644d887c918f231c47c887ca7df10ec26b53eb87e60dfc9f584cea7db115c22888dca7d7115c22893e4a6df1af49b753e981361fae47487eaa7cf01bc07f47fb8ff623dc42d489391e2224a16ec25105b94e76249939ca7cb0fc446ec5eb0bd21a02444c8dd11114f8e09b84d0a7c300a41f853df81ae02aa9dcc51d27714f763ab8504a7b71d3431c52c787e64b1a9ecc6eb05b94f5e1c28680a7ab143c25e53d388b202aa9e8c3c926f54f3e21d84be9093233c42447d9909a1f629e6c11b00b1226e47c889a88fb1af423e53cb892614129e3c4930e9a4f1a9e4c493278f146428253c580a601ec96d53c387964eaa9e0c6bd0d7214229dfc6bd0d7213fa33ec28f0cfa16429dec3db07aa4eee2c286368d9b1b343404801919e20029dcc74d0a091c8e38b87230d014ede1ed83d5276b161431953b3843a4eba9d5d3ab00ad4ec63838223024e4ebe300927f00b14eb612a825300594eae93f8600a75316141dd83b4a74f144c8db53a580620fcc22c8392a747072492e48cb80b649fc2ff4507914a232a1cbc033072d140e28383e10a05)) (q (ReplayFast.packedGroup 6 0x353cae492c52b763f8a962cd4f1a9635346a88031120a10647f192c500ae0874ad8917f23061564a38861307321b9c2f2871f288557266a78d4b007a021c2cc95c90fae1f3c3e987d1104a219c3e5887d073e0e8494d804d120a02f40e482ad01ba1fbc3fa88b9106a206c16781e5042a0614104820f0c3a177c2be55c980aa015c08e821d22f245fcae3c559285953de24f94f6ab5b56b474655c5a68a06daa51c215030a528aae1c7b50fa556b68b883c3077e45dcac495acab831c9428f95bf89aa56f61f58608ab5b56b48bb8f4301d216646a58d4f20be3f8cadd890508324b1402a8057024608748bc95b122fe460c2ac87250c254b1601e87cf0fa64a1c43387cb2746018c1cf804d009e089c11580c109c60ab496255ad9e8656e4ad655bb807a21f443d887f0fa24a1c43387cb00ae4e8c031839f042a089c11580c1283556e6862811520bd56b6ad690c4ab6f179c2f284572b6b11443405289a512524aad6c03d06f23d0c82f805500de1f3c3e887b1030a56b2ad9c185001956c6322918122fe56be2f19470ab5b00f42cc886907421acc6a594211fc556aea34887a919b10044668418ab531f9444255a7907221ea466c87b250e4f6a409c2170c92175c29d85ff2b2e204c46655a58f9a2212ad1c00d0f671ecc3f35587ab0e0e82827c215209d564e1fd959312154c9e10a9326ab43078410a927cab3f1c94267559d8ace06daa14c5672851566e4598110ab131004ac455998fae1f3c40888670742168c2cd819eab2f06140cf559187f6563ca7f9590ab2b21ac43f5591807a1f244349590ab2700f402a87cf0fa6219c3e595918742168c94d527f8bfe49fc02b558f920a56369ca8056ab17122441e558987f63f82ac3c59f25354f961c093e4ab0b178c31c558390b62242ac0c7e510f155fe9bb838caafb01e414d557b871a218c43288110f9a067c001804eaaf31be43085295a52a067a950d2a1033d55de01680a103790cf619e8232aaeb1014a745573a9060e32ab8c85d071955be2948680aadb127424d954aaad7175c41c53df8086101c031489187164f7c0264487890e12141cf804d017a22429efc43b27bd22461c5838d073e0e842218523112155a62eb883caacf0f0c9d253e588224f92ab2c5d70415548608795210215558e15286c2aac308b4947555f89aa134435186e70d0155763de88650719556e21d838aaab31bc41a7875aaaaf22ac43a5555827e4f6aaa9c34d021d5546452870aaa9f10b4231554d89461284aa5c5510ac61a02aa4c5610375551e414838aaa8b04fca1a5543881220e2aa0c2b704ed5406a80805aaa7f114ca7e553d886a11f2a9dc13100f6043aa09d4130f9154e603e8473087121160d5802c8cc7211433155378bba082aa8fc3f52a3d50de2029436891f123c248844b2a6b223443a5533a9fa0fc2445c8b511154bae0e492eb11cd54c600e81ba83cf20d440a81e6913320fc44c552fa502019aa87c3812a1d54b609f8062aa57011c14d53d1a7a2018aa94c34d05b9549e031928900a954961fb872b08b6135aa91c5e3253b014c94e5521869a22caa68d4d10d01547e2b3948caa3b159ca16551b83c24a6aa8cc21d11f9545e01b804caa2b14e4a89d50100a9544646585310731497e208925eaa1f178ca15550da6d610aa3f6c0550fda1f52a85c69f29a54dce0a39372aa13102c0a38066aa0f02a435580aaaa0b147c26a550380ae54069b5838ca9ff1f4402b54fd8bce53ee2f28680a9f302a405586ab04e953de0ab810aa9eb01bc08a937ca9e706d40dc856504ed53c61d082250aee18daa77c215289b17740c2944ca9db503c34085e707e153ae2ee8838a9d3177441e54e78a620e32a72c37f07ea0fc2a71d30f0c6d538601780aaa9bf102c9d154dd83b2013aa6dc3f5299953662f193baa95f102ca5754d5a9aa1a02a6bc18d29ab160c29754d385721b52a68c07d0871533e01381b8a99b159c9375423a84609da059c3a126d24a3a056c0b3002602b2a65c00324f953260f09481285e013aa63c3f50aa2158c1c7940f09ae18141f854c589421a02a61c523039215f434988bb917622842a254c187ee1824a02c72b0e32503ca028680a97f07c4a5ec02f0372009c05554bb8aee0e82a5cc34b11654dee08a937aa96f501c02b54b5824611149b654b390ba1f2ca3fd47f00ad52c63e987cb009952be0a38062a95b1c7c34054ab87ee52a63928608a4bb1f5c3e78825250e4972a53c00300c95296222838aa9471ec4a50c7cf00b5527e019949d8ace0e62a4dc34f0de21d829aac55726a952662948590a92f151445a8870a5174a2c9d154958f221cdaa49c40d045a4e8aa48c3d507c6183241bc8bf106d523e216847aa91b178c306548b891203faa44c47701a9521e43294858fb20152a41c86710b5520629e838ca8ff4a6ca3ec197071951ee0c58238a8f3156c3065477a82621a2a3ac6a30e6d51ce43387c6a8e30fd42ac860ca8df1fec16f545391e21d34a29546d904a082aa35c74d09fd0b7e037811901f5033e37a82de8197032c067802ca8d34a1c03147e190021f84031546782aa043c16e88b30cee199c23284d6a8cb1be430154638d4e119a3fdc7fb085551860c2820aa8bf16141d8545d90b6122441c529d88264a720d2c1a5013614c421d8398a8b70fac47854598bae) (q (ReplayFast.packedGroup 6 0x209c46956f38a52163ab78c8a70fca018ab77c401006e5bb620d95a5009d51ce48295a52535200e01e929b28e650da1e6c3cd00120f3cb7482c910065bae412820eadd30b2408f80feadcf01fc0a9810aadcb09ac0da56e3826a0dbc19856e1823a03ea956d2ad00b116c62b285530d0116be35f93170b6216bc0ec8531036d5b7eb169624adbb14341fe841cadb70ffc1fe91c6abb30f64aec56d98e0e174c9d756d787fe52949cd95e6ab0f21f443d887f10ba219c3e5958707195b561ff863f08394f8602984a305ae4f82b1ac4072c695b4e1ff841aa92f174c2ed9496ada3178c1fb95f728060fc2b67c9070e8953c6b2e92ae9003010c943886729e201921e9c5d704360b241e9883b1002209407f80072c4d5b3646385feac6b219c94380432c6a018c2359646ad9700dcb158197009d5b2601b94c8ad8f00f41d056c5a81e133aa19c11328655b0e1c5889d09715b062ad860a913f12f4a42889ead7f127c239808308715af63518462ac7f159c1e2436986d2090aacfc7270c1549be24985192b3d195eb1f8058867b0cf4107444f877649ba224c44f0cae1122b5dc0c111c15ae6258868f089d5ade15286c4aa570114a9556b5a4ee1f3ab59c64d083d5ac601b84010f9e1f4c94387cb2d5f0194031804f009a02e41a081c5055a4c12b56c11b24ed5aae01b84012b9b5734026542b880a0e7aa06c027002a02ba997c02f281a06f2580c1e5265e1b1a561c421089522064408418957b2c0455e809315854e5e08a941497434e5c02a4ac381222e8255ecac315794bbe1c0942a958f4bbc9ed4ac39586025c563545f8822517ab54c0c908f95a9e0cb819906294f869f0810eaa63003ca9856a5903e0822b51c3f3073154a6087952902155a8601780af004e06eab4fc4072c692c0655e8aed012a2c02b4ec40108315a6e0a393daad33048402a5697843e016ab4ad17f0a824592b49c7310e5e15aab48c4c50d461ccab47c4fb06aa1d7a7ebd68f1f963f5c29c8fd8ad1f5a3c29e854120655a3e7fa853b1fe55a3623680330731596e180830705ea2e6a5b2cb6528d22b741738ae0a8d32d9417582f116b52d2eb2d8b4b0b422d1a5bec03728d2013a5bccb7b16f2169c5be568b843a08648c54b35828e0b2459a5689843a4192b43c06f2cce03fa5b5c24f16d65a1c5b182f915b92d9656f8b5905fa2d92b43cb6b05e60bc45744b6b84a2093c5b58b5906162b7ab3ac251049e59d2a05c72128155a1609c832cad075a0c5b98b6305ce2daab41d68316ca0bcc5ad568385da0bfc5ac40c7a8ae0132061c0c7018600b2b40c13708b200c4058567fa7361062b3ec40100c959ee2009679806e4bbc032567782721ca4269567582720dbc394832aace721ec20d5277a50a4a1c2059276ace31f4443e841aacdf152ca07566d90520e32b35c0cd005959a62c583b8accf20043ea805a80c300dc0305665838a4b42b31c40100cd59868d181471fd9597e200841aacbb4e6c20d55638d16558a592c5a51649596e2d685a3180d59663db838aacaf1aec35c8632acab00dc0275653808a0ed2b28c0372c05593e01780a8a6fb5424941937caafb00bc05680ab049e55f2b26d64d2c9e30042d58c08ac9f16a42d68c02ac9b2d245a585a71689592e3e78056ac93174c1ff8838ac8f04fc280564586de0602b21c11d091203eab20c1232c4a58fe95684baac7b120c1fe883cac771f4c3e8882910fa0e2c20c843b0a16134a26cc0430741134e26983d909b1130695584c0ac731d0427742bd857a07dab1bc12d25b558d6021839eac67127c0ab850085bf122416f5631913a12fab17c89d097558b69ca841ca8cf519c085562b806e507e9d18063009e01341a080b9283d58a643d8418ac4f175c107562582460152b11c03d073d58869cd838a8c27047402a460b8c160f6c309561f83a61642b0ec2990b25230e37284f71185586e0c683490eb608fc12086370a5206e2b0cc49f0219585e34486c511ea1f0c9355307a60e0d8ab0ac6e70dd20fc21a1c3430e85584e007801d037958461bf83f307e1583e3d687ab0d324aeab06c53b24fd582e37287930e65582634586c6ac0f1b743a146598d5e1b1436480e10cb2077441a4aa9864a2aa2b02c0b9012a0372480c3fd082e240427555d38efa0aacae986c4ac07100420d9601ab520192affc5e30c1d57f6372875cabf7003c1da53d589064f52afcc147091a560403155db8fa61f4441492a92bb60e32afbc4932beb104c1f85429806650a2af9c22100ad4e3e02b8003271d57c61ff8643083549ce3a69272abdf00f4af6d4370c8657aeaca8904abd30d543b055e78a26191420b55e5887253eaaf1c5d10df2183aaf0c64f11ae22f645e88930afa198423755df87c64e7c27f83550eb557760c281898312061c40b55b1ab6206e2aedc03d0f9221a4026804f07420ab49754487807a120c2435553aaa650d240bc1e5102e1512aecc3eb0c19575e096849909a12286112928e902f228440b55d587d61342ae9d33d06b9574628c946aa8871174a2155cf88d651aaae6d5a5083151ae209946aa8d351a43e352c5a58a3a32ae5c7d12b5b087402b52c5a2e256b49628f42ab1304a40ab9434a58b45dcac483c3258a0efaa5fc55b297d5726a7d95bb8d6e171aad8c183001953ee309860d0dce53ea962c5991a96) (ReplayFast.packedGroup 6 0x2641ee801105721b5413c8763010e029c1cc80df10a20d7206fc6e104921a3442088a505a61c2c2a095650a6a35d411380de94bf1a34ae949c1864226b499283350d1a0b9434f95d3139114de02d87d71022095c0d18531033a063c04c800907de0f740298011123624d415686c70a6e270452f86670d561a9417083990c2226a4164969494bf14c40c783dd00a6004413a827b050a029c969839913520b24b4a948d2301270604c805b0fae2094a7745378fae20943e7944d0a6d1b1e15c869f04e914de02990f913921a1c2d586c721ea23ac45c88e7138211061f7805307ca161486e82d1880e200206fc2d1006e00fc98180de85a31ed42348075252d071e26280aa8133095c1f783dd00a63f0452f8a7f1fa2061404c8fe302360b24424805b0df21f5c40888250346589c29886092039026652f80531f82002400880210132044c08a811d1f56405c0558459087659647f7409994fe3f440c28a5f04ae016c9c987d70fa620440ce81a301323eac0e380a71269071e29883ef07ba00441cc8fef0c22150480e40998a621fac0c28cbb00a63f0465b825707ba0044037809b013210ec34982ad268e0e6416782d11fde0ddc22085370f6a22c405d81c70fcd4e4e1928934a68f24d4992c31b13514a2699289c89093046c164805b062621243ea4a7f94be014c7e0825725123eac1358fe302360b2402d87d7109629fc189531387de0f743074a7f84d63f8c989901d126a029c53f53138df20fb41ee87070e02405c81081372a094a260298fc1022a01bc02d87d30fd620a404d843b2016008c0088a7f203a4a2480d81f1037214c42b095031fdd4a260298fc1022a0f7400892af0c9254447f74a7f87de0f740089479136652741e24a5f84ae0fbc1ee8219043a08547f1901d1fa251e4b85826b203640847d580531f8201bc08a900b00aa19343e987d10fd621f404d841f0876142c2899313202d295e0c2819c92af4d1c4af494d8eba18ca234c0b92e0209be1e48062814b4a2402a40a3862e4cca004c009014602941f683dd00a6255c791894d04de058c0bd84d11eee11a49b0939288d3297c53f84b714ad09be4ab894d0012014c7918f6b0146029415b83ed07ba058c0bc817b09a23ddc08f8f4304de09ac79a82171efa5c2c7c086d50a2611a44bd933f01da2822b85c3ef07ba585e393860e929b014c7918efd1ed6002405180a5056e0fb41ee83e5129a058c0bc817b126225142688951028e3ddc2898f7914be1414b82895f0556585a4abc0090146093c1f683e52e2e5c2cb8c821502c605e40bd8931128a25449c393c10a0a4cfc4a081fb127608f41a9893312b24f64153878b0382074c935895710a6168cb8dc81903c95c66b8b970b0012028c49a57178012035c0298fc11cda00dca58970f842a086485c826b21895c2e004811b023a5c2cb8782152e2e45e41359144ae2f0fb400480a3014a0f74b8ac17b09a15c3e08e970f01ae3b14b89c037296352c402b570f8012028c05283ed07ba134426b9361135203b40b2896cae1700240528fe32e1e405a9c5c21527314e1e10a8219270e09ac7f1814722f54e1e7e88147228d2aa68bc826b0fdb08548a2427386964b4a04ec115023a422a004c2b700a600247888f23013a09dc7a186670592045c170816d1281027602980091e463c441f683dd013a044c08c8f7704e605ec26a427380123c440298f23013a04647bb82b7268a1ca47c083ed07ca058c0bd938725c2039c28082952bf905c62898f80813b002412b80d72e160dac04e817102da014c79183ed07ca0cb40b1817b267e24c428281471ef105c63528aa926c24e2a04ec25701ae5c2c00480531e463c4403782b707da0f94112937d1ef2058c0bd92e10a01002612b80d72e16014c004904521c610043f680550f9e1f4c94387eb013202740008065044a10ec0298d0b208a0adc12783ed07ba5c4c13b82730cd6199c352968d21a2111487884d702e2133ab89c43b00a6411415b83dd00220dacb8790f1088a43441cc86a904f206bc121570f82f64c4a3f6c2b700a6044c091812121e243140bd805307da0f7426a86a50e621ca487b90fb0daa0874062d32b1391002612b80d72e160adc3f6907f0802002408e908b2e1e1f3c94380c500c600dc72b40c5828e423428d80c501cd5c460338065000603b4104570f823a422c08d905f07de0f7402b821d21224dd6398860e8013015412b80d72e161fb483f84010f9e4a1c9ba80010012018c03280f3107207f4b87537584ae035c3f687cf26ea424410e970ea6eb095c06b970b0fda41fc20093752e1f05b449a5375a4ee423494292870432417c9ba908b091203fc10081fb10725c360028064a6eb0fb41ee851b02724dd2b85c0531f563bf47e087ed80de04543f68098ae1304647914a5fae1212cc25a8a5eae1325342588962ae0f0e041c196a8ae0b1e4494c56f18d3a4ad296fc75102b61412276d6f109d916260f5858925bd5c0e3978680ae0301cc05c80faace74a1cb39569b88165a6ab7fc68111ba0e14afb47bf8fce1a543df56f5adea0192b7ec2c90bba50ea9f8d3f10979569ead38416adf700dc20d887d10f621fc3e892870f960154031804d02265be609f80d7030145ae7aa821922d55bdea83845f01554fde00793f6adeb1f8c2ae862891a7007496783b4904f)))) (q (q (ReplayFast.packedGroup 6 0x18c01b8ec4879f099c02f80410132014c87890f30246102c822970f00ae1f3c9438063006e39b2133c041022602640048257049e0fbc1f680530046004400c83e50042147496f83cf1a1643c40918127208a4314a8380ab2e1e0dbc133826b030242e40ac81850536015c3eb8811104a068ca26853121f251ac3a6842d08fa117c456858d08d214bc39187a8879f0f9428e83ed25be136c3b180410226002408d811d013a45e41b7826b0fda081402989bb135a0cb428a933f05c622a44e886db12060cec3a24205a6c226ec48d89ad13521454154833524f20d7a02fc04102260264004813f0882046c08e814700be081490f91790a3a5912102c3ed07ba0f9428f818109aa0dbc3ca93c922f5017e04c8441028e010408e811b022a04fc089800900be08141e78aa901390f3e1f283ed2782093c1f783dd0022008428d939d0302141428084d10d4a0acc19193450dca10b4a7c961b0d0108169c3908c80bf542c04c8441028e010408d8115027e044c004805f013a417c84a893b2119017e04c8041088208140a380ef01d603b408e811b027e044c4b5917904d645140c280570fae1f3c4128209041e0f3c02f498d82fe25da4b5c02100220024055950b08b245948db91af1277146c4c6420581de03ac076837700ae1f5c3e78825250e017cb8883cb0419017e02e805f0f62081441c4441827e24ec070c05321f6110487990e30a2225ac051817f047e03824b5c05321c639b4220950b21f6342468280410226026400481810a4225ac862812104322706b58805692d70104004896b14724cfcb42496b80a6044c00880210e62131487b80ab043a411448d8093136d1106220896a931b06044bbc32325111106029804102260264004825707de0f941b58e6d0302146c8788123208a09acb8790b900ae06143eb87cf14be2044112822d033a43e40f084410c6d25ae0298d0b0082044c004824f07de0fb41ee801107ca00848628121024e411487895070156114c28d939d0302141415986e529f21cd42d8860c927702640208053027e044c00483750302438c285851f080243c409190452e1e4e62499c4892cce5b82498c53108760e2248cc72909a9124610c91830e4a08748bf435b8dc61d12070c9bb13ba07ec50440bba66a2a0a020c041017602640048987126624640b9815f131a25ac4b982a9017208641ad88530fe601b40704041926200240ba817302be124448d8a3112da26ec4d680df0081124605d8491013124c605d8099126a1246248806d806e504c0274041855202e4029804100da092c0c38d09106a213c935492187de0f7410e8215043245fc9ac911290830ad435481af04f112461f783dd043a085476593591cf902ee24880bb02be252205dc491129224c41538359001212440ec80110176008c0ba88fb06c6214c3f988ef149224844bb89c101721b2406e8a4d010e0ae434f86d704f2063c0dc88410b6a072452249318922286c0b989488177297405d8a6902e608fc4988341127529a650d8a5d92e60cd419d815f12ce4cfc4a04a31926a05cc0af89731359124604c84910cb1257e4a289590f0e542c4af49c18b3216a42d685a30406257c5478a31149a2a740af8363078a0f0c1d4898110a60e3c1cd8a69112611c452e48fb8ec6542c3fb465983b200240118011123624d4156817502e6057c4dd89ad12e625b406f80b906c6214c42788ef0fe6196406e89c9010e0ae434f846904f216fc0dc449183b2087410a8219092248048bf8ecb08020dac01b80550f9e4a1c0328843844a090a248c4911a5e34ac8898e7d226e5c2c02a8401229e1f3c3e987d1250e1f2c43e962b0c9a597a248c3ef07ba008c00881b928f258fa137c5312a2502ee0af8167128901b604c804100b61f3c94392850006001c03681450175080e34f84688177010402d87cf013249dc9428007030e0aa405d824b040626a407f933f26c212444e889cd0d621dac3f496ce840724d4154809900b61f3c943804124ee05d44dd80df04060b241af4203800621544558517040659f206fc7630f061e244e689c90d4a534a036c26f01f5010602d87d30f9e4a1c3eb88250132002406f891b121a24d44e082e527260c8499289cd135a092419a86e1055201b405d8843006e010453f826504da26b415480e10fde1f0441a88550d5e0d7c47d89c894ff02ec1548d2f106a1fbc0704843a64a24343da80f102be25b2036c24905ca02640298d0905a642e4421826b208a00fc3da806d0fd2089c946403f807e01043f440bba50a4a1c05d49c1926a2434004891b00b602640b9817502be26b44dd896d12e60aa405c89c10f0629fc94580e10f8221541b1528b85521f4c01b87b500de4c041b14a7f8df21f3c94387d7104a0f7402990c51cda0bb4a49962721f257fc87b49c18012246c05c82a9121a1f4c04c825700a627349b089a9049227046848e6d14be089c3f492d1100e053c28890e294bf1f3c94387d7104a4a2a4e0c249017221240788d4f0f6a00dc07080412605110622090f490830a9c98381e48a6f0ae413b446985721b5a05dc0bb08d1037e12b805b0fae20440d18537126a4e4c4e68321135a4c9419a82e514be272412b805b0fae20440ce81a30a6e24d49c989cd0012246c15689c1064226b49928335121a0b94298818f0f9e4a1494388250fa6) (q (ReplayFast.packedGroup 6 0x18e43a6874f0fd202d40a0815d12f901060298f231dfa099c3cb80a30012014c791822500823d0c1f783dd07ca183c1948f7d06960b8c3338675038208e431981cd0b764aea0e6cf7d0012008c00881b51e6a085c4c392f30b6a15b20e0c2251dfa00240118011039a08d40da8f7f1e6a085c0e042678f5600240298f23044a01047a1933f06510106164804081c326b406fc1b5042e3cd2051c1470a3a3de2020c2e500a60104969834b13b2275c17f89e4808301044ff409d80a63c8c77e83ed07ca4cfc96982db0a0a0d2c7bc814712dd01064f382ff142d002602080531e460384164809d00123e04a8580a313524cfc9b08a38814701040298f2301c20b2404e80a31351002602080531e46038416480df0226027477e825707de0f94004830f108e0814112822d1efe18e499f837513fd081640f9285041a08241e8800701fd00263b1804100a63c8c07082c905ca027477e8c8b191e0024029891b13520aa496982db069625b410289a281c3037c089809d00823d0c9c98321264a27344d6833501c204d44e482b90d3e1b5c13c81f1130e19644d940df81be027449a420582824e0206fc09d00a60104791820526c2037c1918f43038f0b244d440df838e081402980411e46037c1649361013a26a206fd361013a014c0208f2300123d0c48d89bb135a26a415480df01da0cd47c0835f12da1ca4429884f1eee1fcc4818119096603744db80b5017a26e427e842d13a211ec26d835a838f0814133831b040a014c0208f23001200440108117023e3c440e38f7686374d8404e805300823c8c0048f43123626b44d482a901da0cd44b6927506363e041af87270f3a214c7be89c313923dac47786490d910c6e3b1950b26b9099e102805300823c8c004801100420c8c9a28f430156047c2628f76840b081402980411e463bf400482671f020c6c1e7851f0a3a3ddc7bc8119028e11040b489168883010477e80531e46099c7c0851d1ef2051c28f8f770912142c6458c8f02d2102c4ba897305520d7c42987f3007e037405e84ec879f01040298f231f020c6c1b78f428637047c28f8f7684cf02743b1950b139a4d344e44205813a014c0208f2307da0f7426a8f77023e3d0c1028f812a1625dc47d42058082014c79183ed07ba13547bb811f1e860dbc3d5933f06590706206952f2899027602082671efa175c102809d1e22014c7918efd03823e04a85831b268a0c9447d895702323ddc28d8e271ed63de401b84010c962444afc431b8382542c0208f81040a0dac55241c18082027478880531e460fb41ee83cf0382044c08c95051eed07061e782050082099c7be836d0ec6175c17280531e460274788806f1dfa322c647800908820c6c0e08929145a283c154833503f60d74429884f007e240c9be8f7906b62ab43a68f7f081a5bd20e0c2050082099c7be83cf08820c6c1b6876305ca014c791809d1e2201bc77e8c8b191e00242fc8a35125a285c154833503f60d744f28853109e240c9be8f7906b62ae43a6835314d608e40e087e8888325642fc8962879f081402082671efa0db43b182e500a63c8c04e8f1100de3bf40049361064a1ca47bb811912b225044a28913066a07ec154835d109e215448188ab26fa3de41ad89670e9a1e4c7bf89510c7e145a133c2052e16542c0208f81040a027478880531e460fbc1ee860f268a0c94398895702323dda102c09d00a6010479183ef07ba3d0c109821b05923cd47be94791ef6183c30686a526c221042348267141d027602082051efa02741f783dd0c1e0f3c7a1970b064a0c8c4af8f80879f0fbc1ee8041040a3df430793610d4a18340298f2304260b2479a8a0f28f206bc7bd846904cf262c2d68a12840b086c10b8f3504d63d0a04ec05300823c8c00483ef07ba00440108113015602747a1811f0426086c164830d1eee3cd47be845928f20f14501936114a10276020826b1e6a085c7be80412e163e041358f35030a00840088009022602ac21d80531e463bf41f78e271ed602747a694711ef61934062c1e12ddd0276200803706ee0e2c42d92870f6203ac031409980ae017e40781a28083010408983ed07ba014c04e805f0ec6147c26a872909220264adc811b0242411204cc3ed02260f74268843b00a6116404c811b2cb2434204cd65922c9017e04e805f0082044c004824f00460044010950b018a045408d82050132099c0558453079e35444908215043a444c8bf81b90e3216c21e7c73104d60b3e10a821d2295099e82f821d0e624242102c3ed07ba13540b4817f130625d44c0897301c31a14ae940998082044c04e80c5022a046c13380e10bae4d84352950b094a017c04c8009079e0c8c486896d123627244d489c3135a05a435782b104920b3c3c3835f040a214c205803f2bf10f3e008802123061cd482f86e50156131405d42678082031408d8115013a017c089800900220084398918320be02ac26288fb02ce25b2070d50b00120044010917f2472424438e80ab13925a4499540c580a6038487d816902ce23ea04ec05f0082014c133950b013a038487890fb02d2059c091812714f24114862970f01890276133950b00be010408d811d013a45e4913826b0fda263453c896d139205a4995426780be010404c8267079e046c08e809d22f2487c135840b0fda015c08e87cf250e) (ReplayFast.packedGroup 6 0x25f24c4c02f2dc9261ea86962493071924a78498184d61fb49ec964e872f15841cb497d82464fa43e9497b871650cc02a497786ee4db24bac40106ee0934125803708361ef4442413182624f124b9c4972a9525be01e804c92db0fecb63496b893204cc26b410982560b540aa810892cf055c24f812b0215258e241964092bf14f4a894955a6d65102160c2c10da92546298948c928b17c441c493d881e0fc249dc225274524d626183f0925b0ff42868418925304c44484927830a14f4ad0492587064f5a490c0971589246e1e48418922f5b3448249138d3a1b42488c3ff0c7e106a487c3790906100c41c490d8c6e18d41aa85eb09f61d72409c1e1102523ee96294cc918b00c4a1348c3893e5622454c483097d220625d83fd25562202083c3f5293d033e08380ce911f4a841c64855a94a037240fc40b00c5203e24195428fe71924482463b881e104c2c746358c760f8c31a449189224ca4ab147ed8702011ca2347a982460484747456d8ae20fd42b647478ebe4bc41a4832c8c5718ac31883f08e2f1a3437085f50e151b8e08a81191f0d1b2627196ba8d5f072c30e88e28cb30c0c2fd870a89db1a1c2d582af0d8511a69c18746807f0fbc1ee802300220f9401f89bd08d22a3c32c8997048208f45138a8b0c1a277c3c381fb0d5e2834276933f037a2a5c31c93610c3e2a4c2fc925a8d5f085410b8f9a8cb3196400492f28cb31964008802303b206e44de803f07de0f7430684ec8cb30fbc1ee860d151611a454782af007e1e1c3bc85ad0f0a1db45138a9314da2a5c461927506921b94afe8a6512fa5a4426d80c1111e2962234c9bd007e0fbc1ee80230022542c0de8a8b0c1a11a454983210d324a6451382bf132e4bcc27687750f162a5c536933f0dca582c39a84cb064d13b68af821d1e7911a61ee83ef0c1a2a2c4de803f07ca17e423484ed132e090411e85bb144e277c54386370f02187492d44ed88d216644de8a8b0bf200fca8589f30d220c241ee83ef0c1a008c00881bd05424bcc130915f10621e0440d8a2703ca08fc0e289de88d326f454585f907ba0fbc3068023002200fca8581bd25861b644cb8a2725e61e048af435fa6164d5a16dc8d90c9d00fe01f8a0d06be4ccc51389bd04ce277c02992d915260c0c16d8973267e2a5c3b1846913e60a7c1ae8a8b109e240c5584469807e2834029835f05c2199c9698285266626f4011801108d206e413a435f937a00fc506933f152e1d8c172836d144e0cec1af9361152611a44cb82a706ba213c48196070c2a13b41a58a8b0472186c0e98a8689db0d7c1b689bd048611a601f8a0d26c22a4c99f8a9709da0fbc1f2823d151618e43d389df0bf21a7c234861f1f3207c410a915c86bf00fc506933f152e0db4513833b05ca1d8c02989f3053e0d74429884f105e240c1af823d1516277c558861f15260d0c375831f0ca60b8c4aa8263052a0a14048808701ce249a1afca27267e2a5c19d876313e60a7c1ae8853105e014c4cb92f304c21a4454986eb06370b8c12fc34b048500fe01f8a27063608fc4ef403f8012008c00881bd137a0ba41ac82c509da014c32c897d007e05b44aa832701da3c6c10a90b0807f13b41628359137a0ba4004865912fa0cd44f9829f0ec60d7c42987f311de008c00881bd124e02e416780dd13e61d8c357825f007e5adc54746af804600440de8f348cb327cc4de80110042058c0af892712aa0c9c05480912d123c2a27ec6850b5a1b0a276c3ef07ba1832248c68b04c1110615983cf8d4a09d2190c79f05764a6218dc1fb13790b4e09c891884e71a64368426780a609ca0e6c6e105a507061a9875e81c30d2c17140df869618e2051d50b258606ea04ec023002206f2020c00907da0f74029801100423dfc87c80410226045408d811d2126460491280a901ca05ec0bc84d50e524a643fb923a80d31f5c28392e880833b340348009134a014c87c901f1efe016c3e79277245a1f4c3e580370082142c1f6802300220f944d99635009e47940ec81b5229a06640f0951324660eec8da40699efe00240118011042a08748a69237037a159c298951323690106020901f00a643e40a3922d1efe00240088021013a05d40bd851b015224f4489922521261224034409da03e014c87c8147245a04fc7bf800907da0f944a8850513de05b499f892514120b2407a9181026a04e4849922500d30254b204041a6f225440af897a807f1d8c00483ef00a6008c00883e5191e322c77e8f2300821e743c8869901463dfc31c8633044a027411b82e50e4e1ca438b82e31efa3ddc2eb848900d200fc11e80e0807f00fc14e82a7053e1b5c2dd898880d300240118011047a037c4e8403f86760d74429884f007e240c3a187470dc6051c205890f2b0201a205ac9030e85028e02087910f3a1be40298f231dfa1d8c004840d045a177404e82e50e4e1ca47be8f770912028c516891113ee2ab441c829f067623141ae86010bfa214c4179262814718fc7b5409d80a63c8c0048f43013a0b244ff89e705f626a2020c0411dfa00241f783dd004600441f2860f04863df415f92d501461b5c0de85bb1e6a18dc10b938d1efd028e02080531e463bf46458c8f0ec600241f783dd00220f9434d86cb0d3a3dec1cc8f4d0a72289c54989df13e608ac113822d053e0bfc1ae8f7f10a6))) (q (ReplayFast.packedGroup 6 0x60218cc345063222cab04c13709a55186a30804cac0b0e140c6802cabf3093c05745db8a8214e489e448b8bb6122c41c55e78b562c82ae9c4990221570e3508572ab831be497454b384ca0b0a994c87d10fe52cc99455bb87f6576aadcc13909a5525e2ec949685670acc14d546f891251baad0c0032ac923a628d849311d1560e340855f2b05562631785c68977529444e8489088a046425d558790fa24b2ac1c29b037e1b342e354c5807a013cb1183a112de02f4a62557d85922b7a42fc38d10be180aaaec2d50535556e353845eaa870ddc4338487107154ee235850b0a0154de2e98405107154d62e98405107954be44b846eaa230d243af550d809a013c06b81d92d4153e628684172c7a21f2a78c46b2c4550962eb821b284953b61128634a9a71c5439096fe8983130443054cf8de60b82a66c3fb26521062a61c58d07714ca601e83fb10fa21ec43f932910ba219c3e5838b071a5b1ca61804ea98b238444a88e6a96b0634297549f8e821e3a561c4212a6a2b0aa4ec5d30c01522e3a986f6a91302c4a34c0270379518604687b09177148c45d857ca8a7139c41e5447a0fe52948fd544189125922a1cc74d0a321eb2a19c12f021d50be2eb821728c10f4e244811f07a5509e01381b4a84b1c0430041ebac9221ea0dfc1eb037d508e03f8110a82701ec097964ea7df126408653e9893254ea422c1b310894f5e00994cea79b07bc13481b6a79300d4a6e93f6a78b047495693b98912047425e5393836e093c13b8137005e06e40c5818d27b21a04229957ca70f09ac9c3538d84323a529c3c13527070dac198510187b20fac30750cba196046c0939100a197432c08e9188a7031114b1794a4a6fb10b422f4e4f82360484727537980b64dac1c55375842a086488d524187fe0ff492053738c861914923536187fe0fec759535d8a1a144c770535986d60dd48c15357842a35029a6c7310c1525564aa94a4a68f563420d525b87ee1cc492d89cca6831aec1dc533f830a54da99ac3f729d94cce1fb860907d6133a4e1c3d513854cae2029622a6530fec992c03d2b0d4c2610c8e90a60f08647475303842a414a980c48d10714bce06b81d900a14b7e24185dd2a8533960f78ce4a5a30ffc1fd91eca577122424190e6a543246c25e528d84aa0944087528b805e06dc0de81d9004e593c05880d708760144a17838a8caf10ec32b527980f604bc93c528980f649e6017826b016149ae25194c4a4b70fac26a4f9ba736107a7ccc3d92b7937ae43e96dc9b6705543f694308133026465b4d31aa7e135a692d62d00a934261e283b49a0b015c1ff96709a07005c01581b499cb09940db4ce387aa0f8c3084c618d5209d262ec32918af04ac1714c518cce19d42b84c4b8d7a034414d4c458d7656ea620c219230530f629e89ba958b1ec43e34ab987ee1cc409c939c955b1024a124aa98d4215c2552c9d912092a76487887a952f0e34549d39b12592a3e13581b681930334064484984322122545c11f2df92a1e11196d895070a9cb324a7f881657e23a3d34b0e8d19663468658926704744994a79acb651a2536c48d26e529ae08a968694d30fdcae04a658546581252ec2212c1929661ff95e694a3104ca29407186f201c2248c2a5092128e624496e8946b147496f44fd8ef213f21e6c00b079928c611193cc945b0114a444a2786ee52d203bc24d00ed1abe2cd86ae89b3101c26c435b867e0d6a511c4112cd1285e28f967694270a94b04443f82ae10fa506c1192871239e2cf88e688830c8c22049ff8f3a26124f7c5e92771279635e930893af1a6c9a049c387c6183a04cc891013214c44ff8377049a092c4f28c5c813302644e1889106ee27bca468dd5081a27fc62e822d006e275a4f7c3f71b66378462e89750c9a182c3938dea8133270c50685310ab6284c1fb87310c1e0fac4f7803701323112509c891013234c2506c9c311220ddc126824b0c161cc462e80370f6226943e787c710b6015c10a8d3103e206dc1c5804d04d6024c67249ff93fe178c6ea83eb0ba2270c39883f70492092c11682111046209441487d700aa044caad84d693ff27344e149f78492092c4f9c5dd041d02661258247013127be1bb824d04961ec44d2885b02264fbc1c44099842a02624f2c0372ab9277e340826d03792776941810093a3276420d49cd87ee4dd24e4d423036d270e4e68d4b13a20fdc4e18377049a092c10c80570fae1f3c41287b11392277c01b85d11baa31044ee8c4a93bf17744e449dd80a6126497749d9a7360e324ebc24d04961ed43ef8064939b352c1bb824d0496010c4e649d191220ddc126824b18ba00dc4e6c7b10f9e086402b49c98492092c10c820e9387270c08d8d4a93870ddc12682490496269402a87d70f9e209494280f901fe01741e88210937b126409684d492d71cc44b549bb871a4e6caf849b9845a019a4dbc61900c9260601789808193032423a96f692fb1f1cac1489192fa0474091811306ee093412589b70f621f3c3e3885b10f6015c1c5838d09665a746718d0318a201ec448804f005e065c69249b7806e315a4bec377134a01544be80370f9e1f446288c3d250a21f449689ad18c2230c62049ad849a0924a4549a5849a092cae180549347288c31949978a5216dc933498d8926262e28d84d092fb09341239625088a) (q (ReplayFast.packedGroup 6 0x21ec43f838d250e1f2cb654ddd804e00540584dc18f921f74b1548f991f2176e02b87d110fa061c80590210bb6192c1b59347083e2dc43c193c291f3061c90c81871b820dac0f895030a6206dc02b87d30f961f3c94388f90b32542c9e295191d9e3774b8953c583e2015c3e792872a0614c475b83870486173c2e38225077e16149d1840d2405377e3c593c49b8307c402b87d30f961f3c94395030a6223e42cc8187070e06dca8585cf0b8e0efc2c28ddf2e26506c6ee8dc0a83754648bb92030e0201a26efd6891d86596c7764ddd806e013c20093a300c607141a080b91bba377ca0d5689aa323adab43c24f04a20c9ab22c4012cbe56a403356218242049c84e55db827e5832abfc07b2861555e4aa8ec480d318f403455198c960b32a8ac70102424ebaa6fd5fd0c7152769eb8966a9073eac4aa9016a55f18f4a4e5219a43223e489b5219859a23e4325914e9b87520c26c4db389325b9c6d9406980d2015a6e0cec31b82370c90e913d9122015a6d9c137005e014c24c944f00f636ca4a2c5312a05176e8108fe30c964d1c38093c28a2f1adc35c87ac859b10049a34187830e251495782cd2c8a176c1c688650f9a216c9438375006e23e4027913d03b2145c121851d044a537c89d4e05a50e524a448c40d006e1f3c3e992870f96018c03295db00990b360c38945255e546416645178a720e3443287cd10b64a1c01b804d2a2a013c06b811303b20604b448242859b0874702876312aa224475e8db7210a015c01b802f0fae1f3c3e996592a06212c3e5843b088610f42988533009a543406b825704d615a48bb90e9024e1c1c18993c524ee0b34aab85169d0721248744e059d7a482402b80370fae1f3c3e996590a0e4a1c94287cb0876013402780d7055a3814a4992189c0b147c0c783750ec61854702815f026e04b442c908521d253d49084e058bae134c0c086f9027e18040308651044e5c6c46b4945830e0dd49578401130658844a282212afe3a0a4a2d2af030e2514200898311f238124a2c8f91289588610e8187255e58840c784011306381602b87d30f961f3c94384012cb637547728e052c55588610e818f128937962c58680928b37841bb80570f9e540c3e8887d128a100420c87d30f964a1c4c19393044e08ac764803700c6013409f84df017221646f88df52835378602b87d110fa1f4c3e587cf250e10044c1837708325964a818945094e3b4c6f08de52c554abe0c392af10ca1f64ad652afa55e406a92fd1fb088a41fa165c4110b0a497cb298ffb24c1061e165818711f239f2ae7c40d2acb08b492ed25d00ad529e9358110a727100402b87d70f9e209494394a72ac90b2e10e82ca8be3588420d42cb830e0b2c2f8939300ae1f3c94387d7104a573c760822d2aca1034a5355cfacb63b32addc8b3254a1eaa9c9c1f1070e540c02b96590a621f3c21d939310ce0efc7548cb38b9215dc26c45f1843a0b2c0c385f0950f0a1c11c45f19d6e0ddc200805727324d1ca8196590f9e17c441c84a71d890e8e0938a868597390c0c3c3a3030e32cc10e82caa88f047403642cb91f200dc1bb80572a0659643e787d110fa44dcb2d969d128a0b2c25391549967061c47c8fd0830f0e8c6598187043a511a4a2c401128a597aa23c03700ae1f4c3e5804d01ae1f4443e88292cb210eca8185310f9e0ddc1659447005e54342b4825704d645dc8fd87071092438a40dca83061d0b2e94384012cbe5a7403185f1027e20e424084a709be23c490f4187843a32cc1d1900b0b32015c30a95bb0fa61f2c3eb88252a0614cc29f965903e2063c2eb82cb044a082c0c1824b030e3f8c4c48fab088a405a165c0570fa221f480b892d1ffa4064106c58524e5061e105820d0006061c165804d009e0ab40f2881b202e10f465d887099670874b438037031e166402b87cf0fa64a1c3e5804d009e32cc200965b2b9d5a1e10e9686ad23157c35281b6874708741d1557f806e55fc112824303b25bbc02785f728ad55fe01b84012c064e8c2fb957ea4bf10442c2925f0b9a594c02386cf05363fee11b874f0c690e8e02b88f907463fecb4887d30f9600dc027804d0f9e4a1c2cc91370802018c9d180b9068207146978d2b28355a4602b87d30f9600dc026804f2a0614c4b2c843b11f20e1c9c987cf250e076401b87d30f96219c2cc83bf0b9215dc26c91d70802018c9d180b9068207146cc8d9d28355a2609f822500c13fee2cc8ffaac1304fc0c055db81720d04117941a9ff71f4c3e58037009e013447c87d110fa1f3c9438ffb08022444ae7c0632746375405c8341038a3764a0d4ffba50e32cea499202874723e47e896872cb210eca81853100ae1f3c433851f06ea502c2cc838713de07c46229393077e17242bb83a312da3ff21d1c6150f9e219c6598ffb2bb6503c01e95cf0745576e7fd900f0806576a9c9c1f1188a147c1ba940b082216142e386cf27264ef431b863507d61e449bc5393942e147c11b81b7272609dc38a9608ad0f015c3e8887d2016244480f42058592046c10294a092f71f4442e897aa6f3133c26a843b02264de2b3bc6b10d661892b34c49902661352b33ce61088a3b5aa09c26b2825599608a8054acbb18fc1ff965cacb718fc682564591f239eab17ca1722bd586e28d93ca891f1224247560d825a4fbab05c36f0256) (ReplayFast.packedGroup 6 0x184c1c590b109663994a1a4d318a62026420083f714d252348c193750c8a58e4b77887b10fe065c94387cb1a3658aa664c06904bf085488c4163842a3f22030c06104be09ac0348135270e0dac19386eb2d0e34c4393873102c6332475e920929a637f40ec87c900da217408e838b21d210ec9444cc9826a09ac6648531071a219441487cd10fe5a7469a8dfda9a60764b2a4cc9a5163b220b1c02f1c923324812928b0b6214c403e95132c9e02c408e8163085e50d47e24d31831e3b8c6fe8e01242e40cc94584010a6255c46e0425f84d607c40db855b005e06d40c580272d2a01a409a836b064e593c12f94d31d95097e666825f27b101860308d30a99b00dc8abd51708025a7403180d71fa7142cb044d359da6144c7734d31842a45224dcc73107ee1842030c061071a2174a8989b91fa602646988d35217a047410a8e7b1a4e42dc6e088c3081644ea85ec215227134d6414887f10ba216c1bb84012d3a42f469a90bf895607f441c50bd8802216c94393a3042a39f269ac2151a693f6e338845e9a630dac09a89cd0e62496c69885e7065a05a414b813105c53f4e42e8069042a44fc2008fda9373544c1c6882910fe26e410a8fcf195234c4b7a8fd3118624b47ea4d31826a0dacb43934d139a1cc41fb855707d634c2732d69d027e56aa030ce6500c13f6e69f8d3b1b823a12744d13f1d7e065c0364e658a62524463349b980d2455a030c36b026a14c40438069137239947ed90bd0c161be4393821500aa1f4443e80611d1239ec73f85132d39018602a87d110fa1f5495587d30f961f3c943806d2a2e01840ec80d7027e090c0c082250a164e8cb4e83c9097a44e285ec055042a34fc69d8e852d6244fa7edc0550fa221f43ea92ab0a62455c30586f90e4e08547e78fd31fba144c95049b9937239947ed821506ee01a485e85310c161c9caec836b026a42fc461807b286a043c09f8163063a02b421d838b10b6219441492870f9a21fc0308e7b1cfe4d74b4e4061806e01849dac04f22b308948a9c1d9048542fe85c811d228942f610a8d3f1a763a1489f9153080204746e090bd11864564496963d10f607f494393a29fb714c403491570c1608543938fdb1c723f3c7e98fdd2dea178c28988c300f653340848fcd2bfa4ed2732c531269a319e10a8069229503ae01b804f0f9a2df407580ef03fe21e24dcc53100d258bcb7b8c670c1657643938215081a04d4732807b286a043c09f8163063a02b421d838b10b64a1c4dc4e65881a42fc2ee96fd292639fc08e8e64adfb0ddc3ee9287107a217443d838b2c7212bc89c4c67842a10341bb8d3f1a763a148a98dc10bba2174633883cadef14c403491570c161c9c10a83771f9e3f4c7ee96f50bba2964461887d2c7a3f52b17c53100d24d348ab8215081a34fc69d8e85227e3704a49885d250e0e2c43d843b2c7258ba8abc2151fb142fe85f811d22ad34d673f8d351b815bd67db811d1fa558e632296d2958b103424681472c7103ae01b8b7d009e03ac562545d88221d3427f863908e60fbc1ed945ca9db15dca76489589b25a7c9ef928f0396238c44a86c8add30d2431c56e1871a0e2cb66c531087652f2400c40708262002abfc2352afd57e612a95f8825f04bca1a45cd8d761adc2e65695849e094c0da557f846e0a6aaa3d28f0c3a1362a8cc0830d0154560f09596aa1b4a6436a869d09ad24a603d89288567093c15954d3951e09ac4c48531004e0e34b27886501ae1f34a8b545da9a64de2464c02f04d62a3c4c48027031a232405854098802260a96dc13327ae4b6a9c9c8670f9d4abe2bb9408a4b3046c89ec2c92c4e001c07c50a986da090a706c12702364392704c4810221378696f81272941345e094957e98cf12bc1c5485f8a82217a20bc511082d2c062c2945f2ca618cc4d1847b0cee1d72573cd151a2e0a6a47ec40b107123e637f92ae8a7f089492e41c394be015a0c3c6a92a8101a610e88fd0386087403488f9030e14fc91a951923fd14fe81b8fb120223f9cb4a85d72a29070e10e88fd2dd25b3410e8069031e23e40c3853f12aa2b9c0e181391bc24822573cebd2a323b9a29fd0852a3242a20e1c18f06ee00dc02b97132a0659643e787d30fa214c429f87cb10fa013c0ec82ad036e4c5c633809328c22b9c0e18b0098cf4214b7090a88bb75174a52453398d2319c14d448faa5611dc1dc4069ad9a23e40c3821d0bb623f4aa38069227a540c90d85330a7e175c7068e09010e0ddc2008057272659649cc87cf044a10ec28588390902129c923813711a213441ed8639254a4fa42479108a27b551ca8c96f52a0614c492c8ec90226016c3e98829071610ec3e595470252546401b913d2a194966a8c9547005e3b24b89965901ae10ec0568569227b095c741917680d3551c0c7806924b23824706913d1dcd01a6a8c80692deb1c048bb406980d248ca2edc21d0bb55ba647c901aaa8f0dac09a826b27060c9c37c82c5005e175c42f8531037a009c0c180b1041e10ecaa38822adcb1924b2f56e18c96597ab6cc12123094d469a89098958f00dc56356cd91f25b32b67c6b90c695b3610e96b72a055aee24184b8ad6f150429c91489f7f3efc08a8fa8ad43144c9dc56958c92192c81b41eb83d62442b44c87b10fe506e94387cb2c5523e610e88f8a78b0c74087521990ba))))) (q (q (q (ReplayFast.packedGroup 6 0xe2a90cd21910f94c0e981821920bd550e1fb860b220209bc26a53038e6204e4b608d1b260551fe0308faaa6530fec20c83fb10fa21ec43f87d110ba1f2ca3f9329071a0e2caa194978d2610f4a4b55e5842a3e82ae7c21922ed56f603495ab843245fa8c3ccef210e33cc4e0452580c214947e2806906ee015cb2c87cf0fa61f2c414838d0d26461c75f90872ae35c4c01b9655055a55c28c3c0691d96015cb2c87d310520e3434987cb0f9e0ddcb8980372caa0ab48c39571abba51828c3ccef19e65ac2292c0610a4a3f12832c121230d3a2683281272135370672f8a271da9149603483771d12149475f908722ee04840c4d51303124db2292c06906ee10046e0951326da01543e787d3250e1f2c292818904323a4a0c4c0550fa61f2c3e78693006e01b4a8b9461032e06226e0c0691b823a4c0908e5e9b8310040348377006e534c0908d5f1ac237041c58093011e545cb3c95458f9207e40064dc1806e0ddc432885d0f9a3704a8b9655032202243de54d380d24ef610c90649d1301a41bb93bd2a264db402a86930f9e1f4c3e594d31d7e421c744803700da545ca30818f0313036c0c454d380aa1f4c3e587cf250e544c2008ecb1ba23734b6553bd80d24ef49005157806e216c4328829250e1f3443f9156a77b01a4765840106d601a49de8dd11b9a08541678dc103e22174121838b044a024cb3d53bd80d2424288cc0930715149672f8cef19e65b2a072c2c927f9018607280612232149404c808700d247fc13f8ec8a4b7046c7364c53850a08e2072d1190a4a01840728c531d6d32ce15680372746018c0e2925a98a75c4cb2c80570f9e1f4c3e58829071a14c4b2a82ad03b2219c0348c53070e0efc65991d698a71a4c02b87cf250e524c90185e327760894aee8a5e83db05fc12140e581ca4464292809900c2021c034930504fe07b24a2c38d0a62182a39ec07b0cb704a408741ed8cb6015c3e98829071a14c4200939903da5764a46894500f604a44c241f5a6ba3b442888ed883db0f6475483cf06ea314c12193bd03da07d44a2807b02521cf4085494580ae1f3c20089451cda3a345458ecc928b25141168ed6a9a3009c00a940d02da02c2629c0570f9e4a1c200822500ce04fca278e6d040a3a324a2ce6f040a3a3a32dc0570fa620a41c6853108024e64acf83cf9d9e144c762427facb2015c3e98829071a1a4c3e587cf250e10049cc82cd06ee5c4cb2a89c127460ab413f865b01ba1fd43f888d92692112c28984a70c9e186441c40e580c2251403091190a4a0e1ca6980570f9e1f4c9438829071610ec07281f103ea0f3a072cc45026e03942e385cf077e160c2c283a9074e314c6de83ed07d653026dec3f72a4a135c38c94d098a7314ca498dbca9a7446409b80610a4a0fdc2009659273210ec28595d909a14ff61e483cb27f95316305872d29f5262e24981371315521609392ad252d1496030852522311fe63fc80dca52f1c0c9ea4525a90a14948054ddf920a0fec4b694c50c2e550a292c0570fa620a47218099202e32ec3e8887d125a40644618fc1071a14c46ef8fe3023a596421e80570fa620a41c686930f961f3c94287d7104a081451c82c9000e00040399445041e01349c883410bc2149415681c5252d377e08e813506d6567c3058ae515c2408437c8ddea7d30fdc9f48131069a50d2a42c0570fa620a41c685310fa221f409b8a6907ee402c8109639291a407a4c2c10b021e05544c25435a69a261616e88b30bce1822072c13714d20fdca1a80e5130a56f4a865435a97e02b4363959f2a1550c61f584d6879f04dc9a683f72bb2182c26883cf02f602b2a0ec3ff205d4cd6298941ca60b015c3e98829071a1f4443e87cf10ce4a1cb2c82cd112a5a72944c5dd2b9d496e05c921786824c1288ccfc500c201a488c8ecaa31701a476551338896222644480dca233446402b4fd388025a747e98062a233021c03492011ba23734b5850bf97f21e045e750b186ea090a030c21900c140ce2cb85c684df044c1374fc580d240727cdc07b025202a273ac06924613996aec95e49c0358e48c14d5d842a44ca44ad54711293566034917e9a374d3492d85310a160e349cd969c99931f74943885d10f60e2c259969c9087156c54740eb9f360e32071d51300aa01b43e881971b810186034837700c245dc071918b1d223f9c6ac8d5d080233240c78dc10fa2217402a838d022614c4aec884303b203ac5be95452191210e42196e09993085488b40e380c233247f18e8d03e245dc071855b2d825a44a4884011086346c08980550f9e4a1c9d18dfd844a35560b982429a3700bc2ad81b9031a00ac01195d927ae06dc04c9695031e45dc68d96e110ca5214200837710b620a442e928710fe37049d1969d217e35526b1c4ab1071210e06b8179108659ea68dcc4507ee4cd453484530872542c2e785c707524b12071c401005e07c4b4a818f00d2358c6b08e931abe37043e8885d00aa0e3408985312dc206e49eb80d701c6062cb3d9431044a0d9c1214cc980c245dc0b18cc91a3634d610a8e749a3702642008087006e34d41c680c710b6219494387cd2746018cb2a81c5068202e415680dd0fde20d410a8d1a9a6b02642008d350226015403687d1032e346c6e04d358a62576404c8d31042a00dc2008d1b222a37043e8885d00aa) (ReplayFast.packedGroup 6 0x358624983f70a323582727c6430c9a45826e0c111021604ac16e4dbb833245226dcc7312cd1358639293789abf1c74b814d5d843a3572698c66f25f92b8657092d316c92b8656e810f15c222cc17f8ae89a3758b402b425f843a097a679c13504d60c9a673c45300fa02aa07ec26b01f933265a58c09180a16945a4495587ee4f8a494ce4f1cce0454728488f8fba1f7c943885d0f9621ec1c69451083503f60178d3081f34b3c4e440e581f203f400380e387a2083a047cfc501c6023c0308069111e015c3e987cb10520e3449480e51b82332401b895528a20b3490540e580c2023c0718fc500d2223c494802f00d2346c04380570fa620a41c68cf30f961f3c94292870fae2094b2c843b19ce3afc6dd8db92e26595406b8cb30ad203948754ce780ae1f4c414838d00d2339a68dc08700ae1f4c414838d19e6049c68d8ed51bd2379cb584ce7859a16a40368eca925301a44948cc900ae1f4c414838d19e6480409080570fa620a41c685310fa221f43e788672cb210ec0348401059a5a74af885a90b36142c03684d918da31ac7748eb10822357c738812d093258ec26883db19cd357e02b87d110fa57c40908a6d040a08946b04cf380ae1f4c3e58e9319e645da494c069010e24a46af4d6180ae1f4c414838d0fa221f43e78867059a5a7432685a90b36142c03684d918da31ac7748edd1dd63ac4249945c925301a42cc8387026e24a408d83c515c524a601780570fa620a41c687cb0f9e219c49482cd0b52166cb2a84d918da31ac7388c671d6124a675f90eb006e24a26afcd5f1ac23a4c4e0917699cf126409696e719ce583408781551b6738049eb4ce7a54a22cc11b863898cf04dc6d940e380c2023c6338fc500d2015c07187d30f9620a41c68cc919ce25546e0920b19e700dca2882cc99cf01a402b87d30fa221f43e587cf250e0dac09c8ecb299a4802664d1871cbd319e030808f00d2223e4478c671d7e5b2489f4c67859a015c3e987cb10520e34a4085a92caa3a12447c599070e392c7ec8fd703c24e3c447425f8432097a047cce700c2319c0478fc48b5f06dc9eb93c4811f01a4765808f00aa1f4443e87d30f96544c01b94512cbe573c02a95130fa221f43e987cb006e5144b2f8069210e289c911837726da015403687d30f96544c01b94510b56167c3eb87bb087616641c38a17027216bc1e28b10811f462c664808f29a604848bb408f80d24ef40898121011e20a48ab887f06ea597c677c64d2305023e1bb808f071533266648069240133261b5811300d20ddc20091570716023c6778cf31ce6426c66484b32d3a5aac43f8cb31ceb1f2cb2a408f806e023a739c36b22ae0e2c21d8a17071a14c4200803700d242b432696ef2cbe076443d887f250e1f2c0319517027e035c96d81812096146c0a390a09c0307bc0f4829a9a6b055416a960c9a630e341c585310876522268dd3ff22ed339e7e282cf2b7a038e0349201026a09ac1b580691d96455ca73928a80c3038c0638061211e289c9104c71a31a19148c140e380c2031c6388ce701c647fa0c4c21920c5038e200809900d2423c7648dcb0312038c0908d1b22f9339e063901a98e3031c73a45258e4a550a13fc3fb083106261bb80572cb21f4c0c4966c82c7086482740c782c63adc13f8163018e015c3e98829071a5964030806906ee062483f427fa016058e063852501320184034816319ce4c1413f8c712aae09fc72b4c7180ae1f4443e969d059a1f4c414838d0a62596421d92890a164ccc392872b0df20fdc02b87d710965764a4684d1022634c47768c7118de3acc288878b29f63b7c18896bf059239ca698d2891d2909fe02b87d310520e34b2c8377031209fa673c0c700c2520c063852507ee015c3e98829071a14c43058725291a1f4443e901f2c7240821e7c7250a3e4cca0b1c0570fa620a41c685310fa221f4b2c8525013201840348377269a567ca41969d02c60f3c0c4c69300ae1f4c3e595710f9d058e13f8e590a26398a063c0c72b9e031c030852519ce058cb048a2700d23ae40c48113022a439498190bc818f339c030852502c63ee40634985843234d2063ca270a4a01840639307144e01a470081890242085488a81f10ab65714b60418986ee0622063c52507ee031c4c280552a261f44298887d0c165234392938d2c7231024c2c3f7022604540908e671a6a12644c240c780d20ddc0c4803708020ddc08981211a6214c41c680c710b6022494387b103f24e8a698c52507ee0184305948d0e5634c40f881b7268a51fc13b4d3194d2460c1fb948d1a624dd41c6939b2c713ee667380610a4a058c68d8a2706d63b14700c377006e486408991570716023e049808f2a2e5514b3d4163944e058c80696092b9d058eb438a2702c608647f2416387ee058c02a95130fa214c443e860b291a1c9410c8e011fd1058e1fb8113022a04847dc849902c626160f8855b27ae2612b43ca27202e58261b583f70e624d3409c96c12bfe155c9c1884104f251fe1218c53850e314a673d47f0a4a01846734d1ba69a09bc68d530383e2582290cc40100da01540ec87cf04864a1c49d4ce7a606486483f809920be395c673908b024e58beb588054a4334c0c90c907eac13156cb6081b727ae57649e2521986d602642008e5719ce422cb58921900aa5a7408984b322ae)) (q (ReplayFast.packedGroup 6 0xa0c1298251049e2724a468c4303b233dc68a8051059202545ac4ae7851e0a341418291189214cc62f821907ee015c3e8887d2be2523463741f7991a318c0e3811300aa1f4443e87d5255604d4128824f06d60ca437c930515ce31ac6f68de30c9a597c0fb4c6b80aa1f4443e87d52556289c950851319f1318e0638c8c84df318c1378c8c98c7373c0e3853118c60dd4635855b191a0e3443287d92dfe015a635c531191a0e3443288290fb221fc02b82191ab6460c326965f1955318e0e38531191a0944127838d2a2629e462491571955031e2cc80c6989b34cc4968d36817f127c1288255017d311e0f8855b036d310e0178c4325e657e2621c253049e00bc0dd4c3b825a4a320f3c5e307ee57da0e3c251049e079a01ac0351b9d017eacc958e806b017c1bf828f052200d452b8049275a0fbca3840359b92017c01a81c718b200dc0f08c8d186f08549c84c3180de28e20e3c1c72e1e31f20e3c3f506fe0a3c14881c714ae01249d683ef28f234b20e3cc5904a2093cb878d39038e3484ac895930432044c0f38d18838f1004128824f038e5c3c10c8d1906d64c141938ae71a66044c6a185131741071e01b840104a209549c880572e264d1c0ec87cf0fa2035c321864d038e4a1c43e8d411a86019403185e308220dd4112813f1fa618e4089874d1a6e49dc4968cfb2ba634ca573c251049e5c7a52bc3f514ad071e129824f0ace06ea01ac05f199600d4b878ca6806b31dc1bf825304aa085402b87d30faa1f2c95581f71956071c01a802c838f08541288053038e329201acc3b07ea0a3c148803500924a9c6638a578ab20eec1ca41f784a2093c0fb405f80be32e20fbc36b260a0ca41938cbf0df21c9c0958cd12d4232920f3c36b064d017e02f8c8d03ce31ac01b828f05220a34141803119e200cc69e8401001e08540c280570f9e1f4c3e88a5f250e219c3e5887d045a018c9538e11027e37fc4568da706f25a7c3d8841909c601bc68941e7806200cc33c828d04a2093c1fa81e7044a08b40fb855906d65244acf95d9291a0c9c3ad935719ee057c09581751a2a14145368df883ef0a3c14181f7058f0dac12141e788020944127836b064e044c02a87cf250e4e8c62c405f991a00cc696805f197102fe0ab811080bf085402b87d30f96079c01b805f254e372202fc1e70802085402b87cf250e1f4c3e58031048a017c619965519665c4a02fcd4d00ae1f5c408825b14ae06140f38dcf00be048412d8401006e015c3e7928700c604fc3e987eb10ce1f5c4128033001e02fc1638dd712150b1e33c828d052209546cd928b077610ec04d806f15ce37041f0849f291e0eca05fc7d71096003c12285e3115a5c8c37c96a71b3610043e7928727461f4443e88670fa600dc1bc890b12da1ed4b4e969f0d6602fc3c58a8283cf00c4019800f06fe0a3c1468283048a0a4461b8c6b1876311c6188c3f18920fd410f825b0242015c3eb87cf1022209442592872e4a178c0c2805f033a14c430486f910920c4cb538c43058e0a9c94e8c632e4e14cc4568c4d251e4f7c0e2814b03cd5c9e2d482ccae4b30eca778c6ea60b0944127873102720cba4b1c50d12c5375e4b68d2d260a375ab91c3f50ab21822b90c0332e1d5c46940942eadef0bfc1768b9c9bef19249a34d1384a2095468996f71bed068e0c281a295cf0a3c146828305223294b888ae6ae3f1c9c194571d845a1774b8cc21924b95c5e10c9288ae23524c621570f84a6093c2b381bcaa93094c1279548ae075b24030528b87ea0eec945570187ee543ab7fc21504323462b7ec06919194e1614f82e7270a236ab7bc49f02214a3624c928c856f02ac15b80b09bc308646f056f583e2156cb608325036d5b861fb94fb0e56182ab65c7312d815afe9538f34ad2b07840285649800a5922a32c53128ca133aa19c07b05ae50cab43c21d0df24eaab37c3bb2c1159b6ae5887cacbb523c26b565b8a561642b1dc6a90d01232e29888caac1315849e2513d827e44f2ae2d3992cb212cca895441a88221eaadec5572cdd4af695e96f3259e06e248bc5d3122d55c6110965aaaaf3114a7e49178c7e245aa44c02f03e209aca44554587c2135aa69c567299b0fd446254898162009c4c4548384d600bc01e929b009a076406b9269a4d22622a2ec1f10ac22a3a9ffd3a5285a15841e1484383e2210a9f1c18b13914f1601983f307294ef6af78f7a890f244443e887b10fe217443387cb090e55a29cdc73112894e3e43e887f0fa221743e580550716024c4b7538d90fe24129b6c63f0c863b8a999c21d2cb536e61e194da91f30fdc6dc48c794b2231c47c4973892a25ca991c7250c154c1630e933ea5fb01bca5152db842a4d1a945c559072148662ac934ca30f17740c2882510ce461c105520b84260b2484351878c3a5b1a8b0c1e1100544fea7e89b8a22f14c4a1650eb82365a5a85ec21500ad42b610b821d1e5d42864d38199137d421e0c289f2a0cb088c110910e99eb086410a910e8347096c0d1405f8242096c02f805a99e333d4678829aa09f59749544aa9870a0f5c1f4860f15521832825c2131e813f5e1ff83fd1f213f16307860b0bca15c27dcc115218d3bae32292389d133a2409190649d7f193420b4eb1842a086488b4a738cd629ca749d2df10f539ce991811b024e411a4a2c85d1289) (q (ReplayFast.packedGroup 6 0x2bd63e78867250e350c44a48578c260474b5a47178e2e215c1868307174d215e38b8b7306162d6a38bc301060a0bf45b147118f020bb41ae88570e2d1c3e0e292ec86cb1c3c329871086c31e449a5427d86ca09f41b04aeb95d60bbc184830715f92bae57a8aeb061a2e7a57ac2f705ea2bd25cdc30905ee2e6a69bc2e906060bec5cf4c2d96d630a65f28c29185a2f8a665d17f04be085c7964c7d9e8631f43e78e0b199531f66a78d4b00ae37fc3ef887f18fa4a3c482886f044a1f3494d8d3703b242c48c14c7d807a0fec1cf846b12da15dc3ef887f251e4f7c4828419044a04fc30e850b09c646048bd939f18f937fe1fd803d10d60e7c7a18dff222642f4705c46b07f61f3c3e8928710fa318c9ef8419230204fc28584e322f64e7c4004dff8f963d0c94d886b12da353c6a5818f1bfe1f4443e8dc91c07168c4824dff9d1a21ac4b6882907364a6c02b821d22fe37fc8b288fb87ea23ea6ffc38d0b3e0182637c3f318dd2f9639f8be4997f1dc465f4ca587ee3292554c37f155137e632496509be70de4aba4071890601c269ec5531a7937b603d95529bc7126ca9c48e982b623a26ebc69d26f913f615784fc9b9f0334a9e4dc9880e50824c0c1351301369e1bf94c69b3700bcabb4d8787d6557a6bfc7cb105251441c64d7ba17e2ff20b2c4990062116409892c702ca15a26bcc13f2c6d3596021874d082602ce31c8633044a15dc0594d5b86f254da1abc75706ce0d5a6a9c8c32181350e3e787d310ce20a426c859b071935060c287b081d714f4075489d871a227425e4d3d831a34e62c588ca9a6f100432682152c5534ce3929101194934b6403814e9a43106cad2951685970eec1654d1990fa12a4b6a4d158f9620a4a3e96549a274a54b2a4d0f915a003c52b4cfd88764a2a67dc3fb2b9933e631989a3280533de33d866908c533c610e971299d70874ab24cd58762594ca474cd1aa1602a2667d3692d3d332e433969e998f3d3410e91b2998730b46148c2f985a30ba5f2cbe5185230b46614be58eda1dd43b38be4985f1e046174c2d8f0e1dc46164cc38eda1d945f04c2d8efa30b265fc7650ede2f6a65ccb7117161dac5c64cada90e0e22655c0372d5d128e2519432994f4dec9b89664994b1c94a824ca3885a0eca63ec4130c6d24f624f8053070224f263bcc510c1131c6adb961098d70ddc2448c6a98c71f74434887d18c531be22c898a98d720e43e7861298c7551cb2f4c5f82ae58da62cc51d2879313624d849d07d6104c3a695ff0c1a18cc38f956e98934fb427c4c438e4e57fa61fc3f724dd14b60e8852d0b2530ce34e954e8dab0aec34d87a30da92d963328fda95ef046c0908f9e95db2cb4594876f163129e65b28a7915ee2bac1748aec95ef0bec1778af696d72dac6198bd90eea3072619c7730f162f9a5b5c7870f0a1db45ee4b59805e09ac0de4ae79e8a3c2c08c8f1a94db29b4913850d240929b6287851123f5294691791fd0a26487a465c5e50a5d207e8c1864d18e119fe249946b26de216227cc37f07e657da27ac4f909ea0fc233cc3f70e4a57fa272cbf9166e13946064085886a03340424533806e207a129c69d0da9071eaf5896c817f071c01a80bf2666333a0e3c03500d22b9c05f8253006a18fc3248d411b0e2dac70140bf95ce00d403480bf038e094c01a864b0c92350c6c78b6b1c15094e5ac965e838f00d4034824f04aa32b42eb8cd10c96071c655870104a604840938ca32d0232fa129d3b30069071e01a85ef0cf219b4128824f06d6071c09c8733065102fe573803500d2094c12783750a6632b42eb8ca700662dac6638649017e329433f8cab038e044c46581bc8cff0874128824f0592046c5de8b9d05fe4eba05fc03500d232b45738ca716d6331c324821d0bae30ec05f8cbf19865b7443e89c52c7914ce01a80690a6619fc536887d14a22dac67f8c3b017e35e44968d7a94a333ec61d80bf189919fe01a80690a66087420095cb0fba21f4b4e850b2b5a1f5c3e78825250a19fc0319259000200dc4998c5f2cea312233fc67f052204fc0a38c330e9a2944281858508f930ce6bd8d3716d700cc0f895488a6714cc5acc87d14db572c01a4533806a01a4147828d0506094c148824f2dca34e46bf8033043a29b46f1892d1be602fc687811d00b206d43e9853303b239d2536c035043a093c12a9681187659d46758d0f1ab6048402b8a6d0fae1f3c6f98825250a44f442c4ae7806a2b9c3258cb9006a08842f786790cda2d641ba836b26b21cd40b98b6a96b300d411080570fae2094a17822518b21f4c3e591532ca92b9e01a8221059a32e252ec649044229741e5934681f71ff407d49e78592279a0fbd281267d00d601a81f71ae509be112824588024e8a0fbcdcf191a09bc0fb8ae7144e01845ac80570fa620a4a408d2d048a094c12781bd005e30fc61996b119452d66129824f2dfe06f4017821919a92b9e64680c71b9e09bc0fb8c8d04a6093c5738b591ab6354c49383f718763464a468cfd037a359401795f1272e33525accdcf04de323410c8c8d03ee2b9c336828304a6015c3e987cb16b2378c4938d3313920764b2a8cbe96b307dc646806100ae1f4443e95f10fa620a4a408c3b07ee1f2c3e792850fae2094b2c8b5919f63504164811b0bc64ff4a5593470c9a350a5acc43b0cda) (ReplayFast.packedGroup 6 0x21c92c54c9a75a45ec5cf841920be21f446187d10c2643129d6cd4f1a9614344968b9f10f621fc94387cb24b332ac7f14d159a2a3f8a0fbc22d2cfa59440fb4d159e865acc8bc80371a2a4964862812d0932014c63e8401070e4eb40309701194a1664a64888f2302207c889806313765bb409f853103b24f5cb1b5259806e59943e987d110fa597c6bf80609a2b5ad48628d4f1a96270482f96b322f204dc68a87df10fe5a6c655969d22f61f24285849324b134563e588291a2a545cb2a838b071a444c06b81d92d995ad66a78d4b1382417cb59917918fa00dc2008d511a9a04c409f80630fbe34546339112ad67353c6a596b3144e431482f88c322f624b443d887f250e1f2c65556b39a9e352c7f18f430c26289cb584ddf925a219c6ef56afa7be56a43f94ac195e6025456049dd828e5a6c24689dc93bf00cc23689de81f75a6c0a3848d00de03ec3ee563590b620a4b1a887f0a1609fa3fdc7fb1419596e3f6965aad4301f4b5056a788e60ee2b50c02f027609ac22980b0ad1b10cc2d85681ad022cc43bb8b1aad031dc43c48b1eacd70faca92953e987f146461f5651806e34543ef967cac57515cb2a55f9808e16341da54018bae086ca0055eb8c920312aeac5e3139952dea5b951aaba7144cb594cab880232aa949c3f5006250c46f18b2e9b6701fc6d94935848e0ce4949956e8993132449a55cd86a61b94afe92e50e6e079c39a53118f2257f2532c2ab0d1229949889366ab330aec36955778692500aabac537005e1b1aab7c69105fe0982ab6c2b90d3e2724363555f8d3a0b02aa9c325264114de34f8536a56b1a7c15c827881a7034cb35470da56e4ad434c87aa8cbf197c3865551a52a4d2c30750878426421a9bbc38d26ee59f2aa4c40107fe3c12aa2c37518b154f6262845ea5475bf46d6528d83e206da42fc21b030a15042eb92a910be4a8c43182f325194a2610a9288aa7308b410a925c9b5b00d46d655378906143444f53cf8df24f3aa99c5a1148951f601b9459842a42c6a5b92a68387061410a81c29047085c0c2945921621ed43ee882300c603d4b134cc3806e51f25f4cbe519862fa2641c21d1905530ea4987dd0fbe21743e594c3071932366468daca50353bc9409492aa0b00dca63c22d2c05323605f8c8ca987167cb2a548f8bae4ec2a43d2812cf951f6943967c915b22b400783bb28be0f6c2f58393072a10b42a6470f806e10042fb841b2c063484b77887b038a0ab4943870f00c620549a7c341017220d2858c821030a55a400680f72c4d2cbe2b190b095a72c4456985ad161d2c9e5978b1b164e2c62597d34f165e1dfc594534f8f0a4d3a7e2cfc50add51de61289cc8adb15c42b683928ebb0d243ae50ff8dde4a7a5f8cf1d1e9e046478646718ce2118a592cb2517e212dc2598bfc97e32fc425a8bea8dc7426c37190fea87f103c1e04d21880234821f6c3dd07da135aa1ec445208950dea1b811d02323c62a1bcf8b022a4272a19cf112e123ddaa18c3f50731252e4a4894b005950861d596048687187c1a1515387ea50fa5aac5f522a6193a46fc8df16a9505e1ea9544a7db06343404fad9f5a04847f24e6f9cde38a408d8e8ea7670f541ec8504a1fb43f48bd4a6da30645ec2889176840b08641024a5194da29429abc0470822530a599cb330ef21d94596534f8ef62caa593c779164d3ee67fc80611e0d2ffe0c581b895cf2ffc5738e7302463ee2573cbff15cd46f620685d319d53c4e9ab91689e13048c82d4c2587b650c25c5cb8b061a0be45b44b8b97160bd45e44c23a1aa45a408d8f52980f1adc35c87a4980b156c2e74b4f969e45bc8bf4b4f8e061c048de4b3396562cbc3b68b32964f2cbc3c28b1c964b2c2458984b116152b5e5938b2515ae168456c4b258b5a2c92593cadb1652168c59348df91be301c2d38c04969b14c45a78b4c9807086c79f4bff97fe300c784811f1e25300e08b934e97ff04847394b5598062ffc2d08c00969f16ac2d3899c969b267c55385a915212d265a68b55184a2d3c6114b479692167c6024b45968e2d142d18bfe968b2d145a3c59b0b522d1a63ecfe322e231f474653af908a31829d6cf431ab245929cfc1232b254e5e48295952d3d39d608e8e74a6f7177453f537183c242fa6ffc043286e190c6ff536f8c2e5b1a9abc0611e8d02ce021840701654cfe36892b10d321822982c40110b620a4943886710fe4bb69ef969f09c61062971d2870f9632cc02752a1843a5642234c46906c5027e04f92e28d0f1a1c2d386c2a52b1bb43ac528d8bae5baa61fc3f709261c9461f84d50876044c4bb528386ee4b7a937c46d2d1a1a0435581bc8f7b092c12687bca4b3023c1fb897aa45f0f6caea4c218d16558caa888ec96a74a041044b518cf619a422f4b4f8b462d425a6cb4d18422d3c2ce8b52984316ac2d28c20969b16b42d085a7169916ee2dd935a8ca3186c328515793ca00b41d780d308fd19463a1865122a72364484513da3060b2488450bf828e2df2858c37f2ada54ca7edc45508ba53ea7e9d56d2bb139d61fd861315eb25dca8994170fa22bd443e827e9c2351dc26c4e0b8062295a6ffd5952cbd33eea7a92832d352e7e0918ba096e700f467d44f991ba13e25b1d63516b70fac1684abf8d464b72490cabf0126248255fcabf012a2bba57ec5831195)))) (q (q (ReplayFast.packedGroup 6 0xc6c4908b088ca745ec8648fe71e8e3a4467d90628c5b004c26584c30e62548227ac5ef09e918ae2ad963e8b2b01847f944918ee61e145c743c797122e343b78b8086c31c942ad86050c0e4cfa100cc8d06c21b9435c81b3005e06c400b80110aa6159c2ad86050c0e1a8429885b10b2a124431584810b2612842178201280655dc1a981b10485080637c87270e4a1e5409e88cf14f245ec100905b21823cfc7458cfb1fbd080657383772a263d1478d8f0b078e22743fd85db28de111410084e316fd18ae97783c089231b9435c802f002618ac9a595e90ec2526c39387250f2a529ca2f813d15ce29e456b916909223d1a2cac6b921fe50fc1f844918e4a1c9c37286b9005e004caf4949b294e2b9ca8943618ace17bc27a860709221b9435c81b30362154c2ad86050d420d842d844918dca154c2b386050c0e1a842f784910eae1d342ca84f5806a4a8c6b644918c0a181c0d885530ab61a8427a862b1992124497283490ca518ae3c89337050a4b9227ac6b9002e0044339863b21fe0fc2248c7510f2a1c9439386050c0e005c00884f50dca00bc2b3855b0a621244add81b3005e004c53c813d093e055c6e04491a2d246147a3898720c50d8637286b9005e004c0c7849106c24d2caf4876129361d8c39387250f2a529ca2f813d15ce33244174491805e005c008818f0e8a1d8c39387250e9e1e543c8862b0c5a22cc1f884a1027a2b9c5888a7915de2b4c248462b831e3324121862b094204f44678ae7105f2c4453c849115dd1d1637285950eba194e1a98242886700440078411076610cca874595abfa005c00886b90eb643fcafa45938d7a1ba4b4642638eea0a7c1ae8853109e20bc48182630ca61d12295c5930b2a14ac3ab84130c712d1e5a38c00a8bf0a4c3a7859090f30eeca2f486d86ee21e2202c40510d95c3e37286990f221cd299ec4cd28e919763bf970e8cb3065c2fd868d0b5613b447988ed116a22942a2865d0cb11a1e1558687267a5bfa986c29f24c64c34b7f473b8dd61cea96ec6a725b90ce605c833910694d7e375935f02624c8298ac2a301221a441859314ae1f12c41b257098f020d72b7fc33706b95bf62d6819509210d8e1558363267a1a1ab7cc9d70c1550ceb388058a08f54ac1dc4f25a08e0c6c7925045a8660c6c82256cd8d665b32b71c09321155b360e5934ea6a71a2c9a956b58c66074c31c56b387ea159c30656a197a2302c1768bc2ac6b087c02b560987ea0e4aadcc52d0b260e1401646558bc618ca2a4c7130c11151e2a386550a912b761798adcab631c9c13596e2a7db50b4b50846ca1f7125cb0a84d69f3310ec1358ddd16b1346e38d872d020e159c22a93ed16b1342e2008d1a9a0f305460b877d17ad0c6e18d81151cd9246628f891894d329a46524c59a562244cb514c1f86de3162534d5bd14d10c6e18d811521c525ce35e86bb07611bbe4b98f988637530c09082df06360fcc08a81130dde43d460f8d0721ee08741668fc09a0f0fcc87a8c1f157243cc1fe841b10f64a1c39895ff21f2524c7e04c1f8c92193487b8d3321f51bbe18d81150226307c377851f2c6a43ea60fc1150636044c60f83bb21ba00f41bc890528e621f443f81d90fa21f2cb59804d2172022401985612b611bbe6838d0b07e656e487b864b0c7e43ec87c872906da1eac26a86ef0e9e0b8cb4255b98e6256e4adb9722983f582485c96b30fa221f4b5a836b243243dc1108c1f1f815ad6285851b08320ff487956358c9658d2b59d5f32c6b486487b55e387e6125424b854d0722115c1f083eb281e160c297801d07690c6e08a808702260c6a60fc0570f9e4a1c20080372e263076b7c806286370c6c868806921ed0c6e1b5873127060c6cb424bdd983a307c3be8bdc863727349a685e710820c6aa64d40f08a22374b0854c3822a048c8785045a116047482252dd871e4b72a3bc09704c54eb6302860707e149663989476a18b35fc307505faa424b62702c7130e3e24926bfc71b0e5a24926a8c6a504ed2276307860d0df214c444e491b8a7a565a32fd349114a197c22342d389260b4a25cc86110524aac43f891b0971353e44d883d2bc612f26a6c48311f933ae01e804f0b4625b2440c50d090622025adc41310b62d6cb1a47e38ba610046754627a9261f8c2ae87df006e1774116840d298635fc3134d1598fa45da277c4ef044a1cfc31c4cab893201eca904c7d9d1a0b7e7a18c7d20be45f416f8d1519561f4443e965f1fc532ae82f917d05be345465583f90822106c8c08fe31a97381443d4cab85be417c8be8d1519563f8a68ac64d0c92190c8c1917f0cf24602655c0370802417c8be82df1a2a45946a88d4f1a963534062965f2dde444c43d887f03b24a1c3e58cab00c6599409f90c52c6e5834029849927ae020cb0886f308d9417e63e8d1522ca0b7cb37911320be45fc687918125023f8a82fcd1522ca0b7cb3791131aa23534af987cf250e3f8c200803700ca089482f94932301417e45693ba85bf0b7c2008fe285bf45e4a64850b0a26460c9d690c50c261f3c3e99259250a1f2c82f813d05be04fcb5953ada75a45eca64850b0a26460cb5a8d4f1a96230c21f905f23023f8cb1295f125022242b5ac87d10fe1f443e580550c26044c86281572d670dd40c080d72a2e3f8a92cc7d30f961f3c9438d4f1a96) (q (ReplayFast.packedGroup 6 0x28da490c3e706fe00a408989212a42459c08e90c092430f9c1bf80290226049c08d952121a522761fd9325083520be94388672a8d200e2d085a3133d0c2e1f38029128e0c2c82f8a368ea32a344cc85ad15211d167c0874506fe0e04646808f00c216641e087511b5226d410c870d23051d46401837f07021d443a280610b320f0404780432bda22742cc882f155122761bf83810ea21d14030859907820fa41c283df13264d6c11e8a47149618dc2cd962b1dd9200e1bf83810ea21d14030859907820fa41ef91db1d865b248a1882f2caa200c3e382d1243920be2cc802b002e076468181b9262e14c4527838d0b4a370a3fdc06d1c22167ca894007800e06723cfc40715ea01523a8c74507ae0dfc1c08069191a393480a8fb92012334c81c95ef2b221d4481d474587020dfc8ce91ab07d20f7c7ac8ff90e8a44ac3cf91d32ae2088402b91d505a21f3a3cfc37f1b260e048ce8d8f07d20f7c38691832c6a1f3c3e882d118c647523a2c37f23560e048ce8ea71eb2364c6c783e907ae1d148e99479239e0f044da95ef23aa1d46aff8d7f18811d161bf91ab1eb23a9c1c0919d0e8a4a848e74745831e0dfc1c0919d1d4e3d647fc8d911b1a1664ae58dc88e1b0fa41eb90c48ce70e041bf83bc8ca7384c6af463b87ea2cba08ccf211e1e04647b6462d80a61264b80462b950227c41798a0a8c0b118421c45938256055cb0c44f584aa54a2279c4cf014e1352264c02f04d604d493444c18ab63dea25cc7552b09095612a80830b61054e0a99422893711ec49e847c88d3120c28796c2882f0ff420b443387fa3afa147d0890a1e420a131d09d0a22425a0c4d4c326c641b20aec62b0362005c008800f0aa6156c30286070312098c0ae851d08660a0c1479337199218ec98783f109e60eca219c1b10312098c0ae851d0ab61814303849b08d105760d8826306c206240ae802f0026159c21987270e261e7427a85b1094205d456944a182262b9c250952088d34cfc664443382ba14840c4442bad6a4c3c31942638312142c0ae802f0ace156c37c8531085610cc13191bb247a0e341fe967e8867057401780130ace156c29884688857062401785670ab61be429884331ee2142c84291a502461114260842a886705742ad92208313057401785670ab614c40c4843309233dc49049085130e4692219c18902ba00bc00985670ab614c421984699ef611a48d889872a2604749a88967209111a68dd8f852132544c08994f7298510ce37c826323763e1484c923d07fa0e34a898829024221fc8c284190e4e1444923426384c63c5c7a98f8d088a10ac28684b884c710cc8e1826320e110ce4c3838d1526427a1d6ced31c5a3a844c38e5c86c31aec35b8cc8864333ac4824263824654da100c79f2b3106260ae81b3005e159c2ad86050c0e11840c4933f06421c9c100917704c60a7692f919e84c72dd45d482fb17990806302855b0c0e062499f87270ec61a8436b829d04020c84386802f0ace057423081b3002e1be42988361071a219441487d910fe098c84586070c0a005c01781b30402159c0ae846103120c84350855b0dae0a7499f87630df21c3439383610a620e3443287d9105221fc13186b7075a248408980551eed0eb60ae8567005e11840d88b4317da168c1d6426384c611145f68beb17e62f34321850d067611a2131c49116ea2ea45f68beb17e62f34286833b05f6098a1b0d1ad20d6118474d8f4d02464e7ca9b9191235e24f409e8672831300bc2b3815d08c206c466485770d760d840c4843320d613248d6449b8d76005c00885530ab61814303863b07e2585424d85b0899317bc01a80170022003c2a985670ab6181430386f91d363d34091939f2a6e46448d7863b07e2164c1d9443382ba00bc00b86050c0e14c41c6886510521f6443f84332116124678886132be250f44969093253a4232219c445075b14c41c6882910fe21943ec885b10ce17bc01a815d0c0a181c7bb8ec52be225b402a9699244a477408994c322f210cc20893e10b610d86230919f23f641fc222818996862fb42d68bee82bb154c0d8862b06c21244664855b0022181400b86070d761a842988567031213d4a0783f10c760fe438c87250e6200bc00983ad08764cf4569815d0c5a0e2442d92870ca613248bb811b02423ea472a9043006e35e403144c98992460c09090948ca745ec090908c8c5b18b432984c922f604848374653a2ee0484834462da306048483b415d8e321cc439281b10c560d842488cc90d76154c35085670c0e156c0c484f5281e0044302801707e218ec1d6933d02ba3d2c7a88f590993144414cc64d17f105760d8862b06c2124466486bb03121c6439880170022004c2a985670ab6181430386a10a6213d4a0783f109a218ec21d838910b6219c26492ef29320a6414982dd2a4205747918f791dfa2cd47a144c98aee3dac713896d1eb912462b3855b236201847bd43c7878e12445c3876d170511fe0308e2c83131c942ad86050c0e4cfc2ad855303621c9431580170022181426481890c5a1314261871919920eb635d80130aa6159c2ad83ad087213d42d843ad875a587423f462d8c764ac466441898a361314265862b0e6206cc017855b0c5a4b643298a7902d205f40c48f031f1a2cd479441898ce6397467690851f6233a40c489c08ce7) (ReplayFast.packedGroup 6 0x6ec15f825314c2258449780af171d25860f892b692bb07c498b49538d3615ca49fc93f139e05ac4a7493f82d61d1449f8775138e253e1bf8cc6927f24540b58739064a00ac00b8699129e06f439986e506fe27544fe893f1532066e2fb819a929f0e141bf856b0ae61704681493f8d3205ac39986e5155d2456188816b0e8a251c6008cd912c224543c1877712ca25a434c86e50e65245666c8961122a542c49f491592a633644b08c01062205ac00b802904ae257448a80a9129e259439c869919d31ccc3758326929f095c66c896118020c444a3816b0e8a0e141bf83830df21dac5a78969065646cc97a86ff0d3a41b404a894e92bb33644b08311128e1d144ff89650f02257266cc311128e33643a24c018622251c3a28c0112c233663c3895c98030c444a387451802254c3c5895c98030c444a38b8713fe2454262894f0052005c055837f2a1624fc5c7c09520d52e1e3a283e707ae0dfc00b83830052259426b877d12c2557ca85869d165d0c460bf831095eb2a9c557876515550c460b98af506d605ac3a283e706fe005c014816702f2513c0549507049e4c6c1888a7712ba28444bf80ed21ae340486089250e022aac372950b155e1dbc553431187d20dac57a8017005205e40549507049e2e1c0b5874506fe00ac1ef8c010d72249412086e5047e0c445c7956d0b6a18da600d50b06d605ac600874495eb0dac0b583e707ae0dfc1c18af50e721344601c6a308c930061bf8b7f078d2bd63a2831106d614dc0b3817915ea00a41f3816702161d141f383d706fe135459a89650efe254a5f9ccd91abd2fc60bf84d482fb1d1400b8029015202c40be955f06212fbe0f88d02979b0d1cb744ba9847e18e25c7cb8f0c9618f48d44b8fa34e19148e8419b8336449a4dfc5f5137d13ee27d92f0970f0dac0b5874506fe2e1c5c786470c9646925c7d1cb0c9a469a5c3c37f138e2dfe8b5821d18052dd61bf91b2969b2a342fd8aaa8ea32d343a84b43870a0dfc01580170ade15ac13681b4966b06245f84b2f8152119257acaab13f224ac4ae897f01724c52554c6a308cd27d607690c0832b42840ca819713e92a8e50f85bf06252a26597831294571a8ca9e4a15857e4a624f1c385070228ac9ad898e933313dc23c4803953e169c544470d82fe0c422d2c8030b4a2a9a2cfc59b0b3e2672315c6b90af71b9449242f3853e55ba0b5cc8d07d20f5c30683e907ae1d140b5862b0c1e2aa4179857b070616c4386899885e70e041c2858f06fe35ac6c082f31b1526660b58aa9133200ac00b9317133f275c0da499987d20f5c3a2816b0c56183c3758381070a163c2bd837f166a26645848aa3133e2adc50c87850b422a148b482f502ee25a24cfc76d133e285411d81fb13c52a8e54f876d1545267e1bf876d0c36267c2d191cc93331d1459a83e907ae183c3758aa7155e28443b88a2f03f608fc4f045a58b4a2672490d1cd045a3fca3bdca4f0b5a264a315c38102d615ec64683df07d2595c315877b0e1a10aa3bdc3d707d21832386c3e907ae0e1401283df280a1b9499c457b82d61d141f4837f07be1c346c0857b2cae362a2bdc37f070235ac35d82f38af6190454d416b8e8a0fa41eb947902d60bcc386cc8d0e190bce1bf86b70d72347c59a837f042a321a0b5c74507d20f9c1bf83df05e61adc35c8d6f2cae362c3228aaf154e1d043b787711afa29dc517816b27810bce1bf8c8d07d20f5ca3c874505e6447c8bb860d0ef6183a179c2f30e8a32341f483d728f20e0c306860f26aa1bac4908999138e284417482ef145e11044fc499987d20f5c30783830c1a4d5437283df0c8a266431c86550b6a08fc584499987d20f5c307860d28f20dfc894877b84261dec2df89b492430dfc79f42f386fe32341f483d728f21d141c183df05e645dc306860f26aa248437289c70ef619142da863322d90bce1bf8c8d07d20f5ca3c874505e6447c4cc860e934f015c3e88dc893330fa41eb947906fe0e0488e83fb070a00941ef94052246144c9cc892186fe33d23bdc3e907ae0e0c3068b350dca4d52315c3e907ae183a189caf515562a9c3be8a2e86231dec53e8a810ef229da179c3e907ae51e43a283110c12155c18989210c5626642df86c7140a294c17989ec9333087c3bd89a70e062aac4cc8a80934f0dfc1c091a123260fec9cc462b934e04dc13d8175168616fc315877b8ef62aac3c28ab28ef71dfc3bd8aa696872904529877f1495269e1bf802b002e007c0148381077e252a490c21f07ce0f5c1bf80290702044c093811b021e434c86790cd09aa0fec18ac50b27310c4e3a292a506fe0e041df8a5514a61d9c5254311843e0dfc1ef83d7191a0e141f48025280a248402d87d71096209437c947907ce00a418882c50dd64a9445982e10626421c1a595210252096cac290748623087c1bf892100b61f5c4258b4306222dfc4a143118df20dfc18a89a716ea0c445bfc2c921a12dd617389aa862b1be43a282572aa6110436383150dca2c245578771154d2d0e1f380292a42057c08849f193e21ddc4fe4b3593aa271c3b689ca96132c243ba8787156d2aee59a87750f022aea59acaaf0ed62aaa597c5bf14952c2651d876d14652bd657a8a370ef228ca57ac7870f022aca577c78714f926664cc87790f0225840bb8a329333259455981770f0e))) (q (ReplayFast.packedGroup 6 0xbf417589eb146e03b4051811302d61d141c2837f0706111c5a7832b25ea1a7451084b7053d0bf607680a3022605ac1f383d70d321b94315873305065432175c0ed0146044c0b583e707ae0dfc17e955f09ae0c140518113002e04cc01480ed05fa557c05883d707ce135c1bf89fb14c2025c83684b3150213ec17542fd85fa028c08980ed0266005c01480a9088e05ac1bf8305860a46ca223c3e707ae0dfc1c184d70d3a1192182c0a3060a04cc089831106fe0cc48b742fd8146044c0998017005202a418883d706fe24bc4fd809105fa416c19592f112ce4e74175430b86162aac3c58a8086171e043c18a768267542c076c447026615cc5c7830b01da093c352862a82670c443a28313062228cc2b9857b191a18ac35086a5145204cc2d5859d13c50c2e2b980a302260dfc00b8029061602c43518d730c5515ce1888745161228bc3a28311161215cc3a2831116122a9a2bdc745062215ec18944fb87ce00a408784fb021515ee2cc8447061604ca2b9c771155d0c2e0b583110e8a0dfc1858cc70ee226c2185c24f0d4a18ac1bf8cc713a904ce051811306221d1400b8029061602c43518573098a04cc1bf8a250ede35cc6bb857b147515ce0518113002e00a4058856f8d460dfc1c1845e8617028c188816b06fe0e0c07689eb054a1a2c185873905ca284c476930b28ee2aa4510430b8e8a0c440518c8d02260dfc2b98a3b0ede28942628a21012e15bc82d82f1061628022b9c6e50d72044c1f383d7070a0dfc1c180291abe24943518a2109a2025c93a905b02160bc44678a0081db1d141bf83830ee21e1c60180a302d603b439c863d0ae6028c08983e700520bac087896725e118f6051837f166a05ac1bf90730e72028c08983e70052043c16a8f0d12ce0874afe89d485d70dfc59a40ed8146044c1f383d706fe1344076863d20b60bf417589fd13d2146c978463d82260f9c1bf80290ae649d408588cf0b8617ec4f48097140d17ee17589f48b8725c404b897881db0f9c1eb811309a20e141bf838300521cbc2b785730d7249d497a8d5f021633fc4bf80ed142115ce531809713f915be1c2837f070633745f9444782d60dfc2e1429f812e41b2099c7890f0e29da051c133014617ec48a83110e8a0a7c18987870f12132c53b429f8266028c2fd89150e8a0a7c265857314f90a7e0998b8e832b0c4c3a24133832a028c2fd891502d61d1409984cb2e1e09b62b7878b0eea2a12099c26d0266028c188816b0e8a0e141bf802b002e542c0dd89610d361e0431e426daa161d1405181d9053e2aec4eb8133031e17ec252891512c21e043c1826c832b028c3a281950d2a111c55d469581461d140ca813312c21e04188816b070a0dfc015801703721a6c31eca890ad5111e4eb80a30e8a24540ca81332a1625843c18781031e17ec252826d93f229dc546869505e6131c3be883314b6299c4468421088d04ee0158017133e06f2099c5fb122a04cc13686c702764ad2136c133014617ec48a831102d61d14189874509960c94352933104d9170e66389ca82670c443a28133062604cc05185fb122a1d14265857315de29da2b9c78b0f122a9a136c26d150a1dc453e426d8f121ddc55b413384da04cc14fc9150bf6132c0518745142a0a7a2b7caaf0eee29da14fc99d0f1626520cac6b70bf60e141c18d5f05064a62099c26d122a17ec26581330a62028c0b5874506fe0a7c0ca8d1c853f1a6435b838506fe0e0c6af89252e1e1bac4f88199221e0b9c5058777143109b6099826d13f6294c14f92c113410a7e051829f02d61d141bf8199224e15bc8a485b915562a8431e92ea8adf1d143238aaa84db04cc05185fb122a1d14136868d0f061e042528abb13f229dc3be8199098e299c1798a5b084220cc446844684db028c3a2878112b904ce05185fb122a0c440b5874504da0c4c4a9813284db0e141bf84cb04da570c5388789152109b64a98a710f162a32099ca950f022a32051c31102d61d141c2837f014604cc2b9856f0d422a8a099c3111452028c2fd8915062205ac3a2837f145e04cc51b83130bea449c4c783110b864b0a099c38506fe0e0c2658a250ee61e1451d8a330d725c3c6af8d83190626c2051c9150056005c099826d01460c940de426d84da028e18881330e8a0c4c051950b127d028e0158017014509b62fd8915062205ac3a284cb144a28bc3b9878514765c3c51941338bf62454188816b0e8a04cc13684cb0d421cd451286e50ecb28ec3b98a2e84db0c440b58745146e0dfc8d9870122c904ce48a85fb02660c440b58745070a0dfc4cc876504da2a8c2b54765946e1d140158017065206d44eb8a330eca49c451d4999870a0dfcb49832517dd17ee2fd894f862205ac4a789b0931f263c0cb89b08b87170c50f493f8e8a00ac00b8aa3143e170c0dd45fb8bf624fa4aec99d2582292a3bec383070226622fdc7450f0205ac4ae877d12a6271c54685fb16e91df63a2877d02d60dfc4e591b30dfe085c891495d86fe1d140b58b4f0f021be4188802b002e25740dc8a891685257601580171532275c4ae81bc95331d1437c8a98927f24fc0b5874506fe331c4e58787138d2e3e3a28a9986220c4a4b4c8b90c7a239a4b2c69d08bd254e1c2837f12a525860b5838506fe258434d856b0b7e294a4b0c37f0056005c014950b13f6) (q (ReplayFast.packedGroup 6 0x724328960723f209fc483890910fa206446c885d03ca4aa432744ed855e293c19a8a53012a1e8c50f879714aa0cec36e899314960a9c3b184ed2e12213c4818ab10e86276c30d832b148d13b619a8a53055e293c04a87a3143e0c0c4da4335855e293c525879d0e8a0a0c52a87750b3d0abe4c98a4b0d7e0abc2e78a43066a294c27687450f0e167e0bf8a1e8a9327b40dd8dba89db292c3b1879309da29542b988eb0a92291a19aca43149616b41f483d70df202543bc85f50c120cd43cd8a1f0cb226d219aca4b14aa15cc0128a470c36495a157c2af14961d1404a876d14a6295435092a30c550abe5258993055e287c3d0879b14a6295427e88eb12062ac411f89da855f1d8c4c982af149616b41c2838325460cd452986a10f26295419d84c711ea1f0c1ae859f1c0a1a0438a82e50d421cec4da82e91409167e52583e907be1aecb2b85cd1c0e186c523458f85f626d2263c6c30d12163c51e433586b21d8c35f8a4b0df213f424587a711ea1f0c19a8a050de2123c4f682ff2dfa26d223ec599070a0e0433686a108fa131a141c6990c560a0cb82459d849e1a94340427d8dca1a64a4a40b5a2ee09f48bf884f0c7e02d22c7c37f070628aa2c4c2ef22f515ee97388e0898f0e141c184c70ea21aec2b986a125f515ce1c28381004a163a2a7d37504263cea254c4a91071152645c861b11cd13ee43396c6898f16944cd8a9b0b5a2a7a012c3e9002e009400f83df00520e04b5a95b90c6511f69ad847c891f0e141c1824f2c75122e35b86b90f4d11862308aa708fb118454d859d15191186401859b0b422a42227c5c1089d03461f3838307be0e0423c847d01a21412227c3e907ae0e141bf869b0c1e15aa223c447139e26fc4e34447969a17e42fb8a9486731b2c3404335854e0cd417697088657166404a8763070a0e045ab85b50c2a290c5aa874286270cd4176835c85230facaef426185220982188c5e70a910c2e09c891885a71464169430586062e6a17ec775185d0bde18d8e7285e7153ca6b42eb8ac2113a023c0470b11080634c820085831044afc40958df2025215dc2e515c10a862038d64853f1044580428987b23132130c289091d094e1bb89a4848f0f6c6c3419987ee34ca0cac5190cfd05f61fb943482c330ec633413b8812122a051c3792a69025e1c283810b75025604b80950e8a028c512877f145d028e0ba8095012e06540518a2107ce0f5c4a384d7096e05ec4a38a21002e00a448f80ab2dc502560bf809482670dfc1c1869d08cd025604a81952a1604ea04ac3e907ae183c1b58195057602541f380290d8e0664952813302de0584088825307ce0f5c00b8029048d04ce1b5809507d20f5c30781950d8e066495283e709aa05f40994247815e133c09e419993aa27f41848cca82670f9c014810f0266332c5738938832b1d143868194826704cc49c82f9135504ce18682f71285025604a87450e7e04cc57a416b86fe0e0c47241338eda1d9c55940958e8a00ac00b813302d6028c0cc950b048e27ec34b86d90daa166404a8a52848f1d140b580a303321a3c3b381330056005c36c86d50b32292c04ad2c10b7206ec04a419994c21d9c52d40958e7e0f7c1f486330e8a025454a8aab13f6268455081990c36453204ac6b10ece1b744fc8a8d133a2a6c12382a10332148c04a970714ce10843e2882b115e09843808544812b27e421d8017005202bc495809520a905ae0b587670ed229da0b5caab0ee62a02099c0970e8a28dc3b38a2e812f0d643a28313012e04cc52985bf0ce504ce04b8745152a0c2c55580a314c21a4c5298673258216642dc89a12a162a8415381c913f6148c0cc81e5102e25a440a40a386fe005c1c180292abe1a7412980a305722cba04bc745061605ac04b8133053e0b043a28781070a0e0455d8a5b151a1df4613868f1496299c54d92c10d6a10842cf8523133a542c4fc824703320bcc41588310f8a22d437d854485831d143c08359070a0e0c1c089d70d364c641608abb14b626744958a9b0efa4bd434782a70d6607245338a11017a092419a82ed106a20ac9b389f915124c5a0b5c1330e8a05ac1758abb0e8a1e04b478a4b07be19cc2dc890c85d70c2c3a2416b8e8a05ac185429f86fe0e0c34e80a3170e117a0b5c1330e8a1e041c28383157627844bf877d066e299c35a80c102d62a344eb869b133a0b0497a82a7038a24ac508824905da09b619c92f882d71d143c08a4b25822674a8582a7038a27e40cc893481470dfc1c184c712c9025e3a28359012e0c4c08980170052028caaf950b0161028e08980170052334204bc74506b20c4c04b8113088e028c3a2878102d612dc52d416b8226111c8454097812e542c099c74506b20c4a04bc1130e8a0d6404b84470625025e3a287810146296c04b89f881470dfc23040918e8a0a7c0488abb129d024614f83110e8a0244051826d0ec903b6076831b1e7e045c78e40eda0b640fc08d8f0c81470a7c188874504da2892048c16b01da1a6417581330d6e028c089831107ce0f5c1c2837f070627fc26281692a1a0a0c4928d5f0dd641ac089802907ce042c1bf8abd0b8617ec4f48091123905ae07686990266028c089831102d633a439c42eb826603b40518113002e00a4175429f826603b40518113002e00a414f82eb8162557c054429f8622) (ReplayFast.packedGroup 6 0x53945a842af8d4e4fea141d43b10f5094600b955903ce4bc20e8c2b5035e31820cdc7870d0d065e00b81d103aa00b20b5ccc925665932068d64d261e3322053c31b00b5025e71681231cb9025670184d88123190c8e5402b86de1eba014c96d2726015a00fc23d0c6d005e18880950562005c0148c8d124a290451e801f07ce0f5c1bf802a8053025451e8029149e1a2452580a7002e0ac400f80910ec60fa41c2837f07060f7c1c08d7323221b0449288eb11ea1b6c48187c3012e034450292f514aa0d0c4ed8283236a02cc7f740d194a6007c048876307d20f9c16286f70f36287c1558312812f005c158801f06fe35cc4928091070a0e0c39186eb0f424594502859f143d00a600b82b1012a28f400f83e707ae0dfc0148a41191a2494015c02b0dca294c26784b1235900ae520801f01220dfc52a80d1147e0abc27091ae8053292c00f80910ec61e8c3cb879d143e2954529833b00524b544c9802b148e186c2d196071212111c16d402b8b6a15ca014c01f01221e74529879714aa1b743d18a1f0676292c1f483d706fe0f7c3048a430bea00a48e5802b0656276c31c861f23a100ae52a8a4b003e0fa41bf83df148e18cc30d91d08053292c2cc802a802f19b43338017066a1a6c014402b8b3615cc5234017949e005c15289ed0d4a1aa401440179496029c52786670d060ac404a8a3d003e02443b1837f0d8a23b48d8801720d600ac5298029091e155c2af89ed2366448412d865f0dfa025a014ca531496007c1f483d706fe182452185f52365005e00f80910ec6293c34186c506fe292c05391b111da4d2447988b5012a28f400b838300520e04043844d0cc210840b58a3f14a611e4b5496b9015e290435484f704a2173a0b5c0a70d06007c3508a430a8617dc4da40a7949e13b43bd402b8cce19b400f809106fe00ac00b86a11c0a029c52189ed136a06f40cd4097803e02443b184471841025604a86a70d3a0d7204ac0950562007c04883e906fe025ca55844f2365025e04a83850706025c97a8a05003e02441588c8d124a1c54529837f08ca021c3b183e707ae05ac3cc8797143e13cc4f686912709025e1588c8d124a11842b98599012e16d40b54097812a007c048871514a61b6c15884a50ec60d74521844f012e1a344c9870911fe21340cb854688c329541f483df148e18cc525861b003e024404a82b1191a249438a8a5307d20f5c1bf84470c1e47420b5c2b1012a3234492846102d50ac6525801f07d20dfc1ef86bb0d72595c5238a550c36362a0b5ca4f1496129400f80910ec61b6c38a8a530d0a1c2447f88ef09fa264c27686c32ac60ac44f6816b124511863538095003e02441bf8c8d08c21c546bb892488c3292c52984478bf226d21aec095003e0dfc223846106ba36042274461888e02542e286bb089f007c0488a43149617d452986a30e2a32344924447812a007c04883e929562dd204ac01f07d20f5c1bf856f012a182422391b286cb0fec13f959507410d7e496928310f50d761c2838108c24d6c3a8401f8622007a19ac6b70d322492188c37f07020efa176c8870f1d0abe1f383df0e9613fa153c55b062104ce2ee8c6a816b08ec31c40a7870a0e0c2ce409586fe0e0caad402586be498a00fc0251482025450f8a4b0f161d1400f87ab0f5a1a6452a833b0a2e0e141c192a31c0a1c8c34086db0dd628142cf80b4803f02540128a41143e292c3c587450a2e0fa41eb83850056005c1c1801f00520abc52987af25460cd42f78609089e1a6c4c992f50d020a9c50286db05da0c4c42888a50e1619741b28691147a129425a89ed0266029c4a54335812a00945208a1f14961e2c3a282af0f5e294c1c2837f07060cd4227869b0ad6254c4c992f50b3216d40c782a7140a291c18981c92e36214a19ac2af012a00945208a1f14961e2c3a287af14a60e14015801707060e0452185f50d1a0cd44c982a70b520d745238c2713b60cdc3888a0525ea1a7c365854886bb290c52589930b52148c0e48817032f065c4da4335855e294c52585f5012a00945208a1f0f161d143d78097148e166c11e89db0d5e187445c88d50c9d0abe9518095143e00945208a4b0f161d143c88a4f0a2e0e141c1862b0e461a9423e89ed055e558c47a87c311b50a0e1c283810c2a186c5ab8a46812b025411f89db136a0c640fd8a04812b294c141823f13b602541b689b503f60abe9528a04850700941f383df01a213fc51f8283148e295452084e107d20f7c52586330c3648b2141ca551482034451f84e107ce0f7c27f8a5307d20f5c1418a4b0ae616d452186090bea48aa141ca530f4a0252012c0250506293c19a825105560ac450f8179124509461578a4f149629543b6874509da0e141c183590f4e131c47a87c306ba0b942cf8a0504a21bac2c789ed0d4a1a0414b88b28b3f0ba44da435d86761db41ae4335949600941418a4f09da0cd43b187930f36294c50f868505561b0c47a87c3047a26d44ed83032dfd13b61c283810b3216849ad8a46866b1d143c382af8482287a141c2af14aa1e5c04a828314a50abe01282bf055e294c3ce9298855f0f7c1f48025012e1cfc3198a4b148e186c1eb86f9089e290c30485f5246d0096525850b0702264c1578a4f066a294c04a87630f461e5c50f8a55054e1b7419d84ed0ae60094523861b0b46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f7c27187d118c648cc3429228908b152480d483fa06e191481a48338c9648d23ccc215022915262a4821507f6015c9cc9347022a1f3c417928710ce4f7cb4f84e30f323b32415d2871965045602183fb06f2015c9cc93470f9e20bc9438867049a4f7c26c969f0d66138c4e0873b022a4bf22a4c82b0a9120c62ac8c8d06ea0f3ca5585172b6d20ae1fb83fb06f23fbcae392191c8600f410a93990a163eac68a8121294601ac0378fc1093204b4a9084d4904708147dd47ff80624f4a2a4ce43007a0fec1bc901d19760884af9957100524e443eb87cf0fa607242a443a186f21ffa1cec50b07f6405c37d84130e9a10fc32a8fc10aee0e841ce800108d6590c09f850290334894286922c901f58f46f5480389ba20e23ffc83910ce4dba3fcc5111d9d1f862eb84a925d11f162098043250e219c03293df044a04fc31b944b28311f0e32585111a151ee6162806b1c111ed609f944e8f47049c94b47a1a45248d43cec5e311ed1e6ea2d88f68f331a1476347978e6257fa3c1c49928cd1df6044800c8ef7120c28693f12db91da691c843f24551d9e74f843f1d4d1d963ee88690e751d4694388670e751d16270892c87a3124c20993bf1891064600681910326245a0d2c0430e461ee41e896ea8347096c0d185a9034915ce2b9892c8e87010c1fd837910451cee9ef928f09b25a7c1a081cb0182053c45e88068e730fec1bc92a92ad6216a391c11700de061416487b50ffe4f9a388c7dd10d221f444a89048e1b52345ad94e68e17175c53f47098e4a301c534470190b65292243c413090d1bee28690188dc30f641ea875702b6142236ed6e71a2d1b6e54e892c8d8b104c36246d5893a0fc2365d0d91186471a363ce93125904be35c807b294e4a9497a9279085e04ba362c49d0bd60fc22cfc1f10b3d113e1fd94730392113a28cc5190d87192c7c046c19e9a389c90c84f105bd1afe3fe882101c91abe2f194a887d30fa4a39442988522a92354d711251d1a8635986b507390926124820e8d3f1d3415083eb28d61414235813f2c464da49ef469d90fe1f2c01e94dd10fa21ec42e8867071a4cd41d04697aac23b5a34ac001147116062c088ca8d23104cb2b929f07e116d611085b4880b010c202468d84320162345c6490d1308749a3433b87e6041c2b384512b6e184438c833a8d0f1c6caff405f87f6061410a805f00ad1a1620983fb00ae4e643e7850b16c511e632585131a49028e2e9863f00860fec1bc89110b4a580ca7c887d10f608c4051928710ce12149ef839f018211e40a746839a3618422e5c6bb0d6e172a00bc017275919fe00b90fa8197005c06540d3802e034a339c0172b99030e00b80c28cdb005c9d7465f802e455a32ec0172a45079e00b81e68cb3005c4224651802e5b4231ec0172c2918c600b95f68c57005c6cd461f802e4a7230ec01724d90fc600b83f0805b005c016461b8ba618fc11095f327561f3c3e88d191ab517ee32192da8bf314dc2e345f78e6217322fad48110ca1f6485e45cd928a21f413f850b2a85171604085b08b87156c2e14405845a177420245c3ad824f5c2e0d5d92a4116fe109944c8b7714f410f95008b73178c1fd890513a221ec2dbc53129220b422dac64924f50e26b1883888b1f19242c745a5a88224422cfca8f126252222ced5612b5224422c7c41b10fa15ee9c494008ae749dc43d456f8bc60a822b5c7e12889157e241850d0979155e1e683d28a93077c4128867049a0cf63e59623009a02f419e45438e2a5484228802711ba1a042a693a88a3300f424988590a32150ca354547807a0de443d824d10f6138443386b312d9150e09f846b00c64da4b1145358d765b3a293c2152b2113f643e887b10fe21743e5838d0716013c0c9946089e70e34b15885b03b212c416886310eba090a278c213070113b62719622898f0fec1bc887d10f64a1c433882f251e4f7c4b6962328e608bc31082310182077c41e880f098d138601e83fb06f221f443d887f250e219c3e5928f27be25b4b11804f03960d0406081df0fd220fc40388c10afa149c41e963d0912053a263c7e9091234b225ac50d173d12c601e928710ce59f4a76896c891f515c02744878e9a10aa23ec14f090a11e6403889308dd11961fd89d10be2241444e81c728e6148c349887f03921f2c40b82ad12dd118624995d0827704ec561444f93a217c434988ba867b061410b85d7067a50ba226c3fb06f2121a223ca3905bd10a61c6882f10b510861fd8905264a0fec482947313a217c40e3887b10fe1a4c222852310ce1f2c2a2962312de22dc05e82ad0ff10fa61fd890513a217c40e3887b10fe1a4c29181c910ce1f2c2a288bb265625bc45780bd0af50f9ead2892c87bf049ca0843d78c961bfc28993c308390e1601b84012dde348420d960303b6077c43e887b27122084943806301720d043f38185042e175cb1386010bfe1b84346853511620dec00684292ad10e0e32180c4870308b4a43944c86ff2d640e7898886bb00dc200887b10fe4a1c3e5941e86870fcc09684d6867706e40db818d0d561a02126c24b049a1ec219ac2e505c229e20e7c1cf0b6e4c3a195c50b07ee1c942a885ef006a301c2b1940f0627133cadb860e862312340a384f11146229c3fe87e502020004a5742db828e102c08e9526856b1aac99642b18bca) (ReplayFast.packedGroup 6 0x17942cb94430b8e542cacf85368d834ef470b8dff1c59129e253883c8d3b179c36a46858bca52d2051c1972b71017e051805f1e69028e36180a30d0a546c3e386c107f61f2c43f805f0832142c34e82311ef11b0e05186852a361f1c36083fb0f9621fc27684188d83017c77e469d81461a148b0869c8d533d442b78f588d3b017c7bf468580be389a28cc3f70e4a1abc28f85630aa20e3cb62442990b2118409f846b02fb333c9ef405f80be1464214869d02fa04742b9914682fb1a74342817d0bc610a428c805f228e42e4496852710f61f4494382d12c4a4f7c1f087b520a91a76342817d0bc610a428c805f0146104c2b782d110f6574c8a7417d814610a46ff817c8a3310a428c8685014637fc02f9145229a451c1fb85e30826079c2b7865d139a02cc8a790b91a2a233c32686958592283a342c05f01460fec8a582cf1bed146605184291bfe017c8a2914d0a32452c2f189cd1a2a0864a7f852787f61f74434887d25d914661fd83790c921fccb5785d7272e514c43e442980be3f420bed14d00bf028c29380a302fa028c214821514ba0fec80e85fb1d9a178c9a38057273219343e787d320424a1441494811d360fd4b0b8d1509c21a5402f44e19f82197437d4429814610a40be90168853138428c80a307f610a40be86848a8f0fd42a346858bc627341fa8d15043e4d1c9cc864d2042151e19586ae86270fd4392851f2202301c18944298852190c766437388a2552c3a487a50f560dcc36b4519814605f40518a5d2039138605185f51d35131e10f819088530fec96d433d8a3e23e20f5d59f260a539a0c8c5e30cf227348c1417d8086017a079c6ef09ad03c6325838481471a140788f35067a0e6c07883fb0322028c1c380f302fa3bf40f58f7f077e15bc34e817184fe05c47bb41eb81e20cf40c880a301e605f477e83f70e1a3dfa0bec387007a0fec1bc839b1dfa10a4310853112de013c0ec81df03b6064c1df869d0b9224142bb882f2d8e216c434886f071600343f287bd016e023494793df191e485a079c17d1dfa03cc7be417da09e3df2051c191067a03c440b80a303d605f426395af1efd131e1fd8c8519023d3c7ab84e10ade10642898f5882fb3d34637855915720fdc7bf8c7d1e2223a40f3865d04b605f400489e71e4507ae051881703220cf407881eb0a8e131c271c6c31ef9131e07888170146064428e8375191a3df47bf84130e9a0a8435487ad07d608943678a3511e251ac31a8587189508c62098b6283d70fec7be8c8b191e3dfc28c83848147205c19e80f10146138c7a68559007a322c6478f7709e2131c68a8a592b3e3e02051c81701e207ac7be80a31eed07ae40b8191067a03c47a68c6f09b600f4310804d009e077c0ed803d07f60de47be8c8b191e3c4431f89112c0607ac06c887b0462219c1409623084e54ba310c7c70f9620bc9c641cb8f122e920c8c0f1067a205c0c881cb1ef103ce0e592a910b64a1c43393df0e761ce40798742839700f41fd8379260a0e34360928710ce0934276928f27be5b1cb11827f029a052c35981cb09ce21f443f883d0f96188402788e303be20da360d305071a0e2c349803d06f21f1c43d896f009e09fc49681df03261c4400680b7011a10948994191902e03c40c88f79067a03c43638c8b191e1d147bb4547807a0de40e389050d6621ec2a3824d070a3e1a0c8c0f11ef2064440b833d01e2202436043998932548426280130731213e28f883090130fdc01e83fb06f23d347bf95c70ab23c443578f810a22106443e887b2b664a1c258806f27be4bc4aed8f228e1700f494384b127be52bc978813f2c1a3c72360c191102e0cf4078803d191a0de47a68f7f1efa322c6478c91070a192c7c083750a3e502c2a1870b1e45150e28f83f3025a1264aeb84d50616150a276d28710ce13b49ef4191902e0cf4078819109c700f43604191902e0cf401e80f107f60de42718f8f192632540f5863f1222580cb77887d10f608c411781df250e219c9ef962301820a04404814f01e60642271c817067a03c4271863f1ef9138e1fd8379038e241443d928710ce4a3c9ef96230c42138c27395a6908b0d7c7c546c786f21b1c7bb481781e23bf2342c0f11ef5185e4618e18867b03c4713411587f61f3c3e988670f9620a4b63929b12de0e2c1c681c9055a148c349881681e301840788115067a0fec3428e7d0c2e21148a291470c265894426d0b911864152422c04306f21f3c3e88867049a5b1c3598dc88f3312ac20c468587f639f430b8d2b228a34bcb44892c8c37010c1bc805700521f3c3e886b3049a372230bd1491a5634bc6e489a70fa2015410e914b2b8e486482a812122250cf60788fd0822b4484078c0f1042a406c08a8ec881e30cf430b8215022a010c0788ecb070256bc76640f180ae1f3c94393df027e1f5c412804307f60de40c285d70f62589c41c806b058a03c424081111cd91866289864b1a15185e19e87991d3515260ec92871142090a1cec3fb06f2318c3e88055095620f430c8617251e4da4b63433d8a92390c1fd9017067a407410a80572732186c3e78513250a219c1ce90208c370fec02b93470fae1f3c8c3901e867b00f41fd82212be6186c01493910fae1f3c3e986b3039232dc0ef882510ce0cf22a4c2150a9221141fd939900ae1f3c433969f250e)) (q (ReplayFast.packedGroup 6 0x23a0c4c1f1058d04ee74d808d011e023409d879f022602542fb85cd07ee1c940308dff03123a54090811b1cc232ac7364189811a0184a4685b90e1a14c432684291dc104ee09d918b011904ee04a808d00c204ec04685cd0e4a0624ac786430c9a3bb20c4c08d0bee086471d413b811a173439283f700be178ca4694790a622a94726864d1c91025621081c7031246b4046808f011a0fec2f78099027601849928095253658ac3e3859b09f5025604a85a92ae506260e38421011a017c0f583a1022604741298189054209fca4187c70f961884943886710fe474449696e50e750a8602f82530312023421081c70742047408981eb07f6185413f94830f8e1f2c943886710fe1064496850b0e7608c4b7291c484ff094c0c4808d0842071c1d0812303d6017c0c79073043a564430d4253811a10840e383a10246049c0f583fb008612c46a48d470a1a24b4b55887b25c621fa0c4c08d0842071c1d08123022607ac1fd805f031e0fa466d8cd70312185c6ff8c6306ba1e646f94189811a10840e383a103d6062402f812302260fec227887b083224b4285851320de13cc83b41eb87f6023402183790f3e39d435a827f10ce093435081eb1306113438784290ea107ae12986c0838f1084021808d038e3a7404780612bda3b5c2f185b91a86193402b8ed904320a8474781eb1da1071e2108e9b011a017c3cf8a271cea044c0938e6d04fe023c0308683089e3a540e38e60889f219c26c8577250e4f7c09f928f044a178c168863507c252444e186b90dca0954085427f90b621ec1c584b304fd0e86046803d00be063c1fd959300aa242c3e787d30fa2219c3e5887d2c465b1c027804d125a072415680bd03ca205445c92e708de198424283a10af910867f7808d011e0234034844f022a044c02f818f08ca108464683fb19820184af7864d2b224c94814902b04fe142c10c8fe52b3e1c9c1b683310f560cb48808265035e1d3c3a4824305c65b9cabf444f9c8a1086046806906f2390c01e825304fe1b043de888484a70fec129805f031e108425584b30a2614341c5885b10ca219c1d087cd2c465b1c94d896f19d602f40e495e087d3017c1fd95b129061f2c43f93a70831071e046811300be047407e886510521f3443f9483125a39b44618ec6827700f4046805f031e0fec1bc841b0be22a940e3889d10f64e3c34986b3089e148c43383e9027650aa360c03d011a0fec13f8365264a1acc99446b5acb212cc9cc4115811a015402f818f2b260452129c3fb011a01543e788670d421f4443e87d310521f2ca898977007a094c6ef466384d604d4b2741cd8cc60732358c6a91bfe1abe921812321491aa67d98123204d1a7e8dd812722d11a3610c93468d070fecaf8887d0c8617c42578df28c2f46fc091907488b7193422d45d98946510c93c459da6a2048cb6c4597824e1a322c3c10708ba1154a7e83f50ace1a0a2b7c4a3288512c60938123023a45ec6a9905a88b70864a194429a60a0e32125c3f712d5092622d953e82e3092c12440c18d621ad4480408d811a05c42f78efd018215bc48284b10852138a258c4b11ef115be0608efd0962023443d928710ce4f7cb4f813f08d650647bc40c19dfa12c471381710bde02341fd80c1120a10647bc850b09c613ce209869e81833ddc04681711dfa12c430a80c089bf23a41ba851708c22164a1c81590d9e55fc625858724e503062eb83fb06f221f443d958b250e219c3a8928f27be5a7c324822b018112c60b883fb06f23bf4293956902fb05f4b4e887b250e219c9ef84e72d3d05f626f84dd02f905c62588e271dfa02340b88f7d0bc60fdc33c948d2bfe1c34298871909e505c67be8efd011a178c2cb8f79082615bc168887b02e1165e02f808d0bc6389c258818f08ca3bf40219305071a14c4a48860b05a202cc3e3887b2caa5144496827f03b23e142888f8b06ea1e44ac4824289633bf425885971efa3234046839b00be547c2f183f70cf251e4a4695ff1eb23d4c1e085650aa61c643268a490d223d44385887b086512c677e85971efa023402f83fb2a3e178c7a784b11ea21aa4209851305a258a2258cc870bc6010c02f83fb06f2149c2868483125a21ec94384b105a24f7ca5783d507c2270ca48813f1e3a353c37282550226042a2cbc08d00be3df4a8f8e208a8b0fdc357447d8cfa00ccb5194b52b69109628696ba818303042eb95692b16203c23e408d9efe02347be859d1df9101609582d702190cee2288106811b3dfc2f7803500be063c1fd86c10ab602341fb842506765b040f893230e564f5c6228545080a1194417885b2ac20e2c3ef843b10d653c4732440580be156c1cd8f590c8a4abc202454580be063c77b8f070c8a119219dc05f0ab617bc01a803303e2311419d442580be156c1fd93231c2e38ccab086452ce5023602f86c10ab616642f7818f07f60de42cb8617007a5244aec8efd0c421b0c4b78465009e0ab4417885b10f60e2c1c6969d0d261c44aee800d084a023405b80dd0fde1fd43f88077116a4d242a2844b0bb2562a361c3fb06f23d3cab085dd0fba1f7c94386db2b1621ac43d8f511e3a588cb4e81572a75185e2cb8e211c52385c1fd83792ac217743ee86db2b1621747158e1b294a185a2cbc05f0ab617bc01a839b07ea00cc0838c4703e251e45ff8c450bce) (q (ReplayFast.packedGroup 6 0x52da0fcc52d06fd0726a4187cd10ca03f20e3cb93172a1e245c841958dca1e4c39b41838f2657f20bec2d10e0103be014900a81b72d145a340bf80a655341f8409580520e6c7128f711e660784a8d87c9101a246cacb8f4b0a625332046cad915aa169c56d408980523daa02fc445071100f6149930f134500a604680bf007a00a404a805f07364ffc13f4029811a02fc04480ef01b6022402f8095005215847d581c70c7e407a06dc05f012a05f401480890ac23eac0e3864b00665a8c04680bf07f60de41cd821d0bae56b49cc87cf2042219c41c81952c46137480c403d81de0222014c089030600a40fc86490c7e48ca014c0bf007a022404681ff00be063c1fd83790c2a07e4324864b043a015c9c88029273252c43e781c901b6219c0f29623102a207445c88ab0afa14542ea880283f3022404683fb0d11060e04680bf01120874ac8908e82fb023405f808904fe03be07795ac811307fc1cd805f012a00d404493ff2446159c08383f508aa1174a7d86bb064102261fd80bf011a0a9c0778055011210642858113012a017c1b2817d07e607e42b0818302420c6c8bf84992cd207c42d741f986ca48c404a817d07e60d9404680bf07f60a9c07780890832142c20d8055006a017c019839b0c9a0f0c1ca83930aaa11440c18121063645fc118966883070d94848417d86ca02fc04682a701de01540ff803d00be0254019818f06f237a46f3909b1d120dac0be85990ac207c46e48243037208940c1877d2cf505f605f808d054e03bc02a81ff06ca1b8c02b83fb0112106c84d8419007a0de435786b10c9a4924925843f247e149c0be84ed03f220f21b2c39b012a017c129805f012a041c05f808d054e03bc2b383fb0112182c35196b30bce178c20c850b00aa118c21684310942567c1488a50854f407402f80950736094c13fc1ff202d071e04680bf007a017c04a803307f60de4a39890b0836076443e887f03721f2c0c181c684631ca432941ff811a02fc04a805f07f60de41cd823103fe03bc1d0805701125894309812708361064496839d0a2612ac13f96e50be60a9a13fcc8d04fe0d94a6d8567020e0fd422a92c51bb653121b2d2531186442a13fd0ab20ce42bc2b3959e83ff02fc1fd808d06f207fc13f83a083ff0254046805f073607fc093836507d2517447d917e87d30d941cd809500be534c80e4365811a07fc093811d0246044c1cd809500be0d947d981f10ac2536c1fa94712d824b147cf83eb0b5d0d9604681ff024608c41cd809500be36e405f90ab2bde4292153c83d0ec908c611880bf011a0e841bc83fb04ff08742eb95ad2732358c3e74231817e0fec046809500be09fc07780890c26106449685132a3e08c213fc09500be547c80e42318ed243da0ffc3a1017d04563f18ee4817f02fc1188115017e59b404640bf8736017c04a827f011a02fcb3680bf046204564888ecc817f0234721811518c60a9c05f809500be0e6cab087df10d607fa08ac08d07f60d9420c82a7046202fc76b81151dd10d961538e43011a02fc04a805f073621f443d886703ff13642bb832103fe3b52190d4db0ace041c1fa83c308aa11740f895c8854f08c47218095011a017c15389051cae0c84b1280551daa3b5c3d485672c72567c76c42a78462390c046887d10f61f4494382a72c4a1a5a153ce4304625584730423186ca0234ad683fb07d210642858e430f9e1f4411882a687d321f43e883652b5a02321b2c05f012a547c76541ff827607fc0298e7086431f3c4178ecc822b025402f839b0a260452153c5271d8d0a8672881271cb107ae02981ea84ff3b2c129c67d191a159ca14833b03e2555ca3841ff8fa2589472f8c6d027639c40f5859722fd07ae03d8c8d006609ac2ec96050aaa584a09dc7d10c2504561fa81070ace231422a845d18b63b3c76689ef054e1a0205ece6d023a39ba04ac1150276025401e805f031e0fec1bc87cf0fa61f4443387cb10fa588cb63804f009a24443f98419055a072405e81e5102a22e4973857d0cc21754401846e822b0234ad68095822a04ec0f580ef012a46ca0fcc7c703fe071e3be804c81df00f402f818f07f60de43e787d30fa2219c12687cb10fa1a84b63804f0836168c6e44095812a0fdc0f58035022a023409d805f07f6015402b81130112106c20c850b0332071c07781f904a651e491781f107ee51e42ad81130b863114b3580ec84a7473cb1c91cc83f3044c1fb85e3291a57fca3c85650aa61c646c08c23281e13d2077c08d0c9a3102044c08d00ae015401e83fb06f221f443d887f250e219c12687cb251e4f7c3509623009e01340e280b906820ab40fe81f9107a1ec421380ef01121eca0f5c1152366017c0468095027604540f583fb0fa221f43e788672c46106cb63803d0fa61f2c02785a3009a094c05e82ad039207642bb818f03ca20743e080dd010e16542ad85f9188d094e8d987312d8246c20f5c08d00ae07ac08a808d04323f7a0f5c1c7022a46ca0e3c09500be0fdcb658797027604548d895ef2369045604680690276023408a87c910d221f41908060822b04ec08a808d00be063c23281c70fa2015cad5813b011a21741c6853107161a4c3e88057007a0254252805f031e0fec1bc83f72bb218344bd85d10a1620f45b983650846024c932888b0895071e04680950bee) (ReplayFast.packedGroup 6 0x414c0358d4080e752840218499025a329402985e307ee0fc41fc928710ce4f7c947813f044a583412894bb0c69016e0be805b012a013c2f1861500ea022420984db0bc600a48bb811b2b9e03748068fcf091242f416482050fae1f3c3ea8225104a4a1443392ab11ee18dc9fe80e5147240542bb8341000201cc38183a502a212f425f880711261b2206ec1ff294101d6014917700ea3dbc7b683fb1df501d6043802922ee573c07d811b00520de4807900d1f9e32c465a8403027642f416482050f921f5c3e787d510222094425928526024aac0728a390bbe178494b83410286000403a820704ba0964720887504661f040ed80dd009503ee08d80290852481c89d92bb217a1f5495580fb0ab25c8c01893cf286103ee2cc842280b702545738393082600a48bb85e3034a573c02d87cf250a0b4407d40ff8dca51d207dd00d18623ea204ac02922ee03ec07f81a304623ccc10980948463178c209802922ee046cae7900b05a252820d1c0ff0bc60fdc07d8631005245dcae382c9073623a41df92d3140503fe2f183f701f600a48bb80ff034a23a496981a2834b0de47998f0f1df601bc1648185042606920d1c631002200a48bb811b2b9e016c3eb87cf0fa6204421387eb1f523f3c808806f0462068c34a40ff8bc60fdc07d8631005245dc64688e90a364b4c26f80ff1e663c3c77d8f75022e096c1648213084e283c50488470f160c3a07fc5e3005245dc08d95cf00b61f5c3e78825250a109c7d48fcf00de0b240c280e301fd109e20387c481f700a407d90e3005245dc1cd8393084e3bec808811b2ace08c2213c0291ed600a48bb811b2b9e10a48fe4393805245dc1c9802922ee0de40218427008600a48bb83790236573c214913b25fa420a07dc0290b3203ecae3844d0896438a226cefb00c23fb2225c599005245dc0448219084700a408d8422885349dca5040fb8052438c2f1947107ee00a48bb95ff25b203ec1c9cefb2b9e0e4a07dc02922ee0de40218427005245dcae7811b2afa00a41c9859901f50e4e77d900f1f5212341c944279e663dbc787848d0e4503ee014811301f6108e02d87cf24ee01848d140fb81f63dba210c11f1e410fee08f8043080e0e221f4c785160d0e861fb827b0d561cac26b40fb8226389479080fb1e1d0e7638c95192a410e4e1648a6a86cb198c0138b5883ff178c40041e38052467a0e4c6c50d2105f601490e280e3143c7ba404f809e00a48fd404f80520e6c0778043009e3234038817d29a6078c0ee82a70726010c01481c905b607fc73541c99d76072487342a7a16e0b6c89d41e38736534c1fa88c5191a04a42f1802907d21f3c3e390bd00f600c41fa8e7b1a52545caa6805501ae043c09395ff01520c748bb417d80e2013c64680ef00520e6ca69817d03ba3dc420380291e42389479993711edd07761fa88c50aa200c42f184132cae10ac3a99443078658220bec39b29a600a47b885e300523894799951b07d21f1a038c04f01de010c01483790112547c0be81dd024601c48a492fd21d101c6044802901de013ca8f817d03ba58943e783f503c6104c03841e38bc60b420eed08520a6395482181c983c2511a0bec04f01de0224a8f83f50086101c01483790cba05f409196252a4e1f5c3e787d51022212c943824d25564a3c0388db7229248440a5890f054e178cb0b95ff03ba486a038d6250f9e4a1c94787d525561f4c3e5804306f209343eb884b1022101c0919527005207240a5890f00e2546c62a81e3054f45dc10f825b252e081e0c28207103606720f1c5e32c2e57fc76181dd8df24f52038d6250fb201c43e7890f080e010c09195270296120c943928f06821f4c3e58379049a00a473d8d272536384427681e303ba15e444f96410fce1a3c36f88b0839300a475d951b227505f6014908520a607fc72a404f81de00a41cd817d054e0f0419080430bc600a40e48e9906ca013ca8b951b03b2035c88f84c922ee049c10c8e110b462dea1b2c0290f921f1c3e883e90c26433a0e4c5e300520d940148135073a0e8408e8e6b2d92072485b43a1826a0e7402185e3005201ec461810907420fa43e3885b29020e2c1c68e7b096612dc298945117f2302ca48818301650fa694382d127be0f843da43a181fa113c42d439d80aa350c5874393a1d20b6c908437facc2433a1b2d177024e0154a8985b70f9d0a9e0148f7102fa03bc014839b07823d2c01482a722ee010c20385e31c4a5b2479983651ede0dfc790811f07130b240a3856a86ff00bc021807b0252113c4be4365805245dc021841311860b440598f210f8e216c95282c9009e0e342d48bc2854f178c01481351c4a5b2479980fd10b64a1c168844f27be104c79081471edd05f6014817d054e0c8603091a4854f0e6c1e0817d01de00a41539177024e0c848348e992c4a384403687cf03b2168c9438b0f1bfa4a3a190c029144e1fec72a42a787360f04014836b054e41a474c81232c4a01b42a487ce854f010c0148a271caa0a9c3fd8113023a410c22787c710b6013c1c681d90a6206dc101964c84ff4a94ac2417d81de00a413f91771e96178c0148f0f294a11140be812510c2104c4e192ab1ede1be445442a7a0a65b2472a427f8bc600a47a58f0f088a05f41ea84131386585c7b786f908d23dd2118c0291fda257c7e741ff842a)))) (q (q (ReplayFast.packedGroup 6 0x1f7494387d110f6184cb4e850b051214140ab90b8857b02cc8a341a19a1e4482060ca27013202cc03081a1228e0ff42868483125a21f443d887f10ba4a1c3e5838d1fa200dcb55965528a2030465941a18166018451380991fa2100401b888f048a08943ce81a10c2621320d0c7d12d6221f4ae98d44828b00dca819727272102ce0598ec5034205140f0844f0166405a0a2c1a10166051403092211a1e46b2140c2bf06d102ce15e82810342111c1ce85e305a23b1c05984010bc611941fa861f1cda04742448d25113e193437c95451d9d119616882151a16193423240b38a2611941fa861f1d9e39b43ce80b3044a081474644659d4e1d9c3ce80b31cd20894225c2051d150b4620082d0888f0a04721439d8a1a0e7215ec145050206840308ec91a1e3a6a140c28103c216640d081450822178c2238401018a01b45be96550c9a044c093813f0f8e0e74943850b048a089431b858d26b2060415e8242888f0a040d08145089611947f783f5088e184c270444787ea144c3e787d3250a1f2c95380010df6138481080b3088d11967f783f50822178cb2b85ef006a1194309948d017e3f02232c3f50822178cb2b85ef006a1f5495595ff291a1be405f93b91f81118e4a8927c88970a0449381a085030a04225444d848a3fba225c1a1028a1044225851300c2113468785850caa46bc3a691b6889b406c20087a1044a4e8c3ee87d12179112e0a281a108965364112824c8897406c1cec40127150a0628683fd27160682126c185042a015c9cc824d0fad06860d08f76849b0f2ca3641a1828a389c0d08f4d049a3bf414085e3073a00dc2008f7b1f024eec28982252c0210621cec4111ef23dec3a685850ca90a06b648efc849b389c0d08f4d07fa143420c887b1dfa0ddc01b8427049a323c0c941a19c4e05140d082811a1e3dea140cefd03c2100401b80c52caa19343e3928700ca08947c0879d1ef10686241850d07fa051468783f51c4e10442f196570bde00d4027892d10fa21ec43f889b250e21dc3e581a11e06326464d8037073a5a6cb2a80650296053479481df03b6089414080bf0c72225c304873f0df213ac2388424834324b443f87cb11061eec43e880d0ffa120c28683fd07ea178c0f083e72d2a59540018001000a00e406b844b05ca585ca468d4f1e0e14c432681a10b660a8c9a9444b9dea084c0ce825b1dde00c451c82131de2067412b8f9a873b1004943887709de598a0a2c04f23ba013c7ae844d00c2013c7ae844d073a118c7fe85ef0c2a100401b844b0c2604743e787d100da549c942887d03be076c0a08145135a5a74b2f85130c9e235c6ce87e888c7178c74b94711d5d1136226804f28fa3ff2227c037186d11360278ea888974334ad790de873b112c1ce804f089a013c0309481105221fcae9844f2d92400421f9008889f3ab421f8eb4873b013c1ce844d9d565c0c7ff439d873a0182225c44b009e46441fa865d23bd112e02791dd0a1a0ff49c54429806e4a9a213c1470a1a23320c9c377006e143449688cd10fa21fc27e814b029a21743e5838b071a595421e81df03b6064cad143e787ce4a9a211c04f1eb9100eb52880a87f7087c9cc43f98cf209421d2c0012a4d0e76549948087270e4c798821922210e4e10a904a86ff482490d948524210dce7818ef31dee3c04783830f8a7a276421942a7a2120c3c08d918284a30a9c128434382b228b2187d10924ee4942168c2150a7a5712153c4010a7a087c67789d084ff24b48d7425d8822178cb2b826102b211dc2c5862f145a142401083d922021cb40e4400784b6048400342518f6e5202118c5450a32147c392856306e65822103d30f0c6907fea07812d073a0d0a0f1c50d09064fccb6e41a5809e475a0d1c0570fa221f449691de82fb0ff4200900081bb095406e415186d6567c39381af1386178cacf872708560cc4194874918ad050e2878483270104ee43e889b084903ee62e938281df104c11b852b1345029e05387d7104a3f0c0c2805881c70c6c57b8fa281bb0fdc096878281671c9c60f409b8c165764acd40958ee22cb202cc2c901c629aa003c0070135013e0148f6b00b200a42f18095139a013c06e80590bc602544e6804f03e25b0462383230486156ca48959f2a16562405940ddaa3e016a04ac0ef00b200a48bb951f012a013c1fb948d2bfe14c438c80dd093204b46d884f481bb00a40f195130236438a04ad51f0736178c2ad94792d8207c4a4883f7077e02cc13e85ce811309fc0884043808600a406390cf05b6468a02cc0291ed6016404485e3139a013cad785990052016c06e80fb012a1c9c4e182d101c903ee0ff80e58f9e42f206ec061223d0256021812b06f208540c280570f9e4a1c3d893df251e01ac09f82250212042c1f094032b0902262f18059139a013c2cc95af0052016c039808903fe1f3c30990e2811300a42f189cd009e56bc2cc807300860a9c85e87cf250e4f7c063837e80e701848d0405981120164077405b8b32113202cc07300b600a48bb80952b9e016409391fa80b3016402785e32e461be41fa865d00521f3c3ea92ab23fa101c0148eb723f6120c27684bc812b013c01480c7233d01ce01480731ed501d624c83950722004c266952080e7016c01491772b9e03bc03981212c96010c0148379250e4f7c09f81312c6e) (q (ReplayFast.packedGroup 6 0x1f2c112822b044e022c0ec82c6811708540c29327033a012c04582a3016e1efa01dc03b0002069201dc0011ed600ec00094d9044a343c2cc80611d32070c7f640a78ec61482037d26b2a1d01ae2c58632807700047b580011d6e085401d405999f6420201dc03b000247fc8cf83f500ae1f4c3e581e1254e000c231403b800200ec7128f712d923bea01dc0c1000217d475e4001809e000489680011e6a02cc01d800129b2089468785990c5a5754030910f040a42ca01dc0011cfa0004059841107ee17bc01a85e32baa595c01d806f0cf257fca46872b0e3233d402c85512a9601aca078451004200442b684390752268c4a6406f8822178cb2b85ef006a452402b87cf0fa24a1c43e806f00b2029c166969d0c9a151c8a740a7a29217bc01a8fd5086607747ee406f807617bc01a862d1f9642cc122969b044a113c892403babaa18b420883f70bc60e1caff948d0e5614c42b8838d2a2614a442d8637250e08941228fb702363f22000c04f00023aa401d80011c4d01ae20883f70bc6543ca608563281d0166aea85e303ce124c223844f004200642b1855104ce01ba01dc001016600eca6c82251a1e166431695d500c201aa01dc0b30c5a00042f780352baa00ec053898500b2575431680570f9e39b4721927702363452053c4110bc6595c31681e70926111c227802100320894133806b0ac61544037c39d0e32522a035c44b1cd10166aea8e471db63a7c4c28401268e4e6432685471dc100eeaea806107f2520471b8e3b10ca1f64875400180b2108c02c80b30bde00d42f184110c5a000468785850caa268c39f81db0032008c1dc846b2baa0da401d8f3f1ea23bdc78e83fd05920c4201dc585082217bc01a86550bc6268c0ed801900465364112862d2baa0da401d83fd1dfa00dcb3e928710b621ec1c684190a6214442a28f8080773c048bd8f27006e59440c282c916a659f201cc0371df900060cf80a70166016420885e32cae57541fe862d0bde00d430a806b03c201bc0ee81df086621f443f87fd101a20843e59655254e31e463a8ef51de2000c00080390076123416481010292084c0ce820904b208ca0efcf07217e3caa0eec5450ac61544a079701002208c2037cef7217e3c72035cf291e063d4c7a381472d360b241098ac70fba277435f80d700d601bc08987ff1e2d067e02c80b32baa07747bd40a780b202cc05385ef006a57540ef82bf03c2067c20080372caa1f243e3880d250e0194112844f22f60614109819d1a26096c298942d1e29067e3168f011dea3bc4223844f030a084c1648531044a100c0cf42bfabaa18b42f780351f1a3ca47a381e7089e084c16482671351077eaea85ef006a3bdc7a98f511e7e07842238185042614c468940a780b202ccaea80a703bb0784a40853d10c658ac4088ef50426246a053c5ef006a3e347818447089e00dc298822526ed016605980a700b20774027859900c20ff4aea82bf03be4e6215fc50b0a22464441891e683bb013c05980a700b2031caea81dd03bf087cad7916283bb17bc01a85e323be104c0f396570022008c0ee97230ab21cac38c96a30b0256d20eec5e307ee187c02b87d7104a57546b38d6922c63fac16890cc80b3029c059804f00b20ff4aea839300ae4e643e985110f9647840f084652caa14c42a2900880b3077c05380b307ee17bc01a804f0bc657541c980570fae1f4c41287cb057e187c0ee81e1254e1194b2a80030a623fac7f08fbd118a01647d341dd809e465c8ba90df03ba061402c9078857f400421491f083bf029c059804f2baa0e4c02b87d31052520403040a7814e02ca0edc5e32cae0fdc1f886512b7a1512053c62d2baa030405381db29b2343c1128cf500ae1f3c943824510463f7a0edc62d2baa18540ed81e103be00dc06293910c9a131a0efc1e107fa08549a384650c9a14c42a2902083b70ff42f78eb100ae4d1c9cc87cf0fa6144494387cb0c9e235480d82452d365954a8b85331a1a34440ef81db269d029e2f78035014e079c00c802306d2111c29885ef006a029c0f3801900460da4aea82bf03c20854232d4cb2721113e22381e70032008424984110bc6595c1fb95850c6e1d4c2c5839d0e56158c35383c5099e13dc9e3444783ce008c00c80210822178cb2b83f70c121cac38c8d39073b124c3408473278e10e422883c486d310442f1965729b2161411b865504c20ee43a992612afe11cc9aa85c70b021b3215fc4930822079c31683f70bc63ac402b87cf0fa24a1c43e901b080200dcb2f969d048a018c2858225027e14143ce86370a024a9499f83a9149a280c3c2913c814f0304aea917b2c6a1f4c3e587d71022087c31682bf03c24a9cb2a80031fe2029c0cf91171f5d0afeb1a87cf250e1f5c412821f057e091411294d9220a37d46f882d1830a01644e042bf9fe2343c81640c1924e0182059c0b3018239f215ec5312bb2513a060c0b3228a02cc0608f34834321ec41596ee818302cc027912d0182104405985ef006a178c0d084db125a21f443d887f0fa24a1c3e580550c26049c15e82452caa08940ec958504860dd41b59577221e4ceca7242bd8bc6595c7e58fb707ea02fca4641a1816603040d09149057a0afc2f18fd1080244848a783f50a26193430f8d25023a42e215fc79d044a1d3420885e32cae17bc01a8fd1048a) (ReplayFast.packedGroup 6 0x5ec6bd40ff805e323403c80a901670f1416093d88113011420885e32cae3234000948d0c160f7496c80ff011204f401793cd02b601e43f680b30535056e11b815b06ad02ce9ec8342811303fc02280010c164b64a4683dd2bb210442f196572a3e02243528423060a2b9c29b932d1aa207bc0468243067e0c24339836303ae05a4059433f8e9a14743d64305991a10449e68304811303fc02280010c164b6420885e32cae3234a8f9613036e07bc0448ae7032a4cdc1388367054b380413ec477020509c653c9183078a0d8a0cac23d0f390226b09802f037a37741e286a3011103fe02280010c164b64a8f841101fe04f4573819504e20ccc11b83672b0a29e43a7827d23060a943268f12854b2b945948af316422c141528024832b2b9c09e92d90a6e1a9499695411aa207bc9d0808d048606041128195067e0c24231806106d23a82231cf171f1a3e140a18f5286c72c3c57f878716210cfe3b183c515f22c3c57f8b0d162a2c4419f836284e3011407f80010c164b64aec84110bc6595c6468d3d036e09c4700444f991a1c7c38984038d0211d4081427195ce04f420885e32cae08f4120958514f21b94afe917b0e3e1a040408475087210ec4408e8f20c23d148638cfb1fc903fe000860b082200bc2018271046e108cac2816d037a50343a780fe84e3100c00093cd005e52341ee860b0822178cb2b8c8d2a3e34f403c952b0fda18ac14d93d902be035423a83c50896503413881a704061a04b2686e50e260c24528817302ea2dac5fc444b8d464df2223cb6b259630543b88bd68807000430584112a3e0aec21184028867047c7954423846e56143a7931e88070004208951f279a52341ee85e32cae3234182c07905f90236182808c87f32c6c3b68b1e816702cc18283092d022dac5824305860a16b4af34305965216a459142bb805e51a415d41d7882218cc1d4850880f300bc00d802700f238040da8269053655fc0eb42fd805e1fb4064c29b2a56032408142bb805e593cb0980b125ae040e1e283b2808b10442f19657191a000469e80450cba127c461843f02ae026c2b286070372096412a8537265a1d4c16886330dee14248c1810307520bf40edd6211e3204947c541b982ae127c20896570216529c95281752765026e2f196570c160af4133809b05464f5a0c3c219057504460ed9683060a2e9c1778bbe81134df49e3407f80f600bc0cf84f5257e02c2022c0530822178cb2b8c8d0002547c69e8045011214dc13381110026009c03f8e01037253cc298856506e249ac1218017044a061c08981750f5e08cc17f8d070c9a0eb61d684c106d301542ca8cc30f9d0bfe17f95132392470483b831187fa12d2104c12f057e5a720c3c001082201140448267191a178cb2b811100fe3804009802729e60dc4121822500a634f40dc856524d6005c12a81870a6214dca8f83110f5e060409f810504121bdc3178303164e2e2c326859d09810c0e184830315ad0c460008c8d008a022420882670222004c01385e32cae01fc70081b900a634f42b2926b002e53cc1b8853702d2043495287a70a410c267cb8061239d0c0eb1082ff9f263d6454b8f8a85fb2c4c571830315fd0b465f28be918520bf43bc8be684cf0a140e18d51046306bc30541118a6e014c20885e32cae547c69e809b0a62159432c926b265a005c118815f02ea0444add92a5185a46dc84a8f81130e489a118c0530822005c2f196572a3e13d4087810b0cee4a940b494630c661e9461683ab164a489a04dc1dd02be026a044c4110bc6595c64680011a7a096415e856524d602240008411191a0af412c80530bc6595c11881ef2a561872118c5e3000234f464684112cae0af42b2926b0a62096411880452a3e0b440008411191a0af40298d3d0bc6595c2b2926b002e14c412c823102260114a8f815f02ea05cc08895bb04cd0b6617f8309176a0bec5ed426785b208ce13382331f06544c8dc42d9878a0b62184c30906062e8a17fcb5f170a0bfc5b742d997562ddc1848bfc85a345ec1fe811302be05d40b9812f022256ec1219183044a144420c82bf90fa21ec3e892872cfa00dc02a8e1e857b09642f196570c1657640db82a3011308dc0aa808885473804459815284b3178cb2b8013004e01fc04181b5037a16c40f78e012afe12e2118c001008a014c20885e32cae3234a8f8d3d03ba14c42b2926b002e13d4b73810f02164a9416c813f2d6a18e4698822506e205a4add82090e2e0aec118825904cf144428691c12a263e2a12cc23304323e0a119c51321463e4c4c391c884632c741848af0841345ec8c183fd0a2204bcb3192872c5104be7f28fdf1f46261c77a40458822178cb2b8c8d0002547c69e807b025201140ee823702aa1594097958483bf182c0ee8d5103de4f5a0eec5c10c15070e11b81c283b70d6469b9682808b01ec0178c8d033e02c405483c525ae0ecc00e80451c0206d20e1d5850692090a0d2d52b278d067e03d805304e209a49358ded2a4254ac32c860a833b2cf45a082fb167d019601b840b2caa1f6c03241938dea0b7209dc13b12590526213819282034a9406f82dc8183056c3ab8502816f0f149e340b395b202345678ad115b61e1c89e403b806e2df4247813f05790006000803b226d022e1728037030a085402b87d70f9e1f4c52f88110f62))) (q (ReplayFast.packedGroup 6 0xfd41ee82090485099e0eb8b35286e3c9479589872099096660c8c170ed62f5a102c001040a07bc00b860b035206c464684110bc6595c1fa83dd046218e4104c3c5041108c61b58329069e1bc407d4209882208dcabf952b01a60eca07dc36b01f5081600b8411038603fc1fa860b0a620dac9c18329022604ac0ba82e30de21eac52892b1032a075a07fc017026a08141fa80fe840b005c000826b07ea104430382ba81ff10442f19657002e00041358331065e0d1407f405fa106481c02f91a283bf04145e841db96da2d741738b6683970d0c5939182814302840e541d785fe03220e5c013284d01be029806e8373076c8c1416f94a205ba06fd2a501be4b4a0cacd07032a306c3c38bda834f2edc0e58bb0832b1e043bf877917b105be0ca816e833f1274a45419597ba32fc60d876b17b1061e35e934082df0b648c1415b89ca2ebc2c48bc2825f0bbc5de4125a1de08147ba410585f60ba45ce40d586fe3dc2059d6f717720b9c5e440af8f5e1d24a5640ab815e45da03cc35506a218e2022d183003b00742198f8a803b049c08d9102802f1044000801d002e01e40e184230461005e00e8001008a10442f19657191a547c69e8537015604f402980b30a6215940d7932d24d605d4121801709221ebc0648c2d0c5e033e1e28cc88167576404d40ab808a45dc059801d0a6e0004a8f80ab0a6206bc0ad849081933dd49079089130e46aa059c0b31eda049478740b3824e048484040ab8a6e095c8bb860b03be1be46a88ae703de02347418f7080f3007400080450822178cb2b8c8d00f209a4a9580ab0166002432c40b3991a10442f19657000209a4a95951f291a0f7431581a7078a080cb2680888157323420885e32cae000400e82692a56547c0598079005e01148bb8d3d033e02ac96980c9015e033c32c812f262625644a087130dca20b49fc40cf991a10442f19657000209a4a958079005e547ca4683dd005a069c0468088815f38342108f6c81130c847b8401d808a45dc20885e32cae32340008d3d003a08dc1b3958506aa1d3c95287550eae29e40b68175011204f412c82bd0aca529a044c0892672294416c40898c164cf4997401d8002011420885e32cae3234a8f8d3d003a02bc2988565011204f4029825924d6543c00b81b9027a044c8bb817302be05d4a5382d92b7601c4a8991a12346143c8d54089800245dc6468411019e0354459808902dd0356880810501aa2b9a0b7c8b306ae0dd453c4105a2020d0c96980d584b2042a067d17702ce05a453c88b325a60414add80cf05b21c5c0ab818700e102be00e8001008a45dc20885e32cae3234a8f860b2bb2026cb0981b7116604f47008a7906ea08ecac2827d2bf9007600084110bc6595ca8f816f0aca03fc6468079005e05cc0af816d003a02bc0f78e012a5603520b7c0012a3e10442f1965701fe323403c860b2c2606dc0f48e0127b24cbc351815f01a901c67b680711edd02a6935810a8113090453c40458822178cb2b8c8d0002011404480a9027a05bc05081af04d2070ca9580090cd905be0548089082205bc11b83672b0a05d43a787550eae4ce452882d918f905be0008045015204f401780890822178cb2b8c8d2a3e34f403c81d706e205bca95819483af000464684110bc6595c02280a9027a01e4017951f0112159469e801d03de07a4a9593d9032b02bc95f812f855e040a00ec02f191a104412181b502be05b400e94d101920b0cabf80d5a6fa0352064cdd7020502a600084110152032411b836704ce5614952812e819301140548ae70002547c0448565019206bc29b932d048608940eb815b878a2b4a064c04500024b4c06480a915ce02242b284110bc6595c646951f025e0dd41b895992a560a9419f412f819201140548ae7000202242b2951f14f23c4c09781ef032a1b4c138412f8002547c29884110bc6595c6468243044a04bc15f82090802142c20d864d23065514144946b0e2611cc2d840c9808a02a457380012a3e02242b2853102b606bc996954104ee090c9d082250302142c06441d78a620eb2064c3c504122be457182e915fd02a6000802f011202a40d58c8d0822178cb2b81af038601e4134952b005a4c4ca8f80c906ea05e499092bf01550326000802f011202a464684110bc6595c0d781c304d2547c1218235019102a600084110bc6595ca8f80a901fe08dc3ab958482b702242988001008a547c20880a915ce075c11b83672b0a4a9453c917b025e056c2b988812182111481e41d7808a02240548ae70002159420885e32cae3234a8f92d3060a075c1b895992a560cfc0d481b11c0208ecac295fd26260b0219fd51f067e0d5e303815d267218f401181b4867f0cfc1a1caeb15d22b7456f433fa3063c4c593864d15ae07b4594862f1665075e5738531191a29e48bd918303ae06a40d88e0113ae255c061812f1e26056c326857311022b0481e4305808a00049698089015210442f19657191a547c69e837514f245ec182833f03de3804a95844e867f14c40eb430586ea02242988001008a10442f19657191a547c98981d703de06a40d88e012a560b06069810283af2b9c1218225025e0824286815b9d1e41847a28cfb218d02a600084110bc6595c646951f005e03fc11b958506ce1d3c952875514f216c499c917b230601f428880a9078a) (q (ReplayFast.packedGroup 6 0x2fdc2d08bf8833708f431a4191809e005c0008567078206420b7c1db033a077c2d18bc105de2eb2060c0351b29021600b85e3010a104c0cd80c082a33d04861811d22e50306aff860b0002005c042841302a2069406087530d72154c1fb83d90786536c36c804f00de05bc11a836b03da05cc0b3817909ea2b4c2808ae7055e373ca7041a58bc608ec0f494e30c1505460428413002e178c0a8819b8e9a10ac3054191848608d40b7d2b102db03440374151802e0f0c30580850826178c0a88017039e007a0a8c60b25620004a6d8017009e01bc121823501a1050e7a0917322c6289c82e411985260d241a3820682073d847ad8f5f1df215cc78f407d80fa53ca042c001002e021430595ff0182040c952804f0bc65acc0378375078214c433c80af00b2080c0384103809e005c2f18001010a5accaff806f06ea0f044e1860b018200f40a88231048608d410180d081ff2f8458282f9177903062f183d5085502de290816e816b35ac6cb8da1152e368a057c32902220162042c001002e182caff83f72a3e013c1e08521256229445fe8bf917f61de48f3407182225a840d78b4b0486074c068406f9ec601848cb4059a2ee45cc8bd8a9722c5005e00085ef002e01646d684110b0a195437285e31346595c2ad8d3d00de09843a681bf0b8e542c34c95312d4e1a02037c4110bc616144d186552cae156ca6c8d3d2bfa060c98887952b1202bc0f981bf08ea411a02cc0172d820002010c17317e1005e208801700b2079c00c818700420fdc0008d3d291a57fc64685650e320e7202cc059002e017e1fb948c80b3017c00b867900b200042b3801707ee10442f1836706e257fc646952b0e3257f41e285b12d6a4f1c23a829a80b3016400085650ace005c3168d3d082201bc14a8297051a503cb808019078a4f1c23d867705c200042b383c507ee19e42b282850da6070caff81af00e2132c53c917703223c4c3268a4880e30f143fb8191140626cc1748a1a80df00042b380170c5a016402f83c50cf24ac41fb8d3d0822178caff8c8d01be1c64a0295fd0b6200649e384751c0229245018a4d1436264455a85ad2279017e20885e32cad0166aea8016805b04645e24025a62e4b0c0db4017804a005c0008d3d0822178ca8f8c8d2cae00b4343948d0b62159423981c90032040a016c001004a323420885e32cae547c00b8d3d005a182c672872d0e361a0423986e1078a0692016c025005a005c3038c8d0002104402c958503da06bc118405986d610442f19657046e05d40bd833104ba0994abf402d802e009420885e32cae3234000951f1a7a00b4343948d0b62159423981c9003202da016c001002e009464683d90822178cb2b8d3d005a182c672872d0e361a0423993570a0203049fa402d8822178cb2b8d3d0aca181c016859312ce0b5c12a402da70e0dac1ec84112cae00b41b584110eae1d4c1718681065a11cc0af8500805b0f641ee8411276613fc319815f010a0ebc02c4025805a005c0128c430822178c343875d1751016632c8330805b005c0128c430a42000469e84110bc6595c6468025291a159403795ff002e1a1c621802d00b2044c02f8639046e0b8c038832704d60332038c5e308220004621948d2bfe044c02f8639046e34f4b2b8c8d0aca01bc34385b10fee543c21b8447130206aa02fd5fd25e24d940e1405980020094a468531002e310ca8f805903ae04d41e28a5116150166016801700be04d402c405f81fe093a02cc001191a10442f19657004a523400b86870b6200b43fb950f086e310c67c84811a7a159403795ff0df214c4a8f80b50286017c0b680710a1e439402c900c82db10bc21b85e3082233e43fb80012a3e111cafe81c30c3a0eac14e8bea816b14c4a8f82332a3e1fdc20884472bfa070c0ec861d02da0eac14c402d80020094a468565002e310c36840258002005c20885e3005a1c6c3038727004a0c8c3ae80b5036d009600b802d0e4e148401241439d323aec75c81431ca905b623182710b2a01b47504025802e00b43938a51004903fe07f8b290f122c1207fc78b07d101e67ac91c120ee12d48e4405da342143c8d140258822000400b802d0e4e0814afe83530bc601e419992f10e5a181c10480ff07ea0f6402e8025021a033458d8b19162e169c184402585ca044c192816d03ae009418485a717ae2e045d8930d172d01762088001002e00b439382052bfa0d4c39685e31a7a01e44d192f10c0e082407f83f507b2066c192810d049e2cd4138805d178a2e0408cc1fb172d017632681c70232098c59c8b9900ba3efa138c0611e2e3ca425d8f8484c7046418d8fbf2106410c16d9080849f2c6c58c87871605066e12182e52c26066c0814025804a2e0a0e3c7870b4e2f52012cacb18262f645d982a90049066e2de81c717f62fe45e7819b17e9082698b937f036d08162f1802d082218e4b5a9657002e181c38d872d07ea000469e8ce5046e3234a958403053506ae0d5811906360a3c84041ab819a144c2888f25263a098a066d4371e560c6c826402d87ea0f641ee8001002e10442f196570c1608141278265035606cc1048317179a54ac01682710822595c5e6952b06da1d7433b8103019a11ea138c5e32cae5ad437b85c5053509a610187a68413000400b860b040a06cc0d581af04ca093c20885e32cae) (ReplayFast.packedGroup 6 0xc2403f951313763e7203fcff9239247042b990da80bf182c2b285530ace000412181c12c3e017c14286d305a2033c184405f8002182c2a982432c3e070498985650ace14c4880801f02a20b448c1805f0142154c2b3807f008a2b5c18440a18606032202fc11303ae00bc05087ed0471007e0818001003e0fdc4e68139184a5544489836b0c16159c1de80012de60cc416881af01a5007e081860b00025bcc2b285670a624e1c1b583c100be1d7c0a9937f035e0b4400f833082a71d7c1b5815305a23324184415386d6090c0a8ca870da5040e30585671386040c0a1c3c512e5040e30585650206273409c8c2529fa10c409c89cd07de30943058567138600049c183c50366596c66a41038206179c305856529fa0fbc2a98567138600049c3836b00be005c07d824303660994b0f82392a560ee421a87ec8207183c1ee860b0aca154c2b389c300024e1c1b5805f0ebe005c12186d1078a587c16880d3999248d202fc36b0c1614c414286d300be090c420823106520b4416a826680bf0a1414a836b06964bdc19682d1003f04ac1334017835207bc9338e010362034c823400180be007c00085e3002e0fdca3c40dfa99e037a080c7a9054103be2cc816a81b70b942a74025a5620092068d7210b0d032e18e935e8187103c13040c18bd6067a05ac5530d09026e019926e810b14e4387404f86ee176a01ec3bb2bc5005e01e8001003e156c2f7804f002e0304b608c4703e25244aec9691268a0c8c2118c45005e2ffc159809b0e6e02149ec81590dca1424282844b02ee52fa04dc01f0002156cb6094910f2a08fcac24085803e000401e96c1188e0c8c04d403d80be00f203ed50b253207cc0db403d8002007c2ad85990bde013c00b80c10bc651e4b608c4703e25244aec83f7048631140e18235077e3014a8582b90e4e0a6c4598153007a0564478403d816a00f4042918f02fa01f2051cf6900c2467204dc01f000207c42ad949103865b04459804f002e16642f1947907ee02d49eb95d90136196c01e80a28137013c00b801f0b3200042f1947907ee02d42ad95d9292217bc060809b15ce028a01ec151024e00f205ad19300c23d7a051c0a31eb647648ed808122ed028e0be807d010b018408140818432521203ecfeb219a458c74b9195006e0e2201ec11f1e3d007e01e8375007a000400f948d07ba547c2f7804f002e0304042872701021e741e0806f047a01f2040c03d0bc6000400f94912cae17bc0278017018202143938713020252341ee95d92a3e1c941e0806f00fa07bc04088df0a5a08f431c874f0306380415180a3037a032c0618d510302021c0898f5d1b3a475c7fe8d992c5e3aa2051c1ad005e04f453c8142810317bc02780170182021401e8791047a561203ec1b727ae4fdcb2695750146036a00fc03d002e178c243801e80b3120c2868049824e227a00fc0010bde013c00b80c1010a0574298951f007a1c4c3938725009206a40d781cf1ff622cc00f83e107ca02d402c8e010b6229e404080d3087210ec08982a3020632b48c8401f802e01240e785e3003d012602780170002547c03783c10a6217bc0608085007a1c9c3928243046e08d402c804911664c3c101816e807b0004a8f85ef009e005c060808501de0fdc01e820100fa52342f7804f002e03040428001077a066c037407d81de0fdca4685ef009e005c060808501de1c6401e875d0bc610ac1f2800102ba1cc4100816d0bde03041e0806f06c2034466485b1050e062c03e8196833b008c0dd40ef81de17bc02780170182021401e820100020f04037819b048259320cdc5e30aa6159430381c9149a29249a185a11322073c52241198cea4c82077c001007a17bc0278017018202142f183c100de03bca48819b179a08eca6f40ef807a17bc02780170182021408c95fd01de05b60e7823b0c6903be00b85e30bde013c0608085007a0464afe842b07ca00040ae853100de0f0410080d119920dac1b8818b03aa028ca7980a115a601648ee81271eb900f601e805faa3e000201ec03d00be005c1e08001007a17bc02780c1010a01bc0cd92ff11be4d6c33486750e6e07e4077919d23de3da4513907c81df005c000803d0782013c037819b0bde030404292ff11be4d6c334867b0cea1cdc0fc846705ca05b420985e32cae07a40778e010a5a52341ee95d9033a05d41b196e7208906760f7841302b2140497080d3035a06740d281a717da2f446048b3714ca2b220d2c78b0f0a2f4a0cecbf9038e2fea0cdc1b7262e59320c8d1db23ee1dec8f7416d802e00040b69429000205b42f7804f002e0304042810708761be48ee91d70276477a0b6c03d00be005c0b683c1007a17bc02780c1010a4bfc037852114a22fe45fd85a717e905b601e80012a3e06dc98b8048807b17bc02780170182021400085e30aa6159c2b28607007a07240c892ff039e0f04526806f2a662922024c017009e090c11a83c102d900f600080170bde013c0608085032206bc0ce803d0a421c6426584c303360a5c27a83351a2900f60ce8001032207a400b81cf0bde013c06080850ace181c29885e303360a5414b803d046e01241f083e50c6a187437293390b6210c426881131eba544c8c8419b802e073cafe819a833b005c0c881cf0bde013c060808525fe00042b3806f078257542908a5117f6))))) (q (q (q (ReplayFast.packedGroup 6 0x5b8401d9345026e00bc0bc8ce68077156c39883f703e25a44aec8c470486314c4e48d51002a04dc67384532e290076016855b03e2311400b96910002007401983f5020e0bac5ff94fb08aa01f467b9032803b005c01681f10ab6576462380010b32016c1218043044a314c01d94b91aa2460c39e801d024a017c7c58f071f2638cc2138f2a80bf018403f403b802e00b42ad8c4700b6010c0f893d7188a5a44aec85990e36210cb7a85af0076028c03e85c7180a160c1d486050d0100ee014803b1ee9016e0f8969106d64d14539817902e6117ca5e4043805a156c0008017269601f407f403b8b32016c0218072805b005c000802d0e621cac03c803b00ca082402f83710119017e1fb860d0bca5244395820900f21cc4000830900be499c0554065802e0574016807900761cac3988719000201941008309078a09041b8855307ee03bc664836103da4b3c0b9940f0b6253cc22984d080cb005c01680650e6201e401d918300024d2c0a18071061202840e88a790996057c1e2918303b6056c32182191f39028603c800104860f1407740798e62159c0838451285a5244b70942900a30a2c0c38d512c2500ee00b802d0e6200049a5803b00a20284120820106e201e40444051802e00ec100802d0e561cc438c8001269602841208089078a45dc2a9800100a20d840bf81730c820544a0784f51ee6046c87640a18402000405983c500a33024606817f0ede2fe201dc017005a0fdc000934b028600ec30685e500a20284933808901570f1446f40a182b20222028c00100a1017e121815918a627241e288d3020500ee00081430e624d2c032805f22ee028412181d114f2132c1e38b6b007502860008143078a02bc044405181660142032c7310e324b64459812d09320a5c27a405f800202cc0a1934b00a30f145e88c090ee2303201dc1a7020a04ba016c001002e4d2c0168567020e0324b5986e70bca51d41b580ff0076487490d9015242a3b0c0ac822d03b2019201dc001002e4d2c0168107019214842b396b30dce1794a3a836b01fe339421d94912bb21be4014803b03b207a4933805100be02849b9864302764942050d47519e600a435186f90142554c0558eb52dde4022055c11114a2033458c40a1864e584c08981912a9e0ee202fcce506d600cc18f831d2c2606f4013805f021606041718295052e510c073405f83d20d3462582e307725b9c6d48e0080a3495409d924c807700040ac9234805b0144016801700be00ec100837100020236184824100f306dc5a486a501f1017e000805e8077460c000814300e20c2401d805f2bb2028405681d901565b4c43e87d100f21cf400e808d00fd01e61ff81b900f1023602a808c815b06dc08c815881431bac96c88b326420d340db944f03b206e405583ff2da621f43e8807980aa01e4046c8451f25017e03891830a624ce402f86eb0dd21cf400e80a080a300b41b580170002050c0388309015a00ec04681d901565b4c43d887f01761f2c02880d706ca59548188f071f6a0c4481540aba0765bbc776408dabb21c6c54781b727ae0c74aa9810f019a023201dc6431f3a495481d924d23aa3bb405583fd0622109c2d490af00764432056c71b02ba02b2038d21d2436405403891aa815b14c41b583090156190cb69887b10fe1f2c05d8153026a09ac67980ad25e602da0a9c3ff137601e205dced91d4e4a0c77040b7848606d41a5947a815749549268a9723a900b600080172696054c0168521292208041b3837106d6000405d824102e606dc9eb86a526424d144e4866f05fa4b3c05b402d802e054c100836b063200049a5853126721ba4016817f02ce05cc08680ab15da05461fc87850ee62cc2016c20106324d2c29083c7047e02cc0a8802c82b3090cb0f8b4882a7005c000934b028603fa056c26b19e6593c0568f9b05c610c414b85b082a3144c92089d101b9050e97f947f266d0446b738111063a043c086801b02aa061c14d4111ac260c9c0c3955c81ff2944290844681bb144c28891b8812b2ca404a8b04816719343228f9500c2473200bd6c1002d0086a429212803f159c3054017803e005c1fb9101004101c63138ec2804b02cc07f401f802e0fdc00f80010c16554430785670aca04441e0802523061b4406e8071061103762f3856705ba0d34a67829702620372012c02505a1044600b83f70c1e182c2b380012aa244044e1801f004a0b448c183c50222090c07783088223265c0e883b12ca60444b2e812d299d02be11e80ee802f000405780170c16159c2b296f32b3202de12083c11992040a057c017003e182c2b383c1004a0004b798531020633240e880b7293602bc088802922ed040e03780290111005e4e1860b0ace050c30585671386000400f80170db24c4c1b883672a560f141da83b311a6197c4f281b306ce0dc4989860b0aca154c2b389c302ce05fc0b980a905fa2b9c96981ca802f007c00080170d6e1ae41688cd3194237bc6e28dfb2306383c70a8401024e14343218d2481a7064c969805307e1033e3af8759050a199c36940c99226041a02fc1b903ad005e30585650aa6159c4e1801f00024c4c02f81d926fe074400b80c905a2526c0888a6d0a420652064c60b0a624404000918302221c5c1a681d7289e032403f95131c6658ac78340c9824a487411690148143) (ReplayFast.packedGroup 6 0x10c032405d8a2201cc000805d00420fd43b195510a42156404c860a80e70084000805d07ea1d8caa8851100e6148404cc36b0ec6111c94c8c53050100963b1802518320d649a581c1032a5be412140818792227a032d5511719016618683010f1d009660c951117ad00860128f6b004a008402c8f4d1ef200043b18c8d002e3dfc3a086450a220ddc7eb805d07ee019477a841710fa208442e838b071a10ec29885dd2416421cad38ef1058a120409693e92bae58341d084d71dde49d404040658c8a144402e8065082e21f443d882110ba21dc1c68ac50a624fa42df8f1a80cb191402e841700ca38647858089806e13c2032c3771c4e00dc27e4059804a1d8c64680171e69009603280c70132019402c80251d76403cb649210804b01640328099004a39044939010804b016404c80a1011210243a0864100490286000920281331d8c646801700b244da032d19f00b301640638001004201743b18c8d002e0264000802100ba1d8c646801700c9020612d8bba80cb1444b6d91b50c8a1d0403280811fbe58b4b1a40818c8a144467a8d0a80b300043b18c8d002e008402c83f70102017405980a122f6028c10f8d051dbe40bc062924e81473a048ad8fd50c4e4522050c3fd000202843a083c5181902869ba934681333fc48bd91c7224a087cb1a87d7104a5132040d2950eb24d2c63b405980b202cc74f8ff123860314892405d8ec61cc44e6813906d64e0c94a950b05a101661fe85110166016402e874101020fec7458fdf018a45a2040c3fd0a2201968878fcb083634946858883061a0c04176405d9d4a3fdc89480c5239901661fb87630e6227349a6836b252a3f1434d82d0804b177411694ef104e18a2010c05906ee00943b18c8d002e000402e9177010200847b68efb1ee63dbc241806480e3103494389b711f9019620681850bba08b41099454804358d410f87d52556008475c94851d750086000821f00420194940900e80cb1e8c05140218042483202ec05906ee009400080651c4a3db477d8f7300ba3dba032c0010ec6323400b802500b201940388ec125123902038c059004a00043b18c8d002e019404c837700e236d4045900e80e300043b18c8d002e019404c80710142028e940900c814300043b18c8d002e019404c807125060392046d4fd29a901c61bb8dbf0116404a032c377228239ec89d8fcf2272017620484830bba5604a494059804a1d8c646801700020232012c0250b321d8c6468017000201741ac836b00ca0374b6d80590c8a1074441888700e23cfc7a78f510e06527a02ec0250b321d8c646801700020174032c0a10146018403240a39baa028a050c377014219141ff80611e723cdc63f8c7b101e17c4a4b89d080cb0ffc322876300022744298860b26963de432287630a220192051c0611e0a38c464f8f8902923e42050c0611e7501760148763191a005c00080dd2db6017402c8645083a21f4441887b1136221c943887700e23cfc7a78e211dee32147a88c810e06120c01b87410a6610943c6878f2cfa13ac0a6814b08e20aac117889880e3107443e87d119ea015a02cd1c722da46fc7ab870300b1017600096db01ba017420e887b250e01c47108ef71eae01fe01b822d2cf901c60008763191a005c06e96db00ba107443e87d110f64a1c85e80a080cb1d042908c1880bb00043b18c8d002e19146ea91c7237e36247fb8ea51eae44a401b82db21b204ac3a3808b042a26bc3ba89d2804b1d8c646801700020194012835900ba1d8c00080b300fe01c405187632292107c43e888310fe1f4442e88870f9602ac1b98f2d1c3a3cec79c8f372caa26ec3a087030b561e32055c055071a14c430586f90f1e02ac09391510e824552055d17b0e82446a038c76300fe5b6c057841d10fa226c0568d25016d0096646876300ca005c000802500bb45dc038805d06ee02ac75c8ebb1d8237847124081a2763ccc040913880bb46847a5805d234601263818483009101c606a9149043e3dc2012c0710ec6323400b807f000202cc03280bb0ebe526c3ac934b05260a1496486670cea31440ca859104ea05d45a480251e2502ee0388763191a005c03f80010166019401d8175012a02bc05d80a3819a3f5c20e887d10ba52040518e2c819b03ac03040bba292107c43e887b0fa202ec79d8f3925063cda05dc057130a4dd410c86271f9102be3b1807f2db6107443e887f0fa2226c3e580ad016e58d40578e8b2caa3f7a05bc3731ea6031471040af8d3e58d40f08e8a815b443c89291230f463cba038c0010ec6033c646801700fe02cc038876304e501c63b18070815702ac29e81e12d9255ec10a8efa815745043138fce811b3d2c74c911f1fda4a048d4406580ca02341b58001269603fa051d14900c20dcc7c68f85193632640a440a1a2523f2ca498e76811b0dac0328001028501fe0fa80dd0a22144c81191512d9248f2032c00100ca01ce1fa836b0c165544307856305a2179c3699317050a03ea032c01700c901c6290825880cb00041b5860b18a21d6495882d080bf041cb5986e728e9016e02d8ae516c20bc45b4405b80b60c1c17a8b9c80b72bec1778af280872e243b88b7080772dac223803b0f121ddc615403b888e2dac5f1876f17bd00b618082f517790076095810c802f005c000802d0ab607c46238c45003a)) (q (ReplayFast.packedGroup 6 0x54dc42486ca81c300a48da8b7f232216148b291b300ae1f4443e87cf250e3fbc137810e80db05440008b7f00ae1f5c3e8850710fa01b4252869f024e03848bf4151a2da049c03640b79e9a03740a88e9b016e01543e8887d2be2063c7f78d751ae222420a9c63f07460b7a0a8c1511d163a9471e800108023a8c5bf85570c32027c3b38e6882a302dc01480550fa221f40a8916323363fac000840123322dfc2ab83d7013e43348ce843f2329054605b806d020a02dc02a87d110fa1f3c9438b7f236a16147f78245044a45948d9810f87ae46dc939809f235d01b602a87d110fa1f3c943806d239a3fcc8b48001080200dc122968b2396549c11283d7013e04fc184879b238501b602a87d110fa1f3c94387d70a0e574c08780011fee4754122806d02230dd48ac410fa3660386b72864928023f7a06ec0dd191a12940878e21270e0dac09a86f919e61bac0a980e11dee055420080371ea604440008f57045a5804af841119ea63d54464864903b25bba087c4a5270e0dac37c8cf3058a1bac0a980e102aa043c71e8e691d42100408e81511d460004ad88ea51d4e17741418a58821f12949c3836b19e61bac0708155021e0444af891b0822321f443d87d1250e184c088415380521294461927902a6465421d813a821f4e1c1b58cf30dd61294070810f02ab07c4421969121521cca0a9c02f00a649e403d941305aa1fb45b293d8821f0dac67982c5270e1be409a8087021e000446481d902a63fcc86a91cb0802047430985d728761f3a0a9c15300da5bbc08e864921ad054e7fa8151843a19249e18df6821f36246c28ff721b2100408e86130f9e4a1ca1d89c103fa0912086d6f5260503767a6810d021e0554086836b02a241cc83a8fa51ca640fc2eb821d006e100416d80dd24ba1864837813f044a1e6c83b415182a63a6c0a8815b1fea1a2c7f9415bac4a04963e987cb0f9e4a1c092410f821a043c0aac15502b641cc3f18fa482b758940acc7cf250e524c7f741559c7a1f8c751410f821a043c09190731f4a175c10e84011bee497483882250311043e086812b021e054c8398fa50bae08740c484010a7d054eb1287cf250e1f5c4128189044a113471e8ea32cfa0874ad0410f821e41cc7d29071025f08742008df6821f58943e8887d021e04bc0a8c4011fdd04beb1287cf02a258943e8887d025d05468e584790bae08748e78937087e20e424191c2825f106c49695d30c921da2087d1d11fee5b948e6410d821a04bc0959303021e048c7d28e5320e2052ea4995a92be1043e08796250fa221f452c87cf250e17741ff81431d4e3a8439386432dbe256c2548b2a8287524caf88ff2825f0004752907506d658943e787d31fee4a1c3e58125806e04669da8244821b129459a81050bba0ffc000810f2c4a1f5c3e787d1104a4a1c43e81110912043441c800b126e082cb7a95f11241044673494931f75043e7d280a51ca5043624485dd07fe58943e79287287620e40fd80052cfa3fba082c0012369040e09c8493273a146c20993bf1abd03fe0148f5e818f0ff406340fba14e441ca7a924e81f357c480f40efa6ae27943f640eb88020ff478040e780523ff206ec11d074a24ca06dc583067103561f994652d45033e01491dc819b00a48f240cb802e44aa063c4012839031628f852481775054af840b7824e3c22059d4510c0502beb6a93952be502b635d83b6813f120c28680648057147c50b802b2c165bc4367809e81575ab43e78a30800f076400340a7a1ba5ab48b840a38052478a050c6650ce102660148f5c812b22b414f40939bda1b7203cc51f0a2e0172032c127255a0f7a015c51f0e5200aa00ec15505aa007202fc3f32cea0c2c1b7851700790176394867d00660fcc1b7830b142e147c24b8495281e1ebc236818d04064b340dd4049991a19f41fa8567067653ea021cda7071e0fb201ac567020e547415a81b6804b0174288802107ea1d8c00080350e82191401285590092306402180a72b8e1cac26584c5165a0e64083928b07224b6413d92c517960bc45dd4043804215643054025806a1d0428880248077159c63040258c8a00841c387630002009401d934b02ea05ec0b4817f165a2b3459d8be3055202e405384a5098a30440498889089100ee0008645004a00841fa87630086017caa8803a80bf244c99f81751849010e00080a7004900ee0bf82d0806b00d42cc803a806b0194010805d0a2217bc01a83f50ec60004aa8803b0132017c39580790142132c3688f7f02d21d8caa8817f00860254051821f024200b4180830720b2032c5d240a39d2a446c0628fe880bf0004010851100ba01941fa87632aa2026402f8521014301cc5c040998c16159c0398b8102fe32e2039c0db26ea3d22032c64d0075012694a934b2e4500ee014802100ba0ff428880010076029c02485590c161314083928b07264e647b34049800248ca01dc02107ea1d8c000955100ba0ff428885ef006a012403294710ab2182c039803b02e609049178c452b6d01ce39585e52b8e00a42f780350d6e56dc0ff928b21c241ec7b3848d194e051c803406580420fd43b180012aa217bc01a918d1f2a01941e3821f002e4522032c0c907f64522024c0290ec60124a3885590bce182ca3a873700be4a2c34c8393078d0126288918d1f2a012492240438ec6) (q (ReplayFast.packedGroup 6 0x12c64684a50282003c04fc09f1ef9003e1dd83f52516295c70585590142003ca488ca32989027e80e808ba502452a025c099009600a43f18ffc809702640148c8d00960f0c05194db017e21f43e8809f017e21f43e88055024e00a41e194db0c26022c1fa8031118a58242a88455016e230c8bd8da30add02fe01495f123c102de0148ffd0c2a136c20a856307ea00a401b82db011602dca7e80be816f348c1c18da4809700a405180b70c26015409380cd2c4a410482e8fa719be33841b5810d00964142066c55907ea00a4646803128620e5422a845d258a53ec1b5945d0d5a32bc61a804b1a4502de01487cf250e524c7fe409fac4a3e9c828838320f1022e86f90b507063ef2040c03122a658242ac83c280cb07848a5400780da02040328dd51efe001c05b808b025e48ca045c4a5191a15840f880cd0776172c0a08123013e022c0ab80db2475022e2009181011643e20a0c2eb07b60bcc2b081f10776172c1cb83d528ba4a349fb857507661aac9fd409f843a48b404f91808247087430c40b7800e00a401b8401191a04bc8a6923323ca376caf982210f9e1864943923b2746018c09f80b701b643e40a0802923ca376c91d80db21f212241ba914d2be61f3c1dd82211bb20544ab540db8a3a103c1dd849f2c6628d4282847708e649843a5854d0b9e036c2e440b7abe61f4443e892d2459001e7bf8c8d000e48dc05b81070876159c1fa8037080212946ec8ddb01e248ecacf8105003e5764a48918121265af40938963174210b4a93922d0a16591a05bc0330052479452b9232800f48dc003947d2299001e1fa84a5191a03346ed914d246602dc52b928b1c1615641dd840f001e10ec84983b32c4a08542398c330fae1f4ca6285cf10221fac0039180816f48b4919928b1c1610ec4b19092804b460c012917a80cb323400080b700ca048c051809502b2057c0b4914b006e0f9c9154159800248c2091c065016e000401480370802323409781590246357402b87cf250e4e8c0318225027e1e6c0d14159806e100404a914902b257cc3e787d1250e21f49d18063044a04fc3cd892d245102560b3809482b34524110815882a32874541939080cb02dc000802900ca05b4918815123c505b6000815f000205a401b84012456374c28682db06224e6487b9091043207ac8bf4169800210fc87b80370802047430995270f9e04fc943893b0f35057e6e68dd101e248e2032c0b7006e04bc0328151024605a401484010bae087492e82250312477c04f8c7c824700a410e861923cd019601b815f02d248a4286848300ca00dc16d84010bae0874ad6925d0f9e089447e853522fa43d40f5812b126e048c84741698802175c10e95ad24ba1f3c11292872a5a1e6a0afc21d02b3186491a40f18802144c32695d32d562e7c0d040b7816e056c0148c8d02be05a4078876302b23d72078cc8d01e2025404c40f19932326c8a480f11f2d025620883bb12e602520b4d5eb1e69057e0b4815e82d73de4b4d8f2282d319246fc82250bae3de4286880f2dde29d40ec81ec816f00047be8029191a02dc7bd8f5d02cf104c1dd88790b0a25cc23b8473115a18cc4d1875324c215342e4415f80523dec0a88f5c803b055c24f896727821014041846d003902de64695eb1e6a37e41128401006e192420d887b250e018c09f879b000202da0aec29705c5007624f801d1b66259a05bcdf90c9210042c78f4306d6175c6488401083621f43fe9389094a3e0405b86ff1e2218042fe81fb0a625bbc50681d9293a3c8a040c08100d902de09a938704d633cc37587330cd619a422e8ddd13bd020605b901f0052323477e815d0102050e80d8ffd197a02561dd82cb012902060a1802920363eac7fe8cbd0596230c8108fc1023a0202032c22300c9050e01481230102406c0a18ffc82bb19240ae86fb2cda107a0aeca5d0c921a2c1e5815d1fa24ec47d58fe32d0e4e1a0aec1232c4a02043eb90210a0e5704aa240818a261bfc040847882b700047be4151877605420accc911ef60b2c7c041518b0a15840f885c8828732f41659020820b041c2b38fda816f407c000901c814b12242ee920b042620941e6883a8117086c2ab406d9e9a01b404580a51d1639dc09396970fae209405b8ea50b7e38f205bc1272d2e1f5495587d7104a141c10f80011d461c1c2af8e9f1c7a18640148ea71d2e175ca1785b5044a083475040a5811601b405b80a5020a0564b1a4105a5023f7a052cfcb221e049c05240b7811601b40829121028646d48d9802920ca57cc3e787d1250e21f48c883d71fde02dc122414382a245fc0a194072c69054683295f30fae141c0a881559bee46c2045ce9b00da022c89092811fdd03761ff9281042a3fcc3219346816f089406e408b8052464403680b7000236246c28ff722520dac025c03708020b940458215030a26bc02b8a5f066e1f3c3e98225044e4a1c3e5824300c6076402582a904d905461e584010b6a3fca05bccc7016e46cc89080570fa221f43eb882507ae50bc11291b501bb46dc2c2927304fd02de02b87d110fa1f4c3e580b701ba050e7fa84292395037640991b0816f449c8a496e51f9501b606e80b71e9a01b474d410f8ba618fc9d8406d80da4594093815900a903863e787d1250e21f40a1406d80da03840008c472d8245b412b86f9024e) (ReplayFast.packedGroup 6 0x11401680a101530dd419583cf295656dc392848a806b116409b942d258e001c46885630aa2503c00d8186805b0fd4692841d022621f443d887f0fa24a1c3e58057062600b4a8e833b0cfa041c2b380e3279200dc03195172caa022409f80d703b2131401a8180805b0c6c08983f502c61164a1680070ac6154400d816d25b20094016844100b50116063812d0932329402280a18d1a29b2022c12d093232940b280c71a4a107443e87d100ae005c0b180a900e604840684013802a004c0228e0b251604f4573857505c22bec68a82c921e101161fa80c7015e041c2b3841b268e21f4441887f0fa2221c3e5805527920bdc86590fd08aa117404492d9014201143a08a5100b3016468a40a187ea0dd4082802d1aad02263088ce3030e53f2009c3f5018e004c04482eb202e2064046d2812289022620d934710fa1f4402a811301a603940838567003e077404196bc8027031c69280a10226004a00acf77015a02c4084808914ae4a2c2ac884f02e6005422b845102de1c6404641098626005a044c0c7021245ec7c88f0101123ce20b9c55925160eecb918ce312e656da0b6c4d7282e061ca0740ad9eee12641fa812d194a5b9c058850b2bae26f422887192a4211ec00d8027015a01d40b6816f992e1444650416d88a2115c24c80532b6e1a04b0883a7119502b6aa5838f015905a61fa84d509a60f843778167871e25ca0a8c0c70a42405c01b8c1d2d5504ee87b901d212233ec91540af818e59c402a80af023658d485d41099e463dec79a93711df902a6685950500e502869208d25083a4e64089887b250e034c0728107014233dc7d681070ace00dcb77806303b204fcace93d70d5602a2072c56700f60772069c219015d02f67a28eff1f12022479b40b1883e21ec9438efd00fe3dfa057cfe5231244541c19184807300e4b5f40979efa0484848403b844a04fc3cd4005800a00ec026406d80523aca026c0291d51012e1168aac807701b40028c8d0076012c04b8c8d007601340258e271d9a390c20884011d9602bc058821d1cda1224ad687cf138a55aa058c01d087e39f411086191d9d02be7658ec72cda5b72026c04b009a025e76680951d961924764404d80963a34713948f1d95012e0008ecc80773234713803b094a012c00780b08097025c01d80b1015e185420783f50096013428585131cae39b462d8ecf0912329cb0b970b027e0fac51a80d2809b0ffc20c887d0fa2589472b404b87ea0134025851318b63b3cb0b959f0ac653f2025c3ff0212103c322864318d23b9cb85804a815f103c029849f12ce055c9e08083015e02c676587e31c8502be1fa863b2989025e01d84a502a202bc0a8803b01ca3b1c1ff80b1012e190cb6f8e5f0fc638d204bc097017a3b8a058c3ff027602c432196df1c6902c61ff813b0c8602c209dc13b1cb90396252815101ca02be007814102ce392c0578e3882cf0ffc3f1815f9d0a05662ee953881cb03940a883ff1d92190c0844153a9d621ea0a8c50d1d8d042620e887d0fa2184c73640e5826a0dac30a807b094604243b08e4301ca1f8c1168c6d1dba07ac286824d1d090396072864307fe048c9ae8ec701631074058887a82471c9c134833081cb0ffc6348edb03d602c4072914881634a1c116970d25bd00ee01d80b11c4e0ffc72b96250f9e39b45458e8c821f054472440b18076389c0588ecb1d1a0fd4087893d0ba2048a0a8d3092ac9048e1ff8e43045a5c62087c3f5094a04041ff810f0c86048c72d8edb2c4a0bac3eb8e81104a16fc723412387ea1294080850d090604ec72e928b05d6048a09dc96319fa3b22091c1630cad043e763850d1a4902f631f83ff1a4900ee01d8e270163043c3f18e3a807700ec7658e0b094a389c05e80bb1d9100ee765812900f6230c70580070876389c7648e8d1d8e190c09381e2800f00c48a982b7007602c2002c06d000a001a025c4a51fa6012a069c3f50d3a1404a72850508e653f43ad863b0e3e182a009ca570ab2004c0ee40c985ba1bcc069404b87ea1a7494982b128850016002804b02a63bf431f80a50af631f2052c7dd00fd013622a8de28097001402580a50192013206dc14b1ef5032677e83bb006e3df4a6d8f4309e23cd2052c0050096323405280c918fa049c02a87d110fa57c480d40d187fe3f9c2fd8fc8819b4a040a59148814b03241dd84a5203a4a2c70594db087602847e883ff042a015c3e8887d14b240847f18fab014a258c7e0901902ae036a064c3ff0bba08b492e821918f9027e3218f7a800b012c1cd8005013e02fe77e80b78c7e541204fc3ff043a37dc31f85d307fe0874ad693ab118e1f5c3e787d10e0a1bf4283855d104a21f4b3b89f7083a5b743f0800b06fa0dec10589f310e621c41148907117e0d6c2bf8624800b02dc002804d9ef6052c77e40058bba02dc02583ff191a027c06695052036106c9a3887d10fe08543e887cb0c26589402685672b3e4f240648005017e103c00e818701a23e7a05fcfaf198a0342002c4a509b614344078521000a29bc53d85ab2dd901361fa8ca91f6e3e8446184a3006202fc4078005009a035c2b4843b288604ec2f285512af10336321901b0c86191494091490ace567c91a409f87fe129404f92310c86106c43e887b0fa24a1c309805529263f1c66681eb0d5102fe96d8fd4816f)))) (q (q (ReplayFast.packedGroup 6 0x58dc0648083052e4f92016c16b1df9005620883f3092631bc28d93bf002a04e49ce898d0e5e1144624810311ba0064011858b144614bc96e83b4802b056c00a84011df9005604a8f7b0c92106c43e887f27121f2c01c80131f0250947a140138cfa00cc249851b08224efc04a954506ea11843a68715287211ccb07846d0406067427c400f801e46d40098005001e46b47a68fef191a00540168ab90272066400b80cc805b005406e802d2242038402a81130332005a016c01507ee0ffc014851b005a0104207803d01c2015408980ed131a4e7455f9632807b146c24983f7026e25549ce8719007901060a5806e807b114c249840f277e16c4b704015802a4ccc7fa4015802a5b4c43d92872dde07641228225058e0ffc00a8b7f268d005631f809080273234002800f236a46b47a680131fde0ffc9408015007a008406587250a3e1c24b608139005900f61ff8ab9005a07c462396c1268a51fc6a84015826e005401e8021019500f609b83f707fe124c55c898b2a4a114c01681f128f2156caab402d99ea1774ab240158a3e1c22009cfef1e9a1f8c8d9401187e61cc409c80f2801f0014007801101ce00a4009801523ca00a4016825323c500b601492812259005601480371ece3d94129807f1e621f7c1c087cb07264a9c90c8f62802700a401e8029006e3d9c31f94c6802303fc968802923da3ffc94087e30bba08b40a5912f23d649748f480330ace07c41fa82192d8251e45ff91730e4e01f42f29032801f003c0028c8d005a004c00a9017203e004420783ff203a01040398ab904320342020d347273202a407140118926103c1dd89730022407200ac005001e004c016840f191a0054249805100c648dc08380411bb631c2039c4930a364efc0244063806e103c24980630112100455c807300ae0b349cc87d301521f2c05892a72465022692b945922b9018e1dd8973002248da028c493081e014406684930a364efc024814b246101461dd966f12e600440454015802632340449225080200540a59220802b00cc0a08a570029004e0168051005a323400984010fc6018c10e8df72465018e249840f0a364efc1f98037080217bc1dd821d00ae1f3c9438063027e4f2c280847300820fc4376854d0bda0e542c195fa8027004c0164089811200b677e802d011a3bf2008c3f314ae4a2c00895b707e1028e0ab960c811b3ddc0468493081e146c9df80491ef902367bf801f9e6a00dc7be8ab909e23d0a007c005191a003c04c801f01ce00a401ec7e323c9007e0148ffd019e026400f802923e647d412992812261007e01480cf003e479404c80cf007a028c129808d24320332046c645006e0334014884f07260e0489a403d818e352c20e401f8a22478c05491e6801f0014646800f007a007c028d333203d007e01e801f00a21f8c9164051818e1f8c04686890c96192491980512475023606386890c961924919966f24760dd428f8d15229a02acaf990f900bf04b405040518a3e017a022ccfb21e900f677e802d805a18fc7bf402daa0a3dfa00fcf77202e004e3f19224801f004c00f800f004a00b47759236805b00941f9872906da122c028803d061500964e6934d07c6023409c9258801f488c00780ad018e011420c8025002e00b2022c50b14a20dac39387af0f56080c118402d815a00dc43f80250f964dcc05892a72489007e009802d07e6031c022801f22fe01442cc82eb27ba02bc28580bd0f9e4a1c80e803701a604ec03183752bae04b44de813f08ae1cd437593ee81a702f428580a1025a04ea05ec0552c6a048482b40afa732106410f887b10fe3f6469f8d3b283501469188643246d009643f87cb10f64a1c12281112ca9007e057801f018e02f401280e2803f54742b38049003e52440284025806e00940589635043e1f3c3e987d127324a1c3e5887d0a16018c09f803501ca034c096960d06320282072c3f3006a26f406940e3907e190c326903a81a74a1401b92a7054e58e407d40bd8e4a02a41f9860b1386183c880808d09ae044c5d040b19c9e4522022cf7d008a02be1dd809fa5161564228949112e65b82046c1672b6d011604f8f7e805b031c0168015802a45fa016c3f5005a01141758089a02e02349124045815a0fd401680890a1629441ba8517024a015402b80d3020e007cb5981050e3e0114a7e40ada052190c81240a18fa61f2c3e79287006e3074a8b408987ea031c20c939910fa21fc3e887cb00aa034c0838567003e5acc00b93c929221c7c2f285e7030e1a04082804588621282016c0bd05d63e243218f848027004c01680c7083621ec943923700fe4072016c02d0e620fd4063836b027206649c19685008a02842858d25083a21f443d887f0fa24a1c3e58057015a0cec33e856727920222056c1390e6201d418d80432bca0914116821520b1010e1fa93a508b250b4a0b83ed008619fc0ae40a187ea05a4adf407582ca092c16b845708a209e4145954b227d011609c873101620fd4285816f0dde1352016c00f005a031c20d887d10f61f44943805502260dac02d812314a2011202dd49b0e8e1c9c196404586d6048c0a8402d9dfe3e240a58f848027004c7be917f018e1a3200ad2491f0e5c748134013802a004c1fa802d0776382c945855905d6213c0b9802508ae1c64266807504f60b8402d402d818e) (q (ReplayFast.packedGroup 6 0xdc014801500d2136c1bb841b2dde34844ba960310fa21ec0e282ad044a4a1c0f293db102a02e41a088052d9a4d3c0a78c89193e03a4ab4840f0b0a062406f80f5178d006e002840113060054034800d070e006c7ca8c9b19325adc8a48385071a192c42d8309250e555442c401b80d2323400e864b004a4aa442e801b10be4d62012c51b1e76137c79e401d8802260c20d89d112ea150463f835c802b001403480be802300dc0fb400d800a0034000808f001a00140088f7700020ddc7be8f791dfa120c49685d711fa21ea008c00d000a004400080139efa3deca048efc80233ddc006800500023df40098efd01d210fc200801109c611142f8401386ee175c77e8f23080212241e9804f2ad63d0c788885b026a4aa42cf8f34801f0e141ae400d800a00340079225203e01846ea8a27028a004c0478dd92126086407882df2b6248ea009d6c92299003e7bf800d805200141bb83ff001a026403095f10c8621f42f887d100aa004c030814b1ffd00361ff800506ee003403095f10c8621f42f887d100aa003c009c4af29d1003e030814b202d003600780051eee00541bb8efd1efa00dc06d85990026003400e8f788027323c0c78599004a3e040098a58804b156caec96c1188e1a940f8840f06ea567c51a82430472314c9f1401d890624b4038887a801b00dc1ff8377083627442f896ef1a4225d443e887b0886111421e82ad10ba4a1caee93db2cfa00341a080b9045e21543f7883500ee109c64a401587fe3bf479a80a50bba21741c58c8b191e05247bc803706ee0054253969c803700dc3e487dd023100561bb887d09fa562c008400f800a01a47bf800500d255244c1800f031e174c31f891111061574b3b80139dfa322c1ae40119e22230c791400f800a01a4aa48f7f06ee413c2e9863f12223cdc7798c7b18fe27442f8887d010a4e2441e84ad0c010016002800f1d35001600780050099001e0148e231c7e056473c4005801e32340028e431c4e00047658095025e3b22002c00f1c86323400780051d8a004476684011c4e001c00a801300363b2c00e8643004a1774087401d803a19f42b3833b0626597c43e88830fa2157402a8121004e00b44dc913f0ba2012c639402da3061774025402798ca44fc8bd401d88023b1c00e8d251a16044c18d898506d61cc419680752705007605487f88037100400a840f003601cc55c898500ae1f5c412944d1cf9006e200936d02be597c166887d04321f448bf9665003a39c200ac3bb2cde027c0af40138802397c2ee822d00263974321965f110656342ae82190c520c4c7288e6315721d0472d4013acde48644c2925c8023003c71387e31d99000e116863f0ba61004488960310fa21ec0018821250e592410880f500cd001e721801327ba059409b8c6f000e004400a836b0e62010cb424015aa3a100401a8985062900467748e711dba4db40a3822d2c89001e6378137285a116461c8e2f0022158c2a88007281e27946de4013a7ba389c0978114801f004c014919100263fbc002800f002a004c8d68001191a46cc00d821d0802055200dc01b043a100402b87cf250e4f6c8d787c3028e46dc868851f06ea017a00dc01b004e572c3ee402793de1614249851b08224efc47480c3080209149ed8225027e4eec02394190bd611ccac1401b8926146c20893bf11d216140619261080242b402b87cf250e09149ed8225027e4eeca0c85e908e635541234013800a003c00a801300520004067801b0786009c801900514ba19247e693c50a62175c10e927e804f00a400091e3080200a434591e0803700140078015002600a47fe800f000a005400980cf0052000464691e3043a100402b87cf250e4f6c09f80291b3e0b349cc864b0a16479c1ba8859281602848ef85430272029a009cc8d012a000400d8027203a000404a8013246200b40198dd3007a08648bf836b027200ec01c813b18b248e402984992dce34d432680ef1c020a6c69080d7296500f60008dd31ba2373433e840124620fcc02b82cd13821f3c3268087250e48e409d93db00ba04fc01e403986d601e2016c0370002452c16790b0802702540009231203a0fcc6378001080200b4009803922fe48e404b845a807319f424984110a364efc1f98139131a4e742288c490e3a357c46e846d00464ae2016c0370a360004016864d007201949c84039842a097c169915e804f323404a801b004e00e4097821d1bee0ff480c403ba7da1c749c34039991a02540148039028600dc2008dcb1b8e175c10e8cf124ba4e444e0822b044e0ab406c9290807332340148143080257cc3e7928727b604fc3eb88250442323404a85d7030a05c4b1382c52c1a372c4e080452451009e1f984110926146c47493bf004e192401c867d0bae0874ad693ab0fae1be4283939d137a4fac26785ff02724b4c1f784510a6203046f2847c8073192452e80011fa200b620082cd2df60dac12f4027812a009c009901b043a20cc1664027a292406caf987cf250e0884166864b004e48d200dc0010036488a013c401048a00ec9ed401ba442192410e82cd202d0056002800f1e9a02646468f7700023df400a80eb012a10441f98f7b0c92106c43d887f250e1f2c01c802d00a61264b0885eb0bd2006cb1b813f27b63bf200dc01b004e020c0c3809a807b126402984112c1a) (ReplayFast.packedGroup 6 0x1ec4ab5813f01ee010c0014009800a0874004800f000e00dc02b87d70fa61f4428387cb0016008c00b8015007600d437c95450035005e00c8017007e32340c78599012a3724009400b843a015c3e987cb0fae209428387cf006e006400b85d7007e32344878013012a005401d80390dfa1c140224009807e32340198005004e003c10e85d7006e015c3eb87cf0a0e209494392850016008c209851b18de124c01680d5003e000c18d845107a24f44004813f2c361d4c236809c8017219c943800f006e009c01f867d07e6102c299969b027e000cb068053093258dc1628083041e4f9400580131072139c1cf4045a50e00dc6a682db0a66002c1be837b029a0734107403b8bae00ea021c1852ad61ec43dc9626807f008401f80418002009201fc069000900f63f28377289100ee05992e8806b175c10e86ff0c8e4eaa016c3f300a6575c01a85e9005900e638380b3276100d6029849907e100be29d82172a2900b622b94c8805704a404940298ac611748a940038006438a013c0031b61009600192008047000c8fe40218006467a00fc00320fd007600192028037000c9024019800636aa00bc0031b5d005600191fe8027000c8eb4011800644da007c0031d6d0036001900a800f000c8fd40059ed6000e003800d000a323400180110036003c398833d15720052007ce270256003c1b5805b018e01842cc8123002621f442e9481002e39f2007c8c31d8a289c72b4003800a0034003800f002200640478e6d1c2e38c40018e2e803304e43988ab903320056063801f0026251443e4013abe2106476f85111dd9003e0068005001e0046000801a801f0034002800f00320072007c007001a00140098e6d002204d4010847f002a38a4aa48e310912003a00ac0151dae3a1c309936b01f900862cc884300c23872009c00d000a004c766401986ee023c7368e310b4a38ba008c0111c623b5c5138e60802339b400895f1137621f429887d12b3e00647148e192dae38ca00cc6132cca396200ac3ff00c2005432189bb023a17c42988f991cfd004e61e8010800f00340028c8d0026001c00c801b093204b46528017093204b4652801f0002008473e830f0a7a26ec776401f870e018400f40219c56391c740825100c10066003800d000a0064733917b00420ff424680011d2a177443687e51c7608b4a844019800e004c0068005191a389c92d808f00320864a8085312646005a00cc08f00c200042dd80151d0d001e00984930a363454003812d02ae028c62f96e701064a949d985050a060f8c24d4007800a001c00680691c4d001e009800d000a3234003808f1c5d001e00380270a36006410c8e268033389c24983f7070e54040308d6126f214c42cc8273078a2de2003c3f70002146c2498387026e2554a92939d08a61c6496c8007005e00641f1840f28f2009495e80b50d0100661fb8493277e0924a3c83f1078a26cc4a482f51405001e00080071c3a38e4b8b8e86800f000400c9361000e01b200cc45307ee124c1c3840f277e0924340802307e2152c29480191a11008e20793bf07e21a04011803f15fa14f423f40279252386c08b8e18804b00a462740219ab2387a009c005001a004c00d401d9c5201a476a401b811e389a009c005001a004c000801b003a38a4718835f1c55007e0108e32803b00040638061003a007c76b81271d29007e32193470be24c1c257800e803b015400a87d11dae561c76f401b9186389c080801a8027003400280131cd9006e4bb80152ccd004e00080131d9a389c00ac0bb00c1004e737811d023e387a008c0611c4d003e1bb81532be100360068005191a0054007808f0002031c03085990052031400880e3268e106c4e8887d110614f43e88945110e01543988013011e000480f808f0002031439880610b32038c81085110e820162009c055200233147ea917b2d32046c7d781611f8500460308011011e00040638037111e4f6c12296c9018a16641c383c50026005c8a640138b3200041bb89bb2be2190c009887d10f65bbc28f89450b564d2c1398c0f09d2188c47e401180c20044047401387ee26ecaf8853110fa57644bd40118b3200041c383c5245a16644dd95f10c8614c443e96ef264625140ec82732c99003e77e8015001a001400780011efe036c0008f7f070e00847c087252d820042007c00500260054075801b0132166400680051efa3dfc00e8f79191e322c7c084e3001e105a00ec58506ee147c7fd801d027e4f6c5be87dd03b23de442e956907160e34246843b0a623c8caeb85c7025a4edc98884d2803b16147fd83750a3e00dc1bb8f790bae29fc7918499025a042cb06802b2b75006e05b8f7c802b00340028015011e018400d83f70002124c28d897b10fa03e200dc061080205142cc808f187e0fdc00084930a362ae44bd887d0836086440f4015802a3bf2008c0111e69005600a801b01b6007200dc015003600760ad8f7e803700a400a8f5d0c2a003428d8493191a103c9df801f1efa0fdc2ad96c128f25b84991871908e60a4200ac005002a01a477e4015805200540028069001a0e1c64684011306006c0c7801d1f2a326c64c8c9d00de104c1ae841b0c960c243a6954508c21c8438a84730d022374035401d80360014006801500d217bc646801d0a363dfc26f84e2803b063c00284011306))) (q (ReplayFast.packedGroup 3 0x4cc879401980120ddc01b800b0032006c9bd90f0803b001c42b80028033023c004800b0032006e20685dd007a524a00cc62725025c5c9109145021a45e2004c023001204fc0a380130262000a009c001003d0026005861500261f740048d1500d24e6c0124009ae2e002a000c009003a08b40058001002f46f4012400b803a002600480408003000400e800f081a4e8c3ee87d12c4a001c007840d001600840138049002b4a040084013a7b614cc206922c80174e8cb3c87dd0fa2217488c8054801300fc6468009000a0874008800f0bae57cc0c280370fae1f3c4088825250e00bc1078015012a004c1bc840727be) (q (ReplayFast.packedGroup 2 0x2600480011186007a009c01700150026007800b002e00240098015004200a47058c8d004e020422a94fd28e1005600a8009004100560058015002600a4018951d2e42536c0118027003a0f0c029807b0fda00ac935942101690026004800b011e006400d862725025c5c9149147021a45ea00dd21f081a) (ReplayFast.packedGroup 1 0x34002800f0002007c009800b0012000c940949300221f743e88613000e5474010862700c1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38947 : (runProg 6 (evenMask 217) (s38947,get4 s38947 0) p38947).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [4, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5875 := (m.poolC false [3] [24, 58] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 51] [58] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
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
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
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
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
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
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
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
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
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
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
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
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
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
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h2 h8 h16 h21 h24 h36 h38 h44 h72 h80 h85 h86 h88 h108 h120
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s38947 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3446,(R Z7140 u71 71),(R u1 Z9 1)⟩,⟨(R u21 Z1051 21),Z4472,(R (R (R Z7800 u44 44) u104 104) u108 108),(R u21 Z1051 21)⟩,⟨(R u37 Z1962 37),(R (R Z5775 u36 36) u120 120),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2777 u38 38),Z6691,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z447 65),Z3692,(R Z7266 u104 104),(R u65 Z447 65)⟩,⟨(R u27 Z1377 27),Z4668,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2276,(R Z6061 u70 70),Z2276,Z2276⟩,⟨(R u121 Z2945 121),(R Z6801 u68 68),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z644 u5 5),Z3879,Z7386,(R Z644 u5 5)⟩,⟨Z1514,Z5139,Z1514,Z1514⟩,⟨Z2430,Z6256,Z2430,Z2430⟩,⟨Z3173,(R (R Z6896 u70 70) u71 71),Z3173,Z3173⟩⟩,⟨⟨(R u80 Z826 80),Z4242,(R (R Z7716 u44 44) u108 108),(R u80 Z826 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5490 u86 86) u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2621,Z6556,Z2621,Z2621⟩,⟨Z3279,(R (R (R Z7021 u44 44) u70 70) u108 108),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3519,(R (R (R Z7157 u44 44) u71 71) u108 108),(R u65 Z28 65)⟩,⟨Z1114,Z4520,(R (R Z7819 u44 44) u108 108),Z1114⟩,⟨(R u57 Z2067 57),(R Z5853 u120 120),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2819,(R (R Z6721 u68 68) u70 70),Z2819,Z2819⟩⟩,⟨⟨Z491,Z3750,Z7284,Z491⟩,⟨(R u27 Z1396 27),Z4704,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2320 101),(R Z6100 u70 70),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2977 121),(R Z6844 u68 68),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z688,(R Z4082 u36 36),(R (R Z7524 u44 44) u108 108),Z688⟩,⟨Z1538,(R Z5179 u120 120),Z1538,Z1538⟩,⟨(R (R Z2482 u104 104) u108 108),Z6366,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3196,(R (R Z6924 u70 70) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R Z907 u2 2),Z4308,(R Z7742 u104 104),(R Z907 u2 2)⟩,⟨(R Z1788 u36 36),Z5599,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2652,Z6580,Z2652,Z2652⟩,⟨Z3306,(R Z7039 u71 71),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3591,Z7179,(R u1 Z100 1)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R Z4564 u36 36),Z7835,(R u88 (R u72 Z1244 72) 88)⟩,⟨Z2126,(R Z5965 u68 68),Z2126,Z2126⟩,⟨Z2864,(R (R (R Z6740 u68 68) u71 71) u104 104),Z2864,Z2864⟩⟩,⟨⟨(R u27 Z531 27),Z3792,Z7343,(R u27 Z531 27)⟩,⟨(R u91 Z1430 91),(R Z4917 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2355 u38 38),(R Z6148 u71 71),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3073 u44 44),(R (R Z6861 u68 68) u104 104),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z735,Z4142,(R Z7544 u104 104),Z735⟩,⟨(R u27 Z1570 27),(R Z5363 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2560,Z6394,Z2560,Z2560⟩,⟨Z3219,(R Z6983 u70 70),Z3219,Z3219⟩⟩,⟨⟨Z936,(R Z4350 u86 86),Z7758,Z936⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5667 u36 36),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2688,(R Z6625 u104 104),Z2688,Z2688⟩,⟨Z3337,(R (R (R Z7061 u44 44) u71 71) u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z3637,Z7242,(R (R Z321 u5 5) u8 8)⟩,⟨Z1329,Z4616,Z1329,Z1329⟩,⟨(R Z2165 u108 108),(R Z6009 u68 68),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u57 Z2926 57),(R Z6762 u68 68),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3837,Z7368,(R (R Z590 u16 16) u44 44)⟩,⟨(R Z1498 u85 85),(R Z5091 u86 86),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2388,Z6199,Z2388,Z2388⟩,⟨(R u57 Z3112 57),(R Z6877 u68 68),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 Z806 80),Z4180,Z7566,(R u80 Z806 80)⟩,⟨(R (R Z1630 u16 16) u24 24),(R (R Z5439 u86 86) u120 120),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨Z2583,Z6523,Z2583,Z2583⟩,⟨Z3263,(R Z7004 u70 70),Z3263,Z3263⟩⟩,⟨⟨Z1005,(R Z4408 u120 120),(R (R Z7778 u44 44) u108 108),Z1005⟩,⟨(R u101 Z1895 101),(R Z5748 u120 120),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6657,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3386,(R Z7119 u71 71),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3465,(R Z7144 u71 71),(R u1 Z16 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4486,(R Z7804 u104 104),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1972 37),(R (R Z5783 u36 36) u120 120),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2800 u120 120),Z6697,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z460,Z3708,(R Z7271 u104 104),Z460⟩,⟨(R u91 Z1381 91),Z4676,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2285 37),(R Z6067 u70 70),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2949 57),(R Z6805 u68 68),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z665,Z3884,Z7394,Z665⟩,⟨Z1518,(R Z5148 u36 36),Z1518,Z1518⟩,⟨Z2434,(R (R Z6267 u44 44) u108 108),Z2434,Z2434⟩,⟨Z3179,(R Z6901 u70 70),Z3179,Z3179⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4262,Z7721,(R u21 (R u1 Z849 1) 21)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5503 u86 86) u120 120),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2630,Z6563,Z2630,Z2630⟩,⟨Z3283,(R Z7025 u70 70),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3539,(R Z7161 u71 71),(R u65 Z32 65)⟩,⟨(R u21 Z1161 21),Z4532,(R (R Z7823 u44 44) u108 108),(R u21 Z1161 21)⟩,⟨(R u57 Z2083 57),(R Z5869 u120 120),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2830,(R (R Z6725 u68 68) u70 70),Z2830,Z2830⟩⟩,⟨⟨Z506,Z3758,Z7289,Z506⟩,⟨(R u27 Z1400 27),(R Z4714 u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2332,(R Z6116 u71 71),Z2332,Z2332⟩,⟨(R u121 Z2981 121),(R (R (R Z6849 u44 44) u68 68) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 Z698 80),(R Z4106 u120 120),Z7529,(R u80 Z698 80)⟩,⟨(R Z1548 u86 86),(R Z5187 u120 120),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u121 Z2516 121),(R Z6372 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3200,(R Z6928 u70 70),Z3200,Z3200⟩⟩,⟨⟨Z913,(R Z4322 u86 86),(R Z7746 u104 104),Z913⟩,⟨Z1799,(R Z5608 u36 36),Z1799,Z1799⟩,⟨Z2660,Z6600,Z2660,Z2660⟩,⟨Z3313,(R (R Z7045 u71 71) u104 104),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3602,Z7184,(R (R Z139 u68 68) u71 71)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4574 u36 36) u120 120),Z7840,(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2139 u44 44),(R Z5986 u68 68),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨Z2871,(R (R Z6744 u68 68) u71 71),Z2871,Z2871⟩⟩,⟨⟨(R u91 Z548 91),Z3813,Z7349,(R u91 Z548 91)⟩,⟨(R u21 Z1455 21),(R (R Z5017 u36 36) u120 120),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2369,(R Z6156 u71 71),Z2369,Z2369⟩,⟨(R Z3077 u44 44),(R (R (R Z6865 u44 44) u68 68) u108 108),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z740,(R Z4150 u36 36),(R (R Z7548 u44 44) u108 108),Z740⟩,⟨(R u91 Z1586 91),(R (R Z5378 u36 36) u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2567,Z6495,Z2567,Z2567⟩,⟨Z3239,(R Z6990 u70 70),Z3239,Z3239⟩⟩,⟨⟨(R u27 Z945 27),(R Z4358 u86 86),Z7762,(R u27 Z945 27)⟩,⟨(R u37 Z1879 37),(R Z5703 u120 120),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2696 u120 120),(R (R Z6638 u44 44) u108 108),(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3352,(R Z7084 u71 71),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3644,(R Z7249 u104 104),(R Z326 u5 5)⟩,⟨Z1347,Z4638,Z1347,Z1347⟩,⟨(R Z2169 u108 108),(R Z6016 u68 68),(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u121 Z2932 121),(R Z6769 u68 68),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z618,Z3854,(R Z7373 u104 104),Z618⟩,⟨Z1502,(R Z5100 u86 86),Z1502,Z1502⟩,⟨Z2398,Z6217,Z2398,Z2398⟩,⟨(R u121 Z3137 121),(R Z6881 u68 68),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4188,Z7693,(R u80 (R u72 Z812 72) 80)⟩,⟨(R u88 Z1643 88),(R (R Z5450 u86 86) u120 120),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2587,Z6535,Z2587,Z2587⟩,⟨Z3267,(R Z7008 u70 70),Z3267,Z3267⟩⟩,⟨⟨(R u88 Z1016 88),Z4424,Z7783,(R u88 Z1016 88)⟩,⟨(R u101 Z1899 101),Z5752,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2738 101),Z6663,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3403,(R Z7126 u71 71),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,(R (R Z7148 u71 71) u104 104),(R u65 Z20 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z4500 u120 120),(R Z7808 u104 104),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1996 101),(R Z5813 u120 120),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2804 u86 86),Z6702,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z471,Z3718,(R (R Z7275 u44 44) u108 108),Z471⟩,⟨(R u91 Z1385 91),Z4684,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2296 37),(R (R (R Z6076 u44 44) u70 70) u108 108),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z2953 57),(R Z6835 u68 68),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z670,(R Z3959 u120 120),Z7513,Z670⟩,⟨Z1524,(R Z5154 u36 36),Z1524,Z1524⟩,⟨Z2443,Z6279,Z2443,Z2443⟩,⟨Z3184,(R (R (R Z6910 u44 44) u70 70) u108 108),Z3184,Z3184⟩⟩,⟨⟨Z884,(R Z4274 u36 36),(R (R Z7734 u44 44) u108 108),Z884⟩,⟨Z1759,(R Z5532 u36 36),Z1759,Z1759⟩,⟨Z2642,Z6567,Z2642,Z2642⟩,⟨Z3291,(R Z7029 u70 70),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3568,(R Z7166 u71 71),(R u65 Z70 65)⟩,⟨Z1168,Z4542,(R (R Z7827 u44 44) u108 108),Z1168⟩,⟨(R u121 Z2100 121),(R Z5875 u68 68),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2852,(R (R Z6729 u68 68) u70 70),Z2852,Z2852⟩⟩,⟨⟨Z510,Z3776,Z7309,Z510⟩,⟨(R u27 Z1404 27),Z4722,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2341,(R (R Z6137 u71 71) u104 104),Z2341,Z2341⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6853 u68 68),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z704,Z4122,Z7534,Z704⟩,⟨(R Z1552 u86 86),Z5191,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2541,Z6377,Z2541,Z2541⟩,⟨Z3204,(R Z6950 u70 70),Z3204,Z3204⟩⟩,⟨⟨Z925,(R Z4328 u86 86),(R (R Z7750 u44 44) u108 108),Z925⟩,⟨Z1812,(R Z5634 u120 120),Z1812,Z1812⟩,⟨(R Z2672 u36 36),(R (R (R Z6604 u44 44) u104 104) u108 108),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3317,(R Z7049 u71 71),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3615,Z7206,(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4582 u36 36),Z7845,(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2148,(R (R Z5997 u68 68) u104 104),Z2148,Z2148⟩,⟨(R Z2884 u24 24),(R Z6753 u68 68),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u91 Z557 91),Z3824,(R (R Z7355 u44 44) u108 108),(R u91 Z557 91)⟩,⟨(R u21 Z1467 21),Z5077,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2377,(R Z6166 u71 71),Z2377,Z2377⟩,⟨(R Z3099 u108 108),(R Z6869 u68 68),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z749 u16 16),Z4162,Z7552,(R Z749 u16 16)⟩,⟨(R u91 Z1596 91),Z5405,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2573,(R (R Z6508 u44 44) u108 108),Z2573,Z2573⟩,⟨Z3247,(R Z6996 u70 70),Z3247,Z3247⟩⟩,⟨⟨(R u91 Z977 91),(R Z4366 u86 86),Z7766,(R u91 Z977 91)⟩,⟨(R u37 Z1885 37),(R (R Z5713 u36 36) u120 120),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2700,(R (R Z6643 u44 44) u108 108),Z2700,Z2700⟩,⟨Z3373,(R (R (R Z7088 u44 44) u71 71) u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z415 1),Z3661,Z7253,(R u1 Z415 1)⟩,⟨Z1353,Z4652,Z1353,Z1353⟩,⟨(R Z2194 u44 44),(R Z6024 u68 68),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2937 121),(R Z6776 u68 68),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z630,Z3861,(R (R Z7377 u44 44) u108 108),Z630⟩,⟨Z1506,Z5120,Z1506,Z1506⟩,⟨Z2408,Z6222,Z2408,Z2408⟩,⟨(R u121 Z3144 121),(R (R Z6885 u70 70) u71 71),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 Z816 80),Z4204,(R (R Z7698 u44 44) u108 108),(R u80 Z816 80)⟩,⟨(R u88 (R u80 Z1649 80) 88),(R (R Z5460 u86 86) u120 120),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨Z2591,(R (R Z6541 u44 44) u108 108),Z2591,Z2591⟩,⟨Z3271,(R (R Z7012 u70 70) u104 104),Z3271,Z3271⟩⟩,⟨⟨(R u88 Z1028 88),Z4444,Z7787,(R u88 Z1028 88)⟩,⟨(R u101 Z1904 101),(R Z5759 u36 36),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2754,Z6673,Z2754,Z2754⟩,⟨Z3433,(R Z7132 u71 71),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3510,(R (R (R Z7153 u44 44) u71 71) u108 108),(R u65 Z24 65)⟩,⟨(R u21 Z1103 21),Z4512,(R Z7813 u104 104),(R u21 Z1103 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5849 u120 120),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2810,(R (R Z6714 u68 68) u70 70),Z2810,Z2810⟩⟩,⟨⟨(R Z480 u2 2),Z3724,Z7279,(R Z480 u2 2)⟩,⟨(R u91 Z1390 91),Z4692,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2311 101),(R Z6085 u70 70),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2973 121),(R (R Z6840 u68 68) u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z678,Z4058,Z7519,Z678⟩,⟨Z1530,(R Z5174 u120 120),Z1530,Z1530⟩,⟨Z2464,Z6358,Z2464,Z2464⟩,⟨Z3192,(R Z6916 u70 70),Z3192,Z3192⟩⟩,⟨⟨Z898,Z4292,Z7738,Z898⟩,⟨Z1763,Z5569,Z1763,Z1763⟩,⟨Z2647,(R (R Z6573 u44 44) u108 108),Z2647,Z2647⟩,⟨Z3297,(R Z7034 u70 70),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3575,(R Z7171 u71 71),(R u1 Z90 1)⟩,⟨(R (R Z1200 u71 71) u85 85),Z4550,(R (R Z7831 u44 44) u108 108),(R (R Z1200 u71 71) u85 85)⟩,⟨Z2112,(R (R Z5956 u68 68) u70 70),Z2112,Z2112⟩,⟨(R Z2856 u120 120),(R (R Z6734 u68 68) u71 71),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3784,(R (R Z7313 u44 44) u108 108),(R u27 Z518 27)⟩,⟨(R u91 Z1424 91),Z4730,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2350 u38 38),(R (R (R Z6142 u44 44) u71 71) u108 108),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6857 u68 68) u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u80 Z713 80),(R Z4132 u86 86),(R Z7540 u104 104),(R u80 Z713 80)⟩,⟨(R u27 Z1559 27),Z5295,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2553,Z6386,Z2553,Z2553⟩,⟨Z3208,(R Z6954 u70 70),Z3208,Z3208⟩⟩,⟨⟨(R Z932 u86 86),(R Z4338 u86 86),Z7754,(R Z932 u86 86)⟩,⟨Z1817,(R Z5648 u120 120),Z1817,Z1817⟩,⟨Z2681,(R Z6617 u104 104),Z2681,Z2681⟩,⟨Z3325,(R Z7057 u71 71),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3620,Z7213,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1318,Z4598,Z7851,Z1318⟩,⟨Z2161,(R (R (R Z6002 u44 44) u68 68) u108 108),Z2161,Z2161⟩,⟨(R u57 Z2918 57),(R Z6758 u68 68),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z567,Z3829,Z7360,Z567⟩,⟨Z1489,(R Z5084 u120 120),Z1489,Z1489⟩,⟨Z2381,Z6194,Z2381,Z2381⟩,⟨(R Z3103 u108 108),(R Z6873 u68 68),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4174 u120 120),Z7558,(R u80 Z757 80)⟩,⟨Z1606,(R Z5431 u86 86),Z1606,Z1606⟩,⟨Z2579,Z6517,Z2579,Z2579⟩,⟨Z3258,(R Z7000 u70 70),Z3258,Z3258⟩⟩,⟨⟨Z989,Z4378,(R Z7771 u104 104),Z989⟩,⟨(R u101 Z1891 101),Z5735,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2712 37),(R (R Z6647 u44 44) u108 108),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3380,(R Z7092 u71 71),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z434 65),Z3670,Z7261,(R u65 Z434 65)⟩,⟨Z1357,Z4662,Z1357,Z1357⟩,⟨(R Z2217 u108 108),(R (R Z6031 u70 70) u71 71),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2941 121),(R Z6797 u68 68),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z639 u5 5),Z3868,(R (R Z7381 u44 44) u108 108),(R Z639 u5 5)⟩,⟨Z1510,(R Z5128 u36 36),Z1510,Z1510⟩,⟨Z2416,Z6230,Z2416,Z2416⟩,⟨Z3158,(R (R Z6892 u70 70) u71 71),Z3158,Z3158⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4220,(R (R Z7712 u44 44) u108 108),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z5467 u36 36) u86 86),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2597,Z6546,Z2597,Z2597⟩,⟨Z3275,(R (R (R Z7017 u44 44) u70 70) u108 108),Z3275,Z3275⟩⟩,⟨⟨(R u21 Z1043 21),(R Z4456 u120 120),Z7792,(R u21 Z1043 21)⟩,⟨Z1958,(R (R Z5770 u36 36) u120 120),Z1958,Z1958⟩,⟨Z2768,Z6682,Z2768,Z2768⟩,⟨Z3439,(R Z7136 u71 71),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3447,(R Z7141 u71 71),(R u1 Z10 1)⟩,⟨(R u21 Z1053 21),(R Z4474 u36 36),(R (R (R Z7801 u44 44) u104 104) u108 108),(R u21 Z1053 21)⟩,⟨(R u37 Z1969 37),(R Z5776 u36 36),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2778 u38 38),Z6694,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z450 65),Z3694,(R Z7267 u104 104),(R u65 Z450 65)⟩,⟨(R u91 Z1378 91),Z4670,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2278 37),(R Z6062 u70 70),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2946,(R Z6802 u68 68),Z2946,Z2946⟩⟩,⟨⟨Z650,Z3880,Z7387,Z650⟩,⟨Z1515,Z5141,Z1515,Z1515⟩,⟨Z2431,(R Z6261 u104 104),Z2431,Z2431⟩,⟨Z3174,(R (R Z6897 u70 70) u71 71),Z3174,Z3174⟩⟩,⟨⟨Z830,Z4246,(R (R Z7717 u44 44) u108 108),Z830⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5491 u86 86),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2623,Z6558,Z2623,Z2623⟩,⟨Z3280,(R Z7022 u70 70),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3521,(R Z7158 u71 71),(R u65 Z29 65)⟩,⟨Z1115,Z4526,(R (R Z7820 u44 44) u108 108),Z1115⟩,⟨(R u57 Z2070 57),Z5854,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2821,(R (R Z6722 u68 68) u70 70),Z2821,Z2821⟩⟩,⟨⟨Z497,Z3752,Z7286,Z497⟩,⟨(R u27 Z1397 27),Z4708,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2322 101),(R Z6102 u71 71),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2978 121),(R Z6845 u68 68),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z689,(R Z4084 u36 36),Z7525,Z689⟩,⟨Z1539,Z5180,Z1539,Z1539⟩,⟨(R u57 Z2490 57),Z6368,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3197,(R (R (R Z6925 u44 44) u70 70) u108 108),Z3197,Z3197⟩⟩,⟨⟨(R Z908 u2 2),(R Z4314 u86 86),(R Z7743 u104 104),(R Z908 u2 2)⟩,⟨(R Z1789 u36 36),Z5601,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2654,Z6584,Z2654,Z2654⟩,⟨Z3309,(R Z7042 u71 71),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3593,(R Z7180 u104 104),(R u1 Z101 1)⟩,⟨(R (R u88 (R Z1249 u86 86) 88) u120 120),(R Z4568 u36 36),Z7837,(R (R u88 (R Z1249 u86 86) 88) u120 120)⟩,⟨Z2134,(R Z5966 u68 68),Z2134,Z2134⟩,⟨Z2865,(R (R (R (R Z6741 u44 44) u68 68) u71 71) u108 108),Z2865,Z2865⟩⟩,⟨⟨(R u91 Z541 91),Z3799,Z7344,(R u91 Z541 91)⟩,⟨Z1446,Z4980,Z1446,Z1446⟩,⟨Z2358,(R Z6150 u71 71),Z2358,Z2358⟩,⟨Z3074,(R (R Z6862 u68 68) u104 104),Z3074,Z3074⟩⟩,⟨⟨Z737,Z4144,(R Z7545 u104 104),Z737⟩,⟨(R u27 Z1571 27),(R Z5373 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2562,Z6398,Z2562,Z2562⟩,⟨Z3233,(R (R (R Z6985 u44 44) u70 70) u108 108),Z3233,Z3233⟩⟩,⟨⟨(R u27 Z938 27),(R (R Z4354 u86 86) u120 120),Z7759,(R u27 Z938 27)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R Z5668 u36 36) u120 120),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2693,(R Z6627 u104 104),Z2693,Z2693⟩,⟨Z3339,(R Z7063 u71 71),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z3639,Z7244,(R (R Z322 u5 5) u8 8)⟩,⟨Z1330,Z4620,Z1330,Z1330⟩,⟨(R Z2166 u108 108),(R Z6010 u68 68),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2929 57),(R Z6763 u68 68),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u80 Z592 80),Z3839,(R (R (R Z7370 u44 44) u104 104) u108 108),(R u80 Z592 80)⟩,⟨(R Z1499 u85 85),(R (R Z5092 u36 36) u86 86),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2389,(R Z6201 u104 104),Z2389,Z2389⟩,⟨(R u57 Z3118 57),(R Z6878 u68 68),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4182,Z7688,(R u80 (R u72 Z808 72) 80)⟩,⟨(R (R Z1631 u16 16) u24 24),(R Z5441 u86 86),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨Z2584,Z6524,Z2584,Z2584⟩,⟨Z3264,(R Z7005 u70 70),Z3264,Z3264⟩⟩,⟨⟨Z1009,Z4412,(R (R Z7779 u44 44) u108 108),Z1009⟩,⟨(R u101 Z1896 101),(R Z5749 u120 120),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2729 101),Z6658,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3388,(R (R (R Z7121 u44 44) u71 71) u108 108),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3488,(R (R (R (R Z7145 u44 44) u71 71) u104 104) u108 108),(R u1 Z17 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4488,(R Z7805 u104 104),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1973 37),(R (R Z5784 u36 36) u120 120),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R (R Z2801 u86 86) u120 120),Z6698,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨Z462,Z3712,(R (R Z7272 u44 44) u108 108),Z462⟩,⟨(R u91 Z1382 91),(R Z4678 u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2290 37),(R (R (R Z6073 u44 44) u70 70) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2950 57),(R Z6829 u68 68),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z666,Z3891,Z7395,Z666⟩,⟨Z1519,(R Z5150 u36 36),Z1519,Z1519⟩,⟨Z2435,(R (R Z6268 u44 44) u108 108),Z2435,Z2435⟩,⟨Z3180,(R Z6906 u70 70),Z3180,Z3180⟩⟩,⟨⟨(R u65 Z859 65),Z4266,Z7727,(R u65 Z859 65)⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R Z5504 u86 86) u120 120),(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨Z2632,Z6564,Z2632,Z2632⟩,⟨Z3284,(R Z7026 u70 70),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3563,(R Z7162 u71 71),(R u65 Z33 65)⟩,⟨(R u21 Z1162 21),Z4536,(R (R Z7824 u44 44) u108 108),(R u21 Z1162 21)⟩,⟨Z2086,(R Z5870 u120 120),Z2086,Z2086⟩,⟨Z2847,(R (R Z6726 u68 68) u70 70),Z2847,Z2847⟩⟩,⟨⟨Z507,Z3762,Z7290,Z507⟩,⟨(R u27 Z1401 27),(R Z4716 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2333,(R Z6126 u71 71),Z2333,Z2333⟩,⟨(R u121 Z2982 121),(R Z6850 u68 68),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 Z700 80),(R Z4108 u120 120),Z7530,(R u80 Z700 80)⟩,⟨Z1549,(R Z5188 u120 120),Z1549,Z1549⟩,⟨(R u121 Z2525 121),(R (R Z6373 u44 44) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3201,(R Z6931 u70 70),Z3201,Z3201⟩⟩,⟨⟨Z918,(R Z4324 u86 86),(R Z7747 u104 104),Z918⟩,⟨Z1801,(R Z5610 u36 36),Z1801,Z1801⟩,⟨Z2662,(R (R (R Z6601 u44 44) u104 104) u108 108),Z2662,Z2662⟩,⟨(R Z3314 u120 120),(R (R (R Z7046 u44 44) u71 71) u108 108),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3603,Z7185,(R (R Z162 u2 2) u8 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4576 u36 36) u120 120),Z7841,(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2140 u44 44),(R Z5993 u68 68),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2873,(R (R Z6745 u68 68) u71 71),Z2873,Z2873⟩⟩,⟨⟨(R u91 Z550 91),Z3816,Z7351,(R u91 Z550 91)⟩,⟨(R u21 Z1456 21),Z5039,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2371,(R Z6158 u71 71),Z2371,Z2371⟩,⟨Z3089,(R (R (R Z6866 u44 44) u68 68) u108 108),Z3089,Z3089⟩⟩,⟨⟨Z742,(R Z4152 u36 36),(R (R Z7549 u44 44) u108 108),Z742⟩,⟨(R u91 Z1590 91),(R Z5379 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2568,(R (R Z6505 u44 44) u108 108),Z2568,Z2568⟩,⟨Z3240,(R (R Z6993 u70 70) u104 104),Z3240,Z3240⟩⟩,⟨⟨(R u27 Z954 27),(R Z4360 u86 86),Z7763,(R u27 Z954 27)⟩,⟨(R u37 Z1880 37),(R Z5704 u120 120),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2697,(R (R Z6639 u44 44) u108 108),Z2697,Z2697⟩,⟨Z3353,(R Z7085 u71 71),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z406,Z3645,(R (R Z7250 u44 44) u108 108),Z406⟩,⟨Z1350,Z4642,Z1350,Z1350⟩,⟨Z2170,(R Z6018 u68 68),Z2170,Z2170⟩,⟨(R u121 Z2933 121),(R (R Z6771 u68 68) u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z619,Z3858,(R Z7374 u104 104),Z619⟩,⟨Z1503,Z5115,Z1503,Z1503⟩,⟨Z2403,Z6218,Z2403,Z2403⟩,⟨(R u121 Z3138 121),(R Z6882 u68 68),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 Z813 80),Z4190,Z7694,(R u80 Z813 80)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R Z5452 u86 86),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨Z2588,Z6536,Z2588,Z2588⟩,⟨Z3268,(R (R (R (R Z7009 u44 44) u70 70) u104 104) u108 108),Z3268,Z3268⟩⟩,⟨⟨Z1019,Z4428,Z7784,Z1019⟩,⟨(R u101 Z1901 101),(R Z5754 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2740 101),Z6669,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3415,(R Z7128 u71 71),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,(R (R Z7150 u71 71) u104 104),(R u65 Z21 65)⟩,⟨(R u21 Z1100 21),Z4502,(R Z7810 u104 104),(R u21 Z1100 21)⟩,⟨(R u101 Z1998 101),Z5840,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R (R Z2805 u86 86) u120 120),Z6708,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨Z472,Z3719,(R (R Z7276 u44 44) u108 108),Z472⟩,⟨(R u91 Z1387 91),Z4686,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2304 101),(R Z6081 u70 70),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2954 57),(R Z6836 u68 68),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z671,Z4050,(R (R Z7515 u44 44) u108 108),Z671⟩,⟨Z1525,(R Z5155 u36 36),Z1525,Z1525⟩,⟨Z2449,Z6282,Z2449,Z2449⟩,⟨Z3186,(R Z6911 u70 70),Z3186,Z3186⟩⟩,⟨⟨Z887,(R Z4276 u36 36),Z7735,Z887⟩,⟨Z1760,(R Z5544 u36 36),Z1760,Z1760⟩,⟨Z2644,Z6568,Z2644,Z2644⟩,⟨Z3293,(R Z7030 u70 70),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3569,(R Z7167 u71 71),(R u65 Z71 65)⟩,⟨(R Z1173 u24 24),Z4544,(R (R Z7828 u44 44) u108 108),(R Z1173 u24 24)⟩,⟨(R u121 Z2102 121),Z5887,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2853 u120 120),(R (R Z6730 u68 68) u70 70),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z511,Z3778,Z7310,Z511⟩,⟨(R u91 Z1421 91),Z4724,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2342,(R (R Z6138 u71 71) u104 104),Z2342,Z2342⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6854 u68 68),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z707,Z4126,Z7536,Z707⟩,⟨Z1553,Z5192,Z1553,Z1553⟩,⟨Z2547,Z6378,Z2547,Z2547⟩,⟨Z3205,(R (R Z6951 u70 70) u104 104),Z3205,Z3205⟩⟩,⟨⟨Z929,(R (R Z4330 u36 36) u86 86),(R (R Z7751 u44 44) u108 108),Z929⟩,⟨Z1813,Z5635,Z1813,Z1813⟩,⟨(R Z2673 u36 36),(R Z6605 u104 104),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3319,(R Z7050 u71 71),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3616,(R Z7207 u104 104),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4584 u36 36),Z7846,(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2150,(R (R Z5998 u68 68) u104 104),Z2150,Z2150⟩,⟨(R u57 Z2915 57),(R Z6754 u68 68),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z558 91),Z3825,Z7356,(R u91 Z558 91)⟩,⟨Z1470,(R Z5078 u36 36),Z1470,Z1470⟩,⟨Z2378,(R Z6168 u71 71),Z2378,Z2378⟩,⟨Z3100,(R Z6870 u68 68),Z3100,Z3100⟩⟩,⟨⟨(R u80 Z751 80),Z4164,Z7554,(R u80 Z751 80)⟩,⟨(R u91 Z1597 91),(R Z5408 u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2574,Z6510,Z2574,Z2574⟩,⟨Z3251,(R Z6997 u70 70),Z3251,Z3251⟩⟩,⟨⟨(R u91 Z980 91),(R Z4367 u86 86),Z7767,(R u91 Z980 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5714 u36 36),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u37 Z2703 37),(R (R Z6644 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3375,(R Z7089 u71 71),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z417 1),Z3663,Z7254,(R u1 Z417 1)⟩,⟨Z1354,(R Z4658 u120 120),Z1354,Z1354⟩,⟨Z2207,(R Z6028 u68 68),Z2207,Z2207⟩,⟨(R u121 Z2938 121),(R Z6777 u68 68),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z631,Z3862,(R (R Z7378 u44 44) u108 108),Z631⟩,⟨Z1507,(R Z5123 u120 120),Z1507,Z1507⟩,⟨Z2409,Z6223,Z2409,Z2409⟩,⟨(R u121 Z3149 121),(R (R Z6887 u70 70) u71 71),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4206,Z7699,(R u80 (R u72 Z817 72) 80)⟩,⟨(R u80 Z1651 80),(R Z5462 u86 86),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2592,(R (R Z6542 u44 44) u108 108),Z2592,Z2592⟩,⟨Z3272,(R (R Z7014 u70 70) u104 104),Z3272,Z3272⟩⟩,⟨⟨Z1030,Z4446,Z7788,Z1030⟩,⟨(R u101 Z1936 101),(R Z5760 u36 36),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2757,Z6674,Z2757,Z2757⟩,⟨Z3434,(R Z7133 u71 71),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3512,(R (R (R Z7154 u44 44) u71 71) u108 108),(R u65 Z25 65)⟩,⟨(R u21 Z1104 21),(R Z4514 u36 36),(R Z7814 u104 104),(R u21 Z1104 21)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z5850,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2811,(R (R Z6715 u68 68) u70 70),Z2811,Z2811⟩⟩,⟨⟨(R Z484 u2 2),Z3743,Z7280,(R Z484 u2 2)⟩,⟨(R u91 Z1393 91),(R Z4696 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2313 101),(R Z6087 u70 70),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2974 121),(R (R (R Z6841 u44 44) u68 68) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z679,(R Z4062 u86 86),Z7520,Z679⟩,⟨Z1532,Z5175,Z1532,Z1532⟩,⟨(R u80 Z2465 80),Z6359,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3193,(R Z6921 u70 70),Z3193,Z3193⟩⟩,⟨⟨Z901,Z4296,Z7739,Z901⟩,⟨Z1765,Z5587,Z1765,Z1765⟩,⟨Z2648,(R (R Z6574 u44 44) u108 108),Z2648,Z2648⟩,⟨Z3300,(R Z7035 u70 70),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3577,(R Z7172 u71 71),(R u1 Z91 1)⟩,⟨(R u88 Z1232 88),Z4552,(R (R Z7832 u44 44) u108 108),(R u88 Z1232 88)⟩,⟨Z2117,(R (R Z5958 u68 68) u71 71),Z2117,Z2117⟩,⟨(R Z2857 u120 120),(R (R Z6737 u68 68) u71 71),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u27 Z520 27),Z3786,Z7314,(R u27 Z520 27)⟩,⟨(R u91 Z1427 91),Z4732,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2351 u38 38),(R (R (R Z6143 u44 44) u71 71) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6858 u68 68) u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z716,Z4134,(R Z7541 u104 104),Z716⟩,⟨(R u27 Z1560 27),(R Z5309 u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2554,Z6389,Z2554,Z2554⟩,⟨Z3209,(R Z6957 u70 70),Z3209,Z3209⟩⟩,⟨⟨Z933,(R Z4342 u86 86),Z7755,Z933⟩,⟨Z1847,(R Z5649 u120 120),Z1847,Z1847⟩,⟨Z2682,(R Z6619 u104 104),Z2682,Z2682⟩,⟨Z3326,(R Z7058 u71 71),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),Z3632,Z7238,(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨Z1324,(R Z4608 u120 120),Z7852,Z1324⟩,⟨Z2162,(R (R (R Z6004 u44 44) u68 68) u108 108),Z2162,Z2162⟩,⟨(R u57 Z2921 57),(R Z6759 u68 68),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z579,Z3830,Z7361,Z579⟩,⟨(R Z1494 u85 85),Z5085,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2382,Z6195,Z2382,Z2382⟩,⟨Z3105,(R Z6874 u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u80 Z760 80),(R Z4175 u120 120),Z7559,(R u80 Z760 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5432 u86 86),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2580,Z6518,Z2580,Z2580⟩,⟨Z3259,(R (R Z7001 u70 70) u104 104),Z3259,Z3259⟩⟩,⟨⟨Z992,(R Z4384 u36 36),(R Z7775 u104 104),Z992⟩,⟨(R u101 Z1892 101),Z5736,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 Z2714 37),(R (R Z6648 u44 44) u108 108),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3382,(R Z7093 u71 71),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z437 65),Z3689,Z7263,(R u65 Z437 65)⟩,⟨Z1358,Z4663,Z1358,Z1358⟩,⟨(R Z2219 u108 108),(R Z6045 u70 70),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2942 121),(R (R Z6798 u68 68) u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z640 u5 5),Z3874,(R (R Z7382 u44 44) u108 108),(R Z640 u5 5)⟩,⟨Z1511,(R Z5134 u120 120),Z1511,Z1511⟩,⟨Z2418,Z6238,Z2418,Z2418⟩,⟨Z3160,(R (R (R Z6893 u70 70) u71 71) u104 104),Z3160,Z3160⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4226,(R (R Z7713 u44 44) u108 108),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R (R Z5469 u36 36) u86 86) u120 120),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2600,Z6550,Z2600,Z2600⟩,⟨Z3276,(R (R (R Z7018 u44 44) u70 70) u108 108),Z3276,Z3276⟩⟩,⟨⟨(R u21 Z1044 21),Z4464,(R (R (R Z7797 u44 44) u104 104) u108 108),(R u21 Z1044 21)⟩,⟨(R u37 Z1959 37),(R Z5771 u36 36),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2771,Z6688,Z2771,Z2771⟩,⟨Z3441,(R (R Z7137 u71 71) u104 104),Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3460,(R Z7142 u71 71),(R u1 Z11 1)⟩,⟨(R u21 Z1055 21),(R Z4476 u36 36),(R (R (R Z7802 u44 44) u104 104) u108 108),(R u21 Z1055 21)⟩,⟨(R u37 Z1970 37),(R (R Z5779 u36 36) u120 120),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2784,Z6695,Z2784,Z2784⟩⟩,⟨⟨Z455,Z3696,(R Z7268 u104 104),Z455⟩,⟨(R u91 Z1379 91),Z4672,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2281 37),(R Z6063 u70 70),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2947 57),(R Z6803 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z656,Z3881,Z7388,Z656⟩,⟨Z1516,(R Z5144 u120 120),Z1516,Z1516⟩,⟨Z2432,(R (R Z6265 u44 44) u108 108),Z2432,Z2432⟩,⟨Z3175,(R (R Z6899 u70 70) u71 71),Z3175,Z3175⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4250,Z7719,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5492 u86 86),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2626,Z6561,Z2626,Z2626⟩,⟨Z3281,(R Z7023 u70 70),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3524,(R Z7159 u71 71),(R u65 Z30 65)⟩,⟨Z1148,Z4528,(R (R Z7821 u44 44) u108 108),Z1148⟩,⟨(R u57 Z2074 57),(R Z5857 u120 120),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2827,(R (R (R Z6723 u68 68) u70 70) u104 104),Z2827,Z2827⟩⟩,⟨⟨Z501,Z3756,Z7287,Z501⟩,⟨(R u27 Z1398 27),(R Z4710 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2329,(R Z6106 u71 71),Z2329,Z2329⟩,⟨(R u121 Z2979 121),(R Z6846 u68 68),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z690,Z4094,Z7526,Z690⟩,⟨Z1545,(R Z5183 u120 120),Z1545,Z1545⟩,⟨(R u57 Z2493 57),(R Z6369 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3198,(R Z6926 u70 70),Z3198,Z3198⟩⟩,⟨⟨(R Z909 u2 2),(R Z4318 u86 86),(R Z7744 u104 104),(R Z909 u2 2)⟩,⟨Z1791,(R Z5604 u120 120),Z1791,Z1791⟩,⟨Z2656,Z6588,Z2656,Z2656⟩,⟨(R Z3311 u120 120),(R Z7043 u71 71),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3596,(R (R Z7181 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z1254,(R Z4570 u36 36),Z7838,Z1254⟩,⟨Z2135,(R Z5973 u68 68),Z2135,Z2135⟩,⟨Z2867,(R (R Z6742 u68 68) u71 71),Z2867,Z2867⟩⟩,⟨⟨(R u91 Z544 91),Z3810,(R (R Z7346 u44 44) u108 108),(R u91 Z544 91)⟩,⟨Z1447,(R Z4981 u36 36),Z1447,Z1447⟩,⟨Z2367,(R Z6152 u71 71),Z2367,Z2367⟩,⟨(R Z3075 u44 44),(R (R (R Z6863 u44 44) u68 68) u108 108),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z738,Z4146,(R (R Z7546 u44 44) u108 108),Z738⟩,⟨(R u91 Z1580 91),(R Z5376 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2563,Z6399,Z2563,Z2563⟩,⟨Z3234,(R Z6986 u70 70),Z3234,Z3234⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4355 u86 86) u120 120),Z7760,(R u27 Z941 27)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),(R Z5689 u120 120),(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,⟨(R Z2694 u120 120),(R Z6628 u104 104),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3341,(R Z7064 u71 71),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z3641,Z7245,(R (R Z323 u5 5) u8 8)⟩,⟨Z1344,Z4626,Z1344,Z1344⟩,⟨(R Z2167 u108 108),(R Z6012 u68 68),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u121 Z2930 121),(R Z6765 u68 68),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u80 Z603 80),Z3840,(R Z7371 u104 104),(R u80 Z603 80)⟩,⟨Z1500,(R (R Z5098 u86 86) u120 120),Z1500,Z1500⟩,⟨Z2392,(R (R Z6205 u44 44) u108 108),Z2392,Z2392⟩,⟨(R u121 Z3132 121),(R Z6879 u68 68),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 Z810 80),Z4184,(R (R Z7690 u44 44) u108 108),(R u80 Z810 80)⟩,⟨(R (R Z1632 u16 16) u24 24),(R Z5443 u86 86),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨Z2585,Z6526,Z2585,Z2585⟩,⟨Z3265,(R Z7006 u70 70),Z3265,Z3265⟩⟩,⟨⟨(R Z1011 u24 24),Z4414,(R (R Z7780 u44 44) u108 108),(R Z1011 u24 24)⟩,⟨(R u101 Z1897 101),Z5750,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u101 Z2732 101),Z6659,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3390,(R Z7122 u71 71),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3489,(R (R Z7146 u71 71) u104 104),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4490,(R Z7806 u104 104),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1974 37),(R (R Z5785 u36 36) u120 120),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R Z2802 u86 86) u120 120),Z6699,(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩⟩,⟨⟨Z463,Z3713,(R (R Z7273 u44 44) u108 108),Z463⟩,⟨(R u91 Z1383 91),(R Z4680 u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2291 37),(R (R (R Z6074 u44 44) u70 70) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2951 57),(R (R (R Z6832 u44 44) u68 68) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z668,(R Z3915 u86 86),Z7397,Z668⟩,⟨Z1520,(R Z5151 u36 36),Z1520,Z1520⟩,⟨Z2437,Z6277,Z2437,Z2437⟩,⟨Z3181,(R Z6907 u70 70),Z3181,Z3181⟩⟩,⟨⟨(R u65 Z866 65),Z4270,Z7728,(R u65 Z866 65)⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R Z5505 u86 86) u120 120),(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨Z2639,Z6565,Z2639,Z2639⟩,⟨Z3285,(R Z7027 u70 70),Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3564,(R Z7163 u71 71),(R u65 Z34 65)⟩,⟨(R u21 Z1164 21),(R Z4538 u120 120),(R (R Z7825 u44 44) u108 108),(R u21 Z1164 21)⟩,⟨(R u121 Z2093 121),(R Z5871 u120 120),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2849,(R (R Z6727 u68 68) u70 70),Z2849,Z2849⟩⟩,⟨⟨Z508,Z3763,Z7291,Z508⟩,⟨(R u27 Z1402 27),(R Z4718 u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2335,(R Z6130 u71 71),Z2335,Z2335⟩,⟨Z2999,(R Z6851 u68 68),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z701 80),Z4114,(R (R Z7532 u44 44) u108 108),(R u80 Z701 80)⟩,⟨(R Z1550 u86 86),(R Z5189 u120 120),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u121 Z2529 121),(R (R Z6374 u44 44) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3202,(R Z6948 u70 70),Z3202,Z3202⟩⟩,⟨⟨Z923,(R Z4326 u86 86),(R (R Z7748 u44 44) u108 108),Z923⟩,⟨Z1808,(R Z5612 u36 36),Z1808,Z1808⟩,⟨Z2665,(R (R (R Z6602 u44 44) u104 104) u108 108),Z2665,Z2665⟩,⟨(R Z3315 u120 120),(R Z7047 u71 71),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3613,Z7187,(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4578 u36 36),Z7842,(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2141 u44 44),(R Z5994 u68 68),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2876,(R (R Z6747 u68 68) u71 71),Z2876,Z2876⟩⟩,⟨⟨(R u91 Z554 91),Z3817,Z7353,(R u91 Z554 91)⟩,⟨Z1457,(R Z5053 u120 120),Z1457,Z1457⟩,⟨Z2374,(R Z6160 u71 71),Z2374,Z2374⟩,⟨Z3093,(R (R (R Z6867 u44 44) u68 68) u108 108),Z3093,Z3093⟩⟩,⟨⟨Z744,Z4154,(R (R Z7550 u44 44) u108 108),Z744⟩,⟨(R u91 Z1591 91),Z5403,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2570,(R (R Z6506 u44 44) u108 108),Z2570,Z2570⟩,⟨Z3245,(R (R (R Z6994 u44 44) u70 70) u108 108),Z3245,Z3245⟩⟩,⟨⟨(R u91 Z967 91),(R Z4362 u86 86),Z7764,(R u91 Z967 91)⟩,⟨(R u37 Z1882 37),(R Z5708 u36 36),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2698 u120 120),(R (R Z6641 u44 44) u108 108),(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3359,(R Z7086 u71 71),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z408 1),Z3649,Z7251,(R u1 Z408 1)⟩,⟨Z1351,Z4650,Z1351,Z1351⟩,⟨Z2181,(R Z6020 u68 68),Z2181,Z2181⟩,⟨(R u121 Z2934 121),(R (R (R Z6772 u44 44) u68 68) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z621,Z3859,(R Z7375 u104 104),Z621⟩,⟨Z1504,Z5116,Z1504,Z1504⟩,⟨Z2404,Z6219,Z2404,Z2404⟩,⟨(R u121 Z3142 121),(R Z6883 u68 68),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R Z4194 u86 86),Z7695,(R u80 (R u72 Z814 72) 80)⟩,⟨(R u88 Z1647 88),(R (R Z5454 u36 36) u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2589,(R Z6538 u104 104),Z2589,Z2589⟩,⟨Z3269,(R (R Z7010 u70 70) u104 104),Z3269,Z3269⟩⟩,⟨⟨(R u88 Z1022 88),(R Z4432 u36 36),Z7785,(R u88 Z1022 88)⟩,⟨(R u101 Z1902 101),(R (R Z5757 u36 36) u120 120),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2748 u85 85),Z6670,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3417,(R (R Z7129 u71 71) u104 104),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3508,(R (R Z7151 u71 71) u104 104),(R u65 Z22 65)⟩,⟨(R u21 Z1101 21),Z4504,(R Z7811 u104 104),(R u21 Z1101 21)⟩,⟨(R (R Z2009 u71 71) u104 104),(R Z5847 u120 120),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨Z2806,Z6712,Z2806,Z2806⟩⟩,⟨⟨Z475,Z3721,(R (R Z7277 u44 44) u108 108),Z475⟩,⟨(R u91 Z1388 91),Z4688,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2307 101),(R Z6083 u70 70),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2955 57),(R Z6837 u68 68),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z676,Z4052,Z7516,Z676⟩,⟨Z1526,(R Z5156 u36 36),Z1526,Z1526⟩,⟨(R (R Z2458 u16 16) u44 44),Z6286,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3187,(R Z6912 u70 70),Z3187,Z3187⟩⟩,⟨⟨Z894,Z4288,Z7736,Z894⟩,⟨Z1761,(R Z5548 u36 36),Z1761,Z1761⟩,⟨Z2645,(R Z6570 u104 104),Z2645,Z2645⟩,⟨Z3294,(R Z7032 u70 70),Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z88,Z3572,(R Z7168 u71 71),Z88⟩,⟨(R u88 Z1181 88),Z4546,(R (R Z7829 u44 44) u108 108),(R u88 Z1181 88)⟩,⟨(R u121 Z2106 121),Z5918,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2854 u120 120),(R (R Z6731 u68 68) u71 71),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z512,Z3780,Z7311,Z512⟩,⟨(R u91 Z1422 91),Z4726,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2345,(R (R Z6139 u71 71) u104 104),Z2345,Z2345⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6855 u68 68),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u80 Z709 80),(R Z4130 u86 86),Z7538,(R u80 Z709 80)⟩,⟨(R u27 Z1554 27),(R Z5248 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2548,Z6379,Z2548,Z2548⟩,⟨Z3206,(R (R (R Z6952 u44 44) u70 70) u108 108),Z3206,Z3206⟩⟩,⟨⟨(R Z930 u86 86),(R (R Z4332 u36 36) u86 86),(R (R Z7752 u44 44) u108 108),(R Z930 u86 86)⟩,⟨Z1814,Z5636,Z1814,Z1814⟩,⟨Z2675,(R Z6611 u104 104),Z2675,Z2675⟩,⟨Z3321,(R Z7052 u71 71),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z3618,(R (R Z7208 u44 44) u108 108),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4588 u36 36),Z7848,(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2152,(R (R Z5999 u68 68) u104 104),Z2152,Z2152⟩,⟨(R u57 Z2916 57),(R (R Z6756 u68 68) u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z560,Z3826,Z7358,Z560⟩,⟨Z1476,Z5082,Z1476,Z1476⟩,⟨Z2379,Z6190,Z2379,Z2379⟩,⟨(R Z3101 u108 108),(R Z6871 u68 68),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u80 Z753 80),Z4166,Z7555,(R u80 Z753 80)⟩,⟨(R u91 Z1598 91),Z5409,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2577,Z6511,Z2577,Z2577⟩,⟨Z3252,(R Z6998 u70 70),Z3252,Z3252⟩⟩,⟨⟨(R u91 Z982 91),(R Z4368 u86 86),Z7768,(R u91 Z982 91)⟩,⟨(R u101 Z1889 101),Z5732,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 Z2706 37),(R (R Z6645 u44 44) u108 108),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3376,(R Z7090 u71 71),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z424 1),Z3666,Z7255,(R u1 Z424 1)⟩,⟨Z1355,(R Z4659 u120 120),Z1355,Z1355⟩,⟨Z2211,(R (R Z6029 u70 70) u71 71),Z2211,Z2211⟩,⟨(R u121 Z2939 121),(R Z6795 u68 68),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z634,Z3864,(R (R Z7379 u44 44) u108 108),Z634⟩,⟨Z1508,Z5125,Z1508,Z1508⟩,⟨Z2411,Z6224,Z2411,Z2411⟩,⟨(R u121 Z3150 121),(R (R Z6890 u70 70) u71 71),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4210,Z7701,(R u80 (R u72 Z818 72) 80)⟩,⟨(R u88 (R u80 Z1652 80) 88),(R (R Z5464 u36 36) u86 86),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨Z2593,(R (R Z6543 u44 44) u108 108),Z2593,Z2593⟩,⟨Z3273,(R (R Z7015 u70 70) u104 104),Z3273,Z3273⟩⟩,⟨⟨(R u88 Z1033 88),Z4448,Z7789,(R u88 Z1033 88)⟩,⟨(R u101 Z1937 101),(R Z5768 u36 36),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2764,Z6675,Z2764,Z2764⟩,⟨Z3436,(R Z7134 u71 71),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3514,(R (R (R Z7155 u44 44) u71 71) u108 108),(R u65 Z26 65)⟩,⟨(R u21 Z1105 21),(R Z4515 u36 36),(R Z7817 u104 104),(R u21 Z1105 21)⟩,⟨(R (R Z2035 u8 8) u38 38),Z5851,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2813,(R (R Z6717 u68 68) u70 70),Z2813,Z2813⟩⟩,⟨⟨(R Z485 u2 2),Z3746,Z7282,(R Z485 u2 2)⟩,⟨Z1394,Z4698,Z1394,Z1394⟩,⟨(R u101 Z2316 101),(R Z6088 u70 70),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2975 121),(R Z6842 u68 68),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z680,Z4076,Z7522,Z680⟩,⟨Z1533,Z5176,Z1533,Z1533⟩,⟨(R u80 Z2471 80),Z6362,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3194,(R Z6922 u70 70),Z3194,Z3194⟩⟩,⟨⟨(R Z904 u2 2),(R Z4300 u120 120),Z7740,(R Z904 u2 2)⟩,⟨(R Z1786 u36 36),(R Z5594 u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2649,(R (R Z6575 u44 44) u108 108),Z2649,Z2649⟩,⟨Z3302,(R Z7036 u70 70),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3578,Z7177,(R u1 Z92 1)⟩,⟨(R u88 (R u72 Z1233 72) 88),(R Z4556 u36 36),Z7833,(R u88 (R u72 Z1233 72) 88)⟩,⟨Z2122,(R Z5961 u68 68),Z2122,Z2122⟩,⟨Z2861,(R (R Z6738 u68 68) u71 71),Z2861,Z2861⟩⟩,⟨⟨(R u27 Z522 27),Z3787,Z7317,(R u27 Z522 27)⟩,⟨(R u91 Z1428 91),Z4910,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2353 u38 38),(R (R (R Z6144 u44 44) u71 71) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6859 u68 68) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z722 u70 70),Z4138,(R Z7542 u104 104),(R Z722 u70 70)⟩,⟨(R u27 Z1564 27),(R (R Z5317 u36 36) u86 86),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2557,Z6390,Z2557,Z2557⟩,⟨Z3210,(R Z6958 u70 70),Z3210,Z3210⟩⟩,⟨⟨(R Z934 u86 86),(R Z4346 u86 86),Z7756,(R Z934 u86 86)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5659 u120 120),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2683,(R Z6622 u104 104),Z2683,Z2683⟩,⟨Z3327,(R Z7059 u71 71),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z317,Z3633,Z7239,Z317⟩,⟨Z1325,Z4610,Z1325,Z1325⟩,⟨Z2163,(R Z6005 u68 68),Z2163,Z2163⟩,⟨(R u57 Z2923 57),(R Z6760 u68 68),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3833,(R (R Z7363 u44 44) u108 108),(R (R Z588 u16 16) u44 44)⟩,⟨(R Z1495 u85 85),(R Z5089 u86 86),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2383,Z6196,Z2383,Z2383⟩,⟨(R u57 Z3106 57),(R Z6875 u68 68),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z776 u71 71),(R Z4176 u120 120),Z7564,(R Z776 u71 71)⟩,⟨(R Z1628 u24 24),(R (R Z5433 u36 36) u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2581,Z6519,Z2581,Z2581⟩,⟨Z3260,(R (R (R Z7002 u44 44) u70 70) u108 108),Z3260,Z3260⟩⟩,⟨⟨Z999,Z4394,(R (R Z7776 u44 44) u108 108),Z999⟩,⟨(R u101 Z1893 101),Z5737,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6649 u44 44) u108 108),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3384,(R Z7094 u71 71),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z441 65),Z3690,Z7264,(R u65 Z441 65)⟩,⟨(R u27 Z1363 27),Z4664,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2220 u108 108),(R Z6046 u70 70),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2943 121),(R (R (R Z6799 u44 44) u68 68) u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z642 u5 5),Z3875,Z7383,(R Z642 u5 5)⟩,⟨Z1512,Z5136,Z1512,Z1512⟩,⟨Z2427,Z6250,Z2427,Z2427⟩,⟨Z3166,(R (R (R (R Z6894 u44 44) u70 70) u71 71) u108 108),Z3166,Z3166⟩⟩,⟨⟨(R u80 Z822 80),Z4230,(R (R Z7714 u44 44) u108 108),(R u80 Z822 80)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z5470 u36 36) u86 86),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2616,Z6552,Z2616,Z2616⟩,⟨Z3277,(R (R (R Z7019 u44 44) u70 70) u108 108),Z3277,Z3277⟩⟩,⟨⟨(R u21 Z1046 21),Z4468,(R (R (R Z7798 u44 44) u104 104) u108 108),(R u21 Z1046 21)⟩,⟨(R u37 Z1960 37),(R Z5772 u36 36),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2774 u38 38),Z6689,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3443,(R (R (R Z7138 u44 44) u71 71) u108 108),Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3463,(R Z7143 u71 71),(R u1 Z15 1)⟩,⟨(R u21 Z1057 21),Z4480,(R Z7803 u104 104),(R u21 Z1057 21)⟩,⟨(R u37 Z1971 37),(R Z5780 u36 36),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2796,Z6696,Z2796,Z2796⟩⟩,⟨⟨Z459,Z3706,(R Z7269 u104 104),Z459⟩,⟨(R u91 Z1380 91),Z4674,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2284 37),(R Z6064 u70 70),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2948 57),(R Z6804 u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z660,Z3883,Z7393,Z660⟩,⟨Z1517,Z5145,Z1517,Z1517⟩,⟨Z2433,(R (R Z6266 u44 44) u108 108),Z2433,Z2433⟩,⟨Z3178,(R (R Z6900 u70 70) u71 71),Z3178,Z3178⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4254 u86 86),Z7720,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1712,(R Z5493 u86 86),Z1712,Z1712⟩,⟨Z2627,Z6562,Z2627,Z2627⟩,⟨Z3282,(R Z7024 u70 70),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3525,(R Z7160 u71 71),(R u65 Z31 65)⟩,⟨(R u21 Z1160 21),Z4530,(R (R Z7822 u44 44) u108 108),(R u21 Z1160 21)⟩,⟨(R u57 Z2076 57),(R Z5863 u120 120),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2829,(R (R (R (R Z6724 u44 44) u68 68) u70 70) u108 108),Z2829,Z2829⟩⟩,⟨⟨Z504,Z3757,Z7288,Z504⟩,⟨(R u27 Z1399 27),(R Z4712 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2330,(R Z6114 u71 71),Z2330,Z2330⟩,⟨(R u121 Z2980 121),(R Z6847 u68 68),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z691,Z4098,Z7528,Z691⟩,⟨(R Z1547 u86 86),Z5184,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u57 Z2499 57),(R Z6371 u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3199,(R Z6927 u70 70),Z3199,Z3199⟩⟩,⟨⟨Z911,(R Z4320 u86 86),(R Z7745 u104 104),Z911⟩,⟨Z1797,Z5606,Z1797,Z1797⟩,⟨Z2658,Z6590,Z2658,Z2658⟩,⟨(R Z3312 u120 120),(R Z7044 u71 71),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3598,Z7182,(R u65 Z130 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4572 u36 36),Z7839,(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2138 u44 44),(R Z5974 u68 68),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2870,(R (R Z6743 u68 68) u71 71),Z2870,Z2870⟩⟩,⟨⟨(R u91 Z546 91),Z3811,Z7347,(R u91 Z546 91)⟩,⟨(R u21 Z1449 21),Z5003,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2368,(R Z6154 u71 71),Z2368,Z2368⟩,⟨(R Z3076 u44 44),(R (R (R Z6864 u44 44) u68 68) u108 108),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z739,Z4148,(R (R Z7547 u44 44) u108 108),Z739⟩,⟨(R u91 Z1584 91),(R Z5377 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2564,Z6493,Z2564,Z2564⟩,⟨Z3236,(R Z6988 u70 70),Z3236,Z3236⟩⟩,⟨⟨(R u27 Z944 27),(R (R Z4356 u86 86) u120 120),Z7761,(R u27 Z944 27)⟩,⟨(R u37 Z1878 37),(R Z5698 u120 120),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2695 u120 120),(R (R Z6637 u44 44) u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3351,(R Z7065 u71 71),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z3642,Z7246,(R (R Z324 u5 5) u8 8)⟩,⟨Z1345,(R Z4636 u120 120),Z1345,Z1345⟩,⟨Z2168,(R Z6014 u68 68),Z2168,Z2168⟩,⟨(R u121 Z2931 121),(R Z6768 u68 68),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3841,(R Z7372 u104 104),(R (R Z615 u68 68) u108 108)⟩,⟨Z1501,(R Z5099 u86 86),Z1501,Z1501⟩,⟨Z2395,(R (R Z6207 u44 44) u108 108),Z2395,Z2395⟩,⟨(R u121 Z3136 121),(R Z6880 u68 68),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4186,Z7691,(R u80 (R u72 Z811 72) 80)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R Z5444 u36 36) u86 86),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨Z2586,Z6533,Z2586,Z2586⟩,⟨Z3266,(R Z7007 u70 70),Z3266,Z3266⟩⟩,⟨⟨(R Z1014 u24 24),Z4422,(R (R Z7781 u44 44) u108 108),(R Z1014 u24 24)⟩,⟨(R u101 Z1898 101),Z5751,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2734 101),Z6661,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3401,(R Z7124 u71 71),Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,(R (R Z7147 u71 71) u104 104),(R u65 Z19 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z4498 u120 120),(R Z7807 u104 104),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1995 101),(R Z5787 u36 36),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R (R Z2803 u86 86) u120 120),Z6700,(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩⟩,⟨⟨Z466,Z3716,(R (R Z7274 u44 44) u108 108),Z466⟩,⟨(R u91 Z1384 91),Z4682,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2294 37),(R (R (R Z6075 u44 44) u70 70) u108 108),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2952 57),(R Z6833 u68 68),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z669,Z3927,Z7512,Z669⟩,⟨Z1521,(R (R Z5153 u36 36) u120 120),Z1521,Z1521⟩,⟨Z2438,Z6278,Z2438,Z2438⟩,⟨Z3182,(R (R Z6909 u70 70) u104 104),Z3182,Z3182⟩⟩,⟨⟨Z883,Z4272,(R Z7733 u104 104),Z883⟩,⟨Z1752,(R Z5507 u86 86),Z1752,Z1752⟩,⟨Z2641,Z6566,Z2641,Z2641⟩,⟨Z3288,(R Z7028 u70 70),Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,(R Z7165 u71 71),(R u65 Z69 65)⟩,⟨Z1167,(R Z4540 u120 120),(R (R Z7826 u44 44) u108 108),Z1167⟩,⟨(R u121 Z2096 121),Z5872,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2850,(R (R Z6728 u68 68) u70 70),Z2850,Z2850⟩⟩,⟨⟨Z509,Z3775,Z7292,Z509⟩,⟨(R u27 Z1403 27),(R Z4720 u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2336,(R Z6136 u71 71),Z2336,Z2336⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6852 u68 68),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z703,Z4116,Z7533,Z703⟩,⟨(R Z1551 u86 86),Z5190,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2537,(R (R Z6375 u44 44) u108 108),Z2537,Z2537⟩,⟨Z3203,(R Z6949 u70 70),Z3203,Z3203⟩⟩,⟨⟨Z924,(R Z4327 u86 86),(R (R Z7749 u44 44) u108 108),Z924⟩,⟨Z1811,(R (R Z5613 u36 36) u120 120),Z1811,Z1811⟩,⟨(R Z2668 u36 36),(R (R (R Z6603 u44 44) u104 104) u108 108),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨(R Z3316 u120 120),(R Z7048 u71 71),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3614,Z7204,(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4580 u36 36),Z7844,(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2143 u44 44),(R Z5996 u68 68),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R Z2881 u24 24),(R Z6748 u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u91 Z555 91),Z3823,(R Z7354 u104 104),(R u91 Z555 91)⟩,⟨(R u21 Z1461 21),Z5076,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2376,(R Z6162 u71 71),Z2376,Z2376⟩,⟨Z3096,(R (R (R Z6868 u44 44) u68 68) u108 108),Z3096,Z3096⟩⟩,⟨⟨(R Z747 u16 16),Z4156,(R (R Z7551 u44 44) u108 108),(R Z747 u16 16)⟩,⟨(R u91 Z1592 91),(R Z5404 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2571,(R (R Z6507 u44 44) u108 108),Z2571,Z2571⟩,⟨Z3246,(R Z6995 u70 70),Z3246,Z3246⟩⟩,⟨⟨(R u91 Z971 91),(R Z4364 u86 86),Z7765,(R u91 Z971 91)⟩,⟨(R u37 Z1883 37),(R Z5710 u36 36),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2699 u120 120),(R (R Z6642 u44 44) u108 108),(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3372,(R (R Z7087 u71 71) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z411 1),Z3651,Z7252,(R u1 Z411 1)⟩,⟨Z1352,Z4651,Z1352,Z1352⟩,⟨(R Z2193 u44 44),(R Z6022 u68 68),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2935 121),(R Z6773 u68 68),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z622,Z3860,(R Z7376 u104 104),Z622⟩,⟨Z1505,(R Z5117 u36 36),Z1505,Z1505⟩,⟨Z2406,Z6221,Z2406,Z2406⟩,⟨(R u121 Z3143 121),(R (R Z6884 u70 70) u71 71),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 Z815 80),Z4198,Z7696,(R u80 Z815 80)⟩,⟨(R u80 Z1648 80),(R Z5457 u86 86),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2590,(R Z6540 u104 104),Z2590,Z2590⟩,⟨Z3270,(R (R Z7011 u70 70) u104 104),Z3270,Z3270⟩⟩,⟨⟨(R u88 Z1026 88),Z4442,Z7786,(R u88 Z1026 88)⟩,⟨(R u101 Z1903 101),(R Z5758 u36 36),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2753,Z6672,Z2753,Z2753⟩,⟨Z3432,(R (R (R Z7130 u44 44) u71 71) u108 108),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3509,(R (R (R Z7152 u44 44) u71 71) u108 108),(R u65 Z23 65)⟩,⟨(R u21 Z1102 21),Z4506,(R Z7812 u104 104),(R u21 Z1102 21)⟩,⟨(R (R Z2032 u36 36) u38 38),(R Z5848 u120 120),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2807,(R (R (R Z6713 u68 68) u70 70) u71 71),Z2807,Z2807⟩⟩,⟨⟨Z478,Z3722,Z7278,Z478⟩,⟨(R u91 Z1389 91),Z4690,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2310 101),(R Z6084 u70 70),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2956 57),(R Z6839 u68 68),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z677,Z4054,Z7518,Z677⟩,⟨Z1527,Z5172,Z1527,Z1527⟩,⟨(R (R Z2460 u16 16) u44 44),Z6288,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3188,(R Z6913 u70 70),Z3188,Z3188⟩⟩,⟨⟨Z896,Z4290,Z7737,Z896⟩,⟨Z1762,(R Z5568 u120 120),Z1762,Z1762⟩,⟨Z2646,(R Z6572 u104 104),Z2646,Z2646⟩,⟨Z3296,(R Z7033 u70 70),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3574,(R Z7169 u71 71),(R u1 Z89 1)⟩,⟨(R u88 Z1183 88),Z4548,(R (R Z7830 u44 44) u108 108),(R u88 Z1183 88)⟩,⟨(R u121 Z2109 121),(R (R Z5954 u68 68) u70 70),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2855 u120 120),(R (R Z6732 u68 68) u71 71),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u27 Z515 27),Z3783,(R Z7312 u104 104),(R u27 Z515 27)⟩,⟨(R u91 Z1423 91),Z4728,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2348,(R (R (R Z6141 u44 44) u71 71) u108 108),Z2348,Z2348⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R (R Z6856 u44 44) u68 68) u104 104) u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u80 Z710 80),(R Z4131 u86 86),(R (R (R Z7539 u44 44) u104 104) u108 108),(R u80 Z710 80)⟩,⟨(R u27 Z1558 27),(R (R Z5273 u36 36) u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2551,Z6382,Z2551,Z2551⟩,⟨Z3207,(R Z6953 u70 70),Z3207,Z3207⟩⟩,⟨⟨(R Z931 u86 86),(R Z4334 u86 86),(R (R Z7753 u44 44) u108 108),(R Z931 u86 86)⟩,⟨Z1815,(R Z5647 u120 120),Z1815,Z1815⟩,⟨Z2677,(R Z6615 u104 104),Z2677,Z2677⟩,⟨Z3322,(R Z7054 u71 71),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),Z3619,Z7212,(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨Z1307,Z4594,Z7849,Z1307⟩,⟨Z2160,(R (R (R Z6001 u44 44) u68 68) u108 108),Z2160,Z2160⟩,⟨(R u57 Z2917 57),(R (R (R Z6757 u44 44) u68 68) u108 108),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z565,Z3828,Z7359,Z565⟩,⟨Z1483,Z5083,Z1483,Z1483⟩,⟨Z2380,Z6193,Z2380,Z2380⟩,⟨(R Z3102 u108 108),(R Z6872 u68 68),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u80 Z754 80),Z4170,Z7556,(R u80 Z754 80)⟩,⟨Z1603,(R Z5412 u120 120),Z1603,Z1603⟩,⟨Z2578,Z6512,Z2578,Z2578⟩,⟨Z3257,(R Z6999 u70 70),Z3257,Z3257⟩⟩,⟨⟨Z985,Z4370,(R (R (R Z7769 u44 44) u104 104) u108 108),Z985⟩,⟨(R u101 Z1890 101),(R Z5734 u120 120),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z6646 u44 44) u108 108),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3378,(R Z7091 u71 71),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z429,Z3668,Z7256,Z429⟩,⟨Z1356,(R Z4660 u120 120),Z1356,Z1356⟩,⟨Z2214,(R (R Z6030 u70 70) u71 71),Z2214,Z2214⟩,⟨(R u121 Z2940 121),(R Z6796 u68 68),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z637,Z3866,(R (R Z7380 u44 44) u108 108),Z637⟩,⟨Z1509,Z5127,Z1509,Z1509⟩,⟨Z2414,Z6226,Z2414,Z2414⟩,⟨Z3155,(R (R Z6891 u70 70) u71 71),Z3155,Z3155⟩⟩,⟨⟨(R u80 Z819 80),(R Z4214 u36 36),(R (R (R Z7705 u44 44) u104 104) u108 108),(R u80 Z819 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z5466 u36 36) u86 86),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2594,(R (R Z6544 u44 44) u108 108),Z2594,Z2594⟩,⟨Z3274,(R (R (R Z7016 u44 44) u70 70) u108 108),Z3274,Z3274⟩⟩,⟨⟨(R Z1039 u68 68),(R Z4454 u120 120),Z7790,(R Z1039 u68 68)⟩,⟨(R u101 Z1939 101),(R Z5769 u36 36),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2766,Z6678,Z2766,Z2766⟩,⟨Z3437,(R Z7135 u71 71),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3517,(R (R (R Z7156 u44 44) u71 71) u108 108),(R u65 Z27 65)⟩,⟨Z1112,(R Z4516 u36 36),(R (R Z7818 u44 44) u108 108),Z1112⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z5852,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2815,(R (R Z6720 u68 68) u70 70),Z2815,Z2815⟩⟩,⟨⟨Z489,Z3749,Z7283,Z489⟩,⟨(R u27 Z1395 27),Z4700,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2317 101),(R Z6095 u70 70),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2976 121),(R Z6843 u68 68),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z681,Z4080,(R Z7523 u104 104),Z681⟩,⟨Z1536,Z5177,Z1536,Z1536⟩,⟨(R u80 Z2477 80),Z6364,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3195,(R Z6923 u70 70),Z3195,Z3195⟩⟩,⟨⟨(R Z906 u2 2),Z4304,(R (R (R Z7741 u44 44) u104 104) u108 108),(R Z906 u2 2)⟩,⟨(R Z1787 u36 36),Z5596,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2651,(R (R Z6576 u44 44) u108 108),Z2651,Z2651⟩,⟨Z3303,(R Z7037 u71 71),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3579,Z7178,(R u1 Z99 1)⟩,⟨(R u88 (R u72 Z1235 72) 88),(R Z4560 u36 36),Z7834,(R u88 (R u72 Z1235 72) 88)⟩,⟨Z2124,(R Z5962 u68 68),Z2124,Z2124⟩,⟨Z2862,(R (R Z6739 u68 68) u71 71),Z2862,Z2862⟩⟩,⟨⟨(R u27 Z528 27),Z3789,Z7319,(R u27 Z528 27)⟩,⟨(R u91 Z1429 91),(R Z4911 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2354 u38 38),(R Z6146 u71 71),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3052,(R (R Z6860 u68 68) u104 104),Z3052,Z3052⟩⟩,⟨⟨Z724,Z4140,(R Z7543 u104 104),Z724⟩,⟨(R u27 Z1566 27),(R Z5342 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2558,Z6391,Z2558,Z2558⟩,⟨Z3211,(R Z6982 u70 70),Z3211,Z3211⟩⟩,⟨⟨(R Z935 u86 86),(R Z4348 u86 86),Z7757,(R Z935 u86 86)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z5661,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨Z2687,(R Z6623 u104 104),Z2687,Z2687⟩,⟨Z3331,(R (R Z7060 u71 71) u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z320,Z3635,(R (R Z7241 u44 44) u108 108),Z320⟩,⟨Z1327,Z4614,Z1327,Z1327⟩,⟨(R Z2164 u108 108),(R Z6006 u68 68),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2924 57),(R Z6761 u68 68),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z589 u44 44),Z3835,Z7366,(R Z589 u44 44)⟩,⟨Z1496,(R Z5090 u86 86),Z1496,Z1496⟩,⟨Z2386,Z6197,Z2386,Z2386⟩,⟨(R u57 Z3110 57),(R Z6876 u68 68),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4178,Z7565,(R u80 (R u72 Z805 72) 80)⟩,⟨(R Z1629 u16 16),(R Z5436 u86 86),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2582,Z6521,Z2582,Z2582⟩,⟨Z3262,(R Z7003 u70 70),Z3262,Z3262⟩⟩,⟨⟨Z1003,Z4398,(R (R Z7777 u44 44) u108 108),Z1003⟩,⟨(R u101 Z1894 101),(R Z5747 u120 120),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z6651 u44 44) u108 108),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3385,(R Z7118 u71 71),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z443 65),Z3691,(R (R (R Z7265 u44 44) u104 104) u108 108),(R u65 Z443 65)⟩,⟨(R u27 Z1376 27),Z4666,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R Z2221 u108 108),(R Z6047 u70 70),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2944 121),(R Z6800 u68 68),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z643 u5 5),Z3876,Z7385,(R Z643 u5 5)⟩,⟨Z1513,(R Z5138 u36 36),Z1513,Z1513⟩,⟨Z2429,Z6254,Z2429,Z2429⟩,⟨Z3172,(R (R Z6895 u70 70) u71 71),Z3172,Z3172⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4240 u120 120),(R (R Z7715 u44 44) u108 108),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5473 u86 86),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2618,Z6554,Z2618,Z2618⟩,⟨Z3278,(R (R (R Z7020 u44 44) u70 70) u108 108),Z3278,Z3278⟩⟩,⟨⟨(R u21 Z1049 21),Z4470,(R (R (R Z7799 u44 44) u104 104) u108 108),(R u21 Z1049 21)⟩,⟨(R u37 Z1961 37),(R Z5774 u36 36),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2776 u38 38),Z6690,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3445,(R Z7139 u71 71),Z3445,Z3445⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38947 ok38947)
