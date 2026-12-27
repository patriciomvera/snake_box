import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s37697 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023841377) (lf 9445471633052583362572) (lf 57349)) (node (lf 1351717) (lf 1008913529116033048) (lf 1351717) (lf 1351717)) (node (lf 68723839311925) (lf 125356003328046) (lf 68723839311925) (lf 68723839311925)) (node (lf 15906676933) (lf 1135017070146060352) (lf 15906676933) (lf 15906676933))) (node (node (lf 110511187370119) (lf 3162383) (lf 7231844337501482516506) (lf 110511187370119)) (node (lf 11342749833) (lf 878297596391964716) (lf 11342749833) (lf 11342749833)) (node (lf 96718788228421268019740704) (lf 136355548954736) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1941613) (lf 16577036300) (lf 1941613) (lf 1941613))) (node (node (lf 5838725143) (lf 3178821) (lf 9445795903220870905888) (lf 5838725143)) (node (lf 105015240155279) (lf 1144019867797536832) (lf 105015240155279) (lf 105015240155279)) (node (lf 1925315) (lf 8412553052910864777244) (lf 1925315) (lf 1925315)) (node (lf 16175194289) (lf 882803945067020336) (lf 16175194289) (lf 16175194289))) (node (node (lf 52229017165847) (lf 3424633) (lf 129755660517446) (lf 52229017165847)) (node (lf 417831) (lf 126454038577176) (lf 417831) (lf 417831)) (node (lf 16846119067) (lf 8855401018067335692328) (lf 16846119067) (lf 16846119067)) (node (lf 2023639) (lf 7231817306008113594376) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1597575) (lf 70926620958785) (lf 8707745985290935238668) (lf 1597575)) (node (lf 95119098552453) (lf 954870333855924252) (lf 95119098552453) (lf 95119098552453)) (node (lf 103916399665325) (lf 116560715481146) (lf 103916399665325) (lf 103916399665325)) (node (lf 15504007367) (lf 9150548947436481200212) (lf 15504007367) (lf 15504007367))) (node (node (lf 1206988891270258692) (lf 3211553) (lf 8191237158922709663770) (lf 1206988891270258692)) (node (lf 7315267629) (lf 1144008872681259052) (lf 7315267629) (lf 7315267629)) (node (lf 141300197630113) (lf 1080973871933161496) (lf 141300197630113) (lf 141300197630113)) (node (lf 139104396091565) (lf 16577052686) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10805780631) (lf 3342667) (lf 9445624768634053771300) (lf 10805780631)) (node (lf 62125695688745) (lf 1135023667417153620) (lf 62125695688745) (lf 62125695688745)) (node (lf 16107962568) (lf 9371954881531346681884) (lf 16107962568) (lf 16107962568)) (node (lf 958515) (lf 1112497972765573188) (lf 958515) (lf 958515))) (node (node (lf 105014032031887) (lf 3539327) (lf 105014032031887) (lf 105014032031887)) (node (lf 9076653869361316282518) (lf 131951865233436) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123710025162911) (lf 963880282963492908) (lf 123710025162911) (lf 123710025162911)) (node (lf 16980598971) (lf 90169080578056) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1122437) (lf 141304224686273) (lf 6493947546356924235790) (lf 1122437)) (node (lf 6912598055) (lf 864777999202385950) (lf 6912598055) (lf 6912598055)) (node (lf 9298023808194401632412) (lf 138551351017536) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16711999657) (lf 2023475) (lf 16711999657) (lf 16711999657))) (node (node (lf 783713206178758790) (lf 3309867) (lf 8707601881097975398432) (lf 783713206178758790)) (node (lf 103915728511141) (lf 963877534721294388) (lf 103915728511141) (lf 103915728511141)) (node (lf 1459221259480481796) (lf 9372080980121890029592) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 110621361578709332567638062) (lf 1112492472791433248) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10404369013426501148690) (lf 3539301) (lf 8781532981377116962864) (lf 10404369013426501148690)) (node (lf 132504104607919) (lf 1144037459983581280) (lf 132504104607919) (lf 132504104607919)) (node (lf 134154714497220) (lf 9150359766565317345310) (lf 134154714497220) (lf 134154714497220)) (node (lf 1859763) (lf 1112519963132674118) (lf 1859763) (lf 1859763))) (node (node (lf 35736342732825) (lf 13087752250) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953526441) (lf 94569274638376) (lf 12953526441) (lf 12953526441)) (node (lf 17248821471) (lf 9372062976718496792620) (lf 17248821471) (lf 17248821471)) (node (lf 14020088513050675347516) (lf 9445615746041636225032) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 7231916388498450808846) (lf 10134560903)) (node (lf 31339370061833) (lf 878296496611885096) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953575583) (lf 123159664394326) (lf 12953575583) (lf 12953575583)) (node (lf 1117024664419893416) (lf 1112518859460280328) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 14295474329) (lf 3522871) (lf 107762877497376) (lf 14295474329)) (node (lf 1433647) (lf 1144021520219095098) (lf 1433647) (lf 1433647)) (node (lf 1035945575395639430) (lf 8264916049926136627228) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1974385) (lf 846766893926080548) (lf 1974385) (lf 1974385))) (node (node (lf 88521223397517) (lf 3309935) (lf 130854501072956) (lf 88521223397517)) (node (lf 1532083) (lf 1135043458626453624) (lf 1532083) (lf 1532083)) (node (lf 8120967253) (lf 9297942731852075089960) (lf 8120967253) (lf 8120967253)) (node (lf 16712114389) (lf 1153051258992459884) (lf 16712114389) (lf 16712114389))) (node (node (lf 123705863938201) (lf 16644137080) (lf 123705863938201) (lf 123705863938201)) (node (lf 1126004373065261234) (lf 116559775957036) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 59930162520133) (lf 1135017068938100782) (lf 59930162520133) (lf 59930162520133)) (node (lf 115457138711704186634616894) (lf 8707556834106585333772) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 286727) (lf 70927023808577) (lf 96766418878476) (lf 286727)) (node (lf 55528894308389) (lf 1116999920173121560) (lf 55528894308389) (lf 55528894308389)) (node (lf 33538661785629) (lf 138550143057966) (lf 33538661785629) (lf 33538661785629)) (node (lf 15369543845) (lf 9298276011418640646208) (lf 15369543845) (lf 15369543845))) (node (node (lf 900803497552822404) (lf 3293455) (lf 7231862351899992031258) (lf 900803497552822404)) (node (lf 12416524425) (lf 864785695783780396) (lf 12416524425) (lf 12416524425)) (node (lf 141300197744829) (lf 139654620758136) (lf 141300197744829) (lf 141300197744829)) (node (lf 68727060930605) (lf 1112519959240359948) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14429659287) (lf 3342661) (lf 96768029491236) (lf 14429659287)) (node (lf 131404458745999) (lf 123158725681248) (lf 131404458745999) (lf 131404458745999)) (node (lf 128657491771530) (lf 9371783744745506291740) (lf 128657491771530) (lf 128657491771530)) (node (lf 17248952557) (lf 11812134960) (lf 17248952557) (lf 17248952557))) (node (node (lf 52231030431759) (lf 3187075) (lf 8781650087062056714310) (lf 52231030431759)) (node (lf 1515687) (lf 139648178307096) (lf 1515687) (lf 1515687)) (node (lf 53332690001951) (lf 9150368781461153497132) (lf 53332690001951) (lf 53332690001951)) (node (lf 16712114361) (lf 8707556831907562078216) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1335443) (lf 141304359002337) (lf 8191246158425383026700) (lf 1335443)) (node (lf 99517413499013) (lf 1008913529384468508) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115557138589) (lf 131953878499386) (lf 106115557138589) (lf 106115557138589)) (node (lf 15503777959) (lf 9150621006130030886998) (lf 15503777959) (lf 15503777959))) (node (node (lf 94568470126730) (lf 3195173) (lf 8781541976481743814682) (lf 94568470126730)) (node (lf 4094009357) (lf 109964250431534) (lf 4094009357) (lf 4094009357)) (node (lf 9445602264933595480224) (lf 8265096191712208519192) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1135039063399415980) (lf 882790197346467866) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 12416458905) (lf 3490139) (lf 140748495257636) (lf 12416458905)) (node (lf 62126769446957) (lf 1026938375871692886) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698586323) (lf 9150666010240467468316) (lf 14698586323) (lf 14698586323)) (node (lf 2023669) (lf 16577495108) (lf 2023669) (lf 2023669))) (node (node (lf 122608365592719) (lf 13087506460) (lf 122608365592719) (lf 122608365592719)) (node (lf 3825639449) (lf 92369580261406) (lf 3825639449) (lf 3825639449)) (node (lf 140202699612319) (lf 7896161321232462676012) (lf 140202699612319) (lf 140202699612319)) (node (lf 16846250171) (lf 96766150443016) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11074117765) (lf 141303956119745) (lf 6493974567954688507918) (lf 11074117765)) (node (lf 15503532199) (lf 954849991749959710) (lf 15503532199) (lf 15503532199)) (node (lf 4362592315) (lf 15302459492) (lf 4362592315) (lf 4362592315)) (node (lf 16175112361) (lf 693629112828510216) (lf 16175112361) (lf 16175112361))) (node (node (lf 1237139) (lf 3211569) (lf 7231916398394055458848) (lf 1237139)) (node (lf 130304812916909) (lf 1080971125033140276) (lf 130304812916909) (lf 130304812916909)) (node (lf 8412670170696942895236) (lf 8412426952121298173980) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132507192090799) (lf 10737836064) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 120409073901723) (lf 3457383) (lf 130853695766576) (lf 120409073901723)) (node (lf 864788446912544936) (lf 1135032463510175844) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 118211661586583) (lf 9150539910550412492830) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389599349) (lf 15839158380) (lf 8389599349) (lf 8389599349))) (node (node (lf 10625756950164884652056) (lf 1638595) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 16711622825) (lf 105564391079976) (lf 16711622825) (lf 16711622825)) (node (lf 140752589668512) (lf 9150395804158429397038) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304224719085) (lf 122054918258696) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11208351879) (lf 3178761) (lf 7305757407988951777294) (lf 11208351879)) (node (lf 10920724719606218129416) (lf 878307491728326696) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 17114325179) (lf 139652339056726) (lf 17114325179) (lf 17114325179)) (node (lf 893035) (lf 806232303625043980) (lf 893035) (lf 893035))) (node (node (lf 14295474309) (lf 3506491) (lf 9445615759235775758368) (lf 14295474309)) (node (lf 7449485359) (lf 963875882702389312) (lf 7449485359) (lf 7449485359)) (node (lf 1646791) (lf 9297933718055750565916) (lf 1646791) (lf 1646791)) (node (lf 70926084186161) (lf 1112496871106445348) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 103914386186381) (lf 3457393) (lf 8707755023276515573828) (lf 103914386186381)) (node (lf 11363464596172608782372) (lf 1144052856904466556) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1549291054145634328) (lf 7084387486198430908456) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16980549813) (lf 5682227753418909384712) (lf 16980549813) (lf 16980549813))) (node (node (lf 1008894837821505688) (lf 17046790270) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1548349) (lf 126455380754476) (lf 1548349) (lf 1548349)) (node (lf 64328208785445) (lf 7084387492795500675124) (lf 64328208785445) (lf 64328208785445)) (node (lf 141304358887615) (lf 87970325725196) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1106053) (lf 70926889590897) (lf 7231970430594467725324) (lf 1106053)) (node (lf 88255274414894044026257412) (lf 878294296783290396) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 95507501207548606221221916) (lf 13423247412) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 134705543946405) (lf 1144031966519083094) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 900812294652502148) (lf 3195163) (lf 7231916395095520575514) (lf 900812294652502148)) (node (lf 1342130966160048162) (lf 1008913530458210348) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 106115557171377) (lf 900814493674995736) (lf 106115557171377) (lf 106115557171377)) (node (lf 13429788191944845590572) (lf 806234502782550030) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14429708439) (lf 3260743) (lf 8707709969688055742500) (lf 14429708439)) (node (lf 1071961176731410574) (lf 136352865214584) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7449862223) (lf 8412670146501176623132) (lf 7449862223) (lf 7449862223)) (node (lf 141303419347121) (lf 1112519961656279088) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 105014166282395) (lf 3416479) (lf 140752387571806) (lf 105014166282395)) (node (lf 1466535) (lf 95667980976156) (lf 1466535) (lf 1466535)) (node (lf 105785658228184424664186958) (lf 7084387488397454164012) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8523849851) (lf 7231844327605877866504) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1089541) (lf 141304358969537) (lf 122055186694156) (lf 1089541)) (node (lf 8412526040113757855906) (lf 1116999920441557020) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 139101174472861) (lf 13423345728) (lf 139101174472861) (lf 139101174472861)) (node (lf 16175128805) (lf 9298276031209849946212) (lf 16175128805) (lf 16175128805))) (node (node (lf 1216014782356905990) (lf 3408169) (lf 140747824168986) (lf 1216014782356905990)) (node (lf 26941055082509) (lf 1080959577409585198) (lf 26941055082509) (lf 26941055082509)) (node (lf 565315) (lf 8855401009271242670104) (lf 565315) (lf 565315)) (node (lf 69826572574823) (lf 1112511164086730778) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1269787) (lf 3277151) (lf 7231970450385677025328) (lf 1269787)) (node (lf 11216124826914795126824) (lf 1135024766928781398) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14698569875) (lf 9372062967922403770396) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 1153029268759904324) (lf 2007219) (lf 2007219))) (node (node (lf 8191210140627843104910) (lf 13087604776) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8120705081) (lf 13423067166) (lf 8120705081) (lf 8120705081)) (node (lf 1144037465621479582) (lf 9371900847131911159852) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 70926889607277) (lf 7231970428395444469768) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 13221798021) (lf 9482770506747171569856) (lf 9445453619753585475598) (lf 13221798021)) (node (lf 15503581351) (lf 1080971123556745246) (lf 15503581351) (lf 15503581351)) (node (lf 4228341807) (lf 17047289982) (lf 4228341807) (lf 4228341807)) (node (lf 16712081609) (lf 846775145363636232) (lf 16712081609) (lf 16712081609))) (node (node (lf 14161240211) (lf 3375413) (lf 8707655924293503942688) (lf 14161240211)) (node (lf 130303739076749) (lf 864793392365174842) (lf 130303739076749) (lf 130303739076749)) (node (lf 12027664488512300269574) (lf 8412471988117571960860) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131407411994799) (lf 1112511164489383968) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 8043618172539877081226) (lf 3244397) (lf 107764756545596) (lf 8043618172539877081226)) (node (lf 1080969475564880040) (lf 1135033563021803622) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1108007568553853078) (lf 9372080983420424912926) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389566565) (lf 15973376110) (lf 8389566565) (lf 8389566565))) (node (node (lf 10625756967207516209176) (lf 14362894422) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4094124059) (lf 131952670539816) (lf 4094124059) (lf 4094124059)) (node (lf 15504023779) (lf 9150422825756193669166) (lf 15504023779) (lf 15504023779)) (node (lf 9445872513900345131196) (lf 8707863076682223829000) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 7305658333200028598407) (lf 3293449) (lf 8781532962685419290638) (lf 7305658333200028598407)) (node (lf 97318121824393) (lf 1008913530189774888) (lf 97318121824393) (lf 97318121824393)) (node (lf 1581121) (lf 138553498501216) (lf 1581121) (lf 1581121)) (node (lf 876643) (lf 806241099718197260) (lf 876643) (lf 876643))) (node (node (lf 954862087519273106) (lf 3277117) (lf 9445624766435030515744) (lf 954862087519273106)) (node (lf 61026184060943) (lf 1026927930309902400) (lf 61026184060943) (lf 61026184060943)) (node (lf 13490495625) (lf 9297942725255005323292) (lf 13490495625) (lf 13490495625)) (node (lf 1657395039200722992) (lf 16577232932) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 12684861581) (lf 3391859) (lf 130855037943876) (lf 12684861581)) (node (lf 103916265447589) (lf 95667712540696) (lf 103916265447589) (lf 103916265447589)) (node (lf 8255168603) (lf 7896071247040891846696) (lf 8255168603) (lf 8255168603)) (node (lf 9298276040562678857908) (lf 8190984947447971807240) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1008911880453062808) (lf 774702708119928856) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 68723839311931) (lf 139649520484396) (lf 68723839311931) (lf 68723839311931)) (node (lf 13134604257418382180388) (lf 9371810779537410097204) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 9445881521099734106334) (lf 6493992581253686394892) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1597573) (lf 70926889525313) (lf 8781496932788888633356) (lf 1597573)) (node (lf 99517413499043) (lf 837755301926486044) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557187765) (lf 136351522422836) (lf 106115557187765) (lf 106115557187765)) (node (lf 61029808136231) (lf 1144046260170244208) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155085) (lf 3326235) (lf 7231970438291049119770) (lf 1155085)) (node (lf 1417261) (lf 1080971124496269356) (lf 1417261) (lf 1417261)) (node (lf 141300197728417) (lf 9150359763266782461976) (lf 141300197728417) (lf 141300197728417)) (node (lf 130307900350637) (lf 1112496869630050318) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1677910025) (lf 3195211) (lf 8707745998485074772004) (lf 1677910025)) (node (lf 26941189365801) (lf 1008922877850550356) (lf 26941189365801) (lf 26941189365801)) (node (lf 16107962568) (lf 9150548916650155622428) (lf 16107962568) (lf 16107962568)) (node (lf 1974449) (lf 16577429564) (lf 1974449) (lf 1974449))) (node (node (lf 122606352326799) (lf 3383707) (lf 8781713150650979549278) (lf 122606352326799)) (node (lf 2023615) (lf 117658213859356) (lf 2023615) (lf 2023615)) (node (lf 123710025195735) (lf 9297996777246626889772) (lf 123710025195735) (lf 123710025195735)) (node (lf 8255135803) (lf 6493992579054663139336) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 2483134469) (lf 141304224751857) (lf 8707863078881247084556) (lf 2483134469)) (node (lf 8412526040113757855876) (lf 774706006654812190) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139100905906333) (lf 125357211287616) (lf 139100905906333) (lf 139100905906333)) (node (lf 16712081639) (lf 9372063014101892137072) (lf 16712081639) (lf 16712081639))) (node (node (lf 96217938911367) (lf 3162411) (lf 6936714450018637217824) (lf 96217938911367)) (node (lf 59926672416781) (lf 1144021519413788718) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728707) (lf 9150593950447406153752) (lf 1728707) (lf 1728707)) (node (lf 69826438291535) (lf 1112479278651703328) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10404224882845128286226) (lf 3539297) (lf 7305793455477668479024) (lf 10404224882845128286226)) (node (lf 106114751783085) (lf 1117015862219309152) (lf 106114751783085) (lf 106114751783085)) (node (lf 7852433477) (lf 7084324430306089467934) (lf 7852433477) (lf 7852433477)) (node (lf 2056419) (lf 13288529990) (lf 2056419) (lf 2056419))) (node (node (lf 35736342749213) (lf 13087653934) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953526453) (lf 131951999451166) (lf 12953526453) (lf 12953526453)) (node (lf 8657838175) (lf 9150593961442522431532) (lf 8657838175) (lf 8657838175)) (node (lf 70926889492541) (lf 107761266884616) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 2617319431) (lf 3162371) (lf 7305649321597894688782) (lf 2617319431)) (node (lf 22542605918217) (lf 1135014319085289502) (lf 22542605918217) (lf 22542605918217)) (node (lf 8523341871) (lf 131955623329876) (lf 8523341871) (lf 8523341871)) (node (lf 1117024664420122824) (lf 12013600776) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 14295474323) (lf 3522869) (lf 103364830920736) (lf 14295474323)) (node (lf 1062946280693858444) (lf 1116994971498381370) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 127008023044231) (lf 6862963500321660567580) (lf 127008023044231) (lf 127008023044231)) (node (lf 1080995317913796782) (lf 1112519960582537248) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 33537051025421) (lf 3211631) (lf 8191246184813662093372) (lf 33537051025421)) (node (lf 483379) (lf 1135039056821846128) (lf 483379) (lf 483379)) (node (lf 5839167513) (lf 9371720700947792756776) (lf 5839167513) (lf 5839167513)) (node (lf 7852564533) (lf 1112518865231642718) (lf 7852564533) (lf 7852564533))) (node (node (lf 106113677910169) (lf 15436177510) (lf 106113677910169) (lf 106113677910169)) (node (lf 94905178124558541550665754) (lf 95669054717996) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15504007331) (lf 8855301942174068244526) (lf 15504007331) (lf 15504007331)) (node (lf 1153060609204256956) (lf 9445372553860781031436) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 1188972292462395396) (lf 3244301) (lf 129751902421006) (lf 1188972292462395396)) (node (lf 97318121808009) (lf 1116999921246863400) (lf 97318121808009) (lf 97318121808009)) (node (lf 70922862469153) (lf 138553766936676) (lf 70922862469153) (lf 70922862469153)) (node (lf 16846266603) (lf 1112497969007476748) (lf 16846266603) (lf 16846266603))) (node (node (lf 1237015) (lf 3408193) (lf 140748226822176) (lf 1237015)) (node (lf 61026049777679) (lf 1116998270033264704) (lf 61026049777679) (lf 61026049777679)) (node (lf 876623) (lf 7084387479601361141788) (lf 876623) (lf 876623)) (node (lf 16175194349) (lf 1153019921904435236) (lf 16175194349) (lf 16175194349))) (node (node (lf 18144022454287) (lf 3539315) (lf 8781713136357328388164) (lf 18144022454287)) (node (lf 16443220149) (lf 13423018008) (lf 16443220149) (lf 16443220149)) (node (lf 14967070931) (lf 963880282695057448) (lf 14967070931) (lf 14967070931)) (node (lf 974935) (lf 7305550239107557474312) (lf 974935) (lf 974935))) (node (node (lf 811043) (lf 954870333587488792) (lf 811043) (lf 811043)) (node (lf 68723570860077) (lf 13423198254) (lf 68723570860077) (lf 68723570860077)) (node (lf 130307497681093) (lf 9298023806540972556346) (lf 130307497681093) (lf 130307497681093)) (node (lf 9408965512754617893054) (lf 90169349013516) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 155653) (lf 70927023841345) (lf 6936768482219049484300) (lf 155653)) (node (lf 55528088969251) (lf 1026927927625547800) (lf 55528088969251) (lf 55528088969251)) (node (lf 35738221912093) (lf 126455514972206) (lf 35738221912093) (lf 35738221912093)) (node (lf 15906676901) (lf 9371981922920320254016) (lf 15906676901) (lf 15906676901))) (node (node (lf 110511187370117) (lf 3211535) (lf 87971265249306) (lf 110511187370117)) (node (lf 101716705222793) (lf 878300894926897196) (lf 101716705222793) (lf 101716705222793)) (node (lf 96718788228420168508112928) (lf 138554572243056) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 62129722712165) (lf 1112511163147206668) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 10268893331) (lf 3195205) (lf 9445804910420125663264) (lf 10268893331)) (node (lf 131404458762415) (lf 1144021520621748288) (lf 131404458762415) (lf 131404458762415)) (node (lf 1925339) (lf 8855274910680699322396) (lf 1925339) (lf 1925339)) (node (lf 17248952559) (lf 1112496871911751728) (lf 17248952559) (lf 17248952559))) (node (node (lf 52229017165839) (lf 3449251) (lf 130855172161606) (lf 52229017165839)) (node (lf 93696104730989123072213014) (lf 131951596797976) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1126021967331868826) (lf 9298167911833444024360) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2039929) (lf 7305604282303086018568) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1204363) (lf 70926084087873) (lf 8781532961585907662860) (lf 1204363)) (node (lf 125905692598437) (lf 963856091493089308) (lf 125905692598437) (lf 125905692598437)) (node (lf 103916399599773) (lf 123157785346106) (lf 103916399599773) (lf 103916399599773)) (node (lf 15504007335) (lf 9150593983432754987092) (lf 15504007335) (lf 15504007335))) (node (node (lf 774704907278172292) (lf 3244321) (lf 108861986488346) (lf 774704907278172292)) (node (lf 4094009381) (lf 1144021519279570988) (lf 4094009381) (lf 4094009381)) (node (lf 7121298999747529801888) (lf 1135017067461705752) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 139104127590573) (lf 1062947927880466446) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10268893321) (lf 3424597) (lf 122056797306916) (lf 10268893321)) (node (lf 62126769446959) (lf 1144030866671910996) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839167571) (lf 9150611967044938924060) (lf 5839167571) (lf 5839167571)) (node (lf 1007715) (lf 13153894451) (lf 1007715) (lf 1007715))) (node (node (lf 122606218076303) (lf 10201686040) (lf 122606218076303) (lf 122606218076303)) (node (lf 1515577) (lf 136349911810076) (lf 1515577) (lf 1515577)) (node (lf 140202833862815) (lf 1080973873275338796) (lf 140202833862815) (lf 140202833862815)) (node (lf 17114816747) (lf 8191093033839028895752) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11074084997) (lf 141304224555201) (lf 7231817309306648477710) (lf 11074084997)) (node (lf 11342766243) (lf 878307491057238046) (lf 11342766243) (lf 11342766243)) (node (lf 9298010295745849426076) (lf 139650862661696) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15503794345) (lf 135805658841139) (lf 15503794345) (lf 15503794345))) (node (node (lf 1204243) (lf 3326251) (lf 8781388857392947822624) (lf 1204243)) (node (lf 97318390243469) (lf 1008913530995081268) (lf 97318390243469) (lf 97318390243469)) (node (lf 11953940565910645915652) (lf 6346391615862070296604) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 110621361578709332299202606) (lf 882803943993278496) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 87421711769747) (lf 3359079) (lf 108863462883376) (lf 87421711769747)) (node (lf 106114751766697) (lf 1144037463741677664) (lf 106114751766697) (lf 106114751766697)) (node (lf 1761367) (lf 9297942726354516951070) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 14899634270) (lf 1728691) (lf 1728691))) (node (node (lf 53330676293661) (lf 12886040640) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953526425) (lf 95668786282536) (lf 12953526425) (lf 12953526425)) (node (lf 15101321377) (lf 9372080991117006307372) (lf 15101321377) (lf 15101321377)) (node (lf 14020102025498824900668) (lf 108860778528776) (lf 14020102025498824900668) (lf 14020102025498824900668)))) (node (node (node (lf 11208302727) (lf 3326211) (lf 96766553096206) (lf 11208302727)) (node (lf 10920724719606218145828) (lf 783718703467708456) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 17114341567) (lf 131955757547606) (lf 17114341567) (lf 17114341567)) (node (lf 1117024664285675688) (lf 1071955126732570632) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 12147957893) (lf 3359035) (lf 8191237162221244547104) (lf 12147957893)) (node (lf 3288719399) (lf 109964048818240) (lf 3288719399) (lf 3288719399)) (node (lf 13490512069) (lf 8412490002516081475612) (lf 13490512069) (lf 13490512069)) (node (lf 70926084202605) (lf 846775147242684452) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 103914654638235) (lf 3342703) (lf 140750105870396) (lf 103914654638235)) (node (lf 1466531) (lf 1144050654123114616) (lf 1466531) (lf 1466531)) (node (lf 6510256153) (lf 6862999535715749363752) (lf 6510256153) (lf 6510256153)) (node (lf 16712114357) (lf 1153057310131617900) (lf 16712114357) (lf 16712114357))) (node (node (lf 123708011454621) (lf 16644595832) (lf 123708011454621) (lf 123708011454621)) (node (lf 9224227824150620029082) (lf 117659287601196) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 55531981545509) (lf 9150620984139798331438) (lf 55531981545509) (lf 55531981545509)) (node (lf 115457138711701987074490430) (lf 6051252709085342334988) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 286739) (lf 70927023743073) (lf 8191147079233580695564) (lf 286739)) (node (lf 55528894341157) (lf 1134990678310223896) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723570810925) (lf 139649654702126) (lf 68723570810925) (lf 68723570810925)) (node (lf 134706081079493) (lf 9372062987713613070400) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 900812293645844612) (lf 3326223) (lf 90170288537626) (lf 900812293645844612)) (node (lf 6789194545579406164104) (lf 878307491996762156) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115691323553) (lf 139654889193596) (lf 106115691323553) (lf 106115691323553)) (node (lf 68726792429613) (lf 1153019920293822476) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10671546515) (lf 3162439) (lf 8707655926492527198244) (lf 10671546515)) (node (lf 855780697969049742) (lf 125357748936804) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6375989319) (lf 9298023790048298139676) (lf 6375989319) (lf 6375989319)) (node (lf 1974509) (lf 16577331248) (lf 1974509) (lf 1974509))) (node (node (lf 86441664369572614550798358) (lf 3219847) (lf 9445804931310846591046) (lf 86441664369572614550798358)) (node (lf 1515671) (lf 86871887822876) (lf 1515671) (lf 1515671)) (node (lf 69825498701855) (lf 6862999537914772619308) (lf 69825498701855) (lf 69825498701855)) (node (lf 17249018041) (lf 9445426594857286320136) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 1597587) (lf 141304359002305) (lf 8707754992490189996044) (lf 1597587)) (node (lf 125906229502117) (lf 1026927927893983260) (lf 125906229502117) (lf 125906229502117)) (node (lf 139101174472885) (lf 136351925076026) (lf 139101174472885) (lf 139101174472885)) (node (lf 131407143526599) (lf 9372026971011221946454) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1171471) (lf 3227941) (lf 122056126218266) (lf 1171471)) (node (lf 7315365933) (lf 954870335063883822) (lf 7315365933) (lf 7315365933)) (node (lf 9445602264933327044768) (lf 9150539907251877609496) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1135037413930598572) (lf 1112496870435356698) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12416393353) (lf 3162463) (lf 8707863092075386617892) (lf 12416393353)) (node (lf 62126769446953) (lf 1080981571400237142) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295916691) (lf 9298239962830412316700) (lf 14295916691) (lf 14295916691)) (node (lf 2056437) (lf 1112511166905303108) (lf 2056437) (lf 2056437))) (node (node (lf 7010483411371519295630) (lf 10604339230) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8120639541) (lf 94568603549726) (lf 8120639541) (lf 8120639541)) (node (lf 140202699579551) (lf 8265096202707324796972) (lf 140202699579551) (lf 140202699579551)) (node (lf 16846119099) (lf 8191147077034557440008) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13221601413) (lf 141303419248833) (lf 6936696425724523053070) (lf 13221601413)) (node (lf 11745419427) (lf 963857191004717086) (lf 11745419427) (lf 11745419427)) (node (lf 4362592303) (lf 16107765872) (lf 4362592303) (lf 4362592303)) (node (lf 16711983305) (lf 738665109102297096) (lf 16711983305) (lf 16711983305))) (node (node (lf 1269907) (lf 3244337) (lf 7305703374689027883040) (lf 1269907)) (node (lf 130304007577741) (lf 1116999922052169780) (lf 130304007577741) (lf 130304007577741)) (node (lf 1026937276495052932) (lf 9371657643955939688476) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 140203907735783) (lf 12013797408) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 6862900449933387776138) (lf 3539303) (lf 140749300564016) (lf 6862900449933387776138)) (node (lf 8855301943827497320616) (lf 1144039662764933220) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1108007568553951430) (lf 8855401012569777553438) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131109) (lf 15838666860) (lf 8121131109) (lf 8121131109))) (node (node (lf 87046201075363972919820312) (lf 14228217940) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 16711622809) (lf 13423149096) (lf 16711622809) (lf 16711622809)) (node (lf 1859683) (lf 9297969756748374245422) (lf 1859683) (lf 1859683)) (node (lf 141304224653501) (lf 129751499767816) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13355835527) (lf 3211529) (lf 103363622961166) (lf 13355835527)) (node (lf 97318121824421) (lf 109964250382376) (lf 97318121824421) (lf 97318121824421)) (node (lf 12819226783) (lf 125359358771296) (lf 12819226783) (lf 12819226783)) (node (lf 7449960547) (lf 1112477078286237708) (lf 7449960547) (lf 7449960547))) (node (node (lf 14295670941) (lf 3522875) (lf 108862389141536) (lf 14295670941)) (node (lf 26941189316623) (lf 963877535526600768) (lf 26941189316623) (lf 26941189316623)) (node (lf 13490512009) (lf 9371720694350722990108) (lf 13490512009) (lf 13490512009)) (node (lf 1657395039200723052) (lf 891811143516471332) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10805813389) (lf 3482023) (lf 9445624786226239815748) (lf 10805813389)) (node (lf 93091568025198314593337380) (lf 85772107743256) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1549304248956272664) (lf 7822257249148155150376) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16443547861) (lf 6936606350433440595976) (lf 16443547861) (lf 16443547861))) (node (node (lf 8265006124671624773784) (lf 17047249022) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 35738222026805) (lf 131952938975276) (lf 35738222026805) (lf 35738222026805)) (node (lf 13134604257418382426180) (lf 9297996781644673400884) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 141304358756543) (lf 8707583855704349605900) (lf 141304358756543) (lf 141304358756543))))) (node (node (node (node (lf 1138821) (lf 70926889590881) (lf 7305757406889440149516) (lf 1138821)) (node (lf 95119098552483) (lf 774704907143184412) (lf 95119098552483) (lf 95119098552483)) (node (lf 95509714830349899919622172) (lf 116560312827956) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9003074083391570215076) (lf 1080987069293920352) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1155211) (lf 3244315) (lf 96767358402586) (lf 1155211)) (node (lf 1342130966965370924) (lf 1026927928967725100) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 106115557171361) (lf 7822194189957278826520) (lf 106115557171361) (lf 106115557171361)) (node (lf 139104396091627) (lf 806241099852414990) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14429642887) (lf 3293511) (lf 8781496945983028166692) (lf 14429642887)) (node (lf 8781505959783715618958) (lf 138551888470140) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6375989263) (lf 9150539909450900865052) (lf 6375989263) (lf 6375989263)) (node (lf 16175177905) (lf 1112496872717058108) (lf 16175177905) (lf 16175177905))) (node (node (lf 122606352326811) (lf 3441021) (lf 130857722298476) (lf 122606352326811)) (node (lf 1466519) (lf 105563585773596) (lf 1466519) (lf 1466519)) (node (lf 105784551419033653416149022) (lf 7822257251347178405932) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8389615675) (lf 87970057289736) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 872488965) (lf 141304358904033) (lf 129751768203276) (lf 872488965)) (node (lf 8412490009117514285188) (lf 1134992877333479452) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 103915996946589) (lf 116561118134336) (lf 103915996946589) (lf 103915996946589)) (node (lf 16711999717) (lf 9372063007504822370404) (lf 16711999717) (lf 16711999717))) (node (node (lf 1216014783430647814) (lf 3424553) (lf 8707863086577828479002) (lf 1216014783430647814)) (node (lf 59926672416805) (lf 1080971124630487086) (lf 59926672416805) (lf 59926672416805)) (node (lf 581699) (lf 9150548914451132366872) (lf 581699) (lf 581699)) (node (lf 62129856897071) (lf 738678303241830432) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 32437673631771) (lf 3318163) (lf 103365904662576) (lf 32437673631771)) (node (lf 11216124835161333678124) (lf 1144031966183538774) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8043744303020015894674) (lf 9372080982320913285148) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056439) (lf 1153057307447263300) (lf 2056439) (lf 2056439))) (node (node (lf 8191210140627843072142) (lf 11543863340) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 3825541145) (lf 116558836432926) (lf 3825541145) (lf 3825541145)) (node (lf 1144037465621446814) (lf 8855401020266358947884) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70926889607229) (lf 7305757404690416893960) (lf 70926889607229) (lf 70926889607229)))) (node (node (node (lf 1105927) (lf 9482770506746634698944) (lf 6493992582353198022670) (lf 1105927)) (node (lf 15503515783) (lf 1116979578335592478) (lf 15503515783) (lf 15503515783)) (node (lf 4228341791) (lf 117661971955796) (lf 4228341791) (lf 4228341791)) (node (lf 16712081577) (lf 882803942382665736) (lf 16712081577) (lf 16712081577))) (node (node (lf 10537345171) (lf 3391797) (lf 8781442900588476366880) (lf 10537345171)) (node (lf 130304812884109) (lf 878307492936286266) (lf 130304812884109) (lf 130304812884109)) (node (lf 12027736546106338197510) (lf 9297915703657241051164) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140203773485231) (lf 1062947929088426016) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1286173) (lf 3260781) (lf 8707746011679214305340) (lf 1286173)) (node (lf 1080969475564863656) (lf 1144040762276560998) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 9076798001593970114710) (lf 6862963506918730334248) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566549) (lf 15972884590) (lf 8389566549) (lf 8389566549))) (node (node (lf 88521357631641) (lf 15033524320) (lf 88521357631641) (lf 88521357631641)) (node (lf 8254890043) (lf 136350717116456) (lf 8254890043) (lf 8254890043)) (node (lf 15772459235) (lf 9297996778346138517550) (lf 15772459235) (lf 15772459235)) (node (lf 1153060609606975676) (lf 9445795890026731372552) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1122313) (lf 3326217) (lf 9445615749340171108366) (lf 1122313)) (node (lf 11879653543) (lf 1026927928699289640) (lf 11879653543) (lf 11879653543)) (node (lf 35738221944865) (lf 139653010145376) (lf 35738221944865) (lf 35738221944865)) (node (lf 1007723) (lf 792710508217499660) (lf 1007723) (lf 1007723))) (node (node (lf 954862087250788484) (lf 3309885) (lf 122056528871456) (lf 954862087250788484)) (node (lf 3154436111) (lf 1035935129564659776) (lf 3154436111) (lf 3154436111)) (node (lf 13490495625) (lf 6862999529118679597084) (lf 13490495625) (lf 13490495625)) (node (lf 1657395039200706608) (lf 1062947929356861476) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 846764701413228684) (lf 3424627) (lf 140750642741316) (lf 846764701413228684)) (node (lf 12685090997) (lf 98966247473176) (lf 12685090997) (lf 12685090997)) (node (lf 6376087579) (lf 9150449844055423057960) (lf 6376087579) (lf 6376087579)) (node (lf 991351) (lf 9445363544462503018504) (lf 991351) (lf 991351))) (node (node (lf 1335331) (lf 878300893584719896) (lf 1335331) (lf 1335331)) (node (lf 33539064504365) (lf 98967723868206) (lf 33539064504365) (lf 33539064504365)) (node (lf 15906676963) (lf 7822284280641524072506) (lf 15906676963) (lf 15906676963)) (node (lf 9445881521099734106302) (lf 6936714439023520940044) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1138823) (lf 70926889394241) (lf 7305793435686459179020) (lf 1138823)) (node (lf 125905692565667) (lf 878304192388087836) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115557187757) (lf 138550545711156) (lf 106115557187757) (lf 106115557187757)) (node (lf 13208400242012121219110) (lf 1135043458961997944) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 147336437276676) (lf 3522845) (lf 103364428267546) (lf 147336437276676)) (node (lf 3288703013) (lf 1116999921515298860) (lf 3288703013) (lf 3288703013)) (node (lf 106115288670369) (lf 9150395792063801491480) (lf 106115288670369) (lf 106115288670369)) (node (lf 139104127639725) (lf 9529876494) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2214797321) (lf 3244363) (lf 8781532974780047196196) (lf 2214797321)) (node (lf 35737416622125) (lf 1026937276360065108) (lf 35737416622125) (lf 35737416622125)) (node (lf 1835208) (lf 9371909845535072895004) (lf 1835208) (lf 1835208)) (node (lf 17248952497) (lf 1071960072789655603) (lf 17248952497) (lf 17248952497))) (node (node (lf 122608365609119) (lf 3408255) (lf 9445795937305731367006) (lf 122608365609119)) (node (lf 1368215) (lf 123155772080156) (lf 1368215) (lf 1368215)) (node (lf 140202833862875) (lf 9371783753541599313964) (lf 140202833862875) (lf 140202833862875)) (node (lf 17114833147) (lf 6936714436824497684488) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4630618117) (lf 141304224751841) (lf 8781650055176219508748) (lf 4630618117)) (node (lf 1368103) (lf 783713205909569566) (lf 1368103) (lf 1368103)) (node (lf 7084401006900703232156) (lf 126456722931776) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16175128777) (lf 9372081028500401651824) (lf 16175128777) (lf 16175128777))) (node (node (lf 86871016292486) (lf 3195179) (lf 7305649331493499338784) (lf 86871016292486)) (node (lf 33538124849165) (lf 878307492533633076) (lf 33538124849165) (lf 33538124849165)) (node (lf 1859779) (lf 9371954879332323426328) (lf 1859779) (lf 1859779)) (node (lf 69826438291503) (lf 846764694902824992) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10404368998033204142098) (lf 3375461) (lf 107763951239216) (lf 10404368998033204142098)) (node (lf 132503030849709) (lf 1117015865977405536) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531287650685304900) (lf 900814494077648926) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2056403) (lf 16577511494) (lf 2056403) (lf 2056403))) (node (node (lf 35736342749209) (lf 12080734260) (lf 35736342749209) (lf 35736342749209)) (node (lf 12416622761) (lf 136350046027806) (lf 12416622761) (lf 12416622761)) (node (lf 6510338081) (lf 9150620983040286703660) (lf 6510338081) (lf 6510338081)) (node (lf 14020102025499227619436) (lf 8191237149027105013768) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 4764803079) (lf 3195139) (lf 90169483231246) (lf 4764803079)) (node (lf 26940786663433) (lf 1144001176099864606) (lf 26940786663433) (lf 26940786663433)) (node (lf 8523341855) (lf 136353669906516) (lf 8523341855) (lf 8523341855)) (node (lf 1117024664420122792) (lf 9127780360) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 14295670931) (lf 3359031) (lf 8707709967489032486944) (lf 14295670931)) (node (lf 1062952877965025420) (lf 1116999922454822970) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1035945575462789314) (lf 7084324429206577840156) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1144046262788374702) (lf 1153019921635999776) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 33537319477261) (lf 3244399) (lf 8781541995173441486908) (lf 33537319477261)) (node (lf 417827) (lf 1135039060579942512) (lf 417827) (lf 417827)) (node (lf 8120967255) (lf 6641611585233067819048) (lf 8120967255) (lf 8120967255)) (node (lf 7852433461) (lf 1153057309192093790) (lf 7852433461) (lf 7852433461))) (node (node (lf 123705863954585) (lf 15436636262) (lf 123705863954585) (lf 123705863954585)) (node (lf 105016045559963) (lf 102266124582956) (lf 105016045559963) (lf 105016045559963)) (node (lf 15772442787) (lf 9298023799943902789678) (lf 15772442787) (lf 15772442787)) (node (lf 2089087) (lf 6493947545257412608012) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9740061028098481635332) (lf 3260685) (lf 130851414065166) (lf 9740061028098481635332)) (node (lf 11879653541) (lf 1135014319756378152) (lf 11879653541) (lf 11879653541)) (node (lf 96716463925156082222497824) (lf 139653278580836) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16040943843) (lf 9395658764) (lf 16040943843) (lf 16040943843))) (node (node (lf 1677910035) (lf 3440961) (lf 8707863089876363362336) (lf 1677910035)) (node (lf 91277957943850287122137102) (lf 1116999922857476160) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 876635) (lf 900822190524940316) (lf 876635) (lf 876635)) (node (lf 132507192107185) (lf 1153011673151234084) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 34636831121435) (lf 3252619) (lf 9445795923012080205892) (lf 34636831121435)) (node (lf 16443154597) (lf 116558433779736) (lf 16443154597) (lf 16443154597)) (node (lf 16846151899) (lf 1117002670025932840) (lf 16846151899) (lf 16846151899)) (node (lf 2040055) (lf 78074452492296) (lf 2040055) (lf 2040055))) (node (node (lf 11208532131) (lf 963853892469833752) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860061) (lf 116559910174766) (lf 68723570860061) (lf 68723570860061)) (node (lf 130307497681061) (lf 9371810782835944980538) (lf 130307497681061) (lf 130307497681061)) (node (lf 2105473) (lf 8191093036038052151308) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 286725) (lf 70927023808625) (lf 7231916387398939181068) (lf 286725)) (node (lf 29140078370853) (lf 1080971123154092056) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723839311917) (lf 131953073193006) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443547845) (lf 9150666030031676768320) (lf 16443547845) (lf 16443547845))) (node (node (lf 110512261243017) (lf 3244303) (lf 9445453626350655242266) (lf 110512261243017)) (node (lf 12416589993) (lf 837764098019508268) (lf 12416589993) (lf 12416589993)) (node (lf 106115691421873) (lf 139654083887216) (lf 106115691421873) (lf 106115691421873)) (node (lf 68727060930661) (lf 1062947927746248716) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10671562903) (lf 3227973) (lf 6936768495413189017636) (lf 10671562903)) (node (lf 131403519221903) (lf 116561655914580) (lf 131403519221903) (lf 131403519221903)) (node (lf 1794187) (lf 9150422815860589019164) (lf 1794187) (lf 1794187)) (node (lf 141303419363505) (lf 11811577904) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 52228882915351) (lf 3473785) (lf 140750776959046) (lf 52228882915351)) (node (lf 1515699) (lf 136349643374616) (lf 1515699) (lf 1515699)) (node (lf 1826911) (lf 9372062974519473537064) (lf 1826911) (lf 1826911)) (node (lf 13872528070710259515448) (lf 84671522357256) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 1335435) (lf 141304359002361) (lf 9445615748240659480588) (lf 1335435)) (node (lf 125906229469349) (lf 963877533110681628) (lf 125906229469349) (lf 125906229469349)) (node (lf 139100906021037) (lf 125356808634426) (lf 139100906021037) (lf 139100906021037)) (node (lf 16040911047) (lf 9150593984532266614870) (lf 16040911047) (lf 16040911047))) (node (node (lf 85771370446980) (lf 3277089) (lf 8191246166121964421146) (lf 85771370446980)) (node (lf 3020201997) (lf 878304193596047406) (lf 3020201997) (lf 3020201997)) (node (lf 9445602264933595545776) (lf 1144024266716463128) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1135039063399416036) (lf 1071955127135223822) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 88520954929289) (lf 3227993) (lf 129753378816036) (lf 88520954929289)) (node (lf 35737416605737) (lf 1008923973604081750) (lf 35737416605737) (lf 35737416605737)) (node (lf 5704933395) (lf 9298185919634883772444) (lf 5704933395) (lf 5704933395)) (node (lf 811059) (lf 13154803780) (lf 811059) (lf 811059))) (node (node (lf 122608365592731) (lf 13087473688) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362543157) (lf 138548935098396) (lf 4362543157) (lf 4362543157)) (node (lf 140202699612375) (lf 1117002670294368300) (lf 140202699612375) (lf 140202699612375)) (node (lf 17114816731) (lf 8781388844198808289288) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 13221568645) (lf 141303956250849) (lf 84671925010446) (lf 13221568645)) (node (lf 11745435815) (lf 109961767116830) (lf 11745435815) (lf 11745435815)) (node (lf 9298023808193998979228) (lf 14362935382) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16712081637) (lf 806221308240166920) (lf 16712081637) (lf 16712081637))) (node (node (lf 5570256915) (lf 3440943) (lf 9445471644047699640352) (lf 5570256915)) (node (lf 130304007577765) (lf 1026927929504596020) (lf 130304007577765) (lf 130304007577765)) (node (lf 954873085387358340) (lf 7895918118056491204636) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 110621361574202983892762670) (lf 1112496870838009888) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 102815008792731) (lf 3408231) (lf 122057602613296) (lf 102815008792731)) (node (lf 132504104607917) (lf 1080989267981631588) (lf 132504104607917) (lf 132504104607917)) (node (lf 6376054855) (lf 900825489194090526) (lf 6376054855) (lf 6376054855)) (node (lf 9224480056518695862450) (lf 16577708126) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 53330676293657) (lf 13087801408) (lf 53330676293657) (lf 53330676293657)) (node (lf 16711688377) (lf 98967321215016) (lf 16711688377) (lf 16711688377)) (node (lf 141302345490593) (lf 6862999539014284247086) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304224768237) (lf 8191246156226359771144) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 8191147080333092323342) (lf 13355786375)) (node (lf 10920724715757726105608) (lf 878297596123529256) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12819325103) (lf 136353804124246) (lf 12819325103) (lf 12819325103)) (node (lf 1925227) (lf 1153019920025387016) (lf 1925227) (lf 1925227))) (node (node (lf 14295670937) (lf 3391803) (lf 8707745996286051516448) (lf 14295670937)) (node (lf 4228259887) (lf 109964250579008) (lf 4228259887) (lf 4228259887)) (node (lf 13490512069) (lf 8855211860285916020764) (lf 13490512069) (lf 13490512069)) (node (lf 62129856946225) (lf 846766897885577252) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10537361549) (lf 3375473) (lf 108864805060676) (lf 10537361549)) (node (lf 1466515) (lf 1144050657881211000) (lf 1466515) (lf 1466515)) (node (lf 8120868889) (lf 7084360464600666636328) (lf 8120868889) (lf 8120868889)) (node (lf 16980549861) (lf 1153052358504087662) (lf 16980549861) (lf 16980549861))) (node (node (lf 123708011454617) (lf 16912572540) (lf 123708011454617) (lf 123708011454617)) (node (lf 1126003273486450842) (lf 123156845821996) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 64328745918533) (lf 9298194936729743179822) (lf 64328745918533) (lf 64328745918533)) (node (lf 141304358985967) (lf 6493974566855176880140) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 548899) (lf 70927023743041) (lf 8707655913298387664908) (lf 548899)) (node (lf 88253503491431971867082756) (lf 711654512359882780) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723570810909) (lf 102266661453876) (lf 68723570810909) (lf 68723570810909)) (node (lf 134706081079461) (lf 9372081002112122585152) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 7379454317793297612932) (lf 3391763) (lf 8707601877799440515098) (lf 7379454317793297612932)) (node (lf 3959808045) (lf 109964250415148) (lf 3959808045) (lf 3959808045)) (node (lf 141300197744817) (lf 7084261376612771282968) (lf 141300197744817) (lf 141300197744817)) (node (lf 13429734148749317144620) (lf 1153057303689166860) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 14429642899) (lf 3211591) (lf 7231970443788607258660) (lf 14429642899)) (node (lf 1071961176731410598) (lf 126457260564582) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7449731143) (lf 1026930676673052700) (lf 7449731143) (lf 7449731143)) (node (lf 16175177905) (lf 1062947930162167856) (lf 16175177905) (lf 16175177905))) (node (node (lf 88521357615255) (lf 3375485) (lf 129757271130206) (lf 88521357615255)) (node (lf 2023609) (lf 92369446043676) (lf 2023609) (lf 2023609)) (node (lf 69825364451359) (lf 7084360466799689891884) (lf 69825364451359) (lf 69825364451359)) (node (lf 1153058410315284664) (lf 6051252706886319079432) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1597603) (lf 141304358969585) (lf 8781541968785162420236) (lf 1597603)) (node (lf 125906229436549) (lf 1080949681804935196) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115557073053) (lf 138550948364346) (lf 106115557073053) (lf 106115557073053)) (node (lf 131407143297191) (lf 9150612004428334268512) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 25840603750407) (lf 3309861) (lf 129752707727386) (lf 25840603750407)) (node (lf 7315234829) (lf 963877534318641198) (lf 7315234829) (lf 7315234829)) (node (lf 9445602263833815416992) (lf 9371900836136794882072) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1135039063399366828) (lf 10335182874) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 101715631349897) (lf 3211615) (lf 8781650068370359042084) (lf 101715631349897)) (node (lf 11215908654132681343016) (lf 1117010364661170262) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14698602707) (lf 9372026939125384740892) (lf 14698602707) (lf 14698602707)) (node (lf 2007267) (lf 1071964475467087940) (lf 2007267) (lf 2007267))) (node (node (lf 8191075032088930599054) (lf 13087522846) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362543145) (lf 95668115193886) (lf 4362543145) (lf 4362543145)) (node (lf 1144037465621479638) (lf 9150539918246993887276) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 9372081034554964132026) (lf 8707655911099364409352) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1351813) (lf 9482770506747171700960) (lf 7231844330904412749838) (lf 1351813)) (node (lf 15503515811) (lf 1008893187278503966) (lf 15503515811) (lf 15503515811)) (node (lf 4362592287) (lf 16644636792) (lf 4362592287) (lf 4362592287)) (node (lf 16711983273) (lf 806234502379896840) (lf 16711983273) (lf 16711983273))) (node (node (lf 1728659) (lf 3309873) (lf 96767761055776) (lf 1728659)) (node (lf 103915460010125) (lf 1135014320561684532) (lf 103915460010125) (lf 103915460010125)) (node (lf 1630279) (lf 6346436651858344083484) (lf 1630279) (lf 1630279)) (node (lf 132507192058031) (lf 10738393120) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 8043492070650799079562) (lf 3178861) (lf 8707863098672456384560) (lf 8043492070650799079562)) (node (lf 1080961229026328744) (lf 1080990367493259366) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1108007568553951382) (lf 9298194927933650157598) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131093) (lf 16577822828) (lf 8121131093) (lf 8121131093))) (node (node (lf 10625756967207516225564) (lf 14228676692) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9150449853405299277976) (lf 117659019165736) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6913040483) (lf 7084387489496965791790) (lf 6913040483) (lf 6913040483)) (node (lf 139104664527037) (lf 130851011411976) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13355901063) (lf 3227913) (lf 107761669537806) (lf 13355901063)) (node (lf 92919941079177) (lf 954870334661230632) (lf 92919941079177) (lf 92919941079177)) (node (lf 17114325167) (lf 131956428636256) (lf 17114325167) (lf 17114325167)) (node (lf 8255299691) (lf 806234502648332300) (lf 8255299691) (lf 8255299691))) (node (node (lf 810733705035399300) (lf 3178813) (lf 8707755003485306273824) (lf 810733705035399300)) (node (lf 61026184060967) (lf 1008911878976176192) (lf 61026184060967) (lf 61026184060967)) (node (lf 13490512009) (lf 900815593455075356) (lf 13490512009) (lf 13490512009)) (node (lf 13577380161132323242032) (lf 11006271524) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 12684894365) (lf 3539313) (lf 122058944790596) (lf 12684894365)) (node (lf 11363716799950966136882) (lf 92369177608216) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1794139) (lf 9297996775047603634216) (lf 1794139) (lf 1794139)) (node (lf 16443547829) (lf 7305541231908302716936) (lf 16443547829) (lf 16443547829))) (node (node (lf 1008911880453079196) (lf 711652313336627224) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 35738222026797) (lf 136350985551916) (lf 35738222026797) (lf 35738222026797)) (node (lf 13134604257418382426148) (lf 9150449850652492824628) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 140204578824415) (lf 8781370831999322030092) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 1204357) (lf 70926889590849) (lf 103363488743436) (lf 1204357)) (node (lf 99517145063587) (lf 878297595318222876) (lf 99517145063587) (lf 99517145063587)) (node (lf 95509714816837451367415836) (lf 126455917625396) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1892455) (lf 1117015866312949856) (lf 1892455) (lf 1892455))) (node (node (lf 1171595) (lf 3277083) (lf 8191147086930162090010) (lf 1171595)) (node (lf 1342130966965354530) (lf 1035935128222482476) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 106115557105825) (lf 7895981166252251250712) (lf 106115557105825) (lf 106115557105825)) (node (lf 132507057873069) (lf 846775145766289422) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1253401) (lf 3342663) (lf 7305793448880598712356) (lf 1253401)) (node (lf 1071961176664227982) (lf 139651400097918) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7449731087) (lf 9298113862040845713436) (lf 7449731087) (lf 7449731087)) (node (lf 2105585) (lf 12616958003) (lf 2105585) (lf 2105585))) (node (node (lf 88521357582479) (lf 3539325) (lf 140753327095916) (lf 88521357582479)) (node (lf 1564839) (lf 13423050780) (lf 1564839) (lf 1564839)) (node (lf 105785658228184424664121374) (lf 7896044227642150830124) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8523833435) (lf 8707583853505326350344) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 2483101701) (lf 141304358904001) (lf 130851279847436) (lf 2483101701)) (node (lf 8412526037914533249156) (lf 1135014318951071772) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139100905971885) (lf 117660629778496) (lf 139100905971885) (lf 139100905971885)) (node (lf 15504023753) (lf 9372081021903331885156) (lf 15504023753) (lf 15504023753))) (node (node (lf 1216014783430770703) (lf 3457321) (lf 8781650062872800903194) (lf 1216014783430770703)) (node (lf 33538393350157) (lf 1116999921649516590) (lf 33538393350157) (lf 33538393350157)) (node (lf 1614019) (lf 9371909843336049639448) (lf 1614019) (lf 1614019)) (node (lf 69826572574767) (lf 806234503990509600) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 50029859676187) (lf 3342687) (lf 8191201142220318539824) (lf 50029859676187)) (node (lf 11216124835161333661736) (lf 1026943873429831776) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1744981) (lf 6346436652957855711262) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 13288128563) (lf 2023651) (lf 2023651))) (node (node (lf 8191210140077751713934) (lf 13087637548) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8120639529) (lf 117658348077086) (lf 8120639529) (lf 8120639529)) (node (lf 1144036915530088606) (lf 9150548925446248644652) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 68727732019261) (lf 103363220307976) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1006706695) (lf 9482770504547611443392) (lf 6936714440123032567822) (lf 1006706695)) (node (lf 8486285992611741450374) (lf 1116999920575774750) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8523341883) (lf 123159530176596) (lf 8523341883) (lf 8523341883)) (node (lf 16174882985) (lf 1112496869227397128) (lf 16174882985) (lf 16174882985))) (node (node (lf 12147957907) (lf 3424565) (lf 7231970441589584003104) (lf 12147957907)) (node (lf 846773498580074636) (lf 109964250529850) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12027736550504384708614) (lf 6420241642551826022428) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 140203773452463) (lf 1112518861070893088) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18143888236557) (lf 3309933) (lf 8781532987974186729532) (lf 18143888236557)) (node (lf 1466419) (lf 1117024658312331376) (lf 1466419) (lf 1466419)) (node (lf 6510272597) (lf 7822194198753371848744) (lf 6510272597) (lf 6510272597)) (node (lf 8389566517) (lf 16577839214) (lf 8389566517) (lf 8389566517))) (node (node (lf 106113677910173) (lf 15033983072) (lf 106113677910173) (lf 106113677910173)) (node (lf 4228341787) (lf 138549740404776) (lf 4228341787) (lf 4228341787)) (node (lf 15369789603) (lf 900825490267832366) (lf 15369789603) (lf 15369789603)) (node (lf 1153060609606910140) (lf 6493893502061884063756) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 9740061028098481635332) (lf 3178765) (lf 108861181181966) (lf 9740061028098481635332)) (node (lf 11342766217) (lf 1080956278874701864) (lf 11342766217) (lf 11342766217)) (node (lf 70922862567473) (lf 126459138850916) (lf 70922862567473) (lf 70922862567473)) (node (lf 16040960235) (lf 882803942651101196) (lf 16040960235) (lf 16040960235))) (node (node (lf 954862087519223940) (lf 3350935) (lf 129753110380576) (lf 954862087519223940)) (node (lf 4228243471) (lf 1080969473014235200) (lf 4228243471) (lf 4228243471)) (node (lf 1646729) (lf 7084360458003596869660) (lf 1646729) (lf 1646729)) (node (lf 16175194349) (lf 1071955128611618852) (lf 16175194349) (lf 16175194349))) (node (node (lf 1302559) (lf 3473779) (lf 8707863109667572662340) (lf 1302559)) (node (lf 12416622757) (lf 102264782405656) (lf 12416622757) (lf 12416622757)) (node (lf 6107586587) (lf 9298023796645367906344) (lf 6107586587) (lf 6107586587)) (node (lf 1040503) (lf 6051171642093026263048) (lf 1040503) (lf 1040503))) (node (node (lf 303139) (lf 864774700667502616) (lf 303139) (lf 303139)) (node (lf 68723570860085) (lf 102266258800686) (lf 68723570860085) (lf 68723570860085)) (node (lf 15369789637) (lf 8412580091001303466042) (lf 15369789637) (lf 15369789637)) (node (lf 9445881521099733975230) (lf 7231862344203410636812) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1204359) (lf 70926621089889) (lf 107761535320076) (lf 1204359)) (node (lf 125906229436579) (lf 878307490923020316) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557187741) (lf 139650057355316) (lf 106115557187741) (lf 106115557187741)) (node (lf 13208400238163494748198) (lf 1144052857240010876) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 147337511018500) (lf 3490079) (lf 7305793443383040573466) (lf 147337511018500)) (node (lf 4094042157) (lf 1135001673426501676) (lf 4094042157) (lf 4094042157)) (node (lf 141300197695665) (lf 7084387477402337886232) (lf 141300197695665) (lf 141300197695665)) (node (lf 139104396091621) (lf 12013649934) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3825475609) (lf 3260747) (lf 9445615761434799013924) (lf 3825475609)) (node (lf 62125695688749) (lf 1080980471888609364) (lf 62125695688749) (lf 62125695688749)) (node (lf 1966280) (lf 9150593952646429409308) (lf 1966280) (lf 1966280)) (node (lf 1007733) (lf 1071960077420576828) (lf 1007733) (lf 1007733))) (node (node (lf 87421577519247) (lf 3441023) (lf 9445804952201567518828) (lf 87421577519247)) (node (lf 2023591) (lf 125354795368476) (lf 2023591) (lf 2023591)) (node (lf 123710025195679) (lf 9298023798844391161900) (lf 123710025195679) (lf 123710025195679)) (node (lf 16980599019) (lf 7231862342004387381256) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4630814725) (lf 141304224751809) (lf 9445732841830971326476) (lf 4630814725)) (node (lf 3154452519) (lf 810734803673841694) (lf 3154452519) (lf 3154452519)) (node (lf 9298023808194401697964) (lf 131954281152576) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16175128745) (lf 135800423866400) (lf 16175128745) (lf 16175128745))) (node (node (lf 95667109314694) (lf 3244331) (lf 90170691190816) (lf 95667109314694)) (node (lf 59926403915789) (lf 109964250480692) (lf 59926403915789) (lf 59926403915789)) (node (lf 1613893) (lf 9372026936926361485336) (lf 1613893) (lf 1613893)) (node (lf 110621361578709332567834670) (lf 846775146974248992) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10404369013426501156891) (lf 3391845) (lf 8191237171017337569328) (lf 10404369013426501156891)) (node (lf 106114751783081) (lf 1135030260728823904) (lf 106114751783081) (lf 106114751783081)) (node (lf 14295916741) (lf 7822194193255813709854) (lf 14295916741) (lf 14295916741)) (node (lf 2056371) (lf 1062958375723958342) (lf 2056371) (lf 2056371))) (node (node (lf 53328528793625) (lf 13087703092) (lf 53328528793625) (lf 53328528793625)) (node (lf 12416622745) (lf 138549069316126) (lf 12416622745) (lf 12416622745)) (node (lf 8657838113) (lf 9372026947921477763116) (lf 8657838113) (lf 8657838113)) (node (lf 114852675792889672658419772) (lf 8707745983091911983112) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4764852231) (lf 3227907) (lf 8191093037137563779086) (lf 4764852231)) (node (lf 26940786647049) (lf 1144021518340046878) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953575611) (lf 138552693194836) (lf 12953575611) (lf 12953575611)) (node (lf 1080990369708572840) (lf 16577003528) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 10537345157) (lf 3408183) (lf 8781496943784004911136) (lf 10537345157)) (node (lf 1062952877763625100) (lf 1135009370007896122) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 963880284776317062) (lf 900814493943431196) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1144046262788341934) (lf 1153057305031344160) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1279055281669775386) (lf 3260783) (lf 122058407919676) (lf 1279055281669775386)) (node (lf 417811) (lf 1144046259834699888) (lf 417811) (lf 417811)) (node (lf 6510272537) (lf 7084333443002902364200) (lf 6510272537) (lf 6510272537)) (node (lf 16980582645) (lf 1071986465699643500) (lf 16980582645) (lf 16980582645))) (node (node (lf 123708011454623) (lf 16107266160) (lf 123708011454623) (lf 123708011454623)) (node (lf 138001394393243) (lf 105564659515436) (lf 138001394393243) (lf 138001394393243)) (node (lf 8634112179769926238370) (lf 1008916279371497518) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023726687) (lf 84671790792716) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1188972293469052934) (lf 3293453) (lf 140747018862606) (lf 1188972293469052934)) (node (lf 101716168319113) (lf 1144021519011135528) (lf 101716168319113) (lf 101716168319113)) (node (lf 96718788228421268288241712) (lf 136354877866086) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16846282987) (lf 12013633548) (lf 16846282987) (lf 16846282987))) (node (node (lf 2080579607) (lf 3522881) (lf 8781650066171335786528) (lf 2080579607)) (node (lf 97318524477583) (lf 1135012668542779456) (lf 97318524477583) (lf 97318524477583)) (node (lf 1486246157188972610) (lf 7822257242551085383708) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 17248952559) (lf 1153057305299779620) (lf 17248952559) (lf 17248952559))) (node (node (lf 52229017165851) (lf 3375481) (lf 9445804930211334963268) (lf 52229017165851)) (node (lf 9002857885867424759972) (lf 117657945423896) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967070875) (lf 1135017068535447592) (lf 14967070875) (lf 14967070875)) (node (lf 2089207) (lf 8190993954647226564616) (lf 2089207) (lf 2089207))) (node (node (lf 15235063971) (lf 963877532842246168) (lf 15235063971) (lf 15235063971)) (node (lf 35738221977645) (lf 117659421818926) (lf 35738221977645) (lf 35738221977645)) (node (lf 125909316706469) (lf 9150539925943575281722) (lf 125909316706469) (lf 125909316706469)) (node (lf 70927023841401) (lf 8707601870102859120652) (lf 70927023841401) (lf 70927023841401)))))) (node (node (node (node (node (lf 155655) (lf 70927023808609) (lf 7305703363693911605260) (lf 155655)) (node (lf 55528357437477) (lf 1116976279800709144) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723839311901) (lf 136351119769646) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443547813) (lf 9298239982621621616704) (lf 16443547813) (lf 16443547813))) (node (node (lf 756688309476966532) (lf 3260687) (lf 6493992588950267789338) (lf 756688309476966532)) (node (lf 11879653513) (lf 878304193461829676) (lf 11879653513) (lf 11879653513)) (node (lf 106115691421857) (lf 138555109113976) (lf 106115691421857) (lf 106115691421857)) (node (lf 62129722662957) (lf 1071955127001006092) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10268893319) (lf 3293509) (lf 7231916400593078714404) (lf 10268893319)) (node (lf 131403384938639) (lf 117661167542358) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925259) (lf 9297996768450533867548) (lf 1925259) (lf 1925259)) (node (lf 16175194289) (lf 12013928496) (lf 16175194289) (lf 16175194289))) (node (node (lf 52228882915343) (lf 3539321) (lf 8707863110767084290118) (lf 52228882915343)) (node (lf 1564857) (lf 138548666662936) (lf 1564857) (lf 1564857)) (node (lf 69825498701911) (lf 900815594528817196) (lf 69825498701911) (lf 69825498701911)) (node (lf 17249018101) (lf 8191047997842755108872) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 1597579) (lf 141304359002353) (lf 108861046964236) (lf 1597579)) (node (lf 125905424130181) (lf 1008892087766876188) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115557138605) (lf 126456320278586) (lf 106115557138605) (lf 106115557138605)) (node (lf 16040911015) (lf 9371954913417183887446) (lf 16040911015) (lf 16040911015))) (node (node (lf 94567463469188) (lf 3293473) (lf 8707755000186771390490) (lf 94567463469188)) (node (lf 7315234853) (lf 878307492130979886) (lf 7315234853) (lf 7315234853)) (node (lf 9445602264933595545760) (lf 7896161310237346398232) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1080994218402152620) (lf 1153019920428040206) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10805780617) (lf 3277145) (lf 130852890460196) (lf 10805780617)) (node (lf 62125695672361) (lf 1008923977362178134) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430150867) (lf 9371972895929856196636) (lf 14430150867) (lf 14430150867)) (node (lf 111830139851395718072385586) (lf 13154312260) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 122606218043535) (lf 10470121500) (lf 122606218043535) (lf 122606218043535)) (node (lf 3825639465) (lf 139648446742556) (lf 3825639465) (lf 3825639465)) (node (lf 122610245099679) (lf 1144024268058640428) (lf 122610245099679) (lf 122610245099679)) (node (lf 17114816699) (lf 7231916385199915925512) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1155205) (lf 141303956250817) (lf 6051252710184853962766) (lf 1155205)) (node (lf 11342766215) (lf 109964250300446) (lf 11342766215) (lf 11342766215)) (node (lf 1564735) (lf 15034024032) (lf 1564735) (lf 1564735)) (node (lf 16175112393) (lf 806222407751811080) (lf 16175112393) (lf 16175112393))) (node (node (lf 10109185075051814371347) (lf 3178801) (lf 6936768493214165762080) (lf 10109185075051814371347)) (node (lf 103915728511117) (lf 1035935128759353396) (lf 103915728511117) (lf 103915728511117)) (node (lf 1026930679425286276) (lf 8264852999531353325596) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 140203907735787) (lf 1112497970349654048) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 120407194837147) (lf 3424615) (lf 129754184122416) (lf 120407194837147)) (node (lf 132504104607913) (lf 1117018065000661092) (lf 132504104607913) (lf 132504104607913)) (node (lf 122609976631495) (lf 963880282023968798) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007157) (lf 15838576691) (lf 2007157) (lf 2007157))) (node (node (lf 10625612834976808796184) (lf 1638539) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12416524441) (lf 102265856147496) (lf 12416524441) (lf 12416524441)) (node (lf 17248821409) (lf 7084360467899201519662) (lf 17248821409) (lf 17248821409)) (node (lf 139105067180221) (lf 8707754990291166740488) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 10134610055) (lf 3383707) (lf 7231970431693979353102) (lf 10134610055)) (node (lf 10920724719606218145800) (lf 878300894658461736) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12819325087) (lf 138552827412566) (lf 12819325087) (lf 12819325087)) (node (lf 7449976939) (lf 806222408020246540) (lf 7449976939) (lf 7449976939))) (node (node (lf 12147990661) (lf 3440955) (lf 8781532972581023940640) (lf 12147990661)) (node (lf 3288719375) (lf 954870336271843392) (lf 3288719375) (lf 3288719375)) (node (lf 110514274869385) (lf 9150359765465805717532) (lf 110514274869385) (lf 110514274869385)) (node (lf 70926084202545) (lf 882803944261713956) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 12684861595) (lf 3441009) (lf 8191246189211708604484) (lf 12684861595)) (node (lf 1482805) (lf 1144052853146370172) (lf 1482805) (lf 1482805)) (node (lf 8120967193) (lf 9297969753449839362088) (lf 8120967193) (lf 8120967193)) (node (lf 16980549845) (lf 5239505895649074839560) (lf 16980549845) (lf 16980549845))) (node (node (lf 864779649745649816) (lf 16913031292) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1126004372998078618) (lf 125355869110316) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 59930162274341) (lf 9298276001523035996206) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304358887647) (lf 7305631306099873546252) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 9518817198302440767492) (lf 70927023611969) (lf 8781442889593360089100) (lf 9518817198302440767492)) (node (lf 88255274378863047984037892) (lf 756690508633669660) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570745373) (lf 105565196386356) (lf 68723570745373) (lf 68723570745373)) (node (lf 130307497435301) (lf 1080981571735781462) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 900812294652502150) (lf 3162395) (lf 6936768489915630878746) (lf 900812294652502150)) (node (lf 1342104577880981538) (lf 954870334929666092) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 141300197744801) (lf 8855193843688383250456) (lf 141300197744801) (lf 141300197744801)) (node (lf 13429788193594314407980) (lf 1112477078420455438) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10671546503) (lf 3227975) (lf 103365099356196) (lf 10671546503)) (node (lf 1071953480082833550) (lf 131954818703472) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5302181903) (lf 1135017067730141212) (lf 5302181903) (lf 5302181903)) (node (lf 17248952557) (lf 1071955129416925232) (lf 17248952557) (lf 17248952557))) (node (node (lf 88521357615247) (lf 3391869) (lf 130856782774366) (lf 88521357615247)) (node (lf 1564851) (lf 94568469331996) (lf 1564851) (lf 1564851)) (node (lf 69825364418591) (lf 9297969755648862617644) (lf 69825364418591) (lf 69825364418591)) (node (lf 2056315) (lf 6936696422425988169736) (lf 2056315) (lf 2056315)))) (node (node (node (lf 7158066364012550996100) (lf 141304358969569) (lf 9445624755439914237964) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 1116978478823964700) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139101174472877) (lf 139650460008506) (lf 139101174472877) (lf 139101174472877)) (node (lf 9076870067985174806694) (lf 9150666047623862812768) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1215997190170861574) (lf 3375401) (lf 130852219371546) (lf 1215997190170861574)) (node (lf 33538393350181) (lf 1035935128356700206) (lf 33538393350181) (lf 33538393350181)) (node (lf 1597507) (lf 8265105198911463276568) (lf 1597507) (lf 1597507)) (node (lf 1957999) (lf 16577151002) (lf 1957999) (lf 1957999))) (node (node (lf 828750302635278472) (lf 3244383) (lf 9445795905419894161444) (lf 828750302635278472)) (node (lf 91882494649641645491191848) (lf 1117010368419266646) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14430134419) (lf 9298275991627431346204) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 1112519962998456388) (lf 2007251) (lf 2007251))) (node (node (lf 8191210140627843104918) (lf 11275427880) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362543129) (lf 105563719991326) (lf 4362543129) (lf 4362543129)) (node (lf 1008928926708973726) (lf 9298113870836938735660) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 2072701) (lf 8781442887394336833544) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1613957) (lf 9482770506747171700928) (lf 87970459942926) (lf 1613957)) (node (lf 11745419399) (lf 1080950781316562974) (lf 11745419399) (lf 11745419399)) (node (lf 8523358271) (lf 16913072252) (lf 8523358271) (lf 8523358271)) (node (lf 15369576617) (lf 792708304630841352) (lf 15369576617) (lf 15369576617))) (node (node (lf 10403111059) (lf 3326257) (lf 8191147090228696973344) (lf 10403111059)) (node (lf 130304812884133) (lf 1144021519816441908) (lf 130304812884133) (lf 130304812884133)) (node (lf 12027736550504854511682) (lf 900812294920142876) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 140203907735727) (lf 16577200160) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 8043618171440365453450) (lf 3195245) (lf 7305793462074738245692) (lf 8043618171440365453450)) (node (lf 1080969475564880044) (lf 1117019164512288870) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1108003719927611542) (lf 9298239963929923944478) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131061) (lf 15972810803) (lf 8121131061) (lf 8121131061))) (node (node (lf 10625756967207516225560) (lf 14362435670) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1531963) (lf 123156577386536) (lf 1531963) (lf 1531963)) (node (lf 6778806307) (lf 8855274920576303972398) (lf 6778806307) (lf 6778806307)) (node (lf 1153060609606975724) (lf 140746616209416) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 13356032135) (lf 3260681) (lf 8191237152325639897102) (lf 13356032135)) (node (lf 11342766245) (lf 963877533915988008) (lf 11342766245) (lf 11342766245)) (node (lf 17114325151) (lf 136354475212896) (lf 17114325151) (lf 17114325151)) (node (lf 909419) (lf 792710503654096908) (lf 909419) (lf 909419))) (node (node (lf 954848893111255172) (lf 3195197) (lf 8781541979780278698016) (lf 954848893111255172)) (node (lf 61027123601455) (lf 1008913531800387648) (lf 61027123601455) (lf 61027123601455)) (node (lf 1646789) (lf 8412499009715336232988) (lf 1646789) (lf 1646789)) (node (lf 1657386792662171696) (lf 12013830180) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 103914654638221) (lf 3359091) (lf 129755526299716) (lf 103914654638221)) (node (lf 11363716797751741530148) (lf 94568200896536) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6376087635) (lf 7822284270745919422504) (lf 6376087635) (lf 6376087635)) (node (lf 16443416757) (lf 76974940848136) (lf 16443416757) (lf 16443416757))) (node (node (lf 1008911880453079192) (lf 878294296514854936) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 35738222026781) (lf 138550008840236) (lf 35738222026781) (lf 35738222026781)) (node (lf 13134568224772871192612) (lf 9298023803242437673012) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 140203773386943) (lf 9445453618654073847820) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1335429) (lf 70926889525345) (lf 8707709956493916209164) (lf 1335429)) (node (lf 125905424130211) (lf 878300893853155356) (lf 125905424130211) (lf 125905424130211)) (node (lf 95509714830349899516968988) (lf 131953475846196) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 61029808365639) (lf 1135039060915486832) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1269899) (lf 3293467) (lf 8707655920994969059354) (lf 1269899)) (node (lf 1342130966965370914) (lf 1080958477897957420) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 141300197728433) (lf 8264916047727113371672) (lf 141300197728433) (lf 141300197728433)) (node (lf 139104127639781) (lf 882803942785318926) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 18143619768329) (lf 3162443) (lf 107763145932836) (lf 18143619768329)) (node (lf 1450033) (lf 963886881576763476) (lf 1450033) (lf 1450033)) (node (lf 16175079625) (lf 8265105201110486532124) (lf 16175079625) (lf 16175079625)) (node (lf 17248952497) (lf 12617441340) (lf 17248952497) (lf 17248952497))) (node (node (lf 105014166282383) (lf 3359103) (lf 140753461313646) (lf 105014166282383)) (node (lf 1564823) (lf 116558702215196) (lf 1564823) (lf 1564823)) (node (lf 105785658228184424395685918) (lf 9150422824656682041388) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 8523833403) (lf 9445453616455050592264) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4630585349) (lf 141304358772929) (lf 140746884644876) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 756691608145297438) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139100905971869) (lf 123158187999296) (lf 139100905971869) (lf 139100905971869)) (node (lf 15504023721) (lf 9298276037806919712880) (lf 15504023721) (lf 15504023721))) (node (node (lf 9961593105864873598982) (lf 3522857) (lf 6493992592248802672672) (lf 9961593105864873598982)) (node (lf 59927477755949) (lf 1135014320159031342) (lf 59927477755949) (lf 59927477755949)) (node (lf 1630403) (lf 8855446045267516456984) (lf 1630403) (lf 1630403)) (node (lf 61030076833839) (lf 738678307805233184) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 50031738724379) (lf 3514795) (lf 8707709976285125509168) (lf 50031738724379)) (node (lf 97318524526761) (lf 1080987068958376032) (lf 97318524526761) (lf 97318524526761)) (node (lf 5704933445) (lf 7822176178857304195102) (lf 5704933445) (lf 5704933445)) (node (lf 2023635) (lf 13289021510) (lf 2023635) (lf 2023635))) (node (node (lf 1318945) (lf 11678081070) (lf 1318945) (lf 1318945)) (node (lf 8120639513) (lf 123155906297886) (lf 8120639513) (lf 8120639513)) (node (lf 1843297) (lf 9298122878036193493036) (lf 1843297) (lf 1843297)) (node (lf 70926889558077) (lf 8191201120230085984264) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 1543577607) (lf 9482761497348356702400) (lf 7231862345302922264590) (lf 1543577607)) (node (lf 1384489) (lf 1134993976845107230) (lf 1384489) (lf 1384489)) (node (lf 4228243487) (lf 125358553464916) (lf 4228243487) (lf 4228243487)) (node (lf 16711753897) (lf 9127223304) (lf 16711753897) (lf 16711753897))) (node (node (lf 12147990675) (lf 3473717) (lf 7305757417884556427296) (lf 12147990675)) (node (lf 1062952877965025444) (lf 1080971125435793466) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 127008023060679) (lf 6641602571436743295004) (lf 127008023060679) (lf 127008023060679)) (node (lf 1144046262788374758) (lf 1071944679626792992) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 33537319477275) (lf 3342701) (lf 108864268189756) (lf 33537319477275)) (node (lf 434227) (lf 1117024662070427760) (lf 434227) (lf 434227)) (node (lf 8120885333) (lf 9297933724652820332584) (lf 8120885333) (lf 8120885333)) (node (lf 7852564565) (lf 17181892736) (lf 7852564565) (lf 7852564565))) (node (node (lf 123705863954589) (lf 15302418532) (lf 123705863954589) (lf 123705863954589)) (node (lf 8254873627) (lf 139649252048936) (lf 8254873627) (lf 8254873627)) (node (lf 15772475619) (lf 8486367060699206123566) (lf 15772475619) (lf 15772475619)) (node (lf 1139548161054703804) (lf 78074720927756) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1188963496369373188) (lf 3195149) (lf 122055320911886) (lf 1188963496369373188)) (node (lf 101716705222821) (lf 1080971124227833896) (lf 101716705222821) (lf 101716705222821)) (node (lf 70922862567457) (lf 136354743648356) (lf 70922862567457) (lf 70922862567457)) (node (lf 15906726115) (lf 1112496869495832588) (lf 15906726115) (lf 15906726115))) (node (node (lf 954862087519273092) (lf 3375425) (lf 130852622024736) (lf 954862087519273092)) (node (lf 7449468943) (lf 1080971125838446656) (lf 7449468943) (lf 7449468943)) (node (lf 745551) (lf 9297969746852769595420) (lf 745551) (lf 745551)) (node (lf 141303419363565) (lf 1153011673150677028) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 18144022454295) (lf 3506547) (lf 8781650085962545086532) (lf 18144022454295)) (node (lf 12685058213) (lf 105563317338136) (lf 12685058213) (lf 12685058213)) (node (lf 12765696389844703002650) (lf 9371810772940340330536) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 974951) (lf 6936615357632695353352) (lf 974951) (lf 974951))) (node (node (lf 319523) (lf 109964250251288) (lf 319523) (lf 319523)) (node (lf 33539064438813) (lf 105564793733166) (lf 33539064438813) (lf 33539064438813)) (node (lf 15369789605) (lf 9150449853951027707962) (lf 15369789605) (lf 15369789605)) (node (lf 9445881518900173848766) (lf 7305649320498383061004) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1335431) (lf 70926621089857) (lf 8191237151226128269324) (lf 1335431)) (node (lf 99517413531813) (lf 954848892238331932) (lf 99517413531813) (lf 99517413531813)) (node (lf 139101174472891) (lf 105565599039546) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040911075) (lf 8265105231896812109908) (lf 16040911075) (lf 16040911075))) (node (node (lf 147337511141389) (lf 3178785) (lf 107762474844186) (lf 147337511141389)) (node (lf 3288702989) (lf 1135014320024813612) (lf 3288702989) (lf 3288702989)) (node (lf 141300197695649) (lf 8265006119719660945432) (lf 141300197695649) (lf 141300197695649)) (node (lf 132507057823917) (lf 9530433550) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3825410057) (lf 3293515) (lf 108862657576996) (lf 3825410057)) (node (lf 35737416622121) (lf 1117009268907638868) (lf 35737416622121) (lf 35737416622121)) (node (lf 1966304) (lf 9298167905236374257692) (lf 1966304) (lf 1966304)) (node (lf 958563) (lf 891820490371940420) (lf 958563) (lf 958563))) (node (node (lf 122606218076311) (lf 3473791) (lf 122606218076311) (lf 122606218076311)) (node (lf 2023575) (lf 126454307012636) (lf 2023575) (lf 2023575)) (node (lf 140202833862871) (lf 9371810775139363586092) (lf 140202833862871) (lf 140202833862871)) (node (lf 16980599003) (lf 7305649318299359805448) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 9463472261) (lf 141304224686305) (lf 9445804899425009385484) (lf 9463472261)) (node (lf 6912548903) (lf 837756401438113822) (lf 6912548903) (lf 6912548903)) (node (lf 9298023808194401697948) (lf 136352327729216) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16711999689) (lf 135800692301860) (lf 16711999689) (lf 16711999689))) (node (node (lf 95668115988618) (lf 3260715) (lf 8191093047033168429088) (lf 95668115988618)) (node (lf 59927477723149) (lf 954870335466537012) (lf 59927477723149) (lf 59927477723149)) (node (lf 1459212463387459588) (lf 9372062965723380514840) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 110620845065368920025317422) (lf 846764698862321696) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10404369013426366930962) (lf 3457381) (lf 8707746005082144538672) (lf 10404369013426366930962)) (node (lf 132503030849705) (lf 1135030264486920288) (lf 132503030849705) (lf 132503030849705)) (node (lf 16443416773) (lf 8855211861385427648542) (lf 16443416773) (lf 16443416773)) (node (lf 1859795) (lf 1071965574978715718) (lf 1859795) (lf 1859795))) (node (node (lf 53330676293663) (lf 12483387450) (lf 53330676293663) (lf 53330676293663)) (node (lf 16711622837) (lf 139648580960286) (lf 16711622837) (lf 16711622837)) (node (lf 1585337444088922144) (lf 9298276000423524368428) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 14020102025499227619388) (lf 8781532959386884407304) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 6936768483318561112078) (lf 9597689991)) (node (lf 31338833158153) (lf 774711504212951080) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953575599) (lf 139652204838996) (lf 12953575599) (lf 12953575599)) (node (lf 1117019166727536808) (lf 1062947927477813256) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 12147990681) (lf 3424567) (lf 7305793446681575456800) (lf 12147990681)) (node (lf 8707709976289488437388) (lf 1135014320964337722) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1035937878814244998) (lf 7822194192156302082076) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1144045712696983726) (lf 806241101328810020) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10805813403) (lf 3285391) (lf 129754989428796) (lf 10805813403)) (node (lf 1482931) (lf 1135043454868357240) (lf 1482931) (lf 1482931)) (node (lf 8120885273) (lf 9150368779262130241576) (lf 8120885273) (lf 8120885273)) (node (lf 16712114405) (lf 1112519965682810988) (lf 16712114405) (lf 16712114405))) (node (node (lf 106113677893785) (lf 16107724912) (lf 106113677893785) (lf 106113677893785)) (node (lf 855787295844221082) (lf 13423181868) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1876069) (lf 1080973873409556526) (lf 1876069) (lf 1876069)) (node (lf 115457138711704186634747966) (lf 8191048000041778364428) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1188972293469052932) (lf 3326221) (lf 6493974574551758274586) (lf 1188972293469052932)) (node (lf 12416524453) (lf 783720902490964012) (lf 12416524453) (lf 12416524453)) (node (lf 96718788228421268288176160) (lf 138553901154406) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1126030764565946594) (lf 9396215820) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 5838675991) (lf 3547567) (lf 8781713116566119088160) (lf 5838675991)) (node (lf 131403519221927) (lf 1135014321366990912) (lf 131403519221927) (lf 131403519221927)) (node (lf 1794243) (lf 8264979100320919928860) (lf 1794243) (lf 1794243)) (node (lf 1974511) (lf 846775148047990832) (lf 1974511) (lf 1974511))) (node (node (lf 18144022421519) (lf 3408249) (lf 122059079008326) (lf 18144022421519)) (node (lf 466995) (lf 123155503644696) (lf 466995) (lf 466995)) (node (lf 14698569883) (lf 1144024267790204968) (lf 14698569883) (lf 14698569883)) (node (lf 2023655) (lf 9445372551661757775880) (lf 2023655) (lf 2023655))) (node (node (lf 1017911383462019235) (lf 1008889888743620632) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 35738221977629) (lf 123156980039726) (lf 35738221977629) (lf 35738221977629)) (node (lf 16443613413) (lf 9298239979323086733370) (lf 16443613413) (lf 16443613413)) (node (lf 70927023841393) (lf 8781388846397831544844) (lf 70927023841393) (lf 70927023841393)))))))
set_option maxRecDepth 524288 in
private def p37697 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b8c0db9279083a12a24e7c55f139d107696689b7134e10b420e89b3051a26fa93cc09508be49e2969ca410b824102571cae30b824b4682089aaa59b025c04992cd21250f661ac813307b12bd61ac83d895c706dc04b8095035a17040db9277147e1ebc8a58a4524922bd428b8ae2a593025c04a92bb87160e1c0d54a45812e025495d4a3f948a452c4018a3f036e49dc4f44a3f948a452c40c92c9147d291696481b7012e024c04a87fb0b8206b4967898114b6291451b847d07d2101c0b98a0c946f025c04a85c1035a0eb41d88a3714a6211432b851c948b1e443ba8097036e02542e081ad259e1fec47b8999132e1f7c357830f14761ad451fca4f0a2e29124c0d2cf0ff623644178a3f14a60fc43b983b10e9211f447d898313021e12967c449089e28fc46c8a5aa59b055480452cb9332265a964d0410b82452c40c89dd212b145c4e35041812e0254820909502f24192820c097012a05f40c19040a58f15cc0c3813aa58b0e5c25552c383c612a2960c78d24314afe957809ca57b025c04a810501be06ac4dd846708c226fc8d089c29207262c48152bb88c212ac1c581aaa57346f443a52b789624ac601d92b101354ad62b389a2a56712c404e92b1897e4abe43f88f512114ab6235830b25570e6c0d552a9921e25ec44252a7a38602d2952d27713554a8e287805d013e4a868e180b0a4cb02549324cab836e025c01380250026006c04a929f035a16ac23781ab1956274c0e289a2a53f26ac0df89d2a53b26ac0dd89a2a537260c46a48e39332238a94cc1bf13d94a5e0dd81c51499282e59e81c514154a56235830aa503269c94089aaa527270c4f0880913d14a4622f928aa51f17cc3a2528da4c20db2945c245067a0c2a944c7650d3a1f3a943c73b0fa549d623686d8a4cf0f042318347094948669339218a3ab098c1c191d5115d49be3038234a4cf499c93748d988d249d2432c86511b10db61ab836ca50b270c40f89dca5071df43cd87f0a50306e44e1525183c6025c0499250a4ff025c0498023002603bc079843702e549f64cc897c96b32d6440a881115e92d665ac881f15f949ee4f28815138522d64b588b4a4f312ac1c4830aa4ef025c04a85a3035949d604b927386c21e9c1f352718d421f52937cb0110422d02936c8fb24d7260c4c052698eca1f4a0dec1bd1481499e403880915d94996367830ea48f025c1b09246a4c722d44b58984a4c3234c4bf525f820a11bc0d541b1820a11840d541ad835a0e5c0d8525d8392496e43b898b1141496639c87ce92df11bc4b752578ed21f4a92ac86511f9491e22e83de92df025c04a8111248d25264b5894890cf219c4b7872691f323e4469c99111a5494e3d387f491b7219c46d83829167260c45949439332250a4b4c96b12d149462188172a49f1cf41d0447b91ee11ea926c2ff0741492e3cd87cf05921f4a924d24910321ffc580524995fa20345b352478b5606d28d6c361235949161b0877d0f4e1d12921c35f06f948fe049923f24830a94153900c96c72d7c5b1880315f146b63d391aca47f024c7f8d10b055a3fc291ec2d9084e08d291dc20704c548e64a18999115d48de15686690d1d0c463cd87f2861f0c3c1ca8310a46b32642b08c92a46707ec12a47d986c20f8439983a08fab1f6439587d4a4630d843d083e49c731e0408485270a9938de1b083de9ae31d9c3eb4d6f889612041c191d511ed12b66b98d710aae35ba254c4ad070e12a2702ce051c6e200c71c522f906e118c3fa522d825e05ae0b59228a4570384914c093008e0292913c12f03360e82912c3c303b204ba911c49d091a0e82053c09305a20124053522192a224164bd8904a43f0e5425248c58096131a17dc2fb070623144c188dea43b12dc26f521b8126012c053521996c62ce44078af8995f32bc1cb87f6a42f1cac39d8540996b0b0c0534cb3821204ba657c77d0a9a1cec3f84cab820a040c2d78505005d32a66548cab1966155465c4ca9994e32bc2ab8ca8994f156c2b08ca6995b32fc65a85571959485604a80bca427170c2d9521180720ac404e920f8662483643b898b1191482e04980a6a413262445c485f813a21e442f89050981481e1dc84a6a40b12c42f384c0a40712c42f3803d098123063b2874490c3218446052018cea14228ffc7130a3d47f601e84b1098208448fdc907115b24cc45651f98af21d128fbc6f90cea1a9a45dc98b117547d617880b2a3e702cc8dcd1b9117547c62be8508a36b00e48da809ca3df1bfc28e51ed8e161a9a8f5c03d04ba016c03c51e98cde0ba414851e78eba1e328f2c01f002e478e143808aa3c30f2414551df878612aa8eec99112e1242e4c4890aa3b71b9434651d98cd21a328ebc38311a247564cc88daa3a7117c18a51d184f2022a8e7c8b9131221d28e6c05d0165472e140808aa3931be428e51af88de1e6c8d751c78166471627c8290a38721d48e0c989110146fe09283a0a37b262444751bb912246e64c58882a36f2554499887ca36b083c8d9c879115725ec45551b18ea61efa8d7c77d0b4620a43fa40d381a6037401751ad88d20f9a113c4690f4e0f8a10bc217044e00ba8d5c77d0daa46a6128862ea34f17342f651a5821215328d1c28504e60e82714c7770ef238a28d0c3a507d611f28cfc5cd0c3508861098221005d326e1d283af1935) (ReplayFast.packedGroup 6 0x24c07090cd148a2b8c1bb82f308820b6404a8097036a04841cd830b0222141c38786a514761b6431989ce9477141c4ff802502a6024c07090cd148a2b8c1bb82f308820b6404a8097036a048451d870f0d4a008c00980ef073e1fe43009216947727fc0128153012603848668a4515c60ddc179844105b21c3c1d7c0250a0e1a94427864b138d0bce04a8a45012e06d41cd830b01260384866812101f227fc012815315c60ddc28388d908420bcc36d86a9247e2a8454b8a7f0d6a49241d7900e85e700940a989ff01c243345228ae306f20bcc4f8d14b036228ea179c02502a627fc04980e1219a29145718097084202540da812107360c2c07c83770ff60ebc7398e6f1faa0bcc387923e875f038404a90631e123c1488482a505e72a244f88a7f075e0bcc6b74ae3812e004c0118095087e03b423381210369291607090cd13fe054c012809703362914398872b06f20f9c21f4a4581c24334522877b0f1a17145244a858162292e03b8881910226244344a498e2a147a522c0e1219a009404a9063148a452c2e2885710a249943f3914905ee26da522c025147749ec4f04a379482295c40a8a5294330154509c09d141b21dc4c5886b00ed248649084fc93ff27b404989fe9417119c1ef49ffa012056489949ed812e424a4d0c463094906c63bd878c804b00944f289a103c607940ee81b11356269c04b80930026008c4f689bf02663f6c0768377084e421c15289b293db004c0118a0a934327944d0914b004a025c009802313a627fc4008817078a27a44ee88d908c649944df84a5136e2834849828d13da26cc0ec842701d92836216828d1365282e20c80ec940f25ec43649ff93c2204c4e949fb861e28ea4d1c9a314320fe450949a387f6103c54249a1804a12649238507012627944df89fb03aa26ac4ff83f507f226ec4d982d505b608ac352884713c2268c4d049ff935612640d88505012e0254847905f1346061c4f09135106216c24fdc9e5134e0fec89949a3893206c44e99247137e04cc4d381df256926864f28507012e024c84783f507f226ec4d982d505b608ac38486a48363491c4df809703c607744d389ab07f604cc84740258a0e02544d080251346212c0d8830f08be27d618582510dad06c607080952092141c36d81b09347038404b907f229629142549279134612ac22e89ed935626dc4df8133051a269c21689b29347268401283c515c62792012c8d908c649dc01289aa9343038404a9049012e41fc4d08187219e253c46c8463004b038404b907f01263f940128013012a26fc1e88133218e269c216842913660a3415289b7216e4a2c11749a181c202548248097135606b452284df129e1f9c0d8c9b705ee434a070c1b113ca268c07081b7086212a44d080e11082147a4d0c1b113ca268407081b7108629144d549a19342268e96689a69343410407081b1134206dc4a789e5086220ac25449a181c206c492889e4929f14142d892990b5903860d880e113c920ce93e89968387220c0dfc98b129d03860df81b701c24b2441989ed036e025c04a8505035a16b408881ab08ce111c2c289d3138627a44df81c3038a1dd43cb89a713461f844d09255257927b63fd896f243120ce0d889e51066038404b81b7012a06b42d092c9037e27b48a5883b139f27844e789a293db1fec949896f8ef6479a419c1bf13d203840db8097012a04140d58467137e1e5c3ba81b113ca111c1cc81ad0b0a20cc3f08997259a26644d388f7257920ce3fd81bd2525137e04b8095255903860df80e11386452c0d8850509be41042da89e910121e0494e89e1037a279226fca5b14ae2024529877b037a4a72070c1bf0a0a03842d89041253e2902070d2d3253a1fec0d881b7012e024c2e09041259a28dc52b92cf141a20ec0b98a5301c2037c1f48a49147a11f43a6841d91f20db20dfc1b7037e49dc96b41bf89be06dc20e9277036206fc41485c12082295a0dfc1b113ca452c3be81bd037e4a144f0441d8a3e06fe0d881b7012e025420e882710662bf459e81bf1416497c52b44dfa53a270a20ed095229616f46558aec837b0f2c8f341b1883a137c0d88aed1956137c20e81b115da147c5a088030e2a452a0d8c1b7083a06f428f8097012a25bc41a81b109be10742828a4d0b6241024b7c1bd078606dc255846325a9137e4fd81bd083a1ebc0db8097012a137c0d6810503561fac230929689bf26ac20e8505208216c420e81bf13fe270a0dec41d09be27b44b781bd13ea27fe41a851e93eb27d44fdc5bd229527d620e89d293db137c20e81b713da27d44ff8b2513f62bb452288310abe2ce24fdc41d1956137a4fac4df13da06dc20e8a4b13f632ac4fa8a451062156c5034a4b89be07142de85670aba452c596883115d127b620e85050b5e27b226fc41d036e141404b809509be16b40d689eda082292c526855d13d9137e26f841d036e141494c85b125a14a6604b809508c204440d544df883a1ebc0db8505012e02540de81ad259216b408884df252f1c5442944df8f02009c00d914b24324b04397854f09d2137c31c8518837b06f4576929713fd06f60de929913e906f60e281bca5af32ac4e152d1836e025c04a81ad25a14b5620e81b70a0a452c52285b1208229344008a5a947f118c41a84aa883b107451f89c295c727843fe89e8883b)) (q (ReplayFast.packedGroup 6 0x11fa2dfc52f0b7d0c463be8310906b20d4933522f8efa48ba0a5c0970295053e04b814e82a3025c0a844e1896e138226dc4b709b5030604a80c08fe31df43f84c9b8762326a1f3c36107cd0f961b083e48ff31df43fc47f38efa1fca0a6c097029914ce25c85328153024c05440a38126028a3fbc77d0fed46a63bf91a88c5f1dfc31744dd896e13722eec4bb0bb9132625a84c8898f12d426341ff86c607fa05fc095017d02ee04a80ba814b024c05251a58f0246922a5c7810a95154e3c085528a9b1e042a645518f021542714c7731c51231625a88c492bb1b042ca895d1263257c4985301874204a41ba80eca5ff240c43552fd8c421d1297dc27b04654be617e83a092c324cc4b052f78bea18143a252f58fba1b02979c3050db14bc6026823290bf00ec15e85e710bd4bae03092eaa5df0ab404e52ed89160c0c1a852eb80c60e828eac98100ee0ecc8ea52e9855a028291cd23904c54b9e26092e5a4421a32971c55900ed21ce47a887281230a1c047c08f00220242970c05b13014b7e02d9264a3bb0e0c39391dd11b908e613f83a0846308e400b8230817b0254034830701794b763b287d6a5b70f0c07652d98a52160a96bc19d07414b56005813ea5a700ec42f52d190c2225a470c38311fe2382571c85315c62152448c98b11213f560e8807d114b3f5445252cf805203ca966c3c109454b2633186610ba218ba960c043050208e295ec2db0471131625a84c4a51702542be81a325154ad680a92ada1b2055484d529f90d621de4c58876a53b11e461852999ce630da94bc4b500a2131a949d2770135089e1b08226a517053400e80baa50b40c40ac90aa96bf1e941ef48b996be22e293ed20d066549ee02f8041010d49e63f483090db548fe230923f03650f8e1b0846707c549de43b898b10d6499608d8076a4bf497c0ad81571fb9497e7f481592105494e5308a8b063e2a020f5c5c103d549466218c37100e30fa924c36107c548fe1c584a2a44b1ee483e52198f7243e28f3ca37038d44d62398332a18f11d420949479306251a467c8f5119d42560f681e907861292847c5270e89421e13e812b010d1bf637e878b109d25c64b887269fef3fdc09f505f808e059406580f4a083007c119489d926e22727fbc00b052928ee0ab8a3a9fb7177c3464fd592be21ba265c4b509953c2623c8e73987a145c6184e6f823601f26b7c5bb02360722436c0210a1101fe4bd886d00fb01fc000807c968313bc5a04d6d872e128a6b3c33510da25ec4654cab820a48925b3ca3703a12d8e37f851896bf26244804b59848a0c325aac90311410f861b083e096831c5428c488f911e262444f4b3d80be485259cc05f007e022a596c67d0cf61d12592c47303992c0611a837507412bf617380ae95f30a843474aed808604b413e809095d31cb439c87d695c71d743eb4ad98f420f82568c4bb0e892a862dd811b03a12a26173833291df262c4774a5b9ada0fac6b34a578786128a529d2091299293e2e381ea949b049c0444a4585c20a42520c25d1fed28f62e0851e92a7254c20988f192be23c251dc3d1082521fe47a887e947311e40e64a3792be2292505c8c9066527fe45c8989118d27ee2bc854f8f02153a4f6c09313d927c604a89ed80be02ea4e7c033013926663c0877d0b59265e38086d8930300cc03c489592be22524aac8fd01390d261608348893f123c24f83a092730d941b1802e91fb46dc34748d58c4a139490e485190ae1b3c42848cd92662332144c28902560232422c195032e0e82416c23f233d1fd68db868c8f8724cc4aa47bd878e04ba3c6c5030b5d1b1e36385088b7f04342a644838efa11a492943df8efa1fd21bec36108420df41ef804d0432032c017447f8f221dd43ff86b50fbd0ebe1b08a0a83d71c0c28f41b581c2004c011815313fe06d41b980ed025243320dac9ff07d200940708095036a0ebc3fd84830f1a290452b92cf14a611fc47b8999132e07ac4228981149e296c3ba87910fbe1abc35a89fa83d70ebc3fd8025036a1e3452089ff07d20384967847f11fa23fc49c81530126025452690cd03d640248318115024e3ea401980550b7e144c542478d89060ebc0da89ed13fe054c0128505012a04cc4e7878d0b621f0a3c6c50701262364220843f15b20ddc41682d90d4a192c28c4483875e06d44f680250f061ef42418a410266273c3c68ad08f7b0ebc0da89ed004a295c09989cf15ba1e3646c885089070ebc3fd89ff07d203841d8848311fa23fc4ca88fb130623543c181b513da00943a4836d0f1a236442889cf147a296c1bb84210f2228e43de8681247d273e07090cd012a17143e1d063030e45123c6c3af0ff627fc1f48153004a024c220843f06ee0b6434087c2875f06d44f6802522960ebc51b81330f1a23645688add102a2b623c6cb6314762bf43fe8b00875f27fc0a9801300461dec3c683790ec203d20dac9ff02a6009407090cd148a2b8c1bc81b5073227c41d789cf22950ebe4f889ff004a054c04980e1219a29145718377036a119c22082d908de0eba4f8c9ff004a054c04980e1219a29145718377036a119c22082d90e1200944ff815301c243345228ae306f227c251dc809102a2d9a0dac9ff004a054c07090cd148a2b8c1bc81b513e1273e3c682f396b22be45af881916a906d64ff802502a6) (q (ReplayFast.packedGroup 6 0x513e4938910a89b22940e4542985ee4d5a2fcc5810afe17e2305c1a30afa02ec05f8509003a0c04a1481508bf317e43058744a8971afc4b08888a8931554268544782f24c62a04c0552811511630482349c1f151470745d9849a17640ff54438bce476aa20c87926c714d49b1543f82ea4c92a1ec1110aa1476e33391daa87715cc288888ca5f302ec97c9214a8734f640505437860e0c241d05435801247a2a19c559039150c60d381a907414be623592f88a5f14bc2a7542f8196053aa16d42725bd4d1e96f805b0a1615149a3542b8a12053ca14c7a907c1509e4358877264550960ba80c08a8f03342a38532a84708740175421870e06baa0fc17d283b15cc09d541b8cde0a42a0cc06700d20e8296bc1a125ad48e611f92391059505e8ea85b4a82b015493b541382564baaa08c01f046947c659691f0a81f4a7c96f540da37202d2a05c4b7240150260c185bb27fe501e0e49405946e221aa01c86923824ffaa00c06f07414ffe289818301614ff638686a6a7f70174287817902aa02c48e1809aa7f319d48f8c09723e14fde23388fea7eb0ef409753f382364c9a9f8d3d901354fbe30088c4a38f0b9c0fa91c6a7db00fc05243d587aa0f5c8ee53eb8c4a19729f4c2b10139262601d8988a7731d8c9dc53e78c02499a9f2d3d723994f8e289818701694f86076876f01dd4f7e05e884513e14f761dd9242a7b702749ecd2af09814f5e441887701394f5633c93d38cee1d129e8c03b27570b9c9d591cca79f03b4077876f24854f3626982e10c2a1b624c4c98901394f2e2a284d0a7930a94998c66f03ea4cc29e3c29f0cde273c43f8920a78b177c26053c391be24b29e0c51326154efe12b8078a77b013c26353bba676220403a53918a264e429dcc3bf03614ede0668532a76b00a411953b3856209749c9d39325c14ec626992a923994e5e43f939681ef00cc158825d139e21f443c88ad140e24144c0807d097e002408a8535041a0d9c078c0f7002a03c29d7c2b104ba273c94f8980a75b00cc9d5c883275321dc9d3c29f01394e96152809c8d2f1a5c28453a38afe1d129d0d29f01394e7e4a289290bd94e760c79332a7370134119802901dd4e6623288fea72f0a7c4e75395856247ac9c9d29f139d4e460c380b0a71f0a949c6c9cf10ea47049874989931221d29c5c8770141262e43e887510c247044c55389910621dc04f45a58a5a16942a6538790ea028226ac55909a94e16028860f09954e0e42b885527031e6c3fc537f88d21e9c3fc528f8bfe4a3a9bec5ed127a24629bdd1c526154c3e28a930ea6f3473c14853778176019c1d053758a4e15329b9c6750df61a9a99dc51526754dc637a86a6a5ff4bfc25f51bf825a46fa9b7c90b12014db638686030d4d4dae2c99369926224429b3c7670fa502be00480ae8587012416180a2a6cb01940445363920a12fa9b0c7e70b590f8e3d583e2a6bf0e849aec10b021e00ba9add1c101614d6629a84bea6af02dc9aad1b905214d4e3b58612a6a307d4148534f8e7e184a9a6c62509b54d2e032802ea69303d4077876d04560ef4921534790d2242c268534585ce47cc9815343802202ea973c4b10bce4b9a99fd33f05214d069758086a67f230c490533d8096029299dc05523e94ce628186d6a62707f49895337894207ba99ac93312894cce0af9324a6630bdc148532f8cae213a996c30107c14cae0fd802ea65314f43a2530782be4c1a308c5fd0c221d12980c04d2601244e35f896112254c9e02a8076a64b032c0a653238066026a990c30524294c7e01d84bea63b468c1a8531b8a8a2b6298cc05501614c5e15c89cea62b048409483a0a62717dc30f85dca6230c1405f530f80aa4c3617b80b2a6170154059530980d60302983c0cb01dd4c163138254a60719a4913c2e7052547563d3846907c1468617891cca33f061c9638cb5800e02c2657c02901d9329e33382f10d812356312921c850701ac46a427184e20a0c1d04ad980ba13424c8c06b0175263e02a8875238202ca4c5c0b300120a424c4d1c113070b9c8e6497b928a24ac3df497980aa25de17380b292eb00cc8ea4973820a489a42fc4b110bd0a260208288905b1ddc4164971853649024b5c77d195d257e0498cb4927f159c65349378eee467a30ec7770c39186e3bb861a897f12c425f44c38962130a260c4b109811e163b987848fc31dd43f047e38eea1f8a3efc7750fbd133e25984ce89ab12cc26a44d38966134a1b4c35706d10dae1ab836a86df0d5c1b744d189661342491c449234123fe1b08ad891d723fc47548b791fe22da44dc8ff1135246e4c1891a8707260c1c148f59306248a431c8f510c5230e47a88c2913323d444c488b91ea222a46fc98b11bd003e4c5800e9153262c4544577926e15da49ec96b127d24ce4c88970818f2644063492b9322263a494c991127923964c888e491e724cc479492792be249a42ec97b10b924964bd8924921f25ec487488d9312223242cc98910b1247e4c4892a8e4f25e4393491d92ee1c9a48dc9730e4d24664ba87268aef24a42bb44fd923a13f248bc91b09f9237e48c84fc91bb247c27e488d922e13f21c1c8df0705216e46e8382818f2234063400f90b6003a431c863001d217642e800e90b32164007416182c202928e6c50f2399499e02284c6837b1dec0de447f88b2) (ReplayFast.packedGroup 6 0x7d415286bf2b4e0a42ad5d5ab016556e6032808aab6f04540e855b58a0200baad9c30529a156c6093808ea2a740841549152ab5f032c999857f2b5b4f842a080eea083004482055ab9112258436055a98a1a55f2489c50d122655f2ad3c8c312c5569627595a380ca4872ad0c51718dd567e023920aab3b00fc905530d90d24704986559b90c20a52067c0cf031a0532accc377045d565e03588d4ab2b059c945559384da07ec11745fb8c1a17ec3a2495d817648540ba82e112b956461d5836eab1f0d6422988e08c3b08fc30e558d809a0ddc11a802906c607ec980461d8b9a18724cbc305132d2b662878ad8ab1713a428c859f26995626385851cab0f199c336937cab0b180c16891f6a79b01748e0890b279a02ca27ec66905560f4427e88dd112a218409f800b29e9481601e9205120e21843e185e703ea0a9c33491fd29ea1a441b383cf0f5e110aac1c2d3015151be98d805d28de2452ac0c05b0a8a4dac268557f82b60282a87d1bd241204f4147949d82ea5272933c4f324cd2b6648591c100ba2b6405885432a1d55f602d84d2aaf7097403c557985720272abbc179015d556623c9558893f02ec0f7806700d2127aabac6030d5955ce27184c4aae317043878518aadf06644c8556d82362dbaab5d1a3074212441a555698f961ab2ab3c49104ee0d4aa00c06d280155960d18150aac71c64331556180b601daaafc50d09a14b3e014801701e536e602692cf046d36ae6dc85651b55557601b93f2aab716f42dc90faaab316f40e8555784c652dc1b7555587c2053aaa9c4b70a1155462e691dcaa9f0554a78554d80d61372aa5c3c3094d5526084854eaa8f0e5c1c3812e951323345444929925225faaa2c2070412105a5cccba3172e155c5cc541180225042509c0550066284aaa1cba30ac22e6aaa0c04d01e654fe0148234aa7b0fb4607553b8a8654e62878ad880ff01fc43c5537830e4c62a9ac25700f954ce3b387ceaa63168c23787f6aa5f1dcc1db80fd0705549e2a6893e8997184402884caa6b701549ad8078a007400c7f9d5271fe5400e6c882ad0556400a6c8d0172019362e6c58d9d1b1e0fac6cc4d8b9b1636441fa8d8c9b170fc42008d8aaa5b12640f64103820e040c017552b806e01daa94c03b0139292e02a8a4b0165549e15c9016a33f46f48e08513233d1bde37b94ca99534f8c654888300064e2a9f8c03b27e15496086802ea20b0afc15e9104a02f405c89b82bb2215405e15a82b122213fce7f990172a470abc7fe552197ca2f8c2ad8becaa3f042c017499b8f22533c3df892b133502de02e850f016d3fce15c82b3056e3fcaa8ec5030dee1a92a2ec74f28b9546e9358966aa33238c4c652b380764acaa8bc503258f1dfc3be86d6a377015403c4e2580da4872711c04d01d9388606480ec9c3f13fc282839300e224e2654d3e323764b1a49fcca9127e387c2ae85591c45387e71085631c4924fe2b2893f0abe387aa41c04d01e203bc1af9482aa2b21d404e55138e061462a88c2b90dca1a3aa87c1750b5d32d665a813aaa1b0174269550ba9fa273aa84c46b061902be15082e70666232446388bb238202bca31550782aa0ae404f5505821e0414044460b8346182c01080baaa0700fca2948fd91fa0282a80c2e1242953fe0c780baa9fb00cc02a930b0162260403b845701fa0c6411e8974a9f704aca7cc37301d953de43e8889013a000405854f58cd20a52a79c05b09a153c601d809aa9df095c4c054ed8c8a08caa75c79b0b3e48baa74c59f245e1cec8d254e7805e24e412583a0a9cb1e743cf8508a9c70f2c09754e188b21f7aa6fc011003e08daa6ec30929b7065c05f54d985d20a4aa6bc4ed00ca2352969c4b125a553563cb8af4a9a7078c21484a6a9a301ac90a54cf8f221f7a413c82708da1b3c18854cd8d961fda363c6c70fe5532e33a86a8a9931e6c1ef54c78e161462a42c1870ae65214058523990f221dc482920524721302a62c039057a0272a61c6fb0db1530623787f8a97f14cc9e954bd80a602eaa5dc53327a9257e024895ea473016c435890d00ee01e426983b3247152e633a86a4a96f22d446b5455a8aa4c92a5ac263296352c42f654b38a061a9aa58c929116152be0339222a95b1e14936847ca65314fc99454ab8afa52a60b29324a6b74d6c43454a782be064c99254a58ef6196a9e9c6ad0d4e1e749e954a384f60b141a954a190ba21e2a4fc1990175527617080bea93705e405840c7818e216aa4cc1f5041d525e9db8b2ca92b46dc04e549383720ccaa48d1c1118d523e17391c1241247d40049462a91b18a41d0548b8afa06caa44c2a10a1e4d12a43c6750db552164458920a8db1db4a36548381920e82a40c00900f151ce01b9472a84b0b84a12547f87c21ea4284547d806a4d1a8fdd1fb041d51ee12b834ca8f34be4a3bc1a7017551cea3991eaa8eb017428780b0922f243c48b547390d6179c48184c0a8e316ec0c1851300ba15142c9893528df222c9ff546d8456490aa04c11b281151ae33488dea7cf13cc9f35469835227b2a33c2f101695196173828ea8c719a41508290a8c30b9ca2fc66905214fde0a793f7029947d628a91f4a8bb0eac3c2545b87360c32a2cc8b90981218e4318909098111a63d384690fe5515e2388350a8ab119c0a754538596482aa28c4710395)))) (q (q (ReplayFast.packedGroup 6 0x13d48f15261875649820cdc5c5033557fe408961ca637143c98d557f806655fa882c2b9220953ee02094fa9c3f0e4470f54a38e1a528aa69c3b929a54db6162936ca6070a84981559389ea47922edc5db2d4556462309636aa1b010cac954e38a1e5432a6ac4552bfd51963a79590a87f0424a7153fd88aa5352972d2e509814c4e21596189c9f20ec0de467b809613122dfc67b262510463c085be827f256436040ad815a00ec258835d06b604fc208829905920274727887500aa2162208c4112d5d46ce37c94ca9c9f51947274411827e00ec8d985df09620d741ad84111cad46ce09f803b09624dcc7a785151cae0bdc02a96b89ddb0ddc11848638cde0a5209fd6af10c619d47a785150a06199405682c90e1a0a1c0c6835906b63b2417b813f052e3ab4430887d111253c4a1f80b490c700ec1ad835710c6177c3018eed054a46ca431c0ad05924ff2208c05510c508466448c43102a322a0c6c49506a504fe1ae835902aa04fa056c2111e2a02b401d84b106ba0d6c7568f05056a027443e887511e62164208805300ba01547648f351cae13ac25e80ab03195aee04e91cfa39e0a528e8c06509d64742b5cc35d06b6217444280b2ad4321f4337959a842300ec258835d06b65ad41088299013a21d442c80551cad0846b5a82111e29392e274958884231c3401d82111c96180c15496232d41392e01d84b106ba0d6c725805510b221d4154809cad6f4ee432d421180760aec108809d0bbe21f443096a0842300ec15d8211013950fe0a9943ead6b13d4ac456a186b20d6c35393730cca5a847a756b3820a06ca056c0ad02b23c52b58c5c323fd4ae6275851c827f05e4a7892b9027102b6258835d06b20d6ca5094f110fa21d443091bd027204fc05684fb052d5abe7829465807651948e793a6ad5b11e419956ab8dca1afa108c87d115a0842b54c281011d5a9e4a68690ad4b13ac1f156a38f5219fab50c2f7052d063602094a702be049cad78191031a29340d9569f854a4cfa2a4c1090a9256b2208c2b508215a760208127260d52861ae835b00765284a785275a4ea1b5ab07c4f501221c64143960f0a415666026959884230d6c1ab80390421519614f9464ac472184b11441186b20d5c0ad8473082151961ac835b28c954ae02d952aa8870acca21569b82c60f6c0c8814a8327064c2be816302995a66169920aad2f19d436c56958b7615142858592ad2701942758a4d80822932b48c5c30a3d474602191d0ad1f192428e568d89ea1472b45c9f12a122cf2b44c60304655a1e27a963aad0b0f2c0d8568380764e9ab40c03b275122ae45588bcacff4b8c268567d8e16147ab3dc0d5005d59e68d18352ace71e0cb3956778ad659d612b87830cc559ce2a1856aace301549ff566fa772198ab36d32508ce50aab35c56f2cd3219c4c687be95a312e456855c3ab8621e2b33c90910e64b7aa01c05528064992b32c1652515083e38c964a80eb01d4004820eacc70ba4a4c83311156232ab30c4ef23dd597e1749210acbb177c8ed460989de1822a3dc2e128f54a5e16e8bde8c13182494b565b8e0e1472996c18f0b0202fc9969634acb31b6436e846f0cfa595e2d183dea94f15f4a5356558096593ab29c05b27955946027964f89de1804263564d80b621d448593caac97138c28e43e38e2614720a4c14907c547ee8fd84c0a38f097414d8055006a471ab24c0cb02a1591e28980b0ac8b14d498f51c780f221a48e0886b1176471a8e2c2e7238a25dab21c51312ed590638c8520ac7f149c2a5563d8e0e13c428e53bd89de4ef2b1dc7190a3958e61878bf8aa0b017c4f89505167958de0ec954aac3710949cc5261ac364984a2e5343a6860292b1ac0cb029558ce0af8121031a56ba995c4b700de4caa9e5c50b279558c62e3851eac5f1b4c284562d8f261efab15c75906d94ad692f92b4ac5309043598936ac4f14144a781d90b6158961da878493eb141c04a89f5061d588e43e809cac430ddc11b56118f7e58444c9561f875a1d3c40f94acac3b1d243c2561b8e9e0daab0cc3b92c2f1da49215615907a0f144b7561391c62bd2b08d29b06d9583e0f28352ac1b1e4c57a560b88da1fda3f0c7910fc1582621f846507cd581e23286daa5ab48248de8293051e13ec96a5605925625faa06c515281a4cc2ad5c5152b5546ce04e91b30421580e23694c8ac030e6c18a55ff8f2e1f82a13c03300aa509c03c55fd8df20b6aafdc5df27e14e2e4418033271557e627488d4abef1184253537b90ea470443e886126f50efe1df876324854f3628793cc882b05641e880a1082a23c6478887aabeb07d410655f387be1b5aaf8c2e106a157be38887cb0d5157b638386daabd7281c03a55e9896e12e4aa449d393aa274c01755e7904a25baaf2c3c510622682a82c46b0112022ca82812b048a0e82af1c1532649483619a920d013d066e3f5819b0b61578621684a8abbf0cc41d68332abbb07d48f453e980724fa2aedc25d05620cd2aecc06b24390dc61b8827f045d575e0b280a2aba74cec17895d2aa6f144ca9b55d592ee574ea488330ab8f0124ae355d182e248a257ec05515f9573e0b29228ab9b0124166920aab97140436f55c980920292ae3c2cd01455716034830ca9b319bca6c55c3940e39baae0c175017d56fe2e1851aab7b07fc01755bb8cde) (q (ReplayFast.packedGroup 6 0x7dc1e9807700f20ecc13188af1d3e14dc43346078c0e1da411857738fd21b724bac6630cc2174430942f981fa115c17c8974a70f0f440ac92d5270d5dc602a886b1106260498595f184ae57c2bb7c24f29cd5db630385f70e895dae0209504aed3198ca1f8ca0ad8f0ddcb63576780be472ab3fc05b2cfd5d96af18f3aae4b00ec260931f0bbe5c92bb1c8752ec621e270ad3b91c2956360b6958c8d7b187435e57639216281c971407f84ba01fc9f452e3a942016c97157618a225b2abafc5bb2dd950ce2aa9432aebb0f4496a572981925ca29b8c50b26e15d6e4ab887f27d15d6625d81fd005d5ab637496ac8cdb19b42b8888cab0f20cc3ef520fa41e55e2335c66b2b0d5d5e1dc83a0aeab177c96951cb8086472aba9c06b243a5426a6882512a115d26ba48160aea30024a2f574f819a1502ba6c3d129b15d2e0ba8990ae930044a7f57478176007407683b903cd5d161ba80f0ae871e043be85b2ae8315cca3556e790560c42910c45f094938f622f830c8d2313049108690911f055c71e888f2dcd507e448941eae7f00a471154818cce143444651fb806e480c2f382b304ba24248fd887329015cf642584a8ae7722ec450573988c61fdab9bc07700f25cd608a82572a815cce3f3933926c15cc6967822eae5f1ea41f2572d8c5a1382b95c1571c7b0f4471e5729819606ba659c41101ea03bc1de8cb28bbb07f42ee4af98cd22be2b93c25704695c9629a9540ae47055c0e8495388ea254ab90c6670d1d5c7e11a802901e95c763c4865aae3703d40148236ae330594a17539f8b9a4e7c30d5717ade65342b8ac3752a815c4e499894510595c463eb884eae1f07d4b83570d88e6055cb6c8563038d5ba609596e8a78715cc9e196caae1710cc11a545b872e516ab84d20928c55c1e2f391faae0b118421684a2ae071004930570183e6517ab7fc8bb28bd5bf601e85e705664b92b7dc35f06c608d2b7cc36506be03cab7bc17101455bd60208123019203ba99ac53726690b9613e826d07410b8e17182e510b55bce17096deade3059c0a756ef8bbe4762b76c5452d955bae08283a0add30dd47115135856e44d2b73c17d2db15b9648d868f13261efab71d203120e5b8643096df8cd20a9c9a856dd8cce4b92b6dc7c323b152360a98b24851313b4144948d2439421e232830c834f010c02f81a7210e0e82b6cc15716495b5e1849308adab179cb69c2b30f8619a4b6991d985424762b69c861115a5264190935092a70adc37487b912a61a3ab68c8ad00eb281c03a56cf861206a4060423984de08e2b66c6272465294e17482a114a55b2e0be85730b255b26472885aad8f032c0b38e2294a752c45299442ac9315f4b2456c58bce0acc346550993225424a6856c388c2128ab60c1652c695afe23c8334ad7b056c0e656bb812a017c0218938a8470c0405f8461069d08b61169422a76b00549da56b986be0d8c11b53bf80a64efc82052ad89d246a2068c35d029e03449ea525f8132497c95656afac9205caa3bc06728ed5a8e060801d02a15a8628186a8ac6f01a497c5623860202fa0cac06b1322065497c55e38efe1e0403584e0aad745840ac90aeaa6b054c0ad92ad25164572293c5270a814abe05092af097d53ce01d815907a25a840505113854a0aa488954bd89360a141a954b183ea506aa52c1750b2d528628694f2a6e315cc4464db986ee36e411881152a6948ee38695749c7b15cc0be813c86bb0d941b0814e86b702ec0ce92f8815b02b4106829906ba0d641ad803b0962027443e887510c221640298e3d24293c160d180ba9daf0f9c23292149d671c3c356420d9d66177c1068ed71e093ace91d968310fa21841ad829f1d6647a433293711e9d4e8e0658167009a0ddc07a53778e161ab291dc20d1e093c6e2c093a29daf00ec9ec96829d670d641ad803b053e473c9d340ad815a3a6a756d1c90c9e4dca106c0ad041a3a6a724c25112de196a721c199017d390600c802d045d0836389820c9c7f1db49214725908a4dda390c78102220e821bfc7cb29910a5e3bf94a4841b083418b837f07021c8439283590d020a5c10683552bc60d741ad803b09623c6c154809d10ea2164029921500760aa404e887d10c20d641ad8e3d85c20a3a14bc2010c0609ec356834d060223fc5ed8bc7184a52c491d420d9d5a39241aa95e31c8239241aa820d069a0d3c0608273090a12540338e3d2ad508367568e4906aa578c1ac835b06ae00ec17082fd06023acc24a835304ae3b5c7218e3f0cde0a5c15288ab04193b5e24a816d262a079a720ce41069e12547644e4186aa0b841808eb3092a06541a98e4123453ab630194a304f61ab421582309c9312c47248ed7297a5282724c175036e5ad428f83e30b6e39240d185c90f96125c356864f06a539261ae835900763ab404d887510f646f451b81390392046c72455e3860a19d496393210db60d3405f810f08de468a78dc35906b600ec78d8ee10cde0a94b5d4ed786aa578c7568581296615fc720928e9d670d641ad803b1d663b5c33782a52c460a5aaf1d5e31d5b055475652f58a224bd2b0fc49106a515260868548a3f700f48fd55af82be56ba20ac2a9082952162899484a68b0a849a2561d8656587aa06c2f7281956062859580a8df143ca37548980ba5222b0cc03724c9329e3728ca6a3c7) (ReplayFast.packedGroup 6 0x2c09c570f8ffa498270bc7db24a220244078c6e915722aca4c4d098e521ccc3be97109173058c0f348ad915a22e447eca4f1c2d22e645c88fd0e3258c48cb4d03921656a245cc8ad1172390c15688fd00761c6405f818f032e5c5c3fb970f04f60d241a88e3722c60754858938702b20f4468186b51a115c5e38c84a12efe171c1a8865727055c3e45c88ad242a004400e8719017e0ab447e971706a2095cb879128ae2f0754bc8539d8e521cd43bd86130cb122e638c9631117209ec45687192eee0c0417082ad11fa00ec8b193872162063c05d801d273a057cb79c58107c2052a45cc2e1055a23f445c87192c6244a245cd203117252c2b37c27b0e2e0d4a980c15f26014cb63dc97249c2f1c64b79496b8bce1a42489d3b901e123f6456891304f623f418293110e020d440ee851e91fb244c13d82ad115a00ec38c977711fa1b8c8b087b928ae42bc4add39d02be4cb247ec913115a09ec38c97770d021fec3ea9795055a00ec4ad8fcd22c21ee4a2b866911fa1a3c70b90af02a62534274928b1216460cb29918e92b7244c13d88ad0e325ddcbca82ad0ff600ecb3785df052e5c5cbcc87dd12d6256c90a8351017e0044034810f0916126cb7d83a092b71f7433386810ff61f54170830125ea1fdc4ad8e3b121e1ee47da965322ad5e66456891304f600ec156966f0bbe1c6414b97170cce5ddc34087fb0faa12c48ae87b928ae1a3c70b90ab129a13a49ce917f0ada5202b8bd49f0332170c72194770022007c034904106025bec11a83a106720ef40f74349892a0d22489c7fb115a1c6448996f3860a4c448f7851f03ba59643218350922722b4bca82ad0076244c2f392032cde241c4808fcd10c2242cb79918f2ca65c5c8c14913915a5e54156803b224e3e84333966f0dc6177c48957958e3213d44f8809103b61482489c719224e1fec2588913224614443ee896b223e594c48688df0ada15cc9ce908a92d713a4aa6896b1c31244e38c8eef1de2527c0cc85c32ade390ca3b8069223e0b8418083a12346244c24d861503de0f2c32d5791892a126c0ec93ceade75bcc7215495a92a1a3200bc01f002e0222bb8c73b0f9d5cde058809aabe3159464353eb88ca0c52542c05515094a5e3be86dca39700a400b80f49dcb21ac44194fc915b0ab44564ee186be0d8421d48ad915a5e1c8e58ee110be44a2770c719062e4a5cbcb8ee1092a217c89385151f42273c43b97709dc31a0401d87d52e6e59bcbcc85e71f363b947709794a52f217c95f8719062e4a5c0b693eb0d5e00ec26084bf0bbe14d47d089cf143248e408a911f01e213a431293b90cb14fae484887f139e3e8294bc6af062e1a0404c8fa1139e48e488f84e9252d4afe27a965aa49b1cc40d88974a39722b4bc3803b04f61c6492693eb23963f3c4e78a1910ea04544859791257e185427494e323094fae13d8719062e00ec35795f11f9e273c50c9239022a5e443129184a71b13a49f5524d84f61c64bbb88ad2f0e0c5c340924d23961f54b9b9799271a3ed2bccc6e32f315cde8b087b91f9a273c627923909d2460a8e5c71904f613d4ac9804323a2472c2908aed011e018c0f28351062a0e64964926fa77249bc0d8524d84f61c64bbb83170d5e57c4926979b2e6e3ed2bcdc71904f65ddc34087d5249a5e663dc8c82ae6f273c91c9633989613a48ab524dabe209ec38c97770d5e0c5c01d924d1f6a273c50c9239022a5e443129156a49b1c6413d97770d021f54976803b0f72493402a89cf14324b4c9598c4f10fa21e408a85df0a6a23cc5039791052e5cdc313863f06ce0dd4a418c8702a6207c20b524d8f720134af8871904f64bb401d84bd1cb23974926979906a2126cb1994571f0958ce9839633294e485c1d083df0c4e1b72bccce5d1cb2013417082ff270e3e140af96332603032c980524d8252048438c8e591cba49341a8977983ca147aaf8c27b2b6313d4ad85239807648e2a2bc15928ad22b615688ac91e3170c29048ad8e3223c4bc3803b2ef241ac24a905b0bce480c48388ad10c25b7caf89498aef300ec912905b0bce5de2478c2ad11e23decbcbc4f52f1f049c0485457814221f4479938707a20b84a2b8412ae4b1b8cb9048f18e3209ecbbb906b0e3200ec47889011212242c43f80a102b24114a5396b7a0ee594c83a923789d21472478d7870e3209ecbbb907d009a1a0401d84bd098212fc2ef85350faa1c643dc866911e241ec37192372f1e385c4a6904509d2242ca5390752ca641da478c7191d3a0a5c976972506a211c424d96b7208a05641e880a111e2104ab5bc2972c66057c06583a101ea189cb5b57259d3a0b8417f9387262a4c1c82256dd8bce59be37196dca473143c91c52bf80764afc26097250bbe59babcac0b1139d5e4696992b30bbe14d4bc85793a7725502bc8d6b72a815e3e3dc815911f95e3625f8535260d5dde24a9776a7b7177c9ed578b8ef61df442a4eed85823bb217cc87f055a273a058c51500aa21d443c91c1140e02c405982f900ed525601d9494a49b4bb492657898e365dfabc3c71b2c615e1628a978385ee262e4c5809caf033c6c0a8577f8b8e1482ba8c09d10fa21d443091c12ea15df6442890f26355d46ba880b2aef7197430a94e2ab7313b4adc57798cd21a42bbbc2c106a55dd64ba87650cc50f4e14882930012))) (q (ReplayFast.packedGroup 6 0x4d614c820d026a1adc7608ebd050e1c6427a834d06a6117c65246b78532583a09ac20d1d6e04d413d90b8826b095c14c803b0e323e3413d8ead2d6248dc8358e4922263e6c02a807928f621a426091572382242c2ef94e3239a52cc35b803b09620154a13807926b6054c435817511be4c9409a909a9d6f083414c821b00760c5c75b8f8f2096436c75d8ebf1dca054c9f894270136177c10380b126e64372772c21b041a436c8258ebf1d760a6401d90b90402180c9b990dd0a2a0bdc5258ee5022a240c9cd4eb785321c64a5e834d06a6122c2508eb71f1a180c1a44f8d8436457a75bc2990e320d4c250848b069a0b84a5e803b222248dcb5893eb0692177c26089012382242c724930b1f6e4c6c7d94e498a1e144c8ac4349a6e61ab47248314841b0d2410649c78a8203c21a4c04105320a1cb07871909ea564c8f183532e2a5664242849125d60a9475a420d86925e944e3815302da3adc13d820c9d6f1c6414c97a3031a08369f88299041a0c5c2ef9373054a00ec7c68eb72e6e430a4e3d7a505325ed413d97a704e609ec38c84951d5a0d3c91b8ee1062a0e5c1cc846b08ca01c40f381ed088210ec07185c30f8e1f3406a80e50aa22b44a5f85f30c9e07fc4e3802eaf6b5e9438c82992f460634bd357b3854a3ae2bd2c34904365e940a9816d1f2a509c9f882570bbe081c77690c0af4b5e94bd8c27b2f5f086cbd457a586921c6414c821b031a3e54bcd97a4a97f52cca5f43498532413c1a49784af5b0a9484557ab8ab254e2bd4c2a522495e9e15290bcaf4b0a9486057a38c063bb2bd0c2a51f415e16152905aa1730a9485c547b920224248e0887328253e6e1528f9aa223086c1529110a7d70a9482a434986ee013413d822f03f605b4bbb8349092a10ec38093eaa82746eca3d930aa57f1cdc2a04ca58082022ca09808e99474b3c1a6835308be488caa5421b84364afc156821b1946010c14395b90e3213d429091e32e2a023c03192c91c9e3292bbdc4630db54e6e26084bf0bbe14d49cd577585ba0d32305c90b2ef50bfe17f860aaed3017c02091e2aeab059c99257178b821482651c21b055a1a0425e871909ea0a1c290808f19463292b8ac77f0ef61982652d2d3194a312ab3ac03b2f094d8e24b8352a59f0d7c1b1822ea47305d4a3a4ca39c9e5dd2305c30307410f4e03384611945086eb8a83d3259e59d415693630076584c0508879120a13042ef860b060a086a305c27b0e320a5c91c421b87a65c54967967500760ab49b188ad2c26028443c89050982177c10d860aa47302fc91c9214ae2b4b3c13d82ad2ea95c1e8e686b329c559d615692d30bbe4b3c156936304f61c641e988ad00763bb47bd809d10fa21d443091bd2c263ed4a80851d0076027433488751216470404c84b109d259d417082f71f9a3f0c287947529c622340ba86150ada1b748ea96af2c6a3e12b3ac4e9239a3f0ab09c15b1f6954060bc9710a8831c6491b5363915a0f4c7c952f9a3460d32967c3d3062e00ec15692cf0cd24be42f3920303ea5b8c348890712125c1c8fe886110fe08f41d394f50142099c22883fb0f260554b0988aea5f30f4c7d052cf87a65c5a91cc06906a211843414ca3852e328a580c5c121e5182e13d8719052e147c18082fd115a00ec04c8eed0d0602ec30585c916020e2c082819d24be05cc050944129052c0613d829705fa0c0434180bb009a5bec04a92f9035e1e2c065865b2eb246a2305c7190a3e1704a3b827b052e0c0417e8095115a00ec04c804d1dda1a0cb7d860b24be05cc05d92f9014216741ba887916024d8c07a4b01805200ac11a85092772196c2eb91a88d070134b7d801f00ce2c0210dc4e92a9a264408887190a4216849ba94d1060206bc03584b704f6025402680cb0d0600bc116821b259e32ac1a94db989220d42651d75704690f4e1e982ad24724b4c2ef827b256614d4456804d0d0654046514ca58d0a313a651d2d30bbe1c6414b92b30a6a22b46528ca321ed329618280bd264202fc1a8801d00ce32ac230975701e5328e959803b013a21e4503887512164b8c875468384f60134b7d8719052e13a403589912a9a198c088943f2e2a4be21e9c03b055a027443c8a07256614d491c92d30bbe36e413d87192f46198c32e967510fa21842f085e510be22b418b811b24ca5e8450c80530c4a1374bb4943f0d0a1a0caa08ca306ea579c8358e9b20f60f4c35a8ca4af4713a4b3a97a18076027443c8a0702364b7c50c9074aceb09ec96985df0e3259d432e88ad0c2a00ec04e887512165e8482794e321d55e8604e887523821894827979fa61e43dab3ac03b013a4acc2748875121622b48278a190ab254e48755239855a48e445696752a0300ec04e8879140e21f443092650012014ca80945eaceb217c85e523980760ab404e92d30bbe48e443c8a072aba1c6401d809d10f2281c96985df10be5e7cb0c805300b6416426e8543140e39bcb3a97a0a4731c6443c8a0710ea470442f88ad062e411c9878055218648e44c090bb04ae4e32babc35f2ead5e86492811b0ad616dc28c579f89d24b7c82c579d8bbe130448488732c315e6e01d8eed06ee56642ef80290982388c48481152f3321cc993579582362a126dcc2c11b715e464858874aeab5d547765717915a217c7c656cd80d25b32b88c3d129ea) (q (ReplayFast.packedGroup 6 0x1eb217dc0ff05f55f4e02f8391071e0c3490a57d186c20d940c7815f02955f3e398874306be0d94be6c54101e95f2e00291e8af930d8c1af804d04695f1e0b79582af8b0a7c30357c3871e0c2abe0c54513a103ee0ac80faaf7f27fc19849499292235abdec29f1d095ee617497b8af770ba47a857b985ce3a92a61c051059e530a960c2cf0c064b02bdbc04d05a95ed623989c4af6301749ab579f870a0e4c1af83652f3d5ebe2398a8aaf5b0d841af97a7981e307c1fa8c40a923524489a548b8bce3122685c093007e342a1aec38f07260d841b2814b29160d72bd2c2a90c0d530e1b1835f0c1e08daa22c36306be5112771c2a505523b8a9a5c3050cea530a685c36306ca12dc9a5441d87d610744914cf99a160fd467c57a3870a0e4c09757a182362dcabcfc12f01d95e7616980a2af3703bc1de80f4ab7b01ac25b80952a9a487420886292b795bc61c48395094d5136a26807c87bb032c1ee96f0af0b14d49d15737819605cab8dc2a326a15c460aa909ead3f0134160827b06ee5a7ab65c0332d6f503c977569f81ea00a4acc4caf995e566227bc04709ed5a5e13d97a2a53f4a7ca7856678bbe599c260567590f259ce503961881a309ec30180d0acdb0aa4050561f8afa068c2d74ebd8e2e180475e560fa81e55faafdc50d0a8a594c3ee8591922224c42c855698afa068c0a655638596567aa79c1a32c9152fe06596f0922f245cb295427806a509aa3dc3b504c5516638c851ea8af174c33f5427a5be0af49d0493590fe24d2a09c50d0fba16e42a28596a7e319bc0fa969ea7d7253434653db854e0ab47fa53d39506082454953cf821215429e1c2e129614ed60fa8862a7370aa4152910c925f0b24b0f44f7858e5bda09dc54502fa5b2c2b98157125a24bc448890f09ee04ea9b9c2ab2e214d8e9688138a6b71f747155319807a5164a5852b18e6a07fa949c54527854a1e0aa90aea4bf04149e74f5f9eba3d7c1d048b9831e22e2927c72f250d3b4e7698ed507414936af485ac8e230b24388523b820a06ba0b1c151029a058c1f047118e224d8a8adc5a10a994566399924ea2231cb433f50db880233a285cc5c123fd21661bb88589f6f3e4c7cdc1551f09216602688589f1b04e409e800b09f60a52772d15f02b242b2770d48b029d09de21980f284d709dc13583a090b3130425f85df0a6a5c6a292c90f1179137603284eb09b913de00393ca85eb539c12783a084070e2410142598ce64df2106c007027103ee1e884f6818f083475680c681a31c3435686a726e60d4c1a686772c2a46a432d40c7841a3e34068803b018e4f6c772870d0076027443e88751f8603ec43091c112164734a7182c505c21854b4b8f9a81f71a9c9b986652cea3f32063c20d1f1a034406382590076286495989cf10ea242c43c8a0701f6046c875425981a208347c680c70e1a00ec4e78879120a13042ef8a19140e46ec12b887523824e3408d979e84070e1c18a40fb807603ea063c03b139e21e448284c10bbe281c95988751216470438696b1246e3b847db82c5018e03ee287967e818f00ec4e78879120a13042ef8a19140e46ec1d9825710ea47049598055015a12c48ab911f04b2080c42c852501f6031c98787af2972460a063c4b10076273c43a805510b23ce49bd945705ea031a7dbd41326e6143c28a851323113e6e7e693c91f413e361068ead1f1913de27b84f91fed3e3e0fa94f29dc31c34b589237059205b424a818d1dc252cc3569373069e09cc3e68315072e0e64232846b0aa24f4c21d81e7019a03942994e278a8a16e43ee8e269f1b0834068803b013a21d443c890b140e241449284c10bbe3dec7c7904f25be41d42748f8d0b6e531a7c7c70d2d625ada7c6c4e902364994737805304ae1374b3995629dcb1c3491b4ec1866e196a75ec2c92ad13ade22e83508c0f19bcb3a420dad0e181c068820d1d6e09ec10d803b1432273c43a88792566470448589050982177c38c85592a724604987938d2325181e068820d0c0e3ade10d8fca8c0f086c01d8a19139e21d443c92b3140e24148dd8607023643d2303c03b0982242c10d85df04ae156489295390412460427497892ac64ee46084349807604d6a0a809a81a30aa475b8ead05323adc3898349026a00ec25880d120d64ac49f8809b0a6a177c43a93730d5a1a9c8e0890b0cf23af4026827b276a4b3c3038297297e150ca9c8ec109d2531cab1883b0fa53b067d9930f22b53af6889930f1f35034638981b70532054c8358ebd04f6180c91d936d276a52cc14b86070a0e140492f966d01a13afe317865a9d7b3e6c02a803b2f3a0a649b991131d77145408d82f714953ade1a48f8c883f144c5424349883e0d24756c4f507c5107e1a48299097a107a724c1532bf5107e143871909ea564c1a997152b3212142488497249a32921a4c1350692095c13d8273050a107c72497a10e320a6401d91bb284e21ac434815302aa240c8e084c1097e177c29a937329661ab43e697ad01960d74b78932507b605d43909319297e14547aa4e4984f65e1220fd7b106933924bd18ead2f4204d401d805525261c640aa80552f460a6401d97ad2f3a032c9b994b30d5a5bc43e583db083e0d2c18a838906913ab6bd197849c930a6410d820d2f5e3bb42ef93f102a65e6c7e546b782aa42b2106c21b20f1) (ReplayFast.packedGroup 6 0xd0c5ea42738e32320c91b8c79190e1dcc02380a52b9e482c27b831702d657c44be898512d21bc4357827318820ce41a18c0917aa3adcaab86b5047a30b463f8c8b06b2114423188db01f20bec5de8ff102021fe49368c6684e70c5c38c8c83008e029463c8c872be226144b486f1130e495445a897d0ee6482c27b827318fe1acc3588c0919160cdc8ea8bd5185a08fc1ac89230892236c1338c1b0902045ca694273862e1c646418047014a31e464395f1130a25a437886af130e495491b95cf241613dc4af827318120cdc8d48eb70e5a30b44918449183611f424080df24862e1c1c381bb2a3d09ce23886af19060c5c17086b506a2322c139828523aa18bc616872d1246612aaf8c78528ba1d3460d80eb18b9555e12086b32aad564617d8bbd1fe21722aabc6f112ce251c935861b0e3e1e12a8fd51f17793ade71b84651d6d31e6627895f09ee0efc60d83170c96555c3ac8c78aaaf195c325863f17aa31e463f83a7041208fcaab54d381be2e1a7f8d5cf008e13dc71b8c2d13ce0294905895f02d6024c641851f0a3a1704a698c411fe2458c406881f1916321cbeb87a30cae1fcc3698350a9a70ce41a194d32a96129c6048bd518362e1c1d183c5047a03f464387732b1e261ca2e88050abe322c2cf8c669fe30fac60d80df077e2e1c64381bb103e3fc2a8fd5cf008e0fa471b8c2d014a257c0b5951f2be23102a8fc3592416257c18b83e901260d1419c834318122f5411e845105f6043ca8f9215147a06b217dcc83035e06ac28f80ab0b82168c2d095f72b22322c63383a3170e1dd435a82faabe30fa41f58c1b01d6037c1df8c5d2be22e1aa8fc9e707d20e2c1c9839b073e043c253951f18821cb41f5984ba486306ac24ce3707c2032c2c0942ab08f0e541c3828ab08b0b5c90555c782d643e2a54c6e12d1951fe0b880a4880f15f4a549719034a571ca3f44038b860664a3b80bf0a3e100c203854eb08713a4a6358418dfe48da8cfc155233d48eeaa3923aa33f467c43a954e9b3b05f40aa925d2a9d363e019934695b32b6428193cc9b1b0a9c998452b8b0215fc97b44098a5614a40a744078e7615e492c85b0880716bc2d9857b24b10ffe1ff8403081e10246f7440387fe36742068d8c87ff100c20383ff1b1d60fe4a38966a703546c378528daa322bd2936c7390e76154c1cd862ea4830eecb0b4ff187a242126f4c35f07760e82558c46103ba06ca54bc46d2701102e20583f91bd129fe3a7928d28b929d623e926d28b9298e9208ff094bf297c53f8a63063a29d253fc32706322ac252fca9714be0c8453f4deb87da10141fe8deab07b0e241cd812ea89b046ca2644e7808a139c032808ca26f0aa489b56cd84de5b329c6c6ff27194dc62599370ae0b0754b8255678582559a0cad5e30329329e28a8ca6b0770a6caee545581965152a22c05128890ea63ad83a88a8f15e42a3576789ea5d9aaffc7610a4d14be1da95fe821b0434297495d8a222572a15c09728550f561ac83d4acc70a6cb3155eb8f4614228dac25d00664fa48da8879001257aac1cd5a5007e5a3431e95b8b06f032ca2a9554b06b496ca78583389d25532c18c53d25ed56fe27795beb05f16248ae582d80ba1f9c9d8c6db0dae0b8430a93b0b05713a4b205829817a537439258278b824572144c0650511609633385112d5552062599480a26f0ab414f9136a38b000400291c4b0471924625557b806a55ea97cd32100ce0c14380942325f152be99080bd295d608616886a6b03f13d48f7581da4ea0c2ac0dc6d724ea2d7aa85c90d122a21dc439888b27d2542ac0cc2992565605e23c9162b02b485c9b355118cce5442c09d3e900725b4c43e581190fa21849e4580f89de596ab1dc4ef2c752d8e2778b62aae7013cab9568180aa5a044358980b01b13a45b154678a2a519abcac0332f29602e278851aa3cf479c443580980660ab450c5783855a5e0a97fd2ff264d4f7626d93759c4a4dd210ac21527b9601e27a977f8e2a5dfac02cff701e5600e1958bc0adc35b8443e5801807202729b5c18726d55c2eb858232a4b31b3c23687f2a20b1d9492c8612a02f441480b4e3b85620ae48924e09afb20c32703c7430a9d0cfe19f8b589c0b08447048e051c76381a704c805101a1ffc7044e3b903e202471d4e07900a1ff47034e3b902a38eabffc3930e861532bfec1712b0559ceb39888487bb16041ee5369a7964da4b4a575185720b9cba857fb89e256fa058c87523824cec05857f99e0a068ca798069210e02fabfbc6e522695fd6383964a8def1f2c37b55138b82544abf9c17508f202babf8c9910a361684aa657ef82a648a2bf6c6f90a3d5fae01980a0ab8f05a4ae357e982f251d2bf3d769018d4dae289854526d654e2bf2c3c50ebe5f8e42481b0ae072054b8154b786d652dc13243a987520dbab89c7770b9a5c4ab74d6e9056a0ac488656e9a2620aec883555581965ba404b92bf2fc2485c02192eb2aaa039409183a105ca07ec11a802f0ed62b42aaac0cb242e4f84b6385410a52555295fc729257d5f863a187310a8158860269620820f041408380baafbf1ff462057dd9c2e31cab7fd6ff11055f6e1568606aa3f07fca8f83a0afb3485423580baafaf166c284564780aa591a7fbc7610361230e5e88bc906462f0a44cc89911863fdabeac46308ba))))) (q (q (q (ReplayFast.packedGroup 6 0xc3dc816b008e514cae7920b053202940a98c3b12be05ec0e5923722fe28f48c241cb8e360ceca68918482f70a640bd94d1067648da0bdd11f02ef0f44b9581f525a253d209cc96b04e6000c3dc816b008e514cae7920b053202940a98c3b0f5e257c858908b0e3628f48558139208a05dc91b90a282ef5da47c290ab2ca6243445d96df05c221b209cc51d28123e1427584f12146427c062d31b26de480a001c04728a6573c856804728a6573c052815304e625ac0b584f724160a6461d83d118ce31e40fa889709663d1c7a68f491e96463400190792ed251dc7e5803500b604e40ba817702f602fc98882e106760c0417e9193051e28f41d0850d117a46541d1890f10ba134c3db87b3018a185a09cc29903ea000c83c97691f960f44049813905c20cec96a851f147a227c2db8b55232904e6bb48fcb28ee3d247a681f5017e48540d480210272464c9da88bf146e1c648d1851f06a216dc08d945082731c1c0f5851f232a16dc2ce84770a12046c33281cb2e760a52001c3d102f2143c02e81392326186438381eb05c2147c8ca85b708ee000a30cc0b723720a3a09cc66f2851000e28781790c320a5445e88bf10c224144878895146e2224a9c81390396511c00185591f9612fcb1e916e8c3313ec332813d0db2224c30a890f29c5185e30b861923b9225e14c809318fe225c0ba81792302264483c4c7f87a215b48c095532e5e48dc38d870706760d148ca919329a211dc83c82f71b99225e63c81f507a2024c09e889710c24ed4147829505c219948c0918d2326554c38386db0b36147a63cc95f2249319e4b5804728a6573c052815304e605ac90582991876257c89285bb2e562244496889710c215cc0be83d103ea4ed4147829505c213e433285950fb657b48c9413b8a1604ea20ec66f083930ee61d90f48a4b1494b294c3b92be486485e90830e3628f433481f507a243cc14a8573117a22fc4878895027a05d40c3904f2ed226447c98c1daca643aa4b5c4f702d64364023945309ee457cae7895f2136443c38c896b02ea05e483580bf0a3a0b8427796e322a125ae27b804724160a64139945322be19a44af910f0e32307405281531876457451e851f2d1a14748b185b71f6a13bc01a811b22a24b94901881912d530ee27b80472b9e514c8af909b0cd21c6491b9157096616ec2859292984f48ac33d4c258b7615cc0be850b2dda4da44968007283d3076023945309ee457c4af8c1d0bce443a60ec4f722a2177c27788c4983344341e890888bab17540ff4c0f8b4250f25e4c73f0e72160a5c3c3d121012d5623b811b039525ae5aa81ca92cb00f44b549238e561ce430948f99a9e350c35a8d5090db1c6405f92150a3e147408785c9035e1184237932f06a11e7e39f872d0a811e764369214883b0bdcbd84369a7021e12139d5cf008e482c27b9453062e024c13987d524621fec38d8bc9083a1e743eb836913be53921b4c3170faa1fec3ce87d705320da419b88f88f3b1d943ae879f185631dc1d2879c91f31f543cd878f11f21fec4918b8713d65392491c9b929c923e6224844b17e90da623887d50e360c5c1a883690f3e1f5c63c89e329c91e7e3ae876918310da63ea87fb074a0da43eb87650eba30ac63b879d92460fac47c962a86d30e9417087d50ff61e7449183eb11f6457c94d962b06d207d4a2f866924125a9a3cec9c129c912063588480883b2f2423884f7008e514c3ea871b0ff6573c918895f062e024c3c1896506a2303c3ce841d178e51744c2897f12d2234c37894650d5e08246128765246e1f5c39c8613235213bc330479da462303c1d8879d0892113c6068c2f0ed21e6c3eb479d8faa1fec3ce89bd0f3e1f5c39787470e5a1e144c289690de21abc33f851f0a1217042c1479f937a53923cec7830faa1fec3b487d70e721e3c3cf879d0f36142425b84b513d6184c32d8481182b1abc8d44c0f8faa1fec61489df083a305c3b494e50fad10761d8841c92cb2f241d884f7008e514c3ea871b0ff6573c918895f062e49044b28c29182e10763a7841c92cb257c27b9241008e482c19b8bc90762514c3ea871b0ff6573c918831712ca20a43cd85210fae190c3a38785130e4954607892317e6555c60a4c0f97ea555c6134965876225946078a7f07d630bc35a8bf4981f2fcc35a8c1c92cb1bc44b3896524d64b2c3c2945d0e3a2fcca708c1c979313dc02394530faa1c6c3fd920b12be0c5c5e48337068649045fb8c3d181e31fc61f945d130a25a437886b524da310a5e4c4f7008e514c3ea871b2b9e48c4905895f179230ec1d183b5074e585c60c883d181d2f263ea87fb062e2f245e88bc710560ce45eb8bc308aa1e5c5c34c3b89ee011ca2987d50e361fecae79231014a257c18b816b0126319c60f835118fe30fc75b897d259630ec936c8290a3d30ee61e89c50ff6310c42a84550f2e170424086b118761764a6a8ff1186a163c5d781ad08d602e4b94802e9fe3104401784d90226154275bd45d0f0a303c3a680eb186531fe3ea8c799076147a633c4f7008e514c3ea871b1086147a5c3c6b509031f7c3788969133d0bee039812e84e7011cae7920b09ee0c5c0b58c79190e1c6464182fb04e61fec402881f103a322c6208c7123aa118c19c8343185a129c6048bd506b211441c5823d2b210bee1d883b51882) (ReplayFast.packedGroup 6 0x161e2c78589177e161c5da4a2da50a45722c4c5890b1631a2245c3bd04aa128cbab814903b2077cb1a81e51a42039451697430ef61e042454a2f9a4209540a480e5077a117c251975703ca07640ef87810ef65d0cb1a848b145b05ac68b4a2981760c2a513c2a9270d268e0ec84a188c206ba246c45f049e5d5a245c48d198a268c1e88eb086b7076454e42c387f2338212ac719077a0954921872f0e52039471f9313077e038c06f8b2305860d7c24584a1244604bc04280812b72196caa48cc7049a346c1ad896b0a0e1a92510c06f2e59122e1618a21091613d4aa34a21aef2552a50fce3310221ff46964a0fa0e6031c7ec426987a2458a12acb2301be09549dc8a0f04d22e8a507c0df164603945cb42698ac209a459180df1735123667e8d050ac233fa134c25527720ef40728b2301be0dec51082c303ca2ab46a88085134e25ac28b8a2684ab0ef40728b2301be0dec510820101aa038c1618317094204bc0398085010209542468a1f1096210c513802f141e28b451983b50a5e498c1344a2781c6039410c81fb19461e045cc4a1f891a0ef40728b2301be0dec51082c3094204bc04080d5010a0d7c50f896b187607ec9118717052d287e50f8561144d123616180e3077a12840978085010209540728b2301be0dec510848d145109561af877b0c96488c31f81fb04aa38c2514c3bd06f628841af8d13145e34744b5855503f634643c09222891b0b0c1de84a1025e0204042848d01aa038c06f8b231092212c517896b1876086414b8b5494432884af48a250aae155451897e31451095619c82549447287c517855714452d561de975716aa5dbc1a64b238e322c8a8a6c0e3014538c60fd82329a2f3a0478c81591d5d2c8ebbc8153164648a495a4b2382a605241de835f01aa48a45918d171c625d5a770c5150cce5e0a161c719058538c6b1a81d92c6e2a725caccdf19fa0fe468a427184e204ba161c2c30eda038c06f87630e5205241af86630686468c0518b9484e309c465242c385860794290458f98e631842c78bb6858738c40a480df2a960ef492182c3172b2c8c5ca4e35a2a21ee48b74e339a5634bc4028d329c5b0f447164e31877a490c7188279025d38c6b8a835f091a32949fa4e2d85523362598cd0f19f60fe466e4add8d525a84a5d4a9d88c22cc24d1c5b3198a45721fbc9a3153a2b741fb8a329aa3020455645338a661eb43a24d218efa118cbab4ccb900e204c71a4cc788be1dfc1289756966311640d54b2388c2122cb1a92b4955b07940974aab85564042547c7fd22c51f667198e31100238b222ccee10295103e6928d0107f2338a17ec24d05f90d6e914977482930ef422e81491aa2490a17ec25312d5052622e83bd06be037c66383e10e6605249758caa84d71d4434286bb273d05260a49247077a11741f091591996128c06f8cc71c6e0d7c399826b0f52475447f954b0fb225ac12a8717077a128c1af826b2a96039436d936d05fa0d6c9788635081e06ccbb48caa881f21342c285a11a362cc42078749151e155c582440f96ca2a6c5ab8ab50d6a103c8b0435b909a0d7c13583bd04560d6c0d985850b422cc422c8b6516ae2d1c55a86b50d0a464a22cc749151e155c5368b1d164611645554a8f96662ab45378b2b08b30ed422c42fd894609ac31f8ca5025d05261de845d07c2456466584a30f52475447f80df198e0524aa587d9248e039419c824f06820bf44b581b30d52493442485a11a362a3c598cb211662155c5b04a8f93c634845478b1d081e1a248af4d218aae274268dca251442155c5184d179d023c640ad8ece999707640ef8cc788ba331c9928e36998f13fcc244cc5998a331c68b858f1a41331e2c585891a3533166638cc50b0e332a840c06901753d1e03482fd01813ade06a80e301ca25ac4e989cd2bd215544e84d518e560f826a1c4d70a9d31fe2ab8c8098f31acc9cf4c6798ce0ad415f914c98cf402c15b90388fb307ec3ec4c3b845a38fa5aac3bd06be0e84123824312d7038cb3d48978f2e4b2c17494e091271574a9c478d8d361f52369c5030b6a1e34369846d0b821fca436c67d0a1121762e08b40906700dc9a3441f8306107a3f1c03b27ae4ffa3dbc50f2a7260b42a1850326c11ece01b93d9139d1d2e33a8305269618d405f86db235e1a9230cc05d0a1e4ec230bc8bb28d60ba4006946289fb060ca3344f7843e4902269c74b0f09116635a880508b21e1441987e2883b1e8c3f842738cd2566a0e5c6f90a3105ee04a920082ef264405d80670aa104e62749752800705ac02394532416573c052829902a609cc4b58c3b00061ee409c817b03961074905829912be0f440fa94f5117a24140bb8719147a14748c284e309ed05de1e881f529ea22f4482817722fe134c38d964b0c2d10764af9129223e416c38d8a3d2c96448c88b85730a2612c427e41cb82f604e44b5827300061ee40b5804728a6573c9058299014a054c61d895f083a072a30bd20322d913de9019172883b1c6c383907d2252465c0fa81790a1e10720bdc13912d609cc00187b902d6011ca2995cf24160a6405281531876257c0bd87190397147428f85b7039613dc09d912289ef0f440bb81f529ea22f4482920309de45b2269d19102ee44a20e5ca3d22520f440fa94f5117a241490184ef22e505ee09c896b04e6)) (q (ReplayFast.packedGroup 6 0x125c09780e306ee0214040802505fa0934051848f0a6740cc1598ff885fb109c21480a306ee298c126cbe517da15845f04025804e122424b88371096009c1bc80d501c6109c20c842b06be196c14b8cc72eae188c12687e10a0e14ccaf482fd14be0092283c5072b691f8628284ff005d06165ec8bef17b62fb45d58bf117821d243fe81848b1f11842c781aa848f321c5e98c77048e1a2c103908c8b1316245ec845117b51ab62308ab10b1f5da4255458997b22fac5f78bed17e21ad43a487ff1335123e14f8a62816302c4977426d84da38c2129d7430ef61e042c38eb11eb6094c123426b873a58da12ad71121c10576034815c84a7094c12a81331736204c5d24255985a204c6114253976e204c5de4247974630ac0998bba8487402414d8ff882bb0e541ce815c843b1404355415d812a539c90a4149804e10ac2139376804f09541de821d072a128c0f2814901ca090c12380e301aa0574013802f13a627842b089ca804f009c75b415d84de0efa0a4c3bd04aa08741ca84a303be07640a480e506be09ac0ae961701c60354129913324522a3c2c74253872a128c0ec81df2c6a07ec2528841107a20ac0f2839d04a60b0c2c494010d5a1f8424785b28fc358d454e46ad8b0a4f3c2c3458993a600bc049962713d226ac2c58a2c8587277c4dc83211361094e1ca839d049e27d44e994e7139a06d62b089e282bb09ac1de8255043a0e5425181df03b212940a480e502ba0efcaf288472c6a0b0c0da825303f60e541ce824f13ea2ed2129c25307f6426c0998bad17520c845dc4253978e30a41908bf4836b095410e81fb01ca0e740a49133036a0fec5da848d04a61b746178c2917ea1ad48a442c3877a095410e8395094605240ec81df04d630b42c483bd04aa08741ca815d077e07ec252884705862f522c4c58f02662ef2161c0d501c608741ce89e713ca320c0178321091a30220aec2c302ba052461583bd04aa08741ca84a303ca05242b08c2282bb0b0c1de8255043a0e5425181e504d612943fd81d90d5a1d4c1fd83f9132a226c0ae43d988a60f620aec1b702ba04cc2c48bb68d5b0ef412a821d072a128c0f28c7116aa0b0a2c7d63521250b0e0728c5d04d60ef412a821d072a128c0ef81d9029203941618d491bfa04cc1fd963521350b0e13583bd04aa08741ca84a50ff6128c0ec814901ca1d2416187fb0e9258944bf892b18420fe61fd962c858734dc6b5845302660fec3c9928d2c5909ae1358255043a0ef41ca84a303be079407282c3173509ae1de8255043a0e5425284a303be08ec1ce814901ca0efcaf28847107a08040fd858f0d5a2ed424683f90c962e945d08b91174e2e741358b9e87f31974a3683f88d5b0e5400d89f52465163e0fd839d04a6269c5da448f8a9e15e42d843f9999e2cc46768cdd063244ca10ec3bd043a1da41fc883d0361122e35a94e087f3095410e848b07f2037c2c780e5173615845cb448b83ca210c25443f98b1e037c68e858f01be0394161ccc5172d08761fc8d211946087416182550916049c35684a88917037c072858f09160ef4097848f19c11ab6426870905b50fe616183bd0ec606c4423851e858708745d980df0b1e122c2308a2f1a4209540a481e5187612a43fd884917220ef4072844728da0b0c1fc8d011992349c6888d2319fe0614668821f308e021468643f987f22e820c2c3590ee608f41da962512fa4b2c46d87e1299e06040c282e920fd0fe61de80e5088e51b41618ba70d0a1ad423f899f12d21baa161cd071a6633c468a8d251a5634bc3cb87570d6a1f7c4ce926b2c4a334c09780851a1d08765d98ca301be163c5178d2104aa052410e82c307f24024716909287f30524517858f01be0954690821d05860a742c780df171d0b0e2ef80e522660b0c1fc8ce919be33ac66c8cd519ce1e4c3fe8897131a46c21fcc40f0d5a1c241fc440fa2660a848af43f9a2c60fde5d28ba70ffa2e8a161d1330bbe0ef43b18b8f0542457c35688470361087606f858f145e348412a8149043a44cc16183bf07f2089432283f719aa33341908ce4858744cc07283bd05860fe66808cef051a338a161ce3f044a0b0c1fbc2a10c06457a161cce919be33ac66c8cd519ce33343a987fd112e25f4b12421d81be163c245814901ca103c5ca821d03ca123c16193b90ac20fe210ec3bd1c7e087407281490b1e037c1fb848b073234841de812f176a020459843f99a0a34bc1fc8ce699ff1d343a98d2e99fb0ed411e826499c32e5c9dc9542998b15845d14ca381be48a2161ccff0586347a62fd15f053a40325d9c0df176530ee0f2973c9767052424584612c69163e24584610292054cb1a858f03ca4ad40a9848b27da551a2c7c153091611840a4858f2c6a2ecc95a4bbf83fa1d125dac37b01aa038c1af896b2eb213fc28095e90a652ece0a9858f077a4fb40974b2380124cfa547c159201128ce7c28f6f02b23ed22c7c1491a42122c230848f2772054cb1a80e51466589c2d995e9151e163c5918bb329ca495a5d9cc5d16ab15846434b2396460fec610856118552c8e8b1909b102604cc6154a8fa772308c6378c730b6215ec92b8c7107f62a3a519c1532c6a28cc54ec16b145928ce2c391a50e5e1cec3e98a3318462edc638813307f6426a519c58f0b1632242b08c5e8b1f2ecc2c4c5611775) (q (ReplayFast.packedGroup 6 0x26e44db822117b11ade1c8839300e20d9474986ad05ee024c55482211b0d1ab67498f010c0e39c22d5c391070a0a2cad29267071e1cf43f9825706260e4c35b85ab1ebe3bd4a458f2c8b571ab43e087e10bce3a442d58eea8fc33a5c2d58f1e8f833a8c2d58f3c8d6f3c3c76f8f011e1a179c356cc7518021aec63d46619d22510c74b45d180865bea2e5c9ff065d16ae02e850f05e257522c7c3ab14fd16261b0835f14b60d841af83f10802358a29dd1d9038625da299d14b0e7a1cc41c7838506c20d7c25287d11dfe1ee413897ac8a0f177c93344d9aaf2600401d8ee6892f47644a689572382482443f91c52af11216b6d887c88b34ea4435445791764d421c1c0492df50bf674b94451d2109d60b782d684e3306c1f58c2c849b11d4bd6415d8b5611bc08883df0e76154a013c45701fa236a012c025077a009c09740e598de31c43fe8c72810705548584027804e109c214914d004e12540418275084e03941bb815c804b049c01383770049061615082ad2009038e25a84bb0a02184c3848382804b03940418027004a038c24b8275084e0576121824c81c7009c21384290fc10096013837706be0ef401384190852009406a84d901c610ac213827501060bf4323813104e212ac1cc815d08c2111c51f80a30856109c20c824303090d6e3d68ad084e31214bb4827106b61164129c77d04a51366041851e85fb009404286490a42020e1de8025010619244cf851c81070bf43858083004e109c21480e306ee028c12344558afa52fa17ec3bd0a66009c1bb80e301ca00943b682fd0ba21154262861288ab00941de858903ca009c21584270eda03941bb971508aa12ac22f82fd0ba2118c1ca80d501c60d7ca4385d50d522b7431784d90a0d1156013835f077a079424284550f0209c222ac0e301ca1314013837701aa039413a80250eda109c215835f12ea5c5456e43f98ffa2f5a1c1c4b50d52184a17ec2750cc108ee3ff8d308107009c213842901062e3a098c45f068212aa041c027084e10ac5f78275004e109c5f68027084e10645ed81310106009c2138bc10f260d643b98753004e109c1f483b505fa114c1ec88e711d626541fc87fd08aa3484a74823b070604046d985171b41115601384271b7a145c6d342fd8ea6009c21383e908aa14ec17e8bf08a7723ac4ca83f90ffa2fc222ac589004e109c22a8baa85fb1e4c3fe91b1131a4b2c4258d3f0a2e34ea098c0e504ea009c21384191aaa36b46c983b50f260bf46d887fd02610bf607280270832109c6c9835904ea36b43b9858907d23484a748455047636a469e845307b20404b64413183ca03940138419084e364c3c982751b5a1d242c4842907d20ef41fc898d11c60f640978d3d01aa1ab42c7959506b5020e0728275004e109c20c8131010635546d68d930a5e1d24408960507f1020e01383e90832109c2c481310ea6020ca7484550a76204417e852f12fe24ac1fc85571b290bf66a982fd1a6914ee3a98275004a009c213841907d2365c6da83590f261de42918d4107b2239c47588f5123626542e587c10d021db41bb853b097a184a22ac4630b460f7c1ee89a281071d4c13a8027084e10641f486b71b2e37043ff845513361ad435880828d6f204435b8993131a49ac47192cb0a5e35646a9879110960f6469a41318dc2039413a8027084e10642158d571b7e36bc6cc83b50e9a23e46e18805026225f43c248f9804e10ac07284271b5e09d46df94e90aae36da098c8e32596009c21583e908aa1e5c1ec93fd29aa1f7c0988585134623e46a78cc70d6235324cfc085155916262c48027092e07942138429077a04bc1bb87e10485212e9fe94d5026216144d146b78ea61ada2c4c02701aa038c41b884b01ca09d4213841908560fa41de89b30b1226d45f68be1133e155c3c08be284eb009432582748487090c4d5c29f054a4422423c2552039091e42382471ff1269e23183de933f117c24694e68993118c41884aa891340f415c919a804b0394012426d808609b20a4c2a120650096012814918910576b1a94bf06b64b5c27f815c8293009407184c9004e0ddc2448149084e10a4051889ba06640742f38ff8912f0a8453147e1807e028a35bc3f923621e446cd46238d6e43d2244c0251892009c2158427004a2f7c3118025004e109c2448bde8c471a2c62744898292009c1bb97a885fb1e4c1ec951907f109d63b1877b004e0ef41af81b109321224097975704ea3292012c149004e109c214841908560fa41de80250ec619440d887fb0932125c418863f025e038c1bb84f301460bf42478be717de2f6c5f88be917d61d4422a86b113350bf60518ff92066481480e4247854e40ca041cd89198e36ea012c027084e0ef401284f5155a0932012c2fd004a05240138427085210ac31187e1010a020c12380a3112e40dc8049033092a1a2c7f483770b7a3fe41038d82912f05240138377108f211c15e97a8908f0ab489247e18292009c2138429077a04bc0718377092a028c531424785fa052401384270852020c0518247228e0ab48044247804e10a40a48623010a125424280d506ee1064bb4835b08b210ac1238c6b0ac2315a311c3bd0a6713d455642fd8292009c213842905fa079407183770146020412642fd877a13d409740819c7614ca012c149004e109c21483bd0932) (ReplayFast.packedGroup 6 0x4e9a4fac7c70e89034616280d087a70c14b66870104f64c8405f83510022007c1e949e9971a2e841958b9293970d5c22691d71325271e41294c8936f0f144248ff693470ddc026971e933f11ac9af499b88d65baa4c9c75508020daa4c7d2f1077d26363b0968492ff15ec2d64965886e495a0a2c145075d044e0899524924324f446b48f981de03cc1bb817291d713ac28c47d98b7257ea3a0c0dd1e491ae606e83558ba23c9206ec0dd0e8239f206ec7d91e9223ac00880dd1242169c2e88f070e620e143a1839306be47fc05d8355025e271a1aac7310e860d7c0ed89c681bb23ac02680dd11f2004478380990b4e248405d81d71c960d5435c8173059239647778ecb054a55b21aac15300760e3c1c981af02ce3b8c050887512160d5472c4921818e3c1a47cd1ff1e0d23d60f0851e91d71744398874306be0d94be68f070b4e0e141c988eb2df204bc0f091fe91d71744bf0484b8cde143449047d99e0e000c3ec47e1900a32c23eccf07043639f23e8c6670a2a24823cec27b046109ce15581f50bce19a4901896523fa241c1fa82728c0f0a94303474180063c1a35cc36106ca15f4ab246b7a386591a356c7e715c51a7e0aa81791715174627785d08cc3046c5c244f389e65e3a31dc6430a391746126851c8b5713d447845a7849a5a321b1c1dd0175093638c83630e163c3412682990b4e3b7c15682ab1ce244cc02486b70c924b3a2d3c3630e321c2c2d38f0c86c71c2c12682a106c6093414d8ef286c71c2c1268363013216aa1b1c24d05320d8c1af863b0c92174411b463b849a0a641b1835f045e174602482a11d0916ae15c97bc8b4f0a9c1264533828e06ba26cc03312a9125e4c789ce849b1c641264383861a02fa126c70b049a3d221aacf432ca63cda126c24d071e1bfc1c8830d167a0d5478386e1242a004473e8e59262e21f43e188cd23b2177cbdd836306be2f64198972705b10d5612680950dfe1d0439e8391071e5f4c186867f0f3a09341c786ff07220c3405f9215002202940a3873d0e86160c2d3859d0a361cc41c28743072613bc3288541245a24fa166cccb0fb1093678382cd04990bf64e791b723b50b362998391071e1bfc37087410e7a18ec31786390c621c5438587f3059a3a947538ea305fa391c1aa8383118a212c74843559d4a199c7338033139e255443e88cd11d60974aed8803102a361217ecd0b0ba2499c7338e912eb61982166c6ff07221d04317870b0c62185429986e1059a342c2e8926705fa3d741738e851de61454add42fd8dfe1b8417e8e871dea3cb42f3849685fb0bc428a86670d7e256443b81bf09b239b4a218e74859b1bfc38587150c6218ec30a85330dc20b347318e651cbe0bc428a86670d7e1ae44ac8e45037e0e0c4628e4d2886394a166c6ff0e2a1c2c29986e10d3e3d42126c71505fa14cc1c8838f0dfe0c4c37083850b561c2c166864709de129447a824d1cc60bc4356424d8e621cf43e8869f049a3d92166c5ab0a2e0bf429986ff0dc21d0c1c9864709d213bc328854f1c5223d41668e5f0d3e3d72166c2cd1cc6399472982f10cce1ae4b7e8e452b9a3932166c3930e86153c34f8f3f1e5a54841aa91fb059a3bd21aacf2d006e143c1aa8e872566542cbd58a188d3f015417887c10d3e0ccc12e87e091eb3a947518e970cce5bf4475d7c91d21212e5298e968d73199c35c86092fb6394a3f0d33b1106222443b81bf12c2273c77787e10cce329c4258e8b1fb60e0a425c8032e491f867b08e8508ea01248af82cd259d1ae6726803912aa600443e88cd12c20ccc4018ca68d5b397c732873d0e620e3c1c28e51094a1f44356469f918e470499d8f508b571bfc1c78391062616ac5fc42fd85fa1a7a283c50723b51a7e37f85ab071e1c2c1c8831317b20b6416b817127d909d69f682752b39162616c8bd885fb01cc29986ff00861744967869f05fa08041c8838f06261cf4398838506c20d7c38a8645094a1f442c486b91aba371c6e68dd71bb60e9c3aa884a8d730d841af86b9075a23ac6e58dd31bce37941f5874f0fc123ae1d6836106be23ac6f18dd11b9208fc1f88755296d23ae1b0835f102a5c0c8b183f11b891ae66ad8d5f2e0635822c4c6b9063e162478e82f11d291ae61c7873d0fe60d841af86b91c1637c47068dfb1c0635dc1da874910970fd43f0c23f296d1ae635c8c41047a0d841af87e11bda37dc1d3875507ea52da3f0c74919fa1ff445b89872c491ae61b0835f1aca35a46b98d7507ea5c3a17ec5330ba2010c967869f0bbe080416686090dfe1b8435c8ea51d460bf4733866f29291ae637f86e1092e3a1c742866f291e4faa24bc6ff0dc2125c7ae860722dd16aebdc8f0f05ee3a4a299c6ff0c7a095c370873d0e620e3c1c286490caa1c5438585ab050214cc7878f651cc61ae425287d1049b093478e46b99e1e1adc74389cf10fa2334bdc83308d6f012416696b88d5b11d43dc8dda8a671b8437f863d0c92195438a870b0b5618241af86b7243a537c35c8533059a1ab2299c5331e191ae637086ff0c7a194c32a87150e161adc90e805304ae0e441c783130d711f0617885152ba91ae61c7873d0fe65ee41988c071806302c46486b9037e57547518ea70ffa2be235bc6e10dfe18f432486550e2a1c2c2d582810c120e441c7831307260d9403886b72f72)))) (q (q (ReplayFast.packedGroup 6 0x41444f8808513c6303c4fe4b17962e452c38c89de96533f04019960e962f458c5048445062e12a458b8b27af6a3fba58bc9df088a0c5c2549163096a2c5cbda90e8962f0a6401d952910ea21e44858a07256627248b18445062e12a44e2847314da2824afe910309ea4b8c7cb4a6f888a413c8d086ff220529b68b18445096e43c45378b17096e282481784b522d6031c53689de963716dcadb4a6f888a12dc878916314de2c5e25497b522952b06124862e94df1b8425d8021096e29bc90a80bb2642147c8d4953123162afe4ed86b113d529be25b84b522d62824063902e94db00845d04a09888a282453689c50032482c05294532bc129b65048bdb05960b4c53749ef8e1627ba504c003088a282400c80a5241657844e24a09941229b4ae6916294db257c5364a0980062824537ca6d22c5282600c8a092ded29b68a584732b8d28260018a03aba20b5a500ca0115160fcc55d4a0187da0fac54149f98032482c21680a493e74f348d0910293df140430198208edf26f41f589c0804f08f401388af04c513569cf84d48b0f14041648be08913075c05d44458912111425a802d0032161c3b78b0513f24ee432b864b157e29b411a8d1116351dbe2c38489088a00640158b170ede27bc2b1856516764ee407949ef896a00b400c8a010ac228249dc86570c9627cc11a89ef1a22280a3b7c4b70912161c58b84b92a9229bc2aa85570ede2cea537c4b5005a00645938561165e4ee432b864b158208d45378b291a23082488e4b17961215542b18b072bd227da2c3cb1702d640dc58c8587006e344438587190dfe452c02d8445003200ac68980ef232a045450693169a27054c04d9763232d3446244851e963312dc8c24b17888a2c1424489f90edf194428f45879a263f3a244c5c3096e461425c84b70a965f048c8444582d640dc29a84b5003212e401592170a821d9c3b78b1927c22c7c58b848903ca1112244c4b7007612fc484887f0972552428f87190dfe1c2c8a58445090e07643f99213013a161c2444445b032111258bd1631a222c5a58fc4b522e52c6625a815302da45cc58bd163007612fc484887f2cd927e658c8b1f097212dc2b3855b13f2552458b4d139a2e34546894d1789ea146a68ac1e10b8612dc00c8021010e022432b84b90a9626944f1855f13a106d60da89d293fb155c2b289fc9a2712d400c84b90056049cad64d1189fe12d401584b702b2344483e90b1029a05d48b9918500ba143c68980c72295344e01d82b525420272688c159004253fc858486d812a15ec4364229843208a40174d0f87164b12686d46f204d341ea27856899f333e41f584011a0d335e66b90db19b52b7633a8adc827716ec09d4d0b81e25d3c0764d058e1e58c2657c04d06ee0b3c0b68cae9a0315ec2fd4cffa2820b9c8384cfda2c60ad48a54cf1b0062faa677cbeb17820c845ec4ced8fde1b6a675c0f304ee0efa674d6532f3224522c3c1ed0b0e12644d347c18dca0ae43e082f10002483a673c4e52699266e1e3899a870317344a3891b070224da672c3ab09a5338e1e08347147d338623886e10656230a66fd2350ac6159c6d64cdd956e205455a45298a52150246dc46108be02fa226c0fd089a236a66cc45f067a12aa63cc759048231e266ac8492d0924861b58921234d234e469836e99a72064195847c99a304448ad4ccf907e49c2666c6a325b9332e21a84f69993108c0a24cc787820d0c2524cc583be295a659c3c10686128a658c3b9084e128a359c6b32c5260fc3784267847e099a363d5eb0d8d062e099818a945750640604a178046004c0764a119422285c1048a2a994b0f140d84ca381fa563a63dc02b003203b263bc3b9084e129263ac121004931ae95d96c284a31b5c12886da858f0b1cace4c578cea1bd436b4c49a6760bc428a944a8f8b22048dd47098e121f14352471f88e6056c90645f185720b9cba88669000a000414891b912ed17be2f7871f0be100f601e9498915722acc1d4971967a0914b4547f58fea531244bc2992b3a123e44b848f12e23ff2207c2ab081d30be02284c4933709144cd4c2d809e13bc2624c2b807655e2611c1f32e4d306e46a934d002232ca605c37723962f5a5dfc7c70f9a4e14307853d177e2f5a603c377059e1112601c2e7242130063c0877f09b50ac615891b48c571beca6545dd8c5617725fcc7cb1d652fa61c58387036509de13b80ee97cf0ee41e0823497c704dc4464be197661aa25edc01924152f5e1679620977b1c544ef4bbb8ece15023e4c7c50f922b425dbc235176b195c5724bb38f8e1f345684ba7b08e4b325d2c25d006a29fa57ac2a5281923a611e832128f5227612086bb126d062e2298af5031622744744ba3847a0c7c1314ba1867648525cfc57d02992e7672580d097370ae48ed894d12ae470443f91f5000255e25cbc06509da023252fc2b304ba297a5cac8310fe52e361e0824505150126024829d22bd012614c829f1fd60a6c86080492ded2d5674795e31d8d2cc62bc850893eb1c2c2ff89f50d512a7601d8a9c95f3377cb058e1895c75f640d7406f80de18b490e4add8df21b6a558c0372cfe12fa54ed3cd2a292a3ebdf983a94ff01548dd888123e9298e31293dc94bf1b94ae94a5b90fa2184c1d4a2fa98a53f23a5c71323fe1d2c28e4a1989de131a4ffc29f2f96) (q (ReplayFast.packedGroup 6 0x14043528a1d16ba2d6c3fe8a1b16ad287638685010d4a287440887ff14362d9250ec70d0a021a945b4880516c2286e32583e294232844406881916d128465ae880316b528263258b0e813b02740aec70d13bd0276280936d0e1a027404284ff02ba06dc504898916322844411880d103e28c459d8b65235e5aba508c6a30a024db4594924b0ed228448d791fe942313fc25a802b02a25abc50d8a1d18320d0c5084b298e1a021425d84b7164e0ce41a18add0cb65bc43174b279606201457d4b19803214049b684b5097200ac1df875d144b15040de80f294132824ac44a0f941e2bfc4088afa941f207c40c8b609413140438686a50c9627ce042844593c620444f3415d8a024db4386809d010a13fc25a84b9005612dc13b86a5251e1eb422290df13e605440ae91ff0b465f0487149f3896a43545c38adf10222b6c3258ad4888b140438686a50bfe12d400c84b9005647fc1f185410c9611140a99348888b111440888191462078c57d4445946a2d840f1881f15fd09de3868501010a09dc8ff96b107c62624222928329924bb43219274931312d48a884ff096a00ac0a9815927ee427a222c4b9096e152c25a916522da15145998a25101a078c5754277896a438204ec0850a0212d425c86a70d524a3c3cd939b15322a8c406880b100a2a2c54897e51535021628084b5141202144f9809d1e623ccc812917b04ee4db4386911d0b0e458c15d89b484ef12d4504809d204a111487489f322f63ccc79880850a02283c5d9870b0d5102764f98b1913120214222802d04ee02747e99101164e452c507939507d244bcb10959906ee193c3268abd0b1e2c42593cb2904ee27cc04e8f631ec212dc04284bb0042031c90a92f90a3e277c59380ba96531c644f9809d04ee2c644c4844522023f4c042802d2296283c9ca912f2c421924acc409d8e1609dc01d80850a021a9c2ef93d904ee2ca48a58501010a1a9c30186a900764fa404e8ef91dfa2ecc67e4b298a3a140404286a70c06177c13b803b131218d426080c7120e4bcc4308b2f16523f3a597c445004243148819215054a4f0a594c2770076140404286a70bbe1304484887325be2c62593d1a9233a54c455f49f3964e2c644c48445096a27cc87496cb1f8127ce593821b13e52c9e4f98085141212d40168019204a2c9c2ef85e725f64002593c4b5141240944c48f73006e13044848873096a28248128b1913123dcc01b844525be3fba4f9cb191312282422284b5164e40947f78f73006e599c5048b271632452c4c48f73096a4094a399001054202140168a09088a3fbcb1089f2964f452c15c808513692c7e28785f0962f54e42a1941694df224445d937294db0f447c64a0f99fa27ce8a58085088a27cc8b149899312345a4f9c4a92f5d262600c80211312478c8a54989810a11144e489b50a2e277c194831d064e27144dc89b1078233622b3c4b9096e278c2b3855b134a55244e84421805a0064010802b13a502160428277941240da042c08504ee262429a84ff003200aca5f8167084203d24c4d819163d09de13b8b1f05324acc4e48535131213d47c5498996320a6458f952910f2281c01d8085003200ac536427785322c7ca948879120a591414c8b1f2a5221e4482931f163e00ec14c952910f2281c58c80190056021413b81152ac227cc0aa8fcf003200ac0428277131227cc14c8b1f2a5221ec51b84b9096e55244f88175286627424c4c4b7230a2c7c063914b131227cc14c8b1f2a5221e4503803b139213d496f8f7e93130a644c48b1e93e70a6458f952910ea47040428445096e43c4507904f0a1e01744f9910105922c5a4f9c445209e12dc87891c10a02086c8a58a6f13e52c5e4bb914a941f111425b90f105322c7ca948879141e44040428a070076006401592b310be14d486297671f2e29b602d8077022a09da507c445010a2c7c507914b1db63b7414c952910f2241443e8861007614041678bb3218a60ec88186f5278a1a92507c2c9043644024fed28f0d49021614c8445096a0064010916314da02144fe8a0f21d2478c5944a0f93fa2c5c3708085164e0a6401d9163165e056c0508879120a4c7c29a84c10bbe12ec50784b723520cdc28f8a090a0200b400c802b0cb64ee411a82dd0d4a393c0794b2f8042021459389fd162e1b8406380bb0076147c1709163053211149c3908503461722593c085003200848f18021242a283c4fe8b1714da458c14c8445096a2c9c8748fc120e645f4abf88752382242cb834b2793fa031c0424a0f964e27f40428a6d22c60a645048445096a006401091e3165e485450747e380ba1f8a507ca0f018e538c8748fc1121a21dcabf4b2f8042006404291e3164e27f45368a09096a0b841828a0f018e143ca718fc125524c2a593c9fd010a2c5c3708a6d1412111428084b50032008430a92f30db20b848f180c7141e43a47e0850f0236292e0198a4a93fb021400c802123c628240428b170dc212ec01084b71ee627f47ec921501764c8428f91a92a622afc81f49fd94da2c5c593886913f92c9e3708a090a02470448593cd2e0e40fa4feca09088a3fbc25a955d204902168b18a09088a452c2548b27162e1114254914b14da458c14c97b5088a12d4874952910f2281c43a91c10dc212dc28e851f138a0cac19192e1256626c48e68f970cae) (ReplayFast.packedGroup 6 0x12bc6998a8b0c821df4413879b0d4e180c9478ee705363c02320c15d15ee172e32a8ae4895f0cbc5348467010a1a8457b85cb095e05722e5c32f08ce29a43508af7016e021423694c90b9612bc57d45cb896a12e440e8aef0b3e2bac2ab8bbb15cd119e19780850b96119a27bcb6510062d82233c32f010a29a453d8be1103229dc3288a6a816f0cbc04e8085096a008405b8a6914ca119c53d8d1f1032206c53b8a710dea54c427b4467810a027419780b714d219043bd8a65096a1d742338a77101a0c8c53e8f0119c5119e042809d065e02dc53486410ef612d40168019049a1a8434e94ed176629844c7846707fa299a320ca6514d212d40108be114f22084404881f14e229f453b91af0dea13de060826e862320544048b690d422d7205bc32f010a02dc35d8aa7062213dc67e4311810a262455c877d0a022ecc1c7824d06222acc36c881f0c822ad24c4c80d10122acc3298ab48d7702dc197809d010a140425a898913de1aec3bd865317661b6c78082e91e5927be04e84b500421df44f78bb301823c041738e968d7712d40ae8a0115ee2c0c12686f50c7a2ecc57986bb1e5d27be280877d13de2ecc37a86d907222852500c4b502ba2a1c4048b57049a1a845d98a0115352a1e25a8b5d049a1a845d98aa314030c6c78149ef88de0c424c4c32f013a021425a80211a2213dc13780c111fe26245b0882110122cfca988b68931302146938815100654c45b248ff810a2bfc57d87fd10262c0ca988aee816f0cbc04280b70b9713dc50786550b0d13de28086530c9a1a92137ccff05ee0ba483040b7816e021404e832f04de0064905809d010a12d435084f7138a05ac2e544f7896a44c44e289df010a207c1918ab5095f0f244b74467a2620a6c886426f89fe12d4010802b05aa34546998d3515162a6c92088211012207c5488aa323aa46bc54381510182280460c913120ce300c80840b7865e027434080850a0213fc25d84b5096e0804301828104de02dc8ea870b23da2b74352829909ee18bc47f92311a4a2e342338c792666172a05bc32f013a02144f784af0c06080434085010e161a9c27b8d25016e2a945c640b78a02180c3538299050213fc01580b702a2262436c8aa58c8656224c4c4b518f211d4830914121220bdc1e88aa4816f140430186a7053209bc14084b5096e05d450a86d918f211d489c900520c23e9c8a0898905ee4e2c05b4c79a26245547d890670dce574a5f1c5cb226211e486a4b8d95ee2aec5538af118f22bca50ac4bb096e18bc3219487235e531a2e5c47508ee4322257c6030a021a9432a86530b0d0cbe04e80850a0213fc25c89b1078234bc19784a507320e3c231845d0f5a4a3c35286550ca6344a197c9b11a5e34d414c8471013a021427f84b5095e00ac25b82cf085a106c0a78d370b963b9c883911521122e34688911b0dce0ba4337850d065e2a9450a8be3118d172e69b802b136234bc69a841b09fe10b40a782cf0532027425a84b70b963c0489c909103ea2e34688914119b234948304cd98a1a19bc02e82f726ae2a940998a14971b0f0422f824519b20c2c5c693df16b1344628086f50db218dc35245cb9a6e26c46978d3508360b4c14c83c108e20274042850109fe12d425c80211a2212ac66c838f08c611843d680c1251e1a9437086f50b9534462808021090e344437a86a50c9a18dc50e86d903ba09145144d11890e34d4169829908e2140425a8b591a4a34442e586e10d4a19345c345cb8b96408c60190708b9760ec17485ca9a6f26c46978d3505a60b3c04e8085096a1dfc1cc839d0efa3c0c62b8f2f0dce3ba41868e771a4a300c74c4d358a021aa4324821c9a5f26c41e0809d010a12d401680191a5e1294218842b085e5e7469a86e1049a1bd434e8bb3046e3c0c7978ee92cbe39da69acd330a0212d400c86a70c0634d4be78bb29a6b12d43be8f031dd20a6c13b4d338a02194c32686a69a5f02740428399071e118c5d9870b1a5e13dc28f84a9003200ac0f28d31a58603b2697c5010d4e180c3268277096a00646914d2d902a278a693c81510362cea2f5c5eb128221941b64d2580424852691d20b1a2934861c4921e9a3f29ec4018a7c9a3b167c2a54d1b83ca03b268cc77d19c71e6c5684993874a264a36fc50119c60f0409886de851b0a344e04d15add2404480282af1fe9344e5888b130ffa2c52688c2e919fd33f666e8aa697c32cbc53d4b27a7362c9c8084ba18c9a08ba5c3cab3156a204455b4b2f94d2205453c458795ca2c4440a8b12813b021428084b526da1c3404e8b2f1e4a161a597c50105921aa425a877b0efa3ba413b8b2f02ba2d745ab880915ed2cbe16484b5003210c405182a51ced2ca63cd815c964f0a8c7fa4b198a0212e435382770f364a3a518c50109fe0f14bea84a6941f283c5ad8b57102a2bda50eca1d16762cfc4088b36943b28745ad881d16c1287640b881316ad286e5848b13102e2c3a19bc79b057705745ae880916ad027618b80850032514c15d86b901390aee00c94530042478c386850126da12d43bd877d1cee39547748f13258e0aec797827714361a8c9c782971d320cdc90a427795462a644028a9a813b12d404e901c82bb2c9c406881f16c9027604284ff097212dc04e91d5143623fc1cb84670a9e47fc2da85c9036e09dc0ae4a1b8e1a))) (q (ReplayFast.packedGroup 6 0x2da440280ef136e2d8253ccb5716ba1ff45ad4a1d8262147a222c2770262111413b8495013a12d45ed85ef13691116213842d085e10ae0428019005603b407a81e5131a287213bc2770262277a146c02d00320f149374277813a11143ea8a8d088a0a34098809d010a12d400c802b13f210bc218842b14f2289413b879b2a6603d2546d615088912be2159206888b11149dc89f2888b02142578444944b4f6c5124a7984f6390251fc5010f3b117cbbd44af895e0f1400c802b300912be25783c5147e10b40b881310a3e0a3404e84b519aa1d7c3ce8a79159a2a7c5a493db150f082c88c4a79896a45bc9ed8a718d0a2a4a51fc4ff147e0a340018172947f05940b384a72bee1174b574923931a03d2257c08518f6006401580f5131a11121b8c01901490a360988085003200ac254828d2bc2109c21784af0a0212d4010845f08c6118436d80c104de2acc55c87ff156d0a36098809d010a140425d84b5004212dc14684ab072a117c23184610db60304137862f15662ae455786b122821ba48bc428d895204c404e8085005a00641e283c307720dc454696f7091e2a7c54d8811153104c653c8a8714f2027400c802b051a28fc09883c30772248caf080ec924729e451f813107720f0c1e086cd013a29c414684a9010a12d40168019154a0dc454d8a8d153e204c3fe8a911546197e92c85171246197a546c01900562a3251fc021242a28fa546c43101d928fe53c809d14e20a342548085151a578451f4a8d896a2a9454086ff04dd0a3625a916f068a0d041a389b5137228249ed8e4108320a32538ca79013a12d48b7802d0032194c5438a8d068a53b45384a8d94f22a1c01083c50262485432986390c8a027425a916f005a006425484c92b960614137923d15012a1e00c89f924160d142544a79803229e43288a87068a2a344fc80a52586146a546ca87013a29e41a282db005a191400c865324792a1e53c8651013a12d45ed8a8714122a32543cbdb092a2a945464a79813a29e45ed8a87092a26d4552c4b50bdd2a1e53c8bdb013a12d450a4a79813a29e43ea834514f2027400c8a8703c6029416d4a87868a0214016801906c6118c252851b0c8e2f9c16b4a79884e10b42178487010a12d400c84b900561bfc53c83630fe61cacbe64a79803200ac68d4a71a7b626d251fc427085e006401589e313ce1ff44f580ed078628fa532c5a30905289681082a5223128564da8a09a2a60ab45554941968a1a2c5ad45ef830a45ba2cfc3b901d912be96d84aa86c70d8c2578b430ffa2cfa257c80710262da21b1cb6116ca200459d415d80420d8a04ec70b013902de32889c8813b057428085ef0d4a17fc65285010bde1a942ff860302ba167c04e80850972287450480b7095e289494744af810a287450a84a9248607944a040b782ba02dc12b809d096a0064010838f095e12ac0f28086944b140425a8399073a4b1c797830d05d22e1a50ac5010d52106c2168427010a287427f801900561eb42318d1b0955282628086a902ba027400c802b07860ee44a0842d01d925060428a1d003200ac69845ef816e095c04e8085096a00642f78a09142a25041c683851766348c58c494182ba4c4c2cf80b7013a12d45128a9915920c641028ab31dce3ba44a04a158bde02dc12b8a090b3e2854512c327136928560ae83c50ef64c4c2cf80b7013a12d454c8ac9063208145598ee712832ecc91045ef82ba585404e815d085e348405b82570d461a0404284bb096e196c50a862f290e117c9108c77074628942f78b4b168a20145a345ef84121d642f7894110ca0dba512cac9159620145674a1582ba10bc04e80190056118c3cd8c77094a0f0c9b380f2941300b400c96888d9b12ec25b86cd235105760ae89c493df04cc84c46f5a7a608141038ac48b3f02742cf46bb95ca1bd43258a0e82bb0214238815d13de1bd435d4a018c962c4a233c6f508cd27be0ae850113131c2c35246f58c8e19142c346bb941e192c5898819161d17ae2f58b69101e2cfa2f5c81b10062d0a233ca09141d0cbe40d882116c10c466938b6110422cfa15dc019005603ca0aec0b7013a021425a82bb065e0d7c3b484670bd62b443cd87a102ba0c9489883ed15b62024570415d88e205741888a9b0d422d5a188c80906222a8a2f5cf0308ea3c4a233c35f08e2095c25a843517661dfc1cc839d0efa3c0c62b8325061a494a197c0b704ae027404284b5065e119c2f586bb0dea2ecc78084791d851bd678184791d891aee12b86ba8bd712d42578bb31e06395412e8ee888cf02dc12b832f013a021425a85eb08ce44c423c90d50d77049c00c802109ea02322f5c09d010a11d42cfc4b5227512be7808e5304ba3b9a233d1311f620974886432f805a00643018234816f119c05b82bb8eba12d400c84b900564ee451240b7895e119c05b8681010a140425d84b5097212dc15d832f104e46ac23686a70cb65324b0d8ccb0bd6208440f8b370b3e2cac2ab864197762c722f5cb47169e2b6c56585cd074a0fac3ac85ea865f021425782bb065e057432086bb14f2195458846bb901229f432a8b148c831404353831116ad0aee2578467065e021434e82bb08ce12bc05b809d010a12d425c84b70efa11b43cd94c9251e0e44780830b08f2100c76144af88ce02dc197809d010a140425a84b914d2) (q (ReplayFast.packedGroup 6 0x40418d8227026208f428b86cd162a0a9c92c872b0f1e1e9cb42865314d62c1458589f7160e2b5458683ad047e1d4c07f87790a460d642249550847b04c40428819097612dc5088b1d168a0a9c8d58753161e2cac5a686570ef2148c2e68a7727722b241ab82091326234446b8867127a1ec42f64131810a20643af96850c8a284458e8a05054e2a32080c31b010a2064080823d044e0cec0988a110a2e2c52098c085103214041538a652a6204c43c7836f068618cc32286d886df145c31f965886871abc5878a6b160a2c2c5838ad50d961d4c29183592e262c3219dc6570ca62c3a11ec085103608f2080c31b010a206c080823d810a04ce09986511611040613b831b010a206425d84b914222acc52882a708962cac3bc810106762d14326875f14ee5a1492283ad047a0c7c5028ad703760d641f8844d08f50cee0428819161e195c53b93b9075a08f456482091395089e25a84b90ec104c62379656813b17ac5818aff10022bba013c09d004e04c40a980190056061607a898d01d904ce0998b5b10462cfa099c81910362cda04ed3b9004f04c40a98027010a061404e8afb15fe1ff44098b0315de120c8d6813102a6009c04e8085030a2bfc57d881315de1ff45818483141e04cc52186ff11fd04ce56984b50266427a04ec13102a60dc40988153010a061418883ef090646b404e81850262054c013843f068502760988153010a061418883ef0906009c507809d044e0d0c220837706e60de4a9884f706760dbc2368245062627c414544f7941e0de425a802119ba030438c826e86f31c0416c43438262054c042818506220fbc2418027141e0d0c37f9530868712d41bc881515b60d0c52a4379896a2b7c1a18a58844f12ec25c822706f24912241c4ff0056053c532814c87df13dc40a880916d106160c283ef013a04c40a98027010a12d400c87d5086a0ddc24180a3144a2024545448386be1da468c84b5003210d41bb80a3144a2a8a233c77d0f36093456843ef8262054c00c802b01ea1d9c25a84b90a81064e0c9848286870fbc4f74185896a12e45dd809d0faa04c40a984b5003245bc1a1843501462a6c0c2969f14490d0e0a98019005603d219fc02d00322e8411b42778a2e2722103cb350a2e2c2a098c9a9004e0274042802d003204c41038aff0faa10dc21c8277045e08dc3b286490c9a1f3c5948af684ef009c1038aff013a1f5421c83431515081e25a8085013a09dc88b8e35004e119c50a8af1176a29a41048207067d119e25a8085013a09dc88b8e350f5e009c50785cb004e021404e84b50f5e45bc59784670d762bc2233c68b04120cfe5458433157509de13b80850f5e009c19bca0f15f6204c577832f8a2e2b9213bc7af2772009c042802d00321aec5db416f8cae08d2098c9a9096a021404e81311c6a05bc219831b04ee0b0489d847902da438218dcd2d010909de25a8085013a445c40c8a1504ee2d14564820914ee195c58742a7897212dc68e4277813a285425a91170ca609dc3288abd041229aa13bc651161505be0428819013a05bc153831b0ca6285454c8b450d1609da18dc09d142a12d48b791170636167c34586f514e50c6e25a9117013a285453093b90de90a9e0428815013a12d454d916f054e445a0b7c4b5010a027471a88190f5e009c016801902de119cb85416f896a021404e8e3510320c6c326865304f62a645a2913b0bde1a2c23c816f21c90c6e04288150f5e009c04e84b5141e2a6c27b916f067e337418d82ad2276257c80e41319352009c04e8085005a0064098832f0faa10dc21c865f0e9e08dc3b28649066e1f3a3a7c09d0faa10e425a874f144a26d23a7c09d02e21f5232fc32f135202743ea8439005a10dc1f48131010a12d400c822f220a197c0168019045e0d0a32fca9b150629841d88809103e1d3c37a8aa315320dac41388d7150222d45d1432f826202141978b3f010a009c222ca0f0a2e161a19fc46d0d9e0cfa1d2c76d0c250dbe25a86cd0cbd04c64d48131088a28d41b78433077d0dbe51a8acd074a2874566809d142a2d243ac8085096a29ec104911916260dbc328863f11a22d6c5a88a8792861b8c41647618ec2150250ac4bb096a285251aca01005a00649dc8235143b195c58944458262027425a802d00322a7c2228a1d169208cc329827b16b60ca4343913e943b00b400c864d277208ba50ac75f0c25167e25a859f077d11160988a9f013a0d0a098c9a9013a02143ea84450261167e0b88a24888b203421b8439005a00643ae8205046e12d41a18a990ca6298437a9116868712d400c920b144909de25a916e826326a404e87d5086e10e401680190eba081411b87cf0f3612d45518acf02622d2c3438a86840b12ec25a86130c9a3902098c75d013a1f3c3cd89a90faa10dc5678439154600b425a801916ba194ca768a7d040a445a013c02704ee28740f18445013a021425a87d51c6a28d2013c44504ee28740f1802b0262118c00c81e5004e167c252402784ee28740f1802b09fe07740a684450262089c00c80a503ca027425a8317142a28244da89c1137226b44d2834305ba0d6409989b104023aa41d98026942b09dc50e81e3088a0064052809d096a0ce450a4131888a02743ea8130951b1564595413184ee28740f1802b003207942228131013a021425a8e3516b6) (ReplayFast.packedGroup 6 0xde4222828b07760e144f384210a3a03f432b864f0492213c236877d097612e43b887450fca0c32222c4212d190f664eb868513bd0ede57b8b572e062b22124c4210a3e279c07e80e3048a147432183790a02117c41b86d706190896ac3945c81c7108428082490db60f641bc89e713d626e44ef89db01fa1ffc23f899d128e49acb1489d70c9a213c42689e30e921e14a2e83b7137a26941af82250eda079407180f9196109264f380fd049220dc418842a87b312ec25b8ac08493279c07e8421138a1114124882f0a3d09264dc89df0646112c07e87fb0a02278c3a483b1089a1b6412486430c6e1e14a8d83d8889b0ec43a480fd0ff64dfc4e083f1295911162108a3d01f911062a781110b6110ae0168019004200ac20544218caa2722205c56713a510165a48af1168e5c0c56243ef83161fec4f389db13c6275c4e289b50e920ec434585cd0f0a24a42f6409d81fa02745b443ad875a2a7c5388a98875b2504344868716910de61bc83ad13cd0f664ef80fd0ff612ec25b89d70cb21a1431786af0dd90eb607e871b13be1fec18b851d0c9e195c32189d713c6276c34286b30de626e44b3833d24d627141d884d2874f1a144eb4379862e26c44f380fd06f2278c1b4871b13bd0da6297898724aa26144b486e10e920ed407e87fb0a3e14741b486f30b821abc34289d70c6a2afc41b937f138a0e9c4e0437981fa1fec18b871713be147c28e8849105e18fc4e289eb06f2276a1d4c4bb096a1d1c3a887490c262d1a1d3c3ad08920fc466943798f22113c2404371836e54d207cc46301f108163af820486df19e4384436daed225c21b5c29d2e990d8e3ad836c86b712e45984357859257ba1a2c4b310950d0e1e18aac86831014205433f8a165d7a19dc03b09810cde21c8cce860f0c1cb66432f89e230ba18dc4632dcd0c4606e8f0081fb1ebc07e41a78352069a15dc50f30590a9e1559500851b04a4ba3422780d21a0a10ed7152591082e1548f8e840f1dec68441df8a2219b2099c6ff2b1504c64f380fd810a03f4098802d0032008401589e31026274a098c9c90a2e04c4042881113bd04c607e89f316ad03feac7898681fb04c413b80ff078a1dec07e809d097612dc0ef8a31094e0e3c1ca846308ba28fc56893b9159e2b8431787470ebe0fd458a86570265077e07f83c501fa0274013850107d2147432b863f0c964ee40d8828d0e8e1cac099846309922e5436c89970672031c4fc8ff903271bd45398a6704162982099cb5d14fa2d4c5a58acf0d0a0e9c10489208263021405b8a1b004e03f407f83c5010a027405b82a709920c5c06e84630ef6140427f84b9096e04c4aa481b10c7e1cac4d387f30b5e1b6408282fe826303fc1e28ff701fa021404e80b7054e118c2538019005604c4099842901dd04ce5618817159104c61b382ba81ff03fc0c98131032603fc0998abb0eaa02141978af715ca195c325863f14d22bc457983a7041208fc34285cd296a1b9c9cf4193810a03fc19b4185830e420a099c0ff27722bec0428813088a2bba098caef010a205c57b865115c903f60c580fd0262078c113802b00320794077413181fa027427f84b9096e04c41cb838f08c6118422e80f9090e2d0c5708a5d0b621d8c2a98acf16660fd4c17413183be03f41e284a5003200ac1038131085a31dc0c2413182da027407e81df0c8a087409893b9088504c65ed802b02660cfc2478aa3032604c2103c1df01fa0c445ed8085063614043548207091d0c6e548881715310c460ef80fd078a12942168c770855077e0ef851e854f2d7440b8b42840f4ee419f41df892a03f41e2802d003200ac3228345068e263cc0280fd0c8a12540168345068e263c0ec81df01fa0064015892303d1062e07f89c481fb03fc4e2808513c6204c04e802d0032008401589d3010a204c1038153036e13fc01581dd03ca05344d689eb134a03f409889c081fb03f423180851022277c1ac879307f6114c1ec818b11ce1614a979739299a1b3c4ed823d848226e2103c42103c626a2099c45d07721064252413188c649ca080c5a1035d03e628084ff073211741ad409d813a02143ed80f914f20d8c28b8d1281f320143ff8b60813b021404e80f90202089c09993b9040e2b343ad97e502622c4a103c08501f2040411381330ea61ffc04e97e5161e04c632b863f026104ce59087ff163904c6042813116922d6c5668a7b16a20e9c10486b1105a234c4a241318eea1ffc3c88ac9168a29dc5a68357074e08242e681312bd22cac291886711a224ec1b587b90bd904c629a82ba820304043ff8801166d04065ad880b167d03e63288b130c8a021440082070ca203e41138b0481f30214400809d078a1dd425c84b7161218e43298b0d14d608fc9dc8abd06ae0e9c1048101160e153caf48c0f01f227dc52383a908b6475a080c209074e08fc042880116121d443c885230202219445b855906d6098c4fb83e9062e30ea080c5cd0eea252c393889d06ae0d645548abd15aa0d0420c9220813b1f6c07f808515fe02743ff832f15ed03fe04280ff1006279a07fc08508e203fc2c380ff010a0c442388517141d03fe07f8a0101fe02145a4810116b6089c59087571626195c31f8a7b27722d441d6832b047e2b342e6820904c652d454388ae820303fc3288b1281ff021440d831b0266)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ca0dac7552c21064e00c846d05e9062e00c8b5f2bd60f7a0b0c15527125fa2098d0cd02aa424a07cd7a92065038e1c58d6c816f0e341cc84a4813b05b41df40858c060dba016c3d129110086178803b27c900664e480190a2e00b200cc021010a006404e89c513be02dc40f89e30eba34641c295e6816f00840428019138a277c40689ea804300b400c809d0a0212ec25c87fb107e20ec41480f9016e185436b8193076204c41af876902c2277c4f58abf089e008423e83e903161f243a2878f0f421f7c4e0899d07da49ac4da84d301c5062e1c68f112c2e09ecb37822b0cb5008647b92cb11f649ac07c844f03260ec405b809d005a20fc3fd87850e3a1d343ef86b10041058609880f9013a00b441f8019031504c6016809d105227ac0c980b70c2a03e4016809d105220fc3fd844f036a04c40b0879713be26f455f8224836b064c3fd81b5137a08144ce926b28b9081607c844f03260ec405b8615005a0274414883f0ff6277c55f89c10fbe517453a872312fa0ff44a189b50c36586c11e41b581f2113c0c987fb137a0ec41f58a74832700b404e883b13c502de016809d1076278c5de89db0efe02dc0c980f9005a027441487fb097612e44f589bd1362113ca2e961d130a0ff43b788b5136a0d843d0961b0e8a26e43b2820911d1064e016809d107e18ea0c5c405199604c205bc02d013a20a407c877f0ed212ec25c835f0e8a1e8405b878f0ff612dc0c5897d259627ac24587df182a26e20c5c09d0efe1da425d84b906be1d1407c83b10ff612d43c2874d242e2732071c0e313ad00b6016851e82c302744e089df2c360c8c4dc402d805a021404e8839085502de227844915c100b600c80b7138a00b44ea40b7813a1d7405b415d887249c205bc0b713a904c64da832913bd03f615b804881f300644e240b78032271404e8823101e277c23389ea805b20844f1402b8e2a1c2c3ea4027871a0e642514021896a12e43204019813a006425a84b91776273200cc0f9013a12ec01680190972008401580fd010a02dc3be879b08c604c44e9815d13be009c40e87450eba278a0aec09d0f361df425d84b9049a1d143ae8566826304c413b89de8263027405b94eb13a2118c07e879b0efa03e425d84b9004e1d143ae855713c5009e013809d070a037418b8327094a10bc4da40b781fa021404e89eb016e277c402961513c502de07e80b704ee275205bc085100e202c4f180b713bd03f604e802d003200840158843107a06d207cc09d005a0064010802b136203e418d89eb01fa277c0988843107a102a098c085100a278c32b89c881fb027418d89eb1082194c04289e31392201c28b89d481f326c404e80fd049a18f442086530dbe02144f1813101f23462098c9eb2b96201c948815d13a903f64d88501026203f436b4131947e05841e0809d0a02008441594c90956527c948813082c314041a3833d02631b6407ec643139103e604e87690eca1ca41a3863d049a00b400c831b106a209c35783e913f210bc5d98237091e2a545418a8115260eac1208363129224da04ec09d13ce1c5407e40e384560e9204ec37902c202740c5851f0b8212dc25c854b22865f048a2409d8a02064c04e84270d52106401584ff0852053c4fc816106f2038c4f383a9135243448068155212d038e24c8130813b064c1dc837901c658c44d0809c81c7064c1dc835f01c60de425d84b709460e5407c8a3f0eda1d8c75f416181c626c44f380fd0ff6064c071840507720de428080190042277c161832708be26d4658842728da1a941ec89d702c2457c3a889c107f61e4c4d49705198a26b404389a507663f2c3dd8f4b04b6328c4ca4161803238dc0b082da8327279c07e87fb0326278c4de858f0622038c4d889df064e26d420282c308be26f44f383790a0200841f4820507ea27048ea8cc9017628a4128830e86d307948ef43118326038c4d889e713be0da44f14249807650e2102c9e7137a10344d44193876e064c071802d003208d428086a506f20814188910a840b038c104419381c600b400c82350a021a940c983e906f210141e295e5013a212410282db014a5c141248209936226f410489d684931404352824906230f644f3424989fe16c4010802d003200ac89589eb13a6162c4d6420581c600b400c82350a021a941bc920b075a09220c9c0e306f2140418886a91c8208141d6851f0326442c202884902610c464f3850107de147432586a50a3e1dec0718379097612d425c80fd105e2124202831122660e9c3c38744874f0de428084ff00320e9c3d644059362277c19589c487df038c0168019046a0ede325851c8753277c34489b4874b12ec25a83a4874f108c05282d8849326d48af90172a46364210fc77b0efa213a071c9e701fa038c122842106f2008428f851d0b8e09242228657109e1df4236821f2f46266c514421f8842279c28e86430492193c32b83a7075208041f7821f080a1d4407e87fb076e2bcc57d8abb234e24a467243b78ea2326c1db8b4f1596100449043b78ea203f43fd87852e062614563893d234d0ea610083ad043e0edc3428404874f10844ef84210a3a195c4f180e3048a0de4222828b0746279c210851d01fa12d432b85010c9e1a941d48249109e11b428f85c10ff61e144c289690896485c3fc86af074e1baa225c0e3048a) (ReplayFast.packedGroup 6 0x20f628589168a7714ec4a680092e1120e600091f48fa312c43e8933a906f1f448d041e982be07a2264d455099105dea1e8176906b007407a48318236284a417c8991229105e1958416905b177cb69482bac9a4c5a2eecb2d0bb9102e2ec840a904f1394312937519cd1f4644587d08c83049c320482398023d02410c2e9053e0a9c505481f855229b23f8c87b146e2a8220ec41d0fe21e941d5481d82b64c8a40bc5df0f651f7e17487de8b2f24c42cb48158a8a38aa3efc66f0fbe60ea409c2b524fa54a235bc6b7139d1fb643e886126611f7ead386c08ec7337c3b146778cee18ba363c1150d8d1e1646187df19c21e123efcc3d063e30123e4cc2919060fd460b47bb8e3a38dc04b83aa8f5b0c246764221812a08e403382208f4f1e9c3ac8c81100e32123d3cc7318de2014636474fae5e1d3a31ec2b70c791e8604c8a328c6718cc87b46398c0618e21d3d4c3074d08de3c0823684d70e44135479d8be627d2207c681081d0fbe02688f8834f0fbc0d343818eee0e0238fc2b50e3d0b362db82cc84d70e6c13547838f06287a203c097080d100eab784028803269c200478f873a1e3a343c68722951e3e1cc830b06791e161908bf68e734ee44b7827f04611cb639687390fa51dc633a809308951dbe2c58e228edb0e242fc44018f3a10023b1cdab192d06160c2906f21c605e48504185830a41340be90428ec31cec90b95268eb715e46804755a4a2385cbee882119110c66677875517a20c646024759903a202c6444755864e0c745e14487987a121c64146db8db61d5440f880d19111d56640880919091d4e108827122c51d3e8ea96071c6d1d2667c8cf319ee0fc467a421184220894bef8c3e87f32f541fc8bd28e8f11bc0c5472780764aba37dcc4f189a1ff462843fd9c2e08421f9c3fd07e654f21fecc0d07fa307a36dcc3d187e2014621440184a20c2c36d4271af4e09c41f88401181911ae237846b0db50d2e8b1903702b242c21a0c7271b160d046f783f31bf10c0e37d830306951c9e2388deb1b15118e065804d306e03d21a5d48708c60d2a391c8810165002e14e800a8e3b1eac1f04717a3aa581c1f04709808e575a37ac46f29911bb602a96428dbf2b8c05d46d59142227c44891c119690e962ec84e0869f01042ec860e85ff056c8ab428788e65af20c8c2c909220d3a090c04d06ee05b40908e20824b010c093969d02be56bc0c8955481230a1c8f2809125da5c54092812d237e0bfc1d245d58baa176432d46cd8b76223a0c2c18303091aee02e86ba8227044c2a846cb8c061b1e167864100525882338c18f047909663388258889712dc22546bbaefa4e42359c03927f5154e2a989768d5b11e4199942503991aaebfe93668d2f1fb43f285c88d17033406585828d131e6c41487d28d0f26bc4ee832b1385183e04b80cb005d17e6c0e86d8881b0b44307431186221f4a0fec0970bf20eaa06dc1fd009a02541139759046a103406b80db09cd1a0e02680f32e6e139a336c01d0295197e3f385c10b61183e30791f68c730b3c8fb4051812e032c2e8805105820ddc31c97590bfa537a329c29f1f5919061bb816d1c4518f63dc90c68c730f7499493a2874f4e1429f853d27aa183c1d3463382b6458230dce09242917be0b68bd706ee049cb9f45ed8012116a229c57108a517ae0a9814c8b9705b44d145af8fda18622cfc55f1899162e00a953e897719e425d4587b07640d22b3d05b2ed23e8224cc49905a9154e54488888a9f11cc14e8a3a8a972cb41d54509a28e029c8844501896e1ab227fc17907a2055c7c644f787a2543a273d7452905134e98d918c84e7416c835827320d913260679300897715ec1d544b9a2e2449c1399160891b5654a79857d0346505a117c01f00c2123411744b78af619f41d544b5859e2fe222bc4571305129e44888bb1f19122e226914b08ee44ca243c8031909115e14d82e708ae220a241c53d07ba4bda240c16508ff032c23ed455076111ee8d082f12921119e239972288b70ba4a3144538ce6237a227d47d22d91116222918e889b11ccc0b444ba58e47e41d5444582ea05e4a5590ae88570edc2c142298b3a16a442a4019803208a2214c01910d9109e00c869688470064363442180324d7220cc019133d0bd600c82f48227006408944078032101a081c0190205103600c896a82f700640bd440b80323fc2202c01927f10fee00c97d6845b006411643ef80325aea1f6c0192c5d0f6600c8938876f0064a7243b38032539a1d8c01928550eb600c91f0842f006410b43ab80321422069c01901a5088600c8220805f006401743a994b64fa21d3c2cf177e1aaa1d2d2eb260900961cd80252a190df61679574854f21dc45d89fe851f0a9c9a0426d84f25da4162870d0c06528c1a6826d23a5061e05f806708de06ba005c2e7001505062b9936a80170f442b9818727c6220c44888bb0282002c147437988d64aac18943638f560f921a3c2851b710cf63bf929686473fa406390e0863750c4515404985420122188c72f0b050b0eae79082854f048c012427785d2097414d8a8e84831b5454b423d82be58d211bc76b211d08ae26e95a524ce0cbc31b8e3909cd06ce0ab82a6821f006406580472e320534a2a81b317d2041408793e106fa03b2112c8031012321a104c6670dca3122102cbe924be)) (q (ReplayFast.packedGroup 6 0x10c27a82810cba198c1369009061e106404295710f161e1c81881830b7613f44428887121e28dc98d902711d62e5c26e86290c2220ec08a8109074214b41be894b03911066357826d2012180c385828109ea198c0db9037277211e437392c112e5018602a87232c3101762838fd7002e40cc030900905e2182480e84191ede017481884fd111222144b0890f304a4c6c30a95a5204d106602a88f080bb182480e86e505e2199c28a805d204e569430a86be80bb12c437282f10cce01748d088372b5622142b687db121e2634a9c85c10a8640dcbf985b480c3141c73e8fd71d02005c0db86af0c1209ec38c901d0aa63dbc02191d12b2613d48f1896b204e5aa4290801b00c601848188545279e1724911821d0306351c1a8878b0831154e28a855292d71c6413d804323a2564c27a91e32d52148403185c1043a49bc3c496848a0f3f5c00b898f2012141c7eb90091ff22e94b5a8f6e8a0f3fe4819808114be3dbc4b59031030613f40e18507110525ae7fc9033010225ac4cbca53203925ae178885d206e25acb56498f9fae005c4c785152ca240747568f6f0aa701542a9498f9ff2263c7eb49959a1a40c24c7d0330a2a5a1c7b78055130f0bdc8f98d8c8413082480d498581ba39d2478d6732675230e5c08b830d622e22081c103025d1f46702834122c51e560c181791fbd154e9869618894f055c2534209a8de407a00bc0170412413c0018795209e433417885150d5e029cae690f5061e0a8486c86670dca1f447c980552676220c9a28553037e0fc434747d1a1b213d46ef8715005648646f04795800643343ca90e1217a2e947c98a532d6a43d23cac003219a13bc9f7860921ea42f452f8f93009613bc50c8c272d1e023a104c16b002d044e5d28fb8819f3f247d08fc31f7203147e540178d5e3f5c7f48017099a13a4b498f6f2882402417880cf20661c2c28c85c30b8e40c481b86e71185033e99d888912c2220c4818e7b1cfe297c1048ca71ff2182480e80370fa229fc2608795097e17842f293350c39005e7f48fd7204e033c4789009002e3dbc99d8ba5110622144c78ff91176281c8188609294e40747ee80372a5629fc08a8257195e0dac80a40178e16409cc0384f50082049c52685ab206e005c00d90310dce044c70748f1a04e5e5cb588f6f2062594c488893111e240dc3ec94130ada15cc0ba93331fb923c62e391fe819f409c28a8fe92066033c80488f11ede297c99d8ff9110622143048903140e243c558901c91e340cc47886e50cce3fa4c038127206e5aa47fc8081132a40c4b7e898491e313d42778f6f203a261c99d40cfa066409c38c80cf09de013cbc488f1098a40dc818963f0dc6383a067d7971ede1c648198667096639f4740901d006e265c13d804d2d2240c4b29883d121a15b42b989031fba12fc04b815f019651542648535019e03d4077838918ea0bd41a84997a06640747fc80c52d2240c24cac2f10dc6199c97a80c512b2141e80e81bf0a0d264e1748dd481fb03f499649879106221401b89868d7f1afc4ac89631176222c2f691f4930f240c503890f130d263ebbe91a0931b1b9433382f100ba4684ad588850fb6243ca9d85ac931715cc25986671079261e97184be84575fec1154985a03a5fec7f444b58c0612d249ac66f221226ac49b9529126a0b8435a94a5261125deaf18e7892e712a46ec497183fe00ba47dc29910b1134e26991808c2744cc47d914a852f1ca439a8613052d0bae17591dc92d7523c4634969872e58024a5c15328aa4ad24a4c84306a514ee173853b23b122661e88898928f15f41d548138bea56f2005d06d22da4544005909e8f8b18949a68e250a991b0e89a8fb48d8311cc409428d81760044146466bb0763e8218ec31d064e1f1498545cd8d8619ac46f86c10d7e1e542e6937c8d871dd43bb86c28e03068c4c843db8e024c7211ec3db0479129e1e8829582f2129c441949b0012001c9b18294928b488c2104941a2660ab40ad90d0927b516c36f493b8602536a49cca6f1141064e3be81928e1b0f4485644218e1a59e21d2c06b13221b7c08883a5084124de15281f526f254a2494c04d0c1d151e2b9936881675bfc05944cb896e151c265492382ca428a490ca25139d1eeeb2985451a0d1ea615e82bf221d184614b92fd0cb91776501921a8997132c308853f0bba4ca2270d50909c1118e3d4846287c30f843d487ba918b03bcbcd983d12e511f62be847c8a8f14f42a347ab9e364cca33dc11507dd139625987aa846f139446285f50cf6024c6738827096e08da240c57d09011eae334883c87b70f6c98a44ed807260449d244638f560eaa221c377059e4e8c0b384632aaa1e7c78d83db0f9a110a0e1d4430386519a231c37708c50d3e27695a300ca0d3a23dc6e508f5245e22e84612c91034e02f809528d22cf4914830d16b249ec12580d291ff222c91c42e580860b9404348fb8f72451a06ac0d50b1523e6912906a91ef0a8489b8c5e91d34f8429480ee91cf2884208932a91af1f743ef48d3af4a44ca468c7c70d51230e3ee8af8916f15149ad48418086210244ec3cf260520e617885150cde0a7c153898b110620e2440d15102b2427a436c0372805219627288270cf51fb615e87ed2989212eaf18f20909316ec36ac5130ae6055c36a484185022e5a36ac6d52db1) (q (ReplayFast.packedGroup 6 0xa3c00080ab023b5f1402e40af97fe2fdc2e084a880430084000828f0dca199c17884bd00c2005428a86af0156070cace93ed0532054c0b28171061e04745fd85370a7206d484d8f151e2e05e4a47853b052a02bc1eb894d0bc211e4b7241b585e202ac239847b010a60e4851411d82e2059490b922b1ae203ac1f28b7118122fcc5fa811d07ea1e4c0da909b08f255da0e1c6e505e20c740e194671f422224ae688cd0d850c760ba817903063e14a558fc88043000414786e50cce0bc428a80ab00ba00ec6158b9b05721f04360895500420c7443e85e51356329c466861d0f225ab44bd428f802a451c1478667002a145418a959d27da0a640b281712266129c849420d912a083218ac01500c23ea2147c0ab00ba000400a89ac84f35ff424040b3819611f2000c0b300020184b2a96b51f7102ce055831500b9000613c916f04f2000405980611f724fb40b8983922a211ec8b242798c120a3c000c0b304f245bc055800100b90c764ac896312c221dc46794f72926027a18ac83901650b96241862284f3182405586af002a0bc4111c30f091e1622059c0150166088cb2a913a844702cc00a913b002a01847d4959d24ce0cbc278922b011e088c2ee40b3802a02ccb28913a84df51bc8a140b38156017400a8001228d01860308015001602cc86640618aa60182059c51501560bc44b5801680c3018405580b3002d018608d82e504de0c7413c831505a2018218ac31d02361064172911684f30c7499d8889119a09bc172827905e2573418a431d85ca005489d426f816609ba030d7fd0e124544030909e862b45bcbfb915085cb0b9475d80312c9d0b963048278858b0594065814d0e3a5b0213cc11b04f24cec20c8883110a22ec50393f3000a116c8924279802a015413c428f802a177213cd1470cba4422059c0150016145413c828f12e64322031c7152e2d009638a85c9188e16ec2de9190802b02ac03180b3004a00540638fb8802b182400a402580c609e4012401580c6009400a8279823614544c74233a82a55fa089c4830f5102ce03980150c1202cc03180ab0d5e044c063916e8227169c1628713022502ce03180018a2a0bdc77082ad000a0004059401580c6009413c8fa100722bd49e482a50c0e3b840ba8179030621841198fcb1f0a3f2443e964f0afa028400a85ea84f3018c05582792c760b94756860722dd0b963f6806284f358ec0639116846713b47ce422f85922342012c0630132002c05588f1063a013401280c704f608bc87282c50c065a5c9b6823321aa19940f982a9261e0bdc9aa422f80c61844012c31d00c6026405588f100161abc11782c50e26031c012422f80c60c7400596871f225f6c7ca4113809a09e40894025862e1ae47628f9104f20d341a9896908be08bc18a802505c90c76031828f813202ac4c6426f81560172101cb8316f2145c5bf411386a60d3422f8203062a0e74147950c8163609c8b140638156000c02e400b81621a040db85150156005c04c81130402002c056806304de0c7417b97a5149644cc08a86ca84df018c49a800b036e02ac00b97c51f51018e0db80ab002e031c005c1b70156005c04c8113131a02c4357800b00c62e741378fb9278222144879653024b392c8b24063836e02ac00b8099131a17348b6400b836e02ac00b80990226263405885cd00c6049c005864106ee17bc0b680cd01e218342a0400b815644ec092800a936313d4a63421d8156031a058c0b1036e02ac10e80172f8a1b1e05580c7228d087605880ab036e5f6c00b40b182d602c2031c6af04f24744021980709ea478cac9871915da018c937821c8b9b05ac363431d807612c417885152676125c18e88831112240c4b084c10b9a4c7a4d5c6672d551b1e055805d107226c4b5889ab036e02ac478805d126a14543018fa905ee5e9452586c7226526c6055805d1356031c4d6d7db228d26ae0db80ab131a02c4b58913a816324d40db80ab11e22634058805c934309bc24b40b184023ee48b78f231e4e02c249ac1b7015605ac4d044438a2224d21d2c09507490e9e1d3844281a7540c069483d896620f2087c165021d0486090958c87ff0ffc66b481f82b2207a3b8c6f90ee126a618b8ff291ef0c5c47b49a58a06606a135c38904d509663348258821f025c087479d8f3a47b206dc73501b508be008822e8993057c26449a191e2267e14095b0933b0edc3e7498f85ee292a058c0330161263630488f083db057c0f648f18226017427690bc8227044c41c805c822723c44c7811300ba44248a2898d22764424c03914b133a450c725899e933b13d40629589228d044e4c7899d13420174be28113222d267647889a1133a01724d0c5c31a2d267e01d9109228e0af4b6e498f80ba20e4478805d131e26764c69108931f499c9f398070bbe452c3fad109228e199c15e86e30fe926369c78fa8930f171c5a0497385e225ae14f849691e30174b1d88f09297171c99b48f1818e445cbcb938f1f7120de38d96908e47459445691808d7f1c64b48465d8a2a261a308c0331dc1173629b85390b99141e0198a8489fb11cc157832c883300d402a825d27750df601a93f284db05e45d8408587d206dc0bc8bad18d62fda030c47302f2055c8f3946680bb005c0db86af1d023f5c73e85150a0e017417b86090c061c2c80e80611ede) (ReplayFast.packedGroup 6 0x17415b915f001614ec14a8fd11f7a573c2dd81830daa141a14ac05d22be002c9f68165052a13ac27f845f231914ee15b853a894f457c253829f132914ee02e915f001623dc253d18d206645bc2dd8183050e496ca9442b780ba002c15b981f2b9e0a8433482e70a1214ec8ae8fc51f0e143c253453b8306144c05a8883112214ecb95946f1f0514eea378fb28a13573cc0685b71f923ed44478f8488bf05e442442b78016017428482b708be14ae7b78b1f1f850ade15682b71ed5117e0058509009a017418b80ab05ce0b6c5ec89b311ce4a541858bab2a8e117c5b781bb17b9149e54e917e8a13002ca6b8995163e17c4289917e890745bc436918c87af144c2b98b2329090176ae8805c85ef13ac0378c0109ba032c0b3835d29f60f5c24183a1034a2e7a02ed66100b90a5628d82f70a390176005981f00ba0a547e590330c4604ca14ac2950a1230ac01d8879140e55747c293fb0dfe145691b8fc28a133dbc7ee955d02f221a48e08afc80bb61042848fcb22de460401b805d00c9142628482f120391426284885f057220c495997851f410a5680e82951f7114267b780372aba47ec4358ff912064d649d14185815606b40c28b8b041205547c0909d1b1e4282283d0b310da3e2227fd0b328de429a276d3d12145132e8cf946f214512e6a37916489070104ad284dd0efe18b42a4854d074215fca2a447dafd22214443890f146e5b6444981c688f722940e3445799b631ac661441996ee30d42ac8c3287cb2ee45d4832b175d0f5e02081232dea4f84293437d85ce2e421a6c0f52f36585a18ec2db11ee2f7218ac5bd25310bc658f91648557592c2718314852b0ae44184237920224248e0887f1856260c81441b3a8de40b2030c79500c1038627480e118350186030811b006e21b4542850f205103862748a62802b151400a40619ee23db47b4857328e1002e00080e122920384030800b201206ccc0f8fa88367451c02a961910da21ac8a288911176240c90191092b9a101c89981b32125038603084bd001600040708237232640d44af82c7097108dec0f80e18006000481990351ede0154b0c803710da21ac81888911176240c90184c11ff2177c13d938d1dda409c80a82ab09fe01747ee4061800201848a4981f00c2002c804913b000245247838fa901c24514b388885121e594c11b914281c3018489d80012292038478380ab096e0a52162c4f10a3a0bdcc0542958dfe1e3c04242178fce170414a406180c2002c10b42bba80e51d210bc003000258ecc0f902280c3002c030800320390186001800b00c23dbc10b90312ce2221448796532fea409a10bc00b00c23a0438385d12fea021410b9026852b0aec3db8503122a23fc2d84085809e13bc04242178cfa16ba030c001000640d202ec57d0a1e046c96f8a8510d205d44859755162e5922005c00b228e02ac063800b00020a5410b8179001601740308fcb2302143cbca42178016000410b8295b03e58ec8bc42178016085c304916e842f002c02e806100ca4604856850f0132025c2be8217023600cc9f9850710d605d443b975501f255fc8af42179f7a397c730808d89de013c25b8085943260c42624065a30251bc8c6406180165fd48b7405d8002464a005c00b00ca01740da84f50dfe01841408085055a54a496988750bbe182a042c1b529ae450a032c00b007601740308fa900aa046cb0c886b0266284c481815311f62502030c85f2211017610e800b810a0174030800b026a3ee2005c00b1f010186030805d052a0b14b1e80e1065e499c2e882f10bfa01947859143265251bc25b914480cb0cbc29e84f124ce011426e80651802132c8d28411042e0232178d63d29ae44243599142858b58f4849429580c20a540aa82f105890c5628d82f78e061722178c17902aa04d415692a32fea3f0a162c1331f510a56030805d301e424a106c00122e106d60009148826b0554099c0330269044e92e809e80bb0174042d81f00c300048b880012c76452202ec05d00c2598489d40618002452402ec05d0c12002c7dc405d80ba01840428fb900aa00cc93b80991241021604b804f0ba213bc50c84c50c0a14f40428e5d0a56152a042c53d0c0a00cc04294c5139e3bc4089408580aa21d443c91c1140e4ffc96f917f1e760eb2030c707013213a431288d500a65fd49ed8fb9222e273c0fa887526f6470417093ff0dba04cc8b6405d8002017443c8a07224e0df47e6405da98a449a00ac4d11222249c2b5400b82366022000c0010156005c41c800b0002005486640218e1e28f2000c0210d02018400a800b0d5e02ac02e80472ffa000418781b505e208340bc8bad035a31ac0428bf70b6e1134147c70f0a3d09e61b58fb4841b1abc055830f05e23e1484d84730cde029c5fb908b0952115c38792b9214506d628a91332126482c284866f05ee0f440bc8157053207d49a89357041a22fa000c02100ba000425e800b023b02ac057c70902ca5ff49f6827901960594023810f11d2551cb5982c480bb0004055811d0042000400a80ab062a017405781b50a2a424c17b8179254e553a0dacf071e160e9c3039108815f02ac02e8001002a234a042c0af17fe17042454021836a008414782f100c2005400586af01563f2c9f6816502e242b48af8473010a0de4136c4f504d9070e0b293ec836b)))) (q (q (ReplayFast.packedGroup 6 0x463ca379182815f010404b80011d123a1c06f901909ba5694016c3a70815009600580ab005a0fa401280af0096103404fc675012e0eac2c084050df2032c0b28717013d02be012805d823a002a012c025005a002c33a8097075615b437c92c7080a4f9c02e8f4320623f240fe803323ee0a64119405d801601748e44025805a002c33a8097075615b42028025015e3f24818916d02b60d22057c5bb030602bc43a80b302b65024a788fb881673dbc436901c804b002c2028675012e0eac2b6857f005a1be4012903122da056ca7888750166451415a94d70a4d02ce37c86752d4a4f348bf4025801616ec0c1802502b602bc43a889f29e202cc592913a81675a9425c40af8a261be48e0891f016a165417087db290d00961f4800b0df20094b5284dd09d623ac804854d19a211cc0718d44805b002c33a80970756160420286f90156032c01697fd015e011c0b28717081a027eb60846b040900b600596510059017627180b3004900b60058675012e0eac202805d02c23f248ae903122da027c0164161801619d404b83ab00ba15fc2c086f9258e1014055816102ce0d74bf685c90f964a3ca8e405d80161014055819f22ba40c48b6805d05ee00ec8a293ab22fd067e0cf81ab29ae0a520d5c5130306002c33a8097075615b420280ab05ee2654173829f016a220c4438877126254a4b4a9164833f002c0cf91332d4a0a520cfc00b080a02ac02e82f704dd05867da886d22a102cea388fc3023600cc20f409f8dee1f2c14c88172a39017633a8357005b1724bf64025a06251c4813400b801600b4012809f016606cc02e81610b0a11cc0008fcd215e464c222811b02ae24e40e3416188e6058202ec00b005a009404f80b303664fb4c1c815300ba16142398001215e111423e918280bb027c9f68153005a60e40058025016606cc000805d01c22c9444f91c128ea460a059c09f004a0594059819f001606ac239802d02c300047e68161231d06ae012802d0365067e0e1809f805a002c04f81aa82c3046c2dd81832ce250140e7409f801600040168025033e069414f916108e605cc95a83170156027c43d8a37215e05840bc8457038e0b7c08a8840834b000481a419f804a00b40058001050e40d43199193000240d414f857d013e21f443d8861146e06cc23982ab02ea06940cf81cd254616dc8c189991ea20a22155c89d2c910a1e012802d0016000481a829f0c6606cc00080e1013e21ec51b826d863a2c920d9c00122c10096ae8802d001600940d5c001036500960d58025005a002c000804104da058681a8287215e05848c1426d89d64d92111d287206906ae016800b000206ac0d9d0351f9a0a1c41841ab804a00b400081ab04da42ba0d5c22302460aac0a98115004a00b40058317000202ac1bc81ab08c206cc2de919709ea018a0d9c17505760b9c5ff8bf708f206ca155c025005a000415590af0d3e40d2155c025005a002c18b800101560de481a90af02aa0df2111c001005a009402e80ab035a002c18b80ab061e0b9c5d6402582ce48a401296c7005a0aac005402582ce0f740658097005a002c0558025077211545cf819f195604bc3de8373044601344a3867f0bb6174c11a4223862e0b64247822317ba0c7c5e043b9815600b40058317004a551cc1e83132d660b9c0008bad063b060c8c7402587ba025c016831d24ce0094a2b8946804b0c7427880250a390c761ee8097005a002c18e879f077219fc4a343b9800238e426e80df231e0a1c8b887e323050c76016800b27460aae18b80ab05ce088a143d193057240d20d9c5c10b4213748c540e18b76463a06fc001036640ea02ec179030642d2016c00b062e02ac02e802d01be0adc18b84a90b821f9c4a78703004e245c52b84a307120ee41e2884d01c212dc6b840e1862e417c34189a905be1d8a06fc00b00ba0a1c01681eb01c2120404984b70faa113408d807324522ddc06f9547249209c48af91630b7a1ba494c4287805a0174005831701560a1c24082ab056f12a40718c6b0e061f9c2e095130b6616c42968d4326710aae143981f005a017400582ab089a1bfc61e8fcf0dd23f2a155c0930e0617042804287805a0174005831701c207ac25440e1805a017400581eb089a0c5c18e40cf82e64ad45c9402dacc200b2032c6ff1432545c97b402d80160174067915d050e019424180e12b9e00b2070c065019e002c02e915d08e6046c03980e1301a054c2db81d11146281caae916c805b00b4aae82ab10d205e48e090a50a1e25e2016d0a1005a459a155c11b2aba00dc435886f150a240c51b850f097e5c3485240cf80ca046c039805d001616ec0c1886d2ce25024442888702a6243c51b9653039e11cc15580cf22ad0aae070914e850f002c02e828722ba0c5c6338065106240c2143c0650016046c02e85bb030621b4b388883110a221c43b890f146e594c0e7847322be4c5c80882ab2025033e413957280cb5984032981f019e0a1cc0f805d0a12002a143c06500ba002c18b89a905be0a1c15b8f711fa23eec42f8fa2856f0c5c0558183175648fc5ee84731f690a1e14394d700ba129c0054287801601744d494d7050e4574818815b224645b42f38248850f16ec0c18995050e0a56a379156850f056c04f925b050d019614a82b700ca3f44155946f1f8d0196a6b8064852b) (q (ReplayFast.packedGroup 6 0x242448a825b263e0cec8c085390a1e4e7cabe406d826a031403680df00de002c01b82b92af24acc3d98a1310fa21d443c85370a7215642f0811f023221844858a072a7246ec12d8f39294e428c1ea930282ff060c435957b224901be9cb89090676177c037968081bf01b40558135018a031c8a381850156031c17c800b0b8600dc4848915263e450c37f850f15b221a4b3f406d826a031403680df033e0a7c0bf419f806e217c15c95792566284c43a8559121654e488f80372af20ae49598a130ab221d448595392382045429a800b22fe0134a9b930709d9037e05580c7228e0be448a91432ca64512036c135018a037c036418390ee02044e740df81be4eb4376918c81bf00dc15c95790f6621e42ef8a07237601be12b938c80db02ac09a80c5018e01cc03780ab018e1b1c35c82f912120cec8a28f0b0bbe1bfc27495f90c4a144c9c682ad0f8a01b432c849704fe1cbc11c82e12ee606c2062c135308203140c180df206647ec7fc40dfa066002c2e18037204e037c37f8ad910d224048dd9327097e130412b8115206e14d42b285630bbe1ba40cf4183826a0314c2081ab23f6060c7fc41aba05640e4b29891511161bb20c1c0c5308204d401b800b2062409c67486bb009a04547ee81832f19067ebc98e2e8307240411b91c10dd90316804800b02ae610409a903303063fe481380c52061060e80486ff001609ec97697770016409c8188669107a15b42b98fdd02be032c1d8406f89d201bc0cf87c4826b607c7e581ab030604d4c0f800b115a217c7cf93d11f3106aec0f8fcb030604d4c0f800b115a13a4037819f030a1f120cfc72f269d01be274806f0c4a1bfc9c691e10cb1060ec0f8f6e82af1c1cb4840918e0e024209ac1351f9604d40c18156830b002c2e1980c8307060cc20852a8307002c4568fa882ff54a443a890b09a505e637f85aa82c35a4c00541579ede04d64cf800a812313d40484025806e05b41bb89a30ede14d408a92fe8017002c000802521ed0476ad08e1a81bf1c0c10b4025acc20092038cda11922157c6d240498dfe189427484db0dae38942d2402580164384012804900e2607c00590cd1f2656148e390bc80e3024c33a83ab0df20c5cb2d91ff05961ae48fb862b0bfe17cc32786350ee20d4c42189a4809301c4012981f0962002c8668f9321ea01248e386690dfe42f4ae690d901be101c841874f07a207ac87c87d524321ba46ff40dfa19a0b9c87995cf07ae420a038c003004b002c8708025001601c4c2090cd27a243aa038c00b1fd1018610d8fe8804b002c05583228017002cb288061004a002c000807101be0474bfe800322e200048a4817900023f348b0811b2aba055c239847a823b0094030807101be000408e8061004a00041118071034a0d247e6411da04604d47df4071ad6a002a030c00b2fda002cb28806100161704c0f86f90cea0094055811d00e2024c02397fd00060eac25b835b07f6387c15b848b0b32521c12880b30d4a0c2c9b39547083102ce33a86f9258e4a3a038c00b0cea1be403080ab004a607c05991f70d4a0384038859b0dae09442cc857b0a0a472431f861f02c101c633a8071075502ce00580610df219d4059859b0dae03fe31a91c88167002c05986a30cea0eac37c86810002472432786350c9626bc36b89d913ba278495289b3064e0ed446c8777047e1bbc0bf89bf2b1e25b2059c00b0cea0eac00580b30df219d48e4864f0c6a26bc36b89d913ba278495289e5076a23643bb823f02fe14bc07f89be823b018400586f90cea04742cd86250dad05860b080610b8200940c141618f9a0b240b04183a6ce05cc95a8b98823b002ca05801b2bf101c62e086750df24b1c038921726ce0b2421781332501038608e817280e3004cbcf802324fe03d44629547095e4a02030c00b2fda002c030981f01560384ac285c90cea024c1d58003008e1be48e481830c6a189c2ec86a506de20a43459487005e0c2c1cb807083071b5c36c85f90d2e093c125868b005d0386005867500c2024c1d584e90f8a14b49a640618016594400597ed0b92002cbf69841015600940d6981f00c2060c0b9869f01c1060e005981f0156060c8e48025308201840d686f90cea1bdc3e582990d4a193c31a86d70db203843f2922f05c205e40aa8ca9026a0f947d54183801619d4012835702e6060a030c0610411060ec20981f004a02ac0c280c700c1058637c867507f6112cbe1948682671be433a859d0b460eac26f9486823b1be433a91f708721a92070d09f099642aa06fc001215d02ce37c86750d4a192c8e440af8eda06c202ec42b075500b637c86750c9e18d418195f2804b002cb28805d004a59440054025804a000401691710002069401d8fcd2aba20c4435813305320a9448181530c662164893402d804a002c000802d015e45c4059800b0afa0fa423f815329e221ec51b8025000202ac06f80c70169037e2be83e908fe054cb529149069e26c44208473163502ce01281a4815f00040d29171012e251c3328f511eaa45841d38455224e0f3c15281f5239e54a2016c0250016000401681a522e2056c00080e1016653c443d8a3704da4522016c025001600040579171001600940598001015645840b3835d005a02d68a493d1230500b60208097099a137427595a5104600b2059c0012d4a) (ReplayFast.packedGroup 6 0xccc4648877117660ec7d080a71ede54a40b0c6091f7105260b08fb502de0b3c087814882df05847da810f0cde0ba47d081492b120b4c2778f6f126e3ee20b0c47508e63f3c6828f9282931c2c5f5410f821e5ad414f82992b3a0522087c2992b3e0a7c7b740a3808e059408780a2826b26741db9110823f1cec2bd8119088216b208cc57b0f460eaa07fc73f0cfe0d6a077c6e704ed02d633386e325e902be0c78f4712b6057c24a823d03cd02ae2b9882f2ca5027e2b9883c811f0ad4abf4071823601fa036c37700ab0ba437287c3119a21848ed833123d2177c61140498df245ba016c75b23ed0096bfe80470e120b4404f40238df247dc93494ca803723b451d40139dee3becb34400b8b3e3112000c0012ca2006a000c025004600b40058055002600048a493af224d002e009800122e200b401280230066004c0058001009a45247a982e7053e4e9c24b937b0f664acc509887d09f207dc0fc87570a6a14dc08a811f02322184913930707aa42ba016c013000245c410e8023801605ac0114025802600047e696b50037009400980012326008c016800b0092170c00d84ef0a321b84b2080130002452498b887d0f86013cb778a18805b006c277800b0092170cb208609004600b400980011f4a3ebc15e94c510fa21840fa94608093006c3048023002600040388055011e02ac0278a190c0a17d4024931710ea4704485806d02ea02bc009800b000254dcb2990a91e7e3d043d540afa75e44b2055c4ef00260004600804f2ae6286429f85f500924c5c43a91c1231e004c00580012a6e591c0ba8f510f5642ba047d63b003501c6016800100263f32036c0130002591ca3a9188805b006c93384f100160cbc0168127011e1934304822b2ff658fc16c889700e100b600584f30037006c012c16b0015006e011806d0002004c00d917100260004012802d23250096000801323261ebc05580010026002c063803b10be452461582b910fa21e495992d311e6281c7e691270a6a177c27493272376013408a856304ae4c1c01295410faa4584ab5802b06ce171c20b8e1280db01b400980012326008c0b0802c8037006c036c0130419006e00980012326008c00d802d801600ec009800100da30ac15c885f10ea21e495991271216281c8c1899f0a1e59fc7e6401b803600b4011800b115a00ec00980012d2613a442f914918560ae496988792566177c50385351f9a449c38a91bb264e095c08a85630aca3854aa0406d801622b4024c013036900b628f801b8026000400d802322e202ac0638013000202d2011c0130349006e00585c30002004c055800b246e145c2e3801b02c240d4011914122de45dc7df82b90a262682011c00100263d3c8c98fcd22923d4c8c791970572144c3d98a13189e1adc95984970bca178408f81190f62062429b82ea8037004c00080ab206a031c8b8401380da004c27791c88027002c0b5806d0df219d400580ab0026008c3ae801b23fe072c31f816f015d008e009806d0df219d400586a50036192c0e5401b8b8606b48e4401380da1be4005969100da5fb407f806d0016171c01680490046004c0b6981503c203cc4b2879b03c6006cafc86f90cea0612016c06d239203fc00585c7009200b48fb86030c6a060c09a402d80da012400585c701fe472401680132f9e006cafc981f0df219d496380ab01de485c9b3840107d2060c21a86270c86285c98a8447137627744f089af2c3a270a077c299012e004c011800b01ea03bc3b48c75086a04549e786891446070c50987a0805b1be433a936d026a0b24117802d23ed04d60098023302a0d3207fc06d0df219d4352800b0b8e16dc024801b2bf2025c0098023239218d462b927507be485c07f81e305e604d207fc6f90cea1a948e4863518ae180ca6580f52f3603bc63a8e3f059206aa024c06d2fda01b407f83b70cea0eac00585c7009205060af816d06210126005806d01fe171c33a83ab03661be44d286272392190c31a91f703fa0edc345804924ae5edc07a4049801601b407f85c70cea0eac0d986f9134a189c8e486430c6a47dc0fe861f076e1a2c2db8049258e1f34217843501e2076c0bf819f028107f61db86f90cea4b1c18b82c925da1ae49279257262a01740af80f081ff01b433a83ab0df2002ca6586a50c0603fc8ff81cb0c6a1b644d2849910a103fe03686f90cea1a941d5800b0b8e03fc4d24141a28645140a0909283871b6c81b41b38ece14a20d6c6f90cea18fc3258c5724ea271c35241ab8c6a193c4d29275075653241798686833f06141208784830b186436d918483071be433a86d724ea0dfa0bfcf1b06c2052a0b7c8250c7e315a0abd3b902dd01b6005816b00d904d68c890b10282461206fc3d121250316b97836307550246397977080db5984036406f8cd20ab44aa406d801601b403780910b86037c06281351f7a00cc89f980d275645a209ac0910016170c036806f018a603409a40df801605e404840c58016055c048c06f00da6104048981f018a037c8ba40c5a2de0314289817e826b0bc489d409180da45bc00583170d720244c20806f00da45b4289813502ff4c6c486891510ee21cc4458fb91e463c9c51789ce826b1c8c00540dfa27a2c7c8b340c58a2617c489c406fa03a01b609a8055018a037c037806d02fe000410093972d02))) (q (ReplayFast.packedGroup 6 0x573425f828704de512423342f7800a026400b811b04f206dc35784e92b9a09bc2398b79307a551c1898a571325012e17b8003000a070c13c803500962864372825d0bbe598a17bc00314a609e2178c07300090baec118bca85cf016c01b84731ace01e216fc50b00290b1e37c94b885830a8cafa42bb873a4ac202ac2a100a90aae2de86e90d59000600088f8852b00045aa4289800241e2143c001208909e6000906284eb00047eb427380023a7a137c00120d509b60008f7884cf000483a42658002414a128c0011ef5093e0008f768483000482b423d8002415211bc0011ee908ce0009048845f00047b3422b800241f2112c00120f5088e0009068843b000483342178002412a106c001209d08260009064840b00047be41fd800241da0fbc001208d07ce00090588397000482d41c3800241b20dac00120b906ae0008ea0833f000474d419180023a720c4ca27284a207a0c2c5110dce235a0c1c37b0b15053e0a78c951b6a15946d4414f829e324c2af8dac829f15642ab8c98826f04dc6298c650aca2df209bc0d118b6157c5bd40d18ab2155c5c240b58aae37da01cc01d002203b2018c0bd060a1c14a5780bf06a20a14a1840058062001401c84f50002418c78585a72ed500e600080052ed258ec83680392fce3f5a01cc0012ed2257ca8182c704e641e2002c0311f5251640028fcb00623ea4006d63b030900160188fa9030600340008fc91ef600c47d480051f861434259817701a23e8401c80b5003a014c9e5890d0cde0a9443b88bb11be4ed4050856d0ae60f3c0a9814f1f0902d60008f7b00623ea4b1d8fb9000a3f0c2a287130d021434259826b1cb2397472b8e5b242a02ec170817527e219bc15293190ade15cc2b893510bd2178c7c288bd117e246c48c92d7121e24c44b388b507460a1426794130de6099c6c0400d8b8602d402980010cde00c47d48f7b0e2600141358e591cba0344b1d8fa11f7200e40fa82a5026e4d4443182e1079e02fca7994311f0a06440064137800200147e18f7b117a2184487887d2abe02842a1848d1f6d02d600080311f523deca3b8713000a396472e97d928f23c147c280d12c76468c7d08fb9125e00361058fb4800b00147258fca800b00047bd80311f5219bca6882e103123f2428880b512b2258443b88bb2dbe159c4af8f6f055a0a441498005001a0f3c97488dd02a604dc2b6942f1f0906260008f7b00623ea4bf884e3030b3ee410d818380063dba05ac0011ef600c47d494d105c202d47e7871b2c963ee410d96e31ede257c2b3416f8e36592c03597d9132209ac274954d02221534390922323461cbc39d878b06a6213c4ba82c10fad058649689592826527405a41498a8a16449e5413f8a2e3842087c1490a3d036e4f8805f27da00fc0e9836d010d00c606d8161021e04fcbb38030827f13d417486af062e58e2018c0010dca1a0418b86af006205bc18782752b3a4fb4174904f05ae10b46028bf70e2a11e483e403180be1b943338681062e1abc59e84f506da0114ba982e101162ce401882d917d61c540c18ff9223e44a403782a710421434401813e8307265cb7093e8808b13d402292672d1e022a0b7c0010dca199c82d8fd727d221f43e191db2d8a177c933906c82c3000406d94a902c241e438583170d5e0c3c1748c0482c3036cb5a84f52ece3d247a69505224a00fc1d49032829348a402f89f1167a075ca2d80d32b9e1b7a06dc0db03061b94b288fca81b73ee40b7819f0b6e058491b8fc305d205247d080a71f961b9406d8188829300042868f7b14a660ec7e588bd117e052448789310dce3f3c51e8fc90a8a4f2c26780530d62529405d41619f723dbc00081610dce3f3c3728fcb053e54a443a891f10fa21840cf85c11f920ba47bd8d051f2616dc0c28fc300d613a4aa685432ec252c48f48f851f4206960f98928833f05bc28f418585d205843728fcb1cae396ca9492b310fa21d443c887f0a6e14e4430890b120a0cec2ef94b123d253641a28fa1001207cc0fc879917ae4f2c48e82790aed05be370870b021e05847e58f6f02de255c46782e9030906260b081851edd060e00081611ede3dec18b86af00964cf490d819f09de2864464851b0a3a19140c183370e2a06247e782e1017e075ca9895e10421036e0b08f6f02923f2c08788c9037e036c0c1851b0a3e05bc2778fb882df199cb628fa10e2a57347e7932d1f69036e00088c7119222ec0df8f7b0cce1abc00e806900d63f0c259850d033e3ee4b62972123b63e842ef95cd04f23ed430b94d91f0a1ee42b683cf1f9e054406d816e833f22ec304866a8313000408783331ef601ac7e1850d02c23dbc00880a52416062430487df1f4106262778a190a3a191438a815d044a3f3a0c1c0011ef605847b781491f9648541708183114e23340c2c16b2ba21b0c7c9418380023dec0b08f6f017605d42db816b2ba248a47c9948d1f6905860a48fcb02c23e8452d94c481b7000438a8f7b070e09fc3c5865b01b618ba0bfc7150f16198a0b7c0011cb239747bd92d728623e14a1d8fc882c305247e5810f02c221f43e1951123b61d444308961119a21d410086671cae396c174882108b6536419895df03ee07e4224879307e2099445788b11286238c433892b2c1a15d43df948110061af20b0cc2b02c10526087814905d2) (q (ReplayFast.packedGroup 6 0xd6c1d080bb03664a3c00e801101c25e6a1a6cfa904a208140bb96511f720d24385851f0d5e05ec2b685c90ff612c43408fc31f920a7c2858545256654a463185370a7221d443c86eb121622344828967099e19cc1c0833a869309440498f6f049f01bc7e496511f7200ec385851f0b6e1474682806f040a3f0c72e8e5902f660a44d2850b0a8a15b430a8635099e47dc4868911053221dc49880a10b26054c0ba828c845f0f840d08465017d02ce01d80a1144e21f443a82e110c246f412740938126000c7d440938126029c0598fa0812705acae895cf0125066e38a8a3c81273e4c7c28317012608147da8473018a0f440cd870303d63f2409d851483373ed47e584a90faa3f3c3dc8df883330f444a941798a8a2df2059c0b301f7080413240b382d60c5c04c822f021e0abc1008f9308e65fbc05980211f92573c0238f85074a04ec7e140b3821e0fa4254809903ea08bc04982051cb205ec37c86752fda47242b685c9097610142bc859907f61c5c7c280b30dae0f4427b86a51bea18fc32188ed0f5e1aacaa284ac80df0664037817904ea17141a491ff04f256fc0e1819b0066610c1339395053e4e9c0e592b310fa21d443c84b510c246f44858a07294e09bcb3f80fb050d0d260cc806f05121afc13c8349149e08921a4c19900de05e413a800506921714adf82b9262e070c43a88791216281c00280330a3213a495992e304cd0d2638a806e82f3005cb1882890e06012c112406f8332170c1a4806f23fe066c13c8179061f59440e14179853e00cc340952910ea21e44858a073086099c959805b272a4e4ca9587b30a724b8c12d84d480df0d3c0cc822b05120d24adf81c3115a09e4374803b055a19a42e18179262e01bc43e887900021f0cb6a89050d1a072c2ef834d04ce6034112830f05d2208440d8ddc869b00ec9c9834d097d0d3e0cc822b05120d24adf81c3115a09e4374803b055a19a497392e50396177c0bc84e904ce01bc959939300020d3629a82570b950d260cc816b04e90d1601d80331f710cde153890c82f30664128800502f208920cdc0052fda08920ccc40303321714ba183372ade4204a3b8e07093e27ec0cd9314866f20dca4f85c5033216cc3f583372b8a390a1a0c3c11bd20d0219bc1eb08050c9e39f80cd12e10c8e3ae87ce863b075425043138c120992188c0950a061b4c08c85b4820301ac4c8954d2fb20444080430ba9ba60a405e8303892605b498a82f70b8e07c217cc06b2bf10bde249816d262a0dcc45c80f10072485c90a95332c110bc61cd80670c350b462dc895c835306a4b1142b786b627f2117c017045d09b62be81a30cbd0996ae8804700066112127d5c1103d09062db851e81b71fcc0d480da847b31cc6288517190908de2ef93bc844754740bd421d8e0e0d420a4c50b0291050ea2d80b90dbe186c0a1824b005d05a6236818a821f024c0128679076e262401286790126005c1d587a50b020edc25d870b2b12147c354864b0c6a0b2c36b821d021e1724034884f11b605a210ec017004a0874ac4864b0e16147c33c809307561e941db8d0522c638140f181dd2685087633c873d0e761ccc169879c821f24f490a40ef8cea005cace8695021d0096012870b0a3e5ad4bfe80a70cea08742c280b12ac644cc887916101de3ed210ece4b2d6a5ff4053915d02d6443c86c8fb528fa455a0a3d4c10ff2036e23680be804b024c1d5802506b615fc0a380da830b01ac27041698c36019c0d78382828f005cbe3969900221b7c1cd81690e26051a0b4d7c705a6147c35487cb0b91051e37c861a81b7024c012835b014e457488795632266036c38786f922c606148b040db8126005c1d5857f21360d6c8ae80a70a3a036cb1890d9008e48a41d28153184a455a06dd10f22ba493c8b186a5030a458431a89a4804b024c1d5802502d21c2c06d81470d4a088c00b870b0a3e392c06980a7043a17243e9872d0b3a1d7405f908123520c34c23865a828f009404983ab02d2051c06d95890e16147c351864b046e458c10e84a90b920fec70242378e16088e51e95cf0b05051e06d870b0126005c1d580a9241647b4354801124d25f6490a80bb147a58c4a2d853281b71c2c28f9589059647b4354864f129249a2069c01713da4fb4a81805f167a036c06981471279087600b97490806160a0b4c0172b065a640b480110b0602ec2ce967c840b00147e640258126005c1d5874b2fda0094be395832d3205a40088583026602ea012c01723925fb43a586f901260eacae785830b0a5a440f583fb016212a436b863f0db5005e00b86f9004a1014b48820d050e5ff4001826f04f211cc3a783d1056e307a012c1fd004a05ac1064025802e5ff4137800304f206dc01297ed050e16dc4474017844a000c00b40ab87a202aa00bc0172b3d07ce049809504e9005e0b596b50d5e0c3c16882d3002e07dc132823d046e11cc1748bf709521c3c51e81b52caa392c120883303e5005e16980172266093cc1d88bd140e5954725821d23d6088a00bc2790d5e0c3c169801704ae09743858e4b05d209b43c284a901c628f410285510a8a2ff200bc2e90d5e0c3c16882d301322f0c5d38bf708e6005a025c099002e012c00182f1000a072c13c811b0c12070c01b82f704ce143402d92df268e21ac434886f03fa240c4858a37080e) (ReplayFast.packedGroup 6 0x12a436b86431ad1014633486e92dfa42f4ae695c921b2054c0cc404b800201bc02590f500a2003405e800100de2cf417089f11d9e069cb7190bc80a3000487a8099043643348fd9683057242f443c92d32566281c2ef853500a205cc1bb806505f243aa032d3932e6a54aa028c001013201cc87a90cd05724b4c2ef968310f224145038875237a21f443091fb217a00ec8418051277e21640c490d880a3005c02682db13460ddc13f8213020603c2025c001013201bc841874b219a0a7c025800d0f66177c070800100de1be433a804b001a1d2c866829f0f66177c35287af23ee4acc29a803b2d0621f443a8861237a03dc85e804d059e436420a818906ce20d2025c0010df21d2c037851f026627c200bc09500030004b5a8001002e09d402580c7061d012e006805100ca026c0258001002e09d4019808d10d6243496f9653046601bc104409b80961abc02d8001002e09d40198681272a0234435890d25be54ac970965304b606d431c81d1056a4acc3d9853909a90236000801704ea21dc481952906760a642ef91f680cb0c3c0004051801a057c1128001002e09d402581fd04f20cdcb29404b84ce392c000c04b00020a24028800d046e499cb1e85df04f21824c0981ca80a30234028826700960a241128001009e138c26385df012e019413c409785720bf2032c20f00010146144808d044a199c039804b00ca07f40d580012ca6027c486828710ee4c5c0c094c504f20afc0e5805104dd0236b30800080cb0a24025800100de0834032800d0066023427196b704cd02360258065001a00cc037820d0236057c0c881ab0002013c26295130a7a14fc11583ad050e055404d887910f6281c51b92df2ab2099cbfa827880cb01bc106804b051206440d5800100e613c41979267046e544c29e853f0bbe596c11583ad04f21ba414384852a0d012e00081f304ea06ac0c8804b011a09d40b5804b032200040278097014615fc2c08064812f09d40b5820d0002012c162800d03fa16ec143817d0ae6560443282668003070c1448251001a09b413c800103fa025c13a816b041a47ec2dd81cb2b9a09bcae7888f050d025e144826d04f212c40c881ab033e09cc15c93170f664acc43a885f0bc2179429a85371216072cb29804d04ce610411286670a22077ca1d888d12660a1c2b6809701964e8c995826f0992045c106400183860a24128800d04da09e40af86ff3082000402d826684db000c1bc400180de0834b0c886b10ee23bc98b8275147a5744ae7826f0002153c143425180e6607c11b41f789d600320c0c9cf0019012e00b822500960a2208bc6e5057200ccabc887d119a07dc43d8a3708e61c7c0ad913504c20bbc42d8181022e071a0c5ce0505e6062a11bc0050449085e43e887910c2281c102d4352c31057e102815f2ca20a220afc205044a012c333827510ba182411581cb0dc6057a102c225040a085c02582750436070a10bc2890386005c1bf420584f208141448225009609d4006931710fa21e45038861006601bc10685ed24c908160378225001a1c2c010851f045609e410685b70dce11e408d82031ce6551c1b441f785da096c19841b5836a01bc0fb41d1a2ba01bc10b415f857a531443e87c3046e1a32006c00d04a10426bec83b32429024e1ae97d1031e057c1469828801b0d341568109001a0d247d48fcb1f92081433483831f720d141cd887d10ea5b547d0809327463e149b882f91f85024e006809306920ab472c8e5d040a0e0c7e58fa91f720e6c43e834d068a5b547d083a51f260c1c43d8a3702123f24b098fb508e609b41c383750d0604542dd81d084db024c1a4800d055a396472e820507063f2c7d48fb9073621f41a683452daa3e841d28f9310ea46f40848fc91f6a5cac7c2847305b60c1c0268861096219a413692d7074e5b5c7e1850b111a15b499296af23aa11746cf858d1a710e9e96b83a11456019c17097010c1d0e96183804d06165374c1482db262a09fc1ba973087370d341c18fb904da54a21c1cc2d055b0ab4102406d809a01b21b6c38d073a0a2cb8a42ad869a14d41b6826d25650aae37496be84db00341a482ad0ca5042604981091edd08a6395911082130e0c156825104da0e6c2778fb9074a4acc29a83a7070630ac43d8a3710fa233496985df10be01bc7c984e90706024c1028e591cba3e8437f82ab1f9e17043f383a907de08a4084943f025e0f0c42a42298fce4d84b9985b30c7e32ac11443a98b7e007406480cd021a5b3c4bf823903061d12155c2ab2ab2007433d426d873613bc7dc83a5074e0e0c615887d11e65654a7983cf040a3ed4136863d1f9d0e9e0378f9302a63e6c9458250874b00347d4439b80c609441cd86ff04090e6e10284290a323f3c1cd8fb92a5221f4466806f1f260e0c0068fa90dd211e495992d310be368c73983350a6a177c7d084a9085a095c4d1439b9cb23974042438386923f2a006c349001a3f2a1c0c5c90a3d05be38c85212bc656cc4c8954d02de334439d814686ff031c13a437d88c60f9a1bcc21b04e90db6b308fb886930814128874b06910d760c780bf2102421c338435b876e23021a4ce4b06910d5e04a83aa869f19d433b434986920d360498f6e869309441a4834d28ee1c2c04a84bb2ca2147c04982051cba396433a80bd02f610143d68133056e))))) (q (q (q (ReplayFast.packedGroup 6 0x40c385732ed213940064187800600547ee4179800200540c3921482df19fc1ab415180024ab42eb8bc906ad053690a8351017e019c250412f87165082081c0010cce01ac3ee86e305a102bec1a81c8813700041c58397033a28aa00ad63b00290186000976906861ef41a84015802a026c081806109d202ba089c51127e102be000954d2ffe05ba030c003000205e408a8151002a1c6c3fd809b029e040c0899769001a01840db87bd025e12741e5835306a24e0c14c82e10b6e02bc81390310a8a594c0a68911124e15a481a901d0e9a594c48a8873121a240c45d87730a16016c25980370a6e01ec8198e7b2c4a199c229829112fa13042e78866815f040c05781a322c902be000806101365da400680af1b1e45b2030c0150e36040cb188060815f0004bb4800d0136040c18b80dd043606846c780611e9a02ba0d0c21b231905e604d8103000605e4818918d043645b20bcc0012ed2003408180150342000c03081791b1e06ac0d1c21b230105e60008103013600540d0800300c25da4006811b02ee05e48134061a1c2018487a41a18002063c4a541518002005438d814f022609ac182833d02a2488c1ed41638a16594c2a285971221054618b8740802b0c5c35c801500021c1c182814f04d60cf408983a1068e4be405f81030006147428f82dd2cb218d41e940158e32005209fc7dd0a8a04fc713414d80b60b7a00ac0150006026c08987f7020658ec0a8814d02c646520a6c001002e58ec04d814f0206044cbb4851d0a3e0d0c2e494ff031e078400e80bf029a052c38e81a12346195c394899d03150686000826b06a65ddcb0d82971c0a0f2c3924181a1f6461c8cc811b17124b7c5c188690d62340a00ac00103420054081809b02261fdc0a89769001a068c0c081b50b92556cc158177231a1f747138cbb023643b20c0c0010136067c0d08015071a040c08987f72c7605440c041a38002026c0cf81a1002a0e3408181130fee58ec0a881c3030302bc0009769001a17240c0811b0b7a068c65d8805101a32e41e28c9e830306047f641c38002026c37181b50b9260ac6368b8302ee157463141b580020e3405741a3836e046c2de85c9196d068604d963b020646540b1819f80025d241c04163a2e6086c81b40158002040c089963b02a2053c13583a1002a3ccc7b1821b00063a3200ac001029e09ac081809b02261fdcb1d815107421dec39b872922b200540cf94ff031e1f3c2a0801d1c0a549c24a81e32de6058a0cfc7811da60a547688ed90dc622da00ac015029f0004033819d01750056000811302a209ac8ac83a100021dec3c0963b0226026c3fb81032ed2003408d85bd029e00547ac8f2b0436000c74140158002578c3c087dd1e82016c28585450fc200520a7ccbd195a32fc40895331981040e081811380020c040d080be8207000404d83e323fe040ca7f81a30002040c05d819d29fe5da40cf838d025e1df43bf81751c962e748ff85b70e261d2c006814f02265ecc889811b1185044e000809b2ed2044a0a7c001020602ec0ce94ff2ed2067c1c6812f0136392c0bb8b9d2ca24afc3bd8e811de20b2c78c82a3029d067e000819f0e26040c05d819d04d6392c5ce817502a20e848d1892f242a0b84a7f809b23fe16dc3a59769001a172491184210532044c0cc41ab9b1e4592089c00d0226069c0a9847f0ada560417f90ea834f00cc050887510f6242c51b96531ade43aa089c00121e6046c1b88112833f000408180bb033a09ac0a894ff013647fc16589450b91054618b86b882070c5c08186b902a1040e8ff83e3071a1ca40cf81a7173a490cb2880170002007c1c697690022040c00e92bf01e5069e04d81a38346193c38885c883470b245fc85c8833f0004399801d07c61c4c0c78163033e0b240c6864f2965067e4ad800082a30004033801d23fe1c4c13583a1234624bc117819f1a0a063c24d81510296140c2bf858103c24a3c35292570fa61d741e6419f80021c4c033826b0742468c497822f0022514c029801d01362e74b288e4b23fe1d2cbb4800d0b92488c3c5835108420b8405c829902a2052c2bf858102a64a3c32d861503325fac43b819f21ee463c6c79182833f21ac48695a921d658648b24199a062409c7fc9015206a19bc292971a81c3026c070419182362dda0c4c001060a08720c0d0e7043643fa0afc09b016603820acc56518c9045e28b81172b42155462d41178aae156c62a410d98fe316207fcb8316ee0cac5b640fdacca000207bc0010afa0d5c0d1961f0b6a0c442e084692d450386bfc8000818f44dc2078c5e8167000405980e1061215f40d180c681c31c0400040c786ae0c4408681512eaa0f82059c001034602fa051d5950001026e00081a3013615f400e81a92ad205440b383e081373c14000406d8f8601b407e90d8812b005c39d80fe811b0564032c001055202ca025c04b21e601940b5903080cb0234032981f001901960008065228a463415c80991e8a3d0cc14838b29ba12f43d991fb0bbe448c11c8375009a0c2c95e408d800201948a2803b29ba42ac682817b16be2b741708a2722ba5ad431c8e4b049e448c9ca917e80cb0004456874b2319012e000806f2106012c7f481eb21f2607c0068003219a014487a80a7021e05ec33a86f92fda472485e83e907a211d41b1859b04ba) (ReplayFast.packedGroup 6 0x3d1204ec0af01ba000400a80610e260f8c3a5849b050a0d440a894bd05320e34b1d83170d725104bc381b504d6000c98a809d03ce05d40a3888122e219bc07c4147800201848ff85b70e96000c04c80152ed200340a3834b145a55ac3ee81630006005488f91570416428a0a3c0610e26000c12487270bbe14d4489865a813b000400a80610e260f8c3a5849b050a0d440a894bd053258ecbc381b523fe000c0a981d7017600740088147013a196c2ef86a30492062c8b9414780c21c4c142963b07c6000c1e680f30c9614d4c0a86a50e4e199407cc001002a5da400680aba13e45b48a880ab22c9037600b80012c7601843a59787083a00540da837d0e2602bc18b86b904d647fc392877f0e521ccc39b877b257e1f4c9218583075603e407881d703c6037207cc0170002005403081b506fa5e1c38991ff03ca076c06ec7d1017e1a6476040af973a0182018c061173a00c4057963b222d02be018800100065da4006806123fe16dc00a811b2116055406e80af2e96447a018c0612c76392c07c8017000200540308713036e5da40068003054a051c018830106fa0b840bb91ff0b6e1a0401983170236499473792df00a6016402b825f017648ecab68b7504062df4164833906b21de45bb844911c225b437786f30cde11dc49b914e828f0004bb4800d000606dc0198099002a051a07cc00100c2392cb1d8003054a5da400681b70066026400a80f9028f21ac43b80a12a52211a07cc001002e5da40068061000647fc019926525be014c90a80bb05c216741d591650cca24da06ec0012ed20034001803301f1018603080dd034658ec0a38001062e1ae413581b500de000c456816f02521c920a3c001062e037435c826b036a018403781a3000622b4b1d816f0e4a051c0a6416f80020054bb4800d1e563cbc755898b1095053600080dd0e3258ec0da83170d7209ac0018099071a06aca5e4147800258ec030800301ba22b40da83170d7201bc1359769001a00cc04c80150e3209ec28e851f2eee220450480a110ea242c0a6872506ea051a0a6c0012ed2003479596531095051e000827b009a0e3424d83cd0f12192c68582270911042e3ee813f10290406000801521065da400690d7013e457206ed63b01b903e60aa942c81bb018406e81010002005400182552ed2003401990e1285a459206ec21b00050186030963b22dd018600a90ad000203e4030831701ba065408040f9800209ac030831701ba03e4a3b81a91e9a0e8207ccf4d0002000c18b80dd00c205bc13584bd013200540a6830107421c940338107017605d40858179028e485c1f7918d01f2061a0bcc0010e3209ac18b80dd00c2053418083a100ce02ec0ba81070e4a05bcbb4800d000600cc0c08241000215ccbb4800d2b0246020a6c001062e0374030826b017e211438c800102f2005405f9769247605d418b80dd00c205bc0068003006605340c082570ae6147c2db958121da0554a2641878002000c00a9769001a188c0d3416f800209ac18281a30e0e02fc19e943102f2053431d86dc80cb15cc337883c80c3000400180152ed20034030806521ea42b4311954f023616f4057887902ea281c4c8952b2301019600080610e320e241c6838b2ed2003418b80dd0006005487a90ad232a553c911887d10f221845038e6f2c32095c004835106a6062417082992836464a030c001070e0e241c6831701ba12f40018015215a0c0c8af8ee500c900c600080032ed2003490a814d00a653ba001c003000200c40308305017e05d499080530e96068cad98707067a05bc13580151fc23a148158feb2862151c81c4031800201849908067060a02fc0d18707067a00541c28387025e00c41ed834700060672030c00302de40cc740801700020c5cb1d8985030e01bc38991ff07c601840d490b909761fcc00a837d28ee09ac1d091a3125e066439687d324d24ab4b8e419980de05cc95a81c3033240da0e1c173256a4ee41e28749202906663c18e33047634a20c3c713246e061c813903100020054bb4800d2ca624444988fe9067e3f720c3c0012ed20034b1d8e81062e26145ce8713246e09ac0da8725093652f414282c906a20b840cc416fac76061c0da871902dd047608e88091c0106d649d800082df000c00081870a3a05bc24d838d0716147c2e38681034601bc18b86b904d60054a5e91a3206e07240e1872f0e7e024433f818b06ae4ee41e5864b0a5206d20e4c01700020e3428f85c700de485c1db818b27720f2c32581b48387005c000838d0a3e171c037858306ae08a409a867f0a82062c2e993b9079606d6aa081ab86060b720b7c0010d02061c0d183170d7201bc13580150e4a1ccc39a87370b0605ba0d1c8fd0001061e38c81870a3d068680e96e31ff10676aa581a0830f000400187192c760c5c4c28187035251dc34080150b82067403082e10346407481b90350dc65b8c7fc956702e64ad43ea90150f7234aa0d1c001062e26141358e8107410186000963b062e26140d4947704d602fc03081a11d0250c20d0c001242a09ac00a838d050a0d1c1a881732eae00e20cec001035251dc1358015060a0cf499083db00c20c6cbab849102e600e2080c001002a13a4080982a830f061c0019030829b000400a814c830f000400a8585030e01ac4c886df022260ca0c3c003204e)) (q (ReplayFast.packedGroup 6 0xa1600b841c816f000c05b422184420002141d829000109ee36f800084f3000c2454193802e064a098c0030261038e00180e284eb000c1b4427380062f8a013c003004d006600b801884df000c5ac426d80063482135c4290001099e0018d0e84bf005c213425b802e108a128c00318ed093e0018cb08493236c0004245802e0bd2121c00304850906a7f800082f705ec000423ba102000211cc003226508de0018a568467000c8a54107820e0002116d5d9000108aebe8800084535f6400042278006421a112d47700010876113800084370a340004213aed60002107d54d00010836a1b800084175d940004209abc60002101c0032e0907f6001945a83f71c9400041f3802e08b20f3d3090001079600b83ec83b72cf400041d1800657820e5c01707b1072600b83b68387264400040bd817a00020dfd279000106d6001909483574a2c00041a9908a0002060c0c1000101a6034800080cf019c00041a78006451a0d1c003228906760018f0a8333000c8664197800644ea0cac0170755063e001830c831b000c84940b9817200020c5c0030951062600184aa830f000c252418180060b6a0bcc00305a9055600182d682a3000c8a1413f80060a2a02fc05f000102fe00191088177000c85b402f802e00ba047c0bf0001021605d800080eb4854000406b831e0002027c197000101160018fe4806b01ac000400b827e18240428ff900020214027813f09de002c022800d277a177c12e808f056630b408d8035055640dc38a885d206251f481382832bb2553481a86371c72055201ac0351192232c4548074811f021409f93bd0c0240ca042c04f027e4ef43008609001606dc022800d0bbe00cc0428c2d010244947a48f4d04ba046c0a8808f01420b948af415190fa5b4443c4085800213bc304804502a2565c027800d262e21e45038033277a002c2ef808502df4b7c88f4151808a00349de85df009e025c304800b224e021608d82b0809f054409f860900160114006804f0006402488494272285013e000800309de1824042914b009e217440993bc82a3000c9de8601228d02160a887fb001606dc0b08b630b92000400184ef0c1201140a881610dfe0db4783808482c3000c8a44151827e4ef430086090bbe000c3fa9008827f4ef43008312801705840b59661002e0004b28816100de13bc28d85c701064ef428e8645008a003400586090c0a1924318899d2bb205dc0a880030dc205bc09f825d2016452c085900e827f3ffc7fd813f200105be0018a41200d05468138d7b1afe35f46bc87fd02a105869de86010c120994000800309de4ef428e86312bb2191430480450c925984006800b1fc63f947f38fed006a097402d8d7b02c225344a8890b140e52842af807a82c3000c022800d001618247f18fe5277a18047f582b32cc259747f6411d802e20fc4ce40458002017c02240f7823a3872005c01700024ef407b816100de13bc30486050c02261c28d851d0c8a020c4ce85b70dc218c4aec817700160bac6228c4d0df609742ab91910f7644820b1c1630aaa15645bf416398c2158c5be4117822e3184629856118c90586000816101ee4ef427786090c0243040b19597276643b20b1d3bd0c02058407b86092182097414f80330bbe22ac87f416181ee00cc9de85df262e025c43e860902c25b4c861416180060004277860901ee4c5c43a890b00e6565c37f836d02c23ad485d9653010a42fa0b0d3bd01ee4c5c43e803310590216214808481ef59840b180010006434c01993bd0bbe13bc30486010a3a42dc86886e10c621c5415e86672bb2452c34690cb129a255c0df805b0a1a242c43f816109a20284867854301ee04c20b1c00302c645220b4c16d2a59058e000800300de4ef427789870a3a452c04186312bb205dc8a1813f228905563728c8e82a315148c8414d800612a422680ce828f000401c80ed2e5202ea097c0170002107408f80da81f3000400180f88227000c80141098002005c08441018002000c11a941103f6186a07cce312082186a06ec00100060bc2057c00100d2091490a409d8006402204dc00307120e542554083802e00043a38169017d01961cf8399035d018604180a08063000ca2d809a802b0b64001c00104d60184389874b0006005418b80310d72019403794770352420c76790f7074258ec5ce828521c242f4497820b21b10196018809d00ca02bcb1d90e2815f0004018809d01ba43640329441002a420c03091ff0b6e5da40068573015e0b8405f81752b0258ec86f40dd80ca0274018806123fe172475e90e0815f00040019769001a00cc00a8031013a289c841406580020274a2080150062420c03087130e965da40068003006602bc032812f050a02fc49782e1144e040433790dc815f00040019441002a420c03087130602508c05f82c902ea0374046810080cb000400184b1013a510400a8031210602bc18b86b900c247fc2db826b0e965da400680650742019c90a80bb05c205d407c85732b0243bc08990ba81f300c404e90f281bb0004a20806123fe16dc3a59769001a13ec06e95810cde43f206ec00100c21d2c33790ee80cb000400a908300c21d2cbb4800d2bc63b4476380651db1027600083170d7209ac030871307c60054bb4800d036a510404e82c9031a52f432787250d4e199479d8eaf013e) (q (ReplayFast.packedGroup 6 0x147c08c81770b92047c87b86e50cce43cc8758545107a352c2c68e2a823f147c06e816b044206bc17d809500d2063c2368287017201e4063811f0cae20ec32580ff07ca06ec61e8c390d0a310208fc84f039235c409b4119ab9a28f43ea812f1c0a035e8b190f90236055204ac1af014a482c06e813902d6021411482b30396332400b820304de0e741258095021205c413282c501ae5db42fb82a30232047c2e0926f0ea5088602f81a7007e054411491ef011709bc045415580f211cc5bb40c782d643d40aa95d1018a573c8af807908e6046c38680c7183d0556ae8803f2416055c0aa412b825606160c28086813b0a64acf809d048e0a7c110409d813a40ca117c05f0256042204ec2a10139088603c8156843b13a41074219887a0796a6f82bd055505161e582fa826702bc1594003871a02f402f804102560214043800303020eec099814507fd05ce0a780bd074104060af806f02e64ad40f281010432054467d421980be0ebc04241018426046c0378173256a027480a84730201084e0378fe88227084c0268112842703c40768d0b0ed6060c089c18102262e3a0f2cfdd07a240520dfc3c305f504060378b6b046e2e4a07cc04d00ce03e410c8100835f0e241c3818e82af010c0ab81510115069e02f8074833f09bc07c413f80be010404280750116266c00640898dca0ba4150833280e701cc09f400d81120032045c08b0019021e043800c825b04b4006412382460032095c12b0019061613e800c82af0a04006415189ea0032093c127001900fe01f800c8083010400640438086003202fc05f00190536145819682930e34158413b836e053208bc517022d04ce1c3834082631c2c154412f8c96055a08ec767023903f607e819e8127032c04940c981920a12018c3930061031611780c481ef0a6c0cb40eb80de04ca044c05f0111022e02f808a810f017c04340e38782062205ac0b50385037e04e823902b6066205ac5a1030901e609c801a80cf013407c823506ee060200dc01b026257440b580b50b6e04c40b595d1003602d411c95cf00ce170403c406782625744ae78047241605ac00d80b500ce15b40ca972f0472062c2e4878d0192069c1198e050e16145c14480f68193046406d40b58a3e146c38a802b0ca208cc0c5812f07f9019e00d8131008e482c14c922902a6574411c95cf02d601cc06e80c502a206640c680df00f2058402d811b0cde170444c818b04f2245464e955f245648b41e580b51be5006e098804724160a6491481532ba208e4ae7816b0dfe147c03380790dfe05eca8b867504721ae40f5826b02660aa404787af05c206640c682792eba006a03cc1510332068c09d818c80cf04c437f851f008e482cae7816b00e60994109807901c6007403380c90686092412780f2819301cc098816b2b9e011c9058265042601e4071801d02ee1bfc28f85c9017a574435c8207019203acaa381bf01e6140c1bd949681d7019c00e86b904420e8410e86fd03923332071c0850452038a064c07902621bfc28f816b0426172413285b7008e482cae780730fd2032404280e3a4765ca400c80f281931f6c0298067035e023c0f2856d02a205240d14079819204c41098197097a485cae792d9032a199495f853504ca011c90582992452054cae8823902d600dc23880e3049232cc13d821d0bbe130c48388f300f2104c348870c80f304c40cb8535006e011c905816b2ba2092465984bd257e0994ae7821301c609ec10e85df09862424439921725b20654914831d011e1b4405e86b907420e8c02986ff0a3e26dc0758d710b921fec10080c50d5e08e403c87c90de2259c93588b30a5e098c11f8c7c819304c49148197097a03acae892171ae2573c06280c8842704c437f851f2ba2573c062823902d607ac11987d50316067470281a7a77209c20cec59b0b4607940474131813a04c403781a302620674000818d0ae605440d38d050466065c35c967d0b6e1f64ac0816102ea0a0c10d816d042507a603581e8834f04c40cb84b102a2142cb29819d034e243400097410319084e0468238826305440cc8197006e084c96f929f02a606ac098428d8a064edc9ea4213832e00dc9a381a2832f002c0cb4139806a57e409c41dbad6a003207dc213001903be0bd82b281a7076c07d805f0082072c069828d0425034e100826501de0654c0f80d281f70b440b590eb05a2011c0528153001a097407d810f08e61c2c28f85b71fa908de124823681f703ec168c1db204d084e27a821283b701fc00684f500be01040ed82e10116147412b86e124210b2eae19316859300dc4e792b310ea21e44858a072cfd0b1606e8075056608a4137839d0712040406b8244819309c411c40c7849208dc5ba4093803a032413d40038006031a000c0010006024a15fc00100060e920a1c2f70001005e0018001002e050a0c2c003030a000215ec01708c50ade00b837c845f08bc00040db81b6000215ac3a9000104e6001813900010ace001861b000103be00180ee85630c0c00042ad802e0c9a155ced700010aa600b82b68447088c00042a3802e0d6a14bc0170975047e00b811e8233005c08c4135802e04d20bbc17700010a5600b899c8267000c09940c5802e031206fc00301bd017600b805c851b25dc000428b8006110c00042898006184a143c0031c79) (ReplayFast.packedGroup 6 0x20144068bef17da58545ee411780d619b4120410d8862062a085c6210459041608d8fe88207092c30740f9820a0bea071c65700f203fc06e814481c30f1405940d78a3a195c3c240d1a1ee031e8799841183902d676a813e816709240c440ab8492038a03fc041022d01b602080868027004c0ed8013036e05ac03f4013805606dc00980510155004e04e8013007601b4037918d139e21d4485965302724602036cf4d004a002c02f81a7000a08a412082e1232642b405e8283144e01b204fc12703e101de340802a80271a040db80ab002600ac0284013815601e498b8875121601bc03b8013015e02f4055807905724b4c2ef80990d0203e404f40778416594c7a24013815601e415c92b3262e21e45038037004a027c00980b3022a4c5403b8053045102ce026806f09d205dc29a81630b8e02cc00f8053025e01dc0688158816708a404281d709cd02ae0a8800d8082049c006409f80de273c42f88752246242c00984e92ca6447a009c1b7013201fc00980792a5221e450392b300de5dfc625813902ee31142ac952b23021ba48c24013836e4acc29a809900fe004c0378139030205dc06b8bde802706dc04c807f07d201e4a948879140e21f446686e1013e097412b87b30bbe4acc29a86ff0e2a02cc05580790f66178403782852a5221e4503887d119a027c12e88750f864acc29b85390962031c05a9127047a077ca8885b90025031e0379122816b01e489381df0fba004ca8840b382da268c892409f86622604170805300e901fe0288079009601fc725809f053e055204fc00b00f2012c0288d05010601fc725870b2b1205dc04f80250cea06b462b92c70c6a0a0c8fb82992a524acc43c8a07016602d463288050aca54ac8c240b582520342059cc690aae322204fcc63023e05ec0d68c570c6a0b1c0d9810c80ff01fc68286e723220a9c48696531c96461203fcd05010602b434080371c961c2c0bb8c8518c61dd414f93a70cde0ba413b92b30f6621f43ab852310c20a4c148879703f24df2028c04b00f201447f4406d8292457a028c05100da01fc2b9809f0166409c27481032efe40da059d027308240d204fd0271c9640ca03fd027006a09047ee406d818e01460289031004a3a0414186ff00b600dc9e5890d120601b4682817b2b125fb42b689a50b6e560431a8175058e086c0e4814080db00940059033240612fc7fc8535057d014681a805120623a048198667013d01462668d0502ee020c81890370dce042a025c2130096038403f805100da148203fc06f00f25a0c43c8a0710ea242c14f80372566012c87b92e3016a43aa025c5850166012a016c02d02f501b60378079053e5a0c43e87c30dfe1c54a6390f721ea43e4a21806d217901460378079053e4accb418879140e21d44858585006e012c87b92e309d243aa012c12d00fe04640a9800b2fc2093439e8731070a05c428f8051004a061403785c703c25ffc0d88136830b0e141c982fb16f6046c76192b71cd101461b08c2106be304c1f583f5186631740f1884300a105c6015807f0232054c1aa92b71cf901fe03f812d80be01040e5407f80160464bf0824d070a0e4c1af836500fe013407988f505f501fe00597e1070a0e4c1af836500fe0bec07980470d7239f477780711d9501fe1c2839100e61ae4037816b2ffe39f4777825d00fe15645e6411980165f8439e83910e860d7c096806f02d608acbe780f10b0600440268041022a03bc08c8f491cfa217c777412d80165f841c2839306be0d9409641658d360652096c0f101ea0bec02041198d7239d403f8ee6815701bc04e813902ae02ac08c812d02ab460c8c7850b059104b603c806f02ee1b946318079012e177c37292b30a6a312c08686570b9504660ab8139005601bc3348e812062409c04fc09f00023f72055c06f027205dc0ab802b013a1b8438a82850156046481a9031204e042c81b4119939e31449598c450232047e8c18545231d046643c8a0710ea242c01b92e3230a1f748bf40ab805602aa08bc127010d03f61378230818f04e481440ab8caa02aa052c043014902ae32380f8814b04b40c24051870a0e3c0c4402b818e05ac110807900561bfc02880a50a3e03f4ae880c5031609e460f80ab04d242c2055c6e91e1102961108051005604e4063800b013a07ac052916d22ca19a4a3e91172b9257340b281530155029601581eb044201e402886ff0a3e031c8fd87fb044204e401b80790b6e046c052912322fe5724ae692df02a602c4437847316cd029601b8079268e447cae495cd22ae1b3449140518056088409c816b018e045c0f590f321d619a404f82c28057011c110807900a200ac05280dd02d65744062816502321c540c58279183e2fdc174916107a242ba08cc079011e05d40a9851f0b6e513412b8785031628f418e4051aba2031c0b5822100f200ac08c90d9018a0f4487b86e505d2014438a8dce823305ac1614095827243aa015c0950056147438a811782d60b0c028c16b0016088403c80c721f201448704095814a00ac28e8715012a01a414381af01ba08840b582fb02e209e40c8402b8056099206bc651022d00ae06e816b044206bc17d809500d2063c23682872b9a046428b87150ca200ac1fe80d68233573406e816b044206bc17d809500d2063c23682870172007c03c8139018e)))) (q (q (ReplayFast.packedGroup 6 0x7c03c804900f20004008801d003e0a64022959f007211e43fd812d01da0364739404580f21fec000809d00220a648d9801d003e0114024c249013602ac0c7870b063101163fd8001025a004400e801f026d008e05980ab078601b200fc00b0026065c04e801f053a043a00ec01100020a6400e9377013900760008603013900463fd8001013a04b414c8011003a1c2c72586030e7247b401186da807300e402282a5017500e614f829b1fc5004600882430001008e04d80ab01c20d3c32d4011800202740e4801d05321fec90580a9021e0044086896507d201d49cc83f2803b0004005801302d6007400fc19701ee0a7c7fa401d8ff600040b58023003e0904035801d00d2023c04e969b0c72063a00fc7fb000205ac011806f053202743e3801f00ea021411482ab0072012434e825f0a3e160c0ee853103e610ea024c0010532027400f8075045247dc026819e807310dc0eb851f2fda1a7407e401f8ff600040b58023013a0a6400f86032c41008e009829900161f5459381c924ae49a4011823129be04ca000c05d02321fec1248251010e004c00580390d0201240008f29092605ac1248025001607ec057823b03b200540788121009a1dac685400182d609440c380b7198e0f0c000811f022501260b5842d030100e63fd824904a200e4009800b010610b40ea826d011e147c024828681071fec12482510072009404181d90786041c042823b036a00741d0842f0836052c1294083802601bc00580f103d2485c96c851f22de1a540ca40398492078c0ee82750072021202ec05d010e01bc3fd80830422021c03787fb0106017400981970122147432b80c9090e2f541958c4081931fec048806f0106121c40c87ff188502463fd806f010619446278c51100630c2045c02b030101760438013032e01bc08c802500161fec02e877b12de0f2404580912b1206b40d7878481230e1c1c481430fa9022e3ae86a1052901763fd808700de0464045815d24e2109408b80c9034e1a84048805d0d9204d2064c0870ff60464045815d24e2109408b800b02821a84009916f01221b8403787af032e0174332868f12ae21fc98b901c81171fec03781490db5021e08c87fb01ca021c0a080cd0192022c93881c90fa61d7436d408b819a1fec06480cf008e050404580790422035428e84870cae0364195881917a9035603c8517253a0352045c05f034e05940428e050306022a06ac517189e1c2c87a87b921b1033e0a087fb019d03360a087fb0199033e06a80ec810f039408c87fb01ae021c066c5c9019e035406d8079019a30da06dc7fb0b9204bc0b283fc81ab49c428f40cf8b7a16e487940cd8ff609e423a90d8810f057c067805f034e010404280e3019a036c02f8229034e00940c08179031e09bc14b839d010e17ec06a40e380be02140ac80db81d60602067c00b0ff601e4067813b009609ca06bc0e5023205540b180db01ae038c077807908f20c52077c00b00964382071c07900161ba406c84790096439206cc7fb18821ffc0648c4281af046407280db02aa058c03c82250ff6049c16780ed042216dc9dc80d705f63fdc0d880f101b21d7c385958902a6021416380e302ea0414bf5887b146e121c3738a390016012c87340d7a7720b3c0518389070e0f2c15b843f01ae0364042859d01dd036600e801119d5035e3bd829700f20094005879f01d20364aff81ff005e04c438580d701721b4a06dc00b0ff610e421a80db037a25bc07880390712485c0d980ef0645036e3fd815501b610d421c8163044a1d5436d86a1023a0724078928905f60f1c4d1801481b710d421c8225004a1df4093879b01b61f3c05e87ef0ece1d941d0801501e20f1c4d141638ff603243fd816500be02140d38225004a058c0c1817101d703acbf64171808205c400a812b0419060e1fe8e050b3a1b240ca416382ca01040b183fd011638120b2c0250ef603ea045c05f0452069c28b808a82c7017c04287fb02c616740b28135032905c639487330f9d058e0a8851a82ab05543fd85c900161d54076875d037a4ee44b78439084a0e2c078803904f610242a0415980be0104017824b056505563fd8082825f04bc0d34149ac061bd404741378b9203b60768c431882200461b40ed81da322c40d8c7281db200c4078c7081cb04643fd81d10492062c05980ab04a210bc1e283c3026e03b40a487fb0b9201b403c83f901ca09742de90bc8293024c711414185a600aa076c7fb02320744055818b085e02cc1e283c3026e0fdc0d5824904a2026c00595d1007203c429a81491a1603b43b58183028203943d382cd0e16226c959825482931fec08c81d1035602ac0c5842f01660f141e1813707ee574403680790492094401c807505c2002c078879f0a6a026c238804d028203943d387590e160ccc9a988c9059a240c44d931f04a90506042859d01de005209bc0c901660f0c1e28267001617243b089a6825f1fec2e482850d9e0544290411f9102407208cc12f17e204645ee880d101e2fac08f8be4823304bc5f881190ff602cc1e28bdf17da20144038beb0a2e2f92097c7fb025b020c064c0c9033a1fbc28f825b0d9e16a4047412781920674bf641198ff601bc08c808317e10466009806f001604645f2880b17d645b437f87dd22e1046608c8beb023f145c5ef41198ffe) (q (ReplayFast.packedGroup 6 0x5487080ef2d065e4400f4015899a006c019845925bd00460088033002a004c01490f525be21ac43b809d2a5100a68c0984100f2004400a809d139e21e4503887d10c2004c8c9820521e90056005916e802300ac819400388e200b400a800300210066014814727c2085200bc041024608ba008c7150092076c1034003802a00b4001807908e6004412b8079002e457c01582cb2029005e0008139021e0a3c80a80b100664d1c8ab40118022000c0db802d002a01e438a807500de11c43c2804f01fe07140e081bb179e27a41f285c10172024c00b806b0032039c1df802f0496175200bc001000600b400a807908e61c54008847100ea01bc02780ff038a2f3c2c780690f0e20ec00b808a809f000400181b7005a01e42398715020e0bec0a283bd00d2163c03540118006005403c847300164544001801500f211cc016871500224054019832b00ea54a443c8a0725be58ca00ac00100ce0fa40168715009e00543e5807300d6163c0348787002d01ce033802d0e2a013c03a806f00f2000c0db847106e610cc4f481b903820f9407c80fe802f392c016802102ee1c54238821f2b12000c03c8785004a06dc3c581ad0c96037435282fb051a03fc0e081bb13d20f94074801680d701ac03c404f8002000c033804f07d200b405780730f160dcc1e3807d0b1e5e8203ec067009e02bc03983c70cc2000a00ac04f00ce00b438a80792ba2005203ac079064a0ca45e8406f99e201e200ac09d002a33c2033c04f005a002c38a804903b605443bf939c809f00041bb82012ba20fa400181b7009e055c082806718222de4083814524c23132033c001000606dcae8804f02ae041403c837704020fa401684710e2a019c083814505f609fc034926100d72f141958c1680d301e45e9832b1901019e0008b7301fe498432b8b8480c3017c11481730019017602f808500160e7495f82b3274607ac032404f82ae00b425a800b000601e4019804f22de04e498b940f22c9013e0278139003600dc001811b013a54a443e887910c2281c96f961900fa4604004831f28bd013e01687cb08e20b3c6038e4917f100b6000800304f2574481b8003007200b4025c00104660094894807101f5012601280fa807300047ab402d8096000c13c803906ee11c402e802d009600e40018279004a06dc024804f0d3a1d6c1c0404f859e0ddc026802529be302c8fb82c480930b3c1bb804d004a11c40bd804e805b012c001827900720b3c1bb804d004a002c2388049005a01740d9804f84be013ca6f82c480bb0b3c02e40498096000c13c8039059e0ddc238804900bb180c10c4049800600e4025800b242e4b640ca81b70b920122027c2cf06ee301c21d825f03c9012e01c800304f2002c0db84710146059c9d185c9180e06cc0ca80498d26147a01cc001000609e4ae8800b00724e8c04e8535007e4acc8b94039800609e401c803a808b0004005917280770004ae8800b007e45cc0008233007646548c2957910f2281c96f8156807f000481b4039843a000400182792ba200fc11681f7308240dc1bb804d007100fe104802509ae04fc000800304f20ddc02695d1308240dc01cc001013a08cc01c887d232a01548cb4039800200cc030400d80be040c1594007802645ca001c0010016000c0099173000611c4003803900be02140e9816d00fe017c11481a704de01bc00681f702ee01fc057804100be02142e38d05004a002c3818207035202941e482ad127e2eec42b40398006001c2e38471013d001e00185c7007202640098197001611c4022804f000e00fc12b832b064a171c0f881291a0a004c0cb802500de1c54bbf978b0f0a2fac98a8283049600549c1864b00cd00fe2e381f1022a00cc682807d013a4e82003c0030016004c682916f000601bc005801308e2171c01f8039008a05d40a9816d032e4c8c43e87c310ea46f48b6909f22a215cca0e813d07e2001ca8891710006004c01c8d0502a64c8c43c8a07032e05b414f80990e0606045f5832b1301011601f8033032e02640b481ef010a0a7c08f811500a62834050403f80d607b201cc00302d6000c009801d80164072001c00307d200740088fe8803b0074022401f983a43ca00ec01d03320a7ca94887512160264025800301a20a7ca94887d0f8621d404c804b09620fa400f8667012e54442f285e100023b2476690f30a22077cb35888c803f000414f952910fa218487c90f5096a577485e401d83b60094005801d1d8a03ea00ec151004a02d400e8157004a3ae409f401d803a069c1708669126d0076001801d007e51fa001c199003e012400190d9003e00e4022805d1fd20a7c87b8511059243ac01ac0352d0621f4430829f00d20dac8f481a5210501a6b41887d10c260ec85e405d8056029c02490f7217a60ec45e890f2ca60252024c001160243e2022c00b21c100e600590e10006007c00285c100723fa4b4188751216031a01cd0d90006007c00285c1018a0b0c01580a7217a09740bd80bd0e06147400583d1178e01cc1dd864f008e024c1e38223036603ca00fca49000b000487c400388e243640ed801f0132017c11480250016001476790e121ee02348418173029e017c05e80410c1e000c0958ae903fd007e015801d804a39ac07d4011821e00aa000c001013a076c3fd8001013a004414c91b3003a) (ReplayFast.packedGroup 5 0x15481a87e700e203d40798153005e05d42d885b30af2552203dc4cd00a2001c00d805b00ef59d498b4061800e006c8fd80370d0202047fc952910f2281c0b7405180260044002819b21e50046003868100560044266801b0a160184028829f059101864198011899a006c003800f10560072007c077000f0044003800e804b00940304003800639ca03ac025027d01ce00180888017002c0d04071804a0ad2037c003104101ae012819280d300941224001800208ca033c0250e41014e00181cc809f000c5ee4047800630c201ec001232d00d600591708067002c8b6403180163ca2017c003038d00b600183328053000c19a40218016459200fc001230900560008edc801f005401080290016000400791731a0a4382007c001014e043c266801b00b612cc009803721f242f43878a3d04ba0abc0fa801f121a245445488bb001e21cc160803d3076030c03d83670bbe43dc08a836f02f6573c02392d901e500a6005805120390086000800b004a0054266801b00b600847409037203a586401b886b268e22ec818829702021f2c25a81311ff219d42c340218002002c053802922e6445c010844e8053000401b80a7021e4d1c01491290042448a014c00300b658644378a3710e2233408d84cd0036097415784fd05ce0b84370808f0a3e05d42db81ce802b00540098e4b0036409c87580a70236034c88f401580160492003c00b0022001c105801522ca000400591731a0a438408d84e93082042cc219571045a083c8b885b70c5200a40f38003004a002c208916d21c2046c0fe81af050e089c2a682fb0e5e3234bc0817d213d00a60008003001645cc68290e1032e05d40e782a71141005600180990026005403c80ef053e43ac87989cf10fa21d4466891f09d26104c21820f21ee16dc2a1851100520cb419a82e10d6a52940f340298002004cc2090f721f201e412e90bd096a00d486c4015841600540008013006600a4016918530820a7c9d38217232d00b600180130052046c0568033005a3ce488f84b5053e4e9c8ab92b30f6621f443c887b02b614e429b8861140e28dc0e382592c3205d40048053148a0302016c003002600a408d84b109d26104c219571045a16dc30a802d224e448c33782a705d2144445089590d8a4f1c2c681ce805b13a41078543308616dc385811b0c060a7c4e78879140e2494b3b8e6e8053000400180990466006c05f84e9096a55c411c80df03461fc440e40158002000c385811b002608040388233003613a4c2098432ae2083c0b085b70346150c6ce818d0062053465081bf1ce5001e000800b002200546828006802b002c266801b0132))) (q (ReplayFast.packedGroup 4 0x902007c001001e000c0a8977f00c60194024400b80160014015400b800a006c001903302ae002a000c001000a00ac01f40058006076a000c001000a00e40254005800601140098015009100060228013000a002400180410256011400980230132000401c8075004a07dc09d803b059e0a7c027401d82ea003a00dc2e1001100460038228801f001c04240098006069a003c05f0007000c00d800f00260044813810509d2070c5bc820f022206fc023400380f2000c09c8008800701e400382b9003a006c009801121d6610400190f68013001c0078011204e4c5c43c8a0710fa218415c8f391e6a006c33492b32c3239bc3d987570a6e002402b805904c21784a2f94f505c60c8422883d511ca24cc26c87b52c19000e00386670dca13a41168629041e1c5498b809709b221f42ef87af119a00a4016825705c205fc0f3806708de11840018852803b003c00880070002007c01f9841007a1b94037401b800e1a0401580110042065c003801d262e21f4c2088cd00e600d2008c011003601140cd80328037001c34084cd00360144015805b005e01dc01f402f800e1a0400884cd00360144015805b005e01dc818402f899a01440038681003600ac03085c1006e01ec740810102364b7c1bb886b10e221bc0268903146e130425f85df0a6a) (q (ReplayFast.packedGroup 2 0x1743eb8703004e213a003c00b02a6000c00780070082183c15d800f0036001c001801300220054020860f0196005c084806d29f20062005c003001600c4024400b800a002c00194f110f221ec4828a37003a480c7a68048803b0054009801d224642f42dd80528037053c007401582be003a009c00f000e) (ReplayFast.packedGroup 1 0x110036003c0048003000a004c00080070086032c095806900d61ca4399877b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37697 : (runProg 6 (evenMask 217) (s37697,get4 s37697 0) p37697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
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
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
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
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h46 h72 h74 h85 h102 h103 h104 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s37697 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3267,Z6958,(R u1 Z3 1)⟩,⟨Z883,Z4096,Z883,Z883⟩,⟨Z1513,(R (R Z4820 u8 8) u72 72),Z1513,Z1513⟩,⟨(R u116 Z2579 116),(R Z5715 u36 36),(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨Z176,Z3382,Z7297,Z176⟩,⟨(R u116 Z1031 116),Z4316,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1631,(R (R Z4898 u8 8) u72 72),Z1631,Z1631⟩,⟨Z2753,(R (R Z6080 u46 46) u110 110),Z2753,Z2753⟩⟩,⟨⟨(R u27 Z531 27),Z3632,Z7487,(R u27 Z531 27)⟩,⟨Z1182,Z4550,Z1182,Z1182⟩,⟨(R u101 Z1899 101),Z5132,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u116 Z2892 116),Z6454,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z731,Z3860,(R (R Z7784 u46 46) u110 110),Z731⟩,⟨(R u27 Z1368 27),(R (R Z4746 u8 8) u72 72),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u101 Z2322 101),Z5393,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6769,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3283,Z6998,(R u65 Z27 65)⟩,⟨Z921,Z4156,Z921,Z921⟩,⟨Z1531,(R (R Z4840 u8 8) u72 72),Z1531,Z1531⟩,⟨(R u116 Z2623 116),Z5793,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3470,Z7357,(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 Z1099 21),Z4366,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1652,(R Z5017 u36 36),Z1652,Z1652⟩,⟨Z2794,(R (R Z6148 u46 46) u110 110),Z2794,Z2794⟩⟩,⟨⟨(R u74 Z592 74),Z3670,Z7538,(R u74 Z592 74)⟩,⟨Z1208,Z4616,Z1208,Z1208⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),Z5177,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,⟨(R u57 Z2918 57),Z6536,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z764,Z3886,Z764,Z764⟩,⟨(R u91 Z1393 91),(R (R Z4764 u8 8) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2415,(R Z5465 u36 36),Z2415,Z2415⟩,⟨(R u121 Z3138 121),(R (R Z6800 u46 46) u110 110),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3305,Z7056,(R u74 (R u65 Z63 65) 74)⟩,⟨(R u27 Z954 27),Z4210,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1550,(R (R Z4857 u8 8) u72 72),Z1550,Z1550⟩,⟨(R u116 Z2682 116),(R (R Z5930 u46 46) u110 110),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R Z352 u103 103),Z3524,Z7408,(R Z352 u103 103)⟩,⟨Z1132,Z4440,Z1132,Z1132⟩,⟨(R (R Z1735 u36 36) u38 38),Z5056,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2830,Z6308,Z2830,Z2830⟩⟩,⟨⟨(R Z644 u5 5),Z3783,Z7650,(R Z644 u5 5)⟩,⟨Z1236,Z4670,Z1236,Z1236⟩,⟨(R (R Z2164 u108 108) u110 110),Z5219,(R (R Z2164 u108 108) u110 110),(R (R Z2164 u108 108) u110 110)⟩,⟨(R u121 Z2943 121),Z6596,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z789,(R (R Z4004 u8 8) u72 72),Z789,Z789⟩,⟨(R u91 Z1425 91),(R (R Z4784 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u104 Z2469 104),Z5507,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨(R Z3183 u46 46),Z6847,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3326,Z7108,(R u65 Z116 65)⟩,⟨Z1006,Z4256,Z1006,Z1006⟩,⟨(R u91 Z1585 91),(R (R Z4876 u8 8) u72 72),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2698 116),Z6020,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u74 Z498 74),Z3579,(R (R Z7447 u46 46) u110 110),(R u74 Z498 74)⟩,⟨Z1148,Z4512,Z1148,Z1148⟩,⟨(R Z1817 u103 103),Z5095,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2859,Z6357,Z2859,Z2859⟩⟩,⟨⟨Z699,Z3824,(R (R Z7721 u46 46) u110 110),Z699⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4724,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2235 44),Z5338,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2975 121),Z6706,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z816,(R (R Z4038 u8 8) u72 72),Z816,Z816⟩,⟨(R Z1495 u85 85),(R (R Z4804 u8 8) u72 72),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2547,(R Z5549 u36 36),Z2547,Z2547⟩,⟨Z3234,Z6929,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3271,(R (R Z6976 u46 46) u110 110),(R u1 Z10 1)⟩,⟨Z898,Z4112,Z898,Z898⟩,⟨Z1517,(R (R Z4824 u8 8) u72 72),Z1517,Z1517⟩,⟨(R u116 Z2583 116),Z5750,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R Z189 u72 72),Z3388,Z7310,(R Z189 u72 72)⟩,⟨(R u116 Z1035 116),Z4326,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1636,(R (R Z4902 u8 8) u72 72),Z1636,Z1636⟩,⟨Z2768,Z6096,Z2768,Z2768⟩⟩,⟨⟨(R u91 Z548 91),Z3641,(R (R Z7506 u46 46) u110 110),(R u91 Z548 91)⟩,⟨Z1194,(R Z4564 u36 36),Z1194,Z1194⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5137,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u116 Z2896 116),(R (R Z6471 u46 46) u110 110),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨Z744,Z3866,Z7789,Z744⟩,⟨(R u91 Z1380 91),(R (R Z4750 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2389,Z5428,Z2389,Z2389⟩,⟨(R u116 Z3093 116),Z6776,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3293,Z7004,(R u65 Z31 65)⟩,⟨Z926,Z4164,Z926,Z926⟩,⟨Z1538,(R (R Z4845 u8 8) u72 72),Z1538,Z1538⟩,⟨(R u116 Z2630 116),Z5829,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3489,Z7368,(R (R Z297 u72 72) u102 102)⟩,⟨(R u21 Z1103 21),(R Z4384 u36 36),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1656,Z5022,Z1656,Z1656⟩,⟨(R Z2803 u102 102),Z6255,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u74 Z603 74),Z3739,(R (R Z7556 u46 46) u110 110),(R u74 Z603 74)⟩,⟨Z1216,Z4628,Z1216,Z1216⟩,⟨(R u121 Z2096 121),Z5187,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2930 121),(R (R Z6548 u46 46) u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z770,(R (R Z3980 u8 8) u72 72),Z770,Z770⟩,⟨(R u27 Z1397 27),(R (R Z4768 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2424,Z5473,Z2424,Z2424⟩,⟨(R u121 Z3149 121),(R (R Z6823 u46 46) u110 110),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3309,Z7070,(R u65 Z67 65)⟩,⟨(R u91 Z971 91),Z4218,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u27 Z1554 27),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2686 116),Z5965,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3546,Z7424,(R u74 (R u65 Z434 65) 74)⟩,⟨Z1136,Z4456,Z1136,Z1136⟩,⟨Z1762,Z5067,Z1762,Z1762⟩,⟨Z2836,(R (R Z6325 u46 46) u110 110),Z2836,Z2836⟩⟩,⟨⟨Z660,Z3789,(R (R Z7676 u46 46) u110 110),Z660⟩,⟨(R Z1248 u72 72),Z4688,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2211,Z5282,Z2211,Z2211⟩,⟨(R u57 Z2947 57),(R (R Z6662 u46 46) u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z799 u8 8),(R (R (R Z4012 u8 8) u36 36) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1429 91),(R (R Z4788 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2484 u108 108) u110 110),Z5518,(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,⟨Z3195,(R (R Z6869 u46 46) u110 110),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3351,Z7119,(R u65 Z126 65)⟩,⟨(R Z1015 u52 52),Z4272,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u91 Z1592 91),(R (R Z4882 u8 8) u72 72),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6042,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u74 Z503 74),Z3595,Z7452,(R u74 Z503 74)⟩,⟨(R u21 Z1152 21),Z4522,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u116 (R u104 Z1850 104) 116),Z5100,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨Z2874,Z6364,Z2874,Z2874⟩⟩,⟨⟨Z705,Z3829,Z7738,Z705⟩,⟨(R Z1328 u10 10),Z4732,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z5352,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2979 121),Z6715,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4046 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1500,(R (R Z4808 u8 8) u72 72),Z1500,Z1500⟩,⟨Z2561,Z5587,Z2561,Z2561⟩,⟨Z3246,(R (R Z6940 u46 46) u110 110),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3275,Z6982,(R u65 Z19 65)⟩,⟨Z908,Z4128,Z908,Z908⟩,⟨Z1521,(R (R (R Z4828 u8 8) u36 36) u72 72),Z1521,Z1521⟩,⟨Z2587,(R Z5767 u36 36),Z2587,Z2587⟩⟩,⟨⟨(R Z193 u72 72),Z3443,Z7333,(R Z193 u72 72)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4344,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1643,(R Z4956 u36 36),Z1643,Z1643⟩,⟨(R Z2778 u38 38),Z6114,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u91 Z557 91),Z3647,Z7519,(R u91 Z557 91)⟩,⟨(R Z1198 u85 85),(R Z4580 u36 36),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1972 37),Z5159,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2900,Z6488,Z2900,Z2900⟩⟩,⟨⟨Z753,Z3875,(R (R Z7836 u46 46) u110 110),Z753⟩,⟨(R u91 Z1384 91),(R (R Z4754 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2403,Z5443,Z2403,Z2403⟩,⟨(R u57 Z3106 57),Z6783,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨Z35,Z3297,(R (R Z7022 u46 46) u110 110),Z35⟩,⟨Z931,Z4180,Z931,Z931⟩,⟨Z1542,(R (R (R Z4849 u8 8) u36 36) u72 72),Z1542,Z1542⟩,⟨(R u116 Z2674 116),Z5860,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3509,(R (R Z7387 u46 46) u110 110),(R (R Z322 u5 5) u8 8)⟩,⟨Z1107,Z4406,Z1107,Z1107⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5032,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2811,Z6276,Z2811,Z2811⟩⟩,⟨⟨Z618,Z3754,Z7633,Z618⟩,⟨(R Z1224 u8 8),Z4644,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u121 Z2109 121),Z5191,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2934 121),Z6566,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z774,(R (R Z3988 u8 8) u72 72),Z774,Z774⟩,⟨(R u27 Z1401 27),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2432 u103 103),Z5480,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3160,Z6829,Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3313,Z7081,(R u65 Z71 65)⟩,⟨(R u91 Z980 91),Z4240,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u27 Z1564 27),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2690 116),Z5986,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3563,Z7431,(R u65 Z450 65)⟩,⟨Z1140,Z4470,Z1140,Z1140⟩,⟨(R Z1787 u36 36),Z5082,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2845,Z6332,Z2845,Z2845⟩⟩,⟨⟨Z670,Z3813,(R (R Z7691 u46 46) u110 110),Z670⟩,⟨(R Z1252 u72 72),Z4704,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2221 u108 108),Z5312,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2951 57),(R (R Z6666 u46 46) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4020 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u21 Z1455 21),(R (R Z4795 u8 8) u72 72),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u121 Z2516 121),Z5529,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3206,Z6875,Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z139,Z3357,Z7135,Z139⟩,⟨Z1021,Z4288,Z1021,Z1021⟩,⟨Z1606,(R (R Z4887 u8 8) u72 72),Z1606,Z1606⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6054,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u74 Z508 74),Z3602,Z7460,(R u74 Z508 74)⟩,⟨Z1158,Z4532,Z1158,Z1158⟩,⟨(R u104 Z1857 104),Z5113,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2884 u40 40) u52 52),(R (R Z6380 u46 46) u110 110),(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩⟩,⟨⟨(R u74 Z714 74),Z3835,(R (R Z7757 u46 46) u110 110),(R u74 Z714 74)⟩,⟨Z1344,(R (R Z4737 u8 8) u72 72),Z1344,Z1344⟩,⟨(R u37 Z2290 37),Z5365,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2998,Z6726,Z2998,Z2998⟩⟩,⟨⟨(R Z829 u72 72),Z4062,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1504,(R (R Z4812 u8 8) u72 72),Z1504,Z1504⟩,⟨(R Z2567 u52 52),Z5607,(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3258,Z6947,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3279,Z6990,(R u65 Z23 65)⟩,⟨Z914,Z4142,Z914,Z914⟩,⟨Z1527,(R (R Z4835 u8 8) u72 72),Z1527,Z1527⟩,⟨Z2613,(R Z5785 u36 36),Z2613,Z2613⟩⟩,⟨⟨Z247,Z3449,Z7343,Z247⟩,⟨Z1095,Z4356,Z1095,Z1095⟩,⟨Z1648,Z4963,Z1648,Z1648⟩,⟨Z2786,Z6132,Z2786,Z2786⟩⟩,⟨⟨(R u44 Z574 44),Z3663,Z7528,(R u44 Z574 44)⟩,⟨Z1202,Z4596,Z1202,Z1202⟩,⟨(R u104 (R (R Z2058 u102 102) u103 103) 104),Z5169,(R u104 (R (R Z2058 u102 102) u103 103) 104),(R u104 (R (R Z2058 u102 102) u103 103) 104)⟩,⟨(R u116 (R u104 Z2904 104) 116),(R (R Z6512 u46 46) u110 110),(R u116 (R u104 Z2904 104) 116),(R u116 (R u104 Z2904 104) 116)⟩⟩,⟨⟨Z759,Z3881,Z7846,Z759⟩,⟨(R u91 Z1389 91),(R (R Z4760 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2409,Z5452,Z2409,Z2409⟩,⟨(R u57 Z3124 57),Z6794,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3301,Z7028,(R u1 Z41 1)⟩,⟨Z935,Z4194,Z935,Z935⟩,⟨Z1546,(R (R Z4853 u8 8) u72 72),Z1546,Z1546⟩,⟨(R u116 Z2678 116),Z5870,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨Z343,Z3517,Z7400,Z343⟩,⟨Z1111,Z4420,Z1111,Z1111⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5039,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2823,Z6296,Z2823,Z2823⟩⟩,⟨⟨(R Z639 u5 5),Z3764,Z7643,(R Z639 u5 5)⟩,⟨Z1229,Z4662,Z1229,Z1229⟩,⟨(R u44 Z2131 44),Z5211,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u121 Z2939 121),(R (R Z6579 u46 46) u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z780,(R (R Z3996 u8 8) u72 72),Z780,Z780⟩,⟨(R u91 Z1421 91),(R (R Z4780 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2441 44),Z5491,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3173,(R (R Z6842 u46 46) u110 110),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3317,Z7086,(R u1 Z91 1)⟩,⟨Z992,Z4248,Z992,Z992⟩,⟨(R u27 Z1571 27),(R (R Z4872 u8 8) u72 72),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2694 116),(R (R Z6006 u46 46) u110 110),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u74 Z492 74),Z3570,(R (R Z7438 u46 46) u110 110),(R u74 Z492 74)⟩,⟨(R Z1144 u85 85),Z4502,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1811,Z5090,Z1811,Z1811⟩,⟨(R Z2855 u103 103),Z6344,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z679,Z3820,Z7700,Z679⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4714,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2227 44),Z5326,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2955 57),Z6680,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z809,(R (R Z4030 u8 8) u72 72),Z809,Z809⟩,⟨Z1470,(R (R Z4799 u8 8) u72 72),Z1470,Z1470⟩,⟨(R u121 Z2529 121),Z5538,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R Z3210 u110 110),Z6900,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3375,(R (R Z7160 u46 46) u110 110),(R (R Z164 u8 8) u36 36)⟩,⟨Z1027,Z4304,Z1027,Z1027⟩,⟨Z1626,(R (R Z4892 u8 8) u72 72),Z1626,Z1626⟩,⟨(R u101 Z2734 101),Z6068,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z512,Z3615,(R (R Z7478 u46 46) u110 110),Z512⟩,⟨Z1167,Z4542,Z1167,Z1167⟩,⟨(R u37 Z1880 37),Z5127,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u104 Z2888 104),Z6398,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z726,Z3841,Z7766,Z726⟩,⟨(R u74 Z1352 74),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u101 Z2313 101),(R Z5374 u36 36),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6739,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4088,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1509,(R (R (R Z4816 u8 8) u36 36) u72 72),Z1509,Z1509⟩,⟨Z2573,Z5661,Z2573,Z2573⟩,⟨Z3263,(R (R Z6953 u46 46) u110 110),Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3268,Z6971,(R u1 Z5 1)⟩,⟨Z887,Z4100,Z887,Z887⟩,⟨Z1514,(R (R Z4821 u8 8) u72 72),Z1514,Z1514⟩,⟨(R u116 Z2580 116),Z5746,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨Z182,Z3384,(R (R Z7301 u46 46) u110 110),Z182⟩,⟨Z1032,Z4320,Z1032,Z1032⟩,⟨Z1632,(R (R Z4899 u8 8) u72 72),Z1632,Z1632⟩,⟨Z2754,Z6084,Z2754,Z2754⟩⟩,⟨⟨(R u91 Z541 91),Z3633,Z7488,(R u91 Z541 91)⟩,⟨Z1183,Z4552,Z1183,Z1183⟩,⟨(R u101 Z1901 101),Z5134,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u104 Z2893 104),Z6456,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z733,Z3861,(R (R Z7785 u46 46) u110 110),Z733⟩,⟨(R u27 Z1377 27),(R (R Z4747 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2325 u110 110),Z5401,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨Z3052,Z6770,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3284,Z6999,(R u65 Z28 65)⟩,⟨Z922,Z4158,Z922,Z922⟩,⟨Z1534,(R (R Z4842 u8 8) u72 72),Z1534,Z1534⟩,⟨(R u116 Z2624 116),Z5799,(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨(R Z294 u72 72),Z3471,(R (R Z7364 u46 46) u110 110),(R Z294 u72 72)⟩,⟨(R u21 Z1100 21),Z4368,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1653,(R Z5019 u36 36),Z1653,Z1653⟩,⟨Z2797,Z6158,Z2797,Z2797⟩⟩,⟨⟨(R u74 Z593 74),Z3710,(R (R Z7552 u46 46) u110 110),(R u74 Z593 74)⟩,⟨Z1210,Z4620,Z1210,Z1210⟩,⟨(R u57 Z2067 57),Z5180,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2923 57),(R (R Z6545 u46 46) u110 110),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z765,(R (R Z3974 u8 8) u72 72),Z765,Z765⟩,⟨Z1394,(R (R Z4765 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2418,(R Z5469 u36 36),Z2418,Z2418⟩,⟨(R u121 Z3142 121),Z6801,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3306,Z7058,(R u65 Z64 65)⟩,⟨(R u91 Z964 91),Z4212,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1551,(R (R Z4858 u8 8) u72 72),Z1551,Z1551⟩,⟨(R u116 Z2683 116),Z5946,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z406,Z3525,Z7409,Z406⟩,⟨Z1133,Z4444,Z1133,Z1133⟩,⟨(R Z1737 u38 38),Z5058,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2831,Z6310,Z2831,Z2831⟩⟩,⟨⟨Z645,Z3784,(R (R Z7654 u46 46) u110 110),Z645⟩,⟨Z1238,Z4672,Z1238,Z1238⟩,⟨Z2170,Z5233,Z2170,Z2170⟩,⟨(R u121 Z2944 121),(R (R Z6654 u46 46) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z793,(R (R Z4006 u8 8) u72 72),Z793,Z793⟩,⟨(R u91 Z1426 91),(R (R Z4785 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u104 Z2470 104),Z5508,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨(R Z3184 u46 46),(R (R Z6850 u46 46) u110 110),(R Z3184 u46 46),(R Z3184 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3327,(R (R Z7112 u46 46) u110 110),(R u65 Z117 65)⟩,⟨(R Z1011 u52 52),Z4258,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u91 Z1586 91),(R (R Z4879 u8 8) u72 72),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2699 116),Z6022,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u74 Z499 74),Z3589,Z7448,(R u74 Z499 74)⟩,⟨(R u21 Z1149 21),(R Z4514 u36 36),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u104 Z1845 104),Z5096,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2861,Z6358,Z2861,Z2861⟩⟩,⟨⟨Z700,Z3825,(R (R Z7722 u46 46) u110 110),Z700⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4726,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2236 44),Z5340,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2976 121),Z6708,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z819,(R (R Z4040 u8 8) u72 72),Z819,Z819⟩,⟨Z1496,(R (R Z4805 u8 8) u72 72),Z1496,Z1496⟩,⟨Z2551,Z5578,Z2551,Z2551⟩,⟨Z3236,Z6932,Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3272,Z6977,(R u1 Z15 1)⟩,⟨Z901,Z4114,Z901,Z901⟩,⟨Z1518,(R (R Z4825 u8 8) u72 72),Z1518,Z1518⟩,⟨Z2584,Z5751,Z2584,Z2584⟩⟩,⟨⟨(R Z190 u72 72),Z3390,(R (R Z7314 u46 46) u110 110),(R Z190 u72 72)⟩,⟨Z1036,Z4328,Z1036,Z1036⟩,⟨Z1640,(R (R Z4903 u8 8) u72 72),Z1640,Z1640⟩,⟨Z2771,Z6098,Z2771,Z2771⟩⟩,⟨⟨(R u91 Z550 91),Z3642,Z7509,(R u91 Z550 91)⟩,⟨(R Z1195 u85 85),(R Z4568 u36 36),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1969 37),Z5146,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u116 (R u104 Z2897 104) 116),(R (R Z6472 u46 46) u110 110),(R u116 (R u104 Z2897 104) 116),(R u116 (R u104 Z2897 104) 116)⟩⟩,⟨⟨Z747,Z3868,Z7796,Z747⟩,⟨(R u91 Z1381 91),(R (R Z4751 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2392,Z5431,Z2392,Z2392⟩,⟨(R u116 Z3096 116),Z6778,(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3294,Z7006,(R u65 Z32 65)⟩,⟨Z927,Z4168,Z927,Z927⟩,⟨Z1539,(R (R Z4846 u8 8) u72 72),Z1539,Z1539⟩,⟨Z2632,Z5834,Z2632,Z2632⟩⟩,⟨⟨Z300,Z3491,(R (R Z7383 u46 46) u110 110),Z300⟩,⟨(R u21 Z1104 21),Z4388,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1657,Z5026,Z1657,Z1657⟩,⟨(R Z2804 u102 102),Z6256,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u74 Z605 74),Z3750,Z7558,(R u74 Z605 74)⟩,⟨Z1219,Z4636,Z1219,Z1219⟩,⟨(R u121 Z2100 121),Z5188,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2931 121),Z6552,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z771,(R (R Z3982 u8 8) u72 72),Z771,Z771⟩,⟨(R u27 Z1398 27),(R (R Z4769 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2427,Z5474,Z2427,Z2427⟩,⟨(R u121 Z3150 121),Z6824,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3310,Z7071,(R u65 Z68 65)⟩,⟨(R u91 Z973 91),Z4222,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u27 Z1558 27),(R (R (R Z4864 u8 8) u36 36) u72 72),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2687 116),Z5973,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3547,Z7425,(R u74 (R u65 Z437 65) 74)⟩,⟨Z1137,Z4460,Z1137,Z1137⟩,⟨(R Z1763 u102 102),Z5072,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2837,(R (R Z6326 u46 46) u110 110),Z2837,Z2837⟩⟩,⟨⟨Z665,Z3792,(R (R Z7677 u46 46) u110 110),Z665⟩,⟨Z1249,Z4692,Z1249,Z1249⟩,⟨(R Z2217 u108 108),Z5288,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2948 57),(R (R Z6663 u46 46) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z800,(R (R Z4014 u8 8) u72 72),Z800,Z800⟩,⟨(R u91 Z1430 91),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2488,Z5519,Z2488,Z2488⟩,⟨Z3199,(R (R Z6871 u46 46) u110 110),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3352,(R (R Z7122 u46 46) u110 110),(R u65 Z127 65)⟩,⟨Z1016,(R Z4276 u36 36),Z1016,Z1016⟩,⟨(R u91 Z1596 91),(R (R Z4883 u8 8) u72 72),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u37 Z2712 37),Z6044,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u74 Z504 74),Z3596,(R (R Z7455 u46 46) u110 110),(R u74 Z504 74)⟩,⟨Z1154,Z4524,Z1154,Z1154⟩,⟨(R u104 Z1851 104),Z5101,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2880 u40 40) u52 52),Z6366,(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩⟩,⟨⟨(R u74 Z708 74),Z3830,Z7740,(R u74 Z708 74)⟩,⟨Z1329,(R (R Z4733 u8 8) u72 72),Z1329,Z1329⟩,⟨(R u44 (R Z2248 u36 36) 44),Z5354,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2980 121),Z6720,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z826,(R (R Z4048 u8 8) u72 72),Z826,Z826⟩,⟨Z1501,(R (R Z4809 u8 8) u72 72),Z1501,Z1501⟩,⟨(R Z2562 u52 52),Z5596,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3247,Z6943,Z3247,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3276,Z6983,(R u65 Z20 65)⟩,⟨Z910,Z4130,Z910,Z910⟩,⟨Z1524,(R (R Z4829 u8 8) u72 72),Z1524,Z1524⟩,⟨Z2592,(R Z5770 u36 36),Z2592,Z2592⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3445,(R (R Z7337 u46 46) u110 110),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4348,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1644,Z4957,Z1644,Z1644⟩,⟨Z2781,Z6122,Z2781,Z2781⟩⟩,⟨⟨(R u91 Z558 91),Z3649,Z7520,(R u91 Z558 91)⟩,⟨Z1199,(R Z4584 u36 36),Z1199,Z1199⟩,⟨(R u37 Z1973 37),Z5162,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u104 Z2901 104),Z6496,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨Z754,Z3876,(R (R Z7840 u46 46) u110 110),Z754⟩,⟨(R u91 Z1385 91),(R (R Z4757 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2404,Z5445,Z2404,Z2404⟩,⟨(R u57 Z3112 57),(R (R Z6787 u46 46) u110 110),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3298,(R (R Z7024 u46 46) u110 110),(R u1 Z36 1)⟩,⟨Z932,Z4182,Z932,Z932⟩,⟨Z1543,(R (R Z4850 u8 8) u72 72),Z1543,Z1543⟩,⟨(R u116 Z2675 116),Z5861,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3510,Z7389,(R (R Z323 u5 5) u8 8)⟩,⟨Z1108,Z4408,Z1108,Z1108⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5033,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2813,Z6293,Z2813,Z2813⟩⟩,⟨⟨Z621,Z3756,(R (R Z7637 u46 46) u110 110),Z621⟩,⟨(R Z1225 u8 8),Z4648,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2112,Z5192,Z2112,Z2112⟩,⟨(R u121 Z2935 121),Z6568,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z775,(R (R Z3990 u8 8) u72 72),Z775,Z775⟩,⟨(R u27 Z1402 27),(R (R Z4775 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2433 u103 103),Z5484,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3162,Z6830,Z3162,Z3162⟩⟩⟩,⟨⟨⟨Z88,Z3314,Z7083,Z88⟩,⟨(R u91 Z982 91),Z4242,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u27 Z1565 27),(R (R Z4868 u8 8) u72 72),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2691 116),Z5990,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u74 Z486 74),Z3564,Z7432,(R u74 Z486 74)⟩,⟨Z1141,Z4472,Z1141,Z1141⟩,⟨(R Z1788 u36 36),Z5086,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2847,Z6338,Z2847,Z2847⟩⟩,⟨⟨Z671,Z3814,Z7694,Z671⟩,⟨(R Z1253 u72 72),Z4708,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2222,Z5315,Z2222,Z2222⟩,⟨(R u57 Z2952 57),(R (R Z6667 u46 46) u110 110),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z804,(R (R Z4022 u8 8) u72 72),Z804,Z804⟩,⟨(R u21 Z1456 21),(R (R Z4796 u8 8) u72 72),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u121 Z2519 121),Z5530,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R Z3207 u110 110),Z6882,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨Z141,Z3359,Z7136,Z141⟩,⟨(R u116 Z1022 116),Z4292,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1620,(R (R Z4888 u8 8) u72 72),Z1620,Z1620⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6055,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u74 Z509 74),Z3603,(R (R Z7474 u46 46) u110 110),(R u74 Z509 74)⟩,⟨(R u21 Z1160 21),Z4536,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u116 Z1860 116),Z5115,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2885 u40 40) u52 52),Z6390,(R (R Z2885 u40 40) u52 52),(R (R Z2885 u40 40) u52 52)⟩⟩,⟨⟨(R Z721 u110 110),Z3837,(R (R Z7758 u46 46) u110 110),(R Z721 u110 110)⟩,⟨(R u74 Z1345 74),(R (R Z4738 u8 8) u72 72),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u37 Z2291 37),Z5370,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6730,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z830,Z4072,Z830,Z830⟩,⟨Z1505,(R (R Z4813 u8 8) u72 72),Z1505,Z1505⟩,⟨(R u116 Z2568 116),Z5654,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3259,Z6948,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3280,Z6992,(R u65 Z24 65)⟩,⟨Z916,Z4144,Z916,Z916⟩,⟨Z1528,(R (R Z4836 u8 8) u72 72),Z1528,Z1528⟩,⟨(R Z2616 u52 52),(R Z5786 u36 36),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3458,(R (R Z7347 u46 46) u110 110),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1096 21),Z4360,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1649,Z4988,Z1649,Z1649⟩,⟨Z2788,(R (R Z6145 u46 46) u110 110),Z2788,Z2788⟩⟩,⟨⟨(R u44 Z583 44),Z3665,Z7529,(R u44 Z583 44)⟩,⟨Z1203,Z4600,Z1203,Z1203⟩,⟨(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),Z5171,(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104)⟩,⟨(R u104 Z2905 104),Z6525,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨Z760,Z3882,Z7847,Z760⟩,⟨(R u91 Z1390 91),(R (R Z4761 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2411,Z5453,Z2411,Z2411⟩,⟨(R u121 Z3132 121),Z6795,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3302,Z7029,(R u1 Z42 1)⟩,⟨Z936,Z4198,Z936,Z936⟩,⟨Z1547,(R (R Z4854 u8 8) u72 72),Z1547,Z1547⟩,⟨(R u116 Z2679 116),Z5871,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3519,Z7402,(R (R Z348 u72 72) u103 103)⟩,⟨Z1112,Z4428,Z1112,Z1112⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5041,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2824,Z6305,Z2824,Z2824⟩⟩,⟨⟨(R Z640 u5 5),Z3775,(R (R Z7646 u46 46) u110 110),(R Z640 u5 5)⟩,⟨Z1231,Z4664,Z1231,Z1231⟩,⟨(R (R Z2142 u10 10) u46 46),(R Z5212 u36 36),(R (R Z2142 u10 10) u46 46),(R (R Z2142 u10 10) u46 46)⟩,⟨(R u121 Z2940 121),(R (R Z6580 u46 46) u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z783,(R (R Z3998 u8 8) u72 72),Z783,Z783⟩,⟨(R u91 Z1422 91),(R (R Z4781 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2442 44),Z5500,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R Z3179 u46 46),Z6843,(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3319,(R (R Z7089 u46 46) u110 110),(R u1 Z92 1)⟩,⟨Z995,Z4250,Z995,Z995⟩,⟨(R u27 Z1572 27),(R (R Z4873 u8 8) u72 72),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2695 116),(R (R Z6007 u46 46) u110 110),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u74 Z495 74),Z3572,Z7441,(R u74 Z495 74)⟩,⟨(R Z1145 u85 85),Z4504,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z1812 u103 103),Z5091,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2856 u103 103),Z6346,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z685,Z3821,Z7703,Z685⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4716,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2229 44),Z5327,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2956 57),Z6688,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z810,(R (R Z4032 u8 8) u72 72),Z810,Z810⟩,⟨Z1476,(R (R Z4801 u8 8) u72 72),Z1476,Z1476⟩,⟨(R u121 Z2532 121),Z5540,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3211,Z6920,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3376,(R (R Z7161 u46 46) u110 110),(R Z165 u36 36)⟩,⟨(R u116 Z1028 116),Z4308,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1627,(R (R Z4893 u8 8) u72 72),Z1627,Z1627⟩,⟨(R u101 Z2738 101),(R (R Z6077 u46 46) u110 110),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u27 Z515 27),Z3616,Z7480,(R u27 Z515 27)⟩,⟨Z1173,Z4544,Z1173,Z1173⟩,⟨(R u37 Z1885 37),(R Z5128 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2889,Z6399,Z2889,Z2889⟩⟩,⟨⟨Z727,Z3854,Z7767,Z727⟩,⟨(R u74 Z1353 74),(R (R Z4742 u8 8) u72 72),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u101 Z2316 101),(R Z5379 u36 36),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6742 u46 46) u110 110),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4090,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1510,(R (R Z4817 u8 8) u72 72),Z1510,Z1510⟩,⟨Z2574,Z5662,Z2574,Z2574⟩,⟨Z3264,Z6954,Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3269,Z6972,(R u1 Z6 1)⟩,⟨Z894,Z4108,Z894,Z894⟩,⟨Z1515,(R (R Z4822 u8 8) u72 72),Z1515,Z1515⟩,⟨(R u116 Z2581 116),Z5747,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z187,Z3385,Z7306,Z187⟩,⟨(R u116 Z1033 116),Z4322,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1634,(R (R Z4900 u8 8) u72 72),Z1634,Z1634⟩,⟨Z2764,Z6090,Z2764,Z2764⟩⟩,⟨⟨(R u91 Z544 91),Z3635,Z7501,(R u91 Z544 91)⟩,⟨Z1184,(R Z4556 u36 36),Z1184,Z1184⟩,⟨(R u101 Z1902 101),Z5135,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2894,(R (R Z6469 u46 46) u110 110),Z2894,Z2894⟩⟩,⟨⟨Z737,Z3862,(R (R Z7786 u46 46) u110 110),Z737⟩,⟨(R u91 Z1378 91),(R (R Z4748 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2382,Z5416,Z2382,Z2382⟩,⟨(R Z3074 u52 52),(R (R Z6773 u46 46) u110 110),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3291,Z7000,(R u65 Z29 65)⟩,⟨Z924,Z4160,Z924,Z924⟩,⟨Z1535,(R (R Z4843 u8 8) u72 72),Z1535,Z1535⟩,⟨(R u116 Z2626 116),Z5820,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3472,Z7365,(R (R Z295 u72 72) u102 102)⟩,⟨(R u21 Z1101 21),Z4376,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1654,(R Z5020 u36 36),Z1654,Z1654⟩,⟨(R Z2800 u102 102),Z6162,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z596,Z3727,(R (R Z7554 u46 46) u110 110),Z596⟩,⟨Z1212,Z4622,Z1212,Z1212⟩,⟨(R u57 Z2074 57),Z5181,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2927 57),(R (R Z6546 u46 46) u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z766,(R (R Z3976 u8 8) u72 72),Z766,Z766⟩,⟨(R u27 Z1395 27),(R (R Z4766 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2420,(R Z5470 u36 36),Z2420,Z2420⟩,⟨(R u121 Z3143 121),Z6804,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3307,(R (R Z7062 u46 46) u110 110),(R u65 Z65 65)⟩,⟨(R u91 Z967 91),(R Z4214 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1552,(R (R (R Z4860 u8 8) u36 36) u72 72),Z1552,Z1552⟩,⟨(R u116 Z2684 116),Z5954,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3539,Z7410,(R u1 Z424 1)⟩,⟨Z1134,Z4448,Z1134,Z1134⟩,⟨(R Z1760 u102 102),Z5065,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2832,Z6312,Z2832,Z2832⟩⟩,⟨⟨Z647,Z3786,(R (R Z7673 u46 46) u110 110),Z647⟩,⟨Z1242,Z4680,Z1242,Z1242⟩,⟨(R u44 Z2175 44),(R Z5258 u36 36),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2945 121),(R (R Z6656 u46 46) u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z796,(R (R Z4008 u8 8) u72 72),Z796,Z796⟩,⟨(R u91 Z1427 91),(R (R Z4786 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2471,Z5509,Z2471,Z2471⟩,⟨Z3186,Z6851,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3339,Z7113,(R u65 Z118 65)⟩,⟨(R Z1013 u52 52),Z4260,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u91 Z1590 91),(R (R Z4880 u8 8) u72 72),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2700,Z6026,Z2700,Z2700⟩⟩,⟨⟨(R u74 Z501 74),Z3591,Z7450,(R u74 Z501 74)⟩,⟨(R u21 Z1150 21),(R Z4516 u36 36),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u116 Z1847 116),Z5098,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2863,Z6359,Z2863,Z2863⟩⟩,⟨⟨(R u74 Z702 74),Z3826,(R (R Z7735 u46 46) u110 110),(R u74 Z702 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4728,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2239 44),Z5341,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2977 121),Z6710,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z822,(R (R Z4042 u8 8) u72 72),Z822,Z822⟩,⟨(R Z1498 u85 85),(R (R Z4806 u8 8) u72 72),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2558,Z5579,Z2558,Z2558⟩,⟨Z3239,Z6934,Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3273,Z6979,(R u1 Z17 1)⟩,⟨Z904,Z4122,Z904,Z904⟩,⟨Z1519,(R (R Z4826 u8 8) u72 72),Z1519,Z1519⟩,⟨Z2585,Z5752,Z2585,Z2585⟩⟩,⟨⟨Z191,Z3403,Z7317,Z191⟩,⟨(R u21 Z1044 21),(R Z4332 u36 36),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1641,Z4926,Z1641,Z1641⟩,⟨(R Z2776 u38 38),Z6100,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u91 Z554 91),Z3644,Z7512,(R u91 Z554 91)⟩,⟨(R Z1196 u85 85),(R Z4572 u36 36),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1970 37),(R Z5151 u36 36),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u116 Z2898 116),Z6482,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z751,Z3873,(R (R Z7834 u46 46) u110 110),Z751⟩,⟨(R u91 Z1382 91),(R (R Z4752 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2398,Z5432,Z2398,Z2398⟩,⟨(R Z3101 u108 108),Z6779,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3295,Z7007,(R u65 Z33 65)⟩,⟨Z929,Z4174,Z929,Z929⟩,⟨Z1540,(R (R Z4847 u8 8) u72 72),Z1540,Z1540⟩,⟨Z2639,Z5840,Z2639,Z2639⟩⟩,⟨⟨Z317,Z3495,(R (R Z7385 u46 46) u110 110),Z317⟩,⟨(R u21 Z1105 21),Z4392,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1658,Z5028,Z1658,Z1658⟩,⟨(R Z2805 u102 102),(R (R Z6269 u46 46) u110 110),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z608,Z3752,Z7559,Z608⟩,⟨(R Z1222 u8 8),Z4638,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u121 Z2102 121),Z5189,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2932 121),Z6562,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z772,(R (R Z3984 u8 8) u72 72),Z772,Z772⟩,⟨(R u27 Z1399 27),(R (R Z4770 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2429 u103 103),Z5478,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3155,Z6826,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3311,Z7072,(R u74 (R u65 Z69 65) 74)⟩,⟨(R u91 Z977 91),Z4226,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u27 Z1559 27),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2688 116),Z5974,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3550,(R (R Z7428 u46 46) u110 110),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1138,Z4464,Z1138,Z1138⟩,⟨Z1765,Z5073,Z1765,Z1765⟩,⟨Z2839,(R (R Z6327 u46 46) u110 110),Z2839,Z2839⟩⟩,⟨⟨Z666,Z3810,Z7679,Z666⟩,⟨(R Z1250 u72 72),Z4696,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2219 u108 108),Z5305,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2949 57),(R (R Z6664 u46 46) u110 110),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4016 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1446,(R (R Z4791 u8 8) u72 72),Z1446,Z1446⟩,⟨(R u57 Z2490 57),Z5521,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3202,(R (R Z6872 u46 46) u110 110),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3353,(R (R Z7131 u46 46) u110 110),(R u65 Z129 65)⟩,⟨Z1018,Z4280,Z1018,Z1018⟩,⟨(R u91 Z1597 91),(R (R Z4885 u8 8) u72 72),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 Z2714 37),Z6046,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u74 Z506 74),Z3598,Z7458,(R u74 Z506 74)⟩,⟨Z1155,Z4526,Z1155,Z1155⟩,⟨(R u116 Z1854 116),(R Z5105 u36 36),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2881 u52 52),(R (R Z6377 u46 46) u110 110),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u74 Z709 74),Z3832,(R (R Z7754 u46 46) u110 110),(R u74 Z709 74)⟩,⟨(R Z1330 u10 10),(R (R Z4735 u8 8) u72 72),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2276,Z5361,Z2276,Z2276⟩,⟨(R u121 Z2981 121),Z6722,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z827 u72 72),Z4054,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1502,(R (R Z4810 u8 8) u72 72),Z1502,Z1502⟩,⟨(R Z2563 u52 52),Z5605,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3251,Z6944,Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3277,(R (R Z6986 u46 46) u110 110),(R u65 Z21 65)⟩,⟨Z911,Z4136,Z911,Z911⟩,⟨Z1525,(R (R Z4833 u8 8) u72 72),Z1525,Z1525⟩,⟨Z2594,(R Z5771 u36 36),Z2594,Z2594⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3446,Z7338,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4352,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1646,Z4958,Z1646,Z1646⟩,⟨Z2783,Z6126,Z2783,Z2783⟩⟩,⟨⟨Z565,Z3651,Z7522,Z565⟩,⟨(R Z1200 u85 85),(R Z4588 u36 36),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1974 37),Z5163,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u116 (R u104 Z2902 104) 116),(R (R Z6509 u46 46) u110 110),(R u116 (R u104 Z2902 104) 116),(R u116 (R u104 Z2902 104) 116)⟩⟩,⟨⟨Z755,Z3879,(R (R Z7841 u46 46) u110 110),Z755⟩,⟨(R u91 Z1387 91),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2406,Z5446,Z2406,Z2406⟩,⟨(R u57 Z3117 57),Z6790,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3299,(R (R Z7025 u46 46) u110 110),(R u1 Z38 1)⟩,⟨Z933,Z4184,Z933,Z933⟩,⟨Z1544,(R (R Z4851 u8 8) u72 72),Z1544,Z1544⟩,⟨(R u116 Z2676 116),Z5862,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3512,Z7390,(R (R Z324 u5 5) u8 8)⟩,⟨Z1109,Z4412,Z1109,Z1109⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5035,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2815,Z6294,Z2815,Z2815⟩⟩,⟨⟨Z622,Z3757,Z7638,Z622⟩,⟨(R Z1227 u8 8),Z4652,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2117,Z5193,Z2117,Z2117⟩,⟨(R u121 Z2936 121),(R (R Z6577 u46 46) u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z776,(R (R Z3992 u8 8) u72 72),Z776,Z776⟩,⟨(R u27 Z1403 27),(R (R Z4776 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2434 u103 103),Z5485,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3167,(R (R Z6833 u46 46) u110 110),Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3315,Z7084,(R u1 Z89 1)⟩,⟨Z985,Z4244,Z985,Z985⟩,⟨(R u27 Z1566 27),(R (R Z4869 u8 8) u72 72),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2692 116),Z5992,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u74 Z488 74),Z3566,Z7434,(R u74 Z488 74)⟩,⟨(R Z1142 u85 85),(R Z4476 u36 36),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z1789 u36 36),Z5088,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2850,Z6340,Z2850,Z2850⟩⟩,⟨⟨Z673,Z3816,Z7695,Z673⟩,⟨Z1254,Z4710,Z1254,Z1254⟩,⟨(R u44 Z2224 44),Z5318,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2953 57),(R (R Z6668 u46 46) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z806,(R (R Z4024 u8 8) u72 72),Z806,Z806⟩,⟨(R u21 Z1461 21),(R (R Z4797 u8 8) u72 72),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u121 Z2523 121),(R Z5532 u36 36),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R Z3208 u110 110),Z6889,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3372,(R (R Z7139 u46 46) u110 110),(R Z162 u8 8)⟩,⟨(R u116 Z1025 116),Z4298,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1621,(R (R Z4889 u8 8) u72 72),Z1621,Z1621⟩,⟨(R u101 Z2729 101),Z6062,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u74 Z510 74),Z3613,(R (R Z7476 u46 46) u110 110),(R u74 Z510 74)⟩,⟨(R u21 Z1162 21),Z4538,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u116 (R u104 Z1863 104) 116),Z5116,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u116 Z2886 116),Z6394,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z724,Z3839,Z7760,Z724⟩,⟨(R u74 Z1347 74),(R (R Z4739 u8 8) u72 72),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u37 Z2294 37),Z5371,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6734,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4078,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1507,(R (R Z4814 u8 8) u72 72),Z1507,Z1507⟩,⟨(R u116 Z2570 116),Z5657,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3260,Z6949,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3281,(R (R Z6995 u46 46) u110 110),(R u65 Z25 65)⟩,⟨Z918,Z4148,Z918,Z918⟩,⟨Z1529,(R (R Z4837 u8 8) u72 72),Z1529,Z1529⟩,⟨(R Z2618 u52 52),(R Z5788 u36 36),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3465,Z7353,(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1097 21),Z4362,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1650,Z4991,Z1650,Z1650⟩,⟨Z2790,(R (R Z6146 u46 46) u110 110),Z2790,Z2790⟩⟩,⟨⟨(R u44 Z584 44),Z3666,Z7530,(R u44 Z584 44)⟩,⟨Z1205,Z4608,Z1205,Z1205⟩,⟨(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),Z5175,(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104)⟩,⟨(R u57 Z2915 57),Z6526,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z761,Z3883,Z7852,Z761⟩,⟨(R u91 Z1391 91),(R (R Z4762 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2412,Z5462,Z2412,Z2412⟩,⟨(R u121 Z3136 121),Z6796,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3303,Z7030,(R u1 Z45 1)⟩,⟨(R u27 Z941 27),Z4202,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1548,(R (R Z4855 u8 8) u72 72),Z1548,Z1548⟩,⟨(R u116 Z2680 116),Z5894,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3521,(R (R Z7405 u46 46) u110 110),(R (R Z349 u72 72) u103 103)⟩,⟨Z1114,(R Z4432 u36 36),Z1114,Z1114⟩,⟨Z1712,Z5053,Z1712,Z1712⟩,⟨Z2828,Z6306,Z2828,Z2828⟩⟩,⟨⟨(R Z642 u5 5),Z3776,Z7647,(R Z642 u5 5)⟩,⟨Z1232,Z4666,Z1232,Z1232⟩,⟨(R u74 Z2152 74),Z5213,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2941 121),Z6590,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z784,(R (R Z4000 u8 8) u72 72),Z784,Z784⟩,⟨(R u91 Z1423 91),(R (R Z4782 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2454 44),Z5505,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3180,Z6845,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3321,Z7090,(R u1 Z101 1)⟩,⟨Z1001,Z4252,Z1001,Z1001⟩,⟨(R u91 Z1580 91),(R (R Z4874 u8 8) u72 72),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2696 116),(R (R Z6008 u46 46) u110 110),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u74 Z496 74),Z3574,Z7442,(R u74 Z496 74)⟩,⟨(R Z1146 u85 85),Z4506,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z1813 u103 103),(R Z5092 u36 36),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2857 u103 103),Z6348,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R (R Z694 u10 10) u46 46),Z3822,(R (R Z7718 u46 46) u110 110),(R (R Z694 u10 10) u46 46)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4720,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2230 44),Z5329,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2973 121),Z6702,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z813,(R (R Z4034 u8 8) u72 72),Z813,Z813⟩,⟨Z1483,(R (R Z4802 u8 8) u72 72),Z1483,Z1483⟩,⟨Z2537,(R Z5544 u36 36),Z2537,Z2537⟩,⟨Z3219,(R (R Z6926 u46 46) u110 110),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3378,(R (R Z7162 u46 46) u110 110),(R (R Z166 u8 8) u36 36)⟩,⟨Z1029,Z4312,Z1029,Z1029⟩,⟨Z1628,(R (R Z4895 u8 8) u72 72),Z1628,Z1628⟩,⟨(R u101 Z2740 101),(R (R Z6078 u46 46) u110 110),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3619,Z7481,(R u27 Z518 27)⟩,⟨Z1180,Z4546,Z1180,Z1180⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5129,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u116 Z2890 116),Z6400,(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨Z728,Z3858,Z7768,Z728⟩,⟨Z1355,(R (R Z4743 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u101 Z2317 101),(R Z5380 u36 36),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6743,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4092,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1511,(R (R Z4818 u8 8) u72 72),Z1511,Z1511⟩,⟨Z2577,Z5677,Z2577,Z2577⟩,⟨Z3265,Z6956,Z3265,Z3265⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3270,Z6973,(R u1 Z9 1)⟩,⟨Z896,Z4110,Z896,Z896⟩,⟨Z1516,(R (R Z4823 u8 8) u72 72),Z1516,Z1516⟩,⟨(R u116 Z2582 116),Z5748,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R Z188 u72 72),Z3386,Z7308,(R Z188 u72 72)⟩,⟨(R u116 Z1034 116),Z4324,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1635,(R (R Z4901 u8 8) u72 72),Z1635,Z1635⟩,⟨Z2766,Z6094,Z2766,Z2766⟩⟩,⟨⟨(R u91 Z546 91),Z3639,Z7502,(R u91 Z546 91)⟩,⟨Z1193,(R Z4560 u36 36),Z1193,Z1193⟩,⟨(R u101 Z1903 101),Z5136,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u104 Z2895 104),(R (R Z6470 u46 46) u110 110),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z739,Z3864,Z7788,Z739⟩,⟨(R u91 Z1379 91),(R (R Z4749 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2388,(R Z5421 u36 36),Z2388,Z2388⟩,⟨(R u116 Z3089 116),Z6774,(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3292,(R (R Z7003 u46 46) u110 110),(R u65 Z30 65)⟩,⟨Z925,Z4162,Z925,Z925⟩,⟨Z1537,(R (R Z4844 u8 8) u72 72),Z1537,Z1537⟩,⟨(R u116 Z2627 116),Z5822,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3473,Z7367,(R (R Z296 u72 72) u102 102)⟩,⟨(R u21 Z1102 21),Z4380,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1655,Z5021,Z1655,Z1655⟩,⟨(R Z2802 u102 102),Z6166,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u74 Z602 74),Z3729,(R (R Z7555 u46 46) u110 110),(R u74 Z602 74)⟩,⟨Z1214,Z4624,Z1214,Z1214⟩,⟨(R u121 Z2093 121),Z5182,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2929 57),(R (R Z6547 u46 46) u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z768,(R (R Z3978 u8 8) u72 72),Z768,Z768⟩,⟨(R u27 Z1396 27),(R (R Z4767 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2421,(R Z5472 u36 36),Z2421,Z2421⟩,⟨(R u121 Z3144 121),Z6819,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3308,Z7068,(R u74 (R u65 Z66 65) 74)⟩,⟨(R u91 Z970 91),(R Z4216 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1553,(R (R (R Z4861 u8 8) u36 36) u72 72),Z1553,Z1553⟩,⟨(R u116 Z2685 116),Z5958,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R Z429 u10 10),Z3545,Z7423,(R Z429 u10 10)⟩,⟨Z1135,Z4452,Z1135,Z1135⟩,⟨(R Z1761 u102 102),Z5066,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2834,Z6316,Z2834,Z2834⟩⟩,⟨⟨Z648,Z3787,(R (R Z7675 u46 46) u110 110),Z648⟩,⟨Z1245,Z4684,Z1245,Z1245⟩,⟨Z2207,(R Z5269 u36 36),Z2207,Z2207⟩,⟨Z2946,(R (R Z6661 u46 46) u110 110),Z2946,Z2946⟩⟩,⟨⟨(R Z798 u8 8),(R (R (R Z4010 u8 8) u36 36) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1428 91),(R (R Z4787 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u104 Z2481 104),Z5510,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3193,Z6853,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3341,Z7118,(R u65 Z125 65)⟩,⟨(R Z1014 u52 52),Z4264,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u91 Z1591 91),(R (R Z4881 u8 8) u72 72),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u37 Z2703 37),Z6030,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u74 Z502 74),Z3593,Z7451,(R u74 Z502 74)⟩,⟨(R u21 Z1151 21),Z4520,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1848,Z5099,Z1848,Z1848⟩,⟨Z2868,Z6362,Z2868,Z2868⟩⟩,⟨⟨(R u74 Z703 74),Z3828,Z7736,(R u74 Z703 74)⟩,⟨Z1307,Z4730,Z1307,Z1307⟩,⟨(R u44 Z2242 44),Z5350,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2978 121),Z6713,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4044 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1499 u85 85),(R (R Z4807 u8 8) u72 72),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2560,Z5584,Z2560,Z2560⟩,⟨Z3245,Z6937,Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3274,Z6980,(R (R u1 Z18 1) u5 5)⟩,⟨Z906,Z4126,Z906,Z906⟩,⟨Z1520,(R (R Z4827 u8 8) u72 72),Z1520,Z1520⟩,⟨Z2586,(R Z5764 u36 36),Z2586,Z2586⟩⟩,⟨⟨(R Z192 u72 72),Z3441,Z7332,(R Z192 u72 72)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4336,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1642,Z4948,Z1642,Z1642⟩,⟨(R Z2777 u38 38),Z6112,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u91 Z555 91),Z3645,(R (R Z7516 u46 46) u110 110),(R u91 Z555 91)⟩,⟨(R Z1197 u85 85),(R Z4576 u36 36),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1971 37),(R Z5155 u36 36),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u104 Z2899 104),Z6486,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z752,Z3874,(R (R Z7835 u46 46) u110 110),Z752⟩,⟨(R u91 Z1383 91),(R (R Z4753 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2401,Z5441,Z2401,Z2401⟩,⟨Z3105,Z6782,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3296,Z7008,(R u65 Z34 65)⟩,⟨Z930,Z4178,Z930,Z930⟩,⟨Z1541,(R (R Z4848 u8 8) u72 72),Z1541,Z1541⟩,⟨Z2646,Z5847,Z2646,Z2646⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3508,(R (R Z7386 u46 46) u110 110),(R (R Z321 u5 5) u8 8)⟩,⟨Z1106,Z4404,Z1106,Z1106⟩,⟨Z1659,Z5029,Z1659,Z1659⟩,⟨Z2806,(R (R Z6272 u46 46) u110 110),Z2806,Z2806⟩⟩,⟨⟨(R Z616 u108 108),Z3753,Z7565,(R Z616 u108 108)⟩,⟨Z1223,Z4640,Z1223,Z1223⟩,⟨(R u121 Z2106 121),Z5190,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2933 121),Z6564,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z773,(R (R Z3986 u8 8) u72 72),Z773,Z773⟩,⟨(R u27 Z1400 27),(R (R Z4773 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2430 u103 103),Z5479,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3158,Z6827,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3312,(R (R Z7076 u46 46) u110 110),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u91 Z979 91),Z4238,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u27 Z1560 27),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2689 116),Z5981,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3551,Z7429,(R u65 Z443 65)⟩,⟨Z1139,Z4468,Z1139,Z1139⟩,⟨(R Z1786 u36 36),(R Z5078 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2841,(R (R Z6328 u46 46) u110 110),Z2841,Z2841⟩⟩,⟨⟨Z669,Z3811,Z7688,Z669⟩,⟨(R Z1251 u72 72),Z4700,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2220 u108 108),Z5308,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2950 57),(R (R Z6665 u46 46) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4018 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1447,(R (R Z4792 u8 8) u72 72),Z1447,Z1447⟩,⟨(R u57 Z2497 57),Z5528,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨(R Z3205 u110 110),(R (R Z6873 u46 46) u110 110),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3355,Z7132,(R u65 Z130 65)⟩,⟨(R u116 Z1019 116),Z4284,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u91 Z1598 91),(R (R Z4886 u8 8) u72 72),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6053,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u74 Z507 74),Z3599,Z7459,(R u74 Z507 74)⟩,⟨Z1157,Z4528,Z1157,Z1157⟩,⟨(R u116 (R u104 Z1856 104) 116),Z5109,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R (R Z2882 u40 40) u52 52),(R (R Z6378 u46 46) u110 110),(R (R Z2882 u40 40) u52 52),(R (R Z2882 u40 40) u52 52)⟩⟩,⟨⟨Z711,Z3833,(R (R Z7756 u46 46) u110 110),Z711⟩,⟨(R Z1331 u10 10),(R (R Z4736 u8 8) u72 72),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u37 Z2287 37),Z5364,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2982 121),(R (R Z6725 u46 46) u110 110),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z828 u72 72),Z4060,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1503,(R (R Z4811 u8 8) u72 72),Z1503,Z1503⟩,⟨(R Z2564 u52 52),Z5606,(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3257,Z6945,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3278,Z6989,(R u65 Z22 65)⟩,⟨Z913,Z4140,Z913,Z913⟩,⟨Z1526,(R (R Z4834 u8 8) u72 72),Z1526,Z1526⟩,⟨Z2606,(R Z5784 u36 36),Z2606,Z2606⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3447,Z7340,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4354,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1647,Z4959,Z1647,Z1647⟩,⟨Z2784,Z6130,Z2784,Z2784⟩⟩,⟨⟨Z570,Z3661,(R (R Z7525 u46 46) u110 110),Z570⟩,⟨Z1201,Z4592,Z1201,Z1201⟩,⟨(R u104 Z2054 104),Z5165,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u116 Z2903 116),(R (R Z6511 u46 46) u110 110),(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨Z758,Z3880,(R (R Z7842 u46 46) u110 110),Z758⟩,⟨(R u91 Z1388 91),(R (R Z4759 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2407,Z5451,Z2407,Z2407⟩,⟨(R u57 Z3118 57),Z6792,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3300,(R (R Z7026 u46 46) u110 110),(R u1 Z39 1)⟩,⟨Z934,Z4190,Z934,Z934⟩,⟨Z1545,(R (R Z4852 u8 8) u72 72),Z1545,Z1545⟩,⟨(R u116 Z2677 116),Z5869,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R Z326 u5 5),Z3515,Z7399,(R Z326 u5 5)⟩,⟨Z1110,Z4416,Z1110,Z1110⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5038,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2819,Z6295,Z2819,Z2819⟩⟩,⟨⟨Z628,Z3763,Z7640,Z628⟩,⟨Z1228,Z4660,Z1228,Z1228⟩,⟨(R u44 Z2119 44),Z5199,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2937 121),(R (R Z6578 u46 46) u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z777,(R (R Z3994 u8 8) u72 72),Z777,Z777⟩,⟨(R u27 Z1404 27),(R (R Z4777 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2435,Z5486,Z2435,Z2435⟩,⟨Z3171,Z6834,Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3316,Z7085,(R u1 Z90 1)⟩,⟨Z989,Z4246,Z989,Z989⟩,⟨(R u27 Z1570 27),(R (R Z4870 u8 8) u72 72),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2693 116),(R (R Z6005 u46 46) u110 110),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u74 Z491 74),Z3568,Z7435,(R u74 Z491 74)⟩,⟨(R Z1143 u85 85),Z4500,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1799,Z5089,Z1799,Z1799⟩,⟨(R Z2853 u103 103),Z6341,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z674,Z3817,(R (R Z7699 u46 46) u110 110),Z674⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4712,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2226 44),Z5325,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2954 57),(R (R Z6672 u46 46) u110 110),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z807,(R (R Z4028 u8 8) u72 72),Z807,Z807⟩,⟨(R u21 Z1467 21),(R (R Z4798 u8 8) u72 72),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u121 Z2525 121),Z5537,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R Z3209 u110 110),(R (R Z6895 u46 46) u110 110),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3373,(R (R Z7158 u46 46) u110 110),(R (R Z163 u8 8) u36 36)⟩,⟨Z1026,Z4300,Z1026,Z1026⟩,⟨Z1622,(R (R Z4891 u8 8) u72 72),Z1622,Z1622⟩,⟨(R u101 Z2732 101),Z6064,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u74 Z511 74),Z3614,(R (R Z7477 u46 46) u110 110),(R u74 Z511 74)⟩,⟨(R u21 Z1164 21),Z4540,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1879 37),Z5125,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2887,Z6397,Z2887,Z2887⟩⟩,⟨⟨Z725,Z3840,Z7761,Z725⟩,⟨(R u74 Z1350 74),(R (R Z4740 u8 8) u72 72),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2299 u46 46),Z5372,(R Z2299 u46 46),(R Z2299 u46 46)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6737,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4084 u36 36),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1508,(R (R Z4815 u8 8) u72 72),Z1508,Z1508⟩,⟨(R u116 Z2571 116),Z5660,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3262,Z6950,Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3282,Z6996,(R u65 Z26 65)⟩,⟨Z920,Z4154,Z920,Z920⟩,⟨Z1530,(R (R Z4838 u8 8) u72 72),Z1530,Z1530⟩,⟨(R u116 Z2621 116),Z5789,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3469,(R (R Z7356 u46 46) u110 110),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1098 21),Z4364,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1651,Z5005,Z1651,Z1651⟩,⟨Z2792,(R (R Z6147 u46 46) u110 110),Z2792,Z2792⟩⟩,⟨⟨(R u44 Z585 44),Z3668,(R (R Z7533 u46 46) u110 110),(R u44 Z585 44)⟩,⟨Z1206,Z4612,Z1206,Z1206⟩,⟨(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),Z5176,(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104)⟩,⟨(R u57 Z2916 57),Z6534,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z763,Z3884,Z763,Z763⟩,⟨(R u91 Z1392 91),(R (R Z4763 u8 8) u72 72),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2414,Z5463,Z2414,Z2414⟩,⟨(R u121 Z3137 121),Z6797,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3304,Z7036,(R u65 Z62 65)⟩,⟨(R u27 Z945 27),Z4206,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1549,(R (R Z4856 u8 8) u72 72),Z1549,Z1549⟩,⟨(R u116 Z2681 116),Z5898,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3522,Z7406,(R (R Z350 u72 72) u103 103)⟩,⟨Z1115,Z4436,Z1115,Z1115⟩,⟨(R (R Z1734 u36 36) u38 38),Z5055,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2829,Z6307,Z2829,Z2829⟩⟩,⟨⟨(R Z643 u5 5),Z3780,Z7649,(R Z643 u5 5)⟩,⟨Z1234,Z4668,Z1234,Z1234⟩,⟨(R u74 Z2163 74),Z5218,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2942 121),Z6594,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z787,(R (R Z4002 u8 8) u72 72),Z787,Z787⟩,⟨(R u91 Z1424 91),(R (R Z4783 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2459 u40 40) u46 46),Z5506,(R (R Z2459 u40 40) u46 46),(R (R Z2459 u40 40) u46 46)⟩,⟨(R Z3181 u46 46),Z6846,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3322,Z7107,(R u65 Z115 65)⟩,⟨Z1003,Z4254,Z1003,Z1003⟩,⟨(R u91 Z1584 91),(R (R Z4875 u8 8) u72 72),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2697 116),Z6018,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u74 Z497 74),Z3575,Z7444,(R u74 Z497 74)⟩,⟨Z1147,Z4508,Z1147,Z1147⟩,⟨(R Z1814 u103 103),Z5093,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2858 u103 103),Z6354,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u74 Z698 74),Z3823,(R (R Z7720 u46 46) u110 110),(R u74 Z698 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4722,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2233 44),Z5337,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2974 121),Z6704,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z815,(R (R Z4036 u8 8) u72 72),Z815,Z815⟩,⟨(R Z1494 u85 85),(R (R (R Z4803 u8 8) u36 36) u72 72),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2541,(R Z5547 u36 36),Z2541,Z2541⟩,⟨Z3233,Z6927,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3380,Z7295,(R (R Z167 u8 8) u36 36)⟩,⟨(R u116 Z1030 116),Z4314,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1630,(R (R Z4896 u8 8) u72 72),Z1630,Z1630⟩,⟨(R Z2748 u85 85),(R (R Z6079 u46 46) u110 110),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u27 Z522 27),Z3620,Z7486,(R u27 Z522 27)⟩,⟨Z1181,Z4548,Z1181,Z1181⟩,⟨(R u101 Z1898 101),Z5131,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u116 (R u104 Z2891 104) 116),Z6450,(R u116 (R u104 Z2891 104) 116),(R u116 (R u104 Z2891 104) 116)⟩⟩,⟨⟨Z729,Z3859,(R (R Z7782 u46 46) u110 110),Z729⟩,⟨(R u27 Z1362 27),(R (R Z4744 u8 8) u72 72),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u101 Z2320 101),(R Z5381 u36 36),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6747,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4094,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1512,(R (R Z4819 u8 8) u72 72),Z1512,Z1512⟩,⟨(R u116 Z2578 116),Z5703,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3266,Z6957,Z3266,Z3266⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37697 ok37697)
