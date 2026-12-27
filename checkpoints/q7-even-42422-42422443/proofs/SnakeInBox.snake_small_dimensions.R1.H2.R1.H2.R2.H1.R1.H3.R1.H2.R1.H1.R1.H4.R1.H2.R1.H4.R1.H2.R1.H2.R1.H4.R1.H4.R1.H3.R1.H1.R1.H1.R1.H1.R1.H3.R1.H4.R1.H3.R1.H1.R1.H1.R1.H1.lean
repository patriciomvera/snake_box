import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s28191 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539303) (lf 57349) (lf 57349)) (node (lf 99517145063587) (lf 138548935098396) (lf 99517145063587) (lf 99517145063587)) (node (lf 12819226783) (lf 9150548925446248644652) (lf 12819226783) (lf 12819226783)) (node (lf 1144046262788374702) (lf 130853695766576) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 110511187370119) (lf 15301959780) (lf 110511187370119) (lf 110511187370119)) (node (lf 4094009381) (lf 139650460008506) (lf 4094009381) (lf 4094009381)) (node (lf 13490512069) (lf 9445426594857286320136) (lf 13490512069) (lf 13490512069)) (lf 16980599019)) (node (node (lf 10268893319) (lf 783718703467708456) (lf 10268893319) (lf 10268893319)) (node (lf 11216124835161333661736) (lf 8855301930079440338968) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6376087579) (lf 108861046964236) (lf 6376087579) (lf 6376087579)) (lf 70926620958785)) (node (node (lf 88521357615255) (lf 1135023663659057236) (lf 88521357615255) (lf 88521357615255)) (node (lf 138001528627387) (lf 9298275991627431346204) (lf 138001528627387) (lf 138001528627387)) (node (lf 9003074083391570215076) (lf 8707863086577828479002) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457321))) (node (node (node (lf 1204363) (lf 3424627) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 102265856147496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 96718788228420168508112928) (lf 9298167918430513791028) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 17248952557) (lf 129754989428796) (lf 17248952557) (lf 17248952557))) (node (node (lf 147337511141389) (lf 109964250251288) (lf 147337511141389) (lf 147337511141389)) (node (lf 97318390243469) (lf 123159530176596) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302181903) (lf 9445624753240890982408) (lf 5302181903) (lf 5302181903)) (lf 14020102025498824900668)) (node (node (lf 12416458905) (lf 1080958477897957420) (lf 12416458905) (lf 12416458905)) (node (lf 1482805) (lf 9297915703657241051164) (lf 1482805) (lf 1482805)) (node (lf 123710025195679) (lf 6493974567954688507918) (lf 123710025195679) (lf 123710025195679)) (lf 141304224555201)) (node (node (lf 8191210140627843104918) (lf 1144037463741677664) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738221977645) (lf 9372080983420424912926) (lf 35738221977645) (lf 35738221977645)) (node (lf 8255299691) (lf 107762877497376) (lf 8255299691) (lf 8255299691)) (lf 3473717))) (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (node (lf 1384489) (lf 116559775957036) (lf 1384489) (lf 1384489)) (node (lf 141300197630113) (lf 9298239982621621616704) (lf 141300197630113) (lf 141300197630113)) (node (lf 2007157) (lf 122059079008326) (lf 2007157) (lf 2007157))) (node (node (lf 95668115988618) (lf 878304192388087836) (lf 95668115988618) (lf 95668115988618)) (node (lf 3288719375) (lf 139653010145376) (lf 3288719375) (lf 3288719375)) (node (lf 14698569875) (lf 84671790792716) (lf 14698569875) (lf 14698569875)) (lf 14093889002893577273406)) (node (node (lf 120409073901723) (lf 954865384912748602) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515687) (lf 7084387479601361141788) (lf 1515687) (lf 1515687)) (node (lf 1585337444088922144) (lf 122055320911886) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3383707)) (node (node (lf 10625756967207516209176) (lf 1144050657881211000) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139101174472885) (lf 9371810772940340330536) (lf 139101174472885) (lf 139101174472885)) (node (lf 13429788193594314407980) (lf 96768029491236) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3547567))) (node (node (node (lf 10134560903) (lf 11678081070) (lf 10134560903) (lf 10134560903)) (node (lf 6789194545579406164104) (lf 102266661453876) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 125908377215173) (lf 9372081019704308629600) (lf 125908377215173) (lf 125908377215173)) (node (lf 16980549813) (lf 130857722298476) (lf 16980549813) (lf 16980549813))) (node (node (lf 12147957893) (lf 774706006654812190) (lf 12147957893) (lf 12147957893)) (node (lf 1071953480082833550) (lf 9371648634557661675544) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 122060220711062) (lf 7231916387398939181068) (lf 122060220711062) (lf 122060220711062)) (lf 70927023841377)) (node (node (lf 12684861595) (lf 1135014321366990912) (lf 12684861595) (lf 12684861595)) (node (lf 12416622761) (lf 9150539909450900865052) (lf 12416622761) (lf 12416622761)) (node (lf 1876069) (lf 8191147086930162090010) (lf 1876069) (lf 1876069)) (lf 3260687)) (node (node (lf 1008911880453062808) (lf 138548666662936) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4362592303) (lf 9150422824656682041388) (lf 4362592303) (lf 4362592303)) (node (lf 1957999) (lf 8707863092075386617892) (lf 1957999) (lf 1957999)) (lf 3424597)))) (node (node (node (node (lf 286739) (lf 3309933) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 95668115193886) (lf 125906229436579) (lf 125906229436579)) (node (lf 1581121) (lf 9298167914032467279916) (lf 1581121) (lf 1581121)) (node (lf 62129856946225) (lf 129754184122416) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 756688309476966532) (lf 16107724912) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7315365933) (lf 123158187999296) (lf 7315365933) (lf 7315365933)) (node (lf 110514207752328) (lf 90169080578056) (lf 110514207752328) (lf 110514207752328)) (lf 17114816731)) (node (node (lf 10671546503) (lf 1026927928699289640) (lf 10671546503) (lf 10671546503)) (node (lf 106114751783081) (lf 9150539907251877609496) (lf 106114751783081) (lf 106114751783081)) (node (lf 14698569883) (lf 129751768203276) (lf 14698569883) (lf 14698569883)) (lf 141304359002305)) (node (node (lf 122606352326807) (lf 1080981571400237142) (lf 122606352326807) (lf 122606352326807)) (node (lf 1126004373065261210) (lf 900814494077648926) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1612345298024710182) (lf 90170691190816) (lf 1612345298024710182) (lf 1612345298024710182)) (lf 3260715))) (node (node (node (lf 1597587) (lf 3408249) (lf 1597587) (lf 1597587)) (node (lf 6912548903) (lf 117659019165736) (lf 6912548903) (lf 6912548903)) (node (lf 106115691323553) (lf 9298023806540972556346) (lf 106115691323553) (lf 106115691323553)) (node (lf 1153054011731837104) (lf 8191246189211708604484) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 94567463469188) (lf 1008889888743620632) (lf 94567463469188) (lf 94567463469188)) (node (lf 130304007577741) (lf 138552693194836) (lf 130304007577741) (lf 130304007577741)) (node (lf 16175079625) (lf 130851011411976) (lf 16175079625) (lf 16175079625)) (lf 141304224719037)) (node (node (lf 1269787) (lf 1144008872681259052) (lf 1269787) (lf 1269787)) (node (lf 1387172460663054372) (lf 7822194192156302082076) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 122610245099679) (lf 6493992582353198022670) (lf 122610245099679) (lf 122610245099679)) (lf 141303419248833)) (node (node (lf 1318945) (lf 1135032463510175844) (lf 1318945) (lf 1318945)) (node (lf 68723570810925) (lf 9150359772062875484200) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040960235) (lf 108862389141536) (lf 16040960235) (lf 16040960235)) (lf 3424567))) (node (node (node (lf 13221601413) (lf 3473791) (lf 13221601413) (lf 13221601413)) (node (lf 31339370061833) (lf 131952938975276) (lf 31339370061833) (lf 31339370061833)) (node (lf 9445602264933595480224) (lf 1144031966519083094) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8121131061) (lf 140750776959046) (lf 8121131061) (lf 8121131061))) (node (node (lf 1237139) (lf 954870333855924252) (lf 1237139) (lf 1237139)) (node (lf 7449468943) (lf 138553901154406) (lf 7449468943) (lf 7449468943)) (node (lf 7852433477) (lf 87970325725196) (lf 7852433477) (lf 7852433477)) (lf 141304358756543)) (node (node (lf 8043618171440365453450) (lf 109964048818240) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1368215) (lf 8412553052910864777244) (lf 1368215) (lf 1368215)) (node (lf 17248821409) (lf 130851414065166) (lf 17248821409) (lf 17248821409)) (lf 3260681)) (node (node (lf 106113677910169) (lf 86871619387416) (lf 106113677910169) (lf 106113677910169)) (node (lf 103915996946589) (lf 9371954888128416448552) (lf 103915996946589) (lf 103915996946589)) (node (lf 139104127639781) (lf 8707709969688055742500) (lf 139104127639781) (lf 139104127639781)) (lf 3293509))) (node (node (node (lf 11208351879) (lf 12483387450) (lf 11208351879) (lf 11208351879)) (node (lf 828759099802173576) (lf 131953475846196) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8412670170696942895236) (lf 9298276037806919712880) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2039929) (lf 130856782774366) (lf 2039929) (lf 2039929))) (node (node (lf 810733705035399300) (lf 864777999202385950) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 26941189365801) (lf 8855148807692109463576) (lf 26941189365801) (lf 26941189365801)) (node (lf 8120967255) (lf 8707655913298387664908) (lf 8120967255) (lf 8120967255)) (lf 70927023808577)) (node (node (lf 103914654638221) (lf 117661167542358) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953526425) (lf 9298122869240100470812) (lf 12953526425) (lf 12953526425)) (node (lf 13134604257418382426148) (lf 7305793443383040573466) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3162395)) (node (node (lf 811043) (lf 94568469331996) (lf 811043) (lf 811043)) (node (lf 4228341791) (lf 9150449846254446313516) (lf 4228341791) (lf 4228341791)) (node (lf 110620845065368920025317422) (lf 9445804912619148918820) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3244383)))) (node (node (node (node (lf 1138821) (lf 3309935) (lf 1138821) (lf 1138821)) (node (lf 125905424130181) (lf 123155906297886) (lf 125905424130181) (lf 125905424130181)) (node (lf 70922862567457) (lf 9298276000423524368428) (lf 70922862567457) (lf 70922862567457)) (node (lf 1657386792662171696) (lf 107764756545596) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 900812294652502150) (lf 16912449603) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 59926672416805) (lf 138551351017536) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794243) (lf 103363220307976) (lf 1794243) (lf 1794243)) (lf 9372081034554964132026)) (node (node (lf 1253401) (lf 783720902490964012) (lf 1253401) (lf 1253401)) (node (lf 132503030833321) (lf 6862900449926877265948) (lf 132503030833321) (lf 132503030833321)) (node (lf 69825498701911) (lf 8707863078881247084556) (lf 69825498701911) (lf 69825498701911)) (lf 141304358904033)) (node (node (lf 87421577519247) (lf 1144031962425442390) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738222026805) (lf 8855211861385427648542) (lf 35738222026805) (lf 35738222026805)) (node (lf 130857387704486) (lf 96767761055776) (lf 130857387704486) (lf 130857387704486)) (lf 3178801))) (node (node (node (lf 872488965) (lf 3539321) (lf 872488965) (lf 872488965)) (node (lf 11342766215) (lf 136350717116456) (lf 11342766215) (lf 11342766215)) (node (lf 106115557171361) (lf 1117002671636545600) (lf 106115557171361) (lf 106115557171361)) (node (lf 1666398940121808978) (lf 1605700) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 1216014782356905990) (lf 1116999920173121560) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 130304812884109) (lf 131955757547606) (lf 130304812884109) (lf 130304812884109)) (node (lf 1966304) (lf 9445732839631948070920) (lf 1966304) (lf 1966304)) (lf 9445872513900345131196)) (node (node (lf 10404369013426501156891) (lf 109964250480692) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12685058213) (lf 9150359765465805717532) (lf 12685058213) (lf 12685058213)) (node (lf 1008928926708973726) (lf 6936768483318561112078) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 9482770506746634698944)) (node (node (lf 53330676293663) (lf 1117024658312331376) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557187741) (lf 7822257249148155150376) (lf 106115557187741) (lf 106115557187741)) (node (lf 16846282987) (lf 129753110380576) (lf 16846282987) (lf 16846282987)) (lf 3391803))) (node (node (node (lf 1105927) (lf 10470121500) (lf 1105927) (lf 1105927)) (node (lf 10920724719606218129416) (lf 98967723868206) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 581699) (lf 9150593983432754987092) (lf 581699) (lf 581699)) (node (lf 7852564565) (lf 9445804931310846591046) (lf 7852564565) (lf 7852564565))) (node (node (lf 10537345171) (lf 1008913529384468508) (lf 10537345171) (lf 10537345171)) (node (lf 131403519221927) (lf 138555109113976) (lf 131403519221927) (lf 131403519221927)) (node (lf 134154714497220) (lf 6493992581253686394892) (lf 134154714497220) (lf 134154714497220)) (lf 1153061709118554334)) (node (node (lf 33537319477275) (lf 1008911878976176192) (lf 33537319477275) (lf 33537319477275)) (node (lf 3825639465) (lf 9371783744745506291740) (lf 3825639465) (lf 3825639465)) (node (lf 6778806307) (lf 87971265249306) (lf 6778806307) (lf 6778806307)) (lf 3195149)) (node (node (lf 123705863938201) (lf 105563317338136) (lf 123705863938201) (lf 123705863938201)) (node (lf 7084401006900703232156) (lf 9150368781461153497132) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 132507057823917) (lf 108862657576996) (lf 132507057823917) (lf 132507057823917)) (lf 3227975))) (node (node (node (lf 7305658333200028598407) (lf 1638539) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1342130966160048162) (lf 105565599039546) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 12027736546106338197510) (lf 76974940848136) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140754200461496) (lf 140753327095916) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 954862087519223940) (lf 1008893187278503966) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 62126769446959) (lf 7895981166252251250712) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510256153) (lf 103363488743436) (lf 6510256153) (lf 6510256153)) (lf 70926889590897)) (node (node (lf 18144022454287) (lf 136352865214584) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711622809) (lf 9371954881531346681884) (lf 16711622809) (lf 16711622809)) (node (lf 134706081079493) (lf 108861986488346) (lf 134706081079493) (lf 134706081079493)) (lf 3522845)) (node (node (lf 1351717) (lf 13423050780) (lf 1351717) (lf 1351717)) (node (lf 8523341855) (lf 1144024268058640428) (lf 8523341855) (lf 8523341855)) (node (lf 140203907735783) (lf 8707709976285125509168) (lf 140203907735783) (lf 140203907735783)) (lf 3539297)))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 1138823) (lf 1138823)) (node (lf 6641602578041397330052) (lf 139648580960286) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 96718788228421268288241712) (lf 8855274923874838855732) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 132507192107185) (lf 1540156) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1269899) (lf 702645114081869848) (lf 1269899) (lf 1269899)) (node (lf 33538124849165) (lf 16644636792) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925259) (lf 8781532959386884407304) (lf 1925259) (lf 1925259)) (lf 14020102025499227619436)) (node (node (lf 10805780631) (lf 864785695783780396) (lf 10805780631) (lf 10805780631)) (node (lf 1080961229026328744) (lf 9371657643955939688476) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 105784551419033653416149022) (lf 140746884644876) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224751841)) (node (node (lf 122606218043535) (lf 1117015865977405536) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570860085) (lf 900825489194090526) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925227) (lf 8781442900588476366880) (lf 1925227) (lf 1925227)) (lf 3326257))) (node (node (node (lf 4630618117) (lf 3391869) (lf 4630618117) (lf 4630618117)) (node (lf 11745419399) (lf 98967589650476) (lf 11745419399) (lf 11745419399)) (node (lf 141300197728417) (lf 9298167925027583557696) (lf 141300197728417) (lf 141300197728417)) (node (lf 2056419) (lf 122058944790596) (lf 2056419) (lf 2056419))) (node (node (lf 96217938911367) (lf 878294296783290396) (lf 96217938911367) (lf 96217938911367)) (node (lf 1062952877965025420) (lf 125359358771296) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14698586323) (lf 6493893502061884063756) (lf 14698586323) (lf 14698586323)) (lf 1153060609204256956)) (node (node (lf 120407194837147) (lf 1116999922052169780) (lf 120407194837147) (lf 120407194837147)) (node (lf 1098981675520925860) (lf 9297942725255005323292) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1843297) (lf 103363622961166) (lf 1843297) (lf 1843297)) (lf 3252619)) (node (node (lf 10625612834976808796184) (lf 1144046259834699888) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 103916399599773) (lf 7896071247040891846696) (lf 103916399599773) (lf 103916399599773)) (node (lf 62129722662957) (lf 129753110380576) (lf 62129722662957) (lf 62129722662957)) (lf 3375425))) (node (node (node (lf 4764803079) (lf 11275427880) (lf 4764803079) (lf 4764803079)) (node (lf 101716705222821) (lf 116559910174766) (lf 101716705222821) (lf 101716705222821)) (node (lf 1859779) (lf 9298240000213807661152) (lf 1859779) (lf 1859779)) (node (lf 16712114389) (lf 140752387571806) (lf 16712114389) (lf 16712114389))) (node (node (lf 14295670931) (lf 1116978478823964700) (lf 14295670931) (lf 14295670931)) (node (lf 131403384938639) (lf 7084252369413516525592) (lf 131403384938639) (lf 131403384938639)) (node (lf 118211661586583) (lf 90169349013516) (lf 118211661586583) (lf 118211661586583)) (lf 1148555359906676926)) (node (node (lf 10805813403) (lf 1080971125838446656) (lf 10805813403) (lf 10805813403)) (node (lf 8120705081) (lf 1026930676673052700) (lf 8120705081) (lf 8120705081)) (node (lf 15772475619) (lf 90170288537626) (lf 15772475619) (lf 15772475619)) (lf 3326221)) (node (node (lf 1008894837821505688) (lf 123155503644696) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 9298010295745849426076) (lf 9297969755648862617644) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1080994218402152620) (lf 129753378816036) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3195211))) (node (node (node (lf 1188972292462395396) (lf 14362435670) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 3288703013) (lf 125356808634426) (lf 3288703013) (lf 3288703013)) (node (lf 1035945575462789314) (lf 7231817306008113594376) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 8523849851)) (node (node (lf 5838675991) (lf 1134993976845107230) (lf 5838675991) (lf 5838675991)) (node (lf 62126769446953) (lf 9150359763266782461976) (lf 62126769446953) (lf 62126769446953)) (node (lf 1549304248956272664) (lf 107761535320076) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 70926889525313)) (node (node (lf 34636831121423) (lf 1008922874092453972) (lf 34636831121423) (lf 34636831121423)) (node (lf 4228341787) (lf 8855473069064303984668) (lf 4228341787) (lf 4228341787)) (node (lf 1099008066820260036) (lf 129752707727386) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3227941)) (node (node (lf 55528894341157) (lf 125354795368476) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114341567) (lf 9298113870836938735660) (lf 17114341567) (lf 17114341567)) (node (lf 140203773485231) (lf 108863462883376) (lf 140203773485231) (lf 140203773485231)) (lf 3359079))))) (node (node (node (node (node (lf 286725) (lf 3178861) (lf 286725) (lf 286725)) (node (lf 125905424130211) (lf 139648446742556) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114325167) (lf 9298122878036193493036) (lf 17114325167) (lf 17114325167)) (node (lf 1144046262788341934) (lf 140749300564016) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 110511187370117) (lf 15302418532) (lf 110511187370117) (lf 110511187370117)) (node (lf 3020201997) (lf 13423345728) (lf 3020201997) (lf 3020201997)) (node (lf 110514274869385) (lf 87970057289736) (lf 110514274869385) (lf 110514274869385)) (lf 16980599003)) (node (node (lf 14429659287) (lf 878300894658461736) (lf 14429659287) (lf 14429659287)) (node (lf 97318524526761) (lf 9371810764144247308312) (lf 97318524526761) (lf 97318524526761)) (node (lf 14967070931) (lf 9445624755439914237964) (lf 14967070931) (lf 14967070931)) (lf 70926084087873)) (node (node (lf 88521357615247) (lf 1135023667417153620) (lf 88521357615247) (lf 88521357615247)) (node (lf 138001394393243) (lf 9372080982320913285148) (lf 138001394393243) (lf 138001394393243)) (node (lf 1099008066820014244) (lf 130852219371546) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3162411))) (node (node (node (lf 1335435) (lf 3473779) (lf 1335435) (lf 1335435)) (node (lf 8412526040113757855876) (lf 105564391079976) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115691421873) (lf 8855464075059188760628) (lf 106115691421873) (lf 106115691421873)) (node (lf 141303419347121) (lf 130854501072956) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1206988891270258692) (lf 954870333587488792) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 130304007577765) (lf 125358553464916) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449862223) (lf 122054918258696) (lf 7449862223) (lf 7449862223)) (lf 141304224768237)) (node (node (lf 12416393353) (lf 1080971124496269356) (lf 12416393353) (lf 12416393353)) (node (lf 1387141674337476644) (lf 6420241642551826022428) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 140202833862871) (lf 87970459942926) (lf 140202833862871) (lf 140202833862871)) (lf 141303956250849)) (node (node (lf 8191210140627843104910) (lf 1035953271707844708) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723839311925) (lf 6862963506918730334248) (lf 68723839311925) (lf 68723839311925)) (node (lf 909419) (lf 107762877497376) (lf 909419) (lf 909419)) (lf 3522869))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 117659287601196) (lf 22542605918217) (lf 22542605918217)) (node (lf 7121298999747529801888) (lf 9372026958916594040896) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8389599349) (lf 1622086) (lf 8389599349) (lf 8389599349))) (node (node (lf 783713206178758790) (lf 864776899690758172) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7449485359) (lf 131956697071716) (lf 7449485359) (lf 7449485359)) (node (lf 8043744303020015894674) (lf 9445426597056309575692) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 141304358985967)) (node (node (lf 6862900449933387776138) (lf 1080971125435793466) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1515671) (lf 900822190524940316) (lf 1515671) (lf 1515671)) (node (lf 17248821471) (lf 1163278) (lf 17248821471) (lf 17248821471)) (lf 3178761)) (node (node (lf 88521357631641) (lf 1144052853146370172) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115557073053) (lf 9150548923247225389096) (lf 106115557073053) (lf 106115557073053)) (node (lf 13429788191944845590572) (lf 8707655926492527198244) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3178821))) (node (node (node (lf 11208302727) (lf 13087653934) (lf 11208302727) (lf 11208302727)) (node (lf 828759099802173604) (lf 105565196386356) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 117111478853765) (lf 9150621013826612281444) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547861) (lf 140753327095916) (lf 16443547861) (lf 16443547861))) (node (node (lf 14295670937) (lf 783713205909569566) (lf 14295670937) (lf 14295670937)) (node (lf 1071961176731410574) (lf 6862900447727854010392) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6510272597) (lf 96766418878476) (lf 6510272597) (lf 6510272597)) (lf 70927023841345)) (node (node (lf 103914386186381) (lf 1144019867797536832) (lf 103914386186381) (lf 103914386186381)) (node (lf 12416622745) (lf 9298113862040845713436) (lf 12416622745) (lf 12416622745)) (node (lf 59930162520133) (lf 96767358402586) (lf 59930162520133) (lf 59930162520133)) (lf 3293455)) (node (node (lf 1335331) (lf 139648178307096) (lf 1335331) (lf 1335331)) (node (lf 4362592287) (lf 9297996777246626889772) (lf 4362592287) (lf 4362592287)) (node (lf 69826572574823) (lf 129753378816036) (lf 69826572574823) (lf 69826572574823)) (lf 3277145)))) (node (node (node (node (lf 548899) (lf 3342701) (lf 548899) (lf 548899)) (node (lf 99517413531813) (lf 105563719991326) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738222010401) (lf 9371954890327439704108) (lf 35738222010401) (lf 35738222010401)) (node (lf 70926084202545) (lf 130853695766576) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 900803497552822404) (lf 16644137080) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7315234829) (lf 126456722931776) (lf 7315234829) (lf 7315234829)) (node (lf 745551) (lf 90169080578056) (lf 745551) (lf 745551)) (lf 17114816699)) (node (node (lf 14429708439) (lf 1080956278874701864) (lf 14429708439) (lf 14429708439)) (node (lf 132503030849705) (lf 8265105198911463276568) (lf 132503030849705) (lf 132503030849705)) (node (lf 16846119067) (lf 130851279847436) (lf 16846119067) (lf 16846119067)) (lf 141304358969585)) (node (node (lf 105014166282383) (lf 1117010364661170262) (lf 105014166282383) (lf 105014166282383)) (node (lf 137451571470490) (lf 7822194193255813709854) (lf 137451571470490) (lf 137451571470490)) (node (lf 131407143526599) (lf 90170691190816) (lf 131407143526599) (lf 131407143526599)) (lf 3309867))) (node (node (node (lf 1597603) (lf 3424633) (lf 1597603) (lf 1597603)) (node (lf 6912598055) (lf 123156577386536) (lf 6912598055) (lf 6912598055)) (node (lf 141300197744817) (lf 9150539925943575281722) (lf 141300197744817) (lf 141300197744817)) (node (lf 1007733) (lf 8707755023276515573828) (lf 1007733) (lf 1007733))) (node (node (lf 94568470126730) (lf 1008913529116033048) (lf 94568470126730) (lf 94568470126730)) (node (lf 103915460010125) (lf 139652204838996) (lf 103915460010125) (lf 103915460010125)) (node (lf 16107962568) (lf 140746616209416) (lf 16107962568) (lf 16107962568)) (lf 141304224653501)) (node (node (lf 32437673631771) (lf 1080959577409585198) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916265447589) (lf 8264916049926136627228) (lf 103916265447589) (lf 103916265447589)) (node (lf 140202699612319) (lf 6936714440123032567822) (lf 140202699612319) (lf 140202699612319)) (lf 9482770506747171700960)) (node (node (lf 35736342749213) (lf 1144039662764933220) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723570810909) (lf 9297933724652820332584) (lf 68723570810909) (lf 68723570810909)) (node (lf 15906726115) (lf 9445624766435030515744) (lf 15906726115) (lf 15906726115)) (lf 3473719))) (node (node (node (lf 1351813) (lf 3539327) (lf 1351813) (lf 1351813)) (node (lf 10920724719606218145828) (lf 136350985551916) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 9445602264933327044768) (lf 1135043458961997944) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8389566565) (lf 129755660517446) (lf 8389566565) (lf 8389566565))) (node (node (lf 1269907) (lf 963856091493089308) (lf 1269907) (lf 1269907)) (node (lf 61026049777679) (lf 136355548954736) (lf 61026049777679) (lf 61026049777679)) (node (lf 1531287650685304900) (lf 87970325725196) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 140204578824415)) (node (node (lf 8043618172539877081226) (lf 109964250579008) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 104465954029718) (lf 8855274910680699322396) (lf 104465954029718) (lf 104465954029718)) (node (lf 140752589668512) (lf 140747018862606) (lf 140752589668512) (lf 140752589668512)) (lf 3293449)) (node (node (lf 123705863954585) (lf 92369177608216) (lf 123705863954585) (lf 123705863954585)) (node (lf 139100905971885) (lf 9150666016837537234984) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307900350637) (lf 7305793448880598712356) (lf 130307900350637) (lf 130307900350637)) (lf 3342661))) (node (node (node (lf 13355835527) (lf 13087752250) (lf 13355835527) (lf 13355835527)) (node (lf 828759099802157192) (lf 136351522422836) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1026937276495052932) (lf 9372063014101892137072) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1693423836756607032) (lf 140752387571806) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 954848893111255172) (lf 109961767116830) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 62125695688749) (lf 9371657641756916432920) (lf 62125695688749) (lf 62125695688749)) (node (lf 6510272537) (lf 8781442889593360089100) (lf 6510272537) (lf 6510272537)) (lf 70927023743073)) (node (node (lf 12684861581) (lf 125357748936804) (lf 12684861581) (lf 12684861581)) (node (lf 16711688377) (lf 9371909845535072895004) (lf 16711688377) (lf 16711688377)) (node (lf 130307497681093) (lf 107762474844186) (lf 130307497681093) (lf 130307497681093)) (lf 3195163)) (node (node (lf 11208532131) (lf 95667980976156) (lf 11208532131) (lf 11208532131)) (node (lf 8523341883) (lf 9298023798844391161900) (lf 8523341883) (lf 8523341883)) (node (lf 110621361578709332567638062) (lf 103365904662576) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3277151)))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 1204357) (lf 1204357)) (node (lf 99517413499013) (lf 131951999451166) (lf 99517413499013) (lf 99517413499013)) (node (lf 35737953509409) (lf 9372062976718496792620) (lf 35737953509409) (lf 35737953509409)) (node (lf 1657395039200722992) (lf 107764756545596) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 900812294652502148) (lf 16913031292) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 33538393350157) (lf 139650862661696) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925315) (lf 107761266884616) (lf 1925315) (lf 1925315)) (lf 2072701)) (node (node (lf 1677910025) (lf 878300894926897196) (lf 1677910025) (lf 1677910025)) (node (lf 132504104607917) (lf 7895918118056491204636) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332690001951) (lf 9445732841830971326476) (lf 53332690001951) (lf 53332690001951)) (lf 141304358904001)) (node (node (lf 105014032031887) (lf 1026943873429831776) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738222026797) (lf 9150359766565317345310) (lf 35738222026797) (lf 35738222026797)) (node (lf 127008761233574) (lf 8191147090228696973344) (lf 127008761233574) (lf 127008761233574)) (lf 3211569))) (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 15503532199) (lf 138549740404776) (lf 15503532199) (lf 15503532199)) (node (lf 141300197728441) (lf 1135017070146060352) (lf 141300197728441) (lf 141300197728441)) (node (lf 2056437) (lf 129755526299716) (lf 2056437) (lf 2056437))) (node (node (lf 1216014783430647814) (lf 1134990678310223896) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 846773498580074636) (lf 136353804124246) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16107962568) (lf 129751499767816) (lf 16107962568) (lf 16107962568)) (lf 1153060609606975676)) (node (node (lf 10404369013426366930962) (lf 1008913530995081268) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 134702859460773) (lf 9297933718055750565916) (lf 134702859460773) (lf 134702859460773)) (node (lf 1144037465621479582) (lf 96766553096206) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 9482770504547611443392)) (node (node (lf 35736342732825) (lf 1117024662070427760) (lf 35736342732825) (lf 35736342732825)) (node (lf 139101174472891) (lf 8855274917277769089064) (lf 139101174472891) (lf 139101174472891)) (node (lf 1126030764565946594) (lf 130852622024736) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3440955))) (node (node (node (lf 1006706695) (lf 13087506460) (lf 1006706695) (lf 1006706695)) (node (lf 97318121824421) (lf 102266258800686) (lf 97318121824421) (lf 97318121824421)) (node (lf 1614019) (lf 9150593984532266614870) (lf 1614019) (lf 1614019)) (node (lf 7852564533) (lf 1818718) (lf 7852564533) (lf 7852564533))) (node (node (lf 12147957907) (lf 1026927927893983260) (lf 12147957907) (lf 12147957907)) (node (lf 105015240155279) (lf 139654620758136) (lf 105015240155279) (lf 105015240155279)) (node (lf 1761367) (lf 6936714439023520940044) (lf 1761367) (lf 1761367)) (lf 1153061709118554302)) (node (node (lf 33537051025421) (lf 1008913531800387648) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120639541) (lf 9150449837458353291292) (lf 8120639541) (lf 8120639541)) (node (lf 15504023779) (lf 9445453626350655242266) (lf 15504023779) (lf 15504023779)) (lf 3244301)) (node (node (lf 123708011454621) (lf 13423018008) (lf 123708011454621) (lf 123708011454621)) (node (lf 9298023808194401697964) (lf 6862999537914772619308) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 139104396091565) (lf 108862657576996) (lf 139104396091565) (lf 139104396091565)) (lf 3260743))) (node (node (node (lf 1122313) (lf 1638595) (lf 1122313) (lf 1122313)) (node (lf 1342130966965370924) (lf 13423296570) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 127008023060679) (lf 9445363544462503018504) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712106168) (lf 140753461313646) (lf 16712106168) (lf 16712106168))) (node (node (lf 954862087519273092) (lf 1080950781316562974) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 35737416605737) (lf 8264916047727113371672) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120868889) (lf 103363488743436) (lf 8120868889) (lf 8120868889)) (lf 70926889590881)) (node (node (lf 52229017165851) (lf 138551888470140) (lf 52229017165851) (lf 52229017165851)) (node (lf 9150449853405299277976) (lf 9150611967044938924060) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 134706081079461) (lf 8707755000186771390490) (lf 134706081079461) (lf 134706081079461)) (lf 3178785)) (node (node (lf 29140078370853) (lf 116558702215196) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575611) (lf 7896161321232462676012) (lf 12953575611) (lf 12953575611)) (node (lf 132507192058031) (lf 107763951239216) (lf 132507192058031) (lf 132507192058031)) (lf 3375461)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855906) (lf 94569274638376) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 96718788228421268288241696) (lf 9297996781644673400884) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 17248952559) (lf 129754989428796) (lf 17248952559) (lf 17248952559))) (node (node (lf 1155085) (lf 711652313336627224) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 16913072252) (lf 59926403915789) (lf 59926403915789)) (node (lf 128657491771530) (lf 9445615746041636225032) (lf 128657491771530) (lf 128657491771530)) (lf 114852675792889672658419772)) (node (node (lf 10268893321) (lf 878307491996762156) (lf 10268893321) (lf 10268893321)) (node (lf 1080969475564880044) (lf 6346436651858344083484) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 105785658228184424664121374) (lf 6493947546356924235790) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224751809)) (node (node (lf 122608365592719) (lf 1135030260728823904) (lf 122608365592719) (lf 122608365592719)) (node (lf 33539064438813) (lf 9150539910550412492830) (lf 33539064438813) (lf 33539064438813)) (node (lf 7449976939) (lf 103364830920736) (lf 7449976939) (lf 7449976939)) (lf 3375413))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (node (lf 15503581351) (lf 102266124582956) (lf 15503581351) (lf 15503581351)) (node (lf 106115288670369) (lf 9371954901322555981888) (lf 106115288670369) (lf 106115288670369)) (node (lf 2056403) (lf 129755526299716) (lf 2056403) (lf 2056403))) (node (node (lf 783713206178758790) (lf 774704907143184412) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1062952877763625100) (lf 131956428636256) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14295916691) (lf 78074720927756) (lf 14295916691) (lf 14295916691)) (lf 2089087)) (node (node (lf 120409073885339) (lf 1144021519816441908) (lf 120409073885339) (lf 120409073885339)) (node (lf 516135) (lf 6862999529118679597084) (lf 516135) (lf 516135)) (node (lf 8657838175) (lf 107761669537806) (lf 8657838175) (lf 8657838175)) (lf 3293443)) (node (node (lf 10625756950164884652056) (lf 1135043454868357240) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100906021037) (lf 8265006128515753967656) (lf 139100906021037) (lf 139100906021037)) (node (lf 68727060930605) (lf 130852622024736) (lf 68727060930605) (lf 68727060930605)) (lf 3408193))) (node (node (node (lf 1543626759) (lf 13087604776) (lf 1543626759) (lf 1543626759)) (node (lf 97318121808009) (lf 123156980039726) (lf 97318121808009) (lf 97318121808009)) (node (lf 1613893) (lf 9372026976508780085344) (lf 1613893) (lf 1613893)) (node (lf 16712114357) (lf 1933420) (lf 16712114357) (lf 16712114357))) (node (node (lf 10537345157) (lf 1116999920441557020) (lf 10537345157) (lf 10537345157)) (node (lf 131404458745999) (lf 8486204919017992585240) (lf 131404458745999) (lf 131404458745999)) (node (lf 122060220809414) (lf 8707601870102859120652) (lf 122060220809414) (lf 122060220809414)) (lf 2105473)) (node (node (lf 88521223397517) (lf 1116998270033264704) (lf 88521223397517) (lf 88521223397517)) (node (lf 3825541145) (lf 1135017067730141212) (lf 3825541145) (lf 3825541145)) (node (lf 15504007331) (lf 8707601877799440515098) (lf 15504007331) (lf 15504007331)) (lf 3162383)) (node (node (lf 8265006124671624773784) (lf 126454038577176) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9298023808193998979228) (lf 7084387488397454164012) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1135039063399415980) (lf 130852890460196) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3260747))) (node (node (node (lf 9740061028098481635332) (lf 14362894422) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4094042157) (lf 131953878499386) (lf 4094042157) (lf 4094042157)) (node (lf 963880284776317062) (lf 84671522357256) (lf 963880284776317062) (lf 963880284776317062)) (lf 8389615675)) (node (node (lf 5838725143) (lf 1144001176099864606) (lf 5838725143) (lf 5838725143)) (node (lf 11215908654132681343016) (lf 9297933715856727310360) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1794139) (lf 107761535320076) (lf 1794139) (lf 1794139)) (lf 70926889394241)) (node (node (lf 52229017165839) (lf 1008922877850550356) (lf 52229017165839) (lf 52229017165839)) (node (lf 8254873627) (lf 9298194926834138529820) (lf 8254873627) (lf 8254873627)) (node (lf 1099008066820260004) (lf 130852219371546) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3309861)) (node (node (lf 88255274378863047984037892) (lf 126454307012636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325103) (lf 9371900847131911159852) (lf 12819325103) (lf 12819325103)) (node (lf 140203773452463) (lf 122057602613296) (lf 140203773452463) (lf 140203773452463)) (lf 3408231))))) (node (node (node (node (node (lf 155655) (lf 3195245) (lf 155655) (lf 155655)) (node (lf 99517413499043) (lf 92369580261406) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114325151) (lf 9371909854331165917228) (lf 17114325151) (lf 17114325151)) (node (lf 1974385) (lf 122057602613296) (lf 1974385) (lf 1974385))) (node (node (lf 110512261111941) (lf 15436636262) (lf 110512261111941) (lf 110512261111941)) (node (lf 7315234853) (lf 116561118134336) (lf 7315234853) (lf 7315234853)) (node (lf 13490512009) (lf 87970057289736) (lf 13490512009) (lf 13490512009)) (lf 16980598971)) (node (node (lf 10671546515) (lf 109964250382376) (lf 10671546515) (lf 10671546515)) (node (lf 106114751783085) (lf 7896161310237346398232) (lf 106114751783085) (lf 106114751783085)) (node (lf 16846151899) (lf 122055186694156) (lf 16846151899) (lf 16846151899)) (lf 141304359002353)) (node (node (lf 105014166282395) (lf 1008923973604081750) (lf 105014166282395) (lf 105014166282395)) (node (lf 104466222637210) (lf 6346436652957855711262) (lf 104466222637210) (lf 104466222637210)) (node (lf 1892455) (lf 140747824168986) (lf 1892455) (lf 1892455)) (lf 3195179))) (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 13423149096) (lf 1368103) (lf 1368103)) (node (lf 106115691421857) (lf 9150666023434607001652) (lf 106115691421857) (lf 106115691421857)) (node (lf 16175177905) (lf 140750105870396) (lf 16175177905) (lf 16175177905))) (node (node (lf 774704907278172292) (lf 963853892469833752) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 103915728511117) (lf 131955623329876) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989263) (lf 1114120) (lf 6375989263) (lf 6375989263)) (lf 139105067180221)) (node (node (lf 101715631349897) (lf 1135001673426501676) (lf 101715631349897) (lf 101715631349897)) (node (lf 11363716799950966136868) (lf 6862963500321660567580) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 123710025162911) (lf 87970459942926) (lf 123710025162911) (lf 123710025162911)) (lf 141303956250817)) (node (node (lf 8191210140627843072142) (lf 1080989267981631588) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723839311917) (lf 7822194198753371848744) (lf 68723839311917) (lf 68723839311917)) (node (lf 876643) (lf 9445615759235775758368) (lf 876643) (lf 876643)) (lf 3359031))) (node (node (node (lf 1155205) (lf 3408255) (lf 1155205) (lf 1155205)) (node (lf 26940786663433) (lf 123156845821996) (lf 26940786663433) (lf 26940786663433)) (node (lf 9445602264933595545776) (lf 9298276011418640646208) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121131109) (lf 129755660517446) (lf 8121131109) (lf 8121131109))) (node (node (lf 1812127763) (lf 109961632899100) (lf 1812127763) (lf 1812127763)) (node (lf 61026184060943) (lf 136354743648356) (lf 61026184060943) (lf 61026184060943)) (node (lf 1744981) (lf 6051252709085342334988) (lf 1744981) (lf 1744981)) (lf 141304358887647)) (node (node (lf 8043492070650799079562) (lf 1116994971498381370) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564839) (lf 7822257242551085383708) (lf 1564839) (lf 1564839)) (node (lf 15101321377) (lf 140747018862606) (lf 15101321377) (lf 15101321377)) (lf 3211529)) (node (node (lf 106113677910173) (lf 1144052856904466556) (lf 106113677910173) (lf 106113677910173)) (node (lf 139101174472877) (lf 9150593959243499175976) (lf 139101174472877) (lf 139101174472877)) (node (lf 132507057873125) (lf 7231970443788607258660) (lf 132507057873125) (lf 132507057873125)) (lf 3195205))) (node (node (node (lf 13355786375) (lf 12080734260) (lf 13355786375) (lf 13355786375)) (node (lf 792726454291169416) (lf 125356405981236) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 954873085387358340) (lf 9150666049822886068324) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16443547829) (lf 140753461313646) (lf 16443547829) (lf 16443547829))) (node (node (lf 12147990661) (lf 810734803673841694) (lf 12147990661) (lf 12147990661)) (node (lf 1071961176664227982) (lf 7084261376612771282968) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120885333) (lf 8191147079233580695564) (lf 8120885333) (lf 8120885333)) (lf 70927023808625)) (node (node (lf 10805813389) (lf 1144021520621748288) (lf 10805813389) (lf 10805813389)) (node (lf 16711622837) (lf 8265105201110486532124) (lf 16711622837) (lf 16711622837)) (node (lf 64328745918533) (lf 8707655920994969059354) (lf 64328745918533) (lf 64328745918533)) (lf 3326223)) (node (node (lf 303139) (lf 86871887822876) (lf 303139) (lf 303139)) (node (lf 8523358271) (lf 9371783753541599313964) (lf 8523358271) (lf 8523358271)) (node (lf 62129856897071) (lf 130852890460196) (lf 62129856897071) (lf 62129856897071)) (lf 3162463)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211631) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905692598437) (lf 116558836432926) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738221944865) (lf 9150620983040286703660) (lf 35738221944865) (lf 35738221944865)) (node (lf 70926084186161) (lf 140749300564016) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 900812293645844612) (lf 16644595832) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 33538393350181) (lf 131954281152576) (lf 33538393350181) (lf 33538393350181)) (node (lf 876635) (lf 96766150443016) (lf 876635) (lf 876635)) (lf 16846250171)) (node (node (lf 14429642887) (lf 1080971124227833896) (lf 14429642887) (lf 14429642887)) (node (lf 132504104607919) (lf 9150548914451132366872) (lf 132504104607919) (lf 132504104607919)) (node (lf 1126021967331868826) (lf 140746884644876) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 141304358969569)) (node (node (lf 122606352326799) (lf 1117010368419266646) (lf 122606352326799) (lf 122606352326799)) (node (lf 137451705688218) (lf 7895981169550786134046) (lf 137451705688218) (lf 137451705688218)) (node (lf 131407143297191) (lf 8707601881097975398432) (lf 131407143297191) (lf 131407143297191)) (lf 3326251))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766243) (lf 125355600674856) (lf 11342766243) (lf 11342766243)) (node (lf 141300197744801) (lf 9150620990736868098106) (lf 141300197744801) (lf 141300197744801)) (node (lf 958563) (lf 9445624786226239815748) (lf 958563) (lf 958563))) (node (node (lf 1171471) (lf 1080971123154092056) (lf 1171471) (lf 1171471)) (node (lf 130304812884133) (lf 123159664394326) (lf 130304812884133) (lf 130304812884133)) (node (lf 1835208) (lf 122054918258696) (lf 1835208) (lf 1835208)) (lf 139104664527037)) (node (node (lf 10404224882845128286226) (lf 1080971124630487086) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12685090997) (lf 8412490002516081475612) (lf 12685090997) (lf 12685090997)) (node (lf 140202699579551) (lf 90169483231246) (lf 140202699579551) (lf 140202699579551)) (lf 9482770506747171700928)) (node (node (lf 35736342749209) (lf 1080990367493259366) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570745373) (lf 9371720700947792756776) (lf 68723570745373) (lf 68723570745373)) (node (lf 16846266603) (lf 122056528871456) (lf 16846266603) (lf 16846266603)) (lf 3522871))) (node (node (node (lf 1613957) (lf 10201686040) (lf 1613957) (lf 1613957)) (node (lf 10920724715757726105608) (lf 138550008840236) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 9445602263833815416992) (lf 8265105231896812109908) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8389566549) (lf 130855172161606) (lf 8389566549) (lf 8389566549))) (node (node (lf 1728659) (lf 963877533110681628) (lf 1728659) (lf 1728659)) (node (lf 91277957943850287122137102) (lf 138554572243056) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14295916741) (lf 8707583855704349605900) (lf 14295916741) (lf 14295916741)) (lf 140204578824383)) (node (node (lf 1286173) (lf 954868683447631936) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 9150422815860589019164) (lf 1515577) (lf 1515577)) (node (lf 1859683) (lf 6493974574551758274586) (lf 1859683) (lf 1859683)) (lf 3326217)) (node (node (lf 123708011454623) (lf 95667712540696) (lf 123708011454623) (lf 123708011454623)) (node (lf 139100905971869) (lf 9298275998224501112872) (lf 139100905971869) (lf 139100905971869)) (node (lf 139104127639725) (lf 107763145932836) (lf 139104127639725) (lf 139104127639725)) (lf 3162439))) (node (node (node (lf 13355901063) (lf 12886040640) (lf 13355901063) (lf 13355901063)) (node (lf 3959808045) (lf 138550545711156) (lf 3959808045) (lf 3959808045)) (node (lf 1630279) (lf 9372081028500401651824) (lf 1630279) (lf 1630279)) (node (lf 17181909236) (lf 9445804944504986124382) (lf 17181909236) (lf 17181909236))) (node (node (lf 954862087519273106) (lf 954849991749959710) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 35737416622121) (lf 7822176175558769311768) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120885273) (lf 7231970430594467725324) (lf 8120885273) (lf 8120885273)) (lf 70927023743041)) (node (node (lf 846764701413228684) (lf 126457260564582) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12416524441) (lf 9150593952646429409308) (lf 12416524441) (lf 12416524441)) (node (lf 130307497681061) (lf 107762474844186) (lf 130307497681061) (lf 130307497681061)) (lf 3277083)) (node (node (lf 15235063971) (lf 102265050841116) (lf 15235063971) (lf 15235063971)) (node (lf 4228243487) (lf 9371810775139363586092) (lf 4228243487) (lf 4228243487)) (node (lf 140203907735787) (lf 8191201142220318539824) (lf 140203907735787) (lf 140203907735787)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 136350046027806) (lf 125906229502117) (lf 125906229502117)) (node (lf 70922862469153) (lf 9372080991117006307372) (lf 70922862469153) (lf 70922862469153)) (node (lf 141303419363565) (lf 108864268189756) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1155211) (lf 17046790270) (lf 1155211) (lf 1155211)) (node (lf 59927477755949) (lf 14362935382) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925339) (lf 107761266884616) (lf 1925339) (lf 1925339)) (lf 70926889607277)) (node (node (lf 2214797321) (lf 837764098019508268) (lf 2214797321) (lf 2214797321)) (node (lf 132504104607913) (lf 8264852999531353325596) (lf 132504104607913) (lf 132504104607913)) (node (lf 69825498701855) (lf 129751768203276) (lf 69825498701855) (lf 69825498701855)) (lf 141304358772929)) (node (node (lf 122606218076303) (lf 1080987068958376032) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723839311931) (lf 9371720695450234617886) (lf 68723839311931) (lf 68723839311931)) (node (lf 130857387475110) (lf 96767761055776) (lf 130857387475110) (lf 130857387475110)) (lf 3244337))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 11745419427) (lf 139649252048936) (lf 11745419427) (lf 11745419427)) (node (lf 106115557105825) (lf 8855446067257749012544) (lf 106115557105825) (lf 106115557105825)) (node (lf 2007267) (lf 130855037943876) (lf 2007267) (lf 2007267))) (node (node (lf 1216014783430770703) (lf 711654512359882780) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1062952877965025444) (lf 138552827412566) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5839167571) (lf 140746616209416) (lf 5839167571) (lf 5839167571)) (lf 1153060609606910140)) (node (node (lf 87421711769747) (lf 1026927929504596020) (lf 87421711769747) (lf 87421711769747)) (node (lf 16443220149) (lf 9371720694350722990108) (lf 16443220149) (lf 16443220149)) (node (lf 1144037465621446814) (lf 8191147080333092323342) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 9482761497348356702400)) (node (node (lf 53330676293661) (lf 1135039056821846128) (lf 53330676293661) (lf 53330676293661)) (node (lf 103916399665325) (lf 900825489865179176) (lf 103916399665325) (lf 103916399665325)) (node (lf 1941613) (lf 140748226822176) (lf 1941613) (lf 1941613)) (lf 3522875))) (node (node (node (lf 1543577607) (lf 10604339230) (lf 1543577607) (lf 1543577607)) (node (lf 92919941079177) (lf 105564793733166) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630403) (lf 9371954913417183887446) (lf 1630403) (lf 1630403)) (node (lf 16980582645) (lf 129757271130206) (lf 16980582645) (lf 16980582645))) (node (node (lf 12147990675) (lf 1080949681804935196) (lf 12147990675) (lf 12147990675)) (node (lf 131404458762415) (lf 139654889193596) (lf 131404458762415) (lf 131404458762415)) (node (lf 6376054855) (lf 7231862344203410636812) (lf 6376054855) (lf 6376054855)) (lf 1153061709118423230)) (node (node (lf 33537319477261) (lf 1026927930309902400) (lf 33537319477261) (lf 33537319477261)) (node (lf 4362543145) (lf 9298023790048298139676) (lf 4362543145) (lf 4362543145)) (node (lf 15772459235) (lf 6493992588950267789338) (lf 15772459235) (lf 15772459235)) (lf 3260685)) (node (node (lf 123708011454617) (lf 116558433779736) (lf 123708011454617) (lf 123708011454617)) (node (lf 9298023808194401697948) (lf 7084360466799689891884) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 139104127590573) (lf 122056797306916) (lf 139104127590573) (lf 139104127590573)) (lf 3342663))) (node (node (node (lf 9740061028098481635332) (lf 14228217940) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1342130966965354530) (lf 116560715481146) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 127007083520135) (lf 6051171642093026263048) (lf 127007083520135) (lf 127007083520135)) (lf 17181909176)) (node (node (lf 1237015) (lf 1080971123556745246) (lf 1237015) (lf 1237015)) (node (lf 62125695672361) (lf 8412490000317058220056) (lf 62125695672361) (lf 62125695672361)) (node (lf 8120967193) (lf 8707709956493916209164) (lf 8120967193) (lf 8120967193)) (lf 70926889590849)) (node (node (lf 18144022421519) (lf 139651400097918) (lf 18144022421519) (lf 18144022421519)) (node (lf 1531963) (lf 9298185919634883772444) (lf 1531963) (lf 1531963)) (node (lf 130307497435301) (lf 122056126218266) (lf 130307497435301) (lf 130307497435301)) (lf 3211553)) (node (node (lf 55528357437477) (lf 117658213859356) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575599) (lf 8265096202707324796972) (lf 12953575599) (lf 12953575599)) (node (lf 140203907735727) (lf 107763951239216) (lf 140203907735727) (lf 140203907735727)) (lf 3391845)))) (node (node (node (node (lf 1335431) (lf 3359091) (lf 1335431) (lf 1335431)) (node (lf 8412490009117514285188) (lf 95668786282536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 96718788228421268288176160) (lf 8265006135112823734324) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 141303419363505) (lf 130854501072956) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 147336437276676) (lf 774702708119928856) (lf 147336437276676) (lf 147336437276676)) (node (lf 59927477723149) (lf 17047289982) (lf 59927477723149) (lf 59927477723149)) (node (lf 6375989319) (lf 108860778528776) (lf 6375989319) (lf 6375989319)) (lf 14020102025499227619388)) (node (node (lf 88520954929289) (lf 954870334929666092) (lf 88520954929289) (lf 88520954929289)) (node (lf 1080969475564880040) (lf 6862945485923151052828) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 123710025195735) (lf 84671925010446) (lf 123710025195735) (lf 123710025195735)) (lf 141304224686305)) (node (node (lf 7010483411371519295630) (lf 1135030264486920288) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570860077) (lf 9298194927933650157598) (lf 68723570860077) (lf 68723570860077)) (node (lf 8255283307) (lf 103364830920736) (lf 8255283307) (lf 8255283307)) (lf 3391797))) (node (node (node (lf 9463472261) (lf 3441021) (lf 9463472261) (lf 9463472261)) (node (lf 15503515783) (lf 105564659515436) (lf 15503515783) (lf 15503515783)) (node (lf 141300197695665) (lf 9150620994035402981440) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859795) (lf 130855037943876) (lf 1859795) (lf 1859795))) (node (node (lf 86871016292486) (lf 878296495806578716) (lf 86871016292486) (lf 86871016292486)) (node (lf 8707709976289488437388) (lf 136354475212896) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698602707) (lf 6493947545257412608012) (lf 14698602707) (lf 14698602707)) (lf 70927023726687)) (node (node (lf 102815008776339) (lf 864793392365174842) (lf 102815008776339) (lf 102815008776339)) (node (lf 1396149973103722518) (lf 7084360458003596869660) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 6510338081) (lf 107761669537806) (lf 6510338081) (lf 6510338081)) (lf 3318163)) (node (node (lf 10625756967207516225564) (lf 1135043458626453624) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557138605) (lf 9150449844055423057960) (lf 106115557138605) (lf 106115557138605)) (node (lf 68726792429613) (lf 140748226822176) (lf 68726792429613) (lf 68726792429613)) (lf 3440961))) (node (node (node (lf 4764852231) (lf 11543863340) (lf 4764852231) (lf 4764852231)) (node (lf 101716168319113) (lf 131953073193006) (lf 101716168319113) (lf 101716168319113)) (node (lf 1459212463387459588) (lf 9298276029010826690656) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16980549861) (lf 1949806) (lf 16980549861) (lf 16980549861))) (node (node (lf 12147990681) (lf 1134992877333479452) (lf 12147990681) (lf 12147990681)) (node (lf 855780697969049742) (lf 8855139800492854706200) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122060220809366) (lf 9445471633052583362572) (lf 122060220809366) (lf 122060220809366)) (lf 70927023841401)) (node (node (lf 103914654638235) (lf 1116999922857476160) (lf 103914654638235) (lf 103914654638235)) (node (lf 8120639529) (lf 8412670146501176623132) (lf 8120639529) (lf 8120639529)) (node (lf 15772442787) (lf 6936768489915630878746) (lf 15772442787) (lf 15772442787)) (lf 3211535)) (node (node (lf 1008911880453079196) (lf 131951596797976) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1564735) (lf 7822257251347178405932) (lf 1564735) (lf 1564735)) (node (lf 1135037413930598572) (lf 140748495257636) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3293515))) (node (node (node (lf 1188972293469052934) (lf 15033524320) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 3288702989) (lf 136351925076026) (lf 3288702989) (lf 3288702989)) (node (lf 1035937878814244998) (lf 84671522357256) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 8523833403)) (node (node (lf 10268893331) (lf 774711504212951080) (lf 10268893331) (lf 10268893331)) (node (lf 11216124826914795126824) (lf 7896071238244798824472) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6376087635) (lf 9445615748240659480588) (lf 6376087635) (lf 6376087635)) (lf 70926621089889)) (node (node (lf 52228882915351) (lf 1080980471888609364) (lf 52228882915351) (lf 52228882915351)) (node (lf 11585104751533025091610) (lf 9298239962830412316700) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1062975421309026468) (lf 140747824168986) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3375401)) (node (node (lf 88255274414894044026257412) (lf 131951865233436) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819325087) (lf 8265105209906579554348) (lf 12819325087) (lf 12819325087)) (node (lf 1144046262788374758) (lf 1441840) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3424615))))) (node (node (node (node (node (lf 286727) (lf 3244397) (lf 286727) (lf 286727)) (node (lf 125905692565667) (lf 94568603549726) (lf 125905692565667) (lf 125905692565667)) (node (lf 9371810785588751483038) (lf 9150593961442522431532) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 70926084202605) (lf 8707863098672456384560) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 110512261243017) (lf 16107266160) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094009357) (lf 117660629778496) (lf 4094009357) (lf 4094009357)) (node (lf 13490495625) (lf 9445453616455050592264) (lf 13490495625) (lf 13490495625)) (lf 17114816747)) (node (node (lf 14429642899) (lf 1008913530189774888) (lf 14429642899) (lf 14429642899)) (node (lf 132503030849709) (lf 8265096191712208519192) (lf 132503030849709) (lf 132503030849709)) (node (lf 14967070875) (lf 1146892) (lf 14967070875) (lf 14967070875)) (lf 141304359002337)) (node (node (lf 88521357582479) (lf 1008923977362178134) (lf 88521357582479) (lf 88521357582479)) (node (lf 137451705696443) (lf 7822176178857304195102) (lf 137451705696443) (lf 137451705696443)) (node (lf 1612349146651181094) (lf 6493992592248802672672) (lf 1612349146651181094) (lf 1612349146651181094)) (lf 3244331))) (node (node (node (lf 1335443) (lf 3375481) (lf 1335443) (lf 1335443)) (node (lf 3154452519) (lf 116559507521576) (lf 3154452519) (lf 3154452519)) (node (lf 141300197744829) (lf 9372026952319524274228) (lf 141300197744829) (lf 141300197744829)) (node (lf 17248952497) (lf 108864805060676) (lf 17248952497) (lf 17248952497))) (node (node (lf 85771370446980) (lf 963877532842246168) (lf 85771370446980) (lf 85771370446980)) (node (lf 130304812916909) (lf 136353669906516) (lf 130304812916909) (lf 130304812916909)) (node (lf 7449731087) (lf 129751499767816) (lf 7449731087) (lf 7449731087)) (lf 141304224719085)) (node (node (lf 828750302635278472) (lf 1135014320024813612) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1387172460931514421) (lf 900814493943431196) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 140202833862815) (lf 9445453619753585475598) (lf 140202833862815) (lf 140202833862815)) (lf 141303956119745)) (node (node (lf 8191210140077751713934) (lf 1117018065000661092) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723839311901) (lf 8264916056523206393896) (lf 68723839311901) (lf 68723839311901)) (node (lf 1007723) (lf 108862389141536) (lf 1007723) (lf 1007723)) (lf 3408183))) (node (node (node (lf 11074117765) (lf 3441023) (lf 11074117765) (lf 11074117765)) (node (lf 26940786647049) (lf 125355869110316) (lf 26940786647049) (lf 26940786647049)) (node (lf 9445602264933595545760) (lf 9372062987713613070400) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8121131093) (lf 130855172161606) (lf 8121131093) (lf 8121131093))) (node (node (lf 1234031379621265427) (lf 954848892238331932) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 3154436111) (lf 138553766936676) (lf 3154436111) (lf 3154436111)) (node (lf 5704933445) (lf 6493974566855176880140) (lf 5704933445) (lf 5704933445)) (lf 141304358887615)) (node (node (lf 8043618172539944263818) (lf 1135009370007896122) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564823) (lf 8264979100320919928860) (lf 1564823) (lf 1564823)) (node (lf 141302345490593) (lf 129751902421006) (lf 141302345490593) (lf 141302345490593)) (lf 3227913)) (node (node (lf 123705863954589) (lf 85772107743256) (lf 123705863954589) (lf 123705863954589)) (node (lf 139101174472861) (lf 9298167911833444024360) (lf 139101174472861) (lf 139101174472861)) (node (lf 132507057873069) (lf 103365099356196) (lf 132507057873069) (lf 132507057873069)) (lf 3227973))) (node (node (node (lf 10134610055) (lf 13087703092) (lf 10134610055) (lf 10134610055)) (node (lf 828755251310133384) (lf 126455917625396) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1026930679425286276) (lf 9372063007504822370404) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443416757) (lf 129757271130206) (lf 16443416757) (lf 16443416757))) (node (node (lf 14295670941) (lf 837756401438113822) (lf 14295670941) (lf 14295670941)) (node (lf 1450033) (lf 8486213926217247342616) (lf 1450033) (lf 1450033)) (node (lf 5839167513) (lf 96766418878476) (lf 5839167513) (lf 5839167513)) (lf 70927023808609)) (node (node (lf 12684894365) (lf 116561655914580) (lf 12684894365) (lf 12684894365)) (node (lf 12953526441) (lf 8855401011470265925660) (lf 12953526441) (lf 12953526441)) (node (lf 59930162274341) (lf 103364428267546) (lf 59930162274341) (lf 59930162274341)) (lf 3391763)) (node (node (lf 319523) (lf 92369446043676) (lf 319523) (lf 319523)) (node (lf 4228341807) (lf 8265006130714777223212) (lf 4228341807) (lf 4228341807)) (node (lf 69826572574767) (lf 140748495257636) (lf 69826572574767) (lf 69826572574767)) (lf 3211615)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 125906229469349) (lf 117658348077086) (lf 125906229469349) (lf 125906229469349)) (node (lf 70922862567473) (lf 9372026947921477763116) (lf 70922862567473) (lf 70922862567473)) (node (lf 1657395039200723052) (lf 7305793462074738245692) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 7379454317793297612932) (lf 16912572540) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941055082509) (lf 136352327729216) (lf 26941055082509) (lf 26941055082509)) (node (lf 1486246157188972610) (lf 96766150443016) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 16846119099)) (node (node (lf 7895918115861830975622) (lf 1144021519011135528) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751766697) (lf 9150593950447406153752) (lf 106114751766697) (lf 106114751766697)) (node (lf 1826911) (lf 122055186694156) (lf 1826911) (lf 1826911)) (lf 141304358969537)) (node (node (lf 122608365609119) (lf 1135024766928781398) (lf 122608365609119) (lf 122608365609119)) (node (lf 1548349) (lf 8264916051025648255006) (lf 1548349) (lf 1548349)) (node (lf 130857387704518) (lf 6936768493214165762080) (lf 130857387704518) (lf 130857387704518)) (lf 3440943))) (node (node (node (lf 1089541) (lf 3473785) (lf 1089541) (lf 1089541)) (node (lf 11745435815) (lf 131952670539816) (lf 11745435815) (lf 11745435815)) (node (lf 106115557171377) (lf 9372062984415078187066) (lf 106115557171377) (lf 106115557171377)) (node (lf 1007715) (lf 122058944790596) (lf 1007715) (lf 1007715))) (node (node (lf 1215997190170861574) (lf 1116976279800709144) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 130303739076749) (lf 126458199326806) (lf 130303739076749) (lf 130303739076749)) (node (lf 1966280) (lf 8707863076682223829000) (lf 1966280) (lf 1966280)) (lf 1153060609606975724)) (node (node (lf 10404368998033204142098) (lf 878307492533633076) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12416622757) (lf 8855211860285916020764) (lf 12416622757) (lf 12416622757)) (node (lf 1144037465621479638) (lf 90169483231246) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 9482770506747171569856)) (node (node (lf 53328528793625) (lf 1144040762276560998) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557187765) (lf 8855247895680004816936) (lf 106115557187765) (lf 106115557187765)) (node (lf 16040943843) (lf 1310752) (lf 16040943843) (lf 16040943843)) (lf 3359035))) (node (node (node (lf 13221798021) (lf 13087473688) (lf 13221798021) (lf 13221798021)) (node (lf 10920724719606218145800) (lf 139649520484396) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 565315) (lf 9150548947436481200212) (lf 565315) (lf 565315)) (node (lf 8389566517) (lf 140750776959046) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161240211) (lf 1008892087766876188) (lf 14161240211) (lf 14161240211)) (node (lf 97318524477583) (lf 139654083887216) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443416773) (lf 9445453618654073847820) (lf 16443416773) (lf 16443416773)) (lf 140203773386943)) (node (node (lf 18143888236557) (lf 963875882702389312) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362543157) (lf 9297996768450533867548) (lf 4362543157) (lf 4362543157)) (node (lf 6913040483) (lf 87971265249306) (lf 6913040483) (lf 6913040483)) (lf 3178765)) (node (node (lf 106113677893785) (lf 102264782405656) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100905906333) (lf 9372080988917983051816) (lf 139100905906333) (lf 139100905906333)) (node (lf 139104396091621) (lf 107763145932836) (lf 139104396091621) (lf 139104396091621)) (lf 3211591))) (node (node (node (lf 13356032135) (lf 13087801408) (lf 13356032135) (lf 13356032135)) (node (lf 1342104577880981538) (lf 139650057355316) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 12027664488512300269574) (lf 76974940848136) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 140754200461496) (lf 130857722298476) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 954862087250788484) (lf 963857191004717086) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 62125695688745) (lf 7822194189957278826520) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120967253) (lf 7305757406889440149516) (lf 8120967253) (lf 8120967253)) (lf 70927023611969)) (node (node (lf 1302559) (lf 131954818703472) (lf 1302559) (lf 1302559)) (node (lf 16711622825) (lf 9298167905236374257692) (lf 16711622825) (lf 16711622825)) (node (lf 125909316706469) (lf 108861986488346) (lf 125909316706469) (lf 125909316706469)) (lf 3293467)) (node (node (lf 124255955353763) (lf 105563585773596) (lf 124255955353763) (lf 124255955353763)) (node (lf 8523341871) (lf 963880282963492908) (lf 8523341871) (lf 8523341871)) (node (lf 132507192090799) (lf 103365904662576) (lf 132507192090799) (lf 132507192090799)) (lf 3342687)))) (node (node (node (node (lf 1597573) (lf 3441009) (lf 1597573) (lf 1597573)) (node (lf 125906229436549) (lf 138549069316126) (lf 125906229436549) (lf 125906229436549)) (node (lf 96716463925156082222497824) (lf 7084387492795500675124) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16175194349) (lf 108864268189756) (lf 16175194349) (lf 16175194349))) (node (node (lf 1171595) (lf 17047249022) (lf 1171595) (lf 1171595)) (node (lf 59926672416781) (lf 15302459492) (lf 59926672416781) (lf 59926672416781)) (node (lf 1794187) (lf 8707745983091911983112) (lf 1794187) (lf 1794187)) (lf 70926889492541)) (node (node (lf 3825475609) (lf 878304193461829676) (lf 3825475609) (lf 3825475609)) (node (lf 864788446912544936) (lf 8412426952121298173980) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 69825364418591) (lf 130851279847436) (lf 69825364418591) (lf 69825364418591)) (lf 141304224751857)) (node (node (lf 122608365592731) (lf 1117015862219309152) (lf 122608365592731) (lf 122608365592731)) (node (lf 33539064504365) (lf 9297942726354516951070) (lf 33539064504365) (lf 33539064504365)) (node (lf 1071983720075411622) (lf 8707655924293503942688) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3309873))) (node (node (node (lf 2483134469) (lf 3375485) (lf 2483134469) (lf 2483134469)) (node (lf 15503515811) (lf 95669054717996) (lf 15503515811) (lf 15503515811)) (node (lf 141300197728433) (lf 9150593972437638709312) (lf 141300197728433) (lf 141300197728433)) (node (lf 2007251) (lf 140750642741316) (lf 2007251) (lf 2007251))) (node (node (lf 9961593105864873598982) (lf 756690508633669660) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1062946280693858444) (lf 139652339056726) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430150867) (lf 9445804897225986129928) (lf 14430150867) (lf 14430150867)) (lf 1139548161054703804)) (node (node (lf 102815008792731) (lf 1080971125033140276) (lf 102815008792731) (lf 102815008792731)) (node (lf 16443154597) (lf 8412499009715336232988) (lf 16443154597) (lf 16443154597)) (node (lf 1144036915530088606) (lf 96766553096206) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3227907)) (node (node (lf 53330676293657) (lf 1135039060579942512) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100906021045) (lf 7822284270745919422504) (lf 139100906021045) (lf 139100906021045)) (node (lf 68727060930661) (lf 122056528871456) (lf 68727060930661) (lf 68727060930661)) (lf 3350935))) (node (node (node (lf 2617319431) (lf 13087522846) (lf 2617319431) (lf 2617319431)) (node (lf 97318121824393) (lf 13423198254) (lf 97318121824393) (lf 97318121824393)) (node (lf 1728707) (lf 9150666047623862812768) (lf 1728707) (lf 1728707)) (node (lf 16712114405) (lf 130856782774366) (lf 16712114405) (lf 16712114405))) (node (node (lf 14295474323) (lf 1080971123422527516) (lf 14295474323) (lf 14295474323)) (node (lf 131403519221903) (lf 5829873772398985314328) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609976631495) (lf 90169349013516) (lf 122609976631495) (lf 122609976631495)) (lf 1153061708313116862)) (node (node (lf 1279055281669775386) (lf 1080969473014235200) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 4362543129) (lf 9371810766343270563868) (lf 4362543129) (lf 4362543129)) (node (lf 15369789603) (lf 90170288537626) (lf 15369789603) (lf 15369789603)) (lf 3293453)) (node (node (lf 864779649745649816) (lf 117657945423896) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9298023808194401632412) (lf 8264952087519248678956) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1135039063399416036) (lf 1343524) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3162443))) (node (node (node (lf 1188963496369373188) (lf 14228676692) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1417261) (lf 123157785346106) (lf 1417261) (lf 1417261)) (node (lf 127008023044231) (lf 78074452492296) (lf 127008023044231) (lf 127008023044231)) (lf 2056315)) (node (node (lf 2080579607) (lf 1116979578335592478) (lf 2080579607) (lf 2080579607)) (node (lf 62126769446957) (lf 8855211858086892765208) (lf 62126769446957) (lf 62126769446957)) (node (lf 1549291054145634328) (lf 7305793435686459179020) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 70926889525345)) (node (node (lf 52229017165847) (lf 963886881576763476) (lf 52229017165847) (lf 52229017165847)) (node (lf 4094124059) (lf 9371972895929856196636) (lf 4094124059) (lf 4094124059)) (node (lf 134705543946405) (lf 1261594) (lf 134705543946405) (lf 134705543946405)) (lf 3277089)) (node (node (lf 55528894308389) (lf 123155772080156) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575583) (lf 9150539918246993887276) (lf 12953575583) (lf 12953575583)) (node (lf 131407411994799) (lf 108863462883376) (lf 131407411994799) (lf 131407411994799)) (lf 3457381)))) (node (node (node (node (lf 1597575) (lf 3391859) (lf 1597575) (lf 1597575)) (node (lf 8412526037914533249156) (lf 98967321215016) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 96718788228421268019740704) (lf 9298023803242437673012) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16175194289) (lf 122058407919676) (lf 16175194289) (lf 16175194289))) (node (node (lf 147337511018500) (lf 864774700667502616) (lf 147337511018500) (lf 147337511018500)) (node (lf 103915728511141) (lf 117661971955796) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731143) (lf 8707754990291166740488) (lf 7449731143) (lf 7449731143)) (lf 14020088513050675347516)) (node (node (lf 10805780617) (lf 1026927928967725100) (lf 10805780617) (lf 10805780617)) (node (lf 1080969475564863656) (lf 8412471988117571960860) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 140202833862875) (lf 6051252710184853962766) (lf 140202833862875) (lf 140202833862875)) (lf 141304224686273)) (node (node (lf 8191075032088930599054) (lf 1144037459983581280) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723570860061) (lf 9298239963929923944478) (lf 68723570860061) (lf 68723570860061)) (node (lf 893035) (lf 7305793446681575456800) (lf 893035) (lf 893035)) (lf 3424565))) (node (node (node (lf 1122437) (lf 3539325) (lf 1122437) (lf 1122437)) (node (lf 8486285992611741450374) (lf 13423181868) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197695649) (lf 9150666030031676768320) (lf 141300197695649) (lf 141300197695649)) (node (lf 137455329886418) (lf 140750642741316) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 95667109314694) (lf 837755301926486044) (lf 95667109314694) (lf 95667109314694)) (node (lf 1433647) (lf 138553498501216) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 84671790792716) (lf 14430134419) (lf 14430134419)) (lf 14093889002893577404478)) (node (node (lf 120407194820755) (lf 109964250529850) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564857) (lf 9297969746852769595420) (lf 1564857) (lf 1564857)) (node (lf 8657838113) (lf 108861181181966) (lf 8657838113) (lf 8657838113)) (lf 3547567)) (node (node (lf 10625756967207516225560) (lf 1144050654123114616) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115557138589) (lf 9298023796645367906344) (lf 106115557138589) (lf 106115557138589)) (node (lf 13429734148749317144620) (lf 6936768495413189017636) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3522881))) (node (node (node (lf 9597689991) (lf 13087637548) (lf 9597689991) (lf 9597689991)) (node (lf 101716705222793) (lf 138550143057966) (lf 101716705222793) (lf 101716705222793)) (node (lf 1459221259480481796) (lf 9372063005305799114848) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16980549845) (lf 2097280) (lf 16980549845) (lf 16980549845))) (node (node (lf 14295474329) (lf 756691608145297438) (lf 14295474329) (lf 14295474329)) (node (lf 1071961176731410598) (lf 9297861658262689251352) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 118211594469526) (lf 6936768482219049484300) (lf 118211594469526) (lf 118211594469526)) (lf 70927023841393)) (node (node (lf 10537361549) (lf 1135012668542779456) (lf 10537361549) (lf 10537361549)) (node (lf 12953526453) (lf 8855392004271011168284) (lf 12953526453) (lf 12953526453)) (node (lf 8634112179769926238370) (lf 96767358402586) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244303)) (node (node (lf 1008911880453079192) (lf 136349643374616) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4362592315) (lf 7896044227642150830124) (lf 4362592315) (lf 4362592315)) (node (lf 1135039063399366828) (lf 122056797306916) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3342667))) (node (node (node (lf 1188972293469052932) (lf 15033983072) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 7315267629) (lf 138550948364346) (lf 7315267629) (lf 7315267629)) (node (lf 1035945575395639430) (lf 8707556831907562078216) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 17114833147)) (node (node (lf 10671562903) (lf 878296496611885096) (lf 10671562903) (lf 10671562903)) (node (lf 11216124835161333678124) (lf 8486367048604578218008) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8255168603) (lf 108861046964236) (lf 8255168603) (lf 8255168603)) (lf 70926621089857)) (node (node (lf 52228882915343) (lf 1117009265149542484) (lf 52228882915343) (lf 52228882915343)) (node (lf 105016045559963) (lf 9372026939125384740892) (lf 105016045559963) (lf 105016045559963)) (node (lf 1099004218327990436) (lf 122056126218266) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3424553)) (node (node (lf 95119098552483) (lf 136349911810076) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114325179) (lf 8855401020266358947884) (lf 17114325179) (lf 17114325179)) (node (lf 1080995317913796782) (lf 129754184122416) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3457383))))))
set_option maxRecDepth 524288 in
private def p28191 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xec64a481a91eae0ec4224487989da21e21d8cf9d10c221441e183b110ba09b44344f57812e0fd47ab4fa591d2150c68d49499292150c7d0cd1b10a93e7604c80951f3a357a4abc12b06f925260d48099012e067c2a181a91eaa0e9c3498e0311d63c8c4ab84a912913e3e04c80971ac30d0c19f819c91d7026404b8f8e874f0e9c70186e311d606a47aa889491d70e9c70186f91ac223aa1d3cd610352026404a80970db6150c0cf8f9f11ce23ec7d08fa308320e3c1d3816d11693e8e04c80970a86067c1a7835906ae239447b889b0cb62c2a7d0c679013206a404b8543033e3e7c36d87b91086210435f85e105c2238c2f388eb91e612a447548e79f3e1b6c3d1870d11ce23dc1ca83590c8620ae20c87bd105a20ac3354f9f87be0f9447387a311f53e760a78ce29f37210c4204d619a36150c70186f9110e34d625488709a37026404b8d1b1ac205c469a4d1b8132025c0b9817b1a353e6679f895a9f2f0dbc3374f958a0205fc0974f93868e112a7c8c099012e03fc06e819d10ca0ff41fb88691cee21b23e2c8350f893e3e1fb844b068606727c6c6590cd93e1601c8f8501393e2e27a884c9f1312dc26f4f87889e027c7c2c45d1f071d643db87ca9f03100416e834903393dfe3e888250ebd3df67aa88549ef7128402e80a11d2e02c27a2c0971e892c263df87c1107d14b60d48099004a008c0088019012e3de40cf852d080a0674584887d036e21327bcc855036221f27bbc855035a21327bac82d0f3d1ebe42187ae9ee706c444d4f71835a06dc47848b3933606dc4594f6f845e0b7419f82629ec721447b1885484d717c41354f6d90da222c37488949ed708cc2c94f699e820c9a7a9c22f06120b727a7c65d0b9e1aba7a3c63b0d653b7620185fe9d433d1c76e477d84960cf4750877c9e8f3d1c7a747a387fe3d4a39fc73f0f453d9e43686ff110d3d9633f86d09ec706ac4364f6183a63c9604c80951e493d7e04c80950042004407580ef079a05b27aec843104d26d64da86f50de2255a4dac9b50dfe257a7adc88f0dea21b27accf43049d1e0640d87809eaf112c1a082dc9eab026404b8527033d3d4e04c868b07193d462e986b49e9f258c380899e9e9b1ef47a5c82d10553d2632e86b2835f06bc4744f478dce1ba44a84f458bea0b82798c0991e613d0e3c0881b105d3d063ce88289e7f3cfc4cd86f512a13cfe379870112bd3cf607f84050339068e07f83f70339067e0cf834703453cee0dd8f398ea220d43ba4f21880a3c8279bc6610d653cd639f87be9e6735dc683814f1b5d3cc61f983849e43026404b810b1e411ffe40d87fe9e5f195c79683410cdd207632d83650cdd1d063a0881d0c613cb62a985929e571eec3cec83b0f393ca634586d48f4b1d043d2833c8eff20b43bf47f990861fe2793c23b0be6165240cc81b10313c961e3816c882f1ee420b4f239e461be436f89629e47257c37689c29e4314b40d34f1f8d1618fa78dc0951e363c76141828519d126fe4dd89bf0dc6256a78dc09519a3370c1458cd09e331bec4dd4f178ff2210c3be4f158516167c2e042e38cfe1b4a170c2e1068a0b8a789caf909de2bba35cc1eb047d1ad635c86330d693c46342838a9e1f040c786c4b709b93c2e32b8b0c9e13197435b8bbd8c7215ea5dcc65f0d6d2ede1f0841f067a3a843dc4583846e156c2c8457d977a2ee42728bb6889b15f431a85828893113419f84489e0f0dbc782c6590ce5316e61d8c5b0dfe317a781c36d024e0d241334f01867e0d141334eff987e31a43718c6a9dfb198c2bc4efb8e2a3be61fc86d49def0db41344ef5808e3b220b2c1651de13bce06f8ef1812a01140534eef824e3bb60c7834a9dd70da40e48126885710f4215834a81530254157804701513ba640387c7904a1f1a773c34508893b961b586748f1f012423342cd859a0cf43c7882d0f513b8e22a847c9dc3025402480a89dbf0dbc33a4edd937e265c377895a9db70d9c1b681de961f18cc31d84d085430a84054426b84661652132c265068209aa586c36f0ce52c2607f80fd0a62125c0164b07960e2c2458684e3161d3b661b8867496170dc43394b07960a2c2c2728b06960b13a42778b049daf025c05f4ed58aa61642769c6570cd93b4601b828f013e3b3e17e8ecd8ea220d43c94ecb812e02f405f808d0116042c200836d1d093b2604a80a89d8f20cc3c14739813e1d4c39c87c708bd3b161af84469d87113c2b3845e8f17113c2b3803b08bd1cf639e878a9d8316a424d4ebf8c4a12c20fec03b089e117c0fe8ebd8f921dee3f6877a9d77140c31f4eb98c2e16a42ec4785906a1e1275bc2c501653ad60598e8f9d1e1e12759c50709353a2e01b8e8b013d3ac601d824700b201e2757c5a3058609c2756c6550ce13aae1b4844a9d5320ec40f47cd90661f32753c6090b7d3a962cf85be9d470cf43cd8ea190861e9274fc25b01193a763c188330e9d3a6e02e80b29d33185c2574e87880a19fc7434e978e9e3a56419875a9d2704741a54e9190661da2747c8350eb93a3640487ed0ead3a2e0fd87530ef320943bc4e898c9a1a72743c5270e0e1b5206dc0d101b600b2742c233069508461018211005917ee2fd8e838476165a740c2330b2139fe11984730b2539f62a785689cf7040c26e4e7980da11fa73bc34f0722106273ac54f0b0d) (q (ReplayFast.packedGroup 6 0x2540d18d91129e346c19880f507fa0f5c15b8401113a18540da8860913b1c4c426814d034636444a78d1b066a227248cc6e90dea270a07ac84d0e2605340d18d91129e346c19a80f5113923b63388357936a256c4dd86f9136103d64268713029a02540d18d91129e346c19880f507ae0adc31083350ce6152439a42c78e2619cc39640f5812e253c04c81a706920b7404a81a31b22046407a884d0e26053468d833109321e8c1da82c70c02176c78d8929124224442f38f2306ae33aa163c713029a21340d18d91129e346c19a82c7113b380c33788ec858f1c4c0a6884d012a068c6c8894f1a3602641da8097034e04641a482dd01ea0cc436d835719720b1c3108f1a86af068c04b8d331b820a0c163c919113a24441ab82c7176d346e04c80110042025c1ea80e907fa04640d3494f83463644426814d0e2602640c7894f0c660cd41c683d4997b0794745494f8ce6253a4cdc0b1131701dc3adc75b10661d0a4a7c1a31b221c4c04b8d33129e380c2a387350e5e3d143628e01059221824a8cf991e7e3c644cb494f8e2623b24a4c099012e24561a1833f034d23b67ad888a91d723a447c86f511ed238e02988bf813e1d4441a874500ed1f7e3ef848e909b212c04a884c90f30ff41c2484d99c6054c6f5480587f21112389c713111e21340e981d5039a201442a885101320254008802110f221a40958cbd01d20cc41de8d550506217243cc011004222fa426c88f109a380c38980990022008443e88af0dc21bdc1b58895110e1e8c1fc8f4510d2111443088e31abe09b443c885d03920ef407448e3878609b442e48bf875e03a245dc75300f222ce4128746915f222c379887c914b0b84471489f86620992432c865117e0e7445d4865873e0eb448a484d8e2610e47988499012a223c434889f038a21544528399073a219442e82b3057208542eb87251116213442548a590aa10e440284970132025c6ae8d31109a05fc4458ded0e1e14ca44fc88f10a20e7c6f5484d8872201443e8f3110d204ac42881cf1f15212e04c8d62900b3cc4434809903a607344288855073e04ac6ae47138932025c402884b109a1ca438982e107ea226e16e823b0bf91c4e0d180971a4212643008712909b068c04c8d4d1c0623ac2248f57109a112c1f9887990aa2184434812b04da21441e1885c909b2014425836b1292223a425c7a307f23d544258854900b068c04b8d2101323534402817f1b261c143d183f91097068c04c8d4d012a331c0118011012e21a41bb812b1b1e21441e183bf10ba09b414188611b0e3d4c10c48058346025c690809910aa067c475847d0e0a1b14389c861059236620d8c01100320da41b380888347068c4478805036206a41e384490e2606c438f84b08e27068c4478713036206a439088eb10a91c4e38988059f3a2142389cd1b0362068c38981a90e0a223c1e3870908911c4e0d881a31ec2223a382c4970a663dcc29741b1834606c4447452d9eba21021d8c75d106a20120dac097113d06c60d881a907623e3c29687050352026404b8497033e14bc085819d07fa0f74287887d10da225443481b5036e19f4428884d0d82212c79a8f908e0b1b6c7568ea08a5b068c447852d076202640d48097033e14947c781b10e0a380c38c8711911621e442647058db63ab47b6452d836222541d881a90132025c07f819d07fa21a433e81a3111e0f740cf850f0a5a1b044208f9d108621443dc8f908a5b1b6c0d78f6c88fb026404b8f80876306c41d8886d1c06068c44a86e91eee222c0d7888e876306c424b83b10a66346c7bc88e887633e947bb86db034606a404c80950a86346c7ce8fa311f23e7c45a871902da23dc06f80dd071e23b447284190c8e0e9e7958326836306a40d88f551f4d06c61d881a9074e3d540d181b10e0e150c68d88f88363068c4478e03035e06c47b3888a874f12c40d8c1a30352026404b83a70e0a1c444af899b036222cc79e88f887633ddc43643a79a6a380c29f852d12a106be1b88eac83470e9c44d81a312a214b444d83a7034625440d481af09621a4c24b8099004a006404b899f114a1b8c0cf8f8f01fe0674701852f068a186c23e872e834706a41d381af0962026404b83b10e26068c452c89b074e125c47885331a350ec60d783690352112c1fc83b0913722bc0d783a70d2606a424b8099004a006404b889b033e3e3c07f819d068a1b241fb852f0e5e1cc430d847d824e19cc31b863509be1644242847c913721541d384971a3614cc1d381b1129e21b20d7c3a71ee2226c79081af114a253e38984b0914b2294457c53f1c0522961d3887c913f34dc1648e0a91373dc41d381a91136227c4548985114a2544475870f09da265a452c3a70a5a3dc244fcf71113606a41d3894f114a14b444f88eb0e1e13a4457494f9ee206dc29f84f509d6380c4c5870f129d226e1d384970a62226a7b8c3a70352125c04c80971ee214bc0cf889b9a3623bc47884eb11353dc67b883a70352125c7b985331f413dce04c809707ee042c0ce4f71874e1a4c0d48011004206bc7c78f710e5e19cc32c865b01dd3dc670186751d4106be0d789511ee222a20d7c1af1ee6227a0d7c1b7035d3e9e296886c9f4306a404c8097033e3e821d8c3a70352125c70188eb0a66346c47886e111f50e9e1d883a710d9252644586dd1129) (ReplayFast.packedGroup 6 0x15bc2bb863e823b047441a4fa580963e927e0c0411f813f0e02980769f83096c0444fbf819605127d0c4291f413ef6018809c9e53047c7944fbb85ae3b5a7dcc03908b93ede26a88329f6b167c3d34fb380a602c27d8cfa101113ebe14b889c9f5b0464090834a9f57014c16480b29f2b014c0594eef819603aa765c68b07fe0e1a73bc2c51d352c160bf8f951077001405848398b360b142f5483584ae097c1a5483380ba11ba416c06b01792096059800704e1208e74a882185823a6a40fc2c101651df6018877c903703fc777480f80be3b2a39cc44f0e711fde13c8f1c8543025415047e189ea2c1222ec44f08b9117e227845e88e31144238446f88a211ba3e0c3df1ced1ed63e087b48ee31f043b84631905a18c23b3c82d0ecd1ede41687e08f1b1edc3c647658f6e1d923d5c8350f551fd640d87f68fcb20ec40f40c79076031a3f1c83b10711f7641d87f48f6320ec3d847db901e1f8a39bc8250e6d1f4641287d08f4f20cc3d347d990661f92318c8210c611f5e4118630891f1f6c24747ab8fb2123a3d4c7dd091d1e9e3eb848e867b1eac19e47678f520cf239dc7a70679031e3b380c6801b1cec00647378e6e00320adc15b014d3a6e2508e9a9f53010c2334fa78e4a3b920edc3ef03b519c625f8670828f02640a341438132050a0a4c0990291052e04c814a88ff115423f447988aa11e2061c097018539e622a8e78828b02640a244c388ae130a055c0950155029604a80a488f7115423d455f88b2157a234c45308d1119e22984668183025c06040bd812e02f2053c095014d1e3e229878e8fd7203c3f54fa58696048419780e89f471f143a240bb823e3cd412f82570fe202ec0eb4811859e0d2a3f6c7ed102102ee3f8809708520c241a5806701753e2e08f8f8a9f4310ec7c84f9f8096087239cc0390536159c39c4f9180c23e427cec28b013d3e6621482d506393e46031834a9f173e2c075477d909601dc1ad877c9f1f0a2c0514f8b8036022278bcf1704953e0677485be8e9b139c03b40938f6e1d32048c091001e024a7bcc05910953aa602c8f1884470cf43188ea90f4d086e1118015043502fe04b806905b202fa7bbc4b90a193dce0c8834a9ee300240994d5d80721ce23b7c73d0edd1eb619e87c10f591dae41a876a8eef35743bb4f6d804e03ba7b3c36708853d8615c822288cb114c2324f3f812e141c0ca8f3e9ebb33c46cd814f1acd3d6e3a28751906a1d427aac20d04c93d4e6aa8a889e8b114c02784669e7f051400d80bc9d9b34140a98d7499731a2436a43019d9a0c02426c03110992f365e68bc70dce2f3a3c1ccb90f053cf61b48d33024d3cd602f8f29807e0222791c6c705b61802790c3fd07113c6e3a888350e8a3c6608a80769dd73bac0aa8151197d3bae66481531a9d3a862a181b49d172a4c54486e7151d380e34b8db49bdb103417f47fd905a1ff23ccc7b70f3137ae19782189b1f003c6c74d9984ba048c044481f903e18c26c9c04502be032c0784d91803a08726c7c01d04313576407874888d7114c2354d55951a12a45414d35822a01f23a3c1730a7a04540dd407f904a1d1c03ec07f000201f2699c347088534c61808d218e8e20943ca4ceb88a633aa68dc0ff1dd533ae026846a997320cc3e14bb7845e0b7a3b4c76910661dca4e1c05f1dad26fe24d89bb8b6216bc31f49b5881a06f24d8c21f065e0d2a4b1c2c1015d257e31a86390d6d256e3428386929f116431f494586d2110a49ecec7100524a62a481b49233047c04548f98a8612c23acc7b70eb123de0a980a091db10540de48eb901e1dda474c79305fd239e3c188330f21239628184de8d63197c35848a5812a2292470c097114b017c05e489d8062027a426c09d0e9e1d4441988350ed21d14097800500f1212e01880788edb203c3b648439012027a420c29f062d10fe216843f0695202674685c08f2f1fb43cb47f1830e062c1a547bf845239d23d1c7ed10111e7e1b681268d43125429845ed8bda126a338c10709b915061ff8f2888430ed419c83850096081420ec0cb0059076e33c86df0bce1afa0dac61b096103d60d180110042053442680f5065a03a40908d9081eb21341c787130346025c07a81b50db6108433888e911f23e7c47b841d0f72210c42081db0e46239c47988fb0cf21afc2f085e71149076e0da86db0e2603d433888e9109a0e3c0d18f9f083a1efc3e087f1029a025404b88f11b22076c6718d330222047c646803100a61504252899a8ce310840da80f5109621340a68713092e025c095889d0ce214cc35046718f460f544a283350ce510860da80f510961c4c334879f084223a4095889d0ce224f23cfc1b501ea212c38988f9025622744a386718f461cba210c1b50db621341c781a306b210843df87c1107e1ef4416879f0cd203d442587130c860c9c33887a30e5e227447288fb06620ed433c88e10d3616d478d489d8346364404b85470d4334cc0bf8dfa8ce306d436d884d071e0534389809507ae0f5419882b70b6a1a820dac0f510961c4c70181b511d604ac16387a3127a251c37a8944858f26fc48c895f0dba258a0dac84d029a00440108671066a196407840f5909a053438981a31b22253c68d8335036a03d44768e0281eb06d44268713029a068c6c8894f1a3603d42028335058d06d64268713029a))) (q (q (ReplayFast.packedGroup 6 0x336a521ca45148613a45254cd3820a00b257dccd90ace3452422c67922221a743f1884495ef0a5c148829519a52bd657d8af70b6e2bd28a9c4950c2a175a85fc649217d45467a588169f0f1ebc41b4c5380723e1a628c05300f1313e0368ee2989b012c0744b07819203a23f0cb070fc2313427584e718a1313662784f118a51f8627987e109da3132872c04b21ca03aa8a7c61b095545360b78530907720ec097514b881a0bea8a4c05d08e13fd620082de8f2309fc16082ff0f261e443c28e951fea431a8a3c14f052e02828a2c10901fe022a8a1c03d216545061b6826690132024051513f857e3b5a89ec49d09aa425a89dc1210876078289cc183017944de0c188e0a26b048c899c32d01d144c63ab8763013e0004058512f8b3e09d2896c05908dd44ae01c809ca253207410c51278be6449611d85909df719fc2918efaa247148c77d863b1cf5448601682350695447e340868309350fbe1f786bea23b003c00e8220a2370b6c88cc18b01811cc639987310caa2c326aec44f1ab9445e33e837ca22b074c1df8446a22701ac76b51118cf21afa887c5ed0da544362d485daa21719fc36a47df82fe14043ef80b09e2f1d4c3a887c71d863c5c22f5109806e0a6c04f51078c3217fa882c4050db10a8602382a0a207079c11582709e2f01643a287cf00ee01e4238835b1e2d44063c087a0a16f42dc7df50ff892a176287ec067085543ee2678fc6a1f3141c0af8fbea083177c2ec8681208143de0c680bca1eb18f42d950f382e202c265ec283197943c60d582fea1df3a543c850ed8aa63b8a875c2c11d2a3b1c75b8007218d26fe22a89bea1d3141c0d250e78b5218023efc7650fbd432e33290caa1cb03241a550e3a13a0c0c07f8f34a1c3001c03c4eb1806a3ac286fc0331fc93af675e81faa1bb090418c50db902243660cc80bca19f006c0774eb1a19e3ac286bc5530c7d43063b58785218204ba86ac5050a0642aa869c7ad1061434602e84a10161433e3a285670f8a117a3f7c53d02f6129402e84d50a321fbc866c76520c5432e10a8338a0d7045483548a583362292864c2c50169431e2cf827f04e1431616090c38b3e09c2407c0651dc6203c23d50c1801209c275bc4a71d6d42fe1a9866aa17b0b2474d50bb86920b7a85cc68b07fe1b4a85bc3fd029142d63f1869aa1670aa476450b18fb61f4a857c55d03dd1dde3bb81baa15b142c28490ab8ad615c431f50a989c611ba835c05320d5429e11b855b03dd42962b38ea6a14713147f9509d80be204441a909ca14306440c98835213f0d2c84ec1231e69426e08584e09d4f166c75350998a02128c3d3508b80be422c7e05097829e14040b985190fce1fa43b587d1025e00142374811817a204476b5095a08e028a849c2d905b60d2a7e0c05f1f81424627381baa11f0664846c19b0695422e05e8ed70246046c408c401102112fe25f84dea113032c0a450879f7a3aa27f2cea900b2127426a8fe4a10b126c0a4868d070d3ef63a287511f79420e06684d709854206104802ca0ff0cfc0d0507d8b4609c283dc04f0a1614247e2846a9ee7064c7b95079a086126a78bc2291e2e1efa83bc0531e3541d60918f90a0e7007410f507193763aca837cf5b1d5141b622a8ec0a0d705ec29e9063037641a64758760a0cf1d0c74a9062a0cb01bc1a55063894a05ec0584e9780ba12840b8814f01623a5c04e50618b523ace04c8eb2a0bf15d47ed505d86c6049a82dc1151f854166823809ca0af00f4053400d8e7a00321bcc37906f6088a82ac2a90155414e147809e904700e44115045a08a3a6a828c03f0115413e074866701d541360c688e0a0970d8419c5049813e411e7c1845ea08b1d743a8809ea08716b4820c5ab0c7d40fe01c90258582409474d503d81d203ac3338338a077047c7e0503988e20afc2c285fe9047208c04f503789aa11ba81ac2831f9f168c0f28fcea0670084075503184fa168c44e87590fbd40be229849aa05b18f426e502b894a3e5280ac04d08cd1d6e7d8875b00e93dfe80a8f7881e711c47bf8e9a81db03cc00980eca0530a3c123889d1eb6212a813c031204b1d74811c751204309f404f501f8506027a2e4c5c909354076284863ea0373d6c04f47dd8ff61f742b4501983063f4280bc3fb12b53f6e2d482a31fb540567ad889ca0270a0c44e874f1d2a1ffa411c8230e9d404602f81c30316061c41a8088904b1d5c3a7873d1d2a2092749c2a31d25403e410900d8eba1d44050500b85523b82804c74f0145401e027857508d5401639a8733200719fc36c4fab87fe1a2c36c47d78ad21fd43eb47ff894e3eaa19ec7ff06793a7674e8270a0031fc405e80c100ce0b4c1a54fff817a019c1a54ffd8b523f6e30c85d89f63129c7ed4fa39f461172749c0410c32096c18c8f99063e0b447d88125824a3a4a7fdc5190fd61f4a7fcc65f0d653fde3e687429feb001c0574ff38f8e1172790c68f1e413fc61a58fef820a04240164fed898a117205bc0b71d1e09c27f5c1e504e13fa62328fe78cc615ea7f2c7431fc71f342374fdf9fbe09c27f0cf9101113f7e3c687de9fbb01240534fdb80a63ada7ecc4950bf93f5e36c872c9fab11040ef4fd38fca1fea7e8c1591f7d3f3e16482709f9b0b4c1c34fcb80d60afc0614fc983d600b27e3c4cd0c7d3bbe0ac8eee9f8b) (ReplayFast.packedGroup 6 0x46be2ae91aea45f0fdc91751a5807e46928d3c041234d45262509148a4070fac90143298c920ca288bc3eb222d3e067c0845ea4270f04909529382063e22948c6571f2d4a3e30b910ca51b16148dd528b8c4a176a944c33104354a1e5698a930dea2b52942c435063d3a7e03284851d3d46b63ab85a323594a0e07f81a4a503151475f527f890a12ba93ec35f089549ee30485e8a4f3200c2e15277890a49028d7c68d0b653e861418fde89b3040c26c91be923309941b9411d807e246408f8159023a3e848d75275807e047c7774edd9dba17f2939c03f08aa026406591bd00593a062a98e80a357012c8d552718c42176a937c049014949b62418fa8a4d7121c7d450a585224292934c15d06fe06140a1411da4d2022c08e808ca4d3018c0308125106a0242933c53d09aa127428c526580ca121448cc03f1231498e2a284b09d3f010474f526191c23fd44e1525f86e219ba92ec0392041496e01c9022a4b33d2c3d9525781a600b292ac05320c5494e0038f18929f115c4a752518f96024c754506780a6419c78c524f80a205bc05e524da3f21d0a03ac075000e07ea768c2c31da1437615f90dca4970aec51f52498c3e12ba7e6c1830a1603047e6922ca48f149c36a524580b240da921c481095d490631284aea47f010c24184649e4305047904ebd9d7a117a91ec0cb029548ee2628fb8a473129440f5237896e136a91ac61f090e12ba919c05f1f7548c614780a294af0b8452b514580be23848a289c2a45f07248bc52158776405a7a0d2151e8242fa916c0cb028506060ac8119030247027e4c45500de3f2281bc49d206d48ae2a484b0a4531b5c2a083f907ad489e2fc849a8ca719ec34e43278ca60c9a7aec099012a3bae7758f5ca44b08ac2f28e74a447125c38281c90a654886322921f86ba19aa869c0f721a5487624c809711360b8290dc3310441482e34e920b107948661fd82dca42f190c3354b098c9e0c9a20dc3590c860e5433d841b16121a6a90ac6490649484e1af92118cc20ce2907c71b06d63ab2906c6550cd9482e7ba83268d8319e4360520987aa0fec1c64f7187f61802479c09907763c4246fc8df05f223ca137cec71d2209cc137848d1ee1481e3f18828a40b100c88552038cfa1b027dec03100a63ef403c4cdf8c32337a900c56120b147f632d91fc8917122c09751ff87ee111a8fec3650ce547ee1b2865b067147e6250848e8917122c05851f7857e0c728fac6230d56176a8f9c6b512a147c60a78171116947be31d86d2a01f09f480748ef8a22145447751ed88aa115c8bb487d90fe21f401651eb86d61c3c40251458802022c0469145024608bc1a551e98cb22c2a8f3c6c9031e14ca8f2cedf1db202228f1c3c3089143be05a90ef05fd478617e835505fd477e0f28eaea0a700dc829405780d63b8a02ac05500ad47760af80a49f6712947d951db903e43bc17e51d982d63bc24b1c05312c5475e0af8ef08557011c1558ec8a3ab011c05351d386ce112a8e8c06905bd473e4598d34a39b05bc06051cb8a8a12b28e4c0650119471e26a8aaca38b0b5c889417580b605d405851c3823e02428e0c0cb1fa214248dfd04f09a203aa6c8c00f1b2146f600e85831dc51e363c68812a37712140328ee2a37312a455e51b78aa6163a8dac0451d9146ce01e8ec8a3633b3c05051af830a075a8d6c73d04e902be0b881bd0eea1dcc3b58e95016a02bc2458005025d46ae1988218a353058479f51a784aa07ac10c51a58192046c07750398ae615b431f432986a60ca2761c3e90f59162611485889067012c198821f004e07ac7d245898a9e16223d4c4a11065123e02e8e950f9a40e40594321866618fa099c59f05120ddc24787a90eda1cf40998009225d07f601d8ec30f921cf43d1856703ca0a142cf81fd225e170c19083750d260f628d1c2b1015543367db805d219a1f528a6c05909aa3fec2374fd382aa028a2cec54f0b3a3f4c73a48338f9a3a5402e88330162134c8a65103a20639d2238c05908e1468614b809ea33f05c43c85183882a460a8cec11513a510fe05e81df00ce01a421f519b821613728ccc1831059465e2408464a32b033c26151938a8618842555191831a20b28c7c6ab0bbd4636217918b84b20c7a832c06d20c946260a98b04a30f01242354f6d80b201da02bc0570f490056013801501dd301e0258f6d04412fd660384f317e9461601a905aa30714fc0e0518187f245e28bfc387029145f622a849a8447153c111517b80d611ea8bcc369088d45de08184dea2eb0d1c19f812693eb27fc4f984e513e941ce0079072917f014c01888bea2e727fc27789f6a2e3012c077916f804e087a8b6d0730111433e01f90cf011145ae1c98a62a2d31284419407f80fe1d4a7d9c17f1f65459e120807ca2cb197c35751638a4e458620286d69a8f34bc69e85671a8d457e26e87e0a2bb3f148acc04f08d5337e151910c97b70a2c1438e2097b32f6457bd15915ed2f665ea828b0512337a5eac29919d12f4e5e98beb17b20e445f14bd397a62f6c1cc8bd497a70e541d18bd281fb040407e802ca2b700e404f498b80a6262c0595159852e0a62582ce911d2a129458251578c2a443282cc03920b13726083802c9b7f162c23f4cf5853a0a6c6df429999ea37c414c8dc299eb0a4c1478dc895ef2bdc67a9155851a)) (q (ReplayFast.packedGroup 6 0x2026145909900c600e42cd860726ae03040c1880900c6426414593570182062c76b806900724b542b092ff1b214d5e01c92d50ac2181c03186db0b6a0b4c7c586d720020c1c14f8e190d6a1a5c63686bd1ca53e2e16982cf1f164bfe12c8ffe90130a7c70c88091aed426684c86071cb942661458039013e1d5c3d185be9bbf00e4227859b25aa159c6ef8d592132027a851c259063940662808ff382a604ca7e6c5011fbd3e9680c81591f993e2e87b818d0a8a4a8486c800f003a01a46c882d3043e0d2c182836303bd210621a88409e2b159c6f345bf9cba375c2cd85670b7d201e2b38de486eb18ec3574063a6aa4d0c1458d431cbe0dd47f98d5d0ac200e44038063029a028c3ab87530f461f1c22e84c51f16329408f825b2076433c1978f150c0a3e647c84f8b8072053405187530f8e117426288b30eae1e8c1ba85b50d6a014c987881d1e2a2b4437e86ff157e074c54840638072201c1ba804b2146329412d903b1f16006c0318061098a11743e487a31e2a18147cc8fa4a14716d401c88e318a6044426280ed103a1ad42798ad0900f0dd472f88071fe71a5c70c48078072201c0a680a30eae1e8c97f8e5c900f3974025803925fe3fcc403825b21463e2a7f9d2ff10161d6444e8ca486eb00e421a829f02ce0cc495e83d10d260dd4025859f0b861584110802703c603c413a84c51fe61e1a4cdc05313354d5614593539aba4d462b38dd6a69f0cb41a54d478b6a116c6a351f7913a1d448fb534d81963e929a5c1d509614bfe30392fe98631b8c36e8c30a5ab181c96a48098d2e054c40443ed886a0fb2824c56120914c7e302931ea6930a7c944534785162272165c4a700a61d3c3a98e95116602c405982cb00ed4d163139326a687189c9154d479a8e0a2c6ae5341894e4cfe1648825904a027a99ed01d02954c9e2a484b2a013027c3ab874f0e7a3a5499380b28efb05bc0ee43ed853e0c7a165c0f707da0b2c3be4f17893a3c5a137c37702a609bc80451f780a61d143ae884b1f2a09048fb533b84724482968c33125a14c8699084dca60300e422f8fb90ac24c0299cc0a30ac2411a419c1671065426684c874ea0a74b7426d8637096e4ba48d28167067101fe123807f20a51d3695880590e994b8e29e92e2a123138c848530581924c1299bd21301d94cd624e91668f4f11640f6802c8b43168427f87a6a66708ec2ca452d8a5a1afa998c32b06e53b3e76791a0a65f0d7c1a5532d8ac23572995d11304763fd2994cb0f17714c9e00390c2a64b0334268532386ea1a4c1ea5321896e03aa98fc59f1f014c7605e801b01d20d7c0eb531b865e03b298cc2bf25b14c5e1978372a62b19c423f4ee987ea0b7a2e1c45f1dd2170a96dc0c90059438625b8e7b01d11da60a892ad0ed24b6a01dc0350f16159c14882470f9600ec04990e0a6271ca4224531187f21b5a987c07700f204441209170a61b126c985c68d07154c262c6847ea60f0544956c37725594c1606581a0a60707b42af5301898a45c297fc59b0b814bf63658690a5f7087c01380f0a5f303c40138220a113057c84447dd8a9e1f742c347e5865e45c23dfc7e50ff61efa970c12325c14bde1e4821ea1770d1c85d52f59d8e431a979c3f70786110a978c5671b154bbe1d18f40a5db1e1486152eb82d60292974c03f0236032407552e7868a06827e5c25d04aa0d2a6ccc161029106660cc8d991f954b962b0877aa5c7135428c52e1865e31326f6c2951bd94b7e1fe83d4a5bb046c064810ea5b705cc49e469d8c62170441e869ca5b31e2c3e4873d25af167c1428feaa5ab166c7c04fcb9d7a0682752c3fb05bd0666020805f03323a926ccc04100be36647b94deb808209746f542ff85fe05bc7e552d3804e0862752cd99069524f60a889b48ef709fc75240758ef622cc03a47b1858609fc49e451982e6140428c473b8f621cea968c0cb02c2313249ed07d127a429291ec50724793fd64168ff522254b3e1fb8442a59b057c91652cb82aa06f2964c05f00d61222963c2d301820fdc18d5081842e4202962c259065e086a961c52908fd436603390d8a583030c00d814aa57f0cc40b392bd886a0f6a800d00104364474129825919a63ffa800c32f20024aee1a492b980d2204295bc2d301814ad6035882d030e2042959ce1d02a635ea8d6c4b709a13e0e0518f8308b93a1601c815306ee46b40514cd385a6062c061480f823e3cd2042c08522260b4c75e909c810b444c169882d00be097c40780851dc611ec0858e84901f097c88982d3059e20b422a923300be203c94b847f0b06334a83ec1e520f94ac624f912ca55f0a0c6c551678a021e9a603c331180e086c0889166a1b7017c86d52ad8a0205cc09852ab832a02f2954c01b01794a9e1c683fb1dad4a96065816100960cc4078501d8a164072951c4950bb94a860c680c0a53f005c0158218a53b199419c529b8c6618e42bf4fff8fe23ffa94cc0691dad4a5e085834aa4530f4c09b83da99a7017c04b8835010a334a75ec11b1e69136608384d8807700ec75e51c182b247023efc4a50fbd425e24e90969ecb3d94914441b8dea106a8a6c49d2299433625090cca52b00d478c48398c1220e27a0c3531e81479e2a391e6a42f1bc490b4fb789423eda7e9c0311fa523de14e88f699eb0a5c67a5135807e44d288ac35f2229) (ReplayFast.packedGroup 6 0xa1c0c08e18876f12944cd418184ee060401f83b70c4a356412d83312356463418c831f234e0074211808905ca046c2d48806876f060413b817908b60a0c6f1825b1b064d24165c14d240106060c082770072113c1738dc70c4a350c1db8f8520b2027426285610ea63ff445982cb180e3292165cc8b00723ef40fa82cb1bc90ede13b8039029a053c6ac804b076e1f2c0498d2f19490ede1db8d76885f053c6bc42578196056407441819c3205e40c0842f04b6095c3ff8167091d1ffe217825b255d123e13b811f086a075c0f088010c4a0c6c20082e5095e16a47fe910d090a3cb474385fc885f09dc2178167091d10be01f82771b72189418c831f084610bc7f0811b255e0d2c11a91aa891f047c21a9285012212a40f04181830205340b38c851a4a3ef482c82410ac207d49a48d8a8303371c24782770072374c1208181190a31443a287430f8a3a5422f85611ffa1ffc6dd41818c4a116c21a831b045e39b40258331257e09641e886a507f60b941c6818105a139b63128435063608bc780826706da0cb407692bd0cbe134431e82e50afe3ff26e9c62504ee4a146428e6d255d123e31282771a4a10d4942831b045e123c19892bf07a21a941fd838d1f5a4b426e3c1791cb535661418dd6876f032c22f845d0ac2131487f85df02920edc0784d2f807239b41208c5099170a0c645480182f21eb61418de2891f0a0c697441d98a243747ca41799f1605e420e89c305a60b3c15f88e10516123c031803901361eb40aa80a30eae1cf4400819984b60662400c03f00be025c2da82bb2186217c84e81e325b51eb684592d91b8d102e4e182d3213905e620e8d591d3e3e2c145848f007238640aa80a30eae1d3c3a987550e7a3a543e687c711d6117c22e8d431c86128402e90d11d3645248b4817502f208ac2cf90bd2152139c88181c11002102c3d64d599f16123c6ac815500720a2c05187530f8e1e2c6eb4d598e72371a65bc03f011a41d4048480986320c7c1fa842b22f1201e1a582d1063a16fe1fc860085a30b4465b448f8b6a1074247828b04b62022247c28b1aba107424788e102de270c16982bf0072018c1458d592466159c403809f18a61d5c3a78755098a1e8c39e87cd11d616fc86184af000e12146e9849f08de42440a692e9213935664e193191b15351e86d8343067e4272404c29f0072116c6c19349029a4ce2247c48f083a096c404448f883a0a2c01c8f811a8e1ce404f8d5d0eae1d3c2cf87a31d2a16fc7e08807095e12146e98e97094243442478d5902de12547f9c1611f7d3f0601c93409f030a2c03192f11ab93c5e21b831e9b3b12148e44cb785aa0d2a404c28b1011107620e8ca49363055464847c9891212ba3a6c04b003a019c4d8441d9f823c5c01c828b013e1d5c39e8f810072027c3a988b3252a00e404f87531166314c2628d5d0ac2301c025874f1d221d5c39e806305ce367420e8da900b24c3c197874d1b7632dc16b80bf1b6e423c060474d80721f343a6441d812e1154035882d222605bc15f87c9218635440f1841c9f830a2c7c58039022a238c6a14f8b80c636ba78bc0390516027c3a988b30eae1cf439c80631b163c5c7c58d2e8b7f181430f85be9f173c647c0c00700a244fc8614f178e72018c6c587531e2b22cc8c24e6d80724d2419891ab0ac2009c22f8c4d0f9604440498fc29bd304544cd4c07853e301a6f3d25304e1360e0258331269246ac01381ed1dfa03c265bc0391e2d21063e6874e90134cb49a447c982a61e0e1bb912f001204b2398c11511c5062e35d8e8b0dd21bbc55e406380c6062c4e180630316017c66982cf0e6204947e0473180c60b3c15f818b00be334c919828b0f061f221f6c15d03ad062e031845b1b062024031803908b61cc41f6911325423b5c06080690316210422f88071ce6379c7ff8627214521063e187cd108212249a24841996e39449228e6c87db018c398828b057e0b3c16987c91bd24bfc313934508820b4c167845b07da12242a48039232220b4802818310820dc48fe92b301461d4c3e393009bd31cc44048e728f93018c4048039100e117c3e487cb0e7a1d64051814d1bd211042a4862703ba07840c6900506e23ffa6f4d2d71bd121060c3834a8fe316cc24d473180c61cc476b80c100d23c5442082590fe12106031880901823b5c0348de703064a84889844f10820c743138e4f1cd63614712849f20313c56031880900720a2c39880c11dae01a46f3818b2542166c78a831d04ce0dbc72f85492009379e21d87f08e630a2c404806308b60afc16987831bce397c99384890a9211040318039232220b40c1873107da38641378d768e6340143988b0d0c661b626f3c2bf00c61e0c01c859b0c0a0c1c80047838072166c4048f1524561e0c6f34f158c0a189c78a8f809c47143424d47838f161e0c83e4ddf8882189c18d480980c6202402f903b00c620244e182bf226e48cc82680390516377c403845f0f921cf496b8de49013018c22d88091b070b5c88984892491202684c828b1012018c01c844f1f1639a496a8ed7222603040348e4d03061fc424e8d8304b214044208ff31c454b560318039057e0b3c1698fff06864b5414f8e2304de360c0ac934ca5ab018c16782d31ffe096421d859f00720c7c30290019f0215848004f8ba5423e2c9318561263d)))) (q (q (q (ReplayFast.packedGroup 6 0x4b6e13b8c52a097003c8258464a5af105471252d5961e3fe281ac7570e7a40d295fc6270a954af67698f8d19d54ace0269196a193129c8644de9806237a2957c4870959238e018828b11c53f0e145933e9f473e8c7e1504b88f2313c78642018402412a956c5251e194a1617c8a1a948f292452685b7148d49b61e883db0d0a0e32929c11f02ce075a7fdc17f1ff5494697b821c99eb17d420186d2849b0d44126429999ea0a6291fc28f052e376277fd04d05bd31b694392511dfe31b491f52518dca1bb436f8c4498db1bfc3748c6ca47f1b9436e8c4098db1bd463651a38dba1b9c61c512782d6468a816d17b00d63b8c257882d1dae042c8169126a20317dc11d8dca9b33142c6cc50eda4da120c03290ed220148ce2c58fe6a437010c7d484650cc615542bd5009852e0b0480452018a0e02648be51f789a6472631f84cd098545fe24391caa2d3003c0378ed508cd455e2e884aea29f4aac0ca840b00d23a940605145832a14ca89fc61f248544f67848bb908d5441e3559156a207150c8a75101a4da3f9c91f50f5905a12b4292917aa1d3148425850e38c2e12c286dc38b0d1e4c32868c0310145156e11b855b0b2543060b890d0a17b02140584ffb894a13547fd9168a1531c9433750a38e4e19ba850c6f525dd093619291010499427e33686750c6a0d042c847bf8a9e1efa84ec0cb25c2026458780411f224274071811b06963f2c0f5821f005a198c4a7509d81962c3c82792d109a212e48bf50998aea49aa847d08f213230dc3768c5ea1331bac3818c46a11f1bfc37e86e51875422e025921aa0fb03fc08080bca0eb1b74548506f83162b0282cc5ab0abd414e976875c90030a2c400504d9dae100405e50498a3e126a81eca2f14460bc450e42cd81f20b32757c0031d5d40ee13e8800a06f135443d501b8d560aca473c8e705f9404615683d29ffb04e40b64fcd881a21ba7e0c05d016d246e206891a9f4304544e54f9d94c629c41cc8a909f1f01340164ebd85ae16a488343a787220e9c3e04b4196aa0e645a04e2b85620292714c0eb06c603c23bbc77700f9383e3b981ba9b33032c1c18d989b9f137431d90f49b9715642c84d9f819605b26b4c14f1ad5351e018906f1f3933de1b481268a33011428c4cd38ac2494422f4c858ea622cc94a480f88560c7a3f3c507032a14c23bcc507032a0512205c19524790a960658d98833300cc0cc425f854a058c05541fb891212b20cccea90536406a0b9c63709b902168458cd9010902ee0af8fdc810b02140cc92331c6902162058dcf1a8e02140cc80bb19b238a205dcdcf010a066405d8cd919ed02ee6e78cd904be128c05d80850332367c6e58d69006e14f40a781730a02270c15f82cf05a63edc2d1828303ca3fac860824106161e1c3c4873d0fce1de43b687570a3607ec9568f8f0d7a15847078e2b190a38b212fc9c311c20b3c85040bb9a8e00fc042805f19a6203c05d883504be40448294dcf99b2066467d81991386238415f82cf05a6427485090d9093e11446e78d6d1c72168c0f282831f99371e2d181e51f4137162aa85b30c6615ea66cc043090e4512489c285051633523f4c91303ee247a081c10309c11cde14382831b89066684581988a330a9497541998332102e4e188e123660b4c87141998816270c15f819925b23362205c40b03323452097c4d502e6146428081510fce1fa43b587d10e6e04ba3c1c2890f0504b63b7812c8817371c47081870815371e22d89c311c2189475f82d31d7a096c12f8dc7007e450c91990d903223f047fe4ebd9e6a3af40918dc780be20420ccc1991b8d40662ed85df0b5615fa0ccc8e103323afc0e380baa00314f489e419982f2396c4e182d3059e23840cc8ebf0c4a116c4e182d3246640046a38fc0a003351c470809b13860b4c01f8ffd032242727fed305034205b41a18fd181fe40f27e0c54b086e188c64286ab1e164a6c7eb43ed83060fb27a3c6371e8d3ef635e8ac09f6f3af484f4f95a3da14ba311c2a70c453e2e07f81a09f0b052c0a2815d070d3e0631e85908c47188c78b4e858a4a137273ac6350b6539b60b3833107a11176198804b08b9386e33184d10c7a15fa246c12d0262002424682749bc7386c0a98d789ba743a40a44d8b879203ba603c25904a60d2a3eece1b02aa36c222ec45f08ba158426292f88faf0194242847a8e6f001481b4731a24208e41a541818682374a0bac5a70fad031e51f8313150502c60c08dc71a8602c4398803f02f2301c6298039013e1d4c3e3845f0ca21d3c3e68e95089e36bc72184a100ba45248b48e9b1d2e05d411584b510021f7473a81e50ff6031c39b4731a50200fc01c809f180e1d3c3e68e531f6e390a20ec005025902c60c080392092350c6e38181016200e465287311b5d02c694086250072027c629874f1d2a10741518ca500a6394c6c584a50bae02c424a816f02fe3f446bb4d8b898a4a043128ebf1ca612948fb81d31b15107601c809f0ea622cc3a78e951ffa378c20e84a7094a39a26f2d17d0911378e2ec8ffd0b323f046544dd3867e0b926c5c03911c647dc08893369ab307947424d2f854e177c35690409a4b059c21a81e099170f1c18f4c5589aa14ec35e8c54990b0a9c8c74c07890a367451f8311095d201e1f9831c9003168c7e047ff8072123e83b809c8303) (ReplayFast.packedGroup 6 0x184c1d38a21217e20a43ce832903ee3c2453c46139e2218b41ac86b50db619a443386810d6e18dc32086350cd620bc40c86130bc216cc258849b0a861432340c867223d19a606e86610d6e1a0c340849b095e007c22980891bc918b635a86db14f622241d38a690cc2447c35b43a786b20e9a203c2cd06b2146402290b30d6a189c36d91d71e220a841738991080e29ec53483a78c920e9a203c2a10a3226441668409008a42cc35a86270cd20d6436d82e71e1218b439984070c26205c7a5866b217e191453244078a32011485986b50a86475c04a85e1080e115488f86b70c6e18d428687f0880f146402290b30d6a150c15089911d920c0c16684090c4e475c7888165012a12bc203848908a6447c89e4407810a121c0cf8407106a4ca48d2462d91221ad2166c519008a42cc35a86270db63b2415082e7059a0c0c187899114aa2a34531862d151e42fc41788190c26179c4488a92859b146402290b30d6a189c8eb8f111d920a8440a82cd069a0d741a8921114d61c6c53148158d6a1b6c1738a23145e28843848305146a28741f5867d04850b3628c804521661ad431386db23ae3c4405382a105ce059404a82cd14e20c743168a8f102a209c7cd883111231c1c2584831951a21bc36d8a930e660fac33e8543036e178c54590a7240611dc54385171416067c20080b9260a00b223bc671005a11dc08684e0902b42fc3358a630c8e039c542462d8d6a184638c84b0859b146402290b30d6a189c39084b08487179c0dbc6bf0c262064424405580e6049a006c61115a201140538ec905420b9c04a8a9b036e2b340068a3306060c3c52f8a9106b21bfc566889300aa2b241198243105e206430985e10bce16542c88dcb15aa121431c849b1e0212c428f86d8848719ac85f864714da039c554405584561794316400d953606dc566861115a2011405391d71d92146485982a105ce059404a824106ba01545648229048629fc006830514be17941f3862d0db61b9437e8ad5157e0fe42238343059a285c418854a8c5b184c40b87fd1e96161c316866a801b146402291d7153606dc120824314fe02540b282a121663b24053861115a201545648acd06ba224413b82e715220c7437f82bf1aee0f7c1bb8e210832167c3de87b90efe0032403ce2506ee3612121c38507f6201a02ac24300a906de3088ad11126475c28c8095036e436c53f4055a14e0d74120889305ce2b346eb881500aa0d241a08345047a08ec1c280db005a297c18e8ed714fe278406a83e7088e067453686db142e434c85f405580aa164a40ac893248611d4226802d158e03540fb8a6c80ab375c44986350aa62b1c0fb8a6d01aa0ce4016835f08ea2a4437f805484870b9c112822714be0c1c1828acd15221bfc6eb824300aa12149218cb325b2325202acf2d0b2a2b1c2f08055244118463088a9a8ff707dc6eb4611854214648fd8a6d008a3b2485982e702ca2614519831106060c3c7838acd14be2a441a78ab5159217947858ac7230e48943fd87f90f3a205419386130c2210449788da2956b0dbc1198267090a3dac31a8b0c930b47ec5368dd703ee2b1c2268657090211845858aa901de278408384e7156906de0228ec906262a4431380a723ae14640b28a9b09522afc3808e25130a0e440db8a6d01ba2782418d1d7008a14641c28a7f1126029c76482a102ca025456684b10a8620c454891ff1c4a1bb437f8ad515a241243438edf0da617e418e4831860a0c3c88a9179088e297c5198a6d13c20d341b5822701ee2b447618831217e1b942768ad50a462ad28ffc39114da03748fd89e115a206b437f8984859b2b340d0819d096202b42a185270a4a47fc9178ad5156a0d344f085e7059943561c283870196142c8424261868a0cfc1305079856a3b22801c45321aa41e27e7c1651b793da626684cf208114c686a85cb205d0b662a2818d21b2030425882d90a62137a78ec5a9205d354e0268453090e49ac232866321aa133483c4cd18c0217f411d8592982f01348558466981745d47c54c05890e3a625fec0311fc92e561fb8444971f0a147e744bb897612e40a445318c76140c67a853285b314c429a850519e9031616c8f7280ab4544309400d8452092c12787a500663fac0f28055018a00324cfc67b0d360df67c3837c93230d84908498586ee354a495c361069524861fb81cd03492446201900292170ea41ce8c1691f719247b490be91e310647a690be91df23bc4cf89850a2e23c2477c8ef1322144c47d49019e3a334247ec8fd12222404175890a92230bd4174892a91fb248447e82ef12212e365c68bfd171e145c6054b8d980a2e342888b94980b144c28a8c0498370e4c1d283a118354cde1a08349024d120e021848300ca023a99ac2471bad37c61438df0a3471ba48d1532d88a24cd2979c1c525e5463614f918c88370f7c20d4839894e20e28efc27923bd4bfe2b692fea5bb0dac85450b7819642da841c50321054ab603092dca42f0d7490b44bf82164ab2083c107097d16762b2859ca10b02648424fe39fc61d3a993c68709354c7e1328a1aa633032c85b909ca61f034c10c40f38c0217f415f858501e54c3605f911b1ffd4c062a18e1e9be30a2c13e8df0a5ff07b42c59058a1fb3eec05f90fca5f318f42bd52f7855e1762977cedd05b94bb62fe8edd1971)) (q (ReplayFast.packedGroup 6 0x12a4404425186c6038c1cd80dd066e23240f880d301c2031c1738441024e01cc043808111a223343948721101200b445b88d511ba0d7490b8f4304a1202610281eb10112336468836301c60e6c06e83371192031c220812701022334467c8c709de233a468c0c706c61104093808123fa038c1cd80dd06c60cdc46488d9119b29e40f5842a919323248f688cd09ca138c46d90a311a1320e6418cca9983231c46c84e5119532ce09e836301a6037491681c919662492539c62709610e6e1cd8a73029a2c446604a8b86c64cbc545933b063133066838da31c312c4607080a4958f07ac10e4a7386264d2c0a6839b1de23baa1cdc14d027a0d8c0698ef1158e351499740c7827a2c4406e8e19081227c4063839b14e532ee392881c990732ec6418cc09b47054c6bb4d4f894e166c7e14d45a45a072495c892499f72ca45a2839d16c52bee57d8cfa962312cc00681d501ba034c09e8363024e0214492922d162134f641a8cb69a5b2b04556851714212c4677589f08f3b35b47098da31a7a1e745884d1b9ada384c0a98cfa99cb2df45c086e517052b2670c8ac91b5d2c9e1bb8b26996702140934c8386ee2c460b88b1096e3384c67d879d164f0a1c5924ac982a235da4a3cb5b16860e74593492587ee2b22432c865124a251c1cd88dc96d702044c744c389861a4431f4b6587f24cba58cc4550b252c561fa823b265d2b2648e819c958f0fdc214922d1dd5263e0ea812693071b745e4495b8dba389248ecdd302850b3e5ba8b49073a2cb209ec36307e604f45648338827b0fcc1b180dd162a04f47c88d1a827b0b3c798836307e60e1c1a58b190886037458a8385027a03847e48c070d1a18e47659179158e08fc48e83130c3a46dc7cf491d8c02163a167c36307e60e1c1a58b1908861a34765895b01ba2c547909179158e3cc4071830504720c341678a79034a176c7ca87270a4a2d9448e8983131e13944de491d911a2dac48e897d075a16ec7104b6b89ca21ea5b2c8cd1192139446d4b198392073c58ac3f3162a3efc1c24b1589224352589cb13162a2d9428b8b70962b14542898b6a96272c54589851116312ef603480bc818701a416780c29743034c07080e314f221f443b91ed172f138c43d4ac98c660e1a14ec47309bd0a5614a8293053a381a14acce5052a3442563c1eb06952ad6840929c95170d8c1a58231045a29e607092568edf08c43b74a6b8fc6190c33d8285850a1a6a1f7c67d1f360b0c1f74a65a24a11fa350c171160a383a2fcc4950a6e1a842fc84030a861b4a531c5b10935278625684af0a8618a24c8c47908f6154c11e863f1daa142c2d8917c930b133c8ae43b782f60eda448c0b119e520c601a90471139205e2d480bf05ae3af479680c10c023a1c2eb40f380ba128407948158cda3b4c32a85d68f0f082c4c8476f845a00b234bc55700591916322866a8c931a1c36846118c2e12aa2b3c0971d81157641680bd00ce138228cc649217e42d441442cd9bae37f41238ca48267159c71841318aaa15e431985b2801b059402290b31d92475c0538277029a003428c8131102a1a5c40b855d059a04cc764827705420ddc0f2912f0f0e1f1c308889111f212bc7248481130918461bb81e5225e1e1c3e3876f1c8220c4313924313c104ce1508ddd1ba234b431388f9248637546e68501094a113c09942cd8aba205c28c800d102a1a5c0b280452166475c7648277014e053409882a1059a18424f0c78b1c5d26163c58e36859b189c30f8d451bba39940f2817109420b322aec8170a32003440a869702ca011485991d71d9209dc053814d02620a842ae86111123189c72f4611896214e43088891025e3752448c76f1ca520c672c876f1bb9184647c8e5e8abb205c28c800d102a1a5c0b280452166475c7648277014e053409882a1012a20c4448855d1c8223e4724455d896212bc8eb80450542059404a92430aba1842448c627060e444c724483184ee143c4189113060e1842418c76f1ba1184630884ae8edf0ddc98381e50ede44ba40bd1d71aed184641692430c21205602290b31cb504be24e812e859b168c16641319b620a847018d891a9e189c47c859f03ca0ddc6d682750a021e1c3c487d10eda04c40b7817f1a4602144168c830fe349146d345198a323862308c0850f8212249649113209a0b3c30847c188aa114c244479d86ee35b2341c4cf230d1a063198bbc8cd3155c0f7462d8a4a426a309c63d0c721432308d305074e00b22aed113059e4b2441682d70a4a148423f8dcb22f9101e5cf8b970bce2e821d3c02b03de18f431c855d1c450ca631e863509a10c8e0bd81711afd0b361648fc084874544335400da3ae0114764851921660b9c04a800d0d6a3c4436d8627059a0ca41d386b70486222488f424385ce1ad436d83a70d6e09dc191830304850e9e32e8655074e29f45628327869e0c9a121c6b50cfe19dc20386db0c22090c44b911e8c23218c88f440787be0f84529432388121ad431382e7063a0c8c1d386b70c22223488f43a78caa198453543238d6a1b6c1a783230d6e197432a8a7d158a0c9e3e083911e560c9a191c34f057e1ad436d83a70f820e443de8e211eea0c9c19181e52186167c7639278874f21ac88f41b78bc606da194c2cd0a32011485986b50c4e1b6c8eb8f11014e0a841738095080e) (ReplayFast.packedGroup 6 0xefc052836304821814204822d04aa021c234811f089618540ab8dfd02fa341a116c0c707820ef42ef8315113d05f601c902104fa0c020abcdcd1c6a37cc7688cf8827b0754394844a818f031c1b1817d068a110c0ea813d01c608b411880e101a647f40ab802d059f21f444584ef10e9055e0128ba0827b0d8c063817d068a110c0e781c9027a038c16781572422038406983ef1bde3bc450c865287df0d1422181c9039e48b40f584450e3e1c6c38481d50986196c3b890650a2220641f78534903348b45b545118a1e040c288477190fa00b404a9223112a215428a8b2a8cb7222443182ef10b5130e1a28239243a21f4890887706fb13bc4464157859e0d8c063817d068a110c0e781c9088a04f4071815723f647ac392922d06fa196c3b881eb068a08e490e84c28ee31dc41cf8d670256282450282ef14251dc65108a7b05de294a32dc0c702fa07ac071813d1bde03d41cf84c3073608f43018a8114f6294c2f38e0086fb0d8c063817d068a110c09e81c9039e0b3c53f865b06c6031c0be834502ae47ec0f584450e4a0df4519465b8ca604ac50b437d81a60384449888f159a00b4177839b14bd055e1be8157027a29f41b180c702fa0d1422181d5027a13bc53b415786fa0d8c063817d068a110c0ea82cf088a1b6c0e4865b0c9a0e7c216883f0ee2055a289c3e912ad055e0d481570256144c508465b86c6031c0be83450886075455f8b7f06f9194e9168d5e86fb038c55482cf06c6031c0be83450886073c0e4813d01c60df45cd8c2b02560e7c9168d6686fb0b3c1b180c702fa0d1422286db0886072409e80e30c860df436d8643243e20a43f18a75085b0e7c329437d970e2ec41f4812b073e19ec1be8652859f47f4063817d06c60d1422181cf03aa038c16789f687df137c281853282fb0d8c0be866107de1c6c33743ef818e05f421683ef01ba256c07189f709de27ca216c1d50e4211221f7c95b01ba2db44ad80dd01c60b3e5b789f282fb196c09e8b65265e256c5b482cf02fa031c21683ef023e0af422486210e550fbe071820501ba233c261806507dd10b606e80e312b64cbc1b18127085a33921f7c20501ba0fdc36083ef0a6a394a1f7c0e30206488c1f784c28d83143c0818b128cb705f41b1865b0cde1c9425843ef810227c20bec2cf16e203744ad932f07ee24945b280c7027a075464184490db61c9c4f5836301c60f7486583ef02fa2c5c5bb8b5d16e634b40bb8b1f041609840438b5882fb20644fe4177844e0d7490f88271f361e94360911102ee05f41618d4c90330d8c07183dd21960fbc50185b70bce076c42488190c1d0fbe5a78b8316722d8c5ba8b7d170219f432885e70d7e211c7a5921f1642049c0438b5a859f2dc45b480dd12b624945b280c7027a0b3c1f7889119c62c9c6af4891827a24944ad8b6901ba031c5b282cf07de09ec4ad80dd13d10fbe0718def128e22445998b29166a2c945918b310cf61b741f788371d1122464488dee963737bc13f8e209403280450186dd13fd0ba617489e6928f37bc2b083630cb627a413f8e212152177a167cb6901ba256c4928b65018e04f41678def128e196c8fd8b37041e4b744488b2316360bbc59749479bde038c1b18947166f2d2459b826d1659251e94e820f10ca224613e8cf290cb2ccc5948b35164a2c8c5988b1b0c9a1b741f78827243d0b3e06e895b265e04f407182cf19f621940ea842d112220742778d4490cb0d8c94e820901c604f44ad80dd10ca2d941b18127098602044a34d45969a2e041ce8b309a5b191c3268b8099cb27cc40e917296df13bc4ff4b6981ba3bc25a3cb8116d213945b14891968e22445b74cb39c4209ec6744b7181ba2dc2641c1d526252dc609e932f07ee48b24add32f07ee04f40a6922d12b60754775814d265e415c8ba495b829a4cbc1fb813d12b648b45b88eea89870cdc06980e114f21e9c248849323da130a5b8c14d12b60d8c82b81269557001c7ef4a1982a6338a4adc13d16ca4cbc1fb842d103a053491680e31556488c29a91ed12b628645b88c83223e3cda641caa916ff13bc5684b7196e20e7c53a84ef14f92dc67128d670de604ac53e495b903a29dc55e8ac10a66141479b8abf073e256a555c14d245a2aac5b5c16516552aae2888e7b0c6e18ec3598aab14ee284455f812b073e359a555ca190a2a2b4c2778aaa94332834289c4ef142914466968513143214445074b2b9d9a387a289c5130a2a2ada492c3f5265d237605e82dc91ab00c4137c28704dd20260e4879d87ee06821cdc3f504724cba128c1c91249031e063880909520d8c12880e3253a33ac06980dd1de232cc1cd813d0f3a48bc404830d06260d8c12880e3253a33ac06e8ef119660e6c09e8ebf01822dc44fc80b115f5233e46788d891230e74595480986c60944071929d19d6034c06e8ef119660e6c09e88090f3b11040938085124a02143ce90bd19062242468c06f261120261b1825101c64a74675921323f60374778839b1012235446688d1085245d446dce3f217a346246ac3f911a34d2c8bc48cd99ca1bc436e8b7e901309448fd80dd073627fa128c39b01ba094440e88cd101227fa466c0dd0736038c4f948c981a6038418283f5151520262778809073603744fb480986c6038c1cd80dd066e232406381d5131e2dac043885114f2))) (q (q (ReplayFast.packedGroup 6 0x7f41fa844b05ce05dc58a83bd075e0e3c1748b6522460b4411286d30cee092c3788b5f09ca2d9a125c35d05ce0e3c90f882f10521e043f1828504950ba61ae826d119a487c261882f10521e043f1861516f208a4535824a84a3031c1df89eb0106031c1df83af04a109b6696864316c5094613689ec8107031c1de83bf010627a20bbc3f5061a112a041c0c7077a0f0452691fd018e0ef452580c7077a0ebc51d81770106031c1de8a1b0cf6193406383bd071e0d7412883e90a261ecc3da883f085a1b741748b65224608943b380fb17fe12a45f742e9818e0ef460784a917e1094632680c7077a0e3c174840704a2293a203c7b5107e10b41f5c6dd149d0ba60fe80c7077a0ba450342518cf61b7474488371f3610bc5c884a9171105de07191fd018e0ef41d78ba517ee2f741ae867b04a22fec36e817684a3038c06383af077a2f740fe838f16ca448c174822517e62e2c1f4851301f61cea0bbc1d501c6031c1d783bd17ba19ec8fe8bf70c8607f41df838f06c610b441b87af0a26049c5c580d30a2206748d482508107038c8fe80c7077a0ebc2038083174a2fdc5ee92170c861bc4903842c8107031c1c783af077a07f4203864d0106448c17483eb0de205dc90b88290fc610b42728bde82ef2e8c0bb8b8487d719348fe8081018e0ef41d7838f17c2300433d84b51726144c3d987b50f6e18c441f854d0d3e16d433283310996116c2c042e987f2149c36a8d991011020e32691fd018e0ef41d7838f05d22f8460986df07d621142f385e301050ba637882e9107a20dc7a587af1f36485c5d68ba30cf210bc2898b84880f181407191fd018e0ef41d783c1175630445fc8be306ba191c38f8c150dca101c413866a8e3f031c1e080e3077a2fe48fe8c11224613946014713a42e0d747ac44078f5e3e6c20346538cfa0fac7cd826d0d7e2ce42f18b1516f5185633d85bb0d3634b43218b6089872c945a58b4f16a22d145a685bb0cf234b434d883d1e96485c58e84691685101e06383c1071e0fac33e8513222e480c35f81290a1e20242038b9f162a178c5ce4469810e263a0fec1fd018e10dc0ea83bd077e0d8c093833107ba0c02217d117240604a4287880885d3193417441fd818e034c07087150e5247f41de83af07820e3c1b181fc846311942bf41fd90ba08c442f81fc86030c0413e82831b810e6e2878ef9171907f61fa839b224104963448eba8103038c0408125152d04f691682a504a23dcc248813c824b02040708469018e0cc40fe8125077a0efc0528afa87cf09fc48043dd807a0292174c42d1d1219e45f24291885e36c20fec081152e031c1e083bd010228fc1488081018e0ef40fe8a3e852316f454d41fd824a031c19887ac82ef19ec2898f87085902068fe808081072f4458a8c0c8103031c1de83630102020c4c78426810702040bb8125018e0ef41e080831bfe109c2548a468107020404181fd024a031c1de83bf075e10d4211808501a60cc448e8085016249ac1748dcd1c6604cc59641fd818e0ef41df80a5024a34241988cd703fa49ac67c408182ee020409280c7077a0efc1e0829107ce021c04183dd014a130c6868ce31a1210d42de8cc9066214fc66b81f5178d130e09280c70662130c14d87ac89870a2c6ec43e7824a031c1de83bf06c6049c0708331086a029448043dd82ee049406383bd077e020c05283dd1bfe0a2c67143dd818e0efc09281770522021c21a842301a60cc41d7808504a224741e083e7157213bc55142e98162055a148c125018e0ef41df83af06c607544c78083236649ac25480d3066224042118085052224744408f3311a62a2a148c0851bae2bec058829b1c7505de09280c7077a0efc0bb81d501c20cc4052822d084d05de1738081018e0ef41df83af07820d8c093844b01c2034c04383dd07ee0fe41fa80a5028605dc79982e913d508b691f829082ef0b9c0bb4081824a031c1de83bf06c610e421b812701c20cc40438081045a130c21380a502fa0a46684829119ad130e1de83bf014a0cc44808427948a292c2778a40845b031c1de83bf06c610e407080a50662034c2138437075e0f0438a87290986185424891211bae3b5c48e822c8c2b031c1de83311bae0efc07080a5075e0a9411644c38e26487447e43ef892e12440164177946e29345258a07149e286c32186dd02ed06761fb83ef03390f9e5688a31158a130c2de81f51ab508c61188a3707ce28ea288c3f712420fbe042844a846328dc5248a4d1496293c2f386430dbe21120bec27d120104ae702827d10c904961b180c707820ebc1df83bd025605f409292a30bbe449c19882a50c4a098c6eb822d9e660fba092c425024905f609580c720ba1094997412b818e0ef41e085df0c4a04aa0abcd691b4104ae0ab80c707820ef411685df077e0ebc1c78363197608c407180e101a60cc40958251027b01a40be412b8bbe0d1409e85b5059a279c5198a27146228ac5108a050c8e1bcc1f4812b133d130e4ff8a7d0256285224cc3eb133d0fbe4f389f903ea27a2180cce304f2335a118c0c707820ef42ef8363068a04f41188621089505f61a2817c84ab36b4682814f1ae908c61a2822d0bbe072421c85dd095a126424a85ad090a443c29985111ca508b624985dc82fb025c8908ed682af038407180c707820ef42ef8315068a) (ReplayFast.packedGroup 6 0x112470688291c4a09dc7e6818708a636948ad875311661d3c74a860508aa12bc258886f05f20bc47bc8c5310b63a6c6438edf1a4e2384043888d0c5a2a8a3d7cb111c1a1ebc2298e3f055202c468c4b139f9a333a588ce25030e0b9c224886f081a36f2414ce25030e11546d58829162211541548d0308a638b405887af8f5e2222414c18708aa36ac7128829162311247e68e0c8b2f08cc2cb48298c0a116400f845510523b5c05e8fbb09623a0c8b18e5115f722142f18896905311542298e2d055202c468147af803e1eba154c18715f60aa443780171d92029c85991e285532bec41482a905622c4a57dc00d030e2bec00b80a71d92478c4374afb95f62c441558e2496230a845884afb801a2bec589cb111c492bee00b8afb25d52c46706840d1f9d2bee0068ac5a3b20ad255cc0171d920f0c05341fb90de224c1d18866830f061c2a284551c92115c22a84db206e39620c3c455030e114c0fd4aa988a638da0c3c165030d122e00b801f23c9061e68c84531c7e122c0b3848b030e07442a28455002e007c0448edf08ae136c427888d09da21ea0c3c0390916053400b8457003e047c0448edf155202f487b8085030e28ec05187530f8e3ee4262915e955300e40158017003e00a40588a3b01461d4c3e38fb906fb0df443e4aa389ca13cc453448b88a6005c22b8029023e46fa004c009000e3a4474a848a94c7025c2828a6284270814109802c952f0d0c7c94a8ba16213da540cb4107220e8c5a746538b52194a097c53d025d29fe151928a94fb03b499280e894ef1884915448b82e2122a53ac4dd2402137a536c58f14d7232479685fc9483141481c4a3b9c4a0a4c7064a37a50a292250cc3450b263b7250bc27d10611a5e22c869694231b3c3004a07a3fa3c1c07749ff879e3fe24fcc57f054615e212ac609052e095416280011d9d27de204860505f240f24f9c6570af127c678984f109ea2fda4f5c27f198d1cee39d8d9693cf37ac01392e0933f141c8a2495b88c2198c4abc4b909a11e961fb83f5018103de07b83e30f49251e1fa83090895108e19284231cf9249637c82f9083124860858e848f0f0f2c3c3430f86ce0c3c222491d839e2512480c367061e110a47ec35f077a110a20fc359083e3d3432248fba64e443a477c021002203a2265c51f0995239e07b8ec291a70d7c1de8444919f046404048cd9ac24b3a464c5fd047618022ecc5750bb122e62ad859308b200b2099ce330266373240fc297058240242cf8003000209c4747881e8fef270c117926082fb0f9c0be87f719b50a261448b1a9093010c23248459092211245bc039234113f627e874087b70cc415683da913f315c62c86f5186922562ca8f27047a3b5a448cc5f18c21bd461d48798b164c0a43ac343067e0692432c3d317a637ba424c84917d61b745f448498dd21b8c6084845982a2fb437a8c12907b362c075483786be0d9c10f482f89260ac440485da9053005c76448198cca03c240bc65f09a11a9e35186a7129d202635286ad129d09861308f668d63447c35847b7868a0cfc13447b58a52466a3d9c5a90c2e2052052c2a901491ebe1838ed68f5b141c0a24781890215523b8cc0706391d9e14b8ea71006202c74a87591d6e00048d0473b84ee09f466682791b1a011c975471f8a06126a360d04d03411a7e30b87c880df01bc2c68ee28ca7185c300463191ce477a30ac5751ed2401a2f3c6251d7e0b5c88988168aaf09f475790208aab43d4816454d93ce27f417c89ee8a270f8c751842e8a230dac33744cb87f232e2261c33100964bea234c4011fe110be32783a3064910b61e68f36826f04dc43c4427821a3722211c7f50f41101e07580ef066205b21eec48509550e6e38385d686bb053c0b889e486a70b7c060426d913a3a347534255858a129c8ed425186a623ea112c77b0762207a0fec4810f1d0676811874482ef1e147f5416982d23f7209eca6d072229fa041c5712005020604083630106049a095cabd157e1b7456040c7829e35f2041c0c7077a0efc58880c7086a020c8fe83bd01c60cc40954081823e031c198808081c3114c22c857e8103038c04180c70102038421b91fd077a04ae180842681c3031c1de83bf07b9020606383310102199407180e1025615fc24382308257031c1d783bd01020d8c1288177077e089406980e101c607f404191fd078218f422c86390aa6155c09e819d06ba0fe4211825500ca45dc29a826d0d8204ac687426d860209b212ac0c7077e020c8fe802d119e1c1473d88ef04a90d769978f91047d09b61cd825484a3020c25841fd81020d8c107808704da0942041c1d506c602040fe8083041e09b423484ae84db0c54225834504c5020e06383bf075e0d8c07080d3027a031c13691270106075479942e98a0e0a92136c26d01c6020406380e1066212a4232844c84db020433280c7077a0f041b1833104a2263c1368285890e1132136c5db090e15542bf425181c2038c23280c70662020433283bd07824064226424b8dba28d2112d26f224e1132041c083018e0efc8fe89fe8107031c1df836303aa07f4128817707ea112c04188b9116e2322041c0c707820efc8fe81d501c609b41b181fd04a205dc04183af044a2d3c5be824b119a2e0c90f8653104d092e8918b46844b031c1e083bf23fa0754071826d06c6)) (q (ReplayFast.packedGroup 6 0x1e864c384f112ed1c4e3d08713130e13d44c647a1915622c427488a68f37124422b845509b61d3626f810b0a6516f62de84ac8e6f01cc244471f8c9e190c49c471389da13ac4cc470b89ce138c45546958cca15fa345c70b0bf700ac00b801f0052208c43e45f1935225544d390a1126903e607b80f9138916f604387c08af3124c22c84530bba195c10685db0af116e62dc8927123e248a2dcc5bd0b7616e44d445e5912603dc313845308aa1f2404285f104b6115422c8f6b112603dc31388890926114c00b85e50606217c76485db0b7638ec0588d148bcb2214444849308a6005c43185ff0bca38f40588d172166113473785b7110517c6173885b112603dc2fd888d044e189c444422788a611543029217104e3e6c1138713067701cc3e4422781ee1b6c22c84550676089c11485f110c6221444b8e830bc244422fdc0f723fa219c42d84530056005c00f84550c4e12bc24480891616195c441821f0ff517c622c8455044e08a443185fb1109177622c84530e6d00260a780088b4302143fb459d88ae1c7a2a7c2a723e9144e1b4898e89970e94485448b893a4b8a211c03908bd105e243884887bf1c5426543b5897a1ed207bc69301ed0eb6090931c873b166c2ce434f80d21d32171c2871ab10aa625185a083f3224c07bc18701ee07e40158017003e00a444686f310f907e643984a903f2061c3788888845713b445641f981ee0aa44d941f383e6242448181f911fd088e4dc890f135e26ac49d85b706a207dc21140f79dca088c07b848b1295088e0c380f712b907d60fa88bd073e245a0fac3ad073a23020d6c0f710dd03ee115886281f303e40c386bb01f627043f484a9101103ee37286df137903e677286bb01ee061c4b089650dbe2c5c4ac40f7830e03dc371889281ef061c20480f70bba03dc0c3891b081212a417140f781ee122c4b940f7830e1bec4a780f701f22aa44ca8cf50c663e5c07d40f981ee253c4db81ad069e12a40fa8975105233d431986770d16497c7cb890512ce25ac4508969127e25b41aa82290c9a03e425a83df04450d3e0d681870df2116422a83b512fa269441485fb0c9a26244d68edf096a153c486881d126e07dc1a7879b0f421d043fa86950ad106b60c386f90cae497c0d683b512fa22b44148b1081ef253c0c380f7082e26dc76f8513076a12a44ba4513830e1be424984551052458c4ce86770916144c79781ad0bfd144e2f0896f120a259c4b589690be2193425a87bf12d9105e0c386fb082d03de4a781870df603dc20bc9951dbe03ee07d8993035b2c543d740fb8ac2241c0158017103a087c3fd893281ef2c6c4a781870df2116422b83b5125a23d441483e1131203ec28989a52522195c486925f1e3e0d5411382ed115a250c0d6839501ee105a289c1870df23b7c486881d06aa089c49b81f70a252c562e889f2936f114c22b8b14933b1014923448b89161f024b2caa912ca25843708952932b26544db87031339265637c86fb132927ce22c845313e52c6e254887292bb0b8c4ae86f312a62c5e254894a929f253c0c3482988ae115441445818cca160258ac65909a12c4e22c84530cae1602588c4e7131127064d989b90dba26da1e0c3c11d89268624985bf87ea16fa48fc5b7123d244e4898e3a8b7b26942de89b686671164229802b002e11342bc833304311fa63f489c113421b744ce49c18dce1bcc4e247e9937a2704370899883eb116422a85f31d0507ce3f481f303ea24d2554caa9138a1bbc4ce4aa98df61b8c4d0491b923626f4380899c9547205c4be4a179be60b0469d47afa5221eba4a7c6f51119246e37a86fb1331236e1a08ee69053148c26d442f8cfe253a1a7c34f085d20264b889730dba25d23d7c45908a600ac00b91290e6f195c2bf42818e6e0a0467645dd929625c437a897285030a0466a42e385c626dc4d986f512b10ed61da86ed0df227121dac9b90dc626da171c2e312c21bc44ae42e38dfe1be44de42a9830e22343788892830f114c71f82a91a32061c3d782e31c1a20241da84931b7a32d42ee8e7085c7115440483b50926116400f8e71016218942ed8ed7209a179c44482e31d0620a2404caa316261ebc0c38453101236946a38c9a90132a8c0bc8b130f5e0aa40c38453101233f46678c73006a334c1548809162638343d78c7308a633f47588cdd04fe0ed401582a9030e333c84588da9013383414b83b510bd177648d88090bba158450b4a3b8942207a3c1c76b0f0a1e0a4a3c3770919246e51d88db9c1a0ed40c3891b1c491ebe46d87ae9237112448d48db8552114c4a388db1c19251e1da818710e6217c254888905ee0bac17a886f10c6216c1b389468f5f1ebc245882388ae115444684f509d2213c8bb887a8f5f00ac00b801f005221f21dacaa30f5e208c55484c50922005c01482a502c20ed40784aa9a5b62aa2411cd8504ee2aa48ad87530f8e48ec13b8aa922b61d4c3e38fb9155200e413b915b0ea622cc589801700521ebc41e81111eda2c440a78cab002e00a43d7883d10462c4413b8aa922b61d54475845708aa45dc470816f212221ea589c4551c91208e22a8e49155202c47068d4b04ee208c5544b11830e36f2414cafb1ce51ebe41482a908a6236c3e087af0c0a12ba4c5c03113152a8e1548d189053389415481871c1a112458987af030e) (ReplayFast.packedGroup 6 0x1c1c38e801f110903860708882805700ac25840c5810e21ac444921505e2218a015c02b030e021c38b85fa8057005c062886f005621fa062c0870caa03120adc3cf1ea10316062887e81f3217c17b888881ef005c43740c5802e21bc04386ef085e225a015c701111900a62298457154500963849180802f021c00b845308ae205c43b401f88b21154012858e802f00ac00b801f0052031407b887d010e19fc22c84570c7e195441140f7810e031477d887b0cfe116422b863f0caa139444640c5818a061c043889701f2222437280f681f3031407c8b1b10fd03e60c380870dce03de907888c818b021c0158017003e00a4390871b06f9021e44981f9010e005c00f80f7011201cc06291ed02b603e43918725044647f4585864103e62e5c48389931266254c11481f7035907ce0438017003e03dc04480f923d221da0d6c3a3049903e607c888c82b703140fc888508b2115430d858e81f303e404380f7005600a400b801f10fa02248f684e910f503e60438017003e03dc04684a9018903de3e0887281c3085410540c581f206b406280e123fa1cb2070c0f9035a12c407b80870e1a038207cc493018a03e41de85db075e00a424883bf02922ae407b85e502b6224c11088531b2e33a40a78d6482b710e40fc40f9818a0d7c2f2815b2456201407c415b818a0d7c2f28443068e020411540f7810e216c44980f70db60314043828506be17942498017003e222432d82f507ea217c47e83bd2196175c0fa888302b63884325886b073e19ec42992f3123a215c044884f06b6329c34c824511ce20fa0adc017070a056c15c41f183aa3aaa070c85b11262224113888c818b021c062802b002e087c0f88dd6818b224c07b80c501c2021c1428017003e07cc0448369245617940fd844307ea196a0fdc3c30485038600b80a7010e031436d828501c2124c22c845308aa12c438a8a6b14da224c444888d10ce225c0fd8afb1e8219e471e8d170e721462062c561010e17942298017018a090c13b824f014e0a646ae8df485331794673424f810e031412185e50ac2053414c882f19ce09dc2f28453049d0a6606280870486053413b85610bca114c22682ab19ce093e6fa80392129090e24985db066503162f28def045603140fdc89310ce0eac42940c58bca37bc22a81fb123a0d144d08e0b1e5a24741fc80c48457021c00b801f011207ca070c08701c207cc111c657002e007c11541f38f8212ba070c0e1010e00ac00b821f0926175c2f281f10446370a0f8c08704850386043802b002e087c24985d703e20e3c2f2828506d647ac07c872701c20ae405392f303e6090e42d886703ee220a0f9c4930bae07cc111c1f5112507ce2488533003e00ac00b80291bc2225c43e851510ad0386043802b002e087c24985d70bca3b242dc80e083e3021c2f2849303e2176c94f89f30b7212c40f98dc3050a1c9c0fc41f19126124c12184af0bba175c2588539010e179422c845708aa03dc3868727050a37bc14c81f10c7e19043e08073004a163c111824f121216dc704424f8642093c49743218cf203dc36d835507ca24943dc87bb1f361f8c888869b0bc616dc4d140258926005c012801f0052115446488b90bf907c62f284930922005c0f88690853303dc36d890d126e26e44ac83510c9e19e41f284190f7a1eec7ba87e3064a1a6c0fb85b516262692142c85b11120be4437424f850a193c1a880f71346264c114870d0e4e093c11189550efe0f943de8924850b07dc2db8dc28487021c0158017043e195c00f84af0f8208ae5858088844322242dd885e84171164229858083e30ee405382b681c3217c710829922aa2f52062cafb1111021e2de845308aa12bc244852d08aa115c2de84b1112603dc2a184db01c208bc25786db0bca114c04380c504c60cfc1a6836f06c21cb438f81f1050a4a6c2da86d90bc2082c44682430c1d082e4d9822b131107c62de84b1112603dc2a184930bae07c40fac8830b6e22220f8c45508ae136c72590371ccd03162de84af010e14b4070822f07c2224c07b84b10a921794249845908a6005c00f80290af23b742fe86c311ba1c3406282ab03e2176c0fa820f1dfa48a420341f588b200ac00b8457064208820f8c1f10416083415681f48af3498417040c583e216f4296889301ee124c39680c5041608342eb81f58af217c42db8e5a818b0384117801f0bca100c46e82dd176e3b2c2de889301ee12c42a484930922005c0148ec90bb603140a481f51dd6235a062c25d018a05b20fac491005207d40a48e211dd616ec45e457992b226cc85089368a5b16f4258889301ee038411783e10bca124c1fa87150bfa0b7a1f0c4591631076e29690be81c316f424983e10c02165c449889710c6222444286df03b6211c3fe8f4b244a220c2bc888d217e219c107866501c10f8644980f707c21c5438785fa8b2f116422a859687c3224c07b85bd10de1c2c1f0870d09610f86431888905e20f84249845908aa22343218f6b0bfd190e1ac864301ee1b6c7d5886b072a20aa385c5bd11f203da2dec89308aa115c07b85bd0952150c26d80f70e461c2c450888d01ee1ca436d894b12d213944b380e312620e8c128470b92e213b44b4468b86860d2413445bd81ee16f4385868b0f351c2e3898f070f42229c38588a28f431e8438584eb12f5))))) (q (q (q (ReplayFast.packedGroup 6 0x21265fa8af2908f18ec587915e8deb1bd442386f90dfe2b42423ca8f0de22a42381c50314811bde37b8702907722bc44746fd9d16062c837870115a51b765658acf0dba2b32375c6fd0dd62b4a417c33f0ce520ae46c88c709e62262414c0d50025208e5468a7b072a2b32410c86d10ba0bdc4434519951a1464566401380264b4a3dcc7b910421bfc3768ad290432b2c3748ace902f04f471246f5959a2b2c37a8a8c901316dc0a1447b80de11ea402cb5716aa1b745a947038dfa1c0c62247fd9d963dc41c247f9913e1fe462e86ff18711fe637c86f70de230da3fbca8116762cfc1ca8b3c83e74a1c0f99075151d1fd60ec8b9503c1092e519824b14611fa64bc899709e622a23decbcd13062f12202c40501f50e963de83a48fc700e47c147c18a0a4bf23ddc13d0f751efe54d8a990dba2a723dec891234631743718c36874b0e9471247bb8f5e38920a4c0cb203a05223d7c18b250d0e8606587ae872f0e841cb916a874329841d08a708f732a3454786e515250e8e46482dd0c0104f67ce813d072a0e8c5304401880a100430047b59c4a34340a98d7c8f5f40740a247aba11e316c62b86e91869132e46c88cb09da22621d4c7ab17a6132c60f839718510e963d783a518420e8461c43a587520e9460e47af97ae30241d18be68f57102460d8bd28f43032c025931901e111ee94b906508f51e6e390871514d6454a3bfc68f070d1dbe7658f71070d1c8e3918bba8be701ac889882d0be64b0a3b5d3351b291cc602291dc8e4f0d2426e88d08e4b10148854723978e1b8c5e4471f80a648e238dc3550bad1b0636080bc8e271dd43b9876b1d2a20ea1d3d0a708fd008e01183a68e1f1034965470b960a3902241c06f1e1e120c131834309b91c26025833102ce046458346bfa53617ec36a8a6a8d630efc13141858082047c93a81592382061484e46a7809a1a0a34cc3e109c11a4615685df004e422a2d2c183041d05d62d2817488af14b422b4685806e3a5a341d0fb08d519ae94d866a8cef12f4190466b8c26143431b857e8ccf1b2c361854a8cc30334065850c8cb719fc38386b28caf216444382f910d9192e04c80cb00591916383910a8c874bbc2ff45f1855e17c2320c099215a0c82097c12f1b2907b60f6804b012e0d3c3d3821f075e035406c85808c63012c0778d9f0b0118be51484e7139518ae32f861986aa1aca307c01b028517ee1a28f2d1db917c62ba8eb88bb316a415685d88bdb0264065804f053e0cc42e487a70ade44722f2c29f1b05177e19881671899177682183208b93366487d92a48b7b055470e45bb9dfe3b5a2dcc1070fc113fe8668d0e88ef13fc23b438389da2a620a3c15d0706051a2dbc01322dd15e62d68578849b09340a545a789aa2ac22cbcff72561163e6ff80a91b8105a677081690569161e6a180851949160698d90e48af314141904567889210445414557855a4a22296c5050b620c820bbc177104112363b587850919104622c8e0d082237ba28cc6e3159d05de13c82c102ee1d7228ac15f0937032c85b834c8927461c3418fc689230b0c86344778b4e1eaa234d0df1c5d116620692d688af3aec19044538c32114a22ac29f1e2d114e15386a52219084e1aa850c802f005c1094439802e298a217c0170b91109e00b88fa8843005c3584419802e3fba203c01708d10fe600b873087c3005c21343bf802e1dba07ec01701f90ebe00b8a788757005c55a439f802e159a1c9c01708ed0e4600b906086fb005c824435b802e42021acc017244d0d5600b911e86a3005c890434d802e42121a3c01720e10cce00b8eb2864b005c2f64211802e0842190c0170935036e00b80da805b005c01642f5880a0bc629580fa85331d443c28556844f089c7f042858a023fea127c2c30006431a126cecb0c05090e347838a847b0fe4384910a846f15d42ef422b86ee475c6a8422782360202111c2c3048e09e4318421d843a086c0f686670c7d088600b80cb1f1d083e0ac922c84170f2c90841fb9fd23ea20fcc0990a1626fa0fac7d7237649ac20b8e811e1e120a0d2c6050961042600b80cb008a42240a290b7034a21d407f8109209e108407441f38dc61ba456841db90ea3f440d241ad86c2083c94e41878c9e482a0b1c017046e08f401640fb802e32e499386d481f3053c80690c081ef120423d916908f1038601888bb21a10316361872c810f396c6fe86091cb900ae1a18d328053058c715401f858a00e4822401790e6005c254802a802f007c0c38017010e21bc44480290dfe223432a842e8053007c0c3801710de22243768896803f00ac043845908ae1b6c38e870701ee007c2c281f306b2031433080f91112225c57d83e500521064353863f0cee1a1435f886b108e0e4c7a5885f0c8a0382014c7b91f361ef47a580f707ca07cc1ac801f010e00ac38e86db0cd618ac32386bf0bc600a207cc0c501ee021c015871d002e06b2062c02b010e1c1c44b81f3003e161407b802b010e1c1c38e86db07ca03ec07c80c50cfa22244338afb03b503ee0f986db03ea219c07d88471e9642fa07dc0f707ca07cc1ac801f0b0a00ac04387070e3a1b6c4448afb10d61afc85f88f10c5e209c1d087f910be161c90a80fa83eb03dc1f281f30db6219c1ac839111e107ce01580870e3222320d6c2850f0e03e200fc02b010e) (q (ReplayFast.packedGroup 6 0x129c2679237039e11840c78ca5257a06220e7c5e1096e48dc26684cf1e8a4b143398733039e12a482081378bc204da0e7c5e10e663afc0d6c5e11cbe290c5ed843502ce3d9437e41258bc212dc481804f04ee0a8c14f812522b211942bb8215194a063c35a8e5f117e044495e80ed040a12a40e986f4831f152446e41259206013c2678ca5024a47f47c68b0b0ce61524220825703bd04962f084b7246e129c092846103132a6454a84ed118e262a092c4cf053e0a8c25385e11e8a4d0c35a8125095204de72f86190c0e396a092c12506264c443758e5e824b049408880df0efa246a092c1e103be039c09b91610f75004e481804f094e17842a2928124c6472c3138481257a07648db846103ba32940928429062a062446781cf002603c20c4d2bd009e16e43f0820501aa07141048189021a0b3c1f0418989be47bc4604125a57a07642b78577009e0624088818f04a6246c3be816723e604920c7c119009e009c104820303d603c418b81c311fa0b920c4c5b91a4a077c10280d50d6a06240c781ad062e21d43f4895113e20a2c73141dd83b215bc2bb804f041a0a7c10a82071ea20c4c18382050222094c4a8812503ba03c40c7801b047e3eb2092c1190386036c4608071024a0d1421342539956238c73142058fc2041c07741d9809e456410292c504a60c4421483150436038c07381d903120d2a188c81b124a077a102c3110626081410f80e301ce0782102c1eb040a249c090881b81be206c0ee492783be0dcc492c1891dd92376220862711ba377c106831c8e67152422086270e66377a48fc2c91315240e2438902828f142c0a34917890a0194939411d823a00de01b8dd6823b047466545b9922e16e4075411d9a0e209408e8dfc813f323404f8ca6823b341c08e891e924715247ea491f816238c248ec62724c524460588e32823b04746834619910e19243dc86dd086a186246ec8dd0e651cd62b884cf19d51cce39989110e69047608e8dd72026329208ec4872482013408f917f090e486c82881fb0032047430983208b23129c2c8491b8062266a48bc81d1f1a03b248ac40d051a0bea3adc03300a6091c3ad4913871e06a40b88a09119a2952487c487248124368258ee28b230b2475a8b8e896f12047a2804f01ee465c2b784b709ba0d242c88c4e89ff13fc680490b98da0ea471249098a7e28aa096c1510259241667e890519c1241e6d781651a0d24162078cec8bcb05842f243f782c20fda481c25b238523fe02680df08c923f620188c18a6614d428188c0844b0b04112877a9183141446048fb8a0e0c8247bc2e702fa0adc99a931e8f430b9c99a8265145d0eb66f68c9085ff02f400783ac83730bfc0dc44bf832a20b2246c7a1041d09d60b38121065a44ec25f80ec825b0ddc002c171091a1d748798007000a04b413a48f5a1761b02478c2d322310e9e035882d0d82042c1d3841884a7094c56348e98506079474e915a8167414c05948b18a5a22c412a48e78e7a22cc6f348dd830219ca46cc9131139235e92284d51515232e1a492e6918f0b2472e48c19f12457245ecac51dc109568ae8fc5099e095487d48bb8cba33aa457c7b7176d21d60c083f88d1f01346758e2910ea03c2346c68d0d1d0e1e2b888ae870b0e1c3468384917303ac7149337103522c62669082915f410c32048ad86aa2ee478491869157133426783468a2b141c28a48a98876462a3d0c37f1f5900de01b9035203d1a3e3478320876342941d890c887ef0cc43d043f387e60fdc91e48a580be025c45289c31de20b7c5db8f35046a036a02dc05b1a7d22466af88911bf5229e15c8848912701047e5808881a7034c2db405b9c8a46843a78e950eae1fb43cb805b1c89027e14b8893013d228e13f8df119652286827895701d5227e46886711f9117ae35e85ea91271d5c449874e91333b6440e8edf1da645b202dc05b1c8d05760ae81dc911300dc9184825858a129c2d1827d053220943ae8888912f00d4833425784ae2452449c7970fda3a5402d4891a3121d3c47b488d8a7a1c4e252850102a21c4c49e4225844a200c00392f49113000475b422988f2313c114488582b20762441c06b1fea4cac98a8fc890f30f1c0a1455da136157241cd33518e11d9e33890e101e117a699182728b1318dc97c43f1822a22fa19ec3490cd109564dd8878845319c4990405b852e18242cd82c5094e1d9c12a8eb7107239dc86491e10bd208a42c4805b07e20cf243fc24124a121f68fe8f07043d21ee35b8bb90aee11aa11bc2a3046d21de0e687b890eb15d494e4873858609f414c88e88da30a1c4a346498c921b4434483208f1b158441845eb8586168c8ef878d0bd521264f888488f57423c3d588730e021bbc63548738f56423c62186e7187d217e81e887313ee217a439ca8d05da29721c2c77f070a0264190486f9f1a401a435c2db14211bae43586eb15961b9c567486b95822af43728aba8ffb4c2c3fe46a1829e1a822dec5bd1b65088604c822085eb0254192861b0bea0bd4060486781322642144c5b505111bfe2a98a6c87cf16d41f3441f8dfe107a16cd19105b1218e32b8e0c90bf0bbc52a41a78832069a42dc0d50b6d216631a86390d65215e06c85b690a716dc62643eb94960fac526484f898218fa3e0c32b07a50e8e2df83a2870316a435283810f81) (ReplayFast.packedGroup 6 0x187c0328dcd0d0a389a032c48500ca12cc29c808f02224142047c171029e018414d8dcc80b7010c02d8d6c8027016c0218013028a3252009c01318f1010e048805b03ca07e491a81a3082e49ac0fd856f008637dc87d90cd0a5a37ea021c417099a121c93580430fae01944588e7b0ce2084404741fba46a43b46e086851bed07e691a8d5e83cb02440f2814f03f607e211fc4ad044b186c2a541fb82e2053c0a2828b1ef644fc64e41f9816e32320f2c05b002631ea0c3c6630c3e12ac7f389bb0aa617f411f852308f105de0188e9682d700047004145829e02de018848e8123000472e40619e76028202dc05b00c2024405b8df3016e032c12d8e9f0c3e17941458e111c4e05547bd80a102de1d3c74a87cd23f23a6c8a48495057e161412640b7a46a105c07b810d099a37dc1a390cd1bf50246030805b1c6200fc0658099246a49ac20b84cf099a3704884834713761d3c6fd83211d2a407483180510d2d018602d800100c238d4700926b0ade0434243825b012223fc25b406180b6000471e80011c02121c935803f0196026404d81fb0d2e01841458d3d05d2492a02dc05b0026323a02dc05b016e05140098c92828b187c06580990bda043407b828b07e226c464e80a108a2128402e90cd0e9e3ed465187cd23f213ec296846f0b5e47da08bc0cb0132141c29691c881ef043495981f9099a095205bc001002632a202dc05b01ee02dc64940f7815a03dc0098c9d01fa433465140fd813203f4199852d0b5e43ea07ecceb009a032c19985af0af6199407793370cd203f207bc04d09024acc23384cf099a0d1c919823e816f014c0188f1b0136236202dc00100b632a46ed81991c8d016e00080130132326407b804d09024acc23391bd099a37141f08a74806f11bc3e987db09f1007e14580f880270454471400582c20aea000c00105c9000e31088f8800300142da8003006e004c2f080ad00b60114893800105c202dc162811702e228240cf88cd003e295429c8459025b188425841178bc202b417082c518f6359c20685a3015229546ab844902ee188493f8d6e816f129c6f78d5f1d92163c2d182c906ee05c40a8827703ca3fac05b841d0f110006002805b0002116c0098109815a027e398815f224e415c37580cb02be011408488a122ea4a0c0a2405b8002016c248401f803e296c2a18410800b027c002812d058a000c01b84a70bc2329c82b91b302be05ac13b8d791c4205c4206808721dd027e096800100b740ec683401f94b629542a18448800b007c000812d0c12166c162845b000600dc25385e1015a016c8d9905704ee05340af816b05c2027c52c84c70992045c6b3817121d60894002879106f6200c2b184150d39045e16280ad081a244c6bb409f82d6057c5878ef31772039c1c589cd14be29445298117073219ec0c38d67082a467a02dc609058a016c1d890c919121d8c15587970759016e0b7817102f631ec87c8ca2803f00040968609058a129c2f080ad013e341c01c8297003e181c02d928d0851027e0008003006e341c01c809e825b00dc6ff83a70b3600dc25385912366415c13b815f02d637bc0968d5e883b1db420e43a79a0e000401b83a6800300043688e308dd7449c28a46d1858a00dc2f080ad0da2000c65246d1890e295a127c04d0902465c07b91bd049e119a303c80d10261fb43a88799226243c40504001806e00043038df30b2218668d9926b090e455a303c001006e37cc01b8003191a46cc9358417090e3bcc048820d1179000601b80011bea164401b81a30bc2354c6fd81f50bb343346fb4591806e000c64740019a0e00dc0008dfe800717640018906849f13341f0808309b9000e08a8003049e12443ad80a91bad093e2ec8d06800700dc2f0824f000612441628fb10ec61e5c0438e5b1bda0aac70c4491806e37f20a2c15f019605143bf92cc800704542c88fb10eb61d743af87851166416c00184911bb1164601b80530b21093e2ec86071f6234543ae875f0f0a22cc127905a8c0f176401b8ce68b2337fc2c88dc0806f181c01b8ca48c0f13842ecc2e5022a129c48f45b9a0ee3f4a0c0c0ad122102ce3d685431b0900de01b85b90166138405685e112220a8c31281808b7302cc84c8e5a81671384000c4a70592353c1458003000202ca01bc03709c10fd680e917c8303012c12d818085cb004c6d742278a12142c81c90fe81fb026407e864a83030c7c18c83f503020b9411391a68b3b4c0471244e1801a341a26fc2a30c2912de65b901d216d0dfe2ce808285d30dfc17484ad257e12ba220c0ad016110a62cd927a874f20046ff4013835202b40b28012874b02544564315812e0e9a189c0730f410c468a188a485e3013c43d410982be0422167c7091065095e020889884a7054c36841f98c7607e211fc481121908161738af684070b9c45141dd892e0bc20ecc49525d9073e30b85d8835b0d0495d418f8a1246520c4c72f0f7505d639783a4826f167c0ba410981320422009cd07104a341c0098e31023b02c46fe40139a0e004c4128dfc8027341c009811c824b0d54357410d8c6e18cc4c241039f1a3b4c8ac40fd81fa01c2009c04f0bc2004c25b81250312456423290070aee063c95e8e5f020612a409b4103835a136c338810309c218ec077810d0d5e082441d802c8313178425b81251206))) (q (q (ReplayFast.packedGroup 6 0x449c04f804502be1dbc2f88145a59a10040ed403b801216a404c832109f60e4430b803b02a23a6424081170522023c7208031249a416a08bc4810302023a01dc0090b52026419083910076045c6518e1f1a0a38bc0bb80dc822f00242d48099064200ec284850b0c2e0e44056817b032e045c25790e30a96441c35582ad22a6256c1668265140a289c20083b5250618ba08bc5a90c2e153c1538d2f03b2443432e90d6807700241c881451c3e34147178117007600e46fd90251c8105160a28e19094a05ec00485a901320c8427d8391007613fc160827d016a1d743b087510fd6456c9338e26828b00240f28def24ee05120f2c0090722045c01d85d8832f324444b8e1083031fbc64e811500620eda0bbd1070d5609dc3c6915282a316a4320926a822f16a42a780dd8a96438a047cd050fde33fa005c40d000232a40058e5680cb112409e4013822a32a2005c1150a7a05ec92a9069037d0026048801305ce02b4004800b00ca03f417384490a861b14382861b07e62514221834106be0dac395808f0a5a2ee2047c2e71b2618c410282bd109101960098009011e002c75080650a2a025429686b508b204540398ef113a203748ba8389027a3884712853f0c1a3d4a07ec4490056233430d86c50a86440c29a8533097a0a747ec408f811e329400580090a2a004c1738ea108b2112407e84b11512181429f8d7d233e398a07ec00b0012004c1738ea10892116435a85150ace46cc75080950a5a12a41c582b514e2095c37a880681f302647ae816d1185023e005800900260b9c0328ea108910196005800900263a8422c82e7047d010e0b68eeb13dd002e00980090016010c03280f9017602b40cf8e1f081a35d40b8808e81f3002c03280f90012387c02191d71c720c8c8c28d7f0e8a05443c140658086002c08a8009002614f40bd889724aa41ac3af87610fa223ac92281bf081a384c70b806501ee2b22021c0130012010c70f82e7052a002c1f88d04811f01cc1738a0b1e7a045a021c00b00260454004853d02f6225c92a875d0ebe1d843a887d111d649140df840d1c423ebc67681f919dd002e005804301fa0194047829081fb002c07e4145a19a385207ec01300120814729853d02f63864683815501423ce4387400b8012004c0058e210086023c657853d02f61c4c8668c7f01ee327a021c0090016388400980fd008632bc64b91d70a7a05ec38982e880870024710801320ae057c112848505ca010c72a40fd801600247108013040639546848e330a7a05ec3878f3922b5002e00980fd028a475c13f800a808705c4446400b995a0b040bd84a5016a1d743c290c500160b042cf804318f90516112848503c903f60098d07103e12947294065812a019207cce33112e3952021c4a50a022aac3ef4009a3b2002201dc48500de1f5c0658161226a0934162834b032e1eb2004c013001200ec02180fd1a0e03e46538d7902ee391207cc29707e231ec07c8c9c81fb004c02692b3090207e492184cf099a119c4dd8d071cb612b488182971da621c41f8852d06fa32ac7a787be8087002400980ad007605140c080fd00860a5c1f882919946433464e418180760024056814519fe433468280fd866603f42d785c8828b4acc45581f880770024009803b028a06046848e450522403a0c0c1450026002401d848703020bc488184ad0a7235dc14b8171029e451c07c87551c9223ac47642f1852e07ec0a7914701f21c2c3a741fb83f635d2112c4ad044a12ba0c0c487197e33fc0b890c10ec21fac2458d052206060468641458026002487682f11a1209f40a242f1801243b40098d07052e0516935804d1b3a07e4106885d116100ee20b84cd24d6198c24384ad095e186c1a3854a8013004c004803b028a329c6848291016d05160a282f118de32fc8c281710e863a544b1403b9cb600ec0a2ccf9028a324a01dc03b05e322dc3a98f15194900ee6378035230a00ec3a28cd70f8a3fb495242e99b02225c63f40098012396a172cd81219a35ca0fdd0cd1add00260fd80131a0e0b9414b82e7015a35ac8a387570e9e1cf40048a1721850b9614b88b70eae1d3c6bb873d001243120fdc0130196058489a82e50a0e1eb41fb90b705d20b9c1808d0726a607ea174c48508f50b960b080cb226a0b140f242c9a19a389a0f2c1e51ca50b1601f91bb0fae163426c84dd0696142485b429b8f260bf212dc9d1150e139c54242559426281417c8a0a849b00fc08d92e9209e46b20c0c415030108fe15c8203147908a629e86a0842314fc7a941fb9476389a0fcd243090208fa0f2d0cd1c85061e4759182830318343c84145852e0fc201bc4d5006d045e08a89c8802737f400984e0811f121c2578225255d019602481fd0902465c2c486631fce26fc309855302be219c73d822880bb0d54178405b8b6216bc341401f8002345a009c0131bfe02b4058801300ba016c0b8801303020194009913f003d01966538e45094237a202dc01300b6017600f92351c65016e009801f030235e404c805b00ca010c72288fb0b5e0174250801f0bda043471087dd022e0a1c2698fe30141019607b801e80b7004c0c0805b003e02b407e804280b7004c00f848125660134266818708cd010e72290cd1ca9007e0008e60802737f422080430122004c02d8df500ca3a7c00f8e2680cb) (ReplayFast.packedGroup 6 0x5ac0b6409f801241b403785430c2e027c2ea80b30346221c42e82eb10423d5c43040b3801241b404f865d0baa01bc2a187b30016185c00080b302da3c94229831f02e646b406f871082e7420c7af90391e0502ce004906d00023ccc42840af802200847af80f1117245d41e08f62813f002403785430f66008400586170002443404f80b703463d5442a88871116223c32b81710de2478c059409f8c2e44342a18011004216a466f82a71c3605b40b988b91ec501be0048001015a02bc04f90e30b52025419086170c260034022806f19a2199c33084930302058c796406f8b52185c2a58735012a0c840068481256601bc266850d0cce1a8c87382dd105e065a04fc00921c600240579127000205ec04f419787461cb20c0c5fd0bfe190c3338239046a1984016409f8b52025419086130c2e027c66882af25ee15cc32d910c82f70024057854b000216a404a8321008a185c0548e990cd6175c38386a3119217f4330802308ea00b2057c00921c600240578735015a00040cf85a90c2e07e4191854b10aa0c843098cd10d861c3487d863f142a283425e84e5141d03e6005869f001102be05780f882ef199486589f9068618f426e8dbe82e716fc223917906be23ba07cc0ad0002067c1918eeb02da2792057c00921c6152c0568001033e002c00486170b521aac88383230bae0ab474c866b10aa3792005c0090c2e16a4000800b012a301489383210152438c93f809f11f2147c5358cd110b2175a04fc5a9012a0c8430b86130cd6152c1cd8cd08017002400080ad0016027c9358487082e1cd491a856b220613340bb80af01f205ca0bbc5a90c2e29ac3658c1682e7184430b87d70a4603740a2d21d21cd03e61c090aa81bb16a422b409f8012438c05680090002002c750809f015e05b477580dd01fa104402140dd8f66185c2d480250bae337c5358e1b0a4633041be40af8c2e1f5c93b83dd0a3a03f420880f920d9027e00490e3001216a430b800100163a8404f80af02d617ec53585270a460df495680dd028a05c47be4145834635f420a886d0362112a06ec617054e443441a8c8a815f002487180010012002c750809f015e185c2d480b701ba3ae42eb82ad078a05140b881731e6622d20b9c6170b5202b41be90e71ede05c430b825506ba339a0a2cf6306fa03cc6b740dd8012002c0008ea1013e02bc05b86170b5229ac2fd837d004244d42258f62816f185c2d485210a4e0c8423e90e6815f16a430b82a721c63ae453585fb0a4e148c1be92ad004220d489a82d10631027e3d985a90c2e02b43eb91bb24ee135c24283dd00de248428e858b0a72148c83690e70746068c15f921905ba0e0431f86ad066a0b1c80883d51ede05346be817111be02ba005c0090c2e16a405b80dd013e49ac2439099082e48d430884cd001629ac38381178566443204fc009015a00040cf80b71dd605b406e85a90c2e045c01f81fb02e222d4190861319a21b0c363850d0cc212e471480f1013e3e441d585d6822f1f5c2428671049a13744628676816f00242d48617016e073c9358487082e1844266800b14d6199c60b40b7801202dc0b5803f022e05140a8416b8c2e16a475c83cf0bad054630b85a900761afc156910c828b002430b85a900021aac93885d7055a386c335832103f613fc010883d1ca6044411441178c2e16a43eb91bb07ba162c2a586ab24e2175c1e482ad1c3646940b9857e816f002405b80dd015a00040cf80090c2e16a435592710bae0ab4335832103f647c427f40b7807e185c2d487d7237612141ee86710ece0934786858b0a960cd419886ab0462175a05ac65d0aa615fa014c0291d31009642c8cd10a4e148c1be8f63004a132a052c2130641027e35186170b52184c28684bd0fae334438390e2811f0c6c18f82d5180d00ee53585fb221500a6239825a803f185c2d48a7f0d7e175a009cc6d102d002e20b8487246a120c3eb4001801200ec009801f009200a40af80a520ae1bac0b580010016387200fc09f002700ec00080b7002602d40268099016e002401d808f0af223ec2d5824f0a0e032c00f8735022e43ec0a688b90741045e0008ca91c8e00c42508ea9201e262c3a287430e92380415f87510f5223ac31280a30a72070413b84090635023e000803b016a0024047804d09024acc23384cd070d02de00480b50132354c05a803b000207d404740b58076000405a8e350002007c01c8ca9230a0fc43a280b704ee0a0c3e2814d0b7a11746ed40b58076000471a8117007600040568917016202d208bc03b003d02d6700903f1c8d023e72b90cd1c8d00ee00480ad00760e3c04780b5009217c4084c5a901320c8428583910c2e032c0af876f028902d6047809f82120022047c08f007600242d48099064213ec1c88151013e3414651864100623ae413b85b8813f002408b8e98811f00ec00485a901320c8427d8391011e027c6518d051c5e05543ff409f8a7a05ec04f874f016a0554835912b192502d6637889719f1023e00483910b52026419084fb0a1200ec04783911ca5023e004853d02f6023c0aa809f0e9e1dcc89580b5136a37ca05ad2770591027e25286171d2a1f6405a851b057e1aec873408f871e002430b808f24ee1f5c24283dd19c61374490840d00562e6201dc0090b520264190850b0722185c05680cb0076)) (q (ReplayFast.packedGroup 6 0x8400880ef00321e1c32b8dfc8033004c01485a9000200240ac86170bae15240b38f47014a074c00f8fdb0ffa02c488587b9100e21a2009c0010012074c0e381d102ce056401485490c2e0064009929b1e92045a009c001005200240ac816703a2071c0e980190a92185c2b980130baa3d2432d835510421ee470640138052000400481590c2e059c3fe856d0ae607440e381d300323a642a485a9221a0854103820d0026256c08e832080270dcc02580ad219e03bc24480210192227c057834b0d9a004a00cce990a92185c00f848900da4a6c70d866b1e9241b48868021003200440bb80ee80db3a6430b85a90ae615b41518cdf0cb60c7c04785fd1cfe0324036810e801300a400085490c2e16a400485bf03aa027c05a8eb90bae234c1e292d501d902d630b85a90b7e02d494d8e1b1df223242fe855302e5027e30b85a9013e3ae42eb8305047a194a04fce99003e12240ea8549016a027c94d8ef88233197c4ab40098052185c2d480ad000200242eb81190a9205140eb84010e4a226c32941458052185c2d480ad000200242eb81190a92047c0a2826502a2442c201885f1bf9054600080290232047c0a281cb015a002400080290c2e16a42eb8eb90ca6485410785490f72099470682551b0a05fc735414580523a64000811f0912072c30b85a9015a00242eb8eb90232152402582ad1e8e1c9c73d86431dee11d40b880d325aa03c40a283370cb5051602580f1002e061466040b58c2e012c2b98a7d066208548868f49161e40cc1aa40098232152430b85a91d32054424480b503ae1004004929b1c36267446485fd0b1605ca004c6170b5210042a4804b0ae629f410a8209221a00248858145034d02d674c8151091204642a486170b52072c0bd929b1c3602d42a086d5041e3b74335858b20da15fc0108011103102d630b85a90ca623242fe858b016a15fc886866524320f54159417b83963a640a884890232152430b85a900964bfc2b983a1030215040bd865b221a3d5410a82070ece23447d686cd015e0d5c70687b50a9906060e592ff0c2e16a42b983a11d32152432988c90bfa11cc90c817b03023d241aa8185161e33020c2c7b90f69060630b910d18da085471287b50fed05ee1568e6c82a3152430b85a924ca047c35f815114d617ec01d81d7030a267407d83570f6a2c3c41541198a92185c2d49249003e122408c81d702f63ae42eb8fdb054e0604477862b01d9060679b820b12920d520bdd249003e12242a4809f133a1c9466f929a8233185c2d4811902420b442ff831b063a16341519140813f152430b85a90ca623242fe82d51f5a162c0b98b0f0cc6386c31f8cdf013e3d1a0b9c5810d2a03b200fc54924ca3a4c00f411d86ae218a00fc6170b52007c35f8eb9054e04720b8c09906aa3cdc3b78808823b21646688a19221502be190889f0c8611d4427802c805300040b2802880a74c2c12183208053396c0008053015e00a46838dfd1476390a07cca2b146213bc27484f5144e28a494989ca805300040148053015e151424084ab0c0a341c07c8dfd1f5e1d5c3d18481009a4b9423340f980a600a4000917f194903ce31b837480a7396c72984a500a6341c40f8dfc81bb167c145884281633c047cc40538052341c30f9235227e32947218e5300a649143e787d50ea2024c3b2889d109640ac13b90dc805300a4718409f886a0a7c384808e8053027c68380f301ba396c0008545015a02c401a829723424d546298831117e1d4c2628561022222cc628824122e200a48fe88a681e7027c683803501ba03cc07c8745266a314207cc751045a2272079c0f3204e1c7c72a40f3806a000414b91a118a622fc3a784c502223a54729804b1dde3ecc6bb40dd9a0e02b408e409f813e396c68393510002018c01c84230f961d648d08dfc815f187c931409f994a341c04f80dd000202b405880af030a378c6ff900f1c8903769328000813f00040319265023e02bc0c28df1057203742a28ea104ae212426287e3029a027a06ec00100c6390c81f88911bdd02be08f804b02ce1c2419885df01da29f400d865f1126109496f9252813f279c3fa406f82ce44ca014c03502ce0cc42618853098a04447d14025a372312a000c0011b5d002e0bc8cc880130264113842e8003024400490e300de00242d486170a86002c39a8001012a449c29686b3221a14c42eb4001801201bc2a1800b0f66185c2d48001004a147c74c88c90bfa120437f85931d72175c42c83c50f7203cc72740258a861ecc02686170b523c740148eb908ce175c059848102e63bac01240298ad63c7401087350b52185c9218a6b0d96148c8e4400b81f201bc00485430016185c2d48001015a027c04a9127001a0c84296837d01fa104428e90e7119217f405785d705ba3fe48ba8028815f1ecc30b84111e9244341578f551c360b342be409f80de00242a186170b52027c24b85050a3a147c2fe858b0f6605c42eb80dd00de150c00080ae81bb1ab406e40af9ff202ba0b8c00900de150c2d48617013e147c2fe87b30b16148428e85050a06002c0008e9912b602bc0b886ad0c7d05c63d986170b5202b488682a71eaa0e8c37a8e0d1afa05c412a40af82da3bac4fa409f80de002400586170b520004836809f1d72175c0598543015e2c3c7fc8173854e0f1405b8f628167) (ReplayFast.packedGroup 6 0x174c3108064825f43647c4857904ca12a42a184490cda27fc1b985d7025e3b5c0608069211904be2fc819b01720d4207ec0011dc2402c30c80a904ca05c41c780950ae2172c2ea85d1205e12c4257895b02ca475c029812f01fa23e428e84490cda061207ec1b10002475c0b280951dc2172c81785d1095e12c44ad80490ae21864054900b02e20e3c2a5817302fe006c03480c10026302c19f80fc825f1e041bf812e836305c41c78095009200048eb805302ca3b842e884af0b9640bc258895b0baa1e0480586190152099405f8a6b0bf619a428f83df19721a643868185025f358c702812f1bf106160c2811705f2208a0c2c57d14420e5451941818b521e6a0bfc0010c4223e4915861900923b8405380a9201602540bd8bbd017a0b7c774801b067e45d420180bb0e6a0ce433980ef0e5a13342e680a482f742ec05c86c10b7604d411a802c82ef100c07d417391ea3b5a0b8d1271c31058e88286d90203100c06040fd867203ba043c7bd0a221c8a009c5bb00ce06841a94001810e185c009839124c605dc0009127001a0614080840d0ffa0ddc07e8a70802705cc009816502ed004e0439127030a003408081a90026438c00085390ed1021e0b8800d010e46d20a8cbc10dc22efa043c16502a201cc043810082a3178417082af0562058c0a8818102fe05ec20682c314aa098499a8a1c82c704040d8824702c506c616185e105c20abc1328a1c834b00cc02c81a4834f016401a81a5881a34c403c40b186aa1cbc34480b08347197c0924037893a00da0cfc61d05ae3eec06090fd00ce064c3b841978f3e271a050c29701421d5c39e90c303c61e8c3bd91b10ac221fa000c0011a3906160008d3883030004694417f800234aa0bdc00118e905de0008d2282e700046a04171800235220b1c00118ed05460008d1e828b0cdc2db411d823a2bc460084f317e5047608e8aef09da2fda08ec4e709ca2be208bca85151e1394543410f821e2a9c27689d4821f139c27289de8213006c00780e88203000469b40eb810e37f40758001010a350a075c001010e161c64640d3835a44e47b981910a96096440740d189523122043cca5010e03ac07a805f012e034c02082e70bc2270c82685a121760b7c0468089068208d42438351075e034410f80a70ac2341c6ae8e3081a700046a18cd91bae1ec47184087994a03ac72d80f500be021c17385e11386168482682bf21760b7c11d8cd92376034c08081171491040617385e100be413466c88e1012e021c0808321021e4a6c2e885d5096212bc56681090a42256c15986d90cd62a941c78acf025244dc0a0864d0a9629ec36d8498821f178417381011386017c82682df047646ec66c8341057e168408781178c4217846eb8e311c86397c24f85a30bd623a472983111a0d043e51785d71586082c3fd8a688203270c66c82bf0b32171c25881091a0e375c4748e3081a7270c11a805f209a238404b8041112600b4080810f0642172c069410f9126034c3818f2926090406020930e810f069400085e10202350c173808702133bc402f88e11386071c85d831123ae1b02080c0f105ce178407a80870c16017c04b85390c0a178447089c3209a49fc9998d071cbe390c3168a770a8636bc72984d5212e2abc01f93051aee178c0168191156e08d41a891051f6e0d840918b0f01dd03d60008d4281e3000466c8d4281d703ac13e82772366341a075c277236a09f463740e5824a0d5473a40cf848e2452061c63b0a0a02d43a6852e816b1414058c687064102be1e983d701ca035401640ad81d603b4064934e80430084067901d0bb9027e3618cd0813302641fa409191b63ba2047c18301863e940ac8435091a075a03fc2931fa501c608a807e80db01ac8c89113105a184c1da8a6480531054206869a803f185c71d40199072339a009d127008a1cc415781088023185c75c8f49221900261c18a948003024400081650052006401490e300523a640148009015a000400f8071002215242a286170b52120401d846b0cbe01b40b5801280db196c0364013800200a42d48617003e15142a48009015a01c42408487011e004c01d8eb911e622040d481cf0796099447781cb10d2221c445886d10aa195c1f4841e80e33a642a486170a8a16a481781d9090200ec038816b10b233442c98345221501c62d486170a8a1524817848100763ae40ec855b090e0d5404f8ff91eee118c33083cb0c96058c074810100e1027e2a485450c2e12042d4803b19d5023e2a486170a8a12042d4803b1d72121c82f80b1054e442c036c85919a1007e01490e300523a64036801f005200042a485450b52002430b85d7221a1204243846114d617ec7aa86d50c76136c04781d30239023e00880210002330407a80f101d6233c32b406d803e02640108029000215242a285390012185c2d485d70aea443413b85b50352243c89f924901620a9c23083850d1e074c1ab806d011e027c45f84f31115027e6508cb1050a3202047cd031a260a14661406d92fe25044c0841b1299007e01485a90c2e002400085450a92175c9218a6b0bf603ea004c00102ca002200cc0190001002601480010012006687186170b52152440a4013847a0e8a004c0290c2e0004931802921c600a430b85a900021524004815902ce07440e980131d72175c7a392d5014a)))) (q (q (q (ReplayFast.packedGroup 6 0x3d4227800b00d620b48898061032206140578175006e11fc8809199035a10ac0c9834b1daa4494313831f041204fc2c183ef005e050409c84fb04ee0afc0f682bb065a0f543498133011e34247308e551bb2128c6e3408f82f2170c2cd8d0a806f06440308185006e137423986370c7a0a2404c403781ea06b48bd80571f021372005c00d01ea072c0888175015e189c36d8185032201840c98085194a002c0d4879f024e10f41b8831f063a401413b82bf0a72023c67f8d0509aa491401b87d30fb613dc6858cf90c8e49143ea80930f9e1f143c2849d00b2114401a84c700f6342490f859b08ee09c4413845f0aa21d02047c061011e0984713408f81ea002c0c28085194a023c5fe8e2e801702bc31380612456002a047c0f5010a32940c28061040a2ff4047800a840b05e472a41cb830a018400681cb040a39540bc8e2e840b0a1468841cb81ea02146528061015e072c006800b040a2ff4113826182f23912113cbfd1c4d081607a8061030a02bc0e5800d0016021465281150aba081467f400b9b42002c6d841cb81ea060c491417581ea02bc3138085039502be07a8185015e0b5c06081830c3e089a057c0f504c2064c0c280af0aba0a4436b81750526023c6d980d11b510a4e0d4854b035214ec1498fbd1c990a4e07a855d010a329462a800d050d05d60c28e52815f03d414882610326061436b819100c206b48cc8781105a444c1a5830d060e05d426e80af04db14fc136429181ea09840c981850dae064403081ad1cd60a448cc8781105a444c1a5830d060e05d426e80af0a7a36d20bac6370c7618f42d98098815f03d404b854b00d611fc89291010b06427c31e863506520824092915f02820d8c057817485230a440068d18852303d40c28085194a0a446de808f01e90a467358bfd1c910a2607a806b1b9e11fa068c6bd09aa034462a42879cd2345c6dd8bfd1c9900de02c8036850b38e40bc8d0e84db14ec6d6419181ea019c0c880bc84c303d40c284b1011e152a030c0f50326189475f818504c206440c1806104da152a0c7c13902820f42030c0f504c2060c0b78ebf0a72063c104813920aa36bc0308e1902ab0554683418f81ea49040428193031e12249648261030605bc0c285e7035a12546e5847f0ce20d34006814d1d7e14e4030c0f5010a32946838e191b5e04541438060831f03d404b8261030600040c78735099a0a147fe9043205d0a1607a82610f0205bc0c28ebf0a72126c27d80f5010a3294729914d1c85063e07a8261030a1e0484d8ceb031e0e1a130c0f5030a49042f381ad010a20b405e85950036003c00e8261040e052c24487350512256c1424289829612542af933c850b42b4235426181ea02f403381930c4a06b4130918d0695098607a81930c4a02f4033826d054e3afc13085db0b5a07442a5426181ea064c31280bd00ce09b475f8085054e006c0d68285063e45041304285876621e2136c0f50bce02141078c070c4509861f6854a832703d41698193018104ce09993511cb5025607a82d70129093e0c28107049d096625482592372138c553425989ca13a45504257902203d2129c9dd13a20be44e541cf84260f4a0c3c115030d065607a8507041206543f38537039e150c85c92c0849f453c07a424d9be20a24659410781ea093412782db0a0e0654083424f897e03d2083c209039e041c0a58ff30709093607a81950181090e8d480f4847f1cec14589ea830b03d40ca823f0a0e006c0c28779029605841c2423fa55603d20b9c15301ea0a1c0b9423d9ca608ee0c68dae812f025c07a4239852e09b2118c485194908b604d807311ed08a6636835701f5082e82683511dad0566105818302b20bfc986415d8306057204fc613013e3dda0d0c2770f8205f20a0c3fd02820682002c0050211089e2a584b084271a341c641d585ae03048e2861f012e0634494840503aa1802107c1ad0d560a9c2a784370c464b1c2d6826706de3f5a106d2c9095d082e0c180c1177a3a942d24209812e0c82103c38503260fec06041738072028c13787570e9e0afc39e8e9102e5081626a89d683f709f416181fa8407025c0358781105a1494290847f1b9637920c6c18d01e907ee14c829a831b063416c41f58b2e3de20c6c18d0a8e07d48c88bbd21b210fc47291e71f5907d648e90f70a8e063429a86c903ea474495041f986ce24ac1d441f59d420b620f2cbb911761ada0edc6550d5d075e02382a1012e220a0eac1ad2236187c16b85b10b5e1b542c9860283a3125489c8183003603040a583fb1f0905460a886fb0dde2f3a0e7c097092a17e405a853681fb03f480d8eb8838310c40b38fad038215240f041cba38a1f220e0c43102ce3eb419683ed01da04245878ed722ca48220d8c40b032a267c1ff80c1177a0b7a0cdc34900ce16ea0c2c19b256d05fe8ec8045001a41e20b9d1cd04a50406369819b020104be5608a9d09522b3a07ed153073d025630f831c80cb007441b844504d236441de9072800302ec07e918702e20e3c04a84cd000216a430b85d706aa3fe447c80a48003012400080a701fa461c07384cd0e6a05940b8838f012a014c3c0900b00ca05cc00e80690b2a004c82c87a50c7e0d5409e406581fa461c0248001014e035c06f80e70e6a05943c787811dc21864054900b02e20e3c04a812f0962) (ReplayFast.packedGroup 6 0x179c04280051b36024e107854a800b03d4002806d006e030415f809d1aa2021465288d509c101ee07a84e1010a32940188005013a01b41378d5080db03d404981ad00da10ec7ff406d81ea024c0d68fff01ea025403681ad00460214920848900f645041b08023015e16ac2d690fb017102be07a80050412184c05780b981ea008c75f804d01da03bc0e392a8815f03d404b80230412189405c924080f703d404b809500da0214011924109124d0c312800500f6082440a8613015e02e64ad871b21f502be07a80230c4a0c7c042924109124d0c0498ceb0baa08a472f407b81ea008c312831f012a01b40429241091216ac2d685cb0d4d01b607a80970046001431293430126179c270806b01324ad4889882d00da0d0c21d807b064211fc2d684dd0c6e19b413a86b3045239cc7128dd71c7e0b8c6c2409581ea008c31285e7000a0a8c057809511524ad2057c0f500460a8c3129241010a1854244409d81ea025c0d680230c4a490475f85e709c2026c002808505ce06a404e82a3258e084c05780950912165411b86450a961b6c35587211dd605b402189ed13fa280c08689fa815f03d40118625013a02149208ebf035a179c10184df091102766eb80f5010a329408a84e1050606a40118ebf0a7200c404d80051e6643443a98755116623ac78c924f0375023e2aa80f480c704840374023813a396c27080631c6203d404e8093035a4d0c95e8fff1f5a0d0c21d8023180e4c5a011c0f5012e001404e8093031a06b47d682131ffe10ec9a192bd011e1924011801b019a3b5c0578ceb099e036406b812506e60f54181830b121502be07a86811b8a14341044023812e03d404e818d035a00140498fad0046084c7ff843b06864d0c95e804d011e192472d84e1013601bc01686b505160aec42287b51c4a07e41d489e9062e0c7c07380b908ca12a40ef409d9b5e02bc72d809d01ea02146528d4709c1027604c80051ae203d40428ca5022a138404c8031029e02743a98755116623ac78c8051017a05bc0dd85390a7e29cc72440af89c2396c0bc80f509c2396c0428ca5006200140ab8da1015e4714889809d1c6a0afc3ab87530b360a2c47340af81ea00142708157010a32940188da1210e389a04cc78101e9025607a806b105a444c360807b021639e2012c0250dd230ca049c8f101e9023e0ea80f480c303d4002806080f703d4892855900cf184c10440619dae0c7406080670f3900de1a1907e805f1fe437b802f0df61bcc61f402f8dee31043808c68801b3d6c9a3400b9c3205546d7400581ea002c0c880af0c4e12c42a482d7011e067c0d6842b0636064c04a892b01ea3eec030800d0009002e0578627096215246d780f5001600bc007801d006e024c0a68fdd0f0206140308085194a01ec721809917fa06646ea4099801600dc0a68fdd1a0d01ee03d8e448127025c07a8191035a064c1a580af0c4e0534215818500c2463402e849b01ea1424285816320f63f1443e872c80f732947338bfd1a2900de07a80af032206b4215803701ea00340178191032606b41a5807b0222003c00d8161226501ee07a800b005e006c0578627032201840c98207012602e403d814b063e142428582bb1f8a0d3a049c31d0636301c15d40378126058407a80af0c4e00dc2588549010a06440d68197101d024e07a80af0c4e002c0c881ad006e203c017820700f610ac18d407b81ea02bc31384b10a9202140c8879f001e006c0c2806101720c240a5850b02c60794503872c806f03d413b802f00a2002c0d680af0c4e06140c880610326021401b80c108560c74120834b180e0dbc03d825f1fba0e9409c872d04121a1c0b1407b994a375c019807b0e8a1d44049408f81ea0214289879f063900de07a802f0036002c3c081ad0b2a02bc31381850aba0b9c36d819100c2064c05c8305006e023c0a585090a16058c04c80df001a05848ae82ba8133034c5818aff16022b9404c8afc81a70b9c0698aeb15d22b9c571810d8cfa0f940db40d393ba275c4ed89e30133145c2f18e68811f03d41dc8206806f1b6c0a18fab242a1cb41a5837115ae2b6456e8adb15c22b7c1f18679036d00be07a800b010a329476b82bf005e081c01b82a1011e025c07a8277009e032c110810d0f4e078c0a4901d029a08242cc8e9d01274344683408f81ea02f4057862709620614069403781ea00bc00581ad015e189c0c2819100c200dc15d822103de18d431c895f0856058c18f8b0d0e5900de04b80f5017a3f740248139026a00b48578208805f058407a80af0c4e10dc017831f006e0f2c76b9215001612c438c81850326191422a825f071e1e040d685950a921b6c0948085194a0b9c11086691bae0a1c047809318462ebc6138c19184a445c92c92208127094463281f71795023e04785e314de09446178c67064e311a047ca6704a230f4616832718c500de07a80af086e02f4313800b096215240c2819100c2064c0d6834b011e082401b82a4811f03d40c8850b0282058c1ea83650e5900be07a80af086e3b5c05e800b0c4e12c42a4818503220184181802f07a205041048037a35e0882017c19106c2095a005c0f5001601840c88185015e05d4889882d00d646643138193035a10ac1a5803708fe449488086350c72058c017836f12560c0c3968209031e1ada017ce31001a)) (q (ReplayFast.packedGroup 6 0x3b6c1b3818303c2035c109806f012e00141b3842105721ebc0fc8e24813f001407a802b005e438c02d809f009e4c34059832f1ec102ce07a8097013e00bc494802b020612c4871911b00324c34195843120e6057499880bd1dae084c0e185ef07aa03cc052409f800a00ac871805b02fa03d400c802f00561e04494805b24d603d42ae90e3013e03d404b800521c6446c65291fd1db23b9490681df0306084c47b82b710c9027e00282b71485021e7f28e4280c300141a08345089500be04b80f500b600ac00c926b036a438c3c0855d19d6133c95e8125015e018483e8cf7005d018604b80f5000a02bc8718ceb099e049495e8ca5013e021c1208e5f0f5e04ac22487a508960d7c29f823f00c20fac8f18852810f03d42ae80f5000a397c3d780870f4a112c1b384f509d62f0a057c09701ea10140bb80c0810f03d400287af010e1e948e9409f81ea15740494095856e05f4521409393be276427489d680b7001407a8fdd005606d4770816523c6461c00c81fd246e12c47c682f502b600be3d7802f1cd5012646b8e4e805f36d4724853d238d00ae0178165012e00140178fdd230e1e3c2548ee10092000400c926b0a96476415a805d01ce02ec033802b003a41cc43e87b712021cb43338492805703d400280bb230e02f4360803700563c140628492805f03d400c802f0a9633ac04980e7029a49ac02d8eb9073e02cc0b580af04ee04e405e80c100a241cc15f8241012a00146528cc9239e1e54678914b19c502560708ca480b70064017854b009a119c2548481012602543908715013e0584033805b19a1027e00282b9049a291c72d409581ea001400c802f0a96013423380bf19d61204254809301ce49ac05c8f070e321c34782805b067e0824668809f0276396c0f683e7056e025443240b9812e33ac2678093003202e41aa86b702c2019c87d40b981ea0014935804d08ce12a405f8019005e152c0498ceb01ce037c39686670d8e43ec02d8067041205840c8813905720d2c05e911d123100be07a8097000a013423384a9012633ac07384cf0032059c0e9911b12520e1407d92bd005e049415c890a812b23dc652409399d6024c026805a812703d410484b90126186c791801924d612bc05f9243013e064428584cf019618fc04e81ed015e025472d40af81ea001407e409d800a099477b892b1899025607a80051e4602fc231834b099e1b6c2da8095013a47a477b80e303da0adc0be80af0d6e0e3c5258251147102be00285b502fa0adc523409d800a16d4074832d03ca0ae41268af4812b00142da811101d20cb40f282b9049a291a049c09309524052049c09319d5019e07a85af00cd024e07a8019012618e42d8820903b21a2446487810b25024e04b8019099a133c2a5807b0a1a26ec190407b800a056407a406d812e068a017c097000a03d400c839f0b5212e42eb854b02b2029200cc0f5020e0064675854308723e3401780010f1e3f748b284a901ce01b42d7849280db025c0028fdd23b2014c0c685431dc2478c287837d18da04f42ce402f81ea025c00280190a86041c6758f8d087206349358ca5009a13342678467095202fc017814d02da037c07380d701664594036824104ca1edc1348367042606844dd863f06fa1e9c636805100f501b604b80f5000a063408380b302da436405f854301260f0c036821b1c1a26ec1be817d07d5024e07a8373137621ac1a5406d812e00140c68107016605b42a183c3043626ec1be817d045a0fac68c402f81ea00142548543020e0634017806d010a024c3d2927c80db03d404b802f21b212a42a18f8d0872041c0c68ca500da144c4dd837d0f72001470680939e661532036c0f5000a150c7c6818d0212214c05e80b70a4e45940be82b707d634641168e0c805f001407a90d9017e1edc77b892b137604241048521017900666758ea101ea025c002901508c6041c0c68f8d099e006400080a71dc212c48ec812501ce478c17a80530311006604b800501ea49ac80a8463099e13347c68439031a01b40178449152e33dc0668125012a024c68c80c7000a02bc9448018812709dc0494095800a00bc0c68449019a4054240810724d6329405c809d0129033675c86170b520f142eb40b9800a49ac0c6802f152e33dc224806d0172031e8f183bd10a60ada05cc00501ea025c935901508c6133c092818d005e112403684cd1f1a10e46528093010a02bc9449334815f2e9c5d586f31751024e002821d02f900be04b80f5099e3e3404982771d720494683809d005e1ebc19285f50d9e0774060409d800a09f47064093a4d640542408d07020e06346528093012b36f401880950ea622cc7548e4e812b031c0514093810a041c0c68daf1e6643440c38754810b00146fe406d81ea025c002926b020e40542408463099e13347c68439031a329412082650f6e01b40a6816d01ae02cc1df8125042609a41b3805b0c7e068498187a700a2021413587af00f50216028802f00f7038468c406d800a03d40c6926b0d161e7c3db8265202a120421c805b0c7e4c0c119892b021212c407a8f271dad0186002876a80470adc002c005031a02746d7400581ea001404e806d0126366c04a8023035a1894042807b057e099c030409381ea01b404a80230c4a3afc2f380850125001607a806d012a027401186251d7e) (ReplayFast.packedGroup 6 0x61e98680f4830b1b0407a4183800a10420bec0050acd05e600281f0802f025c00b4177800a2eda0bac00511b505b60028a9682d7025c2174169812e109a0b1c00511a505763d280f482b3025c20c4157812e101a0aac09707f105460028300829f44e407a4083812e020a0a5c097075d05261cf80f48287025c1c94141977a03d209fc005128904ee83e80f480af015c07a4135a09a03d2097d0d901e904ae8bd80f48253424c07a41259ffe03d2090c09706b5047696480f4822f025c1ac410f812e45f2086d11301e9041e00291e28207025c1aa40fd905a03d205fc0bf01e903ee79f80f481f30014314406980d203d2073c0970641036e04b80da81c7001416f40e1800a112206fc00508950366002844481af00146fa40d3800a0ae2068c0051bf103360028262818f0014134405f80be03d2060c00504c902f60028d86805b025c01640b9818203d2059c0bd01e9025676b80f480eb060c07a406d800a331a035c06b01e9013e3ab80750ea50006000817e8093025c38e8124801303c465280851b5e01cc00c80090aea4cd404a400981ea06343c0855d00e6006404a9335009e15dc0048461009212c40368b0b01662a844ea84eb153d02ce05984e309ce2762059caad09e2275a036c259155a2a7c2778ab28093025c00c8073012a4cd402780090aee06342a484a91da602bc0928e5f0dba183472d400981ea06343c0855d003212b423285390a9213140368ed3015e1efc00480491cd5025607a8005031a1e042ae8019012a02cc512802f1e163bdc00489d2816703d4002818d0f02157400c8461017200bc7858ef704d20d9c3f0810f022e12a417b8ab0812b03d40c687810aba006404a8461016602e65148a2709c6139c2728a2b139628c42a48ed8816700140178f551e163bdc08e4095800a28947aa8a3e80cb00147044051800a382a015c0051c09006607a80511e8a00643c09159012a131401584a90a7249ac6528085018e01940008165017236a46db80b30b4d02e608a8e5311ae390a032c0f5018e02140288f4500321e048ac8095005612a405c926b194a01940668d070062021c729406581ea025c063808500a23d1400c878122b2025401584a9009e49ac65285490206192403287b91ce6393c68c80d109aa39aa068cab1150e0be40fa406581ea00142a481cd0f4a02f45de8064819b0a1c6d48ccb1b6e13540fa8aaf15620be430585e3150e36f438a8ab6818f03d4042805100321e048ac80950056013c29c926b0a1e06340ca8543018e3ccc11e800501ea329408a80430662024c12088af239a1dda021c0050892116402140c7800a03d4028802b0a86040c9358f45095206348ac804f003200047708fdd00da478c0738093115e03048b18c6d1cbd031607a810901d24c1405e405180a2021205cc0f526664a642ca405181ea1e04721926b194a375c019801900b2014405c90290187345c304860b1a2a34640018a771a1e3f9466540b9800a329499a82650002461c05c80b3022a3bcc4e540b9800a00040b440b39b7618246dc4051800a00ac9358ca504ca4cd451284a9062500ae256801909621204935802b0002188405c80c30166014472f40b3800a18846528265266a02cc68c8e4f1ce628ac07c81f509d63e3476c84e315d902ce0028ca5266a099431080c5031a375c0598909199503160028ca504ca03d42ae93350c42375c0598d171a02034468740b3816628ac07c85d31dca0542061c0f5000a00642568481096200ac31080b90c0a49ac7068e0b1bf2030c2ae80d11c09030e07a80051c1a32940c690d91b2a045429f89d9025e3b6467b818a8173025c07a864901860402028c09701ea0014015801909624564310886f009e49ac028809310ae027c00b85d300d21ebc3d28064813f03d4002809e80a3001400c84b100560274310886f009e49ac3db802f00a224ac032911d0ba61eba059c28f1435025607a8f8921b248da037c00517b100ae026800500320274256926b005612c4314848108d63e2403782b51dc2093404a833f070a290c002824d056a32948fe8fa70e2e23dc43240959e0a290a037c09701ea001400c809d095a12042358f89005601bc76b85bb046a0d040168f0501ae029c04a406f81ea001404b8069003212b4015809d09023e24037833f05be030425886290866476419682b701661c5c91481ce8167001404a406f800a3c148ec809480570064027802b00de0cc404940b181ea025c105409381ea001410f907303d616ea037c0f5000a00ac8ac804f095a00642588481112a01bc04e8093014e0ae404fcac71b2216ea049c0f5012641340739072813b03d4002819a812703d404b834b00d21ae406b835080df03d4002802b00320d0419f834f0b7500ae002809722b2013c00c84ad096218a4240926b0d163c1c7c4802f1dee09a41b3802b0162001407a9159003212c4314926b194a2ee43978163031a36bc08a809280a3001407a802f003216ea017c0f500d208bc76b402b81ea025c00282ab0d163e2478387b7048232941a0836706c20db42dd801b00a2447413b806f005606c4109802f079e0272017c3d5029a00ba02dc00519cd00be0708093022a332a015c0f5000a4b440094019812e03d4002926b003200ac02d802f223624a405f90e301f6027c1328edf0d163bdc134804f22b2))) (q (q (ReplayFast.packedGroup 6 0xdac0b680010a96211c77c40c381fe030c52740ff8db6014e057804f80a6013c36784b102d217d429580b881ab014c02790e281871aec06a80c3149212a451f40c38dbe1b9437680c281fb01d4307814e81bf0f1c07040d5948a293c37386ef0dc2030e5258a3d241e2932056c12307b1029e99a8084812f3b6476f8088811b08d4325408b81fe0152043c2bf021901e603c80c681070dac033407fa66a092a03cc0f50ce901ce034805f223a36441b0807280ef02a40008605095e047401e873723ae01140cd403d812a02cc01e80a71d92025c082814902720612033c15d01bd01960ae807e80af00fc0444017831a005c53b80af00ae017c0a7808f00ce01760758e5c80af005c0d481650105005e00280171a2a016c00b803900ba063472a8c53113a20c4262874f0ac21f349228e4500d603f4086813502de01940928187005e08d402b80c280cb063472a807b1af214040328001068206ec6f1884d0482091c0438dd880bb000402f80c701d604d40a782bf1cc235e405f818704de0172033c5a90c2e019c66840338b6a001200bc5b5002e063401980851f5e394c3a787cd052e113c6ae8c5300ee0afc08680b91c8601d47bf849d225a35dc122916708e212d41ce40778066021414b8d5d0ac615946298faf0ea622cc3ab873d006a167c13990c3000e079c03c80770492131c089807b06f235da019c05f029e35dc2da805f006603ac0458231015a397402d87e31f72167c0d4823d017e1f0c09a8153265a023470a40ad82ca341c02f814f1aee017c06a803f011200bc262813502e638640b380ac811700fc06a808a811b00040dd8124810f3eb43f240839a0e021411d808314ee02bc00080870e6e03f472e8e5f0c2e438c3d98876810f3a6472e4083810629dc3058e5e8107168c53b85b5006a113c13e9021053207ec43982c30446314c41887570e9e1d1499a86510ac21cf4138800703d201dc2b481110fe6020c735840f0d22387a041c4a3055213f4818405d83763882023c5cd01cd00ce2da8017800a341a00ac02f00e500360bb821a801305dc046400582fe0594000804723aa0aac09e8005001a3a8402e8737095e12b40c485390066000439b86b501c2020c0008737001236f2006cef523aa011c0008225023a1cdc059809502be01340c2802d002e042c07f8087002a17dc5878f77021d001609e8001001a06c439b809d23aa05940af818500d2001419f8055233a36ba006c13d0002011c8ea81a3023a1cdc059800d031e04c209ed1d5008e017c0638135027a3bd4023805f01660414063812981ae04a2098c00103461cdc04385290262039a09ec1c102ee08d406d808881af03bc06b808880b709dc8da805b025709f4042412780be03bc058405b80b609fc68a4123838606e208fc37100a904161a1810501fe056404481ff0329046e07380130bde03e208bc02f038103de0c880bf069501be07b804b00dd03de07680e914fa198c0a2806f81a601bc4f440f586820cfc07140c780be025204fc177013d023e118808e80e701cc06340c180e60302045c08b194902360468ca48113022465240f182363292077c1231949035e12e8ca481ab047c652403d807a329201fc03f194901060208ca480bf017c65240a1829a0282021c1a90085032639481808093197c02440c3845a0212026c0cb0099014e0298192817709f400c40b784f2006205ac18d016d02660548d068117017c045408d80be0232044c05f0111024e03a8146810f01ac23f4083835205f203fc36701bd017602e807f0316043a03fc05d01fa43a4087405d821a03f403585f70bde11fc29284b080af012c04f821f0662034a029c0b50201013e28f8527022e02e2019d1fd1f1a3b647698edf10b603ba012c0751109006600080d6802705240e0400d813a02540e0813502ee0d0404980d502a9002654e8c3100490006042800101e23294009933501820024006804f003202640298dd719e600cc86f828d034a030c7508d0e80a732940d48cef022a10344e58a2322ea04fa027c38f01e232940099335018200240d4804f027633dc0938a2306e20d8c20a8a3104a2287a027c00901e2329400980c1266a3e82000c013000100660d4818301c2288a009c0190aea00240788ca5035204540098ee1055602ec10a805d00a638646bb813d06ee057409f89ce8027341c006c019001a03c46528085266a15d40048031013606a42b08e5b234208e43a987551cba22cc4758ea91c86067c07b8e531e661d1c6bb400d802600240788ca5009e01940068d34809f00642b08575197a375a026c01b01920612009c019002615d4027848100ae04ac02692b3099a020c26e833d0285013e00c80130aea00240788ca50062026c0d485611bae0a3c08a804f00fe222470c80871e66090c72940139cb603c46528faf0ea622cc69a8008800b001400980f4812f001407a809702f5070e04b868c8203040407a41c1800a16ec07a41bb838203d20dcd2a701e906de0e880f4836b083407a41b183ae03d205ac0970169039604b80e4835b157407a41a3800a2782048c005012102de00280b680a7025c029405d812e0172052c097014906860028904833f025c458419b862a03d20ccc1b901e9065e0028ee8832b025c00286b08327025c324418f800a4cac07a418b8be603d20c4c2f501e9) (ReplayFast.packedGroup 6 0x3e2c11a8ea103810126024805f016604d401f80c7003e47640128001002a06a42048a7d01de00847c58003004649b2010c03f0041012601f83350092032c0b08191024e03a2024c335004a1aa4319805f016600fc00f91d9002a06a420481b907a6008c08280030309011e50f82f914d101160428a3105f22b2a021cea1006d007e8ec801f1a0d008602f813501ee007200fc01f0096035c20480250042003c02f80b3018e016c8ad87570e7a00b615f803b00ba078c05f8156803f000400f8e308043000431081b50041007e1988015010a00b402d915b0ea622cc3ab873d009634d4018840905f20bb400f8e5a8077016c8618e5a80430cc435583db02c20082016c0250d56102415683db059618848c740258012397a010c1232021007e14b859f01ba02842f4401d80be02340e0401b802e38da00acdaf0023005c007c0011c6100363f88dac80131b6c0048277001a016c947801b00f20024007801100360054063401b8db60024029800d001e0044042801d010a0024006800f002209dc00d91b5003e105436d805301f6011c6aa401b810a1b6c0048053001a003c008801b003b0194041807e80371b6c0048053001a003c07f80118002005c00c805b002209ec0b8400f801a002413b800f00b64a3c0398095026a007200ac00d001209dc36d805b251e014c07a806703e5003e0048277001a1b6c02d928f0ae6014c00a801b001e085c04a80b3038203d4010806102ea07140a780ac80431b6c3378024802b1b6c004805b00a6003413b928f005e3e5c0e0805f002a0d9c0f9401b801a002413b805b251e027436d80210382006c6c7881d005a05741af808101b2177c033402d8db6014c012c00d03e50086004827700b61b6c2b6857300d20d040f58095005a19bc10c8021004a005c36d800900b6014c0068277251e3bd400083311052346c04880bb03422012012c5730db60d04337814100a6003403088cb18da1c0c2e280e6801b002402d802501320032012c12b00110036004800d02a1007e00f806d050602f200fc27d04f23312006c00900b6040c00682770db63b240558171001e037c216838f012a405c1cb401381d60142006c0090002005c0b2800d0023006405b827d19a9003636d800902ca00440c68277001a053c03a809300d6006c03480b900b606dc93480e30c2e00ec75c400d8db600240b28011031a09dc02d86a50026025405981350372003400f85cf02d612c428681cd098204841e8401f801209dc02d8013012a04d475c801d8096027a006c3cd038e12c487185cf0019004e36d800902ca004413b805f003a003c00d91ab00c60052008c01704ee000435a828102063cdc7a480110436447408b40098026030c36d815d02c6002400b8001003e16d40128043086205940ae8001024a00bc0a081c9004603b4167804b0cc629f2021c16502c60364187836900f6346c037402582ca0f0c069401f8db605740b18043002e000401283c3038a05d405c84b1003e065a012c6db02ba058c021802503920da409d81410695009600b818d000203b40128b0f1eee12c471d85c701cd010e0ae81d3039a05e408480b28027004c004818d0db602bc0f98009031a1b6c0578013002e006402180451dbe012428c8a3305f22a42024c6db008a063405785190df21b7c54940458c6618dc36d818d015e011454d8a9d0dc62a0a022c18d0002047433a8095029e0d04286811a80871b6c33640138db6483436d8009031a030c009815b1ea20eec07e8043018e174c07980a50bde0392021c0090db6030c009815b1ea20eec07e80010216174c00b8e3b01e618140c68693003202942cc85c110161d647d78cf880271b6c0c681070f71002606186db009a004c0858049009e00247a881030d6619543dc400980921b6c0278043008a04bc004808503e6047c02a85191dbe011c17c86f91465015602a81f280131b6c02f80c7012e02cc63680f90011015625486db1da63b7c0428a9b0db620747c68a9d22e21b8c99a8bb48087042c36d80428093042c36d854b015e010e02a80fa8027013436d80130086152c136808500922a2202acf510961012636d8183081e366a021c24f0db60214021823a80270134061810f0026012411d8085082a0842024c085008e105411d40478db62a4436f804f1525004e00086db079e0f2c02381af1d5a03b40848341161e046400981da808f1b6c08780b507960f3c023812f0dfa1ee42e98049020603b47a7805506da130c01140b587960f3c09780d50cfe040435780bf0d9e197c32e834b004603b41b684c2808f1b6c027805f0166031c0978047022602d48714113807e04a401140f98f5e31b429085ef01cd011e36d8097007e011c3d7800918d9025e01f80968013017c09a80c709520022023c05f016600fc00086db079e0f2c08980f90a42011c07280e681f31b6c3d585d301f1044e32a81af14f9043e08786db0a96000437e80fb0caa06bc40e8ead079e0eec1a180ed0212061425d84d0821f1b6c0574107a40a1c9405c40ff8a9603ee07d8a9315221b8454440fb81f62b5437d8ac081f71b8c3778abe809b030c36d810702ba0384033806502c60f141b5836901fe03ec026805700fe0212026c04d1899042e158800481f71b6c061810701c20f14033836b01fe280407d91d91e6503fe027806706d2)) (q (ReplayFast.packedGroup 5 0x2c0038035011e000c07580011c8e395c8008d7b007e0072000c007004a00cc00c8035011e04b429c814924b603243ba801b004a001c088808f000606b401784ed002a00c432c80008033001c012808f000606b409680eb003200a4011803b82921354064802e806b009453b8dae806705bc0064027801204d2006c0090165002e00380c68013017c003c00d1a0e02140138e43001e002439c8dd7001a00d400b85b51f5e0a5c6d787570ea61d546298d5d022a1e5c39e88b311d613142b0807d1e320904003800b008e0bbc01d400b829a130c0054027801e021402c80090b6a009c0028d07190a3eba006c0330013396c0068008800300044ab4015802a096a023c015033101160008132808700540de4031802a2a3a017c015150d00a60008e3480470004717401b802a06fa00cc0011c4d002600c801b000200240118e3714ee3682011c009000211b400b8db50c420cea00dc00900020064236801b1a1a33e401a8fe51a0a1cdc8c9401b80120004054801b1c6e373400184688037002401a80a902e23f9400d8ddd0006375200dc01500b24a543a488eb0e961e5c08a8085048e0a3448a81a7057e181405c84b102de14e40df40199c8601ac04380090032005c042801b1a1a05c4054838f01c2008a00dc0290032005c310801b199605c405488f9026a01dc1c780c1070a08ac5d9401b803600a604280992669006e00a80851a6a1d2c3cb82fb04ee46d468340198012000400c8cf91c6e389c0b880a914ee04340538dcd1b420afc69a8d21019d00360008e5b001a38c400d8027802e36ba00dc015002e00c404d8115010a01c492d87450eea1e4c94a8d35000e090499a8e4304fa408462988310eae132426385610e7a04dc2ab827100160bbc0cc400d8012000472d800d14ee006a006c00108da02140138da104764974420800c804f0214018819d1d51008e00a80c1266a288a010c027018a413c100401f807e03c40934015802a007c042840d1c31007e0128001003e008404280c1266a008c310844d026628b2011c01f00420304042801503521024021802f0046012402340238012007c01080c1071e008c12880448047008400f80c1010a47640118021010a007c99a80c1002a104c1c780250b6a1aac0968a330e1a193c5848a350e7e19e441f802880930cb41e4854d035606cc12a808b04a5011e02380848087021417982f7145d00be51b80848047016c0118a368043017c0598135007e031c00f8025002a06a4010804902c200bc044804b01b500be02f80b3026a031c017817700860332010c0c7065a00840268057005e0332026c05f016604d4063814b0097) (ReplayFast.packedGroup 3 0x270026000c00580070002010406580d702a90006000814d0006004c00480070022009c006803f0c96032c00f80b100ae44cc0104001801e0004002912b0ea61d543e388eb002a1e2c72d4015801a00440198dd51b1214f402140138322000a006c24f0007003c0008005000600540228d5c8007003c00180050016001c000800d0072005400b8f3301461d5c39e804101d639740168013006d0056000805a80273a8401240059a0e000e002800180120094003812d000629dc047803d035a00040758d0519fe00ec6854001800e0094000808f000606b4096802b002600ec0684001804a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28191 : (runProg 6 (evenMask 217) (s28191,get4 s28191 0) p28191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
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
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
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
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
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
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h46 h52 h72 h74 h85 h102 h103 h104 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6657 u46 46) u52 52) u110 110) u116 116)
  have u89 := (R (R (R (R Z6658 u46 46) u52 52) u110 110) u116 116)
  have u59 := (R (R (R (R Z6659 u46 46) u52 52) u110 110) u116 116)
  have u123 := (R (R (R (R Z6660 u46 46) u52 52) u110 110) u116 116)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s28191 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3792,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z911,(R (R Z4766 u8 8) u72 72),Z911,Z911⟩,⟨(R u91 Z1596 91),Z5485,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2856 u103 103),(R (R Z7676 u46 46) u110 110),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z176,(R (R Z4026 u8 8) u72 72),Z176,Z176⟩,⟨(R u21 Z1100 21),(R (R Z4848 u8 8) u72 72),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u104 Z1845 104),Z6778,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z546 91),Z4258,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1227 u8 8),Z5008,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u37 Z2291 37),(R (R Z7005 u52 52) u116 116),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3283⟩,⟨⟨Z751,Z4614,Z751,Z751⟩,⟨Z1477,Z5190,Z1477,Z1477⟩,⟨Z2592,Z7389,Z2592,Z2592⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3837,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z934,(R (R Z4787 u8 8) u72 72),Z934,Z934⟩,⟨Z1632,Z5636,Z1632,Z1632⟩,⟨(R u104 Z2899 104),(R (R Z7727 u52 52) u116 116),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4084 u36 36),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1133,(R (R Z4869 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u37 Z1971 37),Z6855,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R Z3184 u46 46)⟩,⟨⟨(R u74 Z603 74),Z4354,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1307,Z5086,Z1307,Z1307⟩,⟨Z2412,Z7070,Z2412,Z2412⟩,Z3306⟩,⟨⟨Z773,Z4672,Z773,Z773⟩,⟨Z1511,Z5312,Z1511,Z1511⟩,⟨(R u37 Z2714 37),(R (R Z7447 u46 46) u110 110),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z989,(R (R Z4804 u8 8) u72 72),Z989,Z989⟩,⟨Z1652,Z5748,Z1652,Z1652⟩,⟨Z2946,(R (R Z7782 u46 46) u110 110),Z2946,Z2946⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4144,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u21 Z1151 21),(R (R Z4888 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u121 Z2109 121),(R (R Z6928 u52 52) u116 116),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R Z3234 u59 59)⟩,⟨⟨Z660,Z4478,Z660,Z660⟩,⟨(R u91 Z1380 91),Z5127,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2459 u40 40) u46 46),(R (R Z7158 u46 46) u110 110),(R (R Z2459 u40 40) u46 46),(R (R Z2459 u40 40) u46 46)⟩,Z3341⟩,⟨⟨(R Z803 u8 8),Z4728,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1539,Z5372,Z1539,Z1539⟩,⟨(R Z2777 u38 38),(R (R Z7506 u46 46) u110 110),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3994 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1036,(R (R Z4826 u8 8) u72 72),Z1036,Z1036⟩,⟨Z1752,Z5852,Z1752,Z1752⟩,⟨(R u121 Z2979 121),(R (R Z7840 u46 46) u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 Z499 74),Z4194,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R Z1197 u85 85),Z4920,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z2221 u108 108) u123 123),Z6972,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,Z3267⟩,⟨⟨(R u74 Z703 74),Z4548,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1422 91),Z5162,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2541,Z7338,Z2541,Z2541⟩,Z3386⟩,⟨⟨(R Z829 u72 72),(R (R Z4749 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1558 27),Z5451,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2806,Z7558,Z2806,Z2806⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3816,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z918,(R (R Z4770 u8 8) u72 72),Z918,Z918⟩,⟨Z1606,Z5492,Z1606,Z1606⟩,⟨Z2863,(R (R Z7682 u52 52) u116 116),Z2863,Z2863⟩⟩,⟨⟨(R Z188 u72 72),(R (R Z4036 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u21 Z1104 21),(R (R Z4852 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z6800 u46 46) u110 110),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u91 Z555 91),Z4292,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1232,Z5026,Z1232,Z1232⟩,⟨(R u101 Z2320 101),(R (R Z7024 u46 46) u110 110),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3294⟩,⟨⟨Z757,Z4636,Z757,Z757⟩,⟨(R Z1496 u89 89),(R Z5212 u36 36),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R (R Z2618 u52 52) u59 59),(R (R Z7405 u46 46) u110 110),(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z945 27),(R (R Z4791 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1640,Z5661,Z1640,Z1640⟩,⟨(R Z2907 u116 116),Z7736,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4094,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1137,(R (R Z4874 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u104 Z2054 104),(R (R Z6872 u46 46) u110 110),(R u104 Z2054 104),(R u104 Z2054 104)⟩,Z3197⟩,⟨⟨Z618,Z4366,Z618,Z618⟩,⟨(R (R Z1331 u10 10) u25 25),Z5093,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨Z2421,Z7083,Z2421,Z2421⟩,Z3310⟩,⟨⟨Z777,Z4688,Z777,Z777⟩,⟨Z1518,Z5324,Z1518,Z1518⟩,⟨(R u101 Z2729 101),(R (R Z7457 u52 52) u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1006,(R (R Z4809 u8 8) u72 72),Z1006,Z1006⟩,⟨Z1656,(R Z5767 u36 36),Z1656,Z1656⟩,⟨(R u57 Z2950 57),(R (R Z7786 u46 46) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4156,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u21 Z1164 21),(R (R Z4896 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u44 Z2131 44),(R (R Z6940 u46 46) u110 110),(R u44 Z2131 44),(R u44 Z2131 44)⟩,Z3247⟩,⟨⟨Z669,(R Z4514 u36 36),Z669,Z669⟩,⟨(R u91 Z1390 91),Z5132,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u104 Z2481 104),(R (R Z7168 u52 52) u116 116),(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3355⟩,⟨⟨Z809,(R (R Z4734 u8 8) u72 72),Z809,Z809⟩,⟨Z1543,Z5402,Z1543,Z1543⟩,⟨Z2784,Z7519,Z2784,Z2784⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4002 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1040 u116 116),(R (R Z4834 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1762,Z5869,Z1762,Z1762⟩,⟨Z3052,(R (R Z7844 u52 52) u116 116),Z3052,Z3052⟩⟩,⟨⟨(R u74 Z506 74),Z4210,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1202,Z4933,Z1202,Z1202⟩,⟨(R u44 Z2229 44),Z6979,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3271⟩,⟨⟨Z711,(R Z4560 u36 36),Z711,Z711⟩,⟨(R u91 Z1426 91),Z5170,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2563 u52 52),Z7353,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3441⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z4753 u8 8) u72 72),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1565 27),Z5461,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2829,Z7566,Z2829,Z2829⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3824,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z925,(R (R Z4777 u8 8) u72 72),Z925,Z925⟩,⟨Z1622,Z5506,Z1622,Z1622⟩,⟨(R (R Z2882 u40 40) u52 52),(R (R Z7691 u46 46) u110 110),(R (R Z2882 u40 40) u52 52),(R (R Z2882 u40 40) u52 52)⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z4043 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1108,(R (R Z4857 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u101 Z1898 101),(R (R Z6833 u46 46) u110 110),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z3155⟩,⟨⟨Z565,Z4314,Z565,Z565⟩,⟨Z1240,Z5061,Z1240,Z1240⟩,⟨Z2388,Z7028,Z2388,Z2388⟩,Z3298⟩,⟨⟨Z761,Z4646,Z761,Z761⟩,⟨Z1501,Z5218,Z1501,Z1501⟩,⟨(R (R Z2642 u116 116) u123 123),(R (R Z7428 u46 46) u110 110),(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3864,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z970 91),(R (R Z4796 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1644,(R Z5714 u36 36),Z1644,Z1644⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R (R (R Z7755 u46 46) u52 52) u110 110) u116 116),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4112,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1141,(R (R Z4879 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),Z6877,(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104)⟩,Z3206⟩,⟨⟨(R Z642 u5 5),(R Z4432 u36 36),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u74 Z1350 74),Z5099,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2430 u103 103),Z7107,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3314⟩,⟨⟨Z787,Z4710,Z787,Z787⟩,⟨Z1529,Z5354,Z1529,Z1529⟩,⟨(R u101 Z2740 101),(R (R Z7476 u46 46) u110 110),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3591⟩⟩,⟨⟨⟨Z88,(R (R Z3978 u8 8) u72 72),Z88,Z88⟩,⟨(R Z1015 u52 52),(R (R Z4813 u8 8) u72 72),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5799,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u57 Z2954 57),Z7796,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u74 Z486 74),Z4164,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1181,(R (R Z4901 u8 8) u72 72),Z1181,Z1181⟩,⟨(R (R Z2164 u108 108) u110 110),Z6947,(R (R Z2164 u108 108) u110 110),(R (R Z2164 u108 108) u110 110)⟩,(R Z3258 u123 123)⟩,⟨⟨Z674,Z4526,Z674,Z674⟩,⟨(R u27 Z1396 27),Z5137,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u57 Z2497 57),(R (R Z7303 u52 52) u116 116),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3373⟩,⟨⟨Z816,(R (R Z4740 u8 8) u72 72),Z816,Z816⟩,⟨Z1547,Z5428,Z1547,Z1547⟩,⟨Z2792,(R (R Z7533 u46 46) u110 110),Z2792,Z2792⟩,Z3645⟩⟩,⟨⟨⟨Z139,(R (R (R Z4010 u8 8) u36 36) u72 72),Z139,Z139⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4838 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R Z1788 u36 36),(R (R Z6727 u52 52) u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z3101 u108 108) u123 123),(R (R Z7850 u52 52) u116 116),(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩,⟨⟨(R u74 Z510 74),Z4226,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1210,Z4958,Z1210,Z1210⟩,⟨(R u44 Z2236 44),(R (R Z6986 u46 46) u110 110),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3275⟩,⟨⟨Z726,(R Z4580 u36 36),Z726,Z726⟩,⟨(R u91 Z1430 91),Z5177,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2584,(R (R Z7366 u52 52) u116 116),Z2584,Z2584⟩,Z3458⟩,⟨⟨Z883,(R (R (R Z4758 u8 8) u36 36) u72 72),Z883,Z883⟩,⟨(R u27 Z1572 27),(R Z5472 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2837,Z7640,Z2837,Z2837⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z930,(R (R Z4783 u8 8) u72 72),Z930,Z930⟩,⟨Z1628,Z5594,Z1628,Z1628⟩,⟨Z2889,(R (R (R (R Z7719 u46 46) u52 52) u110 110) u116 116),Z2889,Z2889⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4050,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1112,(R (R (R Z4865 u8 8) u36 36) u72 72),Z1112,Z1112⟩,⟨(R u101 Z1903 101),Z6846,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R Z3179 u46 46)⟩,⟨⟨(R u74 Z592 74),Z4326,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R Z1250 u72 72),Z5072,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2404,(R (R Z7033 u52 52) u116 116),Z2404,Z2404⟩,Z3302⟩,⟨⟨Z768,Z4664,Z768,Z768⟩,⟨Z1507,(R Z5258 u36 36),Z1507,Z1507⟩,⟨Z2700,Z7432,Z2700,Z2700⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z979 91),(R (R Z4800 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1648,Z5736,Z1648,Z1648⟩,⟨(R u121 Z2939 121),(R (R Z7759 u52 52) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z343,Z4128,Z343,Z343⟩,⟨(R Z1145 u85 85),(R (R Z4883 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u121 Z2096 121),Z6889,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R Z3210 u110 110)⟩,⟨⟨Z648,Z4460,Z648,Z648⟩,⟨(R Z1355 u89 89),Z5113,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2435,(R (R Z7122 u46 46) u110 110),Z2435,Z2435⟩,Z3322⟩,⟨⟨(R Z798 u8 8),Z4720,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1534,Z5365,Z1534,Z1534⟩,⟨Z2766,(R (R Z7483 u52 52) u116 116),Z2766,Z2766⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3986 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1026,(R (R Z4817 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5848,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2975 121),(R (R Z7836 u46 46) u110 110),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z495 74),Z4178,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1193,Z4910,Z1193,Z1193⟩,⟨Z2211,(R (R Z6955 u52 52) u116 116),Z2211,Z2211⟩,(R Z3263 u123 123)⟩,⟨⟨(R u74 Z698 74),Z4540,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u27 Z1401 27),(R Z5151 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u121 Z2525 121),(R (R Z7316 u52 52) u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3380⟩,⟨⟨(R Z825 u72 72),(R (R Z4744 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1551,Z5441,Z1551,Z1551⟩,⟨(R Z2802 u102 102),(R (R Z7554 u46 46) u110 110),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4018 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u21 Z1096 21),(R (R Z4843 u8 8) u72 72),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z1812 u103 103),Z6769,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u27 Z522 27),Z4246,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1219,Z4963,Z1219,Z1219⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z6995 u46 46) u110 110),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,Z3279⟩,⟨⟨Z732,Z4594,Z732,Z732⟩,⟨(R u21 Z1461 21),Z5183,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R Z2588 u116 116),(R (R Z7385 u46 46) u110 110),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3491⟩,⟨⟨Z901,(R (R Z4762 u8 8) u72 72),Z901,Z901⟩,⟨(R u91 Z1586 91),Z5479,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2847,(R (R Z7656 u52 52) u116 116),Z2847,Z2847⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3810,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z913,(R (R Z4767 u8 8) u72 72),Z913,Z913⟩,⟨(R u91 Z1597 91),Z5486,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2857 u103 103),(R (R Z7677 u46 46) u110 110),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z182,(R (R Z4028 u8 8) u72 72),Z182,Z182⟩,⟨(R u21 Z1101 21),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1848,(R (R Z6787 u46 46) u110 110),Z1848,Z1848⟩,(R u121 Z3137 121)⟩,⟨⟨(R u91 Z548 91),Z4264,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1228,Z5011,Z1228,Z1228⟩,⟨(R u101 Z2313 101),Z7008,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3284⟩,⟨⟨Z752,Z4616,Z752,Z752⟩,⟨Z1483,Z5192,Z1483,Z1483⟩,⟨(R Z2593 u116 116),(R (R Z7393 u52 52) u116 116),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3839,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z935,(R (R Z4788 u8 8) u72 72),Z935,Z935⟩,⟨Z1634,Z5639,Z1634,Z1634⟩,⟨Z2900,(R (R Z7728 u52 52) u116 116),Z2900,Z2900⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4088,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1134,(R (R Z4870 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u37 Z1972 37),(R (R Z6869 u46 46) u110 110),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z3186⟩,⟨⟨(R u74 Z605 74),Z4356,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R (R Z1328 u10 10) u25 25),Z5088,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨Z2414,(R (R Z7076 u46 46) u110 110),Z2414,Z2414⟩,Z3307⟩,⟨⟨Z774,Z4676,Z774,Z774⟩,⟨Z1513,Z5315,Z1513,Z1513⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7449 u52 52) u116 116),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z992,(R (R Z4805 u8 8) u72 72),Z992,Z992⟩,⟨Z1653,Z5749,Z1653,Z1653⟩,⟨(R u57 Z2947 57),(R (R (R (R Z7783 u46 46) u52 52) u110 110) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z352 u103 103),Z4146,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u21 Z1152 21),(R (R Z4890 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2112,Z6931,Z2112,Z2112⟩,Z3239⟩,⟨⟨Z665,Z4500,Z665,Z665⟩,⟨(R u91 Z1381 91),(R Z5128 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u104 Z2469 104),(R (R (R (R Z7159 u46 46) u52 52) u110 110) u116 116),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3351⟩,⟨⟨Z804,Z4730,Z804,Z804⟩,⟨Z1540,Z5394,Z1540,Z1540⟩,⟨(R Z2778 u38 38),Z7509,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3996 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1037 u116 116),(R (R Z4827 u8 8) u72 72),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1753,Z5854,Z1753,Z1753⟩,⟨(R u121 Z2980 121),(R (R Z7841 u46 46) u110 110),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z501 74),Z4198,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1198 u85 85),Z4925,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u44 Z2224 44),(R (R Z6976 u46 46) u110 110),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3268⟩,⟨⟨Z705,Z4550,Z705,Z705⟩,⟨(R u91 Z1423 91),Z5163,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2547,(R (R Z7339 u52 52) u116 116),Z2547,Z2547⟩,Z3388⟩,⟨⟨Z830,(R (R Z4750 u8 8) u72 72),Z830,Z830⟩,⟨(R u27 Z1559 27),Z5452,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2811,(R (R Z7561 u52 52) u116 116),Z2811,Z2811⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3817,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z920,(R (R Z4773 u8 8) u72 72),Z920,Z920⟩,⟨Z1618,Z5493,Z1618,Z1618⟩,⟨Z2868,(R (R Z7683 u52 52) u116 116),Z2868,Z2868⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4038 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u21 Z1105 21),(R (R Z4854 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1879 37),(R (R Z6802 u52 52) u116 116),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z557 91),Z4298,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1234,Z5029,Z1234,Z1234⟩,⟨(R u101 Z2322 101),(R (R Z7025 u46 46) u110 110),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3295⟩,⟨⟨Z758,Z4638,Z758,Z758⟩,⟨(R (R Z1498 u85 85) u89 89),Z5213,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2632,(R (R Z7407 u52 52) u116 116),Z2632,Z2632⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3860,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z954 27),(R (R Z4792 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1641,Z5677,Z1641,Z1641⟩,⟨(R u57 Z2915 57),Z7738,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4096,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1138,(R (R Z4875 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u104 (R (R Z2058 u102 102) u103 103) 104),(R (R Z6873 u46 46) u110 110),(R u104 (R (R Z2058 u102 102) u103 103) 104),(R u104 (R (R Z2058 u102 102) u103 103) 104)⟩,Z3199⟩,⟨⟨Z621,Z4406,Z621,Z621⟩,⟨Z1344,Z5095,Z1344,Z1344⟩,⟨Z2424,Z7084,Z2424,Z2424⟩,Z3311⟩,⟨⟨Z780,Z4692,Z780,Z780⟩,⟨Z1519,Z5325,Z1519,Z1519⟩,⟨(R u101 Z2732 101),Z7460,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3577⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3886,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1011 u52 52),(R (R Z4810 u8 8) u72 72),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1657,(R Z5786 u36 36),Z1657,Z1657⟩,⟨(R u57 Z2951 57),(R (R Z7791 u52 52) u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4158,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1167,(R (R Z4898 u8 8) u72 72),Z1167,Z1167⟩,⟨(R (R Z2142 u10 10) u46 46),(R (R Z6942 u52 52) u116 116),(R (R Z2142 u10 10) u46 46),(R (R Z2142 u10 10) u46 46)⟩,Z3251⟩,⟨⟨Z670,(R Z4516 u36 36),Z670,Z670⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5134,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R (R Z2484 u108 108) u110 110),(R (R Z7169 u52 52) u116 116),(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,Z3357⟩,⟨⟨Z810,(R (R Z4735 u8 8) u72 72),Z810,Z810⟩,⟨Z1544,Z5412,Z1544,Z1544⟩,⟨Z2786,Z7522,Z2786,Z2786⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4004 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1041 u116 116),(R (R Z4835 u8 8) u72 72),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1763 u102 102),Z5870,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z3074 u52 52) u59 59),(R (R Z7845 u52 52) u116 116),(R (R Z3074 u52 52) u59 59),(R (R Z3074 u52 52) u59 59)⟩⟩,⟨⟨(R u74 Z507 74),(R Z4214 u36 36),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1205,Z4936,Z1205,Z1205⟩,⟨(R u44 Z2230 44),Z6980,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3272⟩,⟨⟨(R u74 Z714 74),(R Z4568 u36 36),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1427 91),Z5171,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2573,(R (R Z7356 u46 46) u110 110),Z2573,Z2573⟩,Z3443⟩,⟨⟨(R u65 Z859 65),(R (R Z4754 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1566 27),Z5462,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2830,(R (R Z7637 u46 46) u110 110),Z2830,Z2830⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,(R (R Z4780 u8 8) u72 72),Z926,Z926⟩,⟨Z1623,Z5507,Z1623,Z1623⟩,⟨(R (R Z2884 u40 40) u52 52),(R (R Z7693 u52 52) u116 116),(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z4044 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1109,(R (R Z4858 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u101 Z1899 101),(R (R Z6842 u46 46) u110 110),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z3158⟩,⟨⟨(R u44 Z574 44),Z4320,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1242,Z5065,Z1242,Z1242⟩,⟨Z2389,Z7030,Z2389,Z2389⟩,Z3299⟩,⟨⟨Z764,Z4652,Z764,Z764⟩,⟨Z1502,Z5219,Z1502,Z1502⟩,⟨(R (R Z2644 u116 116) u123 123),Z7429,(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z971 91),(R (R Z4797 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1645,(R Z5715 u36 36),Z1645,Z1645⟩,⟨(R u121 Z2931 121),(R (R Z7756 u46 46) u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4114,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1142 u85 85),(R (R Z4880 u8 8) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),(R (R Z6878 u52 52) u116 116),(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,(R Z3207 u110 110)⟩,⟨⟨(R Z643 u5 5),Z4444,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1351,Z5100,Z1351,Z1351⟩,⟨(R Z2432 u103 103),(R (R Z7112 u46 46) u110 110),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3315⟩,⟨⟨Z789,Z4712,Z789,Z789⟩,⟨Z1530,Z5359,Z1530,Z1530⟩,⟨(R Z2748 u85 85),(R (R Z7477 u46 46) u110 110),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3980 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1016,(R (R Z4814 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5820,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u57 Z2955 57),(R (R (R (R Z7833 u46 46) u52 52) u110 110) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 Z488 74),Z4168,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1182,(R (R Z4902 u8 8) u72 72),Z1182,Z1182⟩,⟨Z2170,Z6948,Z2170,Z2170⟩,(R Z3259 u123 123)⟩,⟨⟨Z679,Z4528,Z679,Z679⟩,⟨(R u27 Z1398 27),Z5145,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u121 Z2516 121),Z7306,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3375⟩,⟨⟨Z819,(R (R (R Z4741 u8 8) u36 36) u72 72),Z819,Z819⟩,⟨Z1548,Z5431,Z1548,Z1548⟩,⟨Z2794,(R (R Z7535 u52 52) u116 116),Z2794,Z2794⟩,Z3647⟩⟩,⟨⟨⟨Z141,(R (R (R Z4012 u8 8) u36 36) u72 72),Z141,Z141⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1799,Z6730,Z1799,Z1799⟩,⟨(R (R (R Z3102 u108 108) u116 116) u123 123),(R (R Z7851 u52 52) u116 116),(R (R (R Z3102 u108 108) u116 116) u123 123),(R (R (R Z3102 u108 108) u116 116) u123 123)⟩⟩,⟨⟨(R u74 Z511 74),Z4238,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1212,Z4959,Z1212,Z1212⟩,⟨(R u44 Z2239 44),(R (R Z6988 u52 52) u116 116),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3276⟩,⟨⟨Z728,(R Z4584 u36 36),Z728,Z728⟩,⟨Z1446,Z5180,Z1446,Z1446⟩,⟨Z2585,Z7367,Z2585,Z2585⟩,Z3469⟩,⟨⟨Z894,(R (R Z4759 u8 8) u72 72),Z894,Z894⟩,⟨(R u91 Z1580 91),Z5473,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2839,(R (R Z7646 u46 46) u110 110),Z2839,Z2839⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z931,(R (R Z4784 u8 8) u72 72),Z931,Z931⟩,⟨Z1629,Z5596,Z1629,Z1629⟩,⟨(R u104 Z2893 104),(R (R Z7720 u46 46) u110 110),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z247,Z4054,Z247,Z247⟩,⟨Z1114,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1114,Z1114⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z6847,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,Z3180⟩,⟨⟨(R u74 Z593 74),Z4328,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1251 u72 72),Z5073,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2406,Z7056,Z2406,Z2406⟩,Z3303⟩,⟨⟨Z770,Z4666,Z770,Z770⟩,⟨Z1508,Z5282,Z1508,Z1508⟩,⟨(R u37 Z2703 37),(R (R Z7438 u46 46) u110 110),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z980 91),(R (R Z4801 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1649,Z5737,Z1649,Z1649⟩,⟨(R u121 Z2940 121),(R (R Z7763 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z347 u72 72),Z4130,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1146 u85 85),(R (R Z4885 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u121 Z2100 121),(R (R Z6897 u52 52) u116 116),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3211⟩,⟨⟨Z654,Z4468,Z654,Z654⟩,⟨(R u27 Z1371 27),Z5115,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u44 Z2441 44),(R (R Z7131 u46 46) u110 110),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3325⟩,⟨⟨(R Z799 u8 8),Z4722,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1535,Z5366,Z1535,Z1535⟩,⟨Z2768,(R (R Z7484 u52 52) u116 116),Z2768,Z2768⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3988 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1027,(R (R Z4819 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1712,Z5849,Z1712,Z1712⟩,⟨(R u121 Z2976 121),(R (R (R (R Z7837 u46 46) u52 52) u110 110) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z496 74),Z4180,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1194,Z4916,Z1194,Z1194⟩,⟨(R (R Z2217 u108 108) u123 123),Z6956,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,Z3264⟩,⟨⟨Z699,Z4542,Z699,Z699⟩,⟨(R u27 Z1402 27),(R Z5155 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u121 Z2529 121),Z7317,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3382⟩,⟨⟨Z826,(R (R Z4746 u8 8) u72 72),Z826,Z826⟩,⟨Z1552,Z5443,Z1552,Z1552⟩,⟨(R Z2803 u102 102),(R (R Z7555 u46 46) u110 110),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3666⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4020 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u21 Z1097 21),(R (R Z4845 u8 8) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R Z1813 u103 103),(R (R Z6773 u46 46) u110 110),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u27 Z531 27),Z4250,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1222 u8 8),Z4964,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2276,(R (R Z6997 u52 52) u116 116),Z2276,Z2276⟩,Z3280⟩,⟨⟨Z733,Z4596,Z733,Z733⟩,⟨(R u21 Z1467 21),Z5185,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R Z2589 u116 116),(R (R Z7386 u46 46) u110 110),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3495⟩,⟨⟨Z906,(R (R Z4763 u8 8) u72 72),Z906,Z906⟩,⟨(R u91 Z1590 91),Z5480,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2850,(R (R Z7673 u46 46) u110 110),Z2850,Z2850⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3811,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z914,(R (R Z4768 u8 8) u72 72),Z914,Z914⟩,⟨(R u91 Z1598 91),Z5487,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2859,(R (R Z7678 u52 52) u116 116),Z2859,Z2859⟩⟩,⟨⟨Z183,(R (R Z4032 u8 8) u72 72),Z183,Z183⟩,⟨(R u21 Z1102 21),(R (R Z4850 u8 8) u72 72),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u104 Z1851 104),(R (R Z6789 u52 52) u116 116),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u91 Z550 91),(R Z4276 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1229,Z5021,Z1229,Z1229⟩,⟨(R u101 Z2316 101),(R (R Z7022 u46 46) u110 110),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3292⟩,⟨⟨Z753,Z4622,Z753,Z753⟩,⟨(R (R Z1494 u85 85) u89 89),Z5193,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2594,(R (R Z7394 u52 52) u116 116),Z2594,Z2594⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z936,(R (R (R Z4789 u8 8) u36 36) u72 72),Z936,Z936⟩,⟨Z1635,Z5647,Z1635,Z1635⟩,⟨(R u104 Z2901 104),(R (R Z7729 u52 52) u116 116),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R Z294 u72 72),Z4090,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1135,(R (R Z4872 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u37 Z1973 37),(R (R (R (R Z6870 u46 46) u52 52) u110 110) u116 116),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z3193⟩,⟨⟨Z608,Z4362,Z608,Z608⟩,⟨(R Z1329 u25 25),Z5090,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2415,(R (R Z7078 u52 52) u116 116),Z2415,Z2415⟩,Z3308⟩,⟨⟨Z775,Z4680,Z775,Z775⟩,⟨Z1515,Z5318,Z1515,Z1515⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7452,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3572⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3882,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z995,(R (R Z4806 u8 8) u72 72),Z995,Z995⟩,⟨Z1654,Z5750,Z1654,Z1654⟩,⟨(R u57 Z2948 57),(R (R Z7784 u46 46) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4150 u36 36),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1158,(R (R Z4891 u8 8) u72 72),Z1158,Z1158⟩,⟨Z2117,Z6932,Z2117,Z2117⟩,Z3245⟩,⟨⟨Z666,Z4502,Z666,Z666⟩,⟨(R u91 Z1387 91),Z5129,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u104 Z2470 104),(R (R Z7162 u46 46) u110 110),(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3352⟩,⟨⟨Z806,Z4732,Z806,Z806⟩,⟨Z1541,Z5400,Z1541,Z1541⟩,⟨Z2780,Z7512,Z2780,Z2780⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3998 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1038 u116 116),(R (R Z4832 u8 8) u72 72),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R Z1760 u102 102),Z5857,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2981 121),(R (R Z7842 u46 46) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u74 Z502 74),Z4202,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R Z1200 u85 85),Z4926,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 Z2226 44),Z6977,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3269⟩,⟨⟨(R u74 Z708 74),Z4552,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u91 Z1424 91),Z5165,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2558,Z7340,Z2558,Z2558⟩,Z3390⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4751 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1560 27),Z5453,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2813,(R (R Z7562 u52 52) u116 116),Z2813,Z2813⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3820,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z922,(R (R Z4775 u8 8) u72 72),Z922,Z922⟩,⟨Z1620,Z5500,Z1620,Z1620⟩,⟨Z2874,(R (R Z7684 u52 52) u116 116),Z2874,Z2874⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z4040 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1106,(R (R Z4855 u8 8) u72 72),Z1106,Z1106⟩,⟨(R u37 Z1885 37),(R (R Z6823 u46 46) u110 110),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u91 Z558 91),Z4300,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1236,Z5033,Z1236,Z1236⟩,⟨(R Z2325 u110 110),(R (R Z7026 u46 46) u110 110),(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3296⟩,⟨⟨Z759,Z4640,Z759,Z759⟩,⟨(R (R Z1499 u85 85) u89 89),Z5214,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2639,Z7408,Z2639,Z2639⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z964 91),(R (R Z4793 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1642,Z5699,Z1642,Z1642⟩,⟨(R u57 Z2916 57),Z7740,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z300,Z4108,Z300,Z300⟩,⟨Z1139,(R (R Z4876 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R (R Z6874 u52 52) u116 116),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104)⟩,Z3202⟩,⟨⟨(R Z639 u5 5),Z4408,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u74 Z1345 74),Z5096,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2427,(R (R Z7089 u46 46) u110 110),Z2427,Z2427⟩,Z3312⟩,⟨⟨Z783,Z4696,Z783,Z783⟩,⟨Z1520,Z5326,Z1520,Z1520⟩,⟨(R u101 Z2734 101),(R (R Z7474 u46 46) u110 110),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3579⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z3974 u8 8) u72 72),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1013 u52 52),(R (R Z4811 u8 8) u72 72),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1658,Z5789,Z1658,Z1658⟩,⟨(R u57 Z2952 57),(R (R Z7792 u52 52) u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4160,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1173,(R (R Z4899 u8 8) u72 72),Z1173,Z1173⟩,⟨(R u74 Z2152 74),Z6943,(R u74 Z2152 74),(R u74 Z2152 74)⟩,Z3252⟩,⟨⟨Z671,Z4518,Z671,Z671⟩,⟨Z1394,Z5135,Z1394,Z1394⟩,⟨Z2488,Z7295,Z2488,Z2488⟩,Z3359⟩,⟨⟨Z813,(R (R Z4737 u8 8) u72 72),Z813,Z813⟩,⟨Z1545,Z5415,Z1545,Z1545⟩,⟨Z2788,(R (R Z7525 u46 46) u110 110),Z2788,Z2788⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4006 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1044 21),(R (R Z4836 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1765,Z5871,Z1765,Z1765⟩,⟨(R (R (R Z3099 u108 108) u116 116) u123 123),Z7848,(R (R (R Z3099 u108 108) u116 116) u123 123),(R (R (R Z3099 u108 108) u116 116) u123 123)⟩⟩,⟨⟨(R u74 Z508 74),Z4218,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1206,Z4943,Z1206,Z1206⟩,⟨(R u44 Z2233 44),Z6982,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3273⟩,⟨⟨(R Z721 u110 110),(R Z4572 u36 36),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u91 Z1428 91),Z5175,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2574,(R (R Z7358 u52 52) u116 116),Z2574,Z2574⟩,Z3446⟩,⟨⟨(R u65 Z866 65),(R (R Z4756 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1570 27),Z5463,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2834,Z7638,Z2834,Z2834⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z927,(R (R Z4781 u8 8) u72 72),Z927,Z927⟩,⟨Z1626,Z5508,Z1626,Z1626⟩,⟨Z2887,(R (R Z7699 u46 46) u110 110),Z2887,Z2887⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4046 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1110,(R (R (R Z4860 u8 8) u36 36) u72 72),Z1110,Z1110⟩,⟨(R u101 Z1901 101),(R (R Z6844 u52 52) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z3160⟩,⟨⟨(R u44 Z583 44),Z4322,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1245,Z5066,Z1245,Z1245⟩,⟨Z2392,(R (R Z7031 u52 52) u116 116),Z2392,Z2392⟩,Z3300⟩,⟨⟨Z765,Z4660,Z765,Z765⟩,⟨Z1504,Z5221,Z1504,Z1504⟩,⟨(R (R Z2645 u116 116) u123 123),(R (R Z7430 u52 52) u116 116),(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z973 91),(R (R Z4798 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1646,Z5734,Z1646,Z1646⟩,⟨(R u121 Z2932 121),(R (R Z7757 u46 46) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4122,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1143 u85 85),(R (R Z4881 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u57 Z2067 57),(R (R Z6880 u52 52) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R Z3208 u110 110)⟩,⟨⟨Z645,Z4448,Z645,Z645⟩,⟨(R u74 Z1352 74),Z5101,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2433 u103 103),Z7113,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3316⟩,⟨⟨Z793,Z4714,Z793,Z793⟩,⟨Z1531,(R Z5363 u36 36),Z1531,Z1531⟩,⟨Z2753,(R (R Z7478 u46 46) u110 110),Z2753,Z2753⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3982 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1018,(R (R Z4815 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5822,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u121 Z2973 121),(R (R Z7834 u46 46) u110 110),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z491 74),Z4174,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1183,(R (R Z4903 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u44 Z2175 44),Z6949,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R Z3260 u123 123)⟩,⟨⟨Z685,Z4532,Z685,Z685⟩,⟨(R u27 Z1399 27),Z5146,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u121 Z2519 121),Z7308,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3376⟩,⟨⟨Z822,(R (R Z4742 u8 8) u72 72),Z822,Z822⟩,⟨Z1549,Z5432,Z1549,Z1549⟩,⟨Z2797,(R (R Z7552 u46 46) u110 110),Z2797,Z2797⟩,Z3651⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4014 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4840 u8 8) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1801,Z6734,Z1801,Z1801⟩,(R (R (R Z3103 u108 108) u116 116) u123 123)⟩,⟨⟨Z512,Z4240,Z512,Z512⟩,⟨Z1214,Z4960,Z1214,Z1214⟩,⟨(R u44 Z2242 44),Z6989,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3277⟩,⟨⟨Z729,(R Z4588 u36 36),Z729,Z729⟩,⟨Z1447,Z5181,Z1447,Z1447⟩,⟨Z2586,(R (R Z7383 u46 46) u110 110),Z2586,Z2586⟩,Z3470⟩,⟨⟨Z896,(R (R Z4760 u8 8) u72 72),Z896,Z896⟩,⟨(R u91 Z1584 91),Z5474,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2841,(R (R Z7648 u52 52) u116 116),Z2841,Z2841⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3833,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z932,(R (R Z4785 u8 8) u72 72),Z932,Z932⟩,⟨Z1630,Z5601,Z1630,Z1630⟩,⟨Z2894,(R (R Z7721 u46 46) u110 110),Z2894,Z2894⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4062,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1115,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1115,Z1115⟩,⟨(R u37 Z1969 37),(R (R Z6850 u46 46) u110 110),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R Z3181 u46 46)⟩,⟨⟨Z596,Z4336,Z596,Z596⟩,⟨(R Z1252 u72 72),Z5076,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2409,(R (R Z7062 u46 46) u110 110),Z2409,Z2409⟩,Z3304⟩,⟨⟨Z771,Z4668,Z771,Z771⟩,⟨Z1509,Z5305,Z1509,Z1509⟩,⟨(R u37 Z2708 37),(R (R Z7440 u52 52) u116 116),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3876,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z982 91),(R (R Z4802 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1650,Z5744,Z1650,Z1650⟩,⟨(R u121 Z2942 121),(R (R Z7764 u52 52) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4132,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1147,(R (R Z4886 u8 8) u72 72),Z1147,Z1147⟩,⟨(R u121 Z2102 121),Z6920,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3219⟩,⟨⟨Z656,Z4470,Z656,Z656⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5116,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u44 Z2442 44),(R (R Z7133 u52 52) u116 116),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3326⟩,⟨⟨(R Z801 u8 8),Z4724,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1537,Z5370,Z1537,Z1537⟩,⟨Z2771,(R (R Z7485 u52 52) u116 116),Z2771,Z2771⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3990 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1029,(R (R Z4822 u8 8) u72 72),Z1029,Z1029⟩,⟨(R (R Z1734 u36 36) u38 38),Z5850,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u121 Z2977 121),(R (R (R (R Z7838 u46 46) u52 52) u110 110) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z497 74),Z4182,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1195 u85 85),Z4917,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2219 u108 108) u123 123),Z6958,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,Z3265⟩,⟨⟨Z700,Z4544,Z700,Z700⟩,⟨(R u27 Z1403 27),Z5159,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u121 Z2532 121),Z7332,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3384⟩,⟨⟨(R Z827 u72 72),(R (R Z4747 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1553,Z5445,Z1553,Z1553⟩,⟨(R Z2804 u102 102),(R (R Z7556 u46 46) u110 110),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3668⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4022 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u21 Z1098 21),(R (R Z4846 u8 8) u72 72),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R Z1814 u103 103),(R (R Z6775 u52 52) u116 116),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z541 91),Z4254,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1224 u8 8),Z5004,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u37 Z2287 37),Z7000,(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3281⟩,⟨⟨Z737,Z4608,Z737,Z737⟩,⟨(R Z1470 u25 25),Z5188,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R Z2590 u116 116),(R (R Z7387 u46 46) u110 110),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3508⟩,⟨⟨Z908,(R (R Z4764 u8 8) u72 72),Z908,Z908⟩,⟨(R u91 Z1591 91),Z5481,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2853 u103 103),(R (R (R (R Z7674 u46 46) u52 52) u110 110) u116 116),(R Z2853 u103 103),(R Z2853 u103 103)⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3813,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z916,(R (R Z4769 u8 8) u72 72),Z916,Z916⟩,⟨Z1603,Z5491,Z1603,Z1603⟩,⟨Z2861,Z7679,Z2861,Z2861⟩⟩,⟨⟨Z187,(R (R Z4034 u8 8) u72 72),Z187,Z187⟩,⟨(R u21 Z1103 21),(R (R Z4851 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u104 Z1857 104),Z6792,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u91 Z554 91),Z4288,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1231,Z5022,Z1231,Z1231⟩,⟨(R u101 Z2317 101),(R (R (R (R Z7023 u46 46) u52 52) u110 110) u116 116),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3293⟩,⟨⟨Z755,Z4624,Z755,Z755⟩,⟨(R (R Z1495 u85 85) u89 89),Z5199,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R (R Z2616 u52 52) u59 59),Z7399,(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z941 27),(R (R Z4790 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1636,Z5649,Z1636,Z1636⟩,⟨(R u104 Z2905 104),(R (R Z7735 u46 46) u110 110),(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4092,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1136,(R (R Z4873 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u37 Z1974 37),(R (R Z6871 u46 46) u110 110),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3195⟩,⟨⟨(R Z616 u108 108),Z4364,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R Z1330 u10 10) u25 25),(R Z5092 u36 36),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2418,Z7081,Z2418,Z2418⟩,Z3309⟩,⟨⟨Z776,Z4684,Z776,Z776⟩,⟨Z1516,Z5320,Z1516,Z1516⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z7455 u46 46) u110 110),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1001,(R (R Z4807 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1655,Z5751,Z1655,Z1655⟩,⟨(R u57 Z2949 57),(R (R Z7785 u46 46) u110 110),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z4154,(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨(R u21 Z1160 21),(R (R Z4892 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u44 Z2119 44),Z6934,(R u44 Z2119 44),(R u44 Z2119 44)⟩,Z3246⟩,⟨⟨Z668,Z4506,Z668,Z668⟩,⟨(R u91 Z1388 91),Z5131,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2471,(R (R Z7167 u52 52) u116 116),Z2471,Z2471⟩,Z3353⟩,⟨⟨Z807,(R (R Z4733 u8 8) u72 72),Z807,Z807⟩,⟨Z1542,Z5401,Z1542,Z1542⟩,⟨Z2783,(R (R Z7518 u52 52) u116 116),Z2783,Z2783⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4000 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1039 u116 116),(R (R Z4833 u8 8) u72 72),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1761 u102 102),Z5861,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2982 121),(R (R Z7843 u52 52) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 Z504 74),Z4206,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1201,Z4932,Z1201,Z1201⟩,⟨(R u44 Z2227 44),(R (R Z6978 u52 52) u116 116),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3270⟩,⟨⟨(R u74 Z709 74),(R Z4556 u36 36),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1425 91),Z5168,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2560,(R (R Z7347 u46 46) u110 110),Z2560,Z2560⟩,Z3403⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z4752 u8 8) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1564 27),Z5457,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2815,(R (R Z7563 u52 52) u116 116),Z2815,Z2815⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z924,(R (R Z4776 u8 8) u72 72),Z924,Z924⟩,⟨Z1621,Z5505,Z1621,Z1621⟩,⟨(R (R Z2880 u40 40) u52 52),Z7688,(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩⟩,⟨⟨Z191,(R (R Z4042 u8 8) u72 72),Z191,Z191⟩,⟨Z1107,(R (R Z4856 u8 8) u72 72),Z1107,Z1107⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6825 u52 52) u116 116),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z3150 121)⟩,⟨⟨Z560,Z4312,Z560,Z560⟩,⟨Z1238,Z5039,Z1238,Z1238⟩,⟨Z2382,(R (R Z7027 u52 52) u116 116),Z2382,Z2382⟩,Z3297⟩,⟨⟨Z760,Z4644,Z760,Z760⟩,⟨Z1500,Z5215,Z1500,Z1500⟩,⟨(R (R Z2641 u116 116) u123 123),Z7423,(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩,Z3539⟩⟩,⟨⟨⟨Z35,Z3862,Z35,Z35⟩,⟨(R u91 Z967 91),(R (R Z4795 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1643,Z5706,Z1643,Z1643⟩,⟨(R u57 Z2923 57),(R (R Z7754 u46 46) u110 110),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4110,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1140,(R (R Z4878 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),Z6875,(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104)⟩,(R Z3205 u110 110)⟩,⟨⟨(R Z640 u5 5),Z4428,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u74 Z1347 74),Z5098,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2429 u103 103),(R (R Z7091 u52 52) u116 116),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3313⟩,⟨⟨Z784,Z4708,Z784,Z784⟩,⟨Z1527,Z5348,Z1527,Z1527⟩,⟨(R u101 Z2738 101),(R (R (R (R Z7475 u46 46) u52 52) u110 110) u116 116),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3976 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1014 u52 52),(R (R Z4812 u8 8) u72 72),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5793,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u57 Z2953 57),(R (R Z7793 u52 52) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4162,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1180,(R (R Z4900 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u74 Z2163 74),Z6945,(R u74 Z2163 74),(R u74 Z2163 74)⟩,Z3257⟩,⟨⟨Z673,Z4522,Z673,Z673⟩,⟨(R u27 Z1395 27),Z5136,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u57 Z2490 57),(R (R Z7301 u46 46) u110 110),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3372⟩,⟨⟨Z815,(R (R Z4739 u8 8) u72 72),Z815,Z815⟩,⟨Z1546,Z5417,Z1546,Z1546⟩,⟨Z2790,(R (R Z7527 u52 52) u116 116),Z2790,Z2790⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4008 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4837 u8 8) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R Z1787 u36 36),(R (R Z6725 u46 46) u110 110),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z3100 u116 116) u123 123),(R (R Z7849 u52 52) u116 116),(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨(R u74 Z509 74),Z4222,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1208,Z4957,Z1208,Z1208⟩,⟨(R u44 Z2235 44),Z6983,(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3274⟩,⟨⟨Z724,(R Z4576 u36 36),Z724,Z724⟩,⟨(R u91 Z1429 91),Z5176,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2577,(R (R Z7364 u46 46) u110 110),Z2577,Z2577⟩,Z3447⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R Z4757 u8 8) u72 72),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u27 Z1571 27),(R Z5465 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2836,(R (R Z7639 u52 52) u116 116),Z2836,Z2836⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3828,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z929,(R (R Z4782 u8 8) u72 72),Z929,Z929⟩,⟨Z1627,Z5587,Z1627,Z1627⟩,⟨(R u104 Z2888 104),(R (R Z7701 u52 52) u116 116),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4048 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1111,(R (R (R Z4862 u8 8) u36 36) u72 72),Z1111,Z1111⟩,⟨(R u101 Z1902 101),Z6845,(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z3173⟩,⟨⟨(R u44 Z584 44),Z4324,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R Z1248 u72 72),Z5067,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2401,(R (R Z7032 u52 52) u116 116),Z2401,Z2401⟩,Z3301⟩,⟨⟨Z766,Z4662,Z766,Z766⟩,⟨Z1505,Z5233,Z1505,Z1505⟩,⟨(R Z2646 u123 123),Z7431,(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z977 91),(R (R Z4799 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1647,Z5735,Z1647,Z1647⟩,⟨(R u121 Z2933 121),(R (R Z7758 u46 46) u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z326 u5 5),Z4126,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1144 u85 85),(R (R Z4882 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u121 Z2093 121),Z6883,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R Z3209 u110 110)⟩,⟨⟨Z647,Z4456,Z647,Z647⟩,⟨(R u74 Z1353 74),Z5109,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2434 u103 103),(R (R Z7114 u52 52) u116 116),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3321⟩,⟨⟨Z796,Z4716,Z796,Z796⟩,⟨Z1533,Z5364,Z1533,Z1533⟩,⟨Z2764,(R (R Z7479 u52 52) u116 116),Z2764,Z2764⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3984 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1021,(R (R (R Z4816 u8 8) u36 36) u72 72),Z1021,Z1021⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5847,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2974 121),(R (R Z7835 u46 46) u110 110),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z492 74),Z4176,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1184,Z4904,Z1184,Z1184⟩,⟨Z2207,(R (R Z6953 u46 46) u110 110),Z2207,Z2207⟩,(R Z3262 u123 123)⟩,⟨⟨(R (R Z694 u10 10) u46 46),Z4538,(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,⟨(R u27 Z1400 27),Z5147,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u121 Z2523 121),(R (R Z7314 u46 46) u110 110),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3378⟩,⟨⟨(R Z824 u72 72),(R (R Z4743 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1550,Z5436,Z1550,Z1550⟩,⟨(R Z2800 u102 102),(R (R (R (R Z7553 u46 46) u52 52) u110 110) u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4016 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1095,(R (R Z4842 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1811,(R (R Z6744 u52 52) u116 116),Z1811,Z1811⟩,Z3105⟩,⟨⟨(R u27 Z518 27),Z4242,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1216,Z4962,Z1216,Z1216⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6992,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3278⟩,⟨⟨Z731,Z4592,Z731,Z731⟩,⟨(R u21 Z1455 21),Z5182,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2587,(R (R (R (R Z7384 u46 46) u52 52) u110 110) u116 116),Z2587,Z2587⟩,Z3472⟩,⟨⟨Z898,(R (R Z4761 u8 8) u72 72),Z898,Z898⟩,⟨(R u91 Z1585 91),Z5478,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2845,(R (R Z7654 u46 46) u110 110),Z2845,Z2845⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3835,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z933,(R (R Z4786 u8 8) u72 72),Z933,Z933⟩,⟨Z1631,Z5606,Z1631,Z1631⟩,⟨(R u104 Z2895 104),(R (R Z7723 u52 52) u116 116),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4078,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1132,(R (R Z4868 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u37 Z1970 37),Z6853,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z3183 u46 46)⟩,⟨⟨(R u74 Z602 74),Z4348,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R Z1253 u72 72),Z5082,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2411,Z7068,Z2411,Z2411⟩,Z3305⟩,⟨⟨Z772,Z4670,Z772,Z772⟩,⟨Z1510,Z5308,Z1510,Z1510⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7444,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3566⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3879,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z985,(R (R (R Z4803 u8 8) u36 36) u72 72),Z985,Z985⟩,⟨Z1651,Z5747,Z1651,Z1651⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7765 u52 52) u116 116),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4142,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1148,(R (R Z4887 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u121 Z2106 121),(R (R Z6926 u46 46) u110 110),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z3233 u59 59)⟩,⟨⟨Z657,(R Z4476 u36 36),Z657,Z657⟩,⟨(R u91 Z1379 91),Z5125,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2454 44),(R (R Z7139 u46 46) u110 110),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3339⟩,⟨⟨(R Z802 u8 8),Z4726,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1538,Z5371,Z1538,Z1538⟩,⟨(R Z2776 u38 38),Z7501,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3992 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1032,(R (R Z4824 u8 8) u72 72),Z1032,Z1032⟩,⟨(R (R Z1735 u36 36) u38 38),Z5851,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u121 Z2978 121),(R (R (R (R Z7839 u46 46) u52 52) u110 110) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z498 74),Z4190,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1196 u85 85),Z4919,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2220 u108 108) u123 123),Z6971,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,Z3266⟩,⟨⟨(R u74 Z702 74),Z4546,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1421 91),Z5161,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2537,(R (R Z7337 u46 46) u110 110),Z2537,Z2537⟩,Z3385⟩,⟨⟨(R Z828 u72 72),(R (R Z4748 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1554 27),Z5446,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2805 u102 102),(R (R Z7557 u52 52) u116 116),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4024 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u21 Z1099 21),(R (R Z4847 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z1817 u103 103),Z6776,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z544 91),Z4256,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1225 u8 8),Z5007,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u37 Z2290 37),(R (R Z7003 u46 46) u110 110),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3282⟩,⟨⟨Z739,Z4610,Z739,Z739⟩,⟨Z1476,Z5189,Z1476,Z1476⟩,⟨(R Z2591 u116 116),(R (R Z7388 u52 52) u116 116),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3510⟩,⟨⟨Z910,(R (R Z4765 u8 8) u72 72),Z910,Z910⟩,⟨(R u91 Z1592 91),Z5484,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2855 u103 103),(R (R Z7675 u46 46) u110 110),(R Z2855 u103 103),(R Z2855 u103 103)⟩,Z3789⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28191 ok28191)
