import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s30712 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3490139) (lf 90119) (lf 90119)) (node (lf 88859811084653856798556166) (lf 9298122879135705120814) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 3825606689) (lf 1022421579353014298) (lf 3825606689) (lf 3825606689)) (node (lf 893027) (lf 14899429402) (lf 893027) (lf 893027))) (node (node (lf 1812062219) (lf 819750798753185838) (lf 1812062219) (lf 1812062219)) (node (lf 1433647) (lf 131953610063926) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 16845930564) (lf 1679437) (lf 1679437)) (node (lf 1657386792662138928) (lf 107763951239216) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1243022086067363844) (lf 12482723845) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 93091568025198314593337380) (lf 17046683726) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1549291054346977304) (lf 5903651735997144842254) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 2056379)) (node (node (lf 12684894357) (lf 1035945571099918422) (lf 12684894357) (lf 12684894357)) (node (lf 105016045559963) (lf 9298240002412830916708) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025212121) (lf 120956211920916) (lf 123710025212121) (lf 123710025212121)) (lf 3227943))) (node (node (node (lf 1597579) (lf 3457383) (lf 1597579) (lf 1597579)) (node (lf 3825541159) (lf 9297978767246163886132) (lf 3825541159) (lf 3825541159)) (node (lf 125907571876035) (lf 16845635616) (lf 125907571876035) (lf 125907571876035)) (node (lf 1958115) (lf 8117396142730743578656) (lf 1958115) (lf 1958115))) (node (node (lf 1155211) (lf 1026916381478387758) (lf 1155211) (lf 1155211)) (node (lf 131404458762415) (lf 117660227125306) (lf 131404458762415) (lf 131404458762415)) (node (lf 1504262753983479878) (lf 15571116136) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 811091) (lf 107764756545596) (lf 811091) (lf 811091))) (node (node (lf 963870385950048390) (lf 981896878013235276) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9002857885867424759972) (lf 139652339056726) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12765696388194831515674) (lf 999887087736193038) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 14093884496544902529086)) (node (node (lf 2214813711) (lf 1035953267547095140) (lf 2214813711) (lf 2214813711)) (node (lf 12685107381) (lf 1044959917515800588) (lf 12685107381) (lf 12685107381)) (node (lf 1859747) (lf 87970996813846) (lf 1859747) (lf 1859747)) (lf 3522871))) (node (node (node (lf 188423) (lf 3539313) (lf 188423) (lf 188423)) (node (lf 15637815465) (lf 117659824472116) (lf 15637815465) (lf 15637815465)) (node (lf 963880284776317062) (lf 1022424878693253158) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8389501005) (lf 8117540257918819696672) (lf 8389501005) (lf 8389501005))) (node (node (lf 1140973581) (lf 12080021511) (lf 1140973581) (lf 1140973581)) (node (lf 7583703087) (lf 9298167921729048674362) (lf 7583703087) (lf 7583703087)) (node (lf 1728595) (lf 6789122472035066576908) (lf 1728595) (lf 1728595)) (node (lf 8389566565) (lf 120959030493246) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805780629) (lf 131948912164869) (lf 10805780629) (lf 10805780629)) (node (lf 105015777091751) (lf 131956831289446) (lf 105015777091751) (lf 105015777091751)) (node (lf 68725718605901) (lf 7969849201842958352398) (lf 68725718605901) (lf 68725718605901)) (lf 3211529)) (node (node (lf 794657) (lf 98967723868206) (lf 794657) (lf 794657)) (node (lf 8523341879) (lf 16845488142) (lf 8523341879) (lf 8523341879)) (node (lf 108203214782563847118798918) (lf 104463671476246) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3195205))) (node (node (node (lf 1384583) (lf 3539325) (lf 1384583) (lf 1384583)) (node (lf 12684976293) (lf 9298194940028278063156) (lf 12684976293) (lf 12684976293)) (node (lf 1646789) (lf 16845832248) (lf 1646789) (lf 1646789)) (node (lf 8523735143) (lf 96768163708966) (lf 8523735143) (lf 8523735143))) (node (node (lf 1543675923) (lf 100064618463286) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 139651667968076) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748167) (lf 107761535320076) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443580601) (lf 14899937368) (lf 16443580601) (lf 16443580601))) (node (node (lf 14698111115) (lf 15301927012) (lf 14698111115) (lf 14698111115)) (node (lf 101717107974313) (lf 9298239994716249522262) (lf 101717107974313) (lf 101717107974313)) (node (lf 140202833862875) (lf 84672327663636) (lf 140202833862875) (lf 140202833862875)) (lf 3293461)) (node (node (lf 10773348921001831055364) (lf 9298077843139431333934) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 140200551833775) (lf 1022405086409916438) (lf 140200551833775) (lf 140200551833775)) (node (lf 13282160193960348811304) (lf 7969714100451206758426) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3440975)))) (node (node (node (node (lf 548899) (lf 3375457) (lf 548899) (lf 548899)) (node (lf 100617059360931) (lf 8855446057362144362542) (lf 100617059360931) (lf 100617059360931)) (node (lf 4765294659) (lf 1022408385615937568) (lf 4765294659) (lf 4765294659)) (node (lf 909411) (lf 90170691190816) (lf 909411) (lf 909411))) (node (node (lf 13624254603) (lf 95662746484741) (lf 13624254603) (lf 13624254603)) (node (lf 34637770711055) (lf 9298122883533751631926) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249052438445024641036) (lf 15235334214) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175177961) (lf 14899609648) (lf 16175177961) (lf 16175177961))) (node (node (lf 810731505810817156) (lf 1008908580038639674) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447603) (lf 1135026961187029070) (lf 103916265447603) (lf 103916265447603)) (node (lf 15101272279) (lf 7305604285601620901902) (lf 15101272279) (lf 15101272279)) (lf 14020088513050675347548)) (node (node (lf 14832607393) (lf 1135024762902249558) (lf 14832607393) (lf 14832607393)) (node (lf 9224227824150620029098) (lf 1022395190134030348) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123710025179297) (lf 6789095455934860443670) (lf 123710025179297) (lf 123710025179297)) (lf 3408175))) (node (node (node (lf 7158066364012550996100) (lf 3228009) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 8264979113515059462196) (lf 7046766629) (lf 7046766629)) (node (lf 8412634141899923931268) (lf 1022420480512458788) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859787) (lf 999902482107170848) (lf 1859787) (lf 1859787))) (node (node (lf 13758505101) (lf 1080959577006932014) (lf 13758505101) (lf 13758505101)) (node (lf 105015105872015) (lf 126456320278586) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174915785) (lf 6789041407241773760524) (lf 16174915785) (lf 16174915785)) (node (lf 2056437) (lf 999920076172525628) (lf 2056437) (lf 2056437))) (node (node (lf 3825410071) (lf 1135019265209892940) (lf 3825410071) (lf 3825410071)) (node (lf 9002857885867424645268) (lf 131956025983066) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510733439131) (lf 7305658328797149446158) (lf 121510733439131) (lf 121510733439131)) (lf 140203773386943)) (node (node (lf 4228128783) (lf 1144039658604183652) (lf 4228128783) (lf 4228128783)) (node (lf 16980091067) (lf 1022401787338113038) (lf 16980091067) (lf 16980091067)) (node (lf 107598678076773038304280612) (lf 6936768487716607623190) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473723))) (node (node (node (lf 1237127) (lf 3506547) (lf 1237127) (lf 1237127)) (node (lf 3959775267) (lf 126455917625396) (lf 3959775267) (lf 3959775267)) (node (lf 1035945575395639430) (lf 15235072038) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1974509) (lf 120957017227296) (lf 1974509) (lf 1974509))) (node (node (lf 3288473613) (lf 981883683873701940) (lf 3288473613) (lf 3288473613)) (node (lf 11879702697) (lf 9372026955618059157562) (lf 11879702697) (lf 11879702697)) (node (lf 14430134467) (lf 999887087601975308) (lf 14430134467) (lf 14430134467)) (node (lf 2007269) (lf 108864805060676) (lf 2007269) (lf 2007269))) (node (node (lf 14563942553) (lf 139646903238734) (lf 14563942553) (lf 14563942553)) (node (lf 100617327796375) (lf 139654083887216) (lf 100617327796375) (lf 100617327796375)) (node (lf 1567320846489067596) (lf 999906878945787918) (lf 1567320846489067596) (lf 1567320846489067596)) (lf 3326217)) (node (node (lf 123156108083344) (lf 9297969756748374245422) (lf 123156108083344) (lf 123156108083344)) (node (lf 34638576148527) (lf 1022408384810631188) (lf 34638576148527) (lf 34638576148527)) (node (lf 128108608413863) (lf 999907978994302998) (lf 128108608413863) (lf 128108608413863)) (lf 3162439))) (node (node (node (lf 1384581) (lf 3441023) (lf 1384581) (lf 1384581)) (node (lf 15906250917) (lf 837769591484006454) (lf 15906250917) (lf 15906250917)) (node (lf 1908937) (lf 1022435875286089788) (lf 1908937) (lf 1908937)) (node (lf 8523735087) (lf 7231979452087373643814) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403094675) (lf 963870384875814966) (lf 10403094675) (lf 10403094675)) (node (lf 12550856883) (lf 8855419052257054507084) (lf 12550856883) (lf 12550856883)) (node (lf 119311441649815) (lf 127552744914956) (lf 119311441649815) (lf 119311441649815)) (node (lf 16376463544) (lf 127558113624156) (lf 16376463544) (lf 16376463544))) (node (node (lf 981886983751221386) (lf 16107044869) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12416639129) (lf 9298185953719744233562) (lf 12416639129) (lf 12416639129)) (node (lf 123160269373654) (lf 87970862596116) (lf 123160269373654) (lf 123160269373654)) (lf 3277079)) (node (node (lf 12148056227) (lf 1080959575597367342) (lf 12148056227) (lf 12148056227)) (node (lf 139650796044462) (lf 1022420479572934678) (lf 139650796044462) (lf 139650796044462)) (node (lf 16175145191) (lf 6936768489915630878746) (lf 16175145191) (lf 16175145191)) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 6715398561535624495238) (lf 8855473078959908634670) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13624729795) (lf 1022421579755667488) (lf 13624729795) (lf 13624729795)) (node (lf 811051) (lf 7969741125347505913888) (lf 811051) (lf 811051))) (node (node (lf 11476885643) (lf 11678031918) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122137102) (lf 9372080996614564446262) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14832738507) (lf 1044959922616074328) (lf 14832738507) (lf 14832738507)) (node (lf 1085498367919587504) (lf 103366441533496) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5838921751) (lf 1035930177937129530) (lf 5838921751) (lf 5838921751)) (node (lf 103915996995733) (lf 1135033558256894030) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101272265) (lf 84671925010446) (lf 15101272265) (lf 15101272265)) (lf 114852565098911132447113276)) (node (node (lf 14832607373) (lf 1035947770123173978) (lf 14832607373) (lf 14832607373)) (node (lf 9224227823600260169882) (lf 1022405085738827788) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101304993) (lf 84672461881366) (lf 15101304993) (lf 15101304993)) (lf 3522863))) (node (node (node (lf 303109) (lf 3457387) (lf 303109) (lf 303109)) (node (lf 11342766245) (lf 9371783757939645825076) (lf 11342766245) (lf 11342766245)) (node (lf 47834058006599) (lf 1022438072698765348) (lf 47834058006599) (lf 47834058006599)) (node (lf 1663147) (lf 8117423164328507850784) (lf 1663147) (lf 1663147))) (node (node (lf 5301723147) (lf 1144009971790233646) (lf 5301723147) (lf 5301723147)) (node (lf 8781505959783715651750) (lf 8265105217603160948794) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16175079625) (lf 5903624713299868942348) (lf 16175079625) (lf 16175079625)) (node (lf 2056419) (lf 107764890763326) (lf 2056419) (lf 2056419))) (node (node (lf 5972893717) (lf 638981) (lf 5972893717) (lf 5972893717)) (node (lf 93694038668630720082395158) (lf 126458870415456) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956933029675210) (lf 999895883829346318) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1148555359906676926)) (node (node (lf 4228046863) (lf 1144040758115811430) (lf 4228046863) (lf 4228046863)) (node (lf 2072765) (lf 1022413881966198798) (lf 2072765) (lf 2072765)) (node (lf 128108474179749) (lf 8117396137233185439766) (lf 128108474179749) (lf 128108474179749)) (lf 3350935))) (node (node (node (lf 335889) (lf 3187075) (lf 335889) (lf 335889)) (node (lf 1400971) (lf 8855401024664405458996) (lf 1400971) (lf 1400971)) (node (lf 7047028807) (lf 1022435874480783408) (lf 7047028807) (lf 7047028807)) (node (lf 16980484301) (lf 8117360116132747804708) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879456911) (lf 1035926879402246196) (lf 11879456911) (lf 11879456911)) (node (lf 132503030849681) (lf 1135019264605536332) (lf 132503030849681) (lf 132503030849681)) (node (lf 981902380672499858) (lf 6936723446222775697420) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443547829) (lf 120959433146436) (lf 16443547829) (lf 16443547829))) (node (node (lf 3959644179) (lf 14630469637) (lf 3959644179) (lf 3959644179)) (node (lf 828762948696850582) (lf 8486484176279750525014) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14832853197) (lf 118756785979406) (lf 14832853197) (lf 14832853197)) (lf 3260685)) (node (node (lf 11208532131) (lf 8043600166933097791534) (lf 11208532131) (lf 11208532131)) (node (lf 69823216705583) (lf 1022421578950361108) (lf 69823216705583) (lf 69823216705583)) (node (lf 1044962122311188646) (lf 8560280124589605617686) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3342663))) (node (node (node (lf 1646737) (lf 95666571689989) (lf 1646737) (lf 1646737)) (node (lf 12684927117) (lf 12214452278) (lf 12684927117) (lf 12684927117)) (node (lf 6107537483) (lf 16845865020) (lf 6107537483) (lf 6107537483)) (node (lf 16175194287) (lf 120957419880486) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013723795) (lf 1035927978913873974) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 9372081008709192351820) (lf 12550824083) (lf 12550824083)) (node (lf 999917878962176198) (lf 6124994650483552600078) (lf 999917878962176198) (lf 999917878962176198)) (lf 2056315)) (node (node (lf 14832378011) (lf 16912523388) (lf 14832378011) (lf 14832378011)) (node (lf 1531963) (lf 8855464099248444571744) (lf 1531963) (lf 1531963)) (node (lf 139652943790294) (lf 7969822183543728963604) (lf 139652943790294) (lf 139652943790294)) (lf 3490079)) (node (node (lf 15369314469) (lf 123156980039726) (lf 15369314469) (lf 15369314469)) (node (lf 4228358193) (lf 124809469149206) (lf 4228358193) (lf 4228358193)) (node (lf 15638257833) (lf 8117396139432208695322) (lf 15638257833) (lf 15638257833)) (lf 3211609)))) (node (node (node (node (lf 1335431) (lf 3457381) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 819754093462863924) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613893) (lf 1022438072430329888) (lf 1613893) (lf 1613893)) (node (lf 1941731) (lf 999895885037305888) (lf 1941731) (lf 1941731))) (node (node (lf 1206973497100812292) (lf 981880385338818606) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 97318524510351) (lf 12482887738) (lf 97318524510351) (lf 97318524510351)) (node (lf 13758931085) (lf 15235514460) (lf 13758931085) (lf 13758931085)) (node (lf 958515) (lf 127555697705016) (lf 958515) (lf 958515))) (node (node (lf 819738705199775878) (lf 1144016568860000314) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 134702591025317) (lf 125358687682646) (lf 134702591025317) (lf 134702591025317)) (node (lf 12765696388745191374922) (lf 6936696425724523053070) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 1139548160517701820)) (node (node (lf 990895282853200012) (lf 1135026961925505114) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 68723570860085) (lf 1022421578413490188) (lf 68723570860085) (lf 68723570860085)) (node (lf 843875) (lf 7231844335302459260950) (lf 843875) (lf 843875)) (lf 3359031))) (node (node (node (lf 1351813) (lf 3441009) (lf 1351813) (lf 1351813)) (node (lf 11879653541) (lf 12080234548) (lf 11879653541) (lf 11879653541)) (node (lf 56630687948871) (lf 1022413883576811558) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389533805) (lf 8117450185926272122912) (lf 8389533805) (lf 8389533805))) (node (node (lf 79174434898054) (lf 837768495797583924) (lf 79174434898054) (lf 79174434898054)) (node (lf 8781505959233624260750) (lf 8412697184591615311930) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131955087179920) (lf 999881590043754508) (lf 131955087179920) (lf 131955087179920)) (node (lf 1859763) (lf 999917877283455038) (lf 1859763) (lf 1859763))) (node (node (lf 10268893333) (lf 123154362794062) (lf 10268893333) (lf 10268893333)) (node (lf 93696104730988573316399126) (lf 126459138850916) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956382669815962) (lf 999900281875922958) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3514795)) (node (node (lf 1288063580033433614) (lf 1144052852743716988) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 516155) (lf 1022438071222370318) (lf 516155) (lf 516155)) (node (lf 9003056068993060733092) (lf 103364159832086) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3473729))) (node (node (node (lf 79791760605869320014184452) (lf 3416479) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550758563) (lf 9298140896832749518900) (lf 12550758563) (lf 12550758563)) (node (lf 13490512069) (lf 16845766704) (lf 13490512069) (lf 13490512069)) (node (lf 7584211047) (lf 107763145932836) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879587985) (lf 1144013270325116980) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 125358016593996) (lf 1466419) (lf 1466419)) (node (lf 12618104419557713788950) (lf 7231970430594467725324) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7986798679) (lf 120959567364166) (lf 7986798679) (lf 7986798679))) (node (node (lf 10404369013426299748362) (lf 15033491552) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 3825655861) (lf 9298167937122211463254) (lf 3825655861) (lf 3825655861)) (node (lf 16980386013) (lf 127552879132686) (lf 16980386013) (lf 16980386013)) (lf 3178773)) (node (node (lf 12013887651) (lf 112161863598126) (lf 12013887651) (lf 12013887651)) (node (lf 8523341871) (lf 1022438071625023508) (lf 8523341871) (lf 8523341871)) (node (lf 57731273498665) (lf 127553416003606) (lf 57731273498665) (lf 57731273498665)) (lf 3457357))) (node (node (node (lf 7379454317793767374980) (lf 810743593928343557) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1062946280492531852) (lf 119858981978166) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 13758980235) (lf 15235268670) (lf 13758980235) (lf 13758980235)) (node (lf 1974385) (lf 101166881374256) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 1135007170716205110) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286629) (lf 15301640270) (lf 33538930286629) (lf 33538930286629)) (node (lf 999917328870719638) (lf 7305586271203111387150) (lf 999917328870719638) (lf 999917328870719638)) (lf 1007675)) (node (node (lf 12684845197) (lf 17046741118) (lf 12684845197) (lf 12684845197)) (node (lf 94905178124558541550600218) (lf 9298240000213807661152) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1585320401323098144) (lf 104463537258516) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3227941)) (node (node (lf 56628540153895) (lf 138550143057966) (lf 56628540153895) (lf 56628540153895)) (node (lf 4228259873) (lf 16845553686) (lf 4228259873) (lf 4228259873)) (node (lf 16175145161) (lf 104463939911706) (lf 16175145161) (lf 16175145161)) (lf 3359067))))) (node (node (node (node (node (lf 155655) (lf 3539291) (lf 155655) (lf 155655)) (node (lf 88859811120682653817520134) (lf 8265123225404600696878) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441185969646010416) (lf 1022438072027676698) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1007725) (lf 6125057710773940551712) (lf 1007725) (lf 1007725))) (node (node (lf 9597722763) (lf 837765197128482862) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994343) (lf 138550679928886) (lf 34637904994343) (lf 34637904994343)) (node (lf 51132458688581) (lf 1022435875957178438) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657386792527921200) (lf 108863462883376) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 10268876947) (lf 12483338298) (lf 10268876947) (lf 10268876947)) (node (lf 93091568025198314593337364) (lf 1080981565829988430) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1549287205854838808) (lf 6493947546356924235790) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 2072701)) (node (node (lf 14832378005) (lf 1080981565829988357) (lf 14832378005) (lf 14832378005)) (node (lf 103916399648923) (lf 9298240003512342544486) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101321437) (lf 127553281785876) (lf 15101321437) (lf 15101321437)) (lf 3309863))) (node (node (node (lf 1335443) (lf 3506535) (lf 1335443) (lf 1335443)) (node (lf 7046766631) (lf 7527109350565335220276) (lf 7046766631) (lf 7046766631)) (node (lf 125907840311491) (lf 1022408385884373028) (lf 125907840311491) (lf 125907840311491)) (node (lf 2056431) (lf 999900283083882528) (lf 2056431) (lf 2056431))) (node (node (lf 13758472331) (lf 1035923580733145134) (lf 13758472331) (lf 13758472331)) (node (lf 131403519221903) (lf 119859250413626) (lf 131403519221903) (lf 131403519221903)) (node (lf 1504262753983479822) (lf 16846225512) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 811059) (lf 108864268189756) (lf 811059) (lf 811059))) (node (node (lf 1253401) (lf 1026932874152804428) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759956) (lf 123159932829786) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610379350227) (lf 87970459942926) (lf 122610379350227) (lf 122610379350227)) (lf 1720444884832141374)) (node (node (lf 4228128795) (lf 1035953267681312868) (lf 4228128795) (lf 4228128795)) (node (lf 139100906021045) (lf 16845471756) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876069) (lf 7305658333195195957270) (lf 1876069) (lf 1876069)) (lf 3359035))) (node (node (node (lf 319495) (lf 3359091) (lf 319495) (lf 319495)) (node (lf 15637881001) (lf 119858847760436) (lf 15637881001) (lf 15637881001)) (node (lf 1035937878814244998) (lf 1022425978204897318) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175177957) (lf 118757993938976) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731791) (lf 12080701492) (lf 2214731791) (lf 2214731791)) (node (lf 7583703081) (lf 9298185936127558189114) (lf 7583703081) (lf 7583703081)) (node (lf 6107619411) (lf 7231844329804901122060) (lf 6107619411) (lf 6107619411)) (node (lf 8389566517) (lf 14899724350) (lf 8389566517) (lf 8389566517))) (node (node (lf 12416393365) (lf 131950321729614) (lf 12416393365) (lf 12416393365)) (node (lf 105015777091735) (lf 138553901154406) (lf 105015777091735) (lf 105015777091735)) (node (lf 68725987057741) (lf 8117423154432903200782) (lf 68725987057741) (lf 68725987057741)) (lf 3227913)) (node (node (lf 6509830161) (lf 7896017207143898185774) (lf 6509830161) (lf 6509830161)) (node (lf 516143) (lf 1022399588717477908) (lf 516143) (lf 516143)) (node (lf 108203214782563847118798886) (lf 999906879482658838) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227973))) (node (node (node (lf 1646727) (lf 3359103) (lf 1646727) (lf 1646727)) (node (lf 12684976269) (lf 9371981916323250487348) (lf 12684976269) (lf 12684976269)) (node (lf 14564270277) (lf 1022421581634715708) (lf 14564270277) (lf 14564270277)) (node (lf 7449927759) (lf 7010591501604692099110) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812111379) (lf 12214255621) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 8486466156383682871372) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748119) (lf 108861046964236) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443449529) (lf 127557845188696) (lf 16443449529) (lf 16443449529))) (node (node (lf 14698373275) (lf 15435874309) (lf 14698373275) (lf 14698373275)) (node (lf 101717107974297) (lf 8855446081551400173658) (lf 101717107974297) (lf 101717107974297)) (node (lf 140202833862871) (lf 6493974571253223391252) (lf 140202833862871) (lf 140202833862871)) (lf 3326229)) (node (node (lf 88255274414891845003001860) (lf 11677581358) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 105015844192430) (lf 1022407285433204758) (lf 105015844192430) (lf 105015844192430)) (node (lf 13282160193960214593576) (lf 8117288053041151606810) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3457359)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005338427555) (lf 9298167915131978907694) (lf 127005338427555) (lf 127005338427555)) (node (lf 13356277955) (lf 1022413883174158368) (lf 13356277955) (lf 13356277955)) (node (lf 909387) (lf 6494001599448057430048) (lf 909387) (lf 909387))) (node (node (lf 10403045515) (lf 95666437734446) (lf 10403045515) (lf 10403045515)) (node (lf 91276186993368266130636814) (lf 9298140897932261146678) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12249124504285601153036) (lf 16845946950) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507057856689) (lf 127555160834096) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1237015) (lf 1026922978548154426) (lf 1237015) (lf 1237015)) (node (lf 101716973740197) (lf 1080987063388209230) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622509721) (lf 7969687072256372719630) (lf 123709622509721) (lf 123709622509721)) (lf 14020088513050675347516)) (node (node (lf 12684796045) (lf 1144031962157006934) (lf 12684796045) (lf 12684796045)) (node (lf 9224227824150620029082) (lf 1022398488668962828) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101321377) (lf 6936669408524805292054) (lf 15101321377) (lf 15101321377)) (lf 3440943))) (node (node (node (lf 1089541) (lf 3309929) (lf 1089541) (lf 1089541)) (node (lf 3825606697) (lf 8412553066105004310580) (lf 3825606697) (lf 3825606697)) (node (lf 1026930679425286276) (lf 1022421580024102948) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859755) (lf 103364830920736) (lf 1859755) (lf 1859755))) (node (node (lf 1679501) (lf 1080959577141149742) (lf 1679501) (lf 1679501)) (node (lf 131403384938639) (lf 131953878499386) (lf 131403384938639) (lf 131403384938639)) (node (lf 16175079629) (lf 6936615359831718608908) (lf 16175079629) (lf 16175079629)) (node (lf 2007267) (lf 120958896275516) (lf 2007267) (lf 2007267))) (node (node (lf 5972893719) (lf 1135019265344110668) (lf 5972893719) (lf 5972893719)) (node (lf 1499191) (lf 138553095848026) (lf 1499191) (lf 1499191)) (node (lf 122610245066955) (lf 91268994875406) (lf 122610245066955) (lf 122610245066955)) (lf 140204511707358)) (node (node (lf 1812127759) (lf 1144039658738401380) (lf 1812127759) (lf 1812127759)) (node (lf 1548469) (lf 1022405085873045518) (lf 1548469) (lf 1548469)) (node (lf 107598678076771388835266596) (lf 8117360108436166410262) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3506491))) (node (node (node (lf 1368199) (lf 3539315) (lf 1368199) (lf 1368199)) (node (lf 1433771) (lf 131953475846196) (lf 1433771) (lf 1433771)) (node (lf 1646665) (lf 16845684774) (lf 1646665) (lf 1646665)) (node (lf 16980484325) (lf 1044957170078908448) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288604689) (lf 1008905281503756340) (lf 3288604689) (lf 3288604689)) (node (lf 11879702673) (lf 9372080998813587701818) (lf 11879702673) (lf 11879702673)) (node (lf 14430134419) (lf 87970325725196) (lf 14430134419) (lf 14430134419)) (node (lf 2007221) (lf 8117540277710028996676) (lf 2007221) (lf 2007221))) (node (node (lf 14564139161) (lf 14362001413) (lf 14564139161) (lf 14564139161)) (node (lf 105015642742935) (lf 139654889193596) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709890977997) (lf 107761669537806) (lf 123709890977997) (lf 123709890977997)) (lf 3178765)) (node (node (lf 1335331) (lf 9371756733043346669614) (lf 1335331) (lf 1335331)) (node (lf 4228341815) (lf 1022413882368851988) (lf 4228341815) (lf 4228341815)) (node (lf 131407143297191) (lf 108861718052886) (lf 131407143297191) (lf 131407143297191)) (lf 3211591))) (node (node (node (lf 1646725) (lf 3473791) (lf 1646725) (lf 1646725)) (node (lf 12685025421) (lf 102266795671606) (lf 12685025421) (lf 12685025421)) (node (lf 15638143177) (lf 1044959920737026108) (lf 15638143177) (lf 15638143177)) (node (lf 7449731119) (lf 104464745218086) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013707411) (lf 1008906381149601846) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 9298140910026889052236) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631447) (lf 81373390077966) (lf 122609976631447) (lf 122609976631447)) (node (lf 16376332472) (lf 15571075176) (lf 16376332472) (lf 16376332472))) (node (node (lf 10805797013) (lf 16107217008) (lf 10805797013) (lf 10805797013)) (node (lf 12416622761) (lf 9298194960918998990938) (lf 12416622761) (lf 12416622761)) (node (lf 1144037465621479638) (lf 6936714443421567451156) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3326231)) (node (node (lf 15369281699) (lf 1135002771931119662) (lf 15369281699) (lf 15369281699)) (node (lf 139650796011694) (lf 1022421579084578838) (lf 139650796011694) (lf 139650796011694)) (node (lf 132506789404873) (lf 8117360110635189665818) (lf 132506789404873) (lf 132506789404873)) (lf 3473751)))) (node (node (node (node (lf 1597573) (lf 3375461) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 9298194936729743179822) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14161600707) (lf 1022424878290599968) (lf 14161600707) (lf 14161600707)) (node (lf 614443) (lf 91270202834976) (lf 614443) (lf 614443))) (node (node (lf 13624369291) (lf 11678048302) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943849737030778894) (lf 112162668904506) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 112713566560397) (lf 15235481688) (lf 112713566560397) (lf 112713566560397)) (node (lf 974965) (lf 104465953177656) (lf 974965) (lf 974965))) (node (node (lf 84023517546404981246148614) (lf 1080966174210916410) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916265447589) (lf 1135039055815114830) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101272217) (lf 6125039686479826386958) (lf 15101272217) (lf 15101272217)) (lf 139104127525053)) (node (node (lf 846764701211852940) (lf 1080983766396960858) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1548349) (lf 1022407284762116108) (lf 1548349) (lf 1548349)) (node (lf 15101272225) (lf 6493974572352735019030) (lf 15101272225) (lf 15101272225)) (lf 3244337))) (node (node (node (lf 565253) (lf 3285391) (lf 565253) (lf 565253)) (node (lf 11879653543) (lf 112162266251316) (lf 11879653543) (lf 11879653543)) (node (lf 56630151028807) (lf 1044959919126413348) (lf 56630151028807) (lf 56630151028807)) (node (lf 9224444023323630321834) (lf 999903581618815008) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5301985295) (lf 1144009971924451374) (lf 5301985295) (lf 5301985295)) (node (lf 8781442908838841073806) (lf 8412679170193105797178) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16175079569) (lf 7231790286609372577804) (lf 16175079569) (lf 16175079569)) (node (lf 2056403) (lf 999907981678657598) (lf 2056403) (lf 2056403))) (node (node (lf 3825475609) (lf 1089614) (lf 3825475609) (lf 3825475609)) (node (lf 93696104730989123407855654) (lf 131956428636256) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675162) (lf 96766553096206) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162371)) (node (node (lf 1288063580436119574) (lf 1144040758250029158) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 1564735) (lf 1022421578547707918) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229124) (lf 999900282412793878) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3375425))) (node (node (node (lf 598033) (lf 3219847) (lf 598033) (lf 598033)) (node (lf 11745452195) (lf 9298122882434240004148) (lf 11745452195) (lf 11745452195)) (node (lf 5973286981) (lf 1022438073504071728) (lf 5973286981) (lf 5973286981)) (node (lf 2072813) (lf 96768029491236) (lf 2072813) (lf 2072813))) (node (node (lf 1187983) (lf 1080962875541815348) (lf 1187983) (lf 1187983)) (node (lf 16174686377) (lf 117661435084876) (lf 16174686377) (lf 16174686377)) (node (lf 1761367) (lf 91268860657676) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 8117540278809540624454) (lf 8523800679) (lf 8523800679))) (node (node (lf 6107127827) (lf 14630821978) (lf 6107127827) (lf 6107127827)) (node (lf 855785096552431766) (lf 8855419057754612645974) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 16980353243) (lf 999920073085517838) (lf 16980353243) (lf 16980353243)) (lf 3293453)) (node (node (lf 12013838499) (lf 102266258800686) (lf 12013838499) (lf 12013838499)) (node (lf 8523341883) (lf 1022424877485293588) (lf 8523341883) (lf 8523341883)) (node (lf 1071983720075411622) (lf 120956346138646) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3375437))) (node (node (node (lf 1384601) (lf 1105925) (lf 1384601) (lf 1384601)) (node (lf 15906349197) (lf 1035927976699084854) (lf 15906349197) (lf 15906349197)) (node (lf 6107553867) (lf 1022424880303865918) (lf 6107553867) (lf 6107553867)) (node (lf 17114718439) (lf 14899527718) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161207443) (lf 1080963975187660854) (lf 14161207443) (lf 14161207443)) (node (lf 6863008549520194945170) (lf 14362001486) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 999917878962176150) (lf 6493929531958414721038) (lf 999917878962176150) (lf 999917878962176150)) (lf 1024123)) (node (node (lf 10403094669) (lf 16912449543) (lf 10403094669) (lf 10403094669)) (node (lf 33539064422427) (lf 9298185957018279116896) (lf 33539064422427) (lf 33539064422427)) (node (lf 1843297) (lf 101165002326036) (lf 1843297) (lf 1843297)) (lf 3522847)) (node (node (lf 15369412773) (lf 125356003328046) (lf 15369412773) (lf 15369412773)) (node (lf 4228358177) (lf 138003608682518) (lf 4228358177) (lf 4228358177)) (node (lf 16175145189) (lf 103364428267546) (lf 16175145189) (lf 16175145189)) (lf 3277145)))) (node (node (node (node (lf 1597575) (lf 3359079) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 100067638165556) (lf 1384489) (lf 1384489)) (node (lf 11953832472922519257092) (lf 124809469231136) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 2056429) (lf 96767761055776) (lf 2056429) (lf 2056429))) (node (node (lf 9887797105876965343236) (lf 1008901982968873006) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015240155303) (lf 1026922976333381690) (lf 105015240155303) (lf 105015240155303)) (node (lf 15906611405) (lf 16846127196) (lf 15906611405) (lf 15906611405)) (node (lf 974947) (lf 7231979464182001549372) (lf 974947) (lf 974947))) (node (node (lf 963853893275631750) (lf 13690830853) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 134702591025301) (lf 126458199326806) (lf 134702591025301) (lf 134702591025301)) (node (lf 12765696388745191374874) (lf 7010483402019495477262) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 9335178535360133824700)) (node (node (lf 990895282450497676) (lf 1026943869269082208) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 8389107765) (lf 1022425976460066828) (lf 8389107765) (lf 8389107765)) (node (lf 1876195) (lf 7969714098252183502870) (lf 1876195) (lf 1876195)) (lf 3408183))) (node (node (node (lf 1613957) (lf 3457393) (lf 1613957) (lf 1613957)) (node (lf 12416524453) (lf 981883680853704756) (lf 12416524453) (lf 12416524453)) (node (lf 98531217821732469624815622) (lf 1022420480646676518) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194637) (lf 999906880153747488) (lf 7584194637) (lf 7584194637))) (node (node (lf 95667176464518) (lf 98964972617780) (lf 95667176464518) (lf 95667176464518)) (node (lf 1450033) (lf 8855419042361449857082) (lf 1450033) (lf 1450033)) (node (lf 131956429389968) (lf 82472767504396) (lf 131956429389968) (lf 131956429389968)) (node (lf 1728691) (lf 8560262132181328658494) (lf 1728691) (lf 1728691))) (node (node (lf 10805780631) (lf 125353251864654) (lf 10805780631) (lf 10805780631)) (node (lf 105015777091763) (lf 131956697071716) (lf 105015777091763) (lf 105015777091763)) (node (lf 1810525) (lf 101164599672846) (lf 1810525) (lf 1810525)) (lf 3547567)) (node (node (lf 1318945) (lf 1144052852877934716) (lf 1318945) (lf 1318945)) (node (lf 8523341883) (lf 124809469083662) (lf 8523341883) (lf 8523341883)) (node (lf 9003074083391570215076) (lf 8117423158830949711894) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506497))) (node (node (node (lf 1106053) (lf 3441021) (lf 1106053) (lf 1106053)) (node (lf 12550758539) (lf 9298167918430513791028) (lf 12550758539) (lf 12550758539)) (node (lf 1646791) (lf 1022420481854636088) (lf 1646791) (lf 1646791)) (node (lf 8523751535) (lf 108862657576996) (lf 8523751535) (lf 8523751535))) (node (node (lf 1319057) (lf 1144013270459334708) (lf 1319057) (lf 1319057)) (node (lf 3691421747) (lf 126457528238156) (lf 3691421747) (lf 3691421747)) (node (lf 12618104419557713690646) (lf 7969840193544191967244) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 7986798647) (lf 14899789894) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550627475) (lf 15301640197) (lf 12550627475) (lf 12550627475)) (node (lf 3825655833) (lf 8486529212276024311894) (lf 3825655833) (lf 3825655833)) (node (lf 16980353229) (lf 5903633724897170210836) (lf 16980353229) (lf 16980353229)) (lf 3195157)) (node (node (lf 8338730055520019054755) (lf 8043699246124900122670) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105015911309487) (lf 1044959918052671508) (lf 105015911309487) (lf 105015911309487)) (node (lf 62129454243913) (lf 6493974574551758274586) (lf 62129454243913) (lf 62129454243913)) (lf 3490125))) (node (node (node (lf 1138699) (lf 810743599364210734) (lf 1138699) (lf 1138699)) (node (lf 1062952877965000844) (lf 123157516910646) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 14698504387) (lf 16845881406) (lf 14698504387) (lf 14698504387)) (node (lf 1657386792662171752) (lf 999902483180912688) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1220629) (lf 1144014369836744758) (lf 1220629) (lf 1220629)) (node (lf 33538930286613) (lf 15435874382) (lf 33538930286613) (lf 33538930286613)) (node (lf 1777753) (lf 8117243010447808053262) (lf 1777753) (lf 1777753)) (lf 2072827)) (node (node (lf 14832328845) (lf 17046757502) (lf 14832328845) (lf 14832328845)) (node (lf 94905178124557991190806554) (lf 9372081019704308629600) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 193520556802080) (lf 8117450179329202356244) (lf 193520556802080) (lf 193520556802080)) (lf 3260709)) (node (node (lf 56628540137507) (lf 139649654702126) (lf 56628540137507) (lf 56628540137507)) (node (lf 4094107697) (lf 1022405086678351898) (lf 4094107697) (lf 4094107697)) (node (lf 16175145129) (lf 118757591285786) (lf 16175145129) (lf 16175145129)) (lf 3391835))))) (node (node (node (node (node (lf 155659) (lf 3342685) (lf 155659) (lf 155659)) (node (lf 127005338443943) (lf 8855419035764380090414) (lf 127005338443943) (lf 127005338443943)) (node (lf 1441185969646010400) (lf 15234973722) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 893003) (lf 6493992592248802672672) (lf 893003) (lf 893003))) (node (node (lf 10403029131) (lf 837765197262700590) (lf 10403029131) (lf 10403029131)) (node (lf 26941189316623) (lf 139650191573046) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132458639373) (lf 124809469542470) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194345) (lf 118759067680816) (lf 16175194345) (lf 16175194345))) (node (node (lf 12147925139) (lf 12483354682) (lf 12147925139) (lf 12147925139)) (node (lf 93091568025196665124454420) (lf 1135024762163740750) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12691792317210438467608) (lf 6936669404126758780942) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 68727329366109)) (node (node (lf 12684894349) (lf 1080981567373705302) (lf 12684894349) (lf 12684894349)) (node (lf 105015911276699) (lf 9372081023002843512934) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025212065) (lf 5903651740395191353366) (lf 123710025212065) (lf 123710025212065)) (lf 3326247))) (node (node (node (lf 1597587) (lf 3539303) (lf 1597587) (lf 1597587)) (node (lf 3288670245) (lf 837768491972378676) (lf 3288670245) (lf 3288670245)) (node (lf 125907840344261) (lf 1022413883442593828) (lf 125907840344261) (lf 125907840344261)) (node (lf 1958091) (lf 101165807632416) (lf 1958091) (lf 1958091))) (node (node (lf 13758472331) (lf 1035923580867362862) (lf 13758472331) (lf 13758472331)) (node (lf 105015105904807) (lf 123157785346106) (lf 105015105904807) (lf 105015105904807)) (node (lf 12322920480632667160590) (lf 5903597691702104670220) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 679987) (lf 999917877149237308) (lf 679987) (lf 679987))) (node (node (lf 1677910037) (lf 1080976068271767557) (lf 1677910037) (lf 1677910037)) (node (lf 9002839869819446395028) (lf 125358956118106) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610379350219) (lf 90169483231246) (lf 122610379350219) (lf 122610379350219)) (lf 1720444884832075838)) (node (node (lf 2214780943) (lf 1135032459349426276) (lf 2214780943) (lf 2214780943)) (node (lf 1548475) (lf 1022398488803180558) (lf 1548475) (lf 1548475)) (node (lf 57731139018789) (lf 999890386807996438) (lf 57731139018789) (lf 57731139018789)) (lf 3391803))) (node (node (node (lf 581639) (lf 3391859) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 123157382692916) (lf 1400875) (lf 1400875)) (node (lf 8486466154191170060422) (lf 1022435873809694758) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980517101) (lf 999920074293477408) (lf 16980517101) (lf 16980517101))) (node (node (lf 3288473615) (lf 963869285229969460) (lf 3288473615) (lf 3288473615)) (node (lf 7583703057) (lf 8855473085556978401338) (lf 7583703057) (lf 7583703057)) (node (lf 6107586627) (lf 7969714092754625363980) (lf 6107586627) (lf 6107586627)) (node (lf 7852564533) (lf 127556100358206) (lf 7852564533) (lf 7852564533))) (node (node (lf 14563877013) (lf 131950455947342) (lf 14563877013) (lf 14563877013)) (node (lf 101717107859607) (lf 139653412798566) (lf 101717107859607) (lf 101717107859607)) (node (lf 1567320846489067610) (lf 999903580410855438) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3260681)) (node (node (lf 15100813465) (lf 8043591159733843034158) (lf 15100813465) (lf 15100813465)) (node (lf 8523341871) (lf 1022405086275698708) (lf 8523341871) (lf 8523341871)) (node (lf 108203214782563297027211302) (lf 107762206408726) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3260741))) (node (node (node (lf 1187973) (lf 3383707) (lf 1187973) (lf 1187973)) (node (lf 12685025445) (lf 9298239976024551850036) (lf 12685025445) (lf 12685025445)) (node (lf 15638012101) (lf 1022425979681292348) (lf 15638012101) (lf 15638012101)) (node (lf 7449927727) (lf 101166210285606) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812127763) (lf 12214902838) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 8855401037858544992332) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 120955675049996) (lf 122610110881991) (lf 122610110881991)) (node (lf 15638143161) (lf 1044957174105440348) (lf 15638143161) (lf 15638143161))) (node (node (lf 120409073868947) (lf 15436128358) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416639157) (lf 9298167939321234718810) (lf 12416639157) (lf 12416639157)) (node (lf 140202699612375) (lf 6789122476433113088020) (lf 140202699612375) (lf 140202699612375)) (lf 3162391)) (node (node (lf 10773348927599102173188) (lf 963865983540903982) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1144019321196298414) (lf 1022408384944848918) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 132506789404901) (lf 999887088541499418) (lf 132506789404901) (lf 132506789404901)) (lf 3490127)))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 1138821) (lf 1138821)) (node (lf 127005875298467) (lf 8855464071760653877294) (lf 127005875298467) (lf 127005875298467)) (node (lf 13624713411) (lf 1022418281220735008) (lf 13624713411) (lf 13624713411)) (node (lf 909355) (lf 6936723457217891975200) (lf 909355) (lf 909355))) (node (node (lf 11476787339) (lf 95666571952174) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 9298167919530025418806) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939107644646129676) (lf 1022438076188426328) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175177905) (lf 8117414170323392626744) (lf 16175177905) (lf 16175177905))) (node (node (lf 3691192343) (lf 1026922978682372154) (lf 3691192343) (lf 3691192343)) (node (lf 101716973740181) (lf 1135030259721961550) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564384969) (lf 8117261024846317568014) (lf 14564384969) (lf 14564384969)) (lf 14020088513050675216444)) (node (node (lf 14832279693) (lf 1026940570734198874) (lf 14832279693) (lf 14832279693)) (node (lf 9224227824150619963546) (lf 1022399588180606988) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101305049) (lf 7010456384819777716246) (lf 15101305049) (lf 15101305049)) (lf 3457327))) (node (node (node (lf 106501) (lf 3359083) (lf 106501) (lf 106501)) (node (lf 7046832169) (lf 8855274923874838855732) (lf 7046832169) (lf 7046832169)) (node (lf 1026932878649892996) (lf 1022425978070679588) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 2056395) (lf 7231979448788838760480) (lf 2056395) (lf 2056395))) (node (node (lf 1171471) (lf 1135002772535476270) (lf 1171471) (lf 1171471)) (node (lf 131404458745999) (lf 138550948364346) (lf 131404458745999) (lf 131404458745999)) (node (lf 15101173905) (lf 999877191997177868) (lf 15101173905) (lf 15101173905)) (node (lf 2007251) (lf 14899707964) (lf 2007251) (lf 2007251))) (node (node (lf 2214797333) (lf 1144026463994478597) (lf 2214797333) (lf 2214797333)) (node (lf 31339772698647) (lf 139652607492186) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610245066907) (lf 6936768483318561112078) (lf 122610245066907) (lf 122610245066907)) (lf 140204511707326)) (node (node (lf 4228079639) (lf 1080990363466727526) (lf 4228079639) (lf 4228079639)) (node (lf 16980091061) (lf 1022407284896333838) (lf 16980091061) (lf 16980091061)) (node (lf 130307766132933) (lf 999895884366217238) (lf 130307766132933) (lf 130307766132933)) (lf 3522875))) (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (node (lf 1400995) (lf 138550545711156) (lf 1400995) (lf 1400995)) (node (lf 4899528773) (lf 1022418282294476848) (lf 4899528773) (lf 4899528773)) (node (lf 15906676941) (lf 14899478560) (lf 15906676941) (lf 15906676941))) (node (node (lf 9731956877) (lf 1026919680013271092) (lf 9731956877) (lf 9731956877)) (node (lf 16174686383) (lf 13690847308) (lf 16174686383) (lf 16174686383)) (node (lf 14698569923) (lf 6936714439023520940044) (lf 14698569923) (lf 14698569923)) (node (lf 16980549861) (lf 118760409858116) (lf 16980549861) (lf 16980549861))) (node (node (lf 7969822190145161576596) (lf 14362386518) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 855785096552530086) (lf 8265123247394833252438) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 139103322218715) (lf 999907978457432078) (lf 139103322218715) (lf 139103322218715)) (lf 3195149)) (node (node (lf 2617548835) (lf 6863008546213539004462) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705591) (lf 1022418280415428628) (lf 69823216705591) (lf 69823216705591)) (node (lf 1071984270166999238) (lf 118757322850326) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3260743))) (node (node (node (lf 1253521) (lf 3506559) (lf 1253521) (lf 1253521)) (node (lf 15906349233) (lf 9297996782744185028662) (lf 15906349233) (lf 15906349233)) (node (lf 1663051) (lf 1130531062436134972) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 108862791794726) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 1026920779524898870) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 8855464088253328293964) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 5682272792713718054926) (lf 118211661586583) (lf 118211661586583)) (lf 134155989614776)) (node (node (lf 10805797005) (lf 16107233392) (lf 10805797005) (lf 10805797005)) (node (lf 12416622745) (lf 9298239996915272777818) (lf 12416622745) (lf 12416622745)) (node (lf 139653010940122) (lf 90169885884436) (lf 139653010940122) (lf 139653010940122)) (lf 3162395)) (node (node (lf 125906229436579) (lf 117659421818926) (lf 125906229436579) (lf 125906229436579)) (node (lf 1144019321196298414) (lf 1022425977131155478) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 132506789404841) (lf 999895884634652698) (lf 132506789404841) (lf 132506789404841)) (lf 3490135)))) (node (node (node (node (lf 1138823) (lf 3391845) (lf 1138823) (lf 1138823)) (node (lf 8486322021408760414342) (lf 9298239972726016966702) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14161633475) (lf 1022425977802244128) (lf 14161633475) (lf 14161633475)) (node (lf 109412288176133264657432618) (lf 6789194540624220913696) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7453250302387237781643) (lf 963865983540641797) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510375) (lf 8855355991966666555450) (lf 97318524510375) (lf 97318524510375)) (node (lf 14832738501) (lf 16846094424) (lf 14832738501) (lf 14832738501)) (node (lf 958563) (lf 120958627840056) (lf 958563) (lf 958563))) (node (node (lf 118207768879251) (lf 1135009369000722439) (lf 118207768879251) (lf 118207768879251)) (node (lf 103916265447573) (lf 119861129461846) (lf 103916265447573) (lf 103916265447573)) (node (lf 1008925627905540248) (lf 6493974567954688507918) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1139548161054703836)) (node (node (lf 990879889287708812) (lf 1135026961187028997) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 4094124085) (lf 1022408384273760268) (lf 4094124085) (lf 4094124085)) (node (lf 1013431976714764448) (lf 6936696430122569564182) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3309873))) (node (node (node (lf 1155205) (lf 3375473) (lf 1155205) (lf 1155205)) (node (lf 12416524455) (lf 8265060178308352278580) (lf 12416524455) (lf 12416524455)) (node (lf 47834057990211) (lf 15235055652) (lf 47834057990211) (lf 47834057990211)) (node (lf 1941613) (lf 8560145022098342395936) (lf 1941613) (lf 1941613))) (node (node (lf 81605370723237347941498886) (lf 819754097288069172) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959783715651726) (lf 8855401027962940342330) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131956429390024) (lf 5903633720499123699724) (lf 131956429390024) (lf 131956429390024)) (node (lf 2056371) (lf 8560181067388035842110) (lf 2056371) (lf 2056371))) (node (node (lf 5972959257) (lf 1105998) (lf 5972959257) (lf 5972959257)) (node (lf 93696104730989123407855638) (lf 138553498501216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 7010591488410552565774) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195139)) (node (node (lf 1288063580436119566) (lf 1135039056553410672) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 4228341815) (lf 1022425976594284558) (lf 4228341815) (lf 4228341815)) (node (lf 9003074085041039229092) (lf 101165136543766) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3408193))) (node (node (node (lf 598041) (lf 3375485) (lf 598041) (lf 598041)) (node (lf 12550791339) (lf 8265123228703135580212) (lf 12550791339) (lf 12550791339)) (node (lf 7047028805) (lf 1044959919931719728) (lf 7047028805) (lf 7047028805)) (node (lf 1941709) (lf 103365099356196) (lf 1941709) (lf 1941709))) (node (node (lf 11879456909) (lf 1080962875676033076) (lf 11879456909) (lf 11879456909)) (node (lf 16174686353) (lf 119860458373196) (lf 16174686353) (lf 16174686353)) (node (lf 48934106488855) (lf 8117360102938608271372) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800663) (lf 118760544075846) (lf 8523800663) (lf 8523800663))) (node (node (lf 6107127819) (lf 14630838362) (lf 6107127819) (lf 6107127819)) (node (lf 855784546461073558) (lf 9298140915524447191126) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 139103322218701) (lf 120955809267726) (lf 139103322218701) (lf 139103322218701)) (lf 3326221)) (node (node (lf 11476983971) (lf 9297996778346138517550) (lf 11476983971) (lf 11476983971)) (node (lf 4228309039) (lf 1022425976996937748) (lf 4228309039) (lf 4228309039)) (node (lf 1908841) (lf 1044957169407819798) (lf 1908841) (lf 1908841)) (lf 3391821))) (node (node (node (lf 1646745) (lf 131950455947269) (lf 1646745) (lf 1646745)) (node (lf 846773498378748044) (lf 1135007169977630774) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 13758980291) (lf 1022435875420307518) (lf 13758980291) (lf 13758980291)) (node (lf 16040911023) (lf 8117396151526836600880) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013756563) (lf 1135007169977434117) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 14630469710) (lf 1482805) (lf 1482805)) (node (lf 972895731106496662) (lf 6936651389728249266190) (lf 972895731106496662) (lf 972895731106496662)) (lf 1040507)) (node (node (lf 12684845205) (lf 16912539772) (lf 12684845205) (lf 12684845205)) (node (lf 94905178124558541550665770) (lf 8855473106447699329120) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555800609) (lf 103364025614356) (lf 53332555800609) (lf 53332555800609)) (lf 3178789)) (node (node (lf 8412526037914533249156) (lf 126455514972206) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228325425) (lf 1044959918186889238) (lf 4228325425) (lf 4228325425)) (node (lf 15638241481) (lf 7969849208440028119066) (lf 15638241481) (lf 15638241481)) (lf 3293529)))) (node (node (node (node (lf 1204363) (lf 3408231) (lf 1204363) (lf 1204363)) (node (lf 2751782949) (lf 7896026217641687826484) (lf 2751782949) (lf 2751782949)) (node (lf 97926681079912863791333380) (lf 1044959918857977888) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941707) (lf 7231952427191074488352) (lf 1941707) (lf 1941707))) (node (node (lf 1207006482449645572) (lf 1008901983103090734) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 97318524477583) (lf 1080966172667134010) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832738445) (lf 1859806) (lf 14832738445) (lf 14832738445)) (node (lf 974931) (lf 999903583497863228) (lf 974931) (lf 974931))) (node (node (lf 7896026202252887867526) (lf 13690830855) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103915996881045) (lf 131955757547606) (lf 103915996881045) (lf 103915996881045)) (node (lf 12765696388745191309338) (lf 7969714093854136991758) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 2089087)) (node (node (lf 990895282853150860) (lf 1035951068658057312) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1423205656064114740) (lf 1022435872064864268) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1892579) (lf 8117288050842128351254) (lf 1892579) (lf 1892579)) (lf 3424567))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 15637749925) (lf 1080962874132250676) (lf 15637749925) (lf 15637749925)) (node (lf 127008023060679) (lf 1130506871703568422) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389501029) (lf 107762877497376) (lf 8389501029) (lf 8389501029))) (node (node (lf 95667109314694) (lf 12080021509) (lf 95667109314694) (lf 95667109314694)) (node (lf 3288719401) (lf 9298140900131284402234) (lf 3288719401) (lf 3288719401)) (node (lf 131956429357200) (lf 6125039685380314759180) (lf 131956429357200) (lf 131956429357200)) (node (lf 1126034062429536434) (lf 118760007204926) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 12416393367) (lf 125353386082382) (lf 12416393367) (lf 12416393367)) (node (lf 101717107957927) (lf 138553766936676) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555817037) (lf 8117414147233648443406) (lf 53332555817037) (lf 53332555817037)) (lf 3383707)) (node (node (lf 270361) (lf 6715425586424339398702) (lf 270361) (lf 270361)) (node (lf 4228309039) (lf 1044959917650018318) (lf 4228309039) (lf 4228309039)) (node (lf 1892455) (lf 999903580947726358) (lf 1892455) (lf 1892455)) (lf 3522881))) (node (node (node (lf 1187975) (lf 3473789) (lf 1187975) (lf 1187975)) (node (lf 12685025451) (lf 8486529193584326639668) (lf 12685025451) (lf 12685025451)) (node (lf 14564270279) (lf 1022421581366280248) (lf 14564270279) (lf 14564270279)) (node (lf 7584211023) (lf 999920074561912868) (lf 7584211023) (lf 7584211023))) (node (node (lf 1450129) (lf 837769595174993974) (lf 1450129) (lf 1450129)) (node (lf 3959857203) (lf 131955086458956) (lf 3959857203) (lf 3959857203)) (node (lf 12618104419007622332438) (lf 103363488743436) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7986667575) (lf 999920078051573848) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111123) (lf 15301910628) (lf 14698111123) (lf 14698111123)) (node (lf 3825639465) (lf 9298185951520720978006) (lf 3825639465) (lf 3825639465)) (node (lf 1135030266232520908) (lf 7969669061156398088212) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3227925)) (node (node (lf 1351717) (lf 8265060175009817395246) (lf 1351717) (lf 1351717)) (node (lf 140200551866551) (lf 15234924564) (lf 140200551866551) (lf 140200551866551)) (node (lf 62129454227529) (lf 6936696432321592819738) (lf 62129454227529) (lf 62129454227529)) (lf 3359055))) (node (node (node (lf 1006739467) (lf 810743599498428462) (lf 1006739467) (lf 1006739467)) (node (lf 1062952877562298508) (lf 125356540198966) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 14698504331) (lf 1022425980218163268) (lf 14698504331) (lf 14698504331)) (node (lf 13577312605488510992432) (lf 103365904662576) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10182836929063844724740) (lf 1144014369970962486) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339638464533) (lf 16107044942) (lf 31339638464533) (lf 31339638464533)) (node (lf 1549291054346977352) (lf 999881590177972238) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 2089211)) (node (node (lf 14832607387) (lf 1008923973335646294) (lf 14832607387) (lf 14832607387)) (node (lf 105016045559987) (lf 9298194966416557129828) (lf 105016045559987) (lf 105016045559987)) (node (lf 193520556769312) (lf 107762072190996) (lf 193520556769312) (lf 193520556769312)) (lf 3309861)) (node (node (lf 56628540203047) (lf 8043744282121173909550) (lf 56628540203047) (lf 56628540203047)) (node (lf 4094107681) (lf 1022413882771505178) (lf 4094107681) (lf 4094107681)) (node (lf 8855486620552901755048) (lf 999920073890824218) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3440987))))) (node (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (node (lf 127005875314855) (lf 9298140893534214635566) (lf 127005875314855) (lf 127005875314855)) (node (lf 1441185969645944864) (lf 1022407286104293408) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 892971) (lf 7010501426313609642016) (lf 892971) (lf 892971))) (node (node (lf 11476770955) (lf 918829990421299246) (lf 11476770955) (lf 11476770955)) (node (lf 34637904994319) (lf 8043744286519220420662) (lf 34637904994319) (lf 34637904994319)) (node (lf 12249124504285601153092) (lf 1044959921408114758) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16175194289) (lf 120958090969136) (lf 16175194289) (lf 16175194289))) (node (node (lf 12147957909) (lf 963872583899070522) (lf 12147957909) (lf 12147957909)) (node (lf 93091568025198314593222676) (lf 1080983764853276750) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1549291054346862616) (lf 7010456380421731205134) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 68726792364093)) (node (node (lf 14832377997) (lf 1135024762163740677) (lf 14832377997) (lf 14832377997)) (node (lf 105015911211163) (lf 9372081028500401651824) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321433) (lf 6493947550754970746902) (lf 15101321433) (lf 15101321433)) (lf 3359023))) (node (node (node (lf 1597603) (lf 3211625) (lf 1597603) (lf 1597603)) (node (lf 3825541157) (lf 102266661453876) (lf 3825541157) (lf 3825541157)) (node (lf 918844288368394372) (lf 1022418281489170468) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1958059) (lf 8117414157129253093408) (lf 1958059) (lf 1958059))) (node (node (lf 1187981) (lf 1080959575597105157) (lf 1187981) (lf 1187981)) (node (lf 105015105904783) (lf 125356808634426) (lf 105015105904783) (lf 105015105904783)) (node (lf 15101173961) (lf 6493893502061884063756) (lf 15101173961) (lf 15101173961)) (node (lf 111830139851395718072385586) (lf 118759872987196) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214797335) (lf 1080976069681348684) (lf 2214797335) (lf 2214797335)) (node (lf 9002857884217955877012) (lf 126458467762266) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610379350171) (lf 7010510423617259749390) (lf 122610379350171) (lf 122610379350171)) (lf 14093884496544902529086)) (node (node (lf 4228128791) (lf 1135032459483644004) (lf 4228128791) (lf 4228128791)) (node (lf 16980091067) (lf 1022399588314824718) (lf 16980091067) (lf 16980091067)) (node (lf 107598678076773038304280644) (lf 91269531746326) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440955))) (node (node (node (lf 1171591) (lf 3424627) (lf 1171591) (lf 1171591)) (node (lf 3959808043) (lf 125356405981236) (lf 3959808043) (lf 3959808043)) (node (lf 1035945575462789254) (lf 1044959919260631078) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16175177933) (lf 8560280130087163756576) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214731789) (lf 981883683739484212) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914795094032) (lf 9298239979323086733370) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698602707) (lf 8117288045344570212364) (lf 14698602707) (lf 14698602707)) (node (lf 2072821) (lf 8117459212916736180292) (lf 2072821) (lf 2072821))) (node (node (lf 12416458905) (lf 138547525812302) (lf 12416458905) (lf 12416458905)) (node (lf 105015642841239) (lf 138554572243056) (lf 105015642841239) (lf 105015642841239)) (node (lf 1567320846287716428) (lf 104463134605326) (lf 1567320846287716428) (lf 1567320846287716428)) (lf 3293449)) (node (node (lf 15100813457) (lf 8855247898978539700270) (lf 15100813457) (lf 15100813457)) (node (lf 1040447) (lf 1022407285298987028) (lf 1040447) (lf 1040447)) (node (lf 131407277777095) (lf 8117459187627968741398) (lf 131407277777095) (lf 131407277777095)) (lf 3342661))) (node (node (node (lf 1253509) (lf 3408255) (lf 1253509) (lf 1253509)) (node (lf 11879620749) (lf 9372080995515052818484) (lf 11879620749) (lf 11879620749)) (node (lf 1777865) (lf 1130512370738184252) (lf 1777865) (lf 1777865)) (node (lf 8523735119) (lf 103365233573926) (lf 8523735119) (lf 8523735119))) (node (node (lf 10134659219) (lf 12214919222) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 8412697194487219961932) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 14899314700) (lf 122610110881943) (lf 122610110881943)) (node (lf 16376463576) (lf 14899970140) (lf 16376463576) (lf 16376463576))) (node (node (lf 120409073868939) (lf 15436144742) (lf 120409073868939) (lf 120409073868939)) (node (lf 12416639145) (lf 9371954915616207143002) (lf 12416639145) (lf 12416639145)) (node (lf 1144037465621479638) (lf 7969714097152671875092) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3211543)) (node (node (lf 125905424130211) (lf 1035923578652573742) (lf 125905424130211) (lf 125905424130211)) (node (lf 139650796044470) (lf 1022413882503069718) (lf 139650796044470) (lf 139650796044470)) (node (lf 15638257893) (lf 87971265249306) (lf 15638257893) (lf 15638257893)) (lf 3539279)))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 9298185929530488422446) (lf 127005875364007) (lf 127005875364007)) (node (lf 14161584323) (lf 1022420480244023328) (lf 14161584323) (lf 14161584323)) (node (lf 811083) (lf 7231871362397781671968) (lf 811083) (lf 811083))) (node (node (lf 13624270987) (lf 11677319173) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 9298194941127789690934) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249124504285601103884) (lf 124809469689944) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175145137) (lf 999902483717783608) (lf 16175145137) (lf 16175145137))) (node (node (lf 3691175955) (lf 1035930177802911802) (lf 3691175955) (lf 3691175955)) (node (lf 103915996995749) (lf 1135032458745249870) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564384921) (lf 999883789201260558) (lf 14564384921) (lf 14564384921)) (lf 14020088513050138345532)) (node (node (lf 14832607381) (lf 1026940570868416602) (lf 14832607381) (lf 14832607381)) (node (lf 9224218816401005428890) (lf 1022401787203895308) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709890961569) (lf 8117261029244364079126) (lf 123709890961569) (lf 123709890961569)) (lf 3506479))) (node (node (node (lf 172037) (lf 3391851) (lf 172037) (lf 172037)) (node (lf 7046897705) (lf 9297996781644673400884) (lf 7046897705) (lf 7046897705)) (node (lf 1630279) (lf 1022435873675477028) (lf 1630279) (lf 1630279)) (node (lf 2056363) (lf 7969849211738563002400) (lf 2056363) (lf 2056363))) (node (node (lf 5301739535) (lf 1135002772669693998) (lf 5301739535) (lf 5301739535)) (node (lf 7010555477762724118670) (lf 139650460008506) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16174915729) (lf 78074720927756) (lf 16174915729) (lf 16174915729)) (node (lf 2007219) (lf 127555966140476) (lf 2007219) (lf 2007219))) (node (node (lf 3825410069) (lf 1144026464464650316) (lf 3825410069) (lf 3825410069)) (node (lf 34638307581975) (lf 125359358771296) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 8117360104038119899150) (lf 122610245001371) (lf 122610245001371)) (lf 140204511576254)) (node (node (lf 4228079631) (lf 1135033558995271782) (lf 4228079631) (lf 4228079631)) (node (lf 16980091061) (lf 1022408384407977998) (lf 16980091061) (lf 16980091061)) (node (lf 134705812644005) (lf 96767089967126) (lf 134705812644005) (lf 134705812644005)) (lf 3244349))) (node (node (node (lf 204817) (lf 3449251) (lf 204817) (lf 204817)) (node (lf 1532075) (lf 139650057355316) (lf 1532075) (lf 1532075)) (node (lf 5973286983) (lf 1022425978875985968) (lf 5973286983) (lf 5973286983)) (node (lf 1941733) (lf 7010510435711887654948) (lf 1941733) (lf 1941733))) (node (node (lf 10805715087) (lf 1035926879268028468) (lf 10805715087) (lf 10805715087)) (node (lf 132503030849705) (lf 1080976068271784012) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698569875) (lf 90169349013516) (lf 14698569875) (lf 14698569875)) (node (lf 16980549813) (lf 999920076709396548) (lf 16980549813) (lf 16980549813))) (node (node (lf 1269787) (lf 14362402902) (lf 1269787) (lf 1269787)) (node (lf 855785096552530070) (lf 8412697199984778100822) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 15101305051) (lf 108861181181966) (lf 15101305051) (lf 15101305051)) (lf 3244301)) (node (node (lf 2886000675) (lf 819750794927980590) (lf 2886000675) (lf 2886000675)) (node (lf 4228341807) (lf 1022420479438716948) (lf 4228341807) (lf 4228341807)) (node (lf 1071984270166999206) (lf 999920073622388758) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3293511))) (node (node (node (lf 1384593) (lf 3539327) (lf 1384593) (lf 1384593)) (node (lf 15906250893) (lf 112162400469046) (lf 15906250893) (lf 15906250893)) (node (lf 5302231115) (lf 15235252284) (lf 5302231115) (lf 5302231115)) (node (lf 17114734831) (lf 118758396592166) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403111059) (lf 1035927978779656246) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 9298194953222417596492) (lf 12550824099) (lf 12550824099)) (node (lf 122609976533143) (lf 5903633721598635327502) (lf 122609976533143) (lf 122609976533143)) (lf 15571026104)) (node (node (lf 12684894363) (lf 16912449541) (lf 12684894363) (lf 12684894363)) (node (lf 833265998702641304) (lf 9372081016405773746266) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 139653010940118) (lf 96766955749396) (lf 139653010940118) (lf 139653010940118)) (lf 3408159)) (node (node (lf 12148088997) (lf 119858445107246) (lf 12148088997) (lf 12148088997)) (node (lf 4228358201) (lf 1022438071759241238) (lf 4228358201) (lf 4228358201)) (node (lf 15638257865) (lf 96767358402586) (lf 15638257865) (lf 15638257865)) (lf 3178841)))) (node (node (node (node (lf 1204359) (lf 3424613) (lf 1204359) (lf 1204359)) (node (lf 8486322024707362447494) (lf 9372080992216517935150) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8338874188302428700867) (lf 1022435873407041568) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958125) (lf 8117360113933724549152) (lf 1958125) (lf 1958125))) (node (node (lf 1155085) (lf 963865986829303854) (lf 1155085) (lf 1155085)) (node (lf 105015240155307) (lf 9298077849736501100602) (lf 105015240155307) (lf 105015240155307)) (node (lf 15906480325) (lf 1044959922884509788) (lf 15906480325) (lf 15906480325)) (node (lf 958547) (lf 14899675192) (lf 958547) (lf 958547))) (node (node (lf 118209782161559) (lf 1135009369739460666) (lf 118209782161559) (lf 118209782161559)) (node (lf 101716973625493) (lf 123159664394326) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 6789122473134578204686) (lf 1794139) (lf 1794139)) (lf 1139548161054703804)) (node (node (lf 990895282853200020) (lf 1135026961187028999) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 8389107771) (lf 1022413881831981068) (lf 8389107771) (lf 8389107771)) (node (lf 827491) (lf 7010483406417541988374) (lf 827491) (lf 827491)) (lf 3424565))) (node (node (node (lf 1220741) (lf 3408241) (lf 1220741) (lf 1220741)) (node (lf 15637749927) (lf 8855355988668131672116) (lf 15637749927) (lf 15637749927)) (node (lf 56630151012419) (lf 16845668388) (lf 56630151012419) (lf 56630151012419)) (node (lf 7584194661) (lf 104464342564896) (lf 7584194661) (lf 7584194661))) (node (node (lf 783705509597364358) (lf 837768495663366196) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8781505959783715618958) (lf 9298122885732774887482) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123158994157712) (lf 6789077436038792790028) (lf 123158994157712) (lf 123158994157712)) (node (lf 1859795) (lf 108864402407486) (lf 1859795) (lf 1859795))) (node (node (lf 5973155865) (lf 119855827861582) (lf 5973155865) (lf 5973155865)) (node (lf 93696104730989123407757334) (lf 139653010145376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224362949183415074970) (lf 8117396132835138928654) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3416479)) (node (node (lf 1288063580436086798) (lf 1144046255204073477) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 4228341807) (lf 1022435872199081998) (lf 4228341807) (lf 4228341807)) (node (lf 8707908163813707907236) (lf 8117414151631694954518) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3440961))) (node (node (node (lf 598057) (lf 3391869) (lf 598057) (lf 598057)) (node (lf 11745452171) (lf 8855419039062914973748) (lf 11745452171) (lf 11745452171)) (node (lf 7047159881) (lf 15235153968) (lf 7047159881) (lf 7047159881)) (node (lf 1957999) (lf 104464611000356) (lf 1957999) (lf 1957999))) (node (node (lf 1187981) (lf 1135006071204577332) (lf 1187981) (lf 1187981)) (node (lf 1080961229026295952) (lf 123158993305676) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12618104419557713788998) (lf 96766418878476) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8523800631) (lf 999920076843614278) (lf 8523800631) (lf 8523800631))) (node (node (lf 6107389979) (lf 15033475168) (lf 6107389979) (lf 6107389979)) (node (lf 1515577) (lf 8855446079352376918102) (lf 1515577) (lf 1515577)) (node (lf 15101305037) (lf 14899331086) (lf 15101305037) (lf 15101305037)) (lf 3211535)) (node (node (lf 12013854883) (lf 9371783754641110941742) (lf 12013854883) (lf 12013854883)) (node (lf 8523341879) (lf 1022435872601735188) (lf 8523341879) (lf 8523341879)) (node (lf 62129454243941) (lf 14899396630) (lf 62129454243941) (lf 62129454243941)) (lf 3440973))) (node (node (node (lf 1646761) (lf 138547525812229) (lf 1646761) (lf 1646761)) (node (lf 1062952877965000868) (lf 117659958689846) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 14698520779) (lf 1044959920871243838) (lf 14698520779) (lf 14698520779)) (node (lf 17114718383) (lf 999900284157624368) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161240211) (lf 1135007169977434119) (lf 14161240211) (lf 14161240211)) (node (lf 29140480991253) (lf 15033172046) (lf 29140480991253) (lf 29140480991253)) (node (lf 999917878962077846) (lf 7010438366023221690382) (lf 999917878962077846) (lf 999917878962077846)) (lf 1007707)) (node (node (lf 14832328853) (lf 17046683653) (lf 14832328853) (lf 14832328853)) (node (lf 94905178124558541550665754) (lf 9298194964217533874272) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 193520556802136) (lf 8560145015501272629268) (lf 193520556802136) (lf 193520556802136)) (lf 3195173)) (node (node (lf 1368103) (lf 131953073193006) (lf 1368103) (lf 1368103)) (node (lf 4228325409) (lf 15234940950) (lf 4228325409) (lf 4228325409)) (node (lf 15638241449) (lf 999903581216161818) (lf 15638241449) (lf 15638241449)) (lf 3342681)))) (node (node (node (node (lf 1335435) (lf 3424615) (lf 1335435) (lf 1335435)) (node (lf 3288670247) (lf 8486322028001467220020) (lf 3288670247) (lf 3288670247)) (node (lf 11953940559313576148996) (lf 15235022880) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941675) (lf 7969822190140798730272) (lf 1941675) (lf 1941675))) (node (node (lf 1207006482650996740) (lf 1026916379263352837) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 105015240155279) (lf 1135009369000886330) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854107422429315212) (lf 2056414) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974899) (lf 104466221613116) (lf 974899) (lf 974899))) (node (node (lf 963870386017198214) (lf 13691314252) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 6936804533563976614036) (lf 138552827412566) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 104576584816600607743361050) (lf 8117288046444081840142) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1720444884832141422)) (node (node (lf 2214813719) (lf 1135030260460388448) (lf 2214813719) (lf 2214813719)) (node (lf 12685107381) (lf 124809469067276) (lf 12685107381) (lf 12685107381)) (node (lf 1859779) (lf 999887088273063958) (lf 1859779) (lf 1859779)) (lf 3473719))) (node (node (node (lf 122887) (lf 3506545) (lf 122887) (lf 122887)) (node (lf 12416589993) (lf 1135006070466002996) (lf 12416589993) (lf 12416589993)) (node (lf 127008023044291) (lf 1022421580158320678) (lf 127008023044291) (lf 127008023044291)) (node (lf 7315693645) (lf 108862389141536) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187857) (lf 12080685108) (lf 1187857) (lf 1187857)) (node (lf 3288719377) (lf 8855446063959214129210) (lf 3288719377) (lf 3288719377)) (node (lf 1080987069563076752) (lf 6493974566855176880140) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 2007157) (lf 999920076306743358) (lf 2007157) (lf 2007157))) (node (node (lf 14563877015) (lf 126452897726542) (lf 14563877015) (lf 14563877015)) (node (lf 101717107957911) (lf 139653278580836) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057755) (lf 103363622961166) (lf 68725987057755) (lf 68725987057755)) (lf 3178761)) (node (node (lf 270353) (lf 7527082325669036064814) (lf 270353) (lf 270353)) (node (lf 516151) (lf 15234875406) (lf 516151) (lf 516151)) (node (lf 57731273252903) (lf 8560145016600784257046) (lf 57731273252903) (lf 57731273252903)) (lf 3547567))) (node (node (node (lf 1253511) (lf 3506557) (lf 1253511) (lf 1253511)) (node (lf 11879669901) (lf 9298185932829023305780) (lf 11879669901) (lf 11879669901)) (node (lf 15638012103) (lf 15235219512) (lf 15638012103) (lf 15638012103)) (node (lf 7584210991) (lf 8117360117232259432486) (lf 7584210991) (lf 7584210991))) (node (node (lf 1204243) (lf 837769595309211702) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 138552156323916) (lf 3959873587) (lf 3959873587)) (node (lf 122610110882003) (lf 104463000387596) (lf 122610110882003) (lf 122610110882003)) (node (lf 16443580633) (lf 120960775323736) (lf 16443580633) (lf 16443580633))) (node (node (lf 12550627467) (lf 15301640199) (lf 12550627467) (lf 12550627467)) (node (lf 3825639449) (lf 9298194958719975735382) (lf 3825639449) (lf 3825639449)) (node (lf 123710025195735) (lf 82473304375316) (lf 123710025195735) (lf 123710025195735)) (lf 3277077)) (node (node (lf 10773132748219717271556) (lf 8855355985369596788782) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 140200551866543) (lf 16845537300) (lf 140200551866543) (lf 140200551866543)) (node (lf 13282128667113555558440) (lf 7010483408616565243930) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3408207))) (node (node (node (lf 1812045835) (lf 819750798618968110) (lf 1812045835) (lf 1812045835)) (node (lf 1062952877964951692) (lf 126456051843126) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 981896882577490058) (lf 15235317828) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1657386792662171696) (lf 104465416306736) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1243006692703223812) (lf 102263641718842) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 33538661720085) (lf 16912449614) (lf 33538661720085) (lf 33538661720085)) (node (lf 12691792317210438467608) (lf 82472901722126) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 2056411)) (node (node (lf 10805747853) (lf 1026938371710943318) (lf 10805747853) (lf 10805747853)) (node (lf 105016045559979) (lf 9371981942711529554020) (lf 105016045559979) (lf 105016045559979)) (node (lf 1585320401323098144) (lf 108861583835156) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3162407)) (node (node (lf 88858040197222780681601030) (lf 8855401021365870575662) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4094042145) (lf 1022420479841370138) (lf 4094042145) (lf 4094042145)) (node (lf 909421) (lf 120956614574106) (lf 909421) (lf 909421)) (lf 3473755))))))
set_option maxRecDepth 524288 in
private def p30712 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x141c7cdc0591f361fca835cc950dfe326c2ba9069964a2cbc2a084ab15b1419e3478776a0cb0b5403c4777a0c21bf431186a90cf21a44373823f01ba119c0a5906319460b341358265174630dc016822920ca178c41388530eee07940f082f5039a0dbc62583411eea31ec1e288a0a0cb114422a8c8b1902013401d80789ecb1bf47b24779909a1de2831c9a9135601e2830c6b10c461aa42f9869104ca16d282fc0d300f1417677d8402a0b7052c03c5059859a415e33882b4a0970de48258520a0ab131c2098440a0a7409429b8633099e13341289051849a00a2827c0db039201d425e4f05874a3c12826c2f105de3f5a7f7c6fd0cee3fba825c7ad0f7e200a824c6fd0ce61cb219cc6dd0671411e06c81c88fd3213c3f4504590221f92821c14b047e410606e8078a07f1efc3d6503d8f3e208641e88209f6b18547da87a89f631be41e68fb0a077218c3d190398dea1c8434f8374a06f3cec42a50358cfa0aec15850338df20ed47d84f4b8df20ee40ab87f906ee184c7a550318df2055c28e47f987723bf239ec7f903821cf4817c8090af540b67e78632a057216440547dd90ca1f727dbc5991f6d40a636986610e3d409e06880b8a04b18a435b85368673044419c5023887217027e8c80f1fa140862eb867ca03f1c04779838f1dea0bbc1788fda8edb21443b6501d9f360162779c7010c62096412d8ef2905f20bc42c87dea037196c80150198cb61c7a418c8310c29405e337872aa02b04446eb4fd98e021aec17782f11fb214e2809c7010a661aec1c847378e6e215a7e3c6f708e219047e350118d82403e39e88550e15403612a8632a0171ae417782f11fae18ca801c6f7101e400c7e850058caa4012804c7b3080d401e12783a5200b02ac13d50038ff21c7c39e869310aa1c22800c8650ff13f4637b851d0a36182c7e847258dea1c927ffc70104b6059c1c74ffd838215ea7fdc6670e493fe642b88590f693cde2bd8f370fb93fde36b8722901f1bcc43188670e7a1cdc42a87fb1fed1ce639c880e9fef147428d86050d2e1c227fac0ef02413fce3c88ff18dea1b4c33087208b8b16642e24fef87be1cb27f6c3e10e593fae11b82310b693fa62ce85a1042520b639e882d0c293f9e30a885510ca20b27f2c4ab08fd200639c88009fc719042a08fe18dea3f7c3848f2990aa1cf43fc88631e513f7e23986670dea1a4c34b871f097614627eec8590ff53f6e23e8fd988f600a27ebc47908ea00a225dc4bb0ff53f56049841501ee00a27e9cfbb10d13f4634e871e9f9f167c2d080289f9b1b5438f47d9907a1f627e5c85710b220da7e4cef910693f1e43387370ff6218c39e88550a821c2434b85189f8b196c7e1c6f50e413f062cd864f1ef13efe05582788f233e94431473b8e761e427dec5c30f171e2c7ddc84f103d3ee61d283889e033c0430a4fb7887217127dac83d10613ece055827c9f630b7c1ba4faf8c26128a7d6c13f02311c7e37a871e9f57091c160828c9f53130c23985209f4f1fe47d2c86510a93e8e41e878c9f43084433a82149f3f039c0844f9d8096084433a8f569f3720cc3a24f9985da1af4079834e9f2f102c2214f95807208c40e881f486530d0c1b7431f863e1abc1944f93809608cc14d82109f23131c29940eb81da03ac35e4f8f85c60e227c6c2e1069d3e2e22d84b89f13137c35e4f87806e050c03c4f6b8b92117c7b54f858b3a172c3194f838d960c8a7bec04d1ef93e067bc86330dfe05a27bfc233046209da7bec41108813dee22d84469ef31c0412786329c07087c1128e029ed7012c7b54f7786820a6c1f14f75809608d403c4f7387c619dc1f34f718a5e18ca7b7c24b0caa3db623b86329ed7085401384449ed3116c25e4f67809a117c03c4f658e020f9a7b1c6fd0d793d8636583269ebf05ac0b783269ebb05fc0c283269eb7214c3bb4f5784623d5a7acc14703913d5e02581d104291f2642887c89eab129c03c4f538f4a21643b74f518de63d3c28e83770ff21a6439e88550e213d3e37987a30f561cf439c88551002146c28e86970c0a1c427a6c3cf016606d27a5c6a50a3d3d26127827d02f60e3a7a3c6fb0c961b3438b4f458dea1b5c1eb87269e8711a403c484390aa1cf43d1884306ea18443534f418c02181c35383751e7f211c42787a69e7b01b428a4f3b90ca1e8a79cc6f505be1b5c1bd8f110e4115de79085769e6f219440444bb8e6e219a25ac4b500e212ea778cef10a713cd643188670e7a1cdc42a87a50e1a1a6478c4f3386b21012798c2e3064d3cbe37d865307621b1c38b4f2d8b3616ca795c6ff08ee14da794c6f50cce11cc38f869d0a313c9e43784070f7b1cec3de4f2588c61b9a791c15706f53c8677c88089e3f04440d94f1d8d8e3c6e37d86530e353c66387860706e93c5e21180289e2b1c04127838e9e271bd47894f0d8dea3c3439e88551e121e9439b88671e271c8c39286930bfe1c2a784c3770d323c22788c8671e1f21643d24f0d8dea1e8c43183770d3e1c8a785c2dd06e93c261bc86070e153c1e37a87f90ff61cf439b885510ce1c242ff871e9e0b093c1c64f0385d20faa780c859105d3bfe20584590d9210aa77ec6f702ae0de277dc7b31df321944314ef78e7221b277ac5370d760e3a779c5371de3133426780289ddf167433a820f0ba53bb623784390941) (ReplayFast.packedGroup 6 0x26842f4907b10530bdc0fb82bb051920661cd86f3006e00e480b908300560ecc485824705ba0dd43d187ad10ca1efc3d988031032266c0e08d69080a0bf4704481980ce0194034806b0ac2158c4c6897f1276055c7d442f78bd219b4348402b87ba420a000c97105ee312c4848d610c7a165c36186f3006e00d40158039007619e41cd8d7d1c1239646b68ccf0e1604b4063885d10ae20f442c88190f6a16a42ea845521020aec201835d0bc220a4415884d100e1d3c3a3809900020162484c62312e20bdc6258979202e0e6c31e85970d861bcc48485d518412426497866f00ca00dc01a806b210209743198d831fca065424884b685ef25c431182f7210618f436186f3073630f448489490bd226c4451890f078a19a47d2c2471d371c2c7d2903a92930e6c379803b1292358474d4949a1020aec84188b112320edc4a44e9b9d8a169475847e3907a1f8a61ec39b210618f436189091afa22c448c8c3d076e42042ea84829afb3fcc6b0c3c50776220a61ec39b0c7a165c379803b116224641db9095090609742d28e9a92130ba41278fb891370f1c7f942f792e218f436186f3076635f42f482f711460e6c625909b121d0bde02d8d7d0baa0ecc4b8863d0d861bcc0328037006a0034311839b1fe6312c2419017016e24bc4848631187a065429d85830e22215442b886510b21e8c3da82f719d635840d08d6885ef0e6c37982fd05ee226c0e08404987b019401a800f001a00ec035816902fa158424f84b6921300d401c8c3c9137242444d824706e9360e007800d0a5e05a2497c037006a003c006819d0326204e2938168890718f42cb86c30de600d401d89191f6a22c412382dd06ea11b43d18865102621542d387110a76120c24f892e9afb25c46be85a521020aec1d9863d006e0e6c36186f32132360a84dc24705ba403e1ba900f0f4535f684082bb076618f401b803b07361b0c3798d7d21331c2c17e909790c21ef42014949923226c4458824705ba0dd483d87a903ee20f44a4878d0cd60a327f9c6f31fe61c2a84acfb508da424e34386329fcb003400985611fc93ed648c88b1048e0b741ba86651f69421e36590869cc707f41ac8e62a12340f4845508f85c60e84193508d806a00e4166824b04f1422e16d8359066542267d187a89e7f3cfc3535087806e00e417090869f7b199436d81fd1f7a0a423c3c8650f0d421e1b28324a10b0874623507580b241d404f4c4b806a00e41278c4aa10719bc3965081806a00e4348862704f141fe33882cd0d2141f680b904909ca0d04377507b8cda173a64acf3b0f65322e28486e69903166c640481f903e213c3f04c818d9217cc2d94c4b874a09f2378c1c11c99188e311803500721bc43178c3d8d1e09e261bc83d10311d0e426874300b12ce602c8b3903bd30862d4870b17f3205c427885a974704f403c49a78536084a45cc36900f11d964288764908b144c03c4777828e22e235ac859108a1a9a311c7770de2269c5d186a90d6a1bac34785e90bf6168c62c8c950c4601e47c3812306da051c09e836917be30845fc802f01c2032c0208c4b187a08547ca8027186e10ac1128c8108a61d163a2805898971bf438083e507f231ea311cc9518b21acc31786230092011c025804d17f22f0462582b3191613d414284d5112d41e663080ff20ef1fc43adc8530eb52e8e4d387770de21ad406b80db096612bc5d14c6188a6141a5d1c5a3192a30846308ba2a0eb1d343a04c618dfe10b42ae8c81193612142ba8ad68d6b1a3c37286b501b6318483a8c58a0e714fc83946b58dca1a3c2fd8c6118b21ad403c814920eb100461050738a822b5a35ac623008e18bc02582b300921ad41a88c6118b22fe45e08c4b065a0a14440507196562cd429e8adea0d7144c830c4b300f1328e16e82df144131b619a88690f3b213c3ce4c678d8a211e42788470d4d30f637e862f0c461c044c7c3e70561244641087a88e9b214c3a6490d829222e606c80788de31ddc4d386b10c461aa434886e9131e08fc06e86f1121a01e47ba804d0b9e22e44d746f18de2243601c803b194630dc2d28c808de3037435486e9047e0aec4c780791eea188c35885cf009a1b0431e86a90dd20d5c37e86f10e0222e448889b3072e0eec2018ff90e1522e66518c4b0b7e322a3bbc9a70d62188c354877720c224342f986910b661ba42da823f01ba00ec03c8f75187a1c04638839b072e07cc45c4c3d8c461ac42e7804d0e0226bc48b8c3d072a07cc46b4c3d98da30f42df8c66921b269c311906b121a419611f85fb0d21269e35485f9134b119c373490da0c21ddc3179065121a26944d3906900f124363808c7118b20e5c1ff890d12163084837c0db00f1419683087770e0241bc6388397121a242c832506fa0c226944d39064a0d71ddc35486e918e231841fd868f18b141a6053827aa0c31ddc38086a9131e31c483086eb18c205241fe8c20a0c317cc1b6906115860e5452f506186da17cc79ac39b072e28aa4c7c6a90dce052c37447778eee418479a8b3c8eef1aa43bb86e918c21a3c2008c58931b263c4c68078a0cf01640f08b399eb61d023bbc7770dca17a48308b3d20ce2ce479acc2103121bfc64d8f350a7e41a279ac6ff16492ce662c83930dfa1bc4380906b0a762a9c59f8b3907f23cd47f847458e8a03fc419875ea0db)) (q (ReplayFast.packedGroup 6 0x146a28fc6f70a3d16a62cb85a88b57165c2d54d61809a3582667c047199d3eb60248faca0231bf4841500f808e409a803c59d20f53fd632a90068c471bec3114feb809a4152782c7011e093fa612590589fcb1bf480b4f9d84623e727d0c04b1f413ee62cd8fea9f3f00dc7cf4f97809a3e5a7dac0491fe93ea63338fcc9f231bfc7c84f8f8e023e3a7b5c2371ed5084602582108427012c10942158096085210cc04b043111160268444889301342244443809a110a220c04d0881111e02684468e5f1bf4397472d8dfa1cb2395c6fd0e551cc637e8730842f012c10b45358dfe14d2299c6ff0a650e4638083908a731bfc29c45318dfe14c229bc6ff0a6d076e2d081da882f167c20b40bd808e02f22e9c59d0ba5046e024811a823b012408e41218092048208fc049023d02ee02380ba816f011c05b40b9808e02e2084c0370211046602481188b6b166c2da45b98b3616e22e8c59d0ba1173e2ce85ce8b9b16742e641f5807207d2214c03b0851109e01d8426885700ec215442d807610b21c4c70107110e2e380838a871b1c041c6438f8e020e3a2dbc59b0b6d16ee2cd85ba8e371bec38d47198df61c6238bc6fb0e2d1c5637d87149afb011c6be4c2b8de630aa4d4c6f31351228601c88a09903190c6404fa58c924232798c6ff20493bfe0258fe8905f00ec77f4615905e1852399c73300153c2e05b808d1df7023c3194ef7888a167c20986bc9dcb1af407c8e5c9d3718ac12d82590d7a39a626484cb005139763158e5c9cc704c401990789cbb18a404a8fce9cb338ac74884011cf9393e25b856108fd3826012801d08fd378e20a847f003a13426c1c583096d1f9633085c28e4f1bd433384a30e4e3bdc3f24d7d81a6333a6b6c24b01a6035c1598f5704f1358620884429a131aac3734ccf811e02e2639c25507b60ad2625c04700960aca3c6c59d041e1e32615c6f70df22af2610c6c90b3616d4374823b11892dbe36485f30dcd26a637b86f516dd23b6476897f809a13da4a4c46f094524ee74b84011c9924be6a382851cd522c61b488b092333b9472e85a51d9d24461b4811706a116ce3648f250b6522de08b88b6921f13cc485c6ad0dd523ee3348661142523be12783a502da09ea476c4f709e6104c22148cf882211ec4678570908b144442248dd827e04f437548cf8a1e13d2466c6af118b1b9c374814b06dd22de28784f691630d9c03c48a38bf60d9c37448a180c200640fa48918092012c1aa48839bc636740d58d1e90ff166433286db10fd215e815885690ff07f42e148638de63a6a3d2c6ad09c61baa390c6c10c7a1c2e379870a86ff16743c6405b8b060652000d08d12e200ec64086230002312c1bf859d00b60f8c84188b11ac231e202dc06700ca003402d9087119a21ec45b88cf0c7a1b041db88d9202e02dc462887f03910dfe1bf88908907070460f437f92e20e6c62580010b3a00ec64080390c460dfc8418721136224641db8c2b18e626a42d284828e430f1463c437f800218ac01c8035189625c41cd827905761b0c379803b190200dc1d98bdd186a0bf420187b510b2215c3d2870b0f4618f44854013806e00e45e78c2905fa316a008c035007209f2000c9710076320431180010026312c38e805b002201a46b088cf210e08441f2878d1cd60dfc4508883114618f436083971fe50dfe1bf8397121e07f446e437f8cd21bcc1bf86d703fa1c844d088630c7a4042467cd610de6233443d88b70c7a1b0433483971f49232e1cf80370072231e3658f3086ff23b436088ee80270dfc02d80690022004c108878d007632044a488b180b601a40088211007200ec47d88b1135226c41f28919077a165c33286db03fa39a47278397048e169481989110b850dfe033806506fe24bc463437f918e420c80b866f06fd231e01b803911b21b2c84740138076320484388cd11b218f43609017210600ac1d9801312762312009c66f00b6004c03585e90b9e173483e8440918b22dc1cb800d00ca016c05b887b0de60044034821310fe232c0e0870b1a46215c42c87b51c260a14203487f919e22dc007800d00b6004c03585610ac6231c0b48445118a22ec0ab80b308723422000c9710076320402d801100d20004108878d12fe21fc6104c3d9df61012610c71d00ce0bd4034836f07ca1b0c1cd8d6111de266e1ac8e9290ff019c17a806906de1b0c1cd899b114221fc451863d07823fca4cdc39b0d860f144778359074a3a42477c8ed11de18f47f9497f80b601a4008800104221e3403382f506de188c625894911f60f9445889b1077a398a4a4c3e32105206612390328e1b1bcc38647a3848e3c2a1bfc037006a0034009881907020dfc0ca86330a4a1e8a40cc037006a0034009819d0326149c1c386330f47124423f478d8bd241ea000c2f512e21bcc01d8c810002206462587a31142242c79a8d610f191e8e0dd89710c7a1b0c379803500720e6c6b08d7d0e16215442b886510b21e8c3da8407057609e417b82451e16243a40cc623000224ec01d8c811352188c00088191277019c032892fa02e24262c581c884bb0974319481992e20e6c625863d0d861bcc4588919048e0b741db900e800325c4379803b1902188c00088a1073620644d483c50f1a312c485478d8cd200ec640824705ba0dd43d487ad107a1efc3c6886f1fe2) (ReplayFast.packedGroup 6 0x158c2ab83bf226a2b3c28c87fd10021e7442f8747146e1c2435f916d22e91d1e42f86f305b60e6c36187110c0219045728746946f190451b83a105c62bb28bac6930d320cd40888b1c95db18d4320863d15da07cc776514987423e3a817c3a12291402e805902e95cb1b745724f3387363cca8b9d07d0e1a0e6c51b500b8aba053c380896b12da0e9412786551e0a0e3c394900aa2e308e416b516f88e619ac252516d86ae1baa8b5c17d072140be540853b205d45a61ab912d8d961baa817cfef22ce1ffc3f1902f03822c2c8998a08a05f459c817912ca2cf14742398afca05f4004817512d961644b4504438387061af28a7c2df0796453a854c6d12151459638487910e45458e16f912ea2c302cc252515f9d360e3a879c6c921e54576313839102fa0e228adc083005145660598850a2af1b0c5255155821606ac27a842f0949454e3338f44a2730b7c89c50a58c8242928a8c1390231453e4018801207e21b4424860d1e8945360f985b4a2971b6c0fe887f207b40f4199514985c60e2a8a3c3cb159145164078722959f11cc2388acea25b0f54896503182ae0dec3099030a2871b0c3865141816619ac147513f85763fd289ec2df067144ee059866b129144e616d8a2ca26f18c413d513589862c72899c473016619ac251513185be0dda897cf4f06ed44b623980b30a3a06d43b98802a05b08d410b41678d5e1cb4313838882cb059c0b28387205944ae0b183e6a253184c29051279f4e1472892c06d097d448e1718322a2430f1c7fd4f15874a3c5288fc13b023144563338ffb222a252288ec1f32237193c2dd511982c6407a2bcc7231e4215e288bc24f071144560d4857aa22711dc2a88536a2230b8c35e510f8e1a215c2bc510d871e09541f5510b900221b4391510990ce1cdc38451078c7a1b043845105811a02f2881c24f1f1d44060f48276a1ff051c03c504b88ee412a87ec40f084d43ee339872a9e0f3c1c28c86050c161c243c8871ea1f30f1c39150f78baa1b9a87ac5d5085e1732879c5e71f7143ae0598d469f7317342e886170cea3ee48758210a1e31e4438550ef8cea1732876c0d3056943ae0e885b4a1d30b741cc90e4a1cf102c22050e58e16438e81b8376a13b17bc87186e68aab155484e50e38ce6117423585cca1c30f1c39250df833e370286ec5590e29436e11b8210a1b3217c38450d782860dba86acfdd0a31434e37390d18d960dba867c41b0f8e0162325c64b0d9b1b3438a50cd9c8638fc26a8da0a19717d42d944258c9a109479650c98d6a219a863c08b016d43160598d4ca18703bc860c13d023141663639058a17f194c38a50bd848617f285dc16305c63c5285cc6c7216f194c38b50b587420e3a859c23f06dd1fb623984c3103a208c7ee90450fda148425281ab09b9135e26b87e90ff942c612a8388a15f429428e50ad87a61eb480b50ab811602f249dc93b1d1142a60f98320a14f370426a8ebca14b3e9c38850a382261d9439a50a1849618ca84fc5591e3542763288714a137022c05c50998cee1caa84ac53d20a5423e366864b2101423616e837aa107070472450818aa61c5283ec54320f7190438450798c82150482a8fa70e1141d606980baa0d706842bd50598ca2156c38a505589861504829c4710a31412e2a58530a07738040cf8dd6a057348c0d38cfea04f07042bc50238d8e1ba27fbc2410bf93fb623985189f7b009408c4fb381de04627bdc4f709e2132c08c4f498abe131c2984f418c7a1c4279cc24706f53c8e0d28e4c9e331f843f484d69e17034405d47338e661cd2784c02d20e93bd637f90529de31be48254eed8e023d226c1c6f31e3135b60238f0a934f0b2c6b64865896241aa42cc6ff1de1180e3018f4090a71bcc78445b38b3616ca428c5991f79213e36c9022909b01347bd484b8e023bd2424c6f91e4520f61e68f389077198c77648338922360a3f2c5990fc900ae37e802a90631bf47f647a38df21e8a415c04b134d1dde11f8776865304f4194481b8caa3eca40ac6f51fed0de637c83788b4f165c2d340fd805e03f22e0c5990b81078601881e083c700c40f141df8062077a20ec0330839106e019841a883f00cc20f409d805a027204cc02d0131026e016809a813f00b404f41138082044a05ac03f0169080602182008407010c10141ff808607fa080c02f0201079601881e481ff00bc07f443b808a10ea391c6f50e45170e2cc85c28fab21643ea481190b220523e6c86510351e6643287988f8b20cc3e2477b90661dea3a8c8330ea11f0e41987cc8f7f21343e14781909a1e023aec84d0eb91e863df87a08ee71efc3b947ed90221fb23edc8110fb51dc64088770902f20f44184807907a20ea3cbc84f0f2d201642788168f631ec440247c78f621f1a3fbc7b10fed1f463d887d08f83201c4154795900e1e523c1c8070f051df6403877c8017214c005477f90a61f02399c8510e651d26428877e8d4f212c353474790921a9a02cc74900b11d063a380588e7f1d0402c47358e7e0162005c735001540960ee85aa8f5b1eb43df886f1f85405e1e9815706ee1a9437a83790c261a7c3068fc30ff7219c42c87fb0a413fee37a8ffa86eb1be41ba437b8df20dea1bbc6f906ed1c2637987088e231bcc388470f8de61c3a28ec6f70a39148637b85208a331bdc28c451b8dee))) (q (q (ReplayFast.packedGroup 6 0x11bc25052918872372a947c55f1f214a361e08fc2a517157c82552899f8618341ba528785d20e22792c42d08ca3c92942c5610e554a0e21c8fa910d64a063f184a0a4ff04446c844d98d321a4c34b86bf0f3a1fa419a84d906ae13ec375527d992a100a93dc6fd24f30b8435e52778cb618ec33d52758baa0aec33e527383a20842938c3d71e3d49be0888da0a4db07cc3278276a4d70524934c0db0391499e1738105064549962eb85a6a4c7042c1a7526186ca3e3292fc6c307321c2a812c419204949760a28514a4b7058c92cc4c722254536327914ca4a7494c09f811b1f5a138c1a39250a4af17ec0008078a4ab0fd4761525381e203cc928c6df0d79077e17e81dea49f0474926c0f301e21af2925c6750561480609f9200a493174c2fe524785de09641c75245889a102407f922b083508062df8200a487193c2da52418e9207fc14080b6a47f16b424b84288b8f171c221523d818e00b402080e10e8948ee34486850c6548a618b8108a0cf1b442dd476b8fa21daa6e4c045008237223cac7410f2a0b1a3e3d2290de117760218031039a419c10087490eea1cd42ee81e08eab1f1c3aa50d388d2119c03b807521a548e606e84bea46f127425f523581ae12f2919c07700e614528b6c07322d948c60a481c8a45f0b5c11f82410ddd48b622f8446a1431954850522b8f8e1d8a914c573244f19e482752259e761ecc20250678062176c2eb9066a44701dc03784bca443175c20e521f831209ea3a1c4510e85487622d84f6a437037425e921980ee0b5a7fccf331ff2485e31c86c3242b0e6c385521385c20d32908c675041e173a3dcc8070f71483e30e863104ed483632986cf8d9e1c6a905c655093d482607a86bca40f038407f47938eba1e4a902c1d303e9480e2c68514800b001404c520189d2046a8ffc6c90b691df619f86bc8ea71df43a951fd8b6210aa8fdc0e301fd47e62778440a3ef1d6c07f47618efa1d823abc74d0ead02d603e80b4a3eb1d3404d51f38106033405c51f18d720d4281cc6f923de205c3d4886b207147be34d86a323db3f0c8f5cf1106e947a611c81f4a3cf0b6c1ac8300a28b14fc8a251e581b23d628f1cb310a7e2c9a8f0c4c709e5477e2618b2aa3bb2fe42d351db8d3e0dd28eccc83188a16fc64851d78686047a2f1c7410f82178a8e8c0f900510a3e123828ea2e7020c05b4b07839a077a51bc3cf048e3d347a98378866f0cdc2a78b33066e154c58385510a4e14ec8d58a371626199c1e381c122af1c94790cf210af528de29d915722e61d1c54083d70dae20548b28867146e1cdc1cd870ca2e74744433873722e546ae1718f14960f0cdc2a98b070a762e1c0e091ab0e7215ea8eac5d50ddd4676380919ca3a7093c1c6516985d245a28e8d191224227a28e7c2150565473609d811e9e6f033c05d476781fa1d6c3b34d1b8356346a19bc33716512c1e19b8b070ac22ca2572c3bf15c92c1e58385510a4e14ec78283df1666070457e8add1e6e27da8dcc35708092c1e19b8b6323722c1a8e5d1bd150146e60e0853b1fde281405991b915d23cde79b913aa3730e941278ff5103608e416b80d901a2348a8d5c53b13be2d228bfc38d0c4e1cb219bc33722fe42e28d3c7510ebd45fe1d88336a2eb0b741ca8376a2db01b416b516987b609541c8513988261342564d01d15912b9608886dd23812b263f98502958b1b1c3734a9d875242e23fcc6c70e2d1d1e17483db22d50cde5a3853b0e8e45d44018801207e217c19b89df15921fe434c8a9582ae469a4efc3c7236d1fe61cb917f0ff10cde572874722ea200442f8803207e1ff43f4879d0b0214ec2b18337150220c42ab89df0c8245b43848699234e2aaa4efca952356277a19bc3bf22c62ad454e84c302221b7426e842f08722b1433985d303ee0ce419b916922711d1e29d91b90e8e0ba45a491c9878e46dc40091c51fa1471e320870e8e8f2b9428b8a810e8e0efc36b87231f8e155c56e51b98a2e1c748ae8746a33f03bc08d516785d20f748dd4ae5968e2b948cf917495cb467c57282e922ce46e48e2c14f1e29470e34e860b0a3146e629d8fd11691459e57283dd22ce0ba40a7824f0721459e8cf853b22cd2b9628b8ae4a33f145c8dc919ea3830d6416d8334a2d709548b590b0a2c70efc0ab9162a37f0d948c551bd85d246ee12783a5071146e638e856ca36f21b442f91b58e4a1c8c2ff91b38d261c228d8c157077246928d7c111066946b60e08f1ea3570e5c8d4c2470ff1469e1cb83b9225d46861ee872ca33f2d248cf91a0a34b0e5c42951a1a2da46828d1c3e30e5946864018773234220c45558b3315fa27dc0e08f4ca34314ec54083bf168e2aac8b1c39722c5467e28b915d0e8e2d1a8cec2e90d7943de27d90f6a3031b2c8c051939006200481f886d2325466e1eb8814a333184c1bd51758a7645d28cbc3d90e4546560ab919387a61c94391860d0d3e0dea8c8c3d92319463e1cc87a2a31b19a4392518b85c23e0a8c4c6cf0e2d20c633b8830a30f1b1c375518585d6084a8c1c3cf048e21228c0c3650dd545fe3038710a2fb0b841b28320a2f7092c13d517984960ad28bbc0c7013d45d68b3916d82ae2aaa8aec3dd05d24574396502f8cee0f7c39847478e8e2d22805c1f3064d2bb61d082e3221a40ba572c56d0e8f14ec540900b0b02) (ReplayFast.packedGroup 6 0x4e262ff860723d94e1e149861309494d8e1ba905ba07e4d8a7c9c5f31ed51f1611f905a8a0304ac20484d5083e1f1428144fd86823e4a02ac4fd00aa14023aac2230b4a07340f0441d80ae014404f875508390aae12b82ab1df54e16069909aa707142427b53818b6207d29bfc481096d4df600d84268b5b185c3138276892f125c2d6842c9e8709047a1537b81260244319537981b612fa9bbc2e500514dd606984b6a6e7191c31944878c8211c42a08486a0df04ec83751118e024442367c55b0d9d4dc678a8f7926df057c0ad8fcea6db0a640688d6ca6d73f2c33f5369858219f22aac6c70aa91e9627b87a509e10ade22d8442855f0adc31382aea6cf166432c882ca6cb179c908536390de1c929b0c8671e1e44c29afc5350a6e131c2b7535d85d242c29abd3570369499631b9264a6b7033c84d5359898e15942985271a33649c49abc77110d94d56357834ea6a718e492f535184a2025241ec24710794d3e33685cca40f0494903534da5fa1af29a5c13d068604629a4c5a51631482607b9208813701f404d534780e601bc0e4409b8182026a9a2c45d00f14d0e37180eaa68319e425a533f81a602e213fc481084d09d613a861f04fd1dae089876b087547de28191f70fe14cf610a8fa10b994cee0128440a673172410a533788b6110299ac4650855172e2e581f48b5f1b2c2d7533388161164213533188c61452997c07f01354cb61218078a65708d41b753298be6190c3485327a49a046a992c3470d794c8e073811aa6430cec35e4f67847a3d9a3a1c0450e854c7e007801700f14c760e982f2a637003400a807886330c6418586bca63301b4037833b06120dba8fdd24d2611257e233895e86370c2c0fa430d82120c3418d86bc811304b48fd4087810e0224319531789ce4c4a8fec46523f94c561a58f928e8b00bc3a25313827e467a3e5c41b0efe1f2a988c395261f0edc3d1505d8dae0f041ac905d1f8541ce1d6920ca0e341cc8388b230a862b52839d07320e11d4e2ae817d1e8d0a6614c82a30c65027604e8753160d4c3607182fd01f94c2e0368075097a191c25b45af8b5e3e52984c13f09ce046a983c78304054c160398077085600940845303804e008c215807502114c06038806f0856009c0fa52ff81c641de09880ff20ee13fa97ec4eb01e6046a97dc447089201c401080b69e7b01c479e41e3843a07340f152f9897a12dc323849ea1cf11648734f4381ba3d0a97bc29d0426007c05b52f58066114c80e4bd5979216fc5ea52f390222072614c08b1f9d309e1b292c4979b30a46138c5b05fe2f32978cbc50262305a842c3b10ca61aac38b4c3385f604bc07e4b399672421461952ef85fe2c1a976c135025a2f5a8b9c0cd22e54bae03f8098a5d3166c2d091e8a5cf0bfc5234c2998522f3c17c8bc698530bec17e8c28967308a41118c228f5f073459c475d8eba1eba972c75b02012f4e017803317a5315618b92c4988f4b9462a821f188d4b96116822318714b4622e92d0a5c71a3c85e52e197aa13545e152df81c6398a962c59b0b424b12609c5a518252fb6022804117d94b7635b859d0b3e110c27a52db8c26147a96cc59b0b4208f40fa52d78986146a96ac59b0b3e10aa969c59b0b3a42f47fb8c8e8f831f043a052d18b3a167c2728444a1231b6c1de887f03fa4242967c32d17c14b36230842aa597166c2ce8b3f1692175c5a2523781ae48da964c0d7096d4b1e1098350934b1aac23489a4a58b08ec0fa4c8f983e317c2008c56990b321464784d517e14af6121836ea577166c2ce807500e617f2927c803207e0dda8a6c4690d1e3e6e06e84bc9f3305840ae80289ed71b448a6434980820d2467f4ef79f3613fa5dfc6170c3e0ad23e1c5030f861fca2e5c64f1e590d261a486cb1f3e33ac0218d2b0b960d1469d8349008634ac46082fd1a4a1b247ca495f81b612da417c40b0855172e0228d4f0b9613bc6ab47c58f8a1fca2e5c349008634ac0228d4f1ed63564417807500ee047401185cb042920be0228d4f008634ac7b58d5902420d240228d4f004a008c22285cb808a353c0218d2b0b961b2c41786c92576352c69285a512bd0d260218d2b008a353c5e08bbf1f3204fc274845d249e01241a483450dd2172477b4f99a57a348c09d8bc1177e3e64961d24d02313e6695e8d230276010c69580451a9e2f045df834b06920d147cc84ed02354af60218d2b257a0d2c1a28d4707ee34ea95ec0451a9e2efc95e8bc1249a0484276c4ed0d794af60218d2b258601146a7834903ae4af410a52c3846608d469984011a754b063ad80fca57f08d410a52bd8b921b9a7cfc1391f3d4aee0fa8f95047a173a95cc2ef04b20e2286dc5d321b6173295bc64d084616ea95ac65504f9407e0b18551203d424e34690928a9711dc2a585349fb31aec7ec425b8c62096412d8858a567130c29052b18dae3f0a957c4770a610e8e1d19188a55b1484400886d1f51429682a854121494aae878871ea547130c9514f078a7e3c1a427c599109d4aa609d811aa54f1aec291852d1de60e42952cfa70a3d4a8e29f92a18e123e9c7f6506b88e6197431c853f0e12217442a885f0fc6400439c84a320d614722eec2290bb94a7e09e811ea53b2174403867a9fb314e423e8fd8a537131c27852998e6e1c2a94bc52d203d4a56327827aa527)) (q (ReplayFast.packedGroup 6 0x46eaa28c3590805513e23788168f031e04101544d8cd6205a539c65d14e5512e025804d0ba551263188278a8470b0432f943328460a3aa23c077042551160b191aaa8870f0c8a05441874a4e8aa1fc1d106a150f60e88212a8770e849d145b78c9e16daa1cc157077245d2a1bc25704a600a2a1ac47d08f6462401481e9064145f6365917ca8670edc1238378a8632084427542f876a44c2a16c4c70d7950ae2af929aa853400479d8f4a8a17142c0a65427833e1012a12c2ed0051508e0d08406a843197433d541f841e0d42367c6510d9d147e3d3851f0c1e211a3c5c28d0f16170a95ac0ab28224ad2a0ec5d51ed54ef617293bca83719cc2e7541981d20422a0bc6f90ffa200c423903f0c220deaa0ac463084d504e0ab8ef08fdb10e43f6884ea7eb4adc9fa541187560714083875ca56b195431392b5002207bc7aa53bd849a4ef2a07c61d0c6209f2a06c40f280d124e12593f50caa092c2cd8fb103e6124a9fac59b0c9e3ec49fa9406a81747cc0cc53e5a7ca05a2a02c039006a09d2833c16901d20672398c67707c21cc22a5c5610a9516d683394050b695026253842aa80f3ec47b5940588ca109aa01c02502d150061dc83c313a9402e368900aa7ff082c8034f6d8c8e3db2781cf051e063c5273ac3ff1ce94ff60b9827ca7f707a413e53f982e60c5c13a4db381de4d2a69cce231a7236ca3aec557015606721cec75d0739440e1cf91029e2f197433f438d87be09541c6425b84b63f641c747578da23c5a05ac75701694fde9a58119020e0c8a9fac40d0c654fce231842aa6bb197c33e4db78bce173a69ecd3d1c4e06946db4f178c9a3cb478b85b4a21b0f6c9ae438ba21a0e2a9f8c19f1c2d4fbe2a7928e8b7316d42dc84590816193421353ed828a04229f5c04d087e00a23e6c7cd10694fa609f811aa497083c9255013a02618c429a53e78562403c15c53e58042134278bc1ed1e2d4f8e1e092b0a1ab3f3426190d510cd4f867d1879ea203093488053cf85c207a49e753df827a046a9eed3dd07760ed454253dd955e0f0453553dba15602f4046838ea7b338ac6f981a11a7d4f5e16f815709863cfc89853d58ac642629e9c671059a192434882770baa07742d453d18dae3be479d8fc30c1a40ca9e7c2530412076a9e6d2111dde117c9e5cfeb1efa14da9e4c60d1f8516a631e86c10b513f6e35d82e71fb614e29e3c54f0a654a5e32f92968a674f0c7cc85330a6a133c9e2c47d00514f0e266847b0a614f0623b80ab2415449e2388541224e441a9dfc0270826436a9dec1e903b54eee2ce89671f9d3d562568f54a76b4ed438553b98c92093c13b5377a342189c9bb53b7872e091c39093b5a06e40ca81ac6752422083c2ea9034a7670e5c38588551e760eec36b90330c1a43c29cac8550c1a4e527bfc24f0c923dfa9d8c24f250d20a6414837ea75f092c3248632a75b055c39287230c1a182c34e8ef0a757117c2205021858240829d4c6650bae4a5a9d3c70b274b1e448cd53a38a9e44629abc66901664d5c7e1528b898e4a2a8f4c655256a47a413d50af88e2150485753a18b261bba878d0f11f8541862589060a31f497c81b918ea737175c43f536985d23c5292bc5f924ad457e380915e82cb1c040b248cf882a233a316c62d2735442631c91088d9b18e436651f7826247da04ec21d01390c360a1830c9d371c0474d47ad8dae1eb293ec39524f94ade1d592b68a03113c28052978c724da291ec12724794a0e3339282a3df148c94b46098c1247ba86dc67321b54ac632d92b0a0df0124837530d825e4c32977c21d25dd4bde06892f6a0cb1924832539d825a03fa100c2230401077e11381dea70308f49c0449788d2125a91fc469247d171e22f85c68d9f0ebc367431b84760c6a991c13926454ce611b933892bf164c4af4b07843a2c1a914c1432451484e1b29212909f198c42751f988b647e205ac0c10169475e09e91d68fcb1b4c3f2482b846620aa939c23124e50d2601f8348905f1164417511d88c64b527d8c6d12239188e22d8d608c37186c3114f9d83a23e727cbc4591f2d1eb61e687ad1f614e6e904809302d14e3e1ca82c124f934e60d28d38a7170e6c1609097242d4dde1ee9286a2134424958518985ce4dda826cfd7209a056c1c746cda1e24ac22d9c6350b662ccc31b863b0c722cbc56b86cd1669124e850849304f11b362ad86cc8b67462455283a5049e18d4303895912ae2a7459a863d0c824e745978ad70b663fd459b82bb059a2bdc9c589f11ff621ac7d19140a31318d44ac8957231229141ca82dd271e0ec459a863d165e16cc9cd50518156166c23b8ef5093e18cc0ae81610846414293ec3b724fa4c429cfc2cd22f54e3e31a939f231229149c78b3727322cd431e8b2f12b2255c2d9c66f0be61b2499485b30dd2308416a88b0a73f14ec9cf8b350c822b5c2a88b232312291416e8a94a73f156c56b863f1e8e2cba8c4c3ab273a2cd431a9188a73b0eac4ac89570c7a190459792b715ad4e3e16e8395271d4e6e9c78b36a7330ec438c5397a07e218438653959e760dd295bc6d103e6206c95b8251049a00a41738105064d4e4e23b85510a694e461d69188a71f0eec2ff86350c0e0dd49c487a90dae1b4c7d18a7b16620dfc3c681f713e20a3415d82f6a71b4ccc2e6538b87660f041c482e914f5) (ReplayFast.packedGroup 6 0x550635685612a824a1289dc6472019203689d880caacf11ccab35263a4c606caab5c85d100e4a5a903c4c302ae14823e0c6c90cde410a2f0c7c10bc1437636390dc8af307041e38578a36f1564a9e514585825492865c53d1f8e46dc39188010d3a4252835c6c320d5410e32185f326522dbc86590430dd14366360870910ae15ea834c64920d13f468d392069f973f2ca3b480f901e3f448a2872510021a4c2ff90d8aad3007408d47e7811605a23d0c7a10fcd4cb6234932caacf199c86a50818c8a1b1c84055658a7e441a0ecc1d905e5558e1608406aac3196c870555f88d242f2aaec5092a45556e1ac938a852b08cc0ea8295042155663f184a48f5f08743d755578dc6138c35e555585e20e42aa9c3f91d25524e42585532925528e40094a2aaa3130c7f65531872e54c2936c24b059a0eac936554f88e2205a301c4c30c0554c678787372066181c385501787a6405a2d6c2d30b594036380900c9edf1bfc7b74f6d8dfe3db28f0c6d52a15171636985c48637157c8f041d383a60c6a425c5530752058c1c786af2a62212aaa6c4710a7a122aaa5c6470d2155260968744a9e32804509843913d544ee3f1913aa0cb0b7ca7888188a9b15842a6954520ca551e3129284aa8b185c94244938ce20b3424955438ac61caaaa0c54f0c4a14c2399c46f0cba128c25080af01621ccaa9fc467096d54f63299398aa77158ca9cc72b1ee61cbaa97c0752a5d16e693985b8aa6f0f2c1bd5535a92218942a79358aa6701b425b55318c3a1c6aa97c06d097154b632c867a8c2b11bc30a478fa08a1e3aa95c0ab04e9147e1e5851eaa0719249d7824b1f4a0b3462586912a06483aa94c5631fc9549e1238374aa4b18ec78b552389ee116c47650e3872e438c3865521872a0c02a8fc40b085146667878fdd233141fe324907eaa3b19c4348551b8cb619eaa8cc6ff0b3a19d47b755178a7e45923c2c7f70f0949d67b5927524d946668cc8520a89f1904a2755158c4a127a308c6112a152d560888b54a29f453c28e55138ca64e429d6c3ab1391405e80b8f1127591cce2188732aa23092c33882cd0561543e81f886f0f5620042618fc30c161482a86c6710565542e3338fc2aa0b19a4a824dfb85be0f346fd550984960acaa83c61d0c4a1a42a82c66713d5540e11e9060aa0303a49f645eb8bd619b421e85cc907b19a441e5295849e4a5208ec139023952c6a589490a9db53b434854fba71243c20b2c52f02c953de12394faa0cb419438a45e58cda17942e64f3f802e53da28fc2df0dee055ca73851f1e7d53fe0788120a9fb192434854fb86ea40dc38854d78cda535a366c65b0d9951be0908fb528dd53e631c8708a9ef017c08454f5847e3e1aa79c03b006a127a7dccf2d26663ee2832c6ad0a6116b611d85ad20c953c60fe87a70f3a0ccaa77c45b096d43d6237867b21ea1282a76c9a729d153ae9268120a9af190ca6b54e988d212da884c65b22114b6e125926c9e7f4b6c1bd460f8c26183c79f8848a9cf0f2c16f8157282d539625d8fcca9c70b7418251ed87a219a412391eca9c3131c8ce54df8c620ad2a6ec0ad0571536e3ff94d98fc644caa6bc5e50d21522e33886ff0c8e522aa26c47328995356313827aa9a7154495754d18d76509423d8538a99f108c20b53c5a7864f1429854cd82c211f429c54cb8c9209ea2e2c6610b89532623b9358a78315449e0539787324e5aa63c197033a53160428168a5ef08cc97b54c3879e463aa60c0cf017152fe0b18f14a84b0baca1254bd87ce3a7aa5dc3bb1e194f4e12593d2a9734d64a5bc625292152d6318847b08fa004401454b38aa641caa58c625294d52bea4e8f73292152b63228714861f0c3c35e54ab8a6205f429c54a99f46510aa53c4c70aca14e281cc66708de40e2a51c85f20f54e3633685e5271a3cb2a1bc1572326146a944d4a314520e6c5604e4385c6058c1c546098dea18226fdd3892765373679894370a6d211e7218dcd033e37ea353c6ff0ce23dba308c4bb1fd9182630486a7108e40fc43492888c13184430454a5874244329cbd3970f45528e1cb839514b54036338900c88cb119496a53af8ce24ebaa50c0ab0331527e37e8677201952762b2872ea43301c490c549b8dfa19dc7b754999c8635440d28dcc8ca31944a4bc55b292b0ea438c549382c63bcaa48c5650e55523e0598d3ea91b0eaca43548b88ee15448898f31286f133426794370c65522617183a128f538c66a18dbb034a38c2a43c2cd290b092c8024ef188e6055c1dc8ef0a9070eac171824f26e2206c0f4904ca903118421647998f321ecaa3fc1c1080d51f6904937b02d151ee1ef90b0a04f14ec813436385c2041c1b18322a8f319cc2e6535d85824d72420c3b7106e20d44208f0f0f0e1ef4a1154778582197c33f54758b36444417184c922be16d40af81ed1cd151ce0e083bf080951c60ee8304a8df133c889546d85c25172a35c1d104f151a60b182552169519e2f29210a8cb19c41f5546387d646eaa04c4370e65210ea04849e8c070e5c37983b505be1b7430188430e153f6e7ed86290d79518622b8ef6a8bf1b2c1718e9b21693f6e1728fdaa8bb0eac854545ba3121af2a2cc6550156479c20181dd057609e28f0c50923c1515e36583650dd942d617190b4a35f1b748d7545588a63bdaa29c2e907b6)))) (q (q (q (ReplayFast.packedGroup 6 0x31242df8c8897a70af465048fd91fa26cc0fe88b29793328463f85a5186926ae6098c1c857b166c2ce82bd2abd262e315861904f910a696f8bfc857f18ac35c95e4857b167445c85a10486085462482bf057a0b344fd42bf8b3a22e45e98b44857b17e44d585730dca167445c85a1048608542cd859f095612cc214958923a2262c7c382bd057e2f245e9c1fd15092f262ce8b44857f47444fd42bd97a6311461c8c4118862f242298045026227ec28382bd057e1fca4c5c8b90b3a012447e89b311664b740fe898b188a2f9426a8c42a3a326ac31082430c56312c8e88fa520c14746355806706da237496c862b0c42312c30c91d104ed26ae4d5859d1172168412182150c4218ac2cd92d3056211a497152d3935618ac310859d11721684121821525a61a3c15980d30bf21b949a592dd0ade32729a5c13d263e4d2a969c59d1172166c613d0d3217926ae2ce88b90b42090c10a8c49137626ac4fd49bb91722a124d5c59d03fa2d1245cd085184e26ec4d595eb25a6186445c80d724ad22e661388b8a4930e545654a3187360e5c5184c6b806a02840828fce984f26ac96986210c32309c635826b0d2131ae4d580352bd64924635839b072e0d9493ec6210c521ae430c8a3111b64dc2613d5eb135600d496985f9014e25ec45849aba5a657acafc8c2706ca0d5c315861904f20aec16689ab1596285c93e8a66935757ac1b286190c56309c969827905760d5c4d586192bc5495e1b49256abf30e9431595eb0c32309c13e55f7862609ea0dbc285036d57d6315861904f157ce11b8212a3a31adc31586b90c3216842cf8279031602840bc91d0abe3052437555ef81b6495aaf5d5d32bd657b62c9926aabd74b4c35586e90d1e323a924c6ab0baa492437444458b3a167c2748444abd3150c57055e78c82150c38752498baa186496986210d220aec1ab924925a618641b289ab2bc70004af149ab8d72166c46d89ab11220e6c1d99097a12e1c82af2d36f071d578e4d280dd116149262ea88b9a5a6188430c86ab137626e434888a30dd2269406e88b8a3e31ae42ce85a1069e20ac8f84c139826301a247c6290c32123a7b3c23d1ece11ac92455db8b42167caed430185ba0e6418055e18c321aac0c281870e354b4e96992cb8b361674aaf92cb19414b4e35595d52576573caef86eb08d657840e492d2abc31aac3758c8f0b123272aefc59b0b3a5776038806f0bf956262ce859f2b11573e2ce859b2baa1aacae755db9f323cc2aecc3a91551575e1d08320abab1aac37455d38d561baaae8d11d1a11573e375846b1fed30a60778c28ab9b11ac2fe55cb8b3a167c059843908922ed2ae4c4670979571e1ee95c2aa3b0b44a8e4ac58a122b12ae2c61f0c4e1a42ae1c5630e5d417e233905e8b8b40a47e985c49d0f3a1cae18ec0841b009c1068442ab870fe472455c18c9e179c8ff55bf872e1c3aaded4250d7920ee41d881f109d56ee2fc85fb00f156e66aa8dd3034a3922957c4c7255d13e626384f8ab6f40a455450959fba1cdc84a86972a1d56d6031805f0a2956ce21c8aa8ab6319cca2547b985821ee4a3b55af8bd217327b3c0391ecd251636b83c1211513e6024804d09f1250e4a28943005156b60f98ff68b731b242f385b8a6af0f649ab55ab89aa375aa79c3ff07f23a7a101c32d040545460739150a68b01349a253e18c62187ca794f0582c63c12149c33927c20a4aa6ec1f729b952a609e919e85230704acc428b852218341454ef187725634239824702ae3bc429083ff29521ffa146c665051956a63348862aa1f150483d513d879644f29e4c561278d46660d08d4486f7130ca87919906f6219c9e454a78daa3f0a7dbc6d91f6d516e36586ff0c5211f4a2d4fdb8d961bfc26385651fb6529aad3c52d0e55419636d9064ab4b091c8a090891df9568e06882d6891f028c24f4489891e181424453b3814e09d28f5c6c12765218e43195a30d3247aaad1cfc30d26218a958c3cd2561568631c870aa72319149c848198ba6173c20893aa851b0f2440c81fd21120a3212cc2ef04b20e42acfcdb9034a34fa7dbc6631f6d56762608520ab3711cc28e5599877e3ccaacbc3bd271556560428028a217442c28e542d8dfe50b2ac9c3d31f8553ee352869d0d2e0e5c9cac3bb271253ec9ca870a806f1b2c01c8037064916e633985b928f11ee63dc84068b7316e42e75037a06e549a9c3c66b01664e1aac8cd3b1b6a069471247af80861eba31fc6f90c7d146e0ab851aab1f070486c552b875654aa86cc63d0a8643627dfc6551f7d06e60dc85208c7f055c239944d0f521ffcac791828c2b165c31f86151291563e3528520ab1b055c2398f4d0ede3f7478785210d4a3ce20dcc8030ee606e2ac5c8550e41562622f8442a73f19249cf541fa83e0fa2ac3c69101ba12daac2ce810b4a394a7a4c54f1e910afe15f901cab07196c33489f6ab033cec77c957f8776476a3c8c7910e4955f61e88724a32f1b548cb51db8e4a1c8c30691daa89b091ca26451b8a361a9454a5417a82e1482abdc86b23211d9e07081250ecd55e632d872490a3175c42855778bae213a3f6c6d90fd93f2e7e5907aaaeb4864ab9c0dd097154b62eb952ca86350c43ff4dfb8dae37eaab8c397202d4ad632a92b4aadf217c8d8510f83820e5c88752b5a56a520aab6c66f2509) (ReplayFast.packedGroup 6 0x14c3e787ef018a2b8c15847ef91722ed23e7c6b700a610bc27a82b1018a2e9407085df176d1dae01a85a10b3e2ec22efc05323ed0ac66288bcb18a6038483b8b1f0a7e2c52003c0830c5618642ef80c917122b8c5658007189e302c5f38c5109aa487c23284190c52186424f89a118a5001e5c48ae315961fbc2ef80c1010602fc23284190b3616745cb8b8b000e0cac1588f5917c22eac60b8c1d1812474460a832f09aa30445ad829f1826431c1328c550325001e5c587ef0bbe030404180bf000e0a747ac8baa800f2e2c5cb8b8915c62b2c3f78083009e014c02880bf08ca2e347ac8c171812474460a840909aa10ec3b587cf000e4c1a5c6cb8b0fde020c05f8f5917c12e2e5cb8b8918d52b8e35b8ae2971302fc3f792310106307a3f7c0830fde164c2c38c1a8fdf1adc3f78ae398ba13d23f7c5df01920304041846515962e2457187ef17c2162c2c88c8513422fba571c4650b3a305c5db8c510b1616445cb829d190a32348ec848515c52e2623284190c52186424f8591183d1fbe2b980c90182020c027805308ca2e245d58c0b182a2e5c14e840909aa474421d87c90fde13fa5c4c4650b1616446428c991343121456948b99596116c96e45df8bbe31745cd45df81062e442ef804f00a622e42408b8d17160384922846491732e345c580e112be2e74413c4d523ed177e0418b91017e05044848b9e8107031c06180831712177c5c69385033e2e3a3aac46724b9177e063808311722e5c5d080c317120a745ca8c5d173616fc3aa80471852177a3aac4650b36167401c89a10b4a2e4a2efc0c701062e3c04180c71172030c5c489b103462e62041c5a11172030c2ce80830bbe20ac5d98755181a068c5d447559766069c5d345df8186020c62e8bb508ca22e45cb8bbd04ce2eb42d2805300a22ebc2df85df104e3d6c3aa4ff380960ac43e291f09e4f1b5c16f837a8107020c80788b898bb16742cf82b6989b0a7c05b4b9788d2317245cc8b923e62e5a5f6c22d045e08a45f68c4c97772ed49688bba988f031c04491a7265d3096228901c9673311c1338b3897db18ac30c8c252bee4b124dcc0d1137108061008c5b17d93bfe071874498ff12bcaef4c438c4218ac2ce85a1046a084c10a8f75068203748764b8580922e125cbc0cb018e2e5a100c0450086310a066cc11180e0a7460481cd01be020c0668bc50d6e1ae45f080f9065e05e49208c0f0eb2080263ec2431f0d119663f911d18fe11946844c798b1248c263bc751013531ae35586ec98c704ec0e44c5d8b3616743478ff698b70d1463e4c3f8cf217f261dc63d0d823fca606c04901de285a222c45d08892bae5758157152d2fae35b8bd38092013427a4bcda3c62d0a5d8c04722b52e160738fce96ff039c9844acb8b3a167c2244a638e9a4baa50bc5a10b3e00d4aca429d84660a7477f49cd82de09ea4e5c5870a6126ee116874293730a7c863420185fe03f2004c2010b7e002421d49b38b0e14524d8c29f1e1523f6110832d03fd236e1e089cc91b33c9c7f848b98186032c5d848b39166067c0d08ba6857f011c02582b88027004c1df89ba802722e40098a84857b1864af74013857e004c16682bd2b9d0ac62ce85a1046608520a4c149208d03a65bf8c0c802722e415f82b101d2004c1f342b18baa0ac2459cbe103562eaa158c2bd2ba903a6310862b056203a463b432382ae14fc89742bf857e004e1d28012857f23f445c8013057a0f9462e83590756272a074c59d0b4200de11b8214802700dc63182bd18b603a419188b300260afa459c8b9057a22cc62d80e911b20afa459c6b918b6167435589b0864722e41f340e98092012c61d4037857a166c01b80e9002e017c45088db02122f32074c037210a03a44dc8a67072a0afc56540e987362f4a01bc8b90b3a1aac15e86b906423d5c47e86210c56166c01b8063008e22cc15982cd1fee575201bc2bd0d721aac191803711fa18ac30c80e9071e26cc1cb8c6b13ae09ec9338e5d053e31e24d9c8fd01d2421415e86b9006e1aac9338fcf117216741908f57064623f43158619142e028472e827b053e454462e8c3f065a2faa074c8b90b3a1aac15e86b906423d5c19180370c4218ac30c80e91f9e022c53189b306e205dc38d83e70572285a4d9c2bd0d7200dc355832301d23f3c45c859d06423d5c4d94b7fa59e3022531c2bd0d7200dc355832301d23f3c45c859d06423d5c1cb89b3811622e4310862b26de275c1f382b893630c841918f5722a230ea47ec8b90b3a1684140821911fa0f9461f81fd136626c46318397210a2e124d8c59d0b4222e4140821911fa0f9461f81fd057a31741ac8a6313620ebc5c249b18b3a22e42d08281043223f41f28c3f0b3607f45bf93b7136523f635c8f150b3a168445c82810432418c14088b90b3a23f40fe89b126dd30ee5f4832d187526ce55481fd13ad0af615e95d1136549f603a807706dd2f565ea8bdaa3a3305460485bf18392f965f28ca0a0c70fac61f4c7d8b3a168495f4c458b3a167c2214c4198fa169461649b393660af430c92cb0c421a4413280dd047e22e4869859b1a12052c5e4906293670af435589b30dcd30e6798907097a723641cb927c9367052c5e992cb057a22e431086190b3a16842cf86ab0d221c5c869823f01ba085498f931b000200a49a289b317cb)) (q (ReplayFast.packedGroup 6 0x159427c46a98d521aac356830c98130f3ca1146f98df24f5a603c6cb27ed2ff61d08e4297eb19648104bf385ba54825f8c6f3289d2fa6361939697cf1874a5a4be38c864e32368c3ab27f116d636885b497c30f049e8462d8c5218b2486c00108d6090448640fd81c203f25edc40f26692f5e1a290c097ab393476181a91aad2f1e71583f71d212f0e39b8f0f05ba497c3038374977b0f8433b917897771b549ca47eb898613748b787e30fd52ede1aa834d01e64f7a5dacdd3035635525d9c1a119f52ec60cf8dd2975f255429f8974975b1ab427a4bab809a012426384f4975311bc05784a2974f06a40d38cfc974b017c02e81c89747011c0248ba19aae3c8c6eb4b9fa096116c7f54b9d9eae2e6e2f4907e81d3073407443258d960c925ccc13d25fa1df49614b95a08a20fa5c9c49f08c2034c25e408d9afa02ec05c84bd096e02343389372903f0004996441f8812113420f45c18b82207c2504b9180021b9c485824321fd2e2e1a99185069d24a60e08f212af1249e017802d1961248e32e88070fc643d245dc46f0cba1282456c6cb2bad222e4458e3707ea3892445c4012aa5029632a8251014a09e2443c13d21a24b0a2dbc34306521b2c96143278d960b9c193406b80023d52032c00100c901a600080dd00cb3d0c3e286e88077190c2f991fe807300040248ba2801f008423c92cd093d003630b862704f90006000800f00ca01a416b800d0756501201ac85d0e1d003600685d5117600e401d803500d616dc491406b917600d40008927001e221c160800d00ca01a416b803900765612006c0011176003401a8926801b222c45d800d171622a44948035801e0194034800105ae00d401c806b0caa09e49f08557097922a6ab592169117003c000800d171622b4454888b0c72485c42e8b8f900e5082469c6c3073253da45dc06500d6000424084b890f71b0ca7c400d8002234c007887b0582019403482d7001a02dc45d80b31a6500065c58000971b0dfc2f4901106821ba2146c24705192e2e007806500d20ec4a02896b05ad2e260fe8fb6919b4c8435e830911992d6e363909e92e30b748f6496b8c8a1fe24b2c8672af125761cb890387a2240a499c66d2b5d240e12395a88003192400048e583fa2512465c39b21e122fe16d89788fdf21ac403951a8bbf196c33e42ed8c8a4e62008d2111dde083c372920106a1003e00882ed12e2177c84388bf0d86003c1258fa512d6196c31c870b2556217442a86d3100e3be44b28b5b0e49177e84388bf07260e6488689028023004401c803b0fde25721d6c5e90dcd00464728933075a004448143ad8bbe232c4b888bf07361c82008c00f006a00e41258fa512d6196c31b91eb12e2004432983ad072609e445f82bb20b924ce42a8ef9001e239436b928d001e199c4994b7d878244225adc3b320692b2e14d835094bb0e6c95549d78082428a4bcc59718cd255e31c870e92a71904857494d8356367a38dc3bf1ff1019e6ef8d1b1b2d003e4bc89d712a63fbc4818157001e00340b4806710620464472871b27aa49fc4a6471b80ce01940e4871b12ad146e28d8fa72b7d275e03380650cee4a144ab81c10392003c418949111ca0464937894c93570f7c78249a189b21ff2461c553217d1fbe364911a8f9f04cc6b8471b8382379a2efc3a70021116636582e128590bb61d880118496194c00842b18096012435d83548557012c02386310c4a0ae20efcdc908b6077c3248655007e33f406984b8853b1164a8f41df807e33f4069803f19fa010c6d28dc917e6077c05b8021003e02340478f85288e110a0efc03f19fa010c6d28bf317e20aac05c40e983be1d8498640cd878e0ee44eb404f85da03e2003c08308ca1adc35c859b0d56001c0278be102fe05b40c28bc301f22fa43b58ba7018a03345f38bf504ce2f8c7ae8aca819b013c0628b9717cd013e0418007009e05fc066817317f622cc2cd826708ca10640bf8b9713561ae40b9862b03160e3c60786190d56063438d859d053a1dac62e91d1020a2aa452e839916f90336003804f010605fc0c58c0b018a2eac3b58c5d020a18ac30c82770d72166c2ce8c551f2a4b641a880e923a229fa027c0070106013c0b68179019a302c06291f3175503360418c0f178a001c23284190d72166c35582670f9e301a027c00701061adc35c80f90ed622e435b86b901f203340038035009e02fc31486ab030e0614af08537056203142c984670bbe099c5cb8ff31eba1fbc0d58c028fdf119420c859d179a41c4240848f1f9e01345ea804d08ca038492288c318ca0bfc61645df83562ff2158c6b70c52061c29b84652bc21dac0278ba5177203842c99071090249145dd40cd8d72001c15880cd0fde26840c286ab0b36099c7ae8465172e177c6488bd7185e31a4565c5a525cd177e003859b04ce11945718acb172e177c5e392e126922f6a2efc4650832166c2ef8c8718ca30b462092e68bbf03842ef49a1810622e64598bfa8fdf166c133846508321aac04186b902da05e45e28c07181e1f3e19382ff148e2e5c4d540cd800e099c041804f00a202fc35b86b90ed603e40b690c7053e0332158c0830562305c5e280e118ba30542efc4d50bbd0ac600386290d6e1ae40c3816d2bc214dc07c876b05621f3c5db84d50fdd1f3e26980c518a22b2c26a8c4e8563) (ReplayFast.packedGroup 6 0x199c57e471390da217c29f91b48d3f1c4c34f886d10f11c4e38988750d3e21b47f887bb14262aa43918725102a1a743058a8f221a45a41ed82e90726053c0e08521080a200c1ab877324c521e67fd8725102a222243ac86d0f564652389c86d23191a7e17688750d3e21e4389839310da3fc43d5872523b6195caec888f8d8e17a417b944b20461b9c233814b00d121d6436887490f31a7c436896b10eb55e47fd8afc90931a941bb469f8a7621b4abc885f0d3e21247fd87230e4a1a4c2ff870911122c4a424c86d10291a7e436881510da1c9429d886d10be17fc34f91b30e451a7e436872310da3fc447d860d0f561a7c424887510f12226a82878d14e921e67f88aa92af22054563878d14d921d647d8747151d21ce238950f0a824a92438c53b20e5214e34c95a08de70e5c379483f846250f2103c2070bda401a3d1c407192a1e8a3ebc469097d1f4e1cf91ab049e0b8c805864f03e64ff2379c6390e1e217442a88611f463cec3de8c08891b0efca3f44898dee553a212c0dd229a109425e41ed805a00cc2444031a1fe00c40f640358a122dba018c963006200d4255891a806300c44b443078cc23f32018c9630c72196401a8031005e1234361839b242e2fe442e885b12b6208440387970d920c1c182906f23ce0d5c16c869f1202238c37485d526ba170c44781f707b60d32246c8bd075622f448d8873091a0e5c7908bf912b51236439891b117a3fdc48040358de619042a08471091a1f5c3e987d90fb6201442e883f20ca00d432c9367242e1c3c122839312b649d445e40358c8212343eb880520ca00d41cd896912b63e4c45e45b581ae12e22a5c23b06dd12661cb83bb1f86219c78787370e1a1a646c141eda1fe07b44a8854f10e600b40178ce51b02062c7aa8eab072e24020f6d10912a214ec4b1892d120212642a58bf910a6256c361887312ee22f48269545004e07b42da485397f2256c42988bd20de1e5c42d925f26a619044924853805a00c401783ab1ed607cca038ccd1ad617dc2fa801b014e041c03c454b87763fc44338f0f0e6e214c0a7928f1fe2219c5e18bf9117a252c4ad8931283a3f4a24cc54b07763fc4433886f1e1e1cdc3de8853029e4e4c88983bb0dfe161c356803308ca00b44858357173210140cf8cbb093237122a5c54b251600c436086c310e622f44a5897712b641342b081ed12622e7c21c8e5a8a97152c255928b10ea26dc4c1904d0ac2007c4a09099173e02f421c90c5114d152ead08bf910ba216c42a88611f461e5c79d87bd20de30244bb928b0dfe00cc23285610a9655049049099173e058443888951112227c43c8439213e1d5a496c8731f4d2496496956d124944463f19160a2130e4c1cb895110e63d5448040358c82150401a848ca1ff46dc4b750f587821842878c55905d943b61b2946ca1a30f048f050c78d921b9a7e9c84f1fa63ea2857c3bf05824562851c0eb27d9427e01880331d9216c472d508786ae1bba246c02d006611c42a0848ca0df00c4017839929c52fe631e872117f2419201ac7d90069419601880330d8216aa511c39b072e288a2dbc13d0b6d3c6697782ff0ef61d7c07e4c438db210e4331847309863c6425040018002310a5c2c0011709417e000905ea0c700049b750618002576a828c0012b753f6e0008fdaa09b00049e4504b8002516a821c0012689410600095bca057000488c47c180021f02810c0012085407e000943a9fef000495a4ff38002524a12dc00104b5059600081649fb30004a124fd780024f127eac00129a137360008dcc9f9f0004a454fcb800251d27d3c00128813e96000945e9f3300049e34f858002520a7bac00128693d7e00093ea8eaf00043ab4f5d80024fd2299c0010a653d6e00093ba9eab00049d14f43800241827a0c00120dd3c8e000904c9e43000495b4ef5800246223e2c0010f893bce00090509dcb000480f4e9b80023e62734c0011e85397600092a69c8700047ec4dc9800247ba6d2c00122bd365e0008e689ae3000474d498d80023b9249fc0011cb924f60008fd4916300044584845800221123bbc0010eed2196000886491d3000477948e180023bd244bc0011fad22360008fce90b3000442c481180023dd2014c001005101e600080788b5305ac06d86cb02de16a44088fe50dd21b9c2c48f58902305bc8df83eb02da4e7a2d4c0010d9616a4add836d2be116a60b6939f00be07248df896b0be617a42fd85f90baa0ecc0a783e307d6231c0b1952903ba192447782bb1ae2204444688e1127a24fc43f92f30b512046408898111d2456444b481180be20444788991114a044423984c3016606e2408c84f0fda20744c688110b5135c64cc8989128e1fb44d74d1b8cde5192049c09308fd32c63608f4099231adc35986ad29d5321e3c895a098d719dc339821298cf0004233904098cb40ac0d881a91b41314e3208fca973b2e7493948d385ba234a627c4d32b950dee36a837a989b0f3cad24c41879e56323d7c0310f5d30be2b1955c985b1bdca264bf58c6e2fd2614c63d23d50c0636183009033189440c4c1d8cce564a3f6c6630fd90f261e4906498371b2c7af40fd824a03f2456c2e3115930560688c4c86c71b2c1b14c138d96448a608c6cb2221303e3659304981b1b2c9334c0b8d9649ea190c6cb0641077e02081de89f3))) (q (q (ReplayFast.packedGroup 6 0x280c2a089dc9e5b14b49f2430f8c4e185c13c830f2639396672c8f2d223149fe9df84d0a4f741c4adc429387aa0a4a937c5270ad1233646686e8a483161c9205267881e13428ffc6e326860c3485184d106d6006c422464d8d9219348ff80eb24521ba2931d32300cd490633c922b9e7a572290fd21f1d15263635586b90d6e2632652c0cb1949489632a827aa43f39842df8e82a40302ac0ca4de98c2e54526d4c6e901d60c32696cd2d1bd206ac6d451f187fa3a52032c06500c20b5a8f7c7290c652ed65da8dfea0bf0ff4acf4cbfa0be32fa8f5c0d500c9437e86f8de71b4206b471b50dfa1be37e40d38d90a1bf068c86f51098342351a87ec145282a10b487e802511120c440844deb8d960c543744d15a19e345468881a51b21231635e86e906122312681cd031b27433c20095909a2b06840cf8cfe9a07340c68a81a1033e33ca68acd150356364a6d5c0d100c92ec65d88e489b1f36ac9f88dea999b35a42008d72976744246f74bb1976237fa441cd8f199a2ecc44148b3916630128eec5f100f1476e6ce81b11a3d4746293855c9b8f01046e351c38c3218a424f488d8d721adc446411d81ce04728dac397144d389e70b8e2707f638828d9c29b05ad33e60208cf8a34f1cc49634d8f999a363a6f6d3c31b0936b60e88c6a84db36b40cf8dec84bb09b412e430f8c2e189c310830f04f109be12f826f0c65465630c862b04f546361a58214a26f187489b51898c2e53528c2c45d088d45be1259104811f023c05e5161a63e4c6c0b4515f8cee0aca8adc61d2891385616087a29bb7065413581969ac7376c6b18e151c0a03a470551598c724a746945129947e298452c8c4314a5408e4f58a011426310c5034eff825a3bfa694c6c32b41010e5548ab7153e310c55e403f808a010c01f8d289a03007c6804cb3805e00cc0168cb28b97172c902912899f3011467c4d858042500a676c3850d79019e67680669a03008c0b4488d81f22232678c04119e1019e03390231a0206c46c250c5a18a36b2053c0a700f115263b187b10a9144be9bd8028a253168435e42f385e605a287fc15f005133c6021803f19e1381e02090fe981330247035125809608cc03c5123807e33ea88dc0cf18c5446670d8d33034a36ba884ce1b033e36ba632cc651a8e38dc0d28dc0a1ff00fc67747cf826e1f3a85bcd23199601f485b4c95808e3252683c67728f933b68118d070352069c6764cbf9c3639f41fe8e78863f08e411f831e994f329c68a80c1197d00262288008a19f379c69181ab1b4143160d28d30994f031c0618ca68df31b7437c4683838a071c03c46818d0617fc34043f79cf2386c1fb8e7ea16f332c6b48fd11b4142b641a867aa13f14fc42b506f8e421b048ee505f8576417a832c6752895417e72c8f2d87fe0fec7124efb825a3cb212bc2571df60aca7b2c04b1ec933e601f8cf8994b03140648ca4822703840894dd59baa3562825c07d1fa137560d28dd49ecb3bd401481d11ec132e60d28cb89e5b04c40928d9a9abb049c09a8d5c984b011461244bf81ae12fa732c64f1c471b247964ddf827e1452359c033219d117e359846b08be13c267eccfd023137767118e1907f638a22dbcf650b6d3656732821f1cf1107e915841e992313ac6484d8d88e2504a68ccd191bba06ac6ca4d079b1a377c0d28d06a047408c0d781a3035a33ba811c0670342067c67b4cfd89c64c924a6d023129a067c67e42a7854e4412811cde5129a3482810cf592be207227e8cfd10131401e6998def035636ba581c6c7160642fa729c2270456394a581c6c7031242da4f2cb0305822792218c43109410a4e0fe843905253f4e41c942089af130c26b95509dfb055c8008f3b22523bf27e6c6c920413c9e365859d24f1396e0ab8f269c6b1654716c14701b6207a187c6cb061d37163139284852702cc335833905261e7c30995589acb011c82f4137826204d409b8d64856b007405b40918116024415a41d78096075c6728211059617bc03c40098e921f240044d8781ba1a3c23484b89b0713546b5c0e123ed0ae68b4825507c219dc15c4bbb85ba0e543618bba8f470edc1ca87a29a1b19d46db494d83422532681cd031bb606946c342f3803e0bca672c1d7042933360858883033e069468647158c321c5264ac0d100f130f636990ac86a70124025835285e700741794237809608dc03c45778aee55e24f3c65f0cba19644f342bf8c3e185c15f43338dae0cca619c5d5210d302671a85a51c592fe62d284550bc52f0e1538d7d0c650ea61d48b5a8e0b181434b87050a312e7e36183991bf52a3e2a7816311d20e42407c3d302ae203a4dbd22522e9260e8e68dc092ef02f405d801f00de08424b4c4c31de1258e36583650dd1256e1ee872e92a30b741ca8374929711ec82548578af6215c3874941a5021ffa498d361256124b6036836e8d6b0efc16d86f70986044435a879b23810c961708365064924961e086d7072e0b7c5f0938910aa56fa48dc67504aa0f6c107916905734f9c04582b8920301d489248fb881e10aa076c53701da0422471c23f047609d245ec0e11865229e01680c92039227e1e08c3d233522561cc8bc29113166c36486bc90f31a7c39187251002470a43ac64f23fd205617083208f770514998471384720c8234fc86d0e4a21b4abc87130d3e) (ReplayFast.packedGroup 6 0x396a653c63d20dd16de1a185b6901f14fc407488f8c8a223a635c6392841044e0928112919b04b46ae48c588ea533a326c509285518be09d90468bef13e47ed41f18bee07c2118c2311b59176e1d08fca80d3119c03445c18ce2540a2ddc64f1de512fe33185c0892f1bfc6e644638d963dd21c1c6551f090c463188f22861f355472481a11bfd02967098da7034a34aa008c50f0a1a19e49348011097e062c0bc92008023143c93480a50dc61b9433c80110dfe131c86284b51d2e488c273903b06210046a9e8011207641c464c40118a1e49a405286e30cf2004437e84b51d2e488c18780a50dfa09b4adc80a52a7a1b8c372850d032a0e0c6808d8508c61cac84c90fb18d643f42218bcd0582487a231c6fd04da1b8c37284df06232334632426d8dc6143caab833f258500462879269014a1b8c33c84b51d2e488c1368011061f0c548514011814a09b424086e307060042136c56d193d0046a9e80a50ada065437186e5241209b435d84e309c23b9c2b68349194a1b947268bd508c6329c6af83e707d20d041168011179a176c7848cd30b7e338a136c6bd119a231419f8c64814b19e4052817504da131c79584b484db19e413686ab0dd2577cae4426d814a062c052818102ea19e41878497244612d413680a50dfa143426f83111bd616ec32693ed004607d472c4497861e02940c081750ada09b2187d089014b143433c92350cf212d481d850f24d2143433c8e97097a029492d94b9218a139c18786cb0d9219549e0930104f2092c24b430f8dd206540b0815d2972496c02e830f2bba546424bc3e918c90c3e9e08655285a496c26386ff1de6108c820830e814b19e4911850f24d2065405286cb0d920e946808d8503ea4fcc72c40a58cf23a5c2879269032a0e0c31680a4870740ec0ca83830702138c63240a58a1e49a40ca903b2416361437491fd092e029413c81690c5e4822894d1c3096903361e180cca1fb27c44fc853f13dd431695784b49b8f01146e347158d561c52188c6df062142261d58f9e8623494418890a2a07744748e15023975e2562445c0db09790fde44583f69d2f034cae443838e020e0a72cc65522b6127a725d53d1c7b02ac8384dd59d2e49547444d93a9be373269ccdd71c0206ac6ab4d2f8186032c69742cb9f8a3f242ef42c985960b2403c4cab82c615aa607c0c3018e32aa43ad27304320b941904741870a0f9a0f8c1f110e909b681d8e4c80cb392466584851c79010e920867900860514991826d00ca05cc84c8dd524321452032d24104da010c991867900ca1cac31086fd031e189c30b827d0e824d0c91447418e5608e46d690992432188437e818f02ee189c87d8d39214656b437440658cf24904021826d0e5642640a292192aea14546f484ad05ae01943648c0e84db010c136818d0dfa010c920872b0c4209b40c5817f0c4a19e40b980d70a6a48ac8ff8cbe84db490439586270c2e010c136818f04f509b6021826d24821cac313861702ea09ea136c74100864c8c920872b0c4218940a286fd0cf214d40cc826d1bd248ac23384ad23fe16ec36f823721460c441d083512a7116ee6f5864d27da0094215426d8e824904395862100861bf40cc861721f619e4136846b0dbe43f4851831d0b7612e2136c74124821cac31080430dfa066499190991bd6428c37190751b2609b23a0c6790e81388e06d85932b91386654f8395147d3756289909901aa0b5c135823f1ba9010e02184670cf2035c05584b89bab4264395851100ca189c8928d398d5e0d441c7953899f3164c91844d18d8637b2231cdd51c9507fe5e18d6c81e7092c8af4043a4821bf433c872b0c4e188402186cb01e646fca9c8c1105c60e3c90481ff1a72103c0b184d083ff4904395861701e6189c84c86792aea09ea079c3ab008733e492086790e5607fc69c84630e8242648b685150eba07fc33c92410e5634e42318cf9213245b428a8555057603cc87d84fb07260e9406e82d7224a019411f86af0d7e55041a889e71bda44a40219023271e0d645414ded8c724dacad04cf9a4821cac313861704f619e4920872b03fe33e469ccde90b1a48aa67cc67924821cac0ff87410c4a189c30b872f092a48ac2898195070209e46f6884303e22e8c0354ca7a18a3862652cca5194d03ce37e813f0236009407980f125391d062c9922a83ff49040ff90990cf255d20ffc74103fe1b9495b924121124c4c84c817d215639623a0d08924821cac31086fd03fe1b7c90492b70e5e4c4c372846b0c4a189c30b90fb213219e49cc819d070209e411e85fd03d642aca9c91a70d7652ac0b4801524f6211405f8d392232100485b41ffa482422439586270c2e07fc0be827a83ff4adc920872f21124c4c39586270c2e43ec8c290990cf206741c082792682144401884b900de02fc0698dad07c637b419594151c4607d40e58cf9223242dc6ea92c7045a357c3a08783058207fc7394d5f825a049c6af52c788aa114476452b7a482422439589cd8c4e185c4e64d73825a04cc6b9508992be06542c69340929b253470045bb8b765772032c5130a220192147d089051d09b61368e18a56b1bf439492aaa563567c71552ab8d7a0e14a3e52a79dea3d82952c2151062084a94ec88927e5417e82f9590a51b052c28a52818186031c6574a038a8614f450349dd9416)) (q (ReplayFast.packedGroup 6 0x2eec5214a35946a2cdc5528ac116992d961dd8f0d029e38f40cc4b4d87764604a5e4a35946a2b042b58ea8946b2b045528b35169a150459b83bb1e1a053c58b8bbb294228d25a6cb4d14a92b065608aa5072e2d645b28b7b09861b541dd86111619369e2b58ee695834a24560839716b22d945bd83bb23022a34725837b85be06640a7837a95832d9c5604d9f87ce3b0a5b3c39715492d365a68bbb16cd354e69081b11b3d17967ca85e51ead350e23284190156470a046c0d3011934066e58dd90b7e369a66acedb1dd616fc7394cc79a023614077912e9407114422a8ec693b7280c4ed853f13c117b633685ed0b9930f661e81a7034a350a61ecdbb035233ea407c80f1c2e0324663480f8196031c66a4323877222543da959885a70f3c5f4426d84da421416942bd8dca323a136c3230a1a0b4c314850f04da2fb427392d5057a3cc4830817900ba470c25b42bd8c4218640c4855102fa561c2fd8d65116509b61d282d304da203c136832305a6143c61e86210c320af2136c3231aa63f9427382d3031205f41368dfd808e22ca61ecc3d1931354e169801307263ca267ed0292afe2aa2407d02319310af634886e5057a323a136c32305a6188430c86ab0a1e1574257826d19f90c8e1d2801116660b4c31483230a1a004427d880f0aca2fb2407c0130b3a2d04814886d0e72409c72c432380220c8c59945798aca3f92169c80f05a615e4287850d12b236aa61ec50f0a1a408c6d5480f85a630f2274cd53034237f2169c3a509d2203c80885790a1e3f9482384e70cde26c4a48850d05a60b54497d1611a29203e1d884e9101e0c8e008839309f60c8a274c92f1eea0bb40be85790312143c28686c717ee13a27bac92f0af20aec287850d07263dd40a482d3059a0b546d58c9520860fa4024890512660eec7c28f0d029e019a7c2c9af038223627bac92f0af2143c2868f7502920b4c16682d51b5632541f491610092019a168c2cf05a201e26d5c2d305aa01e2497c579057600441c98b4915560f1c0e09581201115e62bc892f1fca139c26f90110cde524428786490d221b7c2fd926b256a359468a492f925e30f60088b32925f0e941d885790dfa143c008839309f624bc191866f20223f9432484df09ce1a4436f85fb24d635949558d1486472d1c5558323165124be2bc880f8aca52dc5f64579901e15e484083a5125e2cdc5528b3515ee0eec8908dab10cd24be40785791eea131c37f83c7038224bc61e83e707d219c432493af049611f423d8c4b208254fc36f951c987b143c9348e36925f07041c9892f187a139477c9581126656da7bacb0103822d2c55783931ae62b8492c814f146e1a9c4fd4d738c82150c42b4c3d89f63e125bcca79164e246c4f74579874a203c1c98f751e52191417b8579154a2c8c61e8b308af3191417b82ed0a7613ec2bc8b79164d15e632282f705da14ec1c984fb202e35cc2bc4f299e522a947e5d01716453ca627d8f2915460704ac08f85901215f2794d017155a3ca454c4c3d8cc230f27bac39309f62abc59b8b2d06460ec45a54323877214fc1918699221d1c1638787050e193d9e3618a449e5314fc64f4f238dae43d22f9c5f318413a5e37a86d3219240a26fbca99124a29c26d5c3ab112a29126c8c4af20a135ce3698aa89a1f0edca934c2d996218f4616885c9a070dac03c4cfda0a21a4264fcfdf1e521c32644c359113d203e407801107620e4c5a38b3315ba19042a18b878382215a5bcc6d30af1203e1d2905900220e4c4079259029e05bc5bc8b49078e327a5bccb8716f22b1c5898c890382448471b886707ce3c3c22c917514c9203e82c8011168e2d245998aab101e2ca2650c3cf11a5327e7868aaa99130f4c5634c5f8a7e2ca2624cbe5134530160688ccf0531111660281a9088930168cc8df697ef011c6d542a385463c2a539c65914e52fb626394aa97bf18e480d492f898e11dca5544458346343a14bc297054218ca008c6790022119c7cd426d8a1e01a2074ce451b9e06946a940598c724dac4ab4011802209b40c4805902fa301460f819f17ed016613680e90022062433c8467246e1194019911d09a611140c784b50902315c6508c1f17ba32240658bed258e04b402c40e9802205f433c801104da4aec23595df046e166c3108f670dca063c62f8c49186a30140748bdc84db00440c4826c8fa324bc14182871a551f263e487d1035a06bc67f47d19a2206c46c847c99a8e37040d58df889d313a468a477f8812113421d426d84da1b7c28787431aca13a43a1826d002205f4372850f1aca340a3a1c679244513a62738c9f19f909b600881891d2e139c1368e4c80b3011439f80590efe1f44791426d8cf212d433c850d002248dc74b84e909ce063c2698481092a3b6c1368eeb1d124b1c3a1426d825a35cc5ef826c8e8708b4065804519661d0c39a873f0e9e1f243bf8f2322ee3382791c409244210ea74bc01102fa19e47918e97219d3c8e33c8f23033e069474b8d109e4719e46c881a11d2e33fa779d4cd1fa90a36160828c9cb71c546438c989cb3119420c9235225133f667e8bd49bd7131c7954dcd9fb20d3a67ed24d19f9321e830907092530f1c49440a38cb6321a007c0a3001d2ede35d8bb69b5b0eac7fb4875a05a21d26afc23323651f3e09687ce9abb032404f43cd879a) (q (ReplayFast.packedGroup 6 0x2f740c88c01002631149ba820117fe329404284650066012462d893f184610a406f873f05ea4b02042c9a500264dd445940839802004c1f280850432065438a80d71e62020c23284190b3a41c45e69023091e223409e8c5b103e2ce462e8465006608045ff906d23b10f965e28464810b2f2c0c980130d6e1aac37389a5048602148898c7f00722b8c64e80130ad1021635586e704862e5c4d286210c561ac44ac9375131a316c04282b308520d948d183e497974214009895903222f2c31586b9071e035c94489a51a05285e232895920c218640bc8a170e32037c8388bcf19190ca6277811e810b18ac35c83a106520e42009d5d3002602140ba8c5511b705cc4c544298c5618649628278810b18ac35586e7172e18640428429033a263c13c48919122236a042c6ab0dce090c4d2859b0b3a42f4259803915c62e5c30c8013270a1884315808502f209dc96c836d1a064c7c625894f1eb624d462788928853004c355817b02fa1b9c5cb91948027574c00981430b36167435586e7134a090c85e84b31e8600e46fe40138d561bac2b986210c56166c2ce86ab08520db41b2836b182e065485a85830e561b9c4d28013172e42f46258f428853300423285730066166c30c859d0b421aac9628c17032a160c2ac86e7134a2e5c12190bd0966317401c8201000e3214459804724ae4afc21494551925305e06b86b70d721aac37389a5048600e407c876b11652ffe641846497f731544c54bcf9cc62f625e2cc17178a4b7c5fd4bcb88ca31a45e792df17fd10a62328c2318a210a45e54c7598aa57d25e8d5f5131f0eac96c43e58c4218ac4c7801387ca004a46dc3a120c6018402f836e91231ae4831838111210f961f288db17a1300697692f08fdb2cac57f8b430fda2c7a5e8c46518ea2f4496f8c00a2f308f4ae65177847a0c828a3cc19180640b60cf8bee9c6b1b9c71a86ea9847089410f8c229ee3191438b4d958dfe3dc2115c22b1b29379e6f381a9034634426f5c56d1bd615ba7cec701070e47ba047c08f0c653da606d8f689a0b362c0d28d049df73cac6dd4c83889a114c6414ec98022010a705c2231849381628491868ff31b1c3fc826d0dd51f2e10687ca8fa34a047968cca826f2efc09b42898fa239fc73082891a65380e48584f49acf113c2298ec89ab70754a3547cb8b9257ca21dc409089a1f2c21d48cd8d7613d210bc8cd042d08767018e0b043a3812139c26304e618ca3e7c4cb05e203e2157c6ad09e504de125813704f108662328bd918064b7c64642179df640b40958d5a826f45e47ce82ae825f1f3c09b812e816f086410b801f00de02da097ce1f025e04cc6b34d5f84ce357c0ed5137845a5182897c50f0a1a01e2636c3c10dae31b47a245ef8bde4772894d0852251236e1dd88da9f4308d47d05129849e194c8c491370c65222e230888a925b01bc496505b8ae612d27e9cfbb0c0a3f4a447c66d111d0f461e8905b2a4d30863278c209cb3130c72c511d9f923ea245fc6dd117d129621c87e310421294a6e8fb6a21f12ec7fd4e978b323a5a120cd5f0482506a2f8c6cb221d081610285f10b9d443e68186ea91b70f1446d4bf197e21ea2747c5e71d1e43ca87ac1f32b8130b62cb8c2ca19f1b0455350c98822024a862c83926b940f636e81fd077a40f47db50a386b2565a844c6c312a541be4f88ad7228a2bda26ec32d09b941063099282924718ec491503b887212fa79cc43328113c460fb80ad055d3a3e8738e649bbb3c4479c4bf9825a2fe25e3cbc71d3d37366e68ddc9cf718c40ed4e318d5a1ba26e6ce311d1e100473d435386a63732816c8cd1df6359a115c22104563982796d2810182348a717ca630e7d378672e85369203240493440f781ee3cb2664c07500da12f262fcc5f168d1db65498543155905663b68158810333247178cc91bc206bc68e407f80fe02046575027809204f4458811ea03735f4346868726d9402606d8f589fb73f6c4ba4acb95960d3a7fbc6eb0d5e0d427edc543123d3f6622784571d693f5614b83e89cef4cfc01093369c630ffc1fe8e7691cf239c088894e8faf037434787d69beb1b8435e4de79bce348c0d78e369a8353cc73e83f31cfd342e0d0819f19e933266648df503423502664c1a30352342a65ccec3034e375a656ccc9197232b26a2cd451b7a06947194c3d987a476c7184b7d8d862df2769c45708a23b4a7c2cd170182330276ccedf1ba6135476c4f75898611cc9564f3987a23ce2794c461093d3c367868f289eaf11dc25a4425884a12d23f7c7ef2af13ca68a38a809e1b0f5c5404eeb8d86293a763c6cb24f13afe17583509d5357a45a54a478d821b0c5234ea59a8641c2739cc99192615d460f4e598cb65394290437b9e3a0dea5b3ce331d7215d475f437b86f640ac72c8b3516ce15bc7564e598ade28d651a8ee69a070db46814e4b86da0dac6ec4e3d8d5a1b9a714d0510dcd376625784a900f136ee03a953297f308a45fc4cab849a00a25bdcebd0aea38da5a6d16d21650dee6d3837b20e23fd4055819d033232ac0af9323201e2e823fdc4730ff6542a51ace4d0aea3b821bdcda7169a0dec5564567900214821bdca3506f6159c71485751d490dee5a68b1f16562d2c1dd8b652302392c1bd8a8296cb0e545264b4d946a369c29f8aa30a7e2cb41cb8b649583) (ReplayFast.packedGroup 6 0x55e431d86d721aa21a4433910b180a1e747ee814f02a605547d2905318061a84262894523823c0408581cf108e002c3f8805493f70c547e3919b150122a65cc86ea8e2b365c4d841f38ab22d2c5a481f30e8e27ec1e19181149e22a4619938a83e72d242ac855715c22d2c54283bf0a7607cc527871507363fe442d88552112067c3ce900123821a7482941f387422bb40a78177224e231c0f98b3e980b2c7c18a8b1c96fb2b7c5198add16fa29ba601ca4b062a2932244c24723061a8c2444c01940e0b045b64bff8db240ea103c4c709624a6c2798443022e081a5fdc24f127d0ab683a82ad17852fe65ce950897ef1b2c3758309177108de9c28fb3174105361a8814d046d00060008d9497df00047ce4beb800248ea047c001011d09ce000827297cb00046fa4bdd80023f525ecc001203509be000826e97a300047634bcf8002331a14bc001052d2f36000932683ff00040ff425d800209725e5c0011b512f260008d068b6f00042db42578002095a5e1c0011785221e0008886973300045cc4bc5800244ea046c00101191df6000877c977f00047b14459800211625dcc00128592e5e00092c28b8300042e04b91800240325c2c00129c11a9e00086a6967300049bd4b118002527a571c0011edd285e000949a93bb00047b649db80024eba4d8c0011821021e00080868533000414c49a5800247ea4c7c00124110c660008318931b0004990430d80020c324c5c001269924fe000909289db000427649238002493246dc001214122e60008c0a91670004929489180024672446c0011ad903ae00080ea90f700047c447f980023de23e2c0011f0118ce00086328d7b000435e47919fe22c42103c2071e851dae05684a2866721fc0fe85d5210e0cca3aad429155d1c5e43d8a428e2b21ec52746f98242047c00e806d01711ae64a684452a120d2c1f346b7a326147235ad4312aa106e626181b88d6334d4693832d19ed1aae00086fd19d918ae42a8ef91e7633f2314cfb518c9188632d879112ad186633989228b8707e42e145db9eca4ef22e5c2c320d916ee78585b5800230122d0c3bf1e3d167e1a5950907d1167668a89b121bd079e0f381da888b16742228de5035e34822cec4451c65166e35786ea8a3300043708b98895b0ecc6f3424180de09021e8c66907a1123e6f09012867b1aec77941d7867a075a135c6ff04d5120e70287f8812f025c796446585be54da214c3972975021632f808487cb143490e42058cea081218ac5411f8e406434984710d3a528c28c4313977e364a179c6cb0bb508ce36e86b483af08cc0eb42bd8d5a2e42136c3cb0df109ae2a885ba8403276c4ee40f981ea0bca06fc44f1b0502161db8faa810704ec934401395b230ec56d400781ba119c3e240018c52004c2328419000e017403180830002164c97c80830002164c00386192732004c023804902da3cc48118c0317de06ac5dc4083810a00040098beb009a01242c58082810b004c5d28000810732144a74013802657b40004013aba6004c80480008027001c00086ab0b1638d2003c0010b2249acae980010b224022000c001010a1aac1894001810a004c355814b0dca08fc0038c5508ce037400080692086119420c859b0b3a2f2462440078106021435c80071ec2099c0ce80850b42001c2ce8365257e1aac009823f0dca052c06e80690b1a052c82184830b3a2f944ce400781be350c06f808525d2020c30c86ab00261c5c11f86e50296262c06a90430402119c0348d650072307c00380f92472256433c8fdb057903e62c38ba081bf021400980830dca4ba430c86b91dda1864355871708ca10642cd8c6f17ba30d45e48f3505fe297a042c083010a307a041c4650832020c18a80f901be020c30c9399062a09b464c40df862a004c0ba81450d56037c2888bf70c5609ac3148095170a22ca18ac0df0106119420c831504d6470a18ac0830026063418a95b51cb50c56041801301be18a435b86ab0a2614441358195062a1ba406e8587047e224498d931f0a6205a218acb9701bd0af6232803318622f645fc8c9681f3062c8e140df81f2004c0c680df0ea903e6009808308ce037c0c695b50a2a04fc07c84650832470c0bc848f111903e6009818d01be020cada86192732321c07c426d82ea30e207cc0831931037e35580df04da1ba40c58c7481bf004c041859f031a18a42cd86190b0e09b406f84ad108605e435586e90026144481386b70d7203e43b5894c81bf09b435586e901be57d4009826d0a22186431086910b6909b615e8012831b142413640838d56020c0c68313972e1ba210cc1c116650636647808380261634233826d2519004eae9808318aa004c0ba88da80270634189819901060c4c2328419062a06343148619093e3cc400982188627063404180130c32062c38c8f311d4a306460180a1170a40b20c6c083031e06345fd42199f3e451c842907081bf119420c86b70d62166c355823b0626172a041c0830432037c7398083002606746a18a1684331aac3738b9702f22f4206fcc1f0d561b9c5cb808302fa021610c8c568107020c73980850326127406f80d70d56004c37389a518ae090c9ba8039117208661ff8c6e810b021406fcb971a11021600986b70d561b9c4d28243010a444c63f803915c615a464e40858d561b9c4d2898f18ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x343c4f8883114f60ed48988ae51092053c58b94b1164502260448225876225aa044cb3505ea3d9c33c839505ba16cc92f885b10aa21843cb8f3b0f7a343c1128a7b076a0d64799913123ce0c0c0448402844b0b741ca8f3b1a1e27c44188c17166d022611280cb058e1e4c0444c1187c2492a605d3930aa237aa34cc247079e3d347a9908c89270f4c37f8c17106a2154249903f10de3042249c3970b661c2c7b386990e422cbc1ba824b092618346054c179df230468908af698170eac93a8b32980b21541cb88499e76055c1dc88491df9300e36485e721e613943734bf98d825682498c63b2841212e16e83950776196c1ac8be1126231b43d994268c13194c304461f95ca28ca304c61f0c122b4ca4a853b17f1187e3048ad51096154c30f94948c132b4c549860920e652cc29d8ad517f3559c566460994660f1c56986c7072a1b5416e8bf90c12130c4618ad497f31b1c46190bf15aa14ec3b0cfdf1599103e1748c8111122dbc207941483c30f5c36b86c305b60e6c1ac8bf9274a1c8438585ff1f8631b4434886f021e1e5c3ce87bd23ce0c0c4a28f33044a07340f0876127392fe61ac839b0d86417420185ff25321ed252bc12101e2295a5efc3d30732560444a885510ce3c4a5cdc53b2a79214e787873710a6343a047d105011d1ea68d494d90f5125be0f4871484f70b944b740a79b56192412783a5277209ec11e80a6905b19744164b7d84a232aa5b5d3230325193e327858d00152bce1d592da95d31b0459d464f82aa17a432787558b1a12cc25888b10ddd193e2c68aba8c570fac03341558b1a055228fc3eb07ed135e21c84d6839f0f9c1fb41558a762aec8c085570a9e2dbc523862b2a5200ac4188ae702aa193c28f415582aa073a315c62b15751c4612783a51e2a05eca65462b8a9e155c29d918116de291c52e862b15c2293c320839b0e22422442a814f26d21d52315c53b0c560ba48e4462b948e18ac573c39b236929765968b2715aa290c33086d30c822972315c62b0e192aee0058037152f160c7f24a959732319252bd151253e3e0a516c6490ff10556852895302ae2a8201bc559006e2d2c01b854f0aae156429d8b2b15be2a0c23886d7078205545168aed029e442a516c0370ab2153c595853b0aae2b7c2388a83149a28b457f46c58b2e1b141194a2d96560f0436b866722a63c8c435886910ce13048ef87e30f3a3f7458f91c122aa1472199c2db07821b5c435886910421e74845833303ee0dfc5b549fba0fe281a327c6410c7a2b9a0e7ca9313b22b646168acc806f153c29d8037039e193c59649a993b635f47f441cf806e155c29d8973039e3f8c6fb4973955e458c5424037801625cc5cd86710c3600dc32483a5059a2f0c5fc93b8806f0954338861b22d61abc17786e7006e1a3c344825727cd1e9630d88ed03e604f437787a50c462faa4b9c3eb16de192412783a528c6474c2cd81d302f609f24b7c1e90641234e4f791971629193e53c89251545131636485e70c9e3ee20e7ca6f124a2a4a005c4c5001615642a78b2a8017131400581cf12de155c2a78ae90c8214ec8ae8831157628141e788d32302295a4b7c83122ba153c29d8aa30d6f1bcc4f7451f954627bc6508a42839f13140e7854f1651073e00584c50aae073c2a7853b15aa29e458a83bf0222147c4f785832131147e31c8c5328ee136441c44c58016131428f8559168d147e35b851e908f2a5c5688ef113c11ade35b85590a7645745568aff0e2f055cacd46b7900640fc3ff85570ab22b7c31d915d10622ab457f89f90cba122228fc5570ab214ec54183bf1506073c57f8b1f2aa2130c36e81110ffe1ff426c87e30a3e44cc5568fef13f11a4e1d08c12898b002c2ab84c50ac643eca97869303e513162628557226a1adc8ae88310e2d1d1e1cb839b14591c5e5558afd1de227da35bca81163a2b7482a8111077e146e3fe84d920f113162ab853b098a457428d86938ac643ecae18c2f06861bac37787a50d9257747c5451b9062146c54986f313b1146e349851a898b073c26286b71526458c53746b78d2629dc8b18aa08d2718e482a90790ffe1afc34c88070dce2a542ea9421153113167f78639098a2b4c5378acd09860efc088955113424a82262c6930b72146c83c84c50d82197457c469393ce131428dcaf313da45145ca9132898b18e482a90790ffe1afc40386e70baa19ea0f9cf7b08b60adc7de88ec839f158c87d8c2f2a5e04647bd8025056d01561d59274801715642a7800b1656002c2a78b2900aa002c2a7853b03e614ec1e3849910ce1cdc88381cf0e2d12667fd8af4862b056c87f41f38cb607cca7c88551df2448457a41f38d26126455141cf8fa62c9202ac54f165a002e2ab85590a76002c02a81cf15be11c426241cf839e0c5456e41cf83e6073a262caad02ae1ada0aacaad02aa2a0a18aca9302ae2f7a0f9c64108e20c54555815707a63d441cc91811805073e238831515022aac0aac157229d01562ab8ae10ab22d2c005853b0c82146c557400b8aae156429d81f300160ba402a8adf15ba47145ef40558e8e156402a8b470c76196c4fc8153a1c20b0443588070cfd01563a395831f8e4382005c1f30aae156429d800b15be2df456e8aed029e2f7a005c1f30a9e15644d485730a7611c44fd8b47150625bc4b983c70cb6) (ReplayFast.packedGroup 6 0x17e458b8036810f2bc45778ad113c21b4c9ab4037806e12ac56a90f10bf62bdc2fc8087006e17a42ea80350a1212ac56f8acd15b62b6448e86c10cce11cc369863d096601e409184bf085e10cc21b811514de454c1eb886b0e4e30dc41080af0b4e170c35941159162045c7014087806e54a42558ae0806f43c42fd8af70bf21a0ca9480870bd2055429d8b23116e11c401b806d16960f1c08a851d02ae029c5564115900221b459840378a121a0c01b80791162045c2cd850b1c063fdc1a7818f041a20ac65f40878bf62bdc2fc8683164600d4a9485090956186c59784b300f217c43478685039e021c28c8f9f022a045c2cd8197298e518c9c293b91f2a5422043c6850d121a3c2fd85f900f2186c128824f0ff2532c467808684a317e42f486cf04a209348b7824b1b2e0fa422146cf8d121a3c2f4861b17d609dc3118e090d9e48a470141cf8d0a1a242fc85f10bf601e42f4861b074a2cd45f58623039e233c5998087810e11fa0e7c68f0c36146408b81ce966b0944126916f04c6092c6cb83e908863e7c5e78194888713d42218d8500cd2cce70188cf18fa024c0ca4b3196963fc45a14b2f8a1217e42fd85e90b2a3d044764b238bf217a458bc64d1ac23d2252ec559165522de45b8af70bf217a401a95290a1212ac25985830be20bb452e8b2a916f2bdc2fc85fb0a1222dc15786830f26045c7a148b78bf22bdc2fd85090c361bac58b84c90d062bdc2fd85e90a121e4c7a182b7116d2c5e28486bd09e604f419f8b9694bb291c52e4af78bf217ec28484ab0c360124023801b002a017402f83d9175611fc2c5858317d60bb44ba891f15ee15044aa4af7910630f41c3916095af012468a4aa58786558a53dc6770e5929160c690b893e3158c3c9478b8cca07f43c5497f9a560cb467f49598c4a1494395492388c24f0425a48dd92463eb2438c50900851fae08880b30fd51e4e55d85948e2f15846c2856308811b3ea63852f032d16ce166824b0dfa276c808866f1786457c10a8027003e356c055847e8b57162c06d9020892723745e643d9809225fa181d18112c645e48be428f924604820b2c3b7051e343a02ac055154a2a74044c08913e201545528b3502ca440c522830316660f0caad91bd14f50c0e1818b37202205961818b37011227c40b282bb05822ccc33794fd00aa2a941818b3712b202240b282bb13e20b0459983d9148a0f7453d85d5212217a459843d98e0219bc12786490c661b2c1cf91ab220224f4355416586062cdc02a8aa507ba29ec1d98b3507b2217442a886120021ef42498b330cde19247f28165148a0e6ca28416580aa2a94380824f0c6611b44ac91ab1362053c0b284c10a422c8a249c80710423e8c1818b3700aa2a941ee8a7b07662cd404489f12ab64a5c52285d50fa62cbc9cd8b31283607dc14580b315ed0f6659a8303166e022402a8aa512b20f641cf87d3165e441c29d902b20e23fd41c1866f24350f662d9849286070c0c59a808913e219a438e8055154a16cc781814f02c62c8c870900310d6219c29d9071186e1cdc1ec8b2f0fa6124e5228f6724290f6602a8aa5049e0e9440d81dd015616cc4ac86c10e4216ac1cd8419148a37a41c143038e3a022402a8aa512b23fcc591830310ce3f7432983d915ae11c4781814f0a3a14eca4a43d98ca60154a4b8aa4860702244f883d9060655e4599440389461f8cabd4303811227c41ec8ff1111e2cc2044c055154a022454e8b3481130c0c59b808900aa2a942d98f67080629ec886891b0726226c598440386062cdc04481e114890c0e02a8fef1549022602a8aa5294a29ec171839f28f62cdc36b91ab029e445c1d98959288a2c8c87c808915ae11c47e3910b10e22cd2044c2e3073e445ca4282a1070501562018a7b09262cdc36b82df06062ccc0448a4527c621ac403805513e247b41cb8b350d9e41ba02ac0550e2e2cd202ac40314f6124c59b830316664f8c125886b100e196c0448a450b6630a402a8b2e8e2f2bdc0448a45080629ec2498b3706062ccc9f1886729662c8c839853b1fba1c5a249c40314f61bf41818b330112291436583710f26124c58b8043022254e43758b99075636e2249c40314f60f2c16f8793180a0ddc3d58801182e1bf40448a450d96124c3758bf715ee0c2459186bd08e656723c9c089148a0e5c3c94c1786062ccc7648492980b0224522814f02ae17dc5914493880629ec1e582df06062ccc0448a4506e254e457b85651646055c424847306ee21543d588012b36148429d8697241a568459a440389262cdc0448a4508061e4ea898b3489270c0c5998089148a22e424984e1a302137e26f804289270c0c5998089148a124c59a836523021cac02186170905124e39889f106062ccc160865f0112291445c82e10b660e5c420867d0baa0d94a2b80431d921384271917d06a251e441f430386060e5c2498b37182e19bc2d9879329222c8c602870a8f271e4c0448a45183229ec60fc963237e46042fc925c98332c5c18183970f260224522832b0222295c6dc4c1792b21b043e08b2e864b051441f83248f2702241d58a4489270c0c201c3970b66240c4f884931f950c0e0448a4527222cd2163c3af1ee102261638b3701123cbc59a408981122ccc90b8c1710a90b1e0448b33072a0b747978b35242e216c42a879d1e76)) (q (ReplayFast.packedGroup 6 0x732072c1e3009601246958cff02520c4407283fd1a2205d469f42f980be060469f8d5707f6016c2c59046831705fc0c582fd1a45099617c8d2504ca09c41338d3f05f70fec02d426585ea006417c8d2503c6012c024897f1a56088467f8129009a353c1a48caf005a0d3c675811305f61da469f826500b603244538c25089a35649c08d4a869f0bd479f42fd87fa34fa17cc04905fa0be46758d3f030205d468a4315a3fa352a0f1c04d1a9e012467f84d51aa2018c02f84d31366355a0e6c04b1a5607340248cff00ba01844bf831519d63cfc17a81e30eea1de43a4874f11fa3574140833385ae016a18ac2fd04371d9c089400588d2086c2278005043e34ec02d80dd007233fc26a846901ba00e467f80e120ee15cc8a64005889e08841a480971a4604b4016873f0e9a00143a2431184420cb44eb422b8dca3542101c68704b904ce17f80fc80b7016c70d822b039e401c067813318b2072403a808c839f016c70d816b1ade080c0e78e83045636bcaf68e85089e209a101c05b0406386a0e7c05b1c36080c02d8e1b039e016c70d935b1a6605ac6b7805b1c3608ac6d78125026603fc3af875101b6116c9bf809a852f4c8c8a88f9f09c62f42101c22b1b5e039407082031bdd08ae09d813324d1080e0b58d6e839f05b466b41339d12162c70d805b80b606ec88c93851765016e74481c104063a1402d84d309d613bc74182971ade00bc115844f008a04cc0e78ef68457031c0618cd723e634ca0e7c203039e39e4115822f1ca63a2c2d786ea839f016c27581cf18b243045eb833f1cc2088c5f28e8a852f3164106d15102372f447cf405b839e06ec62c9323023601d4106938523e6016c046420d84063a1414b9323039e046c09e8d6f02420d2469980c3035239fc1a5822b0382083214bc453089e3a04741840b23f10836017813320d9073e07781ce84073a2498b9309039f37bc00e81a1267e34ca099cc59026a04cc093812d1d0a39e46d78d6f22a2039c991833f0d52138c35e41cb964a150459e412383820152029c3a5041a491c32a801f039e014412782510f8a014c7fa80ab074a12448a6819d23ca57b437740539fea0944084814327da45343774051841a007c12783a5248e094432a81cf0f8a3fd480792b9103607440f581cb04723b9405584810ae60c443ae8f9f0212050c98193ed00ea048c25582970bfa20642de84d3062a417c0288e1d1a2e3e1470f8c6100fa47d43f8405180a2014c68e8d9b1c22026c19682210f021d3a029c50500ae014c229809f1c1e36643a7832d0f0101463fa87f10f061d3404f809b00a2344c1018cee862b048c2b9916d05020c546618cb5198a32f46608c610f0a23f218accf1062a0ff46078cd919b63344019845304422b2218acca9034a32da14bc2970b9e188a14bc123074a45b4140910d07be1e4c2b884d3052e33846748cd319c616fc21d4297812e027c3a582971cde3b540048ee2852f025c6788d671e120a5c0524311874a093c40d8ff50472071403542978442088c74c41cf874a083495c8ff505420e94127881b0472073a128c2f102b63c52106c0ab074a093c8f4820d06223f0440d8ff50472195438081cf290e0a5c85886af084908361d283111f82093c40d8ff5047202ac0358557038a37a40cc84230629073e34380dd05ad021e36b951680cf018c9be40378c86320436484ab16de17cca0a88a30036219201ac0350b16142401b86ef006a051c64586ad17a612c425988b110220dfc0f94035810e019c2af80210a1200dc64586ad17a61bbc36584b1096622c401a8641039e15047f08fc7233629c20e7c8b10103290c0f08a78806b142401b86ef19161ab45e984b1096622c404380670abe1b2c562803515162c2452c9153066627ea01ac037158a00d459e8087096600dc2558509006a2b143778c8b0d5a1b2c010806729022f4c25888b120fe02eca9483eb078e134c30d857315fe073c022842f269e2eb4018813d110e430c2a5821b010230247ec8135037e3bda0e7c4710cce12843f1886b22a62a0a043c509006e322c3568bd30b2a1d543c94067896212cc2af80210a1200dc64586ad17a61bbc36586bf0d5e2b14a9488b116962cb45278541073625cc8e28952804354a42558ae10a1200dc64586ad17a61b2c35786ef158a00d4a9484ab0c36021c03395c5096212cc4588abb0f26073c27a802107d602ec632402191625714338820d1f0e00849ff825123e64e140ca4251a0ae3454128815f07cd09461f38f5f02b61f3a010c2b70042009c05c91ce841b08d410282b3056e008499f41cf827a221c194811921864cac2f6801d039e02e41c8815587d6346c15940678a1200dc64586ad17a61bbc11f8067027a3d0a033c03719161ab428484f50636021c5e986ef0956186c0aa837f0bd610fc1068f7709662f644588295127e4324033420d806e322c356850909ea0c6c35786ef0956186c5fd824f219211fc1c8801f09f9055601b8c8b0d5a142427a86cb158a00d4255861b039e188c5fd40878a1200dc64586ad17a61bbc56280350956055406c86cb028e42cc11f81bb0d5e54a403c85eb039e093c10683b326d20f6c0a78087002728cc1cd8012841b0e440b79286839f2b7c51183c70025055628480370dde051cae284b10966162c40883d906fe22c43d240378bd2) (ReplayFast.packedGroup 6 0xe5c55488df120e04446e584391269155602680491d4636e475384d5129d134600b8015009223cc4898985072e134408881691326055c6c544f9ab62012c27c89ad11e622ac48981fd072e399a27cc333110222141da839707c63a7a15fc831057e13e41cb86b089f326d419988ae857f0174030883105ae005c00a8047009213440b482bf1a5a244c160888489a3158475642bf802e00540b48df302ae264c199889884cb073c4da8999122e22bc4a382c1189907ee47988f1116a1964268410faada043c2558017002a006c23f81690cde28b20fcc54f04c9043e02380491fca02c62c58d14815f56ac76d40a580ba018c1768555097100f602f805d008e018c002897b0dfa00f429d84bd096e19bc32385510922156c24a8633048a1cac0528937016622647f781c90b5e13ca052d5b100ba018c25e8c810be61bdc4ba8967126a2584883866308e618f47f3403d857e56c4023800500be0174026804b007a012427c86b3128e21dc4d780b3015e02c44578831039223e40e080a51b4238fc0fd81f9021a043c79c46b380ba018c17684bc89f3017403184b720b2267a15fc047000a017c02e804900c2018c15f86b309f212f449c9011016622741ef81c9125d1acead882bf133a011c002804d009225f449c84391b9602cc088889d106223aa15fc6b3129e1c0c023805f009213e45d782be8d67134cad88047000a01340248967126a10e40598dcb112620c447342bfa4d256e2155c2ab057e2c42358c8850666244a354c3bb122d17ce2cb8599134517b60d58d008ba302cc00245c381660f5435845af802e005440945a7809a0124466427184e206522c6c439135d159e02680492705142e0a781630852241213fc6fb05da19c413f44fd809a012c33685d289e7011c56b43338cf20174030828105820cca276d187148a010a25fc1992a020672221d40d1f6110fe8ba89bc8483090416b443b8d963bd435e44378db60b0443f878b1f76181c8624433a7361f345fa41cf8a9e073a132c5612a8e14d20e7c56129724a1431286770a6a19bc1328ac713aa010c1608595039e10ae06d922e84cb107c2b092850c4a14d40a785310e5e0ecc1328f3b0f6652e42158043168d10ae2ca890b037646e2132c37722ea50cc1324427908251da212c66f13b9107e5738b6515ce2ab220ec0b3228a2e541ec4403901a3ff21ecc65d12910f5e33380b308050d562a1907d10ba215442f87e31df21ce488a434f87d21bfc23b865517ba521219fca3124910cee5188a66864b498c0cb4315a22221aa188c98d0dd50c2e8a8819a85fb461491686e685f3190c2f9427f8c9241fc4ed82cd05ee269c234883284cb328c41889c884af14fc0ab8256845711cc11542579e9e3d2c400956e84570e5c0ab8849077221548d295a10f561a5c2b3421f9c7635240d28dc2843738dc8848df883c7023c12b80b8839b0cfc2794129831a2fda093d1f30325039681b870a813b1b2c37e90111fca0f8c1b282e112c646042fc88b310f60d441928514812f11c472c407f81de447a033c4ed06a9001603f8067000a34fc0248d1518ca0e04482406780ce01fe6ab858b1749019e0248cff1a46049c1b880051a7e025c69d805f00ba01840318bc11a2a2e8463281bf038245840ba852d19d600bc033836f0d960c2435e4067812e34ec0268d4f009634ac0248cff17820d2419d898d17ca1b8c6ac8d5104461354a30400580fe0e5c07280051a46019c0b691ab120901fe0028d2300ce03940c3907312e9019e0338f3f195e00146918067030635540948d4b090a05ac688807f012e34ec0258d2b05ea0c5c04e8d2482530014691806702d6344403f8caf012e34ec0258d2b0036018c07282f5062e349421384810139039679f8067872601346a7804b1a56012467f801919d63c64692806701ca22849c08f471ab216fc2e888d1073626ba072c01b00c610ac675804919fe012c6958f191a4a025c69d830b0726402a033c0051a46019c17a80e480cf012467f804b1a563c646928067114103960268d4f1a9611340248cff024a03f43b187f701ca354426a850281cb01346a7804919fe049407092450902257a033cd4b009233fc09280e1009a353c2d1841f01fd00161c9804d1a9e012c695804919fe06ec09380e50252349445085a3039a32bc9408f3f19d606740338d4b0812078c111821f083a356402d8481000a1f5c2c68d5083c701346a78d4b089a012491e8cfe80cf01346a7804b1a560d242d88d5904461144784848100cd07360948d2504ce062e1ff805a825304a467580e51e7d04a60258d2b00923c6467f40e5809634ac0248cff01ca33ac09492810196016c1338f191a4904a617a804919fe039467580fd0ebe1d6c0178127037601346a7804b1a560d247058d59025234940c5873f009634ac10f805b012e34ec0268d4f04ce32bc002822a831701346a7801b089a0c52094c2f5009233fc0728ceb01fa1d7c3bd804b160e34aa072c2f5009233fc09380971a7601346a7804b1a56006c03183171a4a04a40728caf160e1ebc3bc844d0e9e352c13f809e81cb01240dd80e4825306ec024928101cb05cc68a40978096012467f897f03c6099404b821b19d5025e0c58caf005a078c0268d4f0036018c17c8d23012e0394228844d1ab2352c21391fd266a120469285a30076))) (q (q (ReplayFast.packedGroup 6 0x19740e088570dfa15cc3818677049641c405588db08ea11e424c95a11bda216c15d8797200a3fd48ad83ab1546077452191e7060229e41ab83f507c22ef41a9911b1c6d126636086c3164a0afc521403d94f2126402991030fa600f41ef8b25165227bc2198b270ce60e0a24cc051165a19443d7805280a3155402844218e061e9455184210f5e290a210c70307361f0201bc3c70e06126452186c30736108459287c1006e028c59444998d960b841b290ed164a18f424c8393072e45f48c58aa303d20414a528891235627bc0af80b10052234c991841310d60d44403883f126651dc5944499964a10861e3872110aa3be424c42cb878e02042108aa3072e0b2a210c7d301010b2e1d58f6b1f620afca0385d508422b54320890313de49b496d8b2905760b2416583630dae29e23d7cb2b0fa62c9431e86c1049e1f041c987af10d6219c61b8737220e14ec83880ab0706206c8128de88f830f4442a8ef90f5f1e948c8919b154640a45bc43d196561ebc3908b25057e290c02986c31a522a8c6fd870d16520b7453c83d113de519c8f194fb1d2d1ebe3e08b2a8f4b2cac5ef8a430f5e56043d28855164a0afc3e0d071238e2b523d7c39716551e96ac0958a8f2719a4abe478b8096236a21dc2c100b50016002843a822b001408a4051800a01423c2c0050f25014e00280528f0700144f84781800a2df238ac0050e29029e00280a6840f0014103400b800a002a3bbc00515751dd6002896e8c9f00143274007800a001a2f8c0050be11da60028e2c8bdf00142f74767800a44ba247c005091d1d7600294f48eaf00147254755800a38a23a5c0051a050dee002837a8e9300146ec4745800a2f3a168c00505a11c2e0028d908e0f00146d542c9800a0b2219ec00506790c4e00283128d9f00148f546b3800a4a9a341c0050d051ac60028fcc8d53001454742bd800a0af232cc00518cd17ce002890c80d3001403445ed800a207a2e8c00518f916be00290508b4f0014826458d800a252a2b3c0052055156e002901e8aab00146d64533800a1f0212dc00504b5142e0028be689fb00147eb4497800a125a27cc0051f9d0bce00282f289ef00147d344f3800a3e92268c0051f310e0e002838288c7001423144bd800a1d5a035c00500d510a60028f5c87af001429943c9800a3d52199c0051e850afe0028f2084d7001413542b1800a3b92155c0051d350a360028e6884cb001472e41fb800a390a087c0051b9103ce0028da4816300146cb40af800a35c2052c005127901e600288b080c700144224061800a1dda02fc00510c9017600288e8809b0014470404b800a225a024c00510b100a60028028808f001403c403d800a19bc1c1401ba5ae14742388ad2802b38c44e540058036253c00a8005008e01240588047002a0014026804909ee164c4a6401b802a00140238049016200140238049129a00542c9804d0092005e0578ee0802b017c93484f3000b00f400d8005002a058c8114015920a00140a7801500ba018c1dd8017007a01848ba903f10de3fc402584fd097901860a780150852235a025c015135e2f7c468403d9736006a00bc017002a053c214401786e2001400d853b20e6267c1d580150e3a011c0248ba51fb6408c1a78c64800b006c29d80a5000a005c2b3894e802f005c0b1814f002a00f449a80151f5221ac43388070e6e012c00a86670c0a11cc23789210956264c90b94770cfe232444c82bb07420954802404b802a3ea44338fdd25664a0c1eb899120ca226201ec9991eea251a00bc0150daa00140a780470092005c03086a9122e251c60e88671e1e45d446b83ab00963514af6803c8097005448b86d5128e307443587e30cce1c7402683e907ce0d3c777892b00964a4a030c50b002900f602680491d6636f426a8eb8802f017c02e806100c64582002c01b0a76053c00b81630abe54f42c3858b002a1c740268047009200f46328005219a0fa41f381a51dde372c02584292b6623fa025c58d128d00f648384291311005e00d80170a7654f44ba89550a82247a00bc01b0a76162c030805f00c601748b0953d002a0f1c02380490956005c1d092b112ea1c1c4b680150cb655e44358807227e19fa00bc06100be018c02e9161002a1c742b885870b4e01340248bad0b161c0400b81091916380c5f2836f05620e043ae401b8036017c02e8909007a011c024801b0a4e56e201ec01b007a011c02495b8807b005438e85830ad9006e5d181711dcd00660b994ca802b00f44bd810f002a0174030801905ae018c7fa84b880330f7c1554015821e46dcad8805f002e00540248061057e0e4c1d5801906de006c4d781cf136a23e448b88d713320a341ac88af27aa05a44c481570222362200dd1b7021e0afc1c983ab003256c400d89ad11e6244c46a85990d860d641e488ab0cee4f544c28233250a264a00dd1b7021e0afc1c983ab00320ccc030805f06de54ec00d804b10fa220444283e3076a266a025c04b008e03ca00dc043072656c402482bb03f6006c4c088d106b204446da401b8cb237b435f86ea803320c4ad8804d0096011c0248265003218e44f38005066621f445288850d860b748ac83b921ca17542f640199062005c00a80190036011c45585d112850afe15f91b712e90afe8db810f057e56c4026804909f24f5426880430aaa) (ReplayFast.packedGroup 6 0x52b2163d46901cb0394163948915c10b1e072825500422b4c01e808715b60c1c43390b51fba053c959826d88e62b32072c021152609b457080e50c122b7a136c6cb15ba09b41638ade84db00f40438adb00422b4c2cc8add072e20c4537826d0d8202b62998ad88043021c56e80ad00424e4456f83b7007a41c41e08a9301ca0e6457043c195ba00849c88adf00aa26c426083c11fde2b821e0c08715b61b4c3b08f06876f4e4456f86cb0af22ee457082e306422a4a056c0ad15c22b740438399859a1924a948671106253b2056ca3315ba02b453781e115be2a7453781e115be1bec38e83e7135102b61e3808715b62b74338802100aa07047f8886d0ee202b45498321044902b61e3910d22d20e4c0a788d9036a0aec0568c72810f021c56e4315846600f2043c88f12662b7c9998c8115b2165c360808715c23f9418a956d004200f45698acd08e60e6451986cb076b161c1d64399a0220ecc1cc8a93005608cc537439982ae0b741cc924f25650d4e49985e90d960eb437484e524663cf41b69042862b24cc2f4866d29fa0b54a77408786a62a4c3368a2d08da021c3c689d90cd224cc2178acd062a4642043c3531526021c02a8021126619b4516841109621102043c88f15be24cc1a98a9314de0f0436b933319022b6431e86c1010e00f4a228acd1466199c4654353911e2b7c190c3bb076a219c7f88adb076e2b74190835315b10ede1dd8965076b0e5c1dd8f0f0e6e22548d287211466053c56c8443280e3e4c7d8840d15ba255c29d853701c908de32990dd00aa1b1c1dd88c3217e00f429d869f10f220044338f0f046d08961128ade86a730a431e895d14de1e344ec43218d920c845f18ada86430c8401e83bb1fe2219c7878737044a46c456f43218642219c1dd8ff115b61b245f143218776423c56f88951f2628ca11bd4370d4a0f4c81840e5aae200f611b803701ca2cb401e8352860307041dc8405112a1ed2072c0e5165208dc01e830114862cac55190110a660ecc592863d231e27bc41883b081cb08dc072803d006e01545958393154619e41fa832086030eac07240859062027201bc037165a0c0459482371656039401e8aa3076e29e41da808513de4f5458a83ab14862b9444a879a876f00dc5968301165208dc59583d1006e20c45964037846e2cac0728393007a2a8c1db885517c200da1dbc23716560c0459480e5007a2a8c9a983ab14850c060728301165a12ac56a8af5075614cc5928597046e2cac01e8aa314860ec441889ef048e4c443358bf08763404432483e320fe17ec2f485b2860308dc59580e5007a2a8c01a8b1507562b0211bc3b101cb039411b8f1d165508de1db803d154608dc53c8301165a30a45cf8b251f26290a180c03d154608dc53c83b5076e0c041cb86fd2a523a7c1f18b1513b612ac0888e09024236e211bc237007a2a8c1cb883120ea27bca478af4876f0edc5968037165218e401e8aa3072e0edc596890313de092c32d8c29173e2f845928a43106a49d21dbcb29076e0f464f780858cbe02121dbc301007a2a8c1cb80e50cee1cb41f093d514f22c540888db91f6a45448e68196810b18e401e8aa3076e0b04165918f0f1220dc52180850cfa07dc2ea8f6b28362c949d48b26860300f455183970e060c0459483d106022ca432484290f1200f4551885d10aa30dc79d8421165a404429983b3164a4f4c4f78af5048e4c443358829013a290a214c03d15460e5c381873707a31c84592853307a22cb2180c03d154601541fa89ef0cf20e5c38183010f4a2cb21fac639059620dca3b42cb872e214a072c0e5165a0b2c1fa8b5b16550fd629d803d1546249401bc03714f10b2e29d80e5165a0b2c594892900a90b2e0728b2d007a2a8c4b587a481cb14ec165805521722cac01e8aa3072e1bf41fa8fe5202214cc1d98b250d8218f4658885d186e4f4c4f793b717d2039453c8a4305b24604365887b183d0fd601e8aa3072e2ca43798321860227ba165ca5d0a7600f4551864f0b0a3f9484c86b7165109061258428807b2a7401e4081aa2600f61d28b2b007a0b2c53c403d86560204171803d28c646ac0af910304a2093c1d289b107ea49fc9df87750d660c84368817304fa192406e824087eb0204171803d065626c412883a52206301c8d5815f13de2c9c43a81fd277a1c540148b15082604446d1843915e9020652183f514f2014c1288b2b074a00f44f787010736428c0408b29165a192433784752a5212cc58a8121111a044467a80b315e911d62ae90711d550fd659583a505974ddc11bc037165900f61d283f5165200f45ad8fef0d8e015459689290a763c6a01ec3a507ea2ca45958639221a0b2c01e8ad50736290ca448b2d0fa62c9453c86d7077e3f1443587e3100e08dc30b8af511765084a96842f0baa17345934237874a0fd4594910d14f20b2c595839b1486522459686d7077e3f144358807007a2b5412a82370576549457a4237a356057c13b88ef197e1dd41b68571046d0fd616583a50e022a74595839b148646ac9cf948902e62cb434987af06da1702165cfef165a0e948868a7904aa0fd402a83a916560b2c592863d0d824e9a1fac3bf0382466c644886d113e290c3b8835705c642d46098321029e057c0b5927103662c54196871503a238321a9c7a515450c06594863915ea)) (q (ReplayFast.packedGroup 6 0x2d605a809a81530b241258655244a09dc05481ef008d0cee4d88bd107cd0c8665d8caf034a332a18ac4cf00510c1e1e7847302ae18fc35086950d361a8ca0b430181660b0432e8f17106a1e1c3ee8faf28850b1e19f833a85731bdc239882c85533cbc5a5428f874a4ee20a9c47102a5081693e82048483131ca668004840b24b425c41cb8b0a0c02044c5f100ea1d5201bc677006e4a14a48808915520814396872b1062072c1bf85e912660a6c348930b08b6011c1a98515125a1bba0e5c481096900de41886770e561cb40448aa9040a09049ea86fd006e1b2468685e721e6427414782a90dce1c5c2c48d14806f1cac15c8241058e1afc3658aa1006e165c35086011586072c54d92a115710b1e84e868309021bf4147909d0e5a1cac1838587075a1bac25c9573125a034c1638d14860f47cc68a898f29890c062c08776858f03dc35e8319263209d215cc72b236e09062408241155a223c25a42418ad2300c38190cf058d02261208301060e022415c93d51541022604485431ffa202c84a803c860f2ab4180c6770b7a0ae41838241062a2c0c396872b0dfa120419094ad1ee21914180817d09062e6468a4321a7aa12d218ac72b0ad21564a56864b156a010c276955f0dcd090615c8677090252449428ab104822adc840905a848319dca4892851562070437e87031ae6436420f824115650c1e15c86770d8e1b241839491250a2adc559958f15610c1e36386bf05722a849ea8aad058f120483886410e12217c39c8ffd01110ae62cc867710620ae416386bf0d961b1c0449285006f0c1c83c8036860f29b4517823315790b1e54c84d30b7a0bf437e828f0872372c0888a6a857320c418a82b915321b2c2b984d309020b1c37486e71b76434c28a42b9862a12042b9830705720b1c83f43158902416a15cca9f0c82150c15c430789a619dc3958569210212d2180c64500410b1e2ea85e910762aa215cc1c115ce215a145c53f0e0909b66ee879284cb0fa40668e3684ab09349fd423782be1dd2112c341102907fe833819883fb08a477f41c381d6263c0c941538c76196c86a869f0aee455c3f788010fb604d422b850303861474aa68a630fe103966dd9268816f1b2c5e640ad86c207bc40a40a594824104524401b810e2b7c00d8ae1014a021c56f83a900aa021c56f83a70ca6004c00d8ae10e3214ec49440a5846e2a4a043c01300362b8432d863906422a4c0438a33242e0e6c361885d10aa201c77c8f4514de02944ec825507b640d444d8ada814b004c0438a33242e215477c801b23222b82043c01300362b841908a93010e29bc1d0910d13b218e432d8152810f006c57083211526004c9f188671fba0cac5fe8aed007a053c4d884c104da148200dc013010e010c00d8adf230e0d5c5818ad3153a2a4c0528831253e29bc0888da1038246dc02a40a5802627649c795131465006e009867900362a4c7f780a48037021c00d8055159a004c31c804306e20ee4115803d0ac24264a9c89d92302463c519401b80362a4c1dc801307ea27641258677072e07040438ad3015a28cc90b889505ba0c8c42e88550f6a29bc79d840707c20dd415d860d0c26304456684a515b502b6365801300362a4c1fa89d90cee0e5c1dc81c1010e010c37e824115b22fe442e8861100e1ef420283570dda17546358acc8037006c056839b288a28ca056c01b0382004c31c80ad146626c405b89d907861ee205bd02f07be0992056c013010e2b4c90b885d10b62184410879d0f7a2b945528a6f13b2246c15c8adb03ee3edc566401b8382021c5698573002618e4381803d20e202b4387885b10aa21843ce90010f7a006c552814f13b245a4a44861f14dd02b6009808707260e6c519937704a21f4c4d8948914de49fc56c89d908662b6a043c08700aa004c33c93d5014b2764160957500b5021e00985732681008606981fe8027004c05b802113b22b740438a3300562a4c988903f10c208941ca87210159021e05b8013014a00840438add0056027205bc08715b629bc36d802113b20ef40fe80a515ba004c3378acd014e2b4c808949107c602cc05b8645074628cc848908b0baa1e7ca7e8fa305760a2a05bcadb13b229bc0fe855d20e239c405b8d54814f0ef40fe8b890872208c41290450e764e1a052cadd002600844ec80a5152654a45698acd2ada25a401e40a5810e008456e8013005629bc3378a2d014e28cc365839f220646ac43a93bd014a1aaa053c01315ba54a4569802113b2021c56d82db06b240f45664013810e2b6c01089d90cca2b7457086d3078a039456f83211f862a4c43487010f3a029c519801311ca103c53740a780422b840728adf06422a4c56e82e3073e518c4b183630bf2029a13fc3a10acd039656e802113b22b840438adb0da625ac07283af146503964b5839312e20e9c54940218042039456f839901ca2b7c56e883104fe3f92072cadd0ce2008456980e514660b1c537830706022a4c37f808715b6092c4ed8acd08da198c57281e10f3e2b841ef84a486030d641cd8bbb15c24a141808054860f039451982c714de1b0c0108ad3010e2b6c2cc8314858f20c4570832128a62a4a072c2c715260c1c56f832115c220c407286ff0d960084569808715b629bc1478acd05fa0444948430781ca1b2c1838adc8733182457043078aa6) (q (ReplayFast.packedGroup 6 0x19c45f581fd092e094c15543b58baa12ac00d8541007a14ec25984b1076a144c2c3806309a20d7471881d5002a14c489282391cf50d7625980630b0e001c1ae43b58a7612ac00d8541007a00d4258844709661754ab686ef1c7a01e43a58345253e0ed45908b01168a2a14527846f0cc610e457287a109410ed61db83bd076a29fc0f08a48877b29c40f08a38876b11bc21c83b4876f29dc0f08a40876b4a0c6bf8dcb1daa038422b91f6875f47843c84015aa0e00521d3c209054a2fac23e847b005105360a684f70b3d0d160a1875d28320d121d1c61b073326a427b83e68707083468a435d8a2616bcae295070652144429886bb1c6208ec40881db09a10d16a838536867f1c1ca7e432d8b0e3f92194d0f10b1e193c2c08fe51696153c01e858f0c9e14ec01a8aff078e0ca434e910f1fd90ca630884c3163d0c4e036806f0e9241c20f8c1f11cca0af62fa8682856f20c42b182b708e2459c15e901107660ca450089d3240e055c401903f22ea27249d6831286530ca42b19167056e11c4556832d0f523bc41ca84c11172294a196d4db240d0ca615e90110766158c8b382b710622c144f58a9f0986091c6c683931c320c4e1b180ad06650af62b19167056e11c441882bd06262c4c4f58a9f0c76197c90387ff100640fc2444313906227e42b18831056e459c15e84c3083a3bc456342bd96c22c145008ab70c760c1a15bc83115a6130c8b3884683274c8c8cf8192853b0f1c4ef88010036414c32086970d3a4592120c66f0e5600d41da82fc845f174c9d585ce8093148c024422781b657b415e41538a7a054a110cd671d9a113476a41fd899a105a0eac6af0dd103c605580f081131b2c04441d18dfe09020e7c54d039d06be1de843683531c0489441a38b163da209dc38300a504e67f78bc881ab03546af41278dfe0c4a092c13b1315044e0af802881ff064c8e8819c81e319540258f288187030c37540c98b361abc061c5f30dd1015e08c811f099603c45df4021831a1baa001c0210006030c71540038042000c6dc80571a7e03040d581a919b9015e9ad8ead23e600840e88c7119ba066c0648585067e39f2010c05700064ac40898ea308b600842b980db096e120402b8d3f000636e40e88d7501c2049407f81ab0ebe37cc3a8809b03f9044e0938ea7000636e426a844f03a235ac6ba40578042015c75181271d4e000c6dc857318e247cc0468cdd08c211a41d74057804215cc638845b0119008602b81271d4e000c6dc81d11aea03840928c7120ee03fc2298457089e0e8c3ac8ea11d5e3a8c91f87650b8e044c19581d51cce0cbc1968e9f1d2200843b492b080af049c75380031b7207446ba80e1024a010426984d51d4603fc3af805725ea068a02bc0031b7207446ba80e1024a03fc3b187f7024e3a9c02b8506824f049c0d7813883fb05b466e413988ce04e46f980031b7231c40d583a6827357b409c41d1824e036c0a089091d5906be2c48eac835305b46f941a3a1ce3a82093c0031b7238ac093813980064e149584127833e37ca08dc6e30efa2372077c4671bbd000e0018eac81cf0b0c71740038006162c04140e397321abc97e8345046a2f5c1948be500464cf2001c00301c652a48eb8df31d3e039c8f98b6a81cf06bc69f40e381de37cc7488e2b01c615cc0738ea70aea3aac14e800301864c8c6ba819323e612741a484011cfa1f5c757822f1dfd03be71580e301ce3a9c2ba8eab0ae6000c93740e7a62e039c5bf812681cf4c5c9ec40e3800638ac07780e71d46000c73b80e71d46046c75382b71c56000c06183492646038a08dc0e71d461174001933b2611039e715811b262e37cc0738e910342068c9848d3f1d3e007460a81358802016a073c11b262e37cc715800301cd046e00193231d4e113c71580450006030c07180efa95237cc073c1a323ae3a7a071cd751d4e38ac0178e91080239f409a906d1d2208841138e671caa074498a8bc6800738ac06184d309ce13bc7538ea3026a011422780e71aea00bc0718e91000633740778ef709fe1fc41ae92e481df3a9c22780451c5604d463885730aea3aac65f833f01de34fc240849501363a843a787bf073103be7488d75005e3a9c3eb8eaf045e2b22001c0e301ce139c75384ef1d4638ac06180030aea47cc7558d3f02f606846f940039d2235d4753844f1c5604d4269800281c738ac07780e31be636cc74f81a90235038e07180e71aea139c75384ef1d46113c26992fe81c703bc09e80e71aea139c75384ef1d46113c0228e2b018615d406b8eab0bda05ec7578df301c604e402d822d2a9104e609e80d70bda3abc6ba826703fa3952077ce2b01ce06740c98db3218603bc09c8e9f035234fa09cc52727621f9a061c0c70186337408dd1f31a7d039e09c80e709d631c408d8118856f0e8c8fc429d88a6115c22783a31d423abc7518495053a0adc3eb94d709690ebe750850100823abc75084d5025611443e183af1cfa1144016877f0b7a16fc2ec8e6715924bdc0608d3e875f114401680c9045a2b221d4c00b0b290e9e0468d3e853319c414c86908747113c2298ea308163a821ccc409089a106a1bac68326f10d862a08b4283ab102c2e3923f267217240ea86230c65000e01784ff20ee1fc43f980030eb640741ae81008683119c901433f97b212d483a849b0b69) (ReplayFast.packedGroup 6 0x8b618d8035045908ce1df8a80846332e4726422d8a9e4a2c947952f1f65089601b89d284470b7c1e584c30c1e481c26194e684370eac056806ba82201aa0f1d40b0649076e115803c83b311cc21c89412565074e313823125ee09e20e6cc0d0979043e004873481bf05d406f40f39e2e26eca1040b788b202da062c0470ba245da024c2e31ffe1b2c380838f248e18c402486bc815f35f40698b91017501fe3808bd105c60e3c7c7822503b6057c058406982d6306c11d8f82802f005c00cc36d020e304a00bc01706d600642fd86ee802f006417186cb0e02005c05780f317721af426487490e02057c373847f17d5005e3a4896b00320b8c0348fe5002e0a3412794571f1e0e3c2d480c4802f01a47f283330e9225ac00c82e3002e0d94934807f0715005e0348019021e035c00b410f85c6304c0348fe5066600642d7945724d2037c1c5406986660b8c36587010ad2043c35e401985c61b2c38080191f063d840a5800704760ccc6b291bf0dca1af4ae28b9d1f1e0e3c68d82b307d61cacad3887b0ad100660a286cb00d20b8c78a824f003106a611f8712834f35e417f8e56830312b410d40e3827a038a0a6c0310ddd049e33c8cc882071aec0e640418a82006a00bc1030dde09d494a824f020601040a680db2312238c0e981470712011c2db845b0b9a38f40938cd5002e2c6a0a6c0db049e1bbc47181d3028e0e2402385b72439049e4d88f948083373412794cb244a01042ca84b48083093c94a827503a60e3ca6592250352002c0204103849e532c91284b504ea093ca659225075211a411e837481bf05dc1bd40c58f0a01fe020837a80c301fc8a8819c8083058c2ae403b8286506201ccdd31c9256e40d389b91d8100c601c8031028e00ec1b38332807700c40a381c70b5e0054255803524fa4cac2a591cd06fe00ec2c8858b088e52047678ed71b9e3b7448c8500807300c40e38088806700cc4358ff1075e2d7a019c8210fca2d0a018c4b3096201e43bb806100621a3c3c28033032e0e9401a8039076215c201cc0150c3655b41cc83eb1d0d00ce25984b100f212ac01886e10d0a1a243c2874b0c3600d459c898f006605a407b812717c900ce0b1857120222fbc6f186aa806312cc258807900c200c411f80390eee00cc00a95b880671ddc9c28dda806312cc25880790eee018401a8033270a4a7c00a95070062186c2558573042e36040208e411c2e391c6ce822d01c2398c71c948101be190c407829922e5010600a8edf002a12ac2b98dff25be01040cf8dd08083363c11680cb01be3b42019c061096612c403c8777006203140204031802a12ac0178033006235ec9998932818b12cc2588079006a4a7a020c777002a3ba43bb8015008208b411482231ca22e7472f4041802a1ddc0208217095600d42b98679018a34bc06f8103109a16f42f0845708aa3b2a020c0412245040e3bb8d2f042e15cc6e38a0320da3b7a06fc679266652046e385a31da6178a062c2171c82381c70b8d1f08ae03148364061802a00d40a180df096612c43a580790eee04740849419003a018444140df828606042d6833280c312cc05c405f8c9209f200ac53b0956006c02f837f0bd201842a0803d01be1bbc2898511002a12cc89240df80be037c499837f0c3600d425984b100f2110414a8411127d037e02f837f046a14ec255801b00c2150401e956d0bd224cc01a95072b8a116c259807908823fac013853704224e14895905680c3017c081853b05da037c5a58933085e2bfc33380608207017c33685e90dde144c288833e81bf14ec176805f0cda1ac459e8597006a2c7c49984ab2ada3f94120803d056e1afc3658a830466293202fc0df0a760bb401a805f163e2d0c36c84ab00362bfc23784390cc6040c5ff84a10baa1f843f186ef03aa1fa47dd886b09f63edc59884db03ee0ecc197834d1505040e06f805f0a760bb401a956d1fca161c8ea87ec81bf14ec176805f168600d458f84ab0036037c01e91df0dee11c425984b100f21d2c57f8a83149a10e43318c4317fe128427d85d50fc2431c45f8b3c81bf14ec176805f006a2c7c5a1956d16962bfc330843900c312ac00d846f0a760bb401a8b1f096612c425080790fc62a0c43590d080bf14ec255801b0a8200f4081835d096212cc02f861b00c2089c71e87850ba214ac2968beb032e098c0ca4061806a017c081929f0956006c2a0803d2ada14ec1da84b109661d2c1ae84470c36018406f85fb0d121a145f28ce503c61da43c281270a6e18c4159862a824f05740b181d90001037ea8383450a6e058c1f393dd1d763ad46df80df1aed018625884b30a7612ac00d8541007a0d74346868700c21d7435887852902376c0ae852f000207f43c04103896212ac0818d870d0e1bbc289833e820712c4081812700be12ac00d8541007a55b428f41278956006c2a0803d2ada017c1d141038d0617ec9d0405f820614ec255801b0a8200f4ab6861b096612c403c81270bf6361c342805f0d06166c485907504a61aa40b183830299094e1f483f6824f12c425980790dde00542898706820714ec255801b0a8200f401a86710d6212cc258948100f2111c08186ef002a0b3c02f4103896212cc03c86712ada186c25585fb1b0e16bc02f86830b36165412986310a5e35f409382b3029a040c1d342538d12))))) (q (q (q (ReplayFast.packedGroup 6 0x3a46d9837c817355a405c437d89d239121bac07500da143c2f843078c7a0c1a006c2050a1200342b183a88673134c0888982857340042398fed0a3a1a841b982b8836f0f5408881b706710d9e1ef820485173f7439b828a840b29ec808820485df0f3c0ab8d47215637e2104c16d1399081683a85c103023194ae194a9233e45b41fb41d980e6459c8a4892d01763d6463280eba18655548604073a2ce3fbc028957500e603ac1048fef040a0e94001839b00a2010c02d82c107e20bbc36581d90fa61b9c61386ea85df26f44e289c3137e044428d905481d703ac102d5c7037306e4ae140eb81d60cac1ee91ca81d73fbc0758a81163a2bf44fb80a7168103ae0398fef041219cc87d91a1004a2a0407582050ba610bc58e803d15fa27dc36e87ea840b2a042c18977074a0144102822f808200f2102c205147a29440888cfb0166271a102c39b06b234f474681c5265503ae33991a101d5076633980eb9fde082437e86cb074226c49df927f045e03ac939832680e7459c1028073037314242df407384b23fbc10282ef2156056c8b38fb507020e140a7820900a201cc1e2840d076e0dd402184c308e214843fe88030f3a1dcc57285a108f206ec82f86cb13621f4c86986e724fe42f2039c0730782126c1b3865d098611cc29081d90ffe186424c4073876602cc0398a81076a044456781b880e702cc021837d094a13f42a6957500e50df6261847329b61482177c2ef1e2901ce37e8cf31a62475c648811f0e521bbc444807500e600942fe42ef840a459c7f7820905c60df4177887115020f4c1da83af086e16e436283d085df1abc2cd86e7125a49f495e85d1038a1ddc0cb4205a2ce3fbc39695c30c4e41d4102839129fe1f22102d5c31fde459c82483af00861cb4313914902be056c42691bb0d5e1aec177859b0dce00a493e90bd118a08122e0c58b0e5d0ebe1d783d28b7f00343c143af95020f041e280a7075d16f631481808b6f1b0c3608a2a8b6b116445c856e81ab035412a45b38b661c7436a872320521c7c554866913a61e349ee45b383e6219c39b801b0d8241ec83e801500a9168e1d08016854304ec1508ff48b330e940014591877225422c7c0350ae216522c2ccf9038e3cf2149cb0b16ea28241498b568b03051432c457788d6052c02345758dd61da4373455d8d9617c486986ea8ab30f0450286c10c7a4a8a2aac3e7178a0faa18ac6ff062a00122a9c01f0046176a295c52b0b190c4e797831280673cbc01940ff9e5e03fa163cf2f058d107e797841e8a9b3cbc600454b9e5e1fb229ecf2f0ed914c67978c5e8a3f3cbc75445119e5e43f2283cf2f1c31080679782008a073cbc8e845019e5e2baa27fcf2f29e113f67978b5489f73cbca8244ed9e5e5002275cf2f20e1136e7978c2a89af3cbc5b944d59e5e265a264cf2f132912ee79788f689733cbc47a44ad9e5e29b2252cf2f151512767978a8889373cbc50344999e5e284a24bcf2f1391123e7978a0089133cbc4c344839e5e2a7a23ecf2f160911e67978a3e88eb3cbc55b44559e5e28ba226cf2f122911067978abc886f3cbc53244299e5e27e2210cf2f1519106e7978a5a881f3cbc5bb440d9e5e29d2205cf2f152110267978b5887eb3cbc58643e19e5e282a1edcf2f13d50f4e7978b6087a33cbc5c043c59e5e2c4a1e0cf2f14290ef67978ac6876f3cbc58443b59e5e2db21d7cf2f17050e9e7978a2087473cbc52943999e5e29621c5cf2f14c10e0e797855c86eb3cbc56843679e5e27821b0cf2f16d10d7e7978a0e86bb3cbc587434d9e5e297a1a3cf2f16b90d0e7978ac2863b3cbc54142f19e5e2cf2175cf2f168d0a8e7978b4284b33cbc58f420d9e5e29320f9cf2f1559079e496927d096d017602e8259091e0e4423d847d05e200a20e6d1f3054646220a0c14102fe411ca65418785c2462c991941f1f1906168eb9323231503161b280c50756462a062c0c5063a307a062c3650756205204ac2eb287d003600685090ac643ec4ad81c503e500369ea83e30a123cdc2b190fb2a6a061ca91834b068e06141a693d507c6158c87d85092a460d0c1a380db1e6e550c31286270c2e54a437e84b9001a079c04a84c9041900360b6800c812b07140f3817f1f3e025442180c50399079e055819a830b158c87d952301b6550c31286270c2e54a40b78185012a0d347a084b9093e3e5c27880b103ce23ea1a6cf2f21f611a422d84a7003600f47738cd506c1061eaa195290312061c006d18901b200321a2c6590b2908260b181f8840f082475f406f8a12157c2a7822d2786131c94584f1040e116c037837507510cfe7978afe8667060c0b58536865f057c78a409d90620272192c6d723810c6e1fc805a847308e490243098612166a185c16327b90bfe2a1801283f7159ca5f81630a4a07ea176c6df13490b3e37f86cb08b2124c930409d8d962e3404e42b798ca42ac86f42b385ba0f4c1bb4299872a055c1dc89b684eb130c52042238dee088a06bc06d01ae09d2067c0cf0f910a5618883e680df01dc03784b884fb06f41af840480cf0b847938eef041e019c5db4275a33e4c8c0ca423b8b0a08ea131c6d909ad094e1d5800284831164116423b8b02002a012c11f024201cc0128023042208ba07ac6bb05d603d427e42358976529a006c67722e20032030c0610615) (ReplayFast.packedGroup 6 0x2c60b580de813b24443e5811480bb058c02e4095802e5682043c3dd0409021668c8d0b1a0902067cf918122a101fe5b88a0916162d8c1838abe80f71c947e3808680d7115c2298ca680bf005c8a188610f7a0a42024c27f07420122023c02b013900e6127870117a201fc0f480b0802f005c02f40198d5e2d348b680c92432166c3678383097d005e00b804700d60e4c0428aed072601ac0238017010a020403d8019070613ac6d3401980d60e4c03d8047010a020400c815b023200e411b88c680730e0c0b584eb1c920ffc01c408580321c041b291bf22fa46044b1829708d6025428a84f302be1c52040c06b002e01a617191030542518a02fc017008e01ec2b6806b00f6011c02984eb07063b9a02bc2d520d1005e023806b0726015c808808102be0e1c034816d268e19bc7f280170a66014c516805f299607d416a9047004e01d4727406981020e4c03580571fca005c034804700f6014c28184eb210502060358057008e01ec0408393002e00ac02984eb070605640cb85ad21ad02061c9806b00ae3f9405e838f0d5e16aa02bc39300d6011c02b808100f6522412791ab02f605dc1c192251826486406e874a8103015c035804700f6014c1c1405780d6011c02b80530969015e03d806b00d2015c29f808080af01ac127808502b6057c0a780690d96459c1c9801900ae522402380d50eea06a440d921924710356035910307661f4c4d884c12912459c03d9267227249fc07e80d5150229f402186c11db22a1c4398ad281ab01ec06a80e115a621cc3608b1881fb04ec0558de881c32d445a989fd08662d3a06ac07b00d6020496b88030ee646b2042d1ab00d501a602a804780d6011c0398015152e0cb42598031029a16bc0e28158808f0e4c035814100320b8c0928573073646ac19780d5038e02140b8816b02da306c0348063008e44346c080610eea3b7c2258dd3025603f407087631cc61fdc768850521ce3b6206ac06b02820b8c1979103072601ec00c81250c9e39240c1815907fe0d9402d9463068a0a6c9de80d4835346ac45686d1118d060e1c9836b0352060a01cc03900b5060e71383fd1ce90506092839b149e01ac029807b053a00f2092c06b00f6014411740d58e2a15c205ec24f00d502161719463237e05ac8d5407b80d60e4c158801b010a01ec03583930ace058c29d83c90736293c02a838d1382100c51c408580d60e4c85d407b80d60e4c85d871d00d60e4c2b3816304b6149429d83c90e020e6c78189db00aa24a4525406b810a2b9c1cb807b017a01ac5578055007a432c29f801b10f20afc4338aa70e6e5592035c0d500f62b9c1b5812500d608ba092cae7010a02f406a8365024a160c6cf412587ce3b0206ac0bd01aa193c2c18ae7072602140c1918b1b3d035603d8ae70726049406a8141045e05668f88e4882830afc32a80ab001e07fa092c0bd00f602141c9805b07f63a4c74a83e9290a08ba06ac08515ce0e4c05e807b0d9603541178ec119360fa41f3829f05c2462c0b58ee7024a2ed206ac39300d603240d440bd810a2b9c1c983b307e60fbc06693dd05c246fc1b2926124265174991820f017a00d418140bd86ca46fc1258e2502820c0a03dc08515ce01ec1d982cf27b901ee03d86490dfe0214573839707262abc7c980d500aa056405594870aa24f0400789d309521d5c05e882f11f62a644998bd110ea29ac1f680610b850566867801b06aa2a6206acf93154e12ac12085b3154102de37f8363016d01ee0428ae700f61bfc06a836b06ca221a03dc08515ce03541b283e715ce021406a86ff0736370403d8159035e041418641af8dfe0c646bc836506da1b2c1c98f611cae0b9478c86e71cd64afc0eb93b30bdd05661b2836b0d961b947b58bcb1d8a1af418c8d7905ce0b9472b80fd1e3208a43af8e6b0ef63e8410881e50f1616947928eb080f72b9c042839701aa0e6c1c984cd099e1e0403d8317035e206c72b94150dca110c7588ec50b4a2a9a03dc4cd0d76145c7b08d7903d203f407082ab062a1d646fc807b02b106be57386cb0dce0db41c987691c6e0a346a040d58d960e4c606846301aa3a4c1fe83fb1c6e016c0648bb91f060ccc2c2890a81ab0f9c170845922fa46044b1818728ba45e2042c3cf035e03545738fe50af20d4c04283b0879f06bc06a8ae7072e0f4400d8037079d0f460d780d515ce0e4ca4383cfa02203141f143af8a7e00f206ac397075e006c01b820501aa2b9c1f19181065a2aaa1d7c4ab035f03541cb8aaa81ab2b9c1cb80d500360afc867839701aa006c31c8393035e2174403947713a6521415d8f17153106be573839701aa006c1c986550156095437e86cb29f214ec0d789d30cee1e2c082898f033506bea7c853b0c7251dc41c8835100a1f740d7803d22662a620d7c281057e2a9c9e085a707ae5324873841908c223ec2da90db24ca0c0457d40d595ce18e433c8397072612041129477106e1f5439b83af007a06bc83e8055040a169c6e2954505ca035488041afa19e43d47b584431552175445c81af14d50ebe243950f08323ec486743918786274a1c2c5330b6d0e060b18382812712d437e8fe517f6024c29283828127094425a86fd01ba12dc5fd8fe51b76411c22d802b2a7e04642d183a5070207ec6ed85690126105427a438184a2014c6dd810886fb)) (q (ReplayFast.packedGroup 6 0x1460098b49018e00941758aab02ae0ee412b805500a22a04a9d9131163a1e9c301811109b101460098b49004a20c44fb87a915f9004e012851705d6005c80b8aab0192004c065853100a20152065c2eb004a005c64f8afc819312042a0829c804b009401e80c901962c7417580d100aa156c0398a4b03c22d22068c2eb002e000c1d08a4b15ca1e64148402581922aac16f80d1065603fc14083e3040a08cc06582eb02022c741498b0b022219cc01293b7016633dc5b889771b6d040655580c9065603fc11980c905be032c17580171a1e07043d387ab1e761e743b887b3080e06dc58e40ff95560324068803d05d627dc00b8677250a08641918253149503460658b1d01920cac1f38f0d0196044419583391b821be42de40cb807a0324175832b045a015406580ff1496034402f40ff877e0bac00b84c70d9617dc2c689b1177e053c9ac8aab05b250bc29d903f21c6218457491c7002612547d840cb85d6005c5a481e1000604a452540c985d6032401e8a8108b2292c00b80cb16922f7c5558b850d922cec39088551df2448457e40cb88b2292c2b2873113ee032c8b38aaa81a314eca6482fe81970baca5c853b05a5032601e8a8101922d248b38b4901960bac02a82191556005c4188afd13ee35cc51b8013029e154423b865501564e4c889804d01162e4c664872925fa3192065cb49163a158441890fb15fa27dc5a080b30872153c0fc93c3215611246a640c985d6005c00183a5163a1c741758aab1776292c37f83ab059e2f440538303069e110a063c01705d502de00b8252814f0d940c34099802e1662045c6551116127a03bce9d02fa05bc0c68b668017002c001405d821606ac27a84c10ff500ee25f855101fd009e228810e8033006453d9011004e016c8b6803b0856017415b919f030100ee53d9011004e016c8b692190032081428a4027804e006453d901113ca009c808801914f6081401d8b5713fe0f0c05981c11c6e3cdc6a3403b858200640138a7b13d9009e53d9011040a00ec013921b08750176068922e804f022c808802708722bf2013d01114f6006401d80271d6e00ec00c872d14f640448248205004e017404c4027a0924bec2248447004e01dc90c92a50511022e01d8a7b20224124102808b0133486c02d408b85822d0202ec61705060a1c7368d4f22e6074a01dc0190076010c53d904900ba27d403f85d50bae431c4f9407f97fe3f4c427405d94f6278a022d0a71d6d00ee53d872f202241241028a09142227a4022803b13a60cdc02e4045878228142ac853f141a098c35a86c921ed00ee53d901113d24124508843900320ee44268eb6805f10241fa80a7081d006653d80190e5e404415b812b0aea068c5d64021881e452c2104019805e1bf439784e711521b240108019293a1cb432b8a7b20920814001803b008a274c288835f09320f6c24d86370bae0ae485640458e5e00ec01080030dfa139c45486cb00321cb453d81cd09da43ac283403b80420352017c6fd0e5e139c45486cb00420064a4e8a7b2022000c3a383c1077a0f141da80b305dd008639786fd09ce020400c949d14f640441028393005e0bac01086bf0d9201fc298870d0076217c39c853124360c6c2bd403b9af23b040c4817d0706064471b8df90902311c66f402197320082017d011040a413c53d9011040a486c01d872f09de139c0409011040a35e475b8ebd00b638dc017812d008a113c065808b16f612d476080ab02fa337c0738df88117032c39784ef1d6e011437e84e7010235e4096802f1d7a134c20091371d261464762403b8032527453d820500b601541c9803b0c7213b201dc4ed007a0fe484f40198e5a08141d2816722fe006481080d9041100663968627074a0e248a4901122ce527453d82050076014c00c403b8e5a29ec313901103b20fda005c183072600ec0648e3707fa3a4c045817b02e6002c04c94c704ce0c9a04cc15d016e47cc632408b819238dc1fe8e9300760e4c04c819d0116149c0ae8231016f02dc860408b818e022c1c98099001600ec0c18c7b1b0a1acc13485ba818f032471b83fd1d2600ec3658c7b18ca2e645ea4099819238dc66f80c707fa3a4c01d86cb05ea060c08283171cae0404038909b1a8e01f404c874f0ef22c1c7358bd718c904060a1823f18f6325454a8ec281930e4c0c1803b02d60c7c6bc816d19be05c476082f5002e03242b986830202006c24284611d610406760848108ce3af4098854902010326064816b001635e40b68cdf02e23b040c180d900760e4c7ac862f09d63a4c6068dc1090222f43f3875f18ee351a064c0c9030600ec0b58d7902e23b0406c82f5002e145c1eb8c791d7a04c408087630f62151c2a284810ae60392064c16b00760e4c05ec0270aa500ee01d816b017900ee71b83fd1d2600ec05ec41f0017060c1c9800b1d260ff471b80c9222d002e1c981832206058c1b88d79002e445c12793b100a603ac6e0800b1cae02f41ce8132801742cc0a5814704ce08e40ce82f900161d4a0c1c3931a8238dc0d38183072635048048e36834f162c761418385f63a4a0adc18d0ddd056670081ad1bad05067618d570362375a095d0111c45049636580890dd2119c3a5411586521dda070c16f0005037e00a8e9500b6100472481c5038e16bc9d040d5802e000a05ec1a70005) (ReplayFast.packedGroup 6 0x5ec01f8ddb04fd00fe0d18583000a00ec0cb819523e608140ff800102f61bf42ea81fd04e6382402f8f7d1a2a04841a585d3061e00f4020854a8077068c0ff9323000a160c00a8bb0800b0b4c0a681a30dfa00040bd8583030e1d1417b4001840200ec0009009225a012420f803f01c2000602481a3007e14bc296803b02f61bf40028393035a05b40db825d04fe00040d583e302be093410983110d5e1b841a8810b024605ec0d1803f02da0004122852f0dfa06dc85581ad0766053c0d98d230ede3c3c1bc820b01662a62002c0490dfa00ec0d18565007e14b4297816104120bec36582b70112001437382fd00da105c1338f248093058c01fc1ad00aa012401d804d0dde1bf407282ad007d0136024803b1216444a024c0491062402402a9075007d01260278081009224b47ac8fef01760132040c1a30dfa06b41f181e70a5606da027c17b08ee0ad40d681e507c5013602a803f8346159401d817b0dfa06b410480c9035203448c0802b083e013406b852312b252044268417007e02140c7804e807f0824a4081a9035a02048eb86ef02ba48b401f812f0dfa36ec14894e91b0e4b240c98261017e32cc0e08d631a46087409282851c250496110879481af34546dd80d723ae038e11686ee809b059c23b85510099034668a81a30aca324408f8efb0346159408f85511b7503260d681a30aca00ec37e8d1501c60d2c377812102be0644011918c809f05b402686330a46013c3c0403b82f61bf4a4892331e7a068c918813505a211dc06482190b02080c092825f007503260bd94911e7a48c409a81a30dfa0bb4068822d028a06b416882a708ee1544055826f019104d60bd94911e7a54fa064d591026a0322137c25d04de067218dc43d21dd0c662a1805482b305647614307838a08b40a64241860e3512057c16d015d004e667847f002610441204315948e5682189c16307d10c362b78303060f2e9c6a943038ade351217dc41f00050be601081a2855b061c15642f7a70a0054adc410182c605b4781810103d10bd60b18c0a805f0a0401742759062274c017c02f0875082e11289d3142e006a089c7010d96263c17186bd0cea43bc2e784130416044a0dcc43909ba3eda04ac1b9040a0bd401095390ac200f41ab80430dd61b2404a82f1041a0964362831c812b00841ab80430dd61afc37785d50766005c04a885d10aa09d41ac8639171e29c213ac2751dfa289a17ac1fd04120bd417b8a470036005c8528a4106b229da17bc20d06b20c7217ac2010079004ea868012804319e4010402f8cf200ba045c6790115037e06f8012824b04940094115822a004a023c04700250bce2c7801285df1554009405780ae004a175c5a300250b9e1c28012801b19e400642d78cf2568a062c0c500250b5633c83a8847719e411d42d3865a004a099c1330025005600a801285a31094009415582aa004a018c031002505360a68012815f02bc00942cd8652004a147c28f00250226044801285730ec400942b786a6004a15aca2d00250ac633c8922806b00d400942a18cf20c0a14fc6792a5d0a764d48012852f1c4400942938cf21532148cbeb00250a361d680128407080c009428b97b2004a144c6791ead0a1e3aa801285071d24009427fa9fa004a134c2d10025099e385801284c73e4c009425b8e0e004a120c5e5002508fe33c9234847319e47cd42378d62004a119cb9d002508c62d48012845f17ac009422d8b5e004a114c6791f150866aa58012842341fc009420fa73e004a104c53300250806ab6801283ff54a400941fd8956004a0fdd511002507a65c8801283cb13e400941d98d4e004a0ebd48d0025074e7bf8012836f276c009402b8056004a0d8d329002506be5b78012835b404400941ab85ee004a0d4c37f0025069e30d801283473f9400941918bd2004a0c5c68f002506263458012830f1a2400941858d0a004a0bec671002505ee337801282db192400941678c8e004a0afc5fb002505762fc8012828f19e416b4143859a004a09cc4af0025036e259801280e712a4009405f8962004a010c02100be486406d8073247100860108139074a035421441399356017c03980db07060e94001802100e6036c100818b00e6036c4808e4881b7036c33b813a823318e484f40db80e6486c7fa405f87be0e94010910326ee3c1439680130cee036c0e0805f092e271431c8017213d036e33b820501aa0f8202fc6770026070402f89d10e36126a02fc677002610a429f906b00be273a02dc11f024201b415a402f81ba48ba010c07300b61cac313861721f600641ee83b300261f1c160809907ea1084010840f016600bc4d890af10a2132c2ea84d7216a0bcc0af84bc80b700641ee80130502036c160805b22da411c2ce825102310086210841b06b20b6c20780210bae175461084d681b7006400982c101b61b2c4d884df0dd60db429683dd19221ca414090ab00b604ec82384eb070656e206dc281002610ec90c8053247101a6034805281af036c06b4133802a0c4a096c0171bd904ae00b909680730e7c01c4129830a295a033c6cb00cd043e00b850682030e940fd40f581ea0cf207fc01717f103461218576819711ec0fe40c98fa242da063c59f07cd0146158834e804b1bf409c4013818e004c01282eb169201440398055043214fc145880b0af5))) (q (q (ReplayFast.packedGroup 6 0x6041f383e9279a2c8458080b5167d03b6007803b0a9e06547cf829f0b3a456c07640b5aaee2d1201fc00f0d9200fc921409ba42e216c3cb86c303ba0c1407d827101a9016e2a7802f242e216c3cb86c327823cac253858b0d5a456447d92010baa03eca389242801f0aa402d805501fe0b1c77595a110be1ce442e8807003602ac32a86390006070408593c10aa2118408488fb001e20bc795933f02ea05bca3b87d11a4635a44938ccb1c7e15f409880b5013603cc3a7410b838203fc16381190079042605586552782154413584230c4e195c09682bb04f207ac1eb82ab1bd5016e07f82c700b503fe04c8021055103e605586550d960eac12a81c30f150306305861305ba0e541dd936280fb1aec2c6853680c302ac66f85512782118432a847707560afc03088fb001e370499f8c651a8e0ccc03e80c11fa235e207bd25908b2053c20f94ba81c33c548dd814f076608d495940d788e610c2068c58700890336154800d801a4d02064c3cb01990036059803d001a006c0648225003a08141d9801b08e20964066c6dd0222088c4d09206819301ac14083e3040900360069340817f11bc23883b6811f0eac0474047808e068425140b38ac200ba04ad4e904fd02460a183a50e0206dc907910d049e0a74057823302a9023e125816d028609dc0f7910100ae1d9c047821507ce07ea047c6cb045e06443a586ec80bb11cc2508727085e0172044c56d17a9021e0b384910c65021637e867711b502062348c3e80ff1334014406d87d222441f5406b86560072021c1c70b260c1a020c0050a9e010427b821107d2033400a8ec08083010401d854f005e1bfc02181890b76005417695b880870104372854f01bd01060c5854f0062037a01fc02f0ac2157c01f85d500362c041548b21126211bc5ff8837168a1cdc07f85e7167d00fe2ea9561003618ec017855f007e21ac43388070e6e24c42ef82bb26ba03fc90b89e315f22bcc51c403f8036096419f911d126100ee2c5802f805e00ec002800d008655042ba403b805e134401181c700764aa494580350452193201dc03b079200bc01f841f09a2007ca60859323020f9c0a0403f800600ee01784d1003e5304011816f27de4aa469c402f805e153c2848594805f134400f933f1742153c268802327d21652015c3c7077e102a00ec02b004200ec00e8041003a00bc01d8017005618e401f8d2910ba201ca3b802100d620c44e9406b807e005c69488551e7650e401e403f804201b41e182c1007e0b2c1238789228228e200ec02f007600ac010806b003a01fc105803f807e289203fc0170c72109c036c83113810076015803b003a00bc00b8d2910aa3cec42e88070c7201b401094770cfe082c306859080db1b0c01086390582082c1dc90e9029e4d0414482b1024e489c11f855101da0652035c02b005e007401d801700da010c035808114fa1b2437385d50bce29cc8ac8a19143a01fc50f408181fe008442a8f3b01022174403863928ee19ec2ea86e704161ab41dc801b2226285c0a7843e8103183432e8a690b222862036c02b004252ba035c01700b701540e08543008f18e442b404194e2076c535402f816e00ea00ec02b0076008437e8205001a21c406a802f2a72007436583090dce1bac24986bd06ae090c020855d01a603dc68a40418766005c0dd84050f6a1cdc07f82bd14f900760158021007600bca9c8561040a0ecc438800d002e1bf404a801d037610143da8737242e286a00ec23b00820f8c7b983b301aa15cc00b801d01ee03e40bc8175270a2224190821706921f44a4c8a7d005a04ac03585ca803b08ec68a91f3267e35f40ca801d11b60a7c08440419f6a454408f9201053d00be06a8871004220c413a804110e200bc01e822b13c501060fc856102de0b5201dc02b004200ec02081cf0ac221c48c09538808300ec01580210082120c01f820a80830154015803b063a4d0450b8041085200fe01f83008083011c0e083db1c2a11e445c804117b64f02023c0471062016c1808428808f285c023805b83820f6c70a82bf08f1011e50b86050bfe181c01f80470942154413594c90ce613fa023c3b90fbe3c3c4a882bf092d00fe30285ff0c0e0b0405994430f1e128a01dc02b00760c7401081f310e24604006833f1062197401f849b05260e6405982dd072a059201fc03f04b100ee015831d00aa0cfc0e08021007611040238731009e126c1b282e1060218dca2e8360808f008422081c1008e20c4027404789c222e201dc1c1004207cc01d8831010900ae015831d041200ac53e80050d82016a015c209034600140238831005600042b4806d0102136c0bd86fd02da023c02a81c1010e0edc24d839906c202cc123866b072a1e8c34c8d230c2a000c15d93470b5614040c6827f05061abc09c80730139021e0e0800500020214043810f072a310424b4087909220247fe40858a22310419f4081800a291c02d406d83e60b9c002805b80aa00041d780170e1a217c39c8ffc809f0a4c24d87a3073101364c7809102d101261dc8390808311640219456807f20c44b484288077055c39e959a800b07fc002808706ce0be40e5803b05d6025400a803f0b0e00c201fce21007e34dc855805b1be2067c6d8403f834206946f88fb51b610016002803b838e068c2c48306800b068c2c180050076) (ReplayFast.packedGroup 6 0x21ac40387e3078e120431d801d004e0e9c25c84bb093a1034256827d2a4a22ec81c82b3058610d412481510e65009e01283a308f2115420e952507b244f424b82bb1e210096572884b08e9007600e80088033002400680110e3a01a427b934080130034008956110d21e7443588070fc6003c1e3865b0e3a00242698019094a0e6426a84c9076e1b5c4a291c1109604342208069003610745d49525126222ec161802680330024006871d00225584434879d10d61f8c1e3865b004a01a400c801b02a60c7402a833f0dae4704284805c804b0034ab088671e1e00b2004c00d002255844338f0f10d21e740078025001200cc01c83a7079a115201ccae5287212b2019c3a3287211d2004c00d0e3a15c400780112ac221a43ce802510d6201c3f183c70cb6094403481210036077c01983a3093a122423e894506b20b6c36b841d1752549449888bb066a0b0c2288009021a1cd2019c3c708e2558443487e90f3a21ac410865b0dea1b5426180e105b200cc747831d15ca46bc23c81b9071500ce3ce803312f240541d3403394fa2b941a64025878e129427e832507310066007820c802300cc01e800d0032558443787bd10da1dc44358807004a003c1e3841f00de000c0088039038210142038357058a00ec0559259029e05d40b781b5036633348258cca80770d5c00d91d524ed00e603780548067003432d90e110ce3c3c012802d801e07cca1c820c804b003c1d2910d00a6006c214841d067d0066007800d00320e94174910d297e014c78a801b029e009420e83b7012e0962012c48f012e126a00cc00d0cb60f1c392886f0f7a219c787886b100e1f8c007871d00321754019803b00720aec16282c3004a011c01f856b04fa012c00d80ab19ce00b404f874d009e113423a84410906035c39f404f878e254430387ee8097196c1e3872510d6201c93b40478baa011c93b801a808f092c0238fbe804b003400c80330076175432d83c70e4a21ac40380252a3500fe22a90170731009600680390576092c31a863b0c6e006c7df8557008e009401f85b103e1011e11e9519278216c4040403f801a00e415d824b1f7e02ac38e80250ae21b242d8849f1bd235f431686b8807700640068429058200e6ab08fc90baa1a0201bc29b23ca05243178ff68033003c20f80188067003c20f4019801e003410680192ac2219c787930f03e5006600c9211085100661518259001a003c00c820c804b0d8480b8342803307cc0609283067d003e0078019004a00641b283ab05c242a4150400f80320eac365800d078e196c38e803907d200cc392886b100e0d9460686e90baa00dc007801a806f11649e7824b07560d8c32a821b200a00dc025856d08be2f72019c00d078e1c741d58129003200e41708365014e42a41a881f700660a8c2eb85c5068e10e41ae403985c20eac36591ab288a0944a528891065e46fc9ed803902ee05cc0b581290ae2499c10f8cad01d203f4242801a804b0eac056800d078e000c0c18c7b0016019c0a382d701b2060200ec06f2681006601d8047001a1c7400c83e7004a006c00e86370b2e558443583ab078e196c37a80bf102e000c00583731bf100ee006871d00320f9c01283ab078e4d042a7803b00de002c0f14019803200742eb85d5007d011e00c801d0bae17540f9803f8546003438e910307d6044c8d54025801a1c7403481f3063a00940ab8019003a175c2ea800d2ac2219c78783ab0d960f34232883d04b2091421482a30dd2401418d836d0591009601e8021801a1c7403483e7078e018200ec0190baa3dac1784019801a5584435880707561a0415d82c10032007415f92db003624c41ed401d87560d7ca42801b12620d7200cc00d2ac221ac40386372a35003e498833e801b00fc00e832b0042006410283e31ee602cc00783ab01aa00940064019807e0084007804f0726005c0068047181a09ec00e832b0042012c0428018808f003c01f8021009e005c0068393003a0cac023801987c60062023c6fd0cee011ca42404f84a6003a023d1e501f100fe15480b7001d009637e86cb0caa02ac04283ab01f200948bd940f0186479418b8557033500de1d580a8801f003c00e83bf006e0b7c01f8639002e011c3619217298622541ac8ff921d24ed442d879b037a06fc0cf860d0f2e0cc45f985dd22b1011e02380b3007a08ac51c4047802e18e400e82df077e011c00d83190e1e215479d903306ee18343098055002e18e438788610f7a217c39c885d100e1f640e081ed28e612342bf867b09160d6c16284571182039a023c0170c7200740238427142e2702023c0170c720b7c1df804f2a624ed487287df0c1a184c0ab8a55075e011c51d404f9ece095c01e403f801e00dc07f80cd007e083400e8359072a4e3c02d83e1038251cc14c804f0f6e1544a64879d00b1016e00e83590cee01540e0829915c600f202cc359271e2b94247403f803a0cac0e7953b040a0f8c042846d003a00f40648258806f003c07f81f3003a00dc00d8a27002e0efc361921721460d6442d886113a61e5c3de824b28b100de00b801d065600dc11283e30cbe0b0485182051452150c02c400f81fe2abc52783b9055218e407f82c70d86485c16e889521ca215440e814f02ae3cec01e89510c1a03fc163800f0552016c2a7806f0076026c01f80ed23e6)) (q (ReplayFast.packedGroup 6 0xd5c0ad400b8012131c3648237035e05f40c684e72bda00f400581cd1a29003e0138e36800300041d5853b001200140b6800f00aa006400d80ab03ae09541d784ed0042041c08280f104b600fa010c3ab015606740cd8231001500660078001090213aa007c00900290006000800900810006004800f00aa14eca2286cb003200845dc84c7000200e403e82e50b1a05ac0128b7a804305b4082944507560084014802d02fe0954107850b1e6e14dc9a8807e8053041408383ab0b0a1eec28a80110332117413d80a1019600a2010c11d02d600dc00080391e7a0082007c53b075602f41eb8009004614ec02183ab237e51143658bb9001e0b6403e86e7029e00ac1ba826680570154015853d05fe09b42144043875602f41eb852b0012009613183d7004a008c155850f09ca1434065825b085a00fea9581ef0505003e007808e807b003c036403b801e0bd201cc00f27b900de00780b08067003c19d402f801e0992016c00f06f500ae007851e804b003c9af4023801e15ba00fc00f07d1004e007856c801b003c154400780260034004800707ca007a003c0231b7600340038009034e00ac35684f108b612dc06e802480571bac5cb810317720e0a012c0090d5a1b2c27880250c3a06ac6b04025800e0e0c5f6853907020bea011c00d000e00240d38551027201cc248808d003e020c011811700f2038a011c00f00120bbc044401f855e0a34476400d801e001c00481a70026007c012817101ca402401181590922166c006800505de0fa41528350804b007c00481a7004a01cc0468ba0804b007c0038383004a1ab4a66933f174100960078007070636ec00f80130012069c012894d061a0e042948294804b034c143401f80260024041801f00e201d40ae80b9233e1bbc8eb8444803f003c0418013000e00240d3808d003e04f49858dbb0dde15440c2914d000a1d140638444803f020c00481a7011a004c8cf844523ae1bbc8a6893a802757b401240078012069c02a8013146a119c046800701de2e82003c009034e01540098a3508ce0234003818d1742138c08d8cbe8027004c80480832bda243a009c083001e001c009801f201200141f38dd4803f004c1eb801f298200ca011c0090045004e004801300470394039822729a5004e8048005268e001c00481a7002605f410381b1004600ac35786cb06a207d41528fbf01c900ae8108f3d0dd5008e004817d26aa01340ac4013801e00241f48b8b26aa06443744007801e008c015802d000e001406c862f23ca40849aa803707d1001e0078009034e015451a800508ce0a2c003914d002607541f48515027e2b2a016c02d0057003c01180f507ae007c80780550382393406c862f23ca40849aa8acb062634e2011c05500560f5c00f8023201e00bc0908033801e05048958d38805f003c7c8830b001e4f0c7c881d102c6107c1f38076805b002402a8ee7026607047268c6302920abc810402b801e015477383af000a00ac6cf402782de002a012c6f100a90086007856f0606426c0ac401d801e0024080401988b20312009c24126261112008c0090296119c1a085150b0e0054773400187ce0024035800100223fbc15c401180d60024000800507c5003e004806b00020ae400480010009003604381850ddd0016004800d001e001401a8015008604540048251024202bc04883eb1879003e1278009074a015c007817b0276024c04a400f801a093c00483a500ae003c357856d0022004c3a0909b0b36408407582408027003400782e3001201a412783a500ae05b4781814303d2083c14780a100250046004824f074a015c1288fad24620024057809107d60902007c0090122518a006c24f00120e9402b825105d60ba4886916700a63c5405d800f09d60e0400680112462006428684b6803315bc9f480e88023002402b80111b4d0036004800f049e0e9402b82e91e2a443405d82eb00a6459c9d8836900190046377822d02ba0272007c2e9074a459c12780570086017c03c800f0dde0bcc0c58296801f093c1d2805700be01e401a82e904a2018c9f481d306a100362758381039215b41be400980120264006871d0022006400783ab00420144167400f802200640078009002e18e400683c70cb61c94051886b10ce1b0c403873728ee0c545138a1b147227049b2886301ee029200cc01b0012005c00683c70c420c64006865b078e1c9443588070012005c00c80a30d861afc00d8011005e28e449885d50b0e1b9a00cc0b7001100460048017001a0f1c00c8011014500660068009002e0f1c051800d0012005c3618018801f002400b800d078e0784366800f0022006601e9017144d004632d803d00f6405c15f90ce801f002405b800d00124f8c43588070fc6005c38e832b07ce078431c865b001e02ac51c8a2728ee19fc3d689c10576184c3b58136801f002400693e310ce1cdc00b801b2bce0f1c36681e106560c547b38a39098a01bc2378a4925062902004c00d001e004400480190e3a0f9c20f801d00364f04230802708ee154405580250e86049c11c808b06de0fda012d56110d21e741e3806f005e51bc01290e70b0e01141d1402788ee1544ab088671e1e0f1c38e83a7095a0acc0a792590a6a4f2c605946f01a2127200ec00f0032107c008800d0e3a0f9cab0886f0f7a219c78788690f3a) (q (ReplayFast.packedGroup 3 0x2dec0074001801a002c0b180070a4e008c26386ff0b6a00cc01c80011d81002e005801700060024005800d000e008c26391130036190402a82ff07262e1a007c049003e3b02005c00b001b004c003400b8012003402a86ff000e008c0e083c7098e006400586cb08b20dd40198b97045a003c0678e368017001c011800b003a05bc92c80e4803b000c20f803b01c9002e004801902ba0154006800700460f1c00581c10dfe007401781b703b25204292801b2592019200cc009042200341e380550382001c01184fb0e4a21b443787390f7a00641c98021005e007c20f818306ea411a010c5670a7615ea00cc003080a) (ReplayFast.packedGroup 2 0x2400080410012000401a80010012000c00a805f000e001400882cd01be09a40074007801200040a680db0459000e0008513001200040e281fd006205340018d870b0624ea001c001001207f4018814d1b0e037a000c009000e003437f80550046002c29381630a5e000420f8003036e06340b78049003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30712 : (runProg 6 (evenMask 217) (s30712,get4 s30712 0) p30712).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h47 h64 h78 h86 h96 h103 h104 h106 h123 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30712 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3739,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z940,Z5283,Z940,Z940⟩,⟨(R u32 Z1623 32),Z6258,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u53 Z2722 53),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z186 1),Z4196,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1129,(R (R Z5469 u42 42) u106 106),Z1129,Z1129⟩,⟨Z1924,(R (R Z6628 u64 64) u128 128),Z1924,Z1924⟩,⟨(R (R Z2884 u40 40) u64 64),(R (R Z7666 u64 64) u128 128),(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4381 u42 42) u106 106),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1310,(R (R (R Z5716 u42 42) u103 103) u106 106),Z1310,Z1310⟩,⟨(R (R Z2265 u42 42) u60 60),Z6917,(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 Z690 78),Z4604,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1476,Z5858,Z1476,Z1476⟩,⟨Z2481,(R (R Z7169 u64 64) u128 128),Z2481,Z2481⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3789,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z978 4),Z5325,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1741,(R (R Z6348 u64 64) u128 128),Z1741,Z1741⟩,⟨(R u117 Z2742 117),Z7440,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4230,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1164,(R (R Z5542 u42 42) u106 106),Z1164,Z1164⟩,⟨(R (R Z1998 u40 40) u47 47),(R (R Z6710 u64 64) u128 128),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u57 Z2926 57),(R (R Z7747 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z545 u79 79),Z4484,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1336,(R (R Z5760 u42 42) u106 106),Z1336,Z1336⟩,⟨(R Z2321 u47 47),(R Z6943 u47 47),(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u15 Z707 15),Z4674,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u78 Z1532 78),Z6022,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7201 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3579⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3832,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5373 u42 42) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1813 u103 103),Z6418,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2761 53),Z7479,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4275 u42 42) u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1191 32),Z5570,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2083,Z6782,Z2083,Z2083⟩,⟨(R u57 Z2951 57),(R (R Z7793 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4537 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1372,(R (R Z5779 u42 42) u106 106),Z1372,Z1372⟩,⟨Z2356,Z7004,Z2356,Z2356⟩,Z3352⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z5198 u42 42) u106 106),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u32 Z1560 32),(R (R Z6100 u64 64) u128 128),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2634,(R (R Z7264 u64 64) u128 128),Z2634,Z2634⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3879,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1107 86),Z5410,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u104 (R u68 Z1857 68) 104),(R (R Z6532 u64 64) u128 128),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u53 Z2817 53),(R (R Z7577 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4328 u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),(R (R Z5671 u42 42) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2217,(R (R Z6862 u64 64) u128 128),Z2217,Z2217⟩,⟨(R u124 Z3093 124),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4568 u42 42) u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1422,Z5812,Z1422,Z1422⟩,⟨Z2430,(R (R Z7067 u64 64) u128 128),Z2430,Z2430⟩,Z3418⟩,⟨⟨(R Z887 u22 22),Z5256,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1597,Z6174,Z1597,Z1597⟩,⟨(R Z2691 u60 60),Z7302,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3758,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z954,Z5294,Z954,Z954⟩,⟨(R u1 Z1663 1),Z6298,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2726 53),(R (R Z7410 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4209 u103 103),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1146,Z5479,Z1146,Z1146⟩,⟨(R Z1946 u40 40),(R (R Z6650 u64 64) u128 128),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u104 Z2897 104),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z490 u106 106),Z4394,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1315,(R Z5730 u103 103),Z1315,Z1315⟩,⟨(R u124 Z2274 124),Z6925,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u78 Z694 78),Z4616,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1495,Z5954,Z1495,Z1495⟩,⟨Z2487,Z7177,Z2487,Z2487⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3795,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z986 4),Z5333,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1761,Z6362,Z1761,Z1761⟩,⟨(R u117 Z2747 117),(R Z7450 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u86 Z270 86),Z4238,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1172,(R (R Z5546 u42 42) u106 106),Z1172,Z1172⟩,⟨(R u104 Z2068 104),Z6720,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u121 Z2931 121),(R Z7763 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4506,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1340,(R (R Z5764 u42 42) u106 106),Z1340,Z1340⟩,⟨Z2328,Z6964,Z2328,Z2328⟩,Z3257⟩,⟨⟨(R u15 Z713 15),Z4690,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u78 Z1536 78),Z6038,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2582,Z7228,Z2582,Z2582⟩,Z3594⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3840,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1041 53),(R (R Z5377 u42 42) u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1817 u103 103),(R (R Z6446 u64 64) u128 128),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z7485 u64 64) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4284,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u86 Z1209 86),Z5583,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u121 Z2123 121),(R Z6790 u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z7802 u64 64) u128 128),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4550 u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1381,(R (R Z5785 u42 42) u106 106),Z1381,Z1381⟩,⟨(R (R Z2374 u14 14) u42 42),(R Z7013 u47 47),(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,Z3359⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5206,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1564,Z6118,Z1564,Z1564⟩,⟨Z2649,(R Z7275 u47 47),Z2649,Z2649⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3883,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 Z1115 86),(R Z5420 u103 103),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z6550,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u53 Z2821 53),Z7597,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4336,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1274 121),Z5683,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2224,(R (R Z6883 u64 64) u128 128),Z2224,Z2224⟩,⟨(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R Z7851 u64 64) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4573 u42 42) u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u124 Z1430 124),Z5826,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R (R Z2449 u79 79) u103 103),(R (R Z7081 u64 64) u128 128),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3427⟩,⟨⟨(R u86 Z895 86),(R Z5264 u103 103),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6194,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u124 Z2697 124),Z7333,(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z964,Z5303,Z964,Z964⟩,⟨(R u65 Z1698 65),Z6314,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2732 53),Z7418,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4214 u42 42) u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1154,Z5508,Z1154,Z1154⟩,⟨(R u104 Z1952 104),Z6682,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R Z2907 u128 128),(R (R Z7696 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u15 Z512 15),Z4404,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1320,(R Z5745 u103 103),Z1320,Z1320⟩,⟨(R u124 Z2285 124),(R (R Z6931 u64 64) u128 128),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3183⟩,⟨⟨(R u78 Z698 78),Z4632,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1499,Z5970,Z1499,Z1499⟩,⟨(R u104 Z2495 104),(R (R Z7187 u64 64) u128 128),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3543⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3806,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z999 68),Z5339,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1770,Z6386,Z1770,Z1770⟩,⟨(R u117 Z2751 117),Z7457,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u15 Z296 15),Z4250,(R u15 Z296 15),(R u15 Z296 15)⟩,⟨Z1177,Z5552,Z1177,Z1177⟩,⟨(R u104 Z2073 104),Z6733,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u121 Z2939 121),(R (R Z7775 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4513 u42 42) u103 103) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1362,(R (R Z5769 u42 42) u106 106),Z1362,Z1362⟩,⟨Z2342,(R Z6979 u47 47),Z2342,Z2342⟩,(R Z3263 u123 123)⟩,⟨⟨(R u15 Z722 15),Z4706,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z6054,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2602,Z7244,Z2602,Z2602⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3866,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5386,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u4 Z1828 4),Z6474,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2787 117),Z7508,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4296,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1218,(R Z5661 u103 103),Z1218,Z1218⟩,⟨(R Z2131 u106 106),Z6808,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2981 121),(R (R Z7814 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z611 15),(R (R Z4557 u42 42) u106 106),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R Z1391 u123 123),Z5791,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u78 Z2383 78),(R (R Z7030 u64 64) u128 128),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3376⟩,⟨⟨(R u65 Z840 65),Z5214,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1568,Z6134,Z1568,Z1568⟩,⟨(R Z2663 u123 123),Z7288,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3906,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1119 86),(R (R (R Z5454 u42 42) u103 103) u106 106),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u53 Z1879 53),(R (R Z6568 u64 64) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2836 117),(R (R Z7629 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4352,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),Z5707,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2236 u123 123),Z6904,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3105⟩,⟨⟨(R u78 Z682 78),(R (R Z4582 u42 42) u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1447,Z5839,Z1447,Z1447⟩,⟨(R (R Z2453 u79 79) u103 103),Z7123,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3465⟩,⟨⟨(R u86 Z903 86),(R (R Z5270 u42 42) u106 106),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u32 Z1608 32),(R Z6222 u47 47),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u124 Z2701 124),Z7349,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3780,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,(R Z5316 u103 103),Z969,Z969⟩,⟨Z1712,Z6334,Z1712,Z1712⟩,⟨(R u117 Z2738 117),(R Z7431 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4224,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1158,(R (R (R Z5532 u42 42) u103 103) u106 106),Z1158,Z1158⟩,⟨(R u104 Z1963 104),(R (R Z6698 u64 64) u128 128),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2918 57),(R (R Z7732 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z540 u79 79),Z4418,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1329,(R (R Z5755 u42 42) u106 106),Z1329,Z1329⟩,⟨(R Z2316 u47 47),Z6936,(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u78 Z702 78),Z4644,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1507,Z5994,Z1507,Z1507⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7194,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3572⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3828,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1008 68),(R (R (R Z5363 u42 42) u103 103) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1782,Z6402,Z1782,Z1782⟩,⟨(R u53 Z2755 53),Z7464,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4260,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1181,Z5560,Z1181,Z1181⟩,⟨(R u104 (R Z2079 u103 103) 104),(R Z6761 u47 47),(R u104 (R Z2079 u103 103) 104),(R u104 (R Z2079 u103 103) 104)⟩,⟨(R u121 Z2943 121),(R Z7788 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4528 u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1367,(R (R Z5774 u42 42) u106 106),Z1367,Z1367⟩,⟨Z2347,(R Z6989 u47 47),Z2347,Z2347⟩,Z3337⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4730,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z6086,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2610,(R (R Z7256 u64 64) u128 128),Z2610,Z2610⟩,Z3617⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3875,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1067 117),Z5395,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1848 68),(R (R Z6492 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2807 53),(R (R Z7545 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4310,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1235,(R (R Z5666 u42 42) u106 106),Z1235,Z1235⟩,⟨(R Z2212 u47 47),Z6840,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3013 57),(R (R Z7829 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z624 u14 14),(R (R Z4564 u42 42) u106 106),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u32 Z1395 32),Z5800,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u78 Z2390 78),(R (R Z7036 u64 64) u128 128),(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3412⟩,⟨⟨(R u65 Z854 65),(R (R Z5248 u42 42) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u15 Z1573 15),Z6154,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2670,(R (R Z7292 u64 64) u128 128),Z2670,Z2670⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4189,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u86 Z1125 86),(R (R Z5465 u42 42) u106 106),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u117 Z1907 117),(R (R Z6598 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2859,(R (R Z7642 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z436,Z4364,Z436,Z436⟩,⟨Z1299,(R (R (R Z5711 u42 42) u103 103) u106 106),Z1299,Z1299⟩,⟨(R Z2241 u123 123),Z6910,(R Z2241 u123 123),(R Z2241 u123 123)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 Z686 78),(R (R Z4586 u42 42) u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1471,Z5848,Z1471,Z1471⟩,⟨(R (R Z2477 u47 47) u64 64),(R (R Z7144 u64 64) u128 128),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3491⟩,⟨⟨Z926,(R (R Z5275 u42 42) u106 106),Z926,Z926⟩,⟨(R u32 Z1614 32),(R (R Z6232 u64 64) u128 128),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u124 Z2709 124),(R (R Z7369 u64 64) u128 128),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3741,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z941,Z5285,Z941,Z941⟩,⟨(R (R u32 Z1628 32) u64 64),Z6278,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u53 Z2723 53),Z7398,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4198,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1134,(R (R Z5471 u42 42) u106 106),Z1134,Z1134⟩,⟨Z1929,Z6634,Z1929,Z1929⟩,⟨(R (R Z2885 u40 40) u64 64),(R (R Z7672 u64 64) u128 128),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4382 u42 42) u106 106),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1311,(R Z5721 u103 103),Z1311,Z1311⟩,⟨(R (R Z2266 u42 42) u60 60),Z6920,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3158⟩,⟨⟨(R u78 Z691 78),Z4605,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1479,Z5864,Z1479,Z1479⟩,⟨(R u104 Z2482 104),(R (R Z7172 u64 64) u128 128),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3791,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z980 4),Z5328,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1744,Z6350,Z1744,Z1744⟩,⟨(R u117 Z2743 117),(R Z7441 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4234,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1165,(R (R Z5543 u42 42) u106 106),Z1165,Z1165⟩,⟨(R (R Z2001 u40 40) u47 47),(R (R Z6712 u64 64) u128 128),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u57 Z2927 57),(R (R Z7753 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z546,Z4490,Z546,Z546⟩,⟨Z1337,(R (R Z5761 u42 42) u106 106),Z1337,Z1337⟩,⟨Z2322,(R (R Z6945 u64 64) u128 128),Z2322,Z2322⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u15 Z708 15),Z4676,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1533,(R (R Z6028 u64 64) u128 128),Z1533,Z1533⟩,⟨Z2560,Z7220,Z2560,Z2560⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3833,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z5374 u42 42) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1814 u103 103),Z6422,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2780 117),(R (R Z7482 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4276 u42 42) u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1200 32),Z5575,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u57 Z2095 57),Z6785,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2953 57),(R (R (R Z7795 u47 47) u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4538 u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1373,(R (R Z5781 u42 42) u106 106),Z1373,Z1373⟩,⟨Z2362,Z7005,Z2362,Z2362⟩,Z3353⟩,⟨⟨(R u32 Z778 32),Z5199,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z6102,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨Z2635,(R Z7269 u47 47),Z2635,Z2635⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3880,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 Z1110 86),Z5411,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u68 Z1859 68),Z6534,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2818 53),Z7579,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4329 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),Z5675,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2219,(R (R Z6868 u64 64) u128 128),Z2219,Z2219⟩,⟨(R u124 Z3094 124),(R (R Z7848 u64 64) u128 128),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4569 u42 42) u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1423,Z5819,Z1423,Z1423⟩,⟨Z2433,Z7070,Z2433,Z2433⟩,Z3420⟩,⟨⟨Z888,(R (R (R Z5258 u42 42) u103 103) u106 106),Z888,Z888⟩,⟨(R (R Z1600 u79 79) u96 96),Z6178,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R Z2692 u60 60),Z7303,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z956,Z5296,Z956,Z956⟩,⟨(R u65 Z1689 65),Z6302,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2728 53),Z7411,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4210 u103 103),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1150,Z5486,Z1150,Z1150⟩,⟨(R Z1948 u40 40),(R (R Z6652 u64 64) u128 128),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2898,(R (R Z7687 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨Z493,Z4398,Z493,Z493⟩,⟨Z1316,(R Z5734 u103 103),Z1316,Z1316⟩,⟨Z2275,Z6927,Z2275,Z2275⟩,(R Z3180 u64 64)⟩,⟨⟨(R u78 Z695 78),Z4620,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1496,Z5958,Z1496,Z1496⟩,⟨(R u104 Z2489 104),Z7178,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3539⟩⟩,⟨⟨⟨Z35,Z3799,Z35,Z35⟩,⟨(R u4 Z987 4),Z5334,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1762 u106 106),Z6366,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2748 117),(R (R Z7452 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z4240,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1174,(R (R Z5547 u42 42) u106 106),Z1174,Z1174⟩,⟨(R u104 Z2070 104),Z6721,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u121 Z2932 121),(R (R Z7765 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4508,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1341,(R (R Z5766 u42 42) u106 106),Z1341,Z1341⟩,⟨Z2332,(R (R Z6970 u64 64) u128 128),Z2332,Z2332⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u15 Z716 15),Z4692,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z6042,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2585,Z7234,Z2585,Z2585⟩,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3841,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z5378 u42 42) u106 106),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1818,(R (R Z6448 u64 64) u128 128),Z1818,Z1818⟩,⟨(R u117 Z2784 117),(R Z7486 u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4286,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u86 Z1211 86),Z5586,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u121 Z2125 121),(R (R Z6792 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7808,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4553 u42 42) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1384,(R (R Z5788 u42 42) u106 106),Z1384,Z1384⟩,⟨Z2376,(R (R Z7015 u64 64) u128 128),Z2376,Z2376⟩,Z3372⟩,⟨⟨Z811,Z5207,Z811,Z811⟩,⟨(R u15 Z1565 15),Z6122,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2658,(R (R Z7277 u64 64) u128 128),Z2658,Z2658⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3884,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u86 Z1116 86),(R (R Z5421 u42 42) u106 106),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u68 Z1864 68),Z6562,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2822 53),(R (R Z7604 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4344,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),Z5685,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2228,(R (R Z6900 u64 64) u128 128),Z2228,Z2228⟩,⟨(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R (R Z7852 u47 47) u64 64) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4574 u42 42) u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u124 Z1435 124),Z5830,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2450 u79 79),Z7085,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3430⟩,⟨⟨(R u86 Z897 86),(R Z5266 u103 103),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R (R Z1604 u79 79) u96 96),Z6198,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2698,Z7339,Z2698,Z2698⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3775,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z966,Z5305,Z966,Z966⟩,⟨(R u65 Z1700 65),Z6318,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2735 53),(R (R Z7422 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4216 u42 42) u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1155,(R (R Z5522 u42 42) u106 106),Z1155,Z1155⟩,⟨Z1957,(R (R Z6686 u64 64) u128 128),Z1957,Z1957⟩,⟨(R u57 Z2914 57),(R (R Z7704 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z517,Z4408,Z517,Z517⟩,⟨Z1325,(R Z5748 u103 103),Z1325,Z1325⟩,⟨(R u124 Z2287 124),Z6933,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3204⟩,⟨⟨(R u78 Z699 78),Z4636,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1500,Z5974,Z1500,Z1500⟩,⟨(R u104 Z2498 104),Z7190,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3547⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3823,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z5353 u42 42) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1771,Z6394,Z1771,Z1771⟩,⟨(R u117 Z2752 117),(R Z7458 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u15 Z301 15),Z4252,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1178,Z5553,Z1178,Z1178⟩,⟨(R u104 Z2076 104),Z6740,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u121 Z2940 121),(R Z7779 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4514 u42 42) u103 103) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1363,(R (R Z5770 u42 42) u106 106),Z1363,Z1363⟩,⟨Z2344,(R (R Z6981 u64 64) u128 128),Z2344,Z2344⟩,Z3317⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z4708,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨Z1553,Z6066,Z1553,Z1553⟩,⟨Z2607,(R Z7245 u47 47),Z2607,Z2607⟩,Z3614⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3868,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1062 117),Z5388,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1833 4),Z6478,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z7511 u64 64) u128 128),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z4298,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨(R u86 Z1221 86),(R (R Z5663 u42 42) u106 106),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2189,(R (R Z6817 u64 64) u128 128),Z2189,Z2189⟩,⟨(R u57 Z3010 57),Z7823,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z612 15),(R (R Z4558 u42 42) u106 106),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R Z1392 u123 123),Z5792,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u78 Z2384 78),(R Z7031 u47 47),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3378⟩,⟨⟨(R u65 Z845 65),(R (R Z5225 u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u15 Z1569 15),Z6138,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R Z2665 u123 123),(R (R Z7289 u64 64) u128 128),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z3934 u42 42) u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1122 86),(R Z5459 u103 103),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u53 Z1885 53),Z6570,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2843 117),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4356,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1282,(R (R (R Z5708 u42 42) u103 103) u106 106),Z1282,Z1282⟩,⟨(R Z2238 u123 123),Z6905,(R Z2238 u123 123),(R Z2238 u123 123)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u78 Z683 78),(R (R Z4583 u42 42) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1455,Z5841,Z1455,Z1455⟩,⟨Z2454,(R (R Z7127 u64 64) u128 128),Z2454,Z2454⟩,Z3467⟩,⟨⟨(R u86 Z908 86),(R (R Z5271 u42 42) u106 106),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u32 Z1609 32),(R Z6224 u47 47),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u124 Z2703 124),(R (R Z7361 u64 64) u128 128),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3784,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z970,(R (R Z5317 u42 42) u106 106),Z970,Z970⟩,⟨(R Z1734 u42 42),(R Z6338 u47 47),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2739 117),(R (R Z7433 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4226,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1160,(R Z5536 u103 103),Z1160,Z1160⟩,⟨(R u104 Z1964 104),(R (R Z6700 u64 64) u128 128),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u57 Z2920 57),Z7733,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4473 u42 42) u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1330,(R (R Z5756 u42 42) u106 106),Z1330,Z1330⟩,⟨(R Z2318 u47 47),Z6937,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3209⟩,⟨⟨(R u78 Z703 78),Z4650,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u32 Z1513 32),Z6002,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7197,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3574⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3829,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5365 u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1789,Z6410,Z1789,Z1789⟩,⟨(R u53 Z2756 53),(R Z7465 u47 47),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z4270 u103 103),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1182,Z5562,Z1182,Z1182⟩,⟨(R u104 (R Z2080 u103 103) 104),(R (R Z6763 u64 64) u128 128),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R u121 Z2944 121),Z7789,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4530 u103 103),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1368,(R (R Z5775 u42 42) u106 106),Z1368,Z1368⟩,⟨Z2348,(R (R Z6991 u64 64) u128 128),Z2348,Z2348⟩,Z3339⟩,⟨⟨Z758,Z4732,Z758,Z758⟩,⟨(R u32 Z1557 32),(R Z6090 u47 47),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2611,Z7261,Z2611,Z2611⟩,Z3618⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3876,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u117 Z1069 117),Z5401,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u104 (R u68 Z1851 68) 104),Z6494,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u53 Z2808 53),(R (R Z7551 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z4312,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨(R u57 Z1239 57),(R (R Z5667 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2214 u47 47),Z6843,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z3014 57),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4565 u42 42) u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1400 32),Z5802,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u78 Z2394 78),Z7038,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3413⟩,⟨⟨Z859,Z5250,Z859,Z859⟩,⟨Z1590,Z6162,Z1590,Z1590⟩,⟨Z2672,Z7295,Z2672,Z2672⟩,Z3677⟩⟩,⟨⟨⟨Z175,Z4190,Z175,Z175⟩,⟨(R u86 Z1126 86),(R (R Z5466 u42 42) u106 106),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u117 Z1914 117),(R (R Z6600 u64 64) u128 128),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2880 u40 40) u64 64),(R Z7649 u47 47),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨Z440,Z4366,Z440,Z440⟩,⟨Z1300,(R (R (R Z5712 u42 42) u103 103) u106 106),Z1300,Z1300⟩,⟨Z2242,Z6913,Z2242,Z2242⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 Z687 78),(R (R Z4588 u42 42) u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1473,Z5852,Z1473,Z1473⟩,⟨(R (R (R Z2478 u40 40) u47 47) u64 64),Z7148,(R (R (R Z2478 u40 40) u47 47) u64 64),(R (R (R Z2478 u40 40) u47 47) u64 64)⟩,Z3493⟩,⟨⟨Z932,(R (R Z5276 u42 42) u106 106),Z932,Z932⟩,⟨(R u32 Z1617 32),Z6234,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u124 Z2710 124),(R (R Z7391 u64 64) u128 128),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3749,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z950,Z5288,Z950,Z950⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R Z6290 u64 64) u128 128),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u53 Z2724 53),Z7399,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4200,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1135,(R (R Z5472 u42 42) u106 106),Z1135,Z1135⟩,⟨Z1942,(R Z6642 u47 47),Z1942,Z1942⟩,⟨(R u104 Z2891 104),(R (R Z7681 u64 64) u128 128),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4384 u42 42) u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1313,(R Z5723 u103 103),Z1313,Z1313⟩,⟨(R Z2267 u60 60),Z6922,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3175⟩,⟨⟨(R u78 Z692 78),Z4608,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1485,Z5868,Z1485,Z1485⟩,⟨Z2484,Z7173,Z2484,Z2484⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3792,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z982 4),(R Z5329 u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1750,Z6354,Z1750,Z1750⟩,⟨(R u117 Z2744 117),(R (R Z7443 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u86 Z264 86),Z4236,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1166,(R (R Z5544 u42 42) u106 106),Z1166,Z1166⟩,⟨(R Z2003 u47 47),Z6716,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2928 57),(R Z7760 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4497,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1338,(R (R Z5762 u42 42) u106 106),Z1338,Z1338⟩,⟨Z2323,(R (R Z6958 u64 64) u128 128),Z2323,Z2323⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u15 Z710 15),Z4686,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z6030,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2576,(R Z7224 u47 47),Z2576,Z2576⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3835,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1023,(R (R Z5375 u42 42) u106 106),Z1023,Z1023⟩,⟨Z1815,Z6430,Z1815,Z1815⟩,⟨(R u117 Z2781 117),(R Z7483 u47 47),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4278,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1202 32),Z5577,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u57 Z2100 57),Z6788,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2955 57),(R (R Z7796 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4540 u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1375,(R (R Z5782 u42 42) u106 106),Z1375,Z1375⟩,⟨(R (R Z2371 u14 14) u42 42),(R Z7006 u47 47),(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,Z3355⟩,⟨⟨(R u78 Z797 78),Z5200,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u32 Z1562 32),Z6110,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2639,(R (R Z7271 u64 64) u128 128),Z2639,Z2639⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3881,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 Z1113 86),Z5413,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u68 Z1860 68),Z6542,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2819 53),(R (R Z7587 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4330 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),Z5676,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,(R (R Z6880 u64 64) u128 128),Z2220,Z2220⟩,⟨(R u124 Z3098 124),(R Z7849 u47 47),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z644,(R (R Z4570 u42 42) u106 106),Z644,Z644⟩,⟨(R u124 Z1424 124),Z5821,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2439,Z7071,Z2439,Z2439⟩,Z3422⟩,⟨⟨(R Z890 u22 22),(R Z5259 u103 103),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R Z1601 u96 96),Z6182,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2693,(R Z7304 u47 47),Z2693,Z2693⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z958,Z5299,Z958,Z958⟩,⟨(R u65 Z1692 65),Z6306,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2729 53),Z7413,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4212 u103 103),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1151,Z5492,Z1151,Z1151⟩,⟨Z1949,Z6674,Z1949,Z1949⟩,⟨(R u104 Z2901 104),Z7693,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u15 Z499 15),Z4400,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1317,(R Z5736 u103 103),Z1317,Z1317⟩,⟨(R u124 Z2276 124),Z6928,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u78 Z696 78),Z4626,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1497,Z5962,Z1497,Z1497⟩,⟨(R u104 Z2491 104),Z7179,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3540⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3801,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z989 4),Z5336,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1764 u106 106),Z6374,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2749 117),Z7453,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z281,Z4246,Z281,Z281⟩,⟨Z1175,(R (R Z5549 u42 42) u106 106),Z1175,Z1175⟩,⟨(R u104 Z2071 104),(R Z6728 u47 47),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z2933 121),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4509,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1349,(R (R Z5767 u42 42) u106 106),Z1349,Z1349⟩,⟨Z2334,Z6972,Z2334,Z2334⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u15 Z717 15),Z4696,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u86 Z1544 86),Z6046,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2598,(R Z7235 u47 47),Z2598,Z2598⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3854,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z5380 u42 42) u106 106),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u4 Z1822 4),Z6450,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2785 117),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4290,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u86 Z1212 86),(R (R (R Z5653 u42 42) u103 103) u106 106),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u121 Z2126 121),Z6796,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2977 121),(R (R Z7811 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z595,(R (R Z4554 u42 42) u106 106),Z595,Z595⟩,⟨(R Z1389 u123 123),Z5789,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2377,(R Z7019 u47 47),Z2377,Z2377⟩,Z3373⟩,⟨⟨(R u1 Z814 1),Z5208,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1566,Z6126,Z1566,Z1566⟩,⟨(R Z2660 u123 123),(R (R Z7286 u64 64) u128 128),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3885,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1117 86),Z5429,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1871,Z6564,Z1871,Z1871⟩,⟨(R u117 Z2833 117),(R (R Z7617 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4346,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),Z5694,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2230,Z6901,Z2230,Z2230⟩,(R u124 (R Z3102 u123 123) 124)⟩,⟨⟨(R u78 Z680 78),(R (R Z4576 u42 42) u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u124 Z1436 124),Z5833,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R Z2451 u79 79) u103 103),(R (R Z7094 u64 64) u128 128),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3441⟩,⟨⟨Z899,(R (R Z5268 u42 42) u106 106),Z899,Z899⟩,⟨(R Z1605 u79 79),Z6206,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2699,(R Z7340 u47 47),Z2699,Z2699⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3776,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z967,Z5308,Z967,Z967⟩,⟨(R u65 Z1703 65),Z6322,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2736 53),Z7423,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z225,Z4217,Z225,Z225⟩,⟨Z1156,Z5528,Z1156,Z1156⟩,⟨(R u104 Z1961 104),(R (R Z6688 u64 64) u128 128),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z2916 57),(R (R Z7729 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z523,Z4415,Z523,Z523⟩,⟨Z1326,(R (R Z5753 u42 42) u106 106),Z1326,Z1326⟩,⟨(R Z2290 u106 106),Z6934,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u78 Z700 78),Z4641,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u32 Z1501 32),Z5978,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2503 u128 128),Z7192,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3550⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3826,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1004 68),Z5356,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1776,(R (R Z6398 u64 64) u128 128),Z1776,Z1776⟩,⟨Z2753,Z7459,Z2753,Z2753⟩⟩,⟨⟨Z304,Z4256,Z304,Z304⟩,⟨Z1179,Z5555,Z1179,Z1179⟩,⟨(R u104 (R Z2077 u103 103) 104),Z6749,(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨(R u121 Z2941 121),Z7780,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4516 u42 42) u103 103) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1364,(R (R Z5772 u42 42) u106 106),Z1364,Z1364⟩,⟨Z2345,Z6983,Z2345,Z2345⟩,Z3319⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z4716,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u32 Z1554 32),Z6074,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2608,(R (R Z7247 u64 64) u128 128),Z2608,Z2608⟩,Z3615⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3873,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1064 117),Z5390,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1834 4),Z6486,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z7530 u64 64) u128 128),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4300,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u86 Z1224 86),(R (R Z5664 u42 42) u106 106),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2198,Z6825,Z2198,Z2198⟩,⟨(R u57 Z3011 57),(R (R Z7826 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z614 15),(R (R Z4560 u42 42) u106 106),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R Z1393 u123 123),Z5794,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2388,(R (R Z7033 u64 64) u128 128),Z2388,Z2388⟩,Z3380⟩,⟨⟨(R u65 Z849 65),Z5233,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u15 Z1570 15),Z6142,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2666,(R Z7290 u47 47),Z2666,Z2666⟩,Z3672⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3958,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1123 86),(R Z5462 u103 103),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u117 Z1903 117),Z6582,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2845 117),Z7639,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4361,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,(R (R (R Z5709 u42 42) u103 103) u106 106),Z1288,Z1288⟩,⟨(R Z2239 u123 123),Z6907,(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u78 Z684 78),(R (R Z4584 u42 42) u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1469,Z5843,Z1469,Z1469⟩,⟨Z2467,(R (R Z7136 u64 64) u128 128),Z2467,Z2467⟩,Z3488⟩,⟨⟨Z914,(R (R Z5272 u42 42) u106 106),Z914,Z914⟩,⟨(R u32 Z1611 32),Z6226,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u124 Z2706 124),Z7365,(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3786,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z973 4),Z5318,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1735,Z6342,Z1735,Z1735⟩,⟨(R u117 Z2740 117),Z7436,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z4228,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨Z1161,(R Z5538 u103 103),Z1161,Z1161⟩,⟨(R u104 Z1965 104),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z2921 57),(R Z7738 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z543,(R (R Z4475 u42 42) u106 106),Z543,Z543⟩,⟨Z1331,(R (R Z5757 u42 42) u106 106),Z1331,Z1331⟩,⟨(R Z2319 u47 47),Z6941,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3211⟩,⟨⟨(R u78 Z704 78),Z4656,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R (R Z1525 u14 14) u22 22),Z6010,(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7198,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3575⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨(R u68 Z1012 68),(R Z5369 u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1799,Z6412,Z1799,Z1799⟩,⟨(R u53 Z2758 53),(R (R Z7467 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R (R Z4273 u42 42) u106 106),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u32 Z1187 32),Z5564,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u104 (R Z2081 u103 103) 104),Z6780,(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,⟨(R (R u121 Z2945 121) u123 123),(R (R Z7790 u64 64) u128 128),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4532 u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1369,(R (R Z5777 u42 42) u106 106),Z1369,Z1369⟩,⟨Z2350,Z6997,Z2350,Z2350⟩,Z3341⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5193,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u32 Z1558 32),Z6094,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2613,(R Z7262 u47 47),Z2613,Z2613⟩,Z3619⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3877,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1104 86),Z5403,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u68 Z1853 68),Z6498,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2809 53),(R Z7561 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z4314,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨(R u57 Z1242 57),(R (R Z5668 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2215 u47 47),(R (R Z6847 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3015 57),(R Z7843 u47 47),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4566 u42 42) u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1405 32),Z5805,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2395 u106 106),Z7048,(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3415⟩,⟨⟨Z864,Z5251,Z864,Z864⟩,⟨Z1592,(R (R Z6166 u64 64) u128 128),Z1592,Z1592⟩,⟨Z2678,Z7297,Z2678,Z2678⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4192,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u86 Z1127 86),(R (R Z5467 u42 42) u106 106),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u117 Z1917 117),Z6602,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2881 u64 64),(R (R Z7651 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z461 u14 14),Z4368,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1302,(R (R (R Z5713 u42 42) u103 103) u106 106),Z1302,Z1302⟩,⟨(R (R Z2263 u42 42) u60 60),(R Z6914 u47 47),(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u78 Z688 78),Z4596,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1474,Z5855,Z1474,Z1474⟩,⟨(R (R (R Z2479 u40 40) u47 47) u64 64),(R (R Z7151 u64 64) u128 128),(R (R (R Z2479 u40 40) u47 47) u64 64),(R (R (R Z2479 u40 40) u47 47) u64 64)⟩,Z3495⟩,⟨⟨Z935,Z5277,Z935,Z935⟩,⟨(R u32 Z1618 32),Z6246,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2715,(R Z7392 u47 47),Z2715,Z2715⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z952,Z5290,Z952,Z952⟩,⟨(R (R u32 Z1630 32) u64 64),Z6294,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u53 Z2725 53),Z7402,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4206,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1137,Z5473,Z1137,Z1137⟩,⟨(R Z1945 u40 40),Z6646,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u104 Z2895 104),(R (R Z7684 u64 64) u128 128),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u78 Z478 78),Z4388,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1314,(R Z5728 u103 103),Z1314,Z1314⟩,⟨(R (R Z2268 u42 42) u60 60),Z6923,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,Z3178⟩,⟨⟨(R u78 Z693 78),Z4613,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1487,Z5871,Z1487,Z1487⟩,⟨(R u104 Z2485 104),Z7176,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3794,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z984 4),(R (R Z5330 u42 42) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1760 u106 106),Z6358,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2745 117),Z7449,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4237,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1169,(R (R Z5545 u42 42) u106 106),Z1169,Z1169⟩,⟨(R u104 Z2067 104),Z6719,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u57 Z2929 57),(R (R Z7762 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4498,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1339,(R (R Z5763 u42 42) u106 106),Z1339,Z1339⟩,⟨Z2325,Z6962,Z2325,Z2325⟩,(R Z3237 u47 47)⟩,⟨⟨(R u15 Z711 15),Z4688,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u86 Z1535 86),Z6034,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2581,(R (R Z7226 u64 64) u128 128),Z2581,Z2581⟩,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3837,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5376 u42 42) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1816 u103 103),Z6442,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2782 117),Z7484,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4282,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1205 u22 22),Z5582,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u121 Z2121 121),Z6789,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7799,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4548 u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1379,(R (R Z5784 u42 42) u106 106),Z1379,Z1379⟩,⟨(R (R Z2373 u14 14) u42 42),(R (R Z7008 u64 64) u128 128),(R (R Z2373 u14 14) u42 42),(R (R Z2373 u14 14) u42 42)⟩,Z3357⟩,⟨⟨(R u78 Z799 78),Z5204,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z6114,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2645,Z7274,Z2645,Z2645⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3882,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u86 Z1114 86),Z5417,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z6544,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u53 Z2820 53),(R (R Z7596 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4332 u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),Z5681,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2222,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2222,Z2222⟩,⟨(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R (R Z7850 u47 47) u64 64) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩⟩,⟨⟨Z645,(R (R Z4572 u42 42) u106 106),Z645,Z645⟩,⟨(R u124 Z1429 124),Z5822,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2448 u103 103),Z7077,(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3424⟩,⟨⟨Z894,(R Z5263 u103 103),Z894,Z894⟩,⟨(R (R Z1602 u79 79) u96 96),Z6186,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u124 Z2694 124),(R (R Z7306 u64 64) u128 128),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z961,Z5301,Z961,Z961⟩,⟨(R u65 Z1694 65),Z6310,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2731 53),Z7415,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4213 u42 42) u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1153,Z5501,Z1153,Z1153⟩,⟨(R Z1950 u40 40),(R Z6678 u47 47),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u104 Z2904 104),(R Z7694 u47 47),(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R u15 Z505 15),Z4402,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1319,(R Z5741 u103 103),Z1319,Z1319⟩,⟨(R u124 Z2278 124),(R Z6929 u47 47),(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u78 Z697 78),Z4628,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1498,Z5966,Z1498,Z1498⟩,⟨Z2493,Z7184,Z2493,Z2493⟩,Z3542⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3803,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z990 4),Z5338,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1765,Z6382,Z1765,Z1765⟩,⟨(R u117 Z2750 117),Z7456,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u15 Z290 15),Z4248,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1176,(R (R Z5550 u42 42) u106 106),Z1176,Z1176⟩,⟨(R u104 Z2072 104),(R (R Z6730 u64 64) u128 128),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z2934 121),(R (R Z7768 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4510,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1358,(R (R Z5768 u42 42) u106 106),Z1358,Z1358⟩,⟨Z2336,Z6978,Z2336,Z2336⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u15 Z719 15),Z4704,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u78 Z1545 78),Z6050,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2601,(R (R Z7237 u64 64) u128 128),Z2601,Z2601⟩,Z3601⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3861,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z5381 u42 42) u106 106),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u4 Z1827 4),Z6466,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7492,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4294,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1215,(R Z5659 u103 103),Z1215,Z1215⟩,⟨(R u121 Z2128 121),(R (R Z6805 u64 64) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2979 121),(R Z7812 u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z599,(R (R Z4556 u42 42) u106 106),Z599,Z599⟩,⟨(R Z1390 u123 123),Z5790,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u78 Z2378 78),(R (R Z7021 u64 64) u128 128),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3375⟩,⟨⟨(R u1 Z823 1),(R Z5211 u103 103),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u15 Z1567 15),Z6130,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R Z2661 u123 123),(R Z7287 u47 47),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3886,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u86 Z1118 86),(R (R Z5444 u42 42) u106 106),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u53 Z1874 53),(R (R Z6566 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2834 117),(R (R Z7626 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4350,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),Z5700,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2233,Z6902,Z2233,Z2233⟩,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨⟨(R u78 Z681 78),(R (R Z4581 u42 42) u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1441 u96 96),Z5837,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R Z2452 u79 79) u103 103),(R (R Z7117 u64 64) u128 128),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3462⟩,⟨⟨(R u86 Z901 86),(R (R Z5269 u42 42) u106 106),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u32 Z1607 32),Z6218,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u124 Z2700 124),(R (R Z7342 u64 64) u128 128),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3778,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z968,Z5312,Z968,Z968⟩,⟨Z1706,Z6330,Z1706,Z1706⟩,⟨(R u117 Z2737 117),Z7430,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z228,Z4220,Z228,Z228⟩,⟨Z1157,Z5530,Z1157,Z1157⟩,⟨(R u104 Z1962 104),Z6694,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z2917 57),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z529,Z4416,Z529,Z529⟩,⟨Z1328,(R (R Z5754 u42 42) u106 106),Z1328,Z1328⟩,⟨Z2295,Z6935,Z2295,Z2295⟩,(R Z3206 u128 128)⟩,⟨⟨(R u78 Z701 78),Z4643,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u32 Z1504 32),Z5982,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7193,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3827,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1006 68),Z5359,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1777,(R (R Z6400 u64 64) u128 128),Z1777,Z1777⟩,⟨(R u53 Z2754 53),(R (R Z7460 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z328 u79 79),Z4258,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1180,Z5557,Z1180,Z1180⟩,⟨(R u104 (R Z2078 u103 103) 104),Z6753,(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨(R u121 Z2942 121),(R (R Z7781 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4524 u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1366,(R (R Z5773 u42 42) u106 106),Z1366,Z1366⟩,⟨Z2346,Z6988,Z2346,Z2346⟩,Z3331⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z4717,(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u32 Z1555 32),Z6082,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2609,Z7253,Z2609,Z2609⟩,Z3616⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3874,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1065 117),Z5393,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1838 4),(R (R Z6490 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2806,(R (R Z7538 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z4308,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨(R Z1233 u96 96),(R (R Z5665 u42 42) u106 106),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2210 u47 47),(R (R Z6828 u64 64) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3012 57),(R Z7827 u47 47),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4562 u42 42) u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1394,Z5798,Z1394,Z1394⟩,⟨(R u78 Z2389 78),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3384⟩,⟨⟨(R u65 Z851 65),Z5234,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u15 Z1572 15),Z6150,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2667,(R (R (R Z7291 u47 47) u64 64) u128 128),Z2667,Z2667⟩,Z3674⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3966,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1124 86),(R (R Z5464 u42 42) u106 106),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u117 Z1905 117),Z6594,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2847 117),(R Z7640 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4363,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1296,(R (R (R Z5710 u42 42) u103 103) u106 106),Z1296,Z1296⟩,⟨(R Z2240 u123 123),Z6908,(R Z2240 u123 123),(R Z2240 u123 123)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 Z685 78),(R (R Z4585 u42 42) u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1470,Z5845,Z1470,Z1470⟩,⟨(R (R (R Z2475 u40 40) u47 47) u64 64),Z7143,(R (R (R Z2475 u40 40) u47 47) u64 64),(R (R (R Z2475 u40 40) u47 47) u64 64)⟩,Z3489⟩,⟨⟨Z917,(R (R Z5273 u42 42) u106 106),Z917,Z917⟩,⟨(R u32 Z1612 32),(R (R Z6230 u64 64) u128 128),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u124 Z2707 124),(R Z7367 u47 47),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3787,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z976 4),Z5322,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1736 u42 42),(R (R Z6346 u64 64) u128 128),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2741 117),Z7439,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4229,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1163,(R Z5540 u103 103),Z1163,Z1163⟩,⟨Z1975,(R (R (R Z6708 u47 47) u64 64) u128 128),Z1975,Z1975⟩,⟨(R u57 Z2922 57),(R (R Z7740 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4476 u42 42) u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1335,(R (R Z5759 u42 42) u106 106),Z1335,Z1335⟩,⟨Z2320,Z6942,Z2320,Z2320⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u15 Z706 15),Z4668,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u86 Z1531 86),(R Z6018 u47 47),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7199 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3577⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3831,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5371 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1805,Z6414,Z1805,Z1805⟩,⟨(R u53 Z2759 53),(R (R Z7473 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z334,(R (R Z4274 u42 42) u106 106),Z334,Z334⟩,⟨(R u32 Z1190 32),Z5568,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u104 Z2082 104),Z6781,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2946,(R Z7791 u47 47),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z581 68),(R Z4536 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1370,(R (R Z5778 u42 42) u106 106),Z1370,Z1370⟩,⟨Z2351,(R (R Z7000 u64 64) u128 128),Z2351,Z2351⟩,Z3351⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5196,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u32 (R u15 Z1559 15) 32),(R (R Z6098 u64 64) u128 128),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨Z2623,Z7263,Z2623,Z2623⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3878,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u86 Z1105 86),Z5406,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u68 Z1854 68),(R (R Z6530 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2810 53),Z7574,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z387,Z4316,Z387,Z387⟩,⟨(R u57 Z1248 57),(R (R Z5670 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2216,(R (R Z6855 u64 64) u128 128),Z2216,Z2216⟩,⟨(R u124 Z3092 124),(R (R Z7845 u64 64) u128 128),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4567 u42 42) u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1406 32),Z5809,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2428,(R (R Z7052 u64 64) u128 128),Z2428,Z2428⟩,Z3417⟩,⟨⟨(R Z885 u22 22),Z5254,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1594,(R (R Z6168 u64 64) u128 128),Z1594,Z1594⟩,⟨(R Z2690 u60 60),Z7298,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4194,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u86 Z1128 86),(R (R Z5468 u42 42) u106 106),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R Z1919 u103 103),(R (R Z6626 u64 64) u128 128),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R (R Z2883 u40 40) u64 64),(R (R Z7659 u64 64) u128 128),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4380 u103 103),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1305,(R (R (R Z5715 u42 42) u103 103) u106 106),Z1305,Z1305⟩,⟨(R Z2264 u42 42),(R (R Z6916 u64 64) u128 128),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u78 Z689 78),Z4598,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1475,Z5856,Z1475,Z1475⟩,⟨(R (R Z2480 u40 40) u64 64),(R (R Z7157 u64 64) u128 128),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3498⟩,⟨⟨Z938,Z5281,Z938,Z938⟩,⟨(R u32 Z1620 32),Z6254,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u53 Z2721 53),(R (R Z7394 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3738⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30712 ok30712)
