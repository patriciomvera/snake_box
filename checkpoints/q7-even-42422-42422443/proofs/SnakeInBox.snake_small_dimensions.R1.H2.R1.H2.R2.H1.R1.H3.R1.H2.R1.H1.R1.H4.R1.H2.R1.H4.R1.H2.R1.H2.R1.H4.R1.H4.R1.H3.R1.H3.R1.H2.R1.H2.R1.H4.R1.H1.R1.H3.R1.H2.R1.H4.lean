import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s18721 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144031961552699436) (lf 90117) (lf 90117)) (node (lf 131403384938639) (lf 8560009903114404757516) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232909938719) (lf 1153040265822011472) (lf 52232909938719) (lf 52232909938719)) (lf 3162407)) (node (node (lf 9961376916589078724614) (lf 126451354222644) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 483373) (lf 999877188910809102) (lf 483373) (lf 483373)) (lf 1117020816129425576) (lf 3424633)) (node (node (lf 10738679948) (lf 1022413881831981068) (lf 10738679948) (lf 10738679948)) (node (lf 7047028807) (lf 8191093047033168429088) (lf 7047028807) (lf 7047028807)) (lf 2007251) (lf 1144016568994218042)) (node (node (lf 11275640994) (lf 140752723427366) (lf 11275640994) (lf 11275640994)) (node (lf 1761491) (lf 6789194543922755797030) (lf 1761491) (lf 1761491)) (lf 1153060609606975724) (lf 7896044219945569435678))) (node (node (node (lf 106663500660870) (lf 139646433361964) (lf 106663500660870) (lf 106663500660870)) (node (lf 11879694480) (lf 8191327223218675843084) (lf 11879694480) (lf 11879694480)) (lf 6376005665) (lf 3195205)) (node (node (lf 5435957261) (lf 9298122885732774887482) (lf 5435957261) (lf 5435957261)) (node (lf 69823216705583) (lf 720658409925640214) (lf 69823216705583) (lf 69823216705583)) (lf 1958091) (lf 3539327)) (node (node (lf 52231030431771) (lf 1022413881966198798) (lf 52231030431771) (lf 52231030431771)) (node (lf 6107537483) (lf 7010591498306157215776) (lf 6107537483) (lf 6107537483)) (lf 7852564533) (lf 1026940570868416602)) (node (node (lf 8486285992611741450374) (lf 1022424880303865918) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 52232775720983) (lf 8560118009296671146032) (lf 52232775720983) (lf 52232775720983)) (lf 140203773386943) (lf 8486529181489698734110))) (node (node (node (lf 335897) (lf 9371972905825460846638) (lf 335897) (lf 335897)) (node (lf 16577405095) (lf 8191048001141289992206) (lf 16577405095) (lf 16577405095)) (lf 57731139018789) (lf 3359067)) (node (node (lf 10256524826167014998022) (lf 1035940071998275660) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4228325425) (lf 855766398747000854) (lf 4228325425) (lf 4228325425)) (lf 16980484325) (lf 102263641554988)) (node (node (lf 122606218076311) (lf 1022435872735952918) (lf 122606218076311) (lf 122606218076311)) (node (lf 100344827939109294114947140) (lf 882793494069411872) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2040055) (lf 1135033558995271782)) (node (node (lf 11879653541) (lf 140752723689542) (lf 11879653541) (lf 11879653541)) (node (lf 9076798001593970114710) (lf 140749300269104) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3383707) (lf 95665028186156))) (node (node (node (lf 11476770955) (lf 112157702848564) (lf 11476770955) (lf 11476770955)) (node (lf 8120639541) (lf 7674638246268285353998) (lf 8120639541) (lf 8120639541)) (lf 9076870068535266394278) (lf 3457383)) (node (node (lf 10404368998033136959498) (lf 9372081016405773746266) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11953940559313576148996) (lf 720660608948895770) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1958063) (lf 1135002772669693998)) (node (node (lf 270361) (lf 1022439171941974048) (lf 270361) (lf 270361)) (node (lf 16040730767) (lf 999887084515459104) (lf 16040730767) (lf 16040730767)) (lf 141303956054201) (lf 86868935147550)) (node (node (lf 3288703013) (lf 6789041407241773760524) (lf 3288703013) (lf 3288703013)) (node (lf 1126021967331868826) (lf 8560289150480558047288) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3326223) (lf 1035930175722176556)))) (node (node (node (node (lf 548871) (lf 1144034160575987756) (lf 548871) (lf 548871)) (node (lf 8781505959783715651726) (lf 1153011673955860492) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 17114587355) (lf 999917870841036888) (lf 17114587355) (lf 17114587355)) (lf 3457325)) (node (node (lf 96216999387275) (lf 136347495825460) (lf 96216999387275) (lf 96216999387275)) (node (lf 434221) (lf 1153049057485979662) (lf 434221) (lf 434221)) (lf 1117020815994978472) (lf 3187075)) (node (node (lf 34636831121435) (lf 1022425976460066828) (lf 34636831121435) (lf 34636831121435)) (node (lf 7047094345) (lf 7674593220167616217120) (lf 7047094345) (lf 7047094345)) (lf 2023603) (lf 1035940073541779532)) (node (node (lf 15302197413) (lf 1022431476434206768) (lf 15302197413) (lf 15302197413)) (node (lf 14430134467) (lf 828753597075750950) (lf 14430134467) (lf 14430134467)) (lf 2089087) (lf 9297996769550045495326))) (node (node (node (lf 1105927) (lf 918829986595897390) (lf 1105927) (lf 1105927)) (node (lf 1532083) (lf 5903633721598635327502) (lf 1532083) (lf 1532083)) (lf 5973352481) (lf 3162439)) (node (node (lf 9731956877) (lf 1116994970223247418) (lf 9731956877) (lf 9731956877)) (node (lf 12819325087) (lf 6789140491931134230550) (lf 12819325087) (lf 12819325087)) (lf 1663147) (lf 86870478716958)) (node (node (lf 86441664369572614550798350) (lf 1022431474152505358) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 13758980235) (lf 828750298540867616) (lf 13758980235) (lf 13758980235)) (lf 16980549861) (lf 1117012563415990362)) (node (node (lf 3825541159) (lf 1022425980218163268) (lf 3825541159) (lf 3825541159)) (node (lf 103367511432038939215151126) (lf 1153025970023153712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141304359002361) (lf 9371972897029367824414))) (node (node (node (lf 1384583) (lf 918836583665713204) (lf 1384583) (lf 1384583)) (node (lf 12013854871) (lf 6493974567954688507918) (lf 12013854871) (lf 12013854871)) (lf 9003074085041039229124) (lf 3539291)) (node (node (lf 10256777031044682629126) (lf 9298140915524447191126) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 466977) (lf 936831192039817238) (lf 466977) (lf 466977)) (lf 1957999) (lf 9060614188)) (node (node (lf 105014031999119) (lf 1022405086678351898) (lf 105014031999119) (lf 105014031999119)) (node (lf 114912724033677) (lf 8191246169420499304480) (lf 114912724033677) (lf 114912724033677)) (lf 16577781975) (lf 139647037456496)) (node (node (lf 15637815465) (lf 140752723771472) (lf 15637815465) (lf 15637815465)) (node (lf 8120901657) (lf 855785090444673080) (lf 8120901657) (lf 8120901657)) (lf 3260681) (lf 112155286732844))) (node (node (node (lf 11476885643) (lf 981902372551442484) (lf 11476885643) (lf 11476885643)) (node (lf 1531963) (lf 828740402936217614) (lf 1531963) (lf 1531963)) (lf 62129454243941) (lf 3506539)) (node (node (lf 12550660251) (lf 1144039658134306916) (lf 12550660251) (lf 12550660251)) (node (lf 15369609413) (lf 7674638252865355120666) (lf 15369609413) (lf 15369609413)) (lf 13577312605488510795824) (lf 119855827861556)) (node (node (lf 1335331) (lf 1022413883442593828) (lf 1335331) (lf 1335331)) (node (lf 999913480043151502) (lf 1153043561135718432) (lf 999913480043151502) (lf 999913480043151502)) (lf 9445854497302812229816) (lf 7527055295275178770462)) (node (node (lf 90673421184014633310388236) (lf 1152999579327774732) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6241869901) (lf 1153040264614051902) (lf 6241869901) (lf 6241869901)) (lf 3277079) (lf 1144016568389681196)))) (node (node (node (node (lf 286739) (lf 1135032458745249836) (lf 286739) (lf 286739)) (node (lf 3288719405) (lf 1153018271025725452) (lf 3288719405) (lf 3288719405)) (node (lf 140202699579551) (lf 1153049062452035672) (lf 140202699579551) (lf 140202699579551)) (lf 3309881)) (node (node (lf 6420178585566483398790) (lf 1144050653250650164) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1564735) (lf 1153006177068728342) (lf 1564735) (lf 1564735)) (lf 909355) (lf 3416479)) (node (node (lf 52229017165847) (lf 1022439170599796748) (lf 52229017165847) (lf 52229017165847)) (node (lf 14564270279) (lf 7231916398394055458848) (lf 14564270279) (lf 14564270279)) (lf 1728691) (lf 1144026464598868044)) (node (node (lf 88859811084653856798556166) (lf 1044959919931719728) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728709) (lf 999890383050342438) (lf 1728709) (lf 1728709)) (lf 14093884496544365527102) (lf 8412679154799943008286))) (node (node (node (lf 581639) (lf 837765195719196718) (lf 581639) (lf 581639)) (node (lf 3825639461) (lf 7231799294908138962958) (lf 3825639461) (lf 3825639461)) (lf 1585318751787155488) (lf 3342663)) (node (node (lf 10805715085) (lf 963882477960216652) (lf 10805715085) (lf 10805715085)) (node (lf 140200551866527) (lf 8191147084731138834454) (lf 140200551866527) (lf 140200551866527)) (lf 8389533805) (lf 981871589245796382)) (node (node (lf 88521357582479) (lf 140752723230734) (lf 88521357582479) (lf 88521357582479)) (node (lf 14698504387) (lf 7305766425083811184672) (lf 14698504387) (lf 14698504387)) (lf 8523817079) (lf 1035953267681312868)) (node (node (lf 7046766629) (lf 1022439174357893188) (lf 7046766629) (lf 7046766629)) (node (lf 119311441649815) (lf 936845485690978352) (lf 119311441649815) (lf 119311441649815)) (lf 17249059064) (lf 9371981904228622581790))) (node (node (node (lf 1646761) (lf 1035930175722176564) (lf 1646761) (lf 1646761)) (node (lf 855785096216887446) (lf 7674566188674247294990) (lf 855785096216887446) (lf 855785096216887446)) (lf 1892455) (lf 3490145)) (node (node (lf 3825410071) (lf 9298194958719975735382) (lf 3825410071) (lf 3825410071)) (node (lf 1597507) (lf 1044917583902113814) (lf 1597507) (lf 1597507)) (lf 8523735143) (lf 837765197262700590)) (node (node (lf 7010483411371519295630) (lf 1022413883174158368) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1062963875027697804) (lf 936836689597956128) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 66527500640313) (lf 783713199668428830)) (node (node (lf 3959791659) (lf 140752723837016) (lf 3959791659) (lf 3959791659)) (node (lf 136354006221000) (lf 882806688208945208) (lf 136354006221000) (lf 136354006221000)) (lf 3195149) (lf 7516618796))) (node (node (node (lf 9887652990688889487364) (lf 1144031961552699444) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015911276699) (lf 7674701296663068655630) (lf 105015911276699) (lf 105015911276699)) (lf 62129454243881) (lf 3441009)) (node (node (lf 14698373275) (lf 1135043453861691504) (lf 14698373275) (lf 14698373275)) (node (lf 12027736542807803314182) (lf 140747823874074) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 958547) (lf 139647037456436)) (node (node (lf 12013838499) (lf 124805576359972) (lf 12013838499) (lf 12013838499)) (node (lf 1071978770662473870) (lf 1153018272636338212) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 1007707) (lf 918821190502875166)) (node (node (lf 34637770711055) (lf 6125039685380314759180) (lf 34637770711055) (lf 34637770711055)) (node (lf 1826911) (lf 1153040265150922822) (lf 1826911) (lf 1826911)) (lf 3195163) (lf 112157702848556)))) (node (node (node (node (lf 1138823) (lf 1135033558256893996) (lf 1138823) (lf 1138823)) (node (lf 7583703085) (lf 828739303424589836) (lf 7583703085) (lf 7583703085)) (lf 6376104017) (lf 3350935)) (node (node (lf 3288473615) (lf 8043744288718243676218) (lf 3288473615) (lf 3288473615)) (node (lf 4228243487) (lf 6789122477532624715798) (lf 4228243487) (lf 4228243487)) (lf 1941731) (lf 3408255)) (node (node (lf 34636696870935) (lf 1022401787338113038) (lf 34636696870935) (lf 34636696870935)) (node (lf 15638012101) (lf 792721501521838112) (lf 15638012101) (lf 15638012101)) (lf 8121131109) (lf 117656804786262)) (node (node (lf 15503532199) (lf 1022424879901212728) (lf 15503532199) (lf 15503532199)) (node (lf 2007237) (lf 7674674293757002055728) (lf 2007237) (lf 2007237)) (lf 141304358887647) (lf 8412697169198452523038))) (node (node (node (lf 1630343) (lf 963865985285799982) (lf 1630343) (lf 1630343)) (node (lf 12819308711) (lf 1153003977508569102) (lf 12819308711) (lf 12819308711)) (lf 1892579) (lf 3424599)) (node (node (lf 14027071633) (lf 8486529206778466173004) (lf 14027071633) (lf 14027071633)) (node (lf 140200551768223) (lf 828744800982728726) (lf 140200551768223) (lf 140200551768223)) (lf 7315693613) (lf 1116979578067157022)) (node (node (lf 122606352326799) (lf 1022413882503069718) (lf 122606352326799) (lf 122606352326799)) (node (lf 51132727140421) (lf 8191210140623480274976) (lf 51132727140421) (lf 51132727140421)) (lf 8523800663) (lf 1135032459483644004)) (node (node (lf 11342766245) (lf 1022435875957178438) (lf 11342766245) (lf 11342766245)) (node (lf 135804116066455) (lf 8191327243009885143088) (lf 135804116066455) (lf 135804116066455)) (lf 3260675) (lf 837765192095219756))) (node (node (node (lf 1812045835) (lf 1144016568389681204) (lf 1812045835) (lf 1812045835)) (node (lf 1107989974287171734) (lf 1153009475066789902) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 128108608413863) (lf 3457381)) (node (node (lf 5973155865) (lf 9371972930014716657754) (lf 5973155865) (lf 5973155865)) (node (lf 8338874188302428700867) (lf 6051252716781923729434) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1958119) (lf 1035923580867362862)) (node (node (lf 2214846489) (lf 1022425977802244128) (lf 2214846489) (lf 2214846489)) (node (lf 14966988999) (lf 972865486616985632) (lf 14966988999) (lf 14966988999)) (lf 141303956299993) (lf 963857187447603230)) (node (node (lf 11745452171) (lf 140752723886174) (lf 11745452171) (lf 11745452171)) (node (lf 104576584825608357357961242) (lf 1153035866164822072) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162383) (lf 918836583665713196))) (node (node (node (lf 13758505101) (lf 1144034160575987764) (lf 13758505101) (lf 13758505101)) (node (lf 1126004372998013082) (lf 1153030365788028942) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 66528037642281) (lf 3424627)) (node (node (lf 1319067) (lf 1022401787203895308) (lf 1319067) (lf 1319067)) (node (lf 8486466154191170060422) (lf 6789140497428692369440) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 811091) (lf 1026922978682372154)) (node (node (lf 55528894341157) (lf 1022425978204897318) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027432081) (lf 1153035864822644772) (lf 14027432081) (lf 14027432081)) (lf 2056411) (lf 86868935213086)) (node (node (lf 105015240155307) (lf 7305631306099873546252) (lf 105015240155307) (lf 105015240155307)) (node (lf 8523604055) (lf 1153049061244076102) (lf 8523604055) (lf 8523604055)) (lf 3178789) (lf 1026938369496236076))))) (node (node (node (node (node (lf 155653) (lf 1026940568519524396) (lf 155653) (lf 155653)) (node (lf 7010555477762724118670) (lf 6789140486433576091660) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 69825364451359) (lf 999913472794525776) (lf 69825364451359) (lf 69825364451359)) (lf 3227943)) (node (node (lf 9961448974183116652550) (lf 1117019159478976564) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1024059) (lf 1044913185855602702) (lf 1024059) (lf 1024059)) (lf 1049465172316979368) (lf 3449251)) (node (node (lf 1302559) (lf 1022418279878557708) (lf 1302559) (lf 1302559)) (node (lf 5436416069) (lf 8560027928508030550048) (lf 5436416069) (lf 5436416069)) (lf 2007219) (lf 981896878013235276)) (node (node (lf 125355601207458) (lf 1022418282294476848) (lf 125355601207458) (lf 125355601207458)) (node (lf 1794259) (lf 7674638259462424887334) (lf 1794259) (lf 1794259)) (lf 1153060609606975724) (lf 8043618172535514284062))) (node (node (node (lf 106501) (lf 1144050653250650156) (lf 106501) (lf 106501)) (node (lf 97318457376912) (lf 999876089399181324) (lf 97318457376912) (lf 97318457376912)) (lf 6241853521) (lf 3227973)) (node (node (lf 3288604689) (lf 9371909862027747311674) (lf 3288604689) (lf 3288604689)) (node (lf 69823216705567) (lf 8191075027137100775446) (lf 69823216705567) (lf 69823216705567)) (lf 1958059) (lf 126452897726469)) (node (node (lf 34636696838159) (lf 1022418280012775438) (lf 34636696838159) (lf 34636696838159)) (node (lf 1679563) (lf 7231952427191074488352) (lf 1679563) (lf 1679563)) (lf 16980582645) (lf 1035947767908483077)) (node (node (lf 1384489) (lf 1022435875420307518) (lf 1384489) (lf 1384489)) (node (lf 48934106488855) (lf 1153022671488221232) (lf 48934106488855) (lf 48934106488855)) (lf 9445881521099734106334) (lf 1026907583976079390))) (node (node (node (lf 598041) (lf 1116988373153480750) (lf 598041) (lf 598041)) (node (lf 16577405079) (lf 1153006176531857422) (lf 16577405079) (lf 16577405079)) (lf 107598678076773038304280644) (lf 3391835)) (node (node (lf 84023517438318590189256710) (lf 9150621000632472748108) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228325409) (lf 7674728322658879438870) (lf 4228325409) (lf 4228325409)) (lf 15906676941) (lf 125353386082348)) (node (node (lf 105014032031887) (lf 124804636835862) (lf 105014032031887) (lf 105014032031887)) (node (lf 100344827939109294114947084) (lf 8191237162221244547104) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 17114783975) (lf 1144040758250029158)) (node (node (lf 12416524453) (lf 1022435876628267088) (lf 12416524453) (lf 12416524453)) (node (lf 1777753) (lf 8560289146082511536176) (lf 1777753) (lf 1777753)) (lf 3178761) (lf 1135002771930857516))) (node (node (node (lf 13624254603) (lf 1117004865827602484) (lf 13624254603) (lf 13624254603)) (node (lf 11511308765289616048152) (lf 8191147080333092323342) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 9076843046387410583718) (lf 3359083)) (node (node (lf 10404369013426501148690) (lf 9150621013826612281444) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 11953940561512800755716) (lf 8191075029336124031002) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 62129454063665) (lf 1144009971924451374)) (node (node (lf 270353) (lf 1044959918857977888) (lf 270353) (lf 270353)) (node (lf 14966939791) (lf 1044923081460252704) (lf 14966939791) (lf 14966939791)) (lf 136904835801273) (lf 1116979577059901470)) (node (node (lf 26941055082509) (lf 7010402336126691033100) (lf 26941055082509) (lf 26941055082509)) (node (lf 1126021967331803290) (lf 7969930293024530235454) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3162391) (lf 102262098051116)))) (node (node (node (node (lf 155659) (lf 1035953265466703916) (lf 155659) (lf 155659)) (node (lf 8781505959783715618958) (lf 6789194529629104635916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14967070879) (lf 1044953867785830488) (lf 14967070879) (lf 14967070879)) (lf 3359023)) (node (node (lf 96217938911371) (lf 138546787516468) (lf 96217938911371) (lf 96217938911371)) (node (lf 1024053) (lf 5903651740395191353366) (lf 1024053) (lf 1024053)) (lf 909421) (lf 3219847)) (node (node (lf 52229017165851) (lf 1022431474018287628) (lf 52229017165851) (lf 52229017165851)) (node (lf 7047159881) (lf 8560036935707285307424) (lf 7047159881) (lf 7047159881)) (lf 2056419) (lf 112159246647372)) (node (node (lf 1368103) (lf 1022435874480783408) (lf 1368103) (lf 1368103)) (node (lf 14698569923) (lf 8560118003799113007142) (lf 14698569923) (lf 14698569923)) (lf 14093884496544902529118) (lf 8043699237328807100446))) (node (node (node (lf 122887) (lf 95665028235310) (lf 122887) (lf 122887)) (node (lf 1466531) (lf 6493929531958414721038) (lf 1466531) (lf 1466531)) (lf 1585318752055656528) (lf 3211591)) (node (node (lf 10805715087) (lf 1135009369001164858) (lf 10805715087) (lf 10805715087)) (node (lf 17114325179) (lf 1153012774138593302) (lf 17114325179) (lf 17114325179)) (lf 9224444023323630321834) (lf 837756401169678366)) (node (node (lf 88521357615247) (lf 1022435872199081998) (lf 88521357615247) (lf 88521357615247)) (node (lf 1663171) (lf 8191183119025716002848) (lf 1663171) (lf 1663171)) (lf 2072821) (lf 1135026961925505114)) (node (node (lf 7046766631) (lf 1022431477776384068) (lf 7046766631) (lf 7046766631)) (node (lf 119311441748119) (lf 1153029268558086192) (lf 119311441748119) (lf 119311441748119)) (lf 141304291885304) (lf 1035914783230836766))) (node (node (node (lf 1646727) (lf 963872580610506804) (lf 1646727) (lf 1646727)) (node (lf 12819161239) (lf 6789122473134578204686) (lf 12819161239) (lf 12819161239)) (lf 9003074085041039229092) (lf 3318163)) (node (node (lf 14429708439) (lf 9371927891819419615318) (lf 14429708439) (lf 14429708439)) (node (lf 401441) (lf 1153035863883120662) (lf 401441) (lf 401441)) (lf 7584211047) (lf 138547525812268)) (node (node (lf 122606218043535) (lf 1022424877887946778) (lf 122606218043535) (lf 122606218043535)) (node (lf 130306155323533) (lf 8560181050895361425440) (lf 130306155323533) (lf 130306155323533)) (lf 2023655) (lf 1135043454599921784)) (node (node (lf 15637881001) (lf 124809066020952) (lf 15637881001) (lf 15637881001)) (node (lf 12691900403601495359512) (lf 8560145035292481929272) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3293449) (lf 117653515960364))) (node (node (node (lf 13624369291) (lf 1035945568885194804) (lf 13624369291) (lf 13624369291)) (node (lf 4228341787) (lf 8191183109130111352846) (lf 4228341787) (lf 4228341787)) (lf 66527500755045) (lf 3285391)) (node (node (lf 14698143899) (lf 9372063007504822370404) (lf 14698143899) (lf 14698143899)) (node (lf 1026932878649893058) (lf 1153018271965249562) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 13577312605488242360368) (lf 126450682724357)) (node (node (lf 2617548835) (lf 1022424878559035428) (lf 2617548835) (lf 2617548835)) (node (lf 1071971074081079438) (lf 1153049058693939232) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 9187586568371679461560) (lf 7895990176750040891422)) (node (node (lf 1433647) (lf 5903633720499123699724) (lf 1433647) (lf 1433647)) (node (lf 8389369947) (lf 140750239793214) (lf 8389369947) (lf 8389369947)) (lf 3293463) (lf 963882476215304236)))) (node (node (node (node (lf 548883) (lf 1144039658134208556) (lf 548883) (lf 548883)) (node (lf 62125695688749) (lf 7231952416195958210572) (lf 62125695688749) (lf 62125695688749)) (node (lf 17114587295) (lf 140752387293276) (lf 17114587295) (lf 17114587295)) (lf 3391803)) (node (node (lf 1187857) (lf 1144052852273938484) (lf 1187857) (lf 1187857)) (node (lf 4228341807) (lf 6051252714582900473878) (lf 4228341807) (lf 4228341807)) (lf 614443) (lf 3506557)) (node (node (lf 34636831121423) (lf 1044959917515800588) (lf 34636831121423) (lf 34636831121423)) (node (lf 15638012103) (lf 7305703374689027883040) (lf 15638012103) (lf 15638012103)) (lf 9224480056518695862450) (lf 981902375571374166)) (node (node (lf 10847144904496058220550) (lf 140752723509296) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 16443449541) (lf 1044926379995136038) (lf 16443449541) (lf 16443449541)) (lf 115457101795695841518534718) (lf 8486466131094915432478))) (node (node (node (lf 1171591) (lf 8043699246124900122670) (lf 1171591) (lf 1171591)) (node (lf 12819308723) (lf 7674521152677973508110) (lf 12819308723) (lf 12819308723)) (lf 827491) (lf 3457357)) (node (node (lf 11879456909) (lf 8412697194487219961932) (lf 11879456909) (lf 11879456909)) (node (lf 12819226783) (lf 1153018271696814102) (lf 12819226783) (lf 12819226783)) (lf 7584194637) (lf 1026907585519583262)) (node (node (lf 105014166282391) (lf 140754333843470) (lf 105014166282391) (lf 105014166282391)) (node (lf 14698504331) (lf 7674701306558673305632) (lf 14698504331) (lf 14698504331)) (lf 8121147495) (lf 125353386180708)) (node (node (lf 3825606697) (lf 1044959921273897028) (lf 3825606697) (lf 3825606697)) (node (lf 122609976631447) (lf 8191291214212866113584) (lf 122609976631447) (lf 122609976631447)) (lf 17249042680) (lf 1116979577060458526))) (node (node (node (lf 109962438246534) (lf 102262098051124) (lf 109962438246534) (lf 109962438246534)) (node (lf 1107989974287270054) (lf 720654011879129102) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 57731273252903) (lf 3514795)) (node (node (lf 5972893719) (lf 1117010363386036310) (lf 5972893719) (lf 5972893719)) (node (lf 4765294659) (lf 140747555438614) (lf 4765294659) (lf 4765294659)) (lf 7449927727) (lf 963865986829303854)) (node (node (lf 8191075032088930599054) (lf 1022418281220735008) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1062962225558880396) (lf 8191291205416773091360) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 13872496543863466164312) (lf 86864908615710)) (node (node (lf 3959808043) (lf 127558583386204) (lf 3959808043) (lf 3959808043)) (node (lf 1794139) (lf 8560172056890246201400) (lf 1794139) (lf 1794139)) (lf 3244301) (lf 136347495333932))) (node (node (node (lf 9887797105876965343236) (lf 1026940568519524404) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015911211163) (lf 855762000700489742) (lf 105015911211163) (lf 105015911211163)) (lf 66528037642341) (lf 3457393)) (node (node (lf 102815008776331) (lf 1144050653250650224) (lf 102815008776331) (lf 102815008776331)) (node (lf 98531217821732469624815622) (lf 1153049058291286042) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 958515) (lf 918836587625283642)) (node (node (lf 12013887651) (lf 1044959919126413348) (lf 12013887651) (lf 12013887651)) (node (lf 1712209) (lf 7674674287159932289060) (lf 1712209) (lf 1712209)) (lf 1007675) (lf 963857187447668766)) (node (node (lf 91277957943850287122169894) (lf 6493974566855176880140) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6376087639) (lf 1044943972181180486) (lf 6376087639) (lf 6376087639)) (lf 3244315) (lf 1135019264605519916)))) (node (node (node (node (lf 1335431) (lf 1144040757645852716) (lf 1335431) (lf 1335431)) (node (lf 7583703057) (lf 8560117989505461846028) (lf 7583703057) (lf 7583703057)) (lf 6376103969) (lf 3522881)) (node (node (lf 5435957263) (lf 8412679170193105797178) (lf 5435957263) (lf 5435957263)) (node (lf 8523341871) (lf 7010483406417541988374) (lf 8523341871) (lf 8523341871)) (lf 1941707) (lf 3441023)) (node (node (lf 52228882915351) (lf 1022405085873045518) (lf 52228882915351) (lf 52228882915351)) (node (lf 14564335817) (lf 8191147090228696973344) (lf 14564335817) (lf 14564335817)) (lf 8121131061) (lf 1117010364392734806)) (node (node (lf 11745419427) (lf 1022435875017654328) (lf 11745419427) (lf 11745419427)) (node (lf 134154915823812) (lf 7969822198936891752496) (lf 134154915823812) (lf 134154915823812)) (lf 141304358887615) (lf 9150566932148176764958))) (node (node (node (lf 204817) (lf 981880383795314734) (lf 204817) (lf 204817)) (node (lf 12819308695) (lf 5903651735997144842254) (lf 12819308695) (lf 12819308695)) (lf 1859779) (lf 3490135)) (node (node (lf 14027202705) (lf 1026932872743518284) (lf 14027202705) (lf 14027202705)) (node (lf 1144019321196232862) (lf 8191183113528157863958) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 8389501005) (lf 1134993976576671774)) (node (node (lf 122608365609119) (lf 1022418280549646358) (lf 122608365609119) (lf 122608365609119)) (node (lf 44535388872717) (lf 1153025968949411872) (lf 44535388872717) (lf 44535388872717)) (lf 17114800375) (lf 1144039658738401380)) (node (node (lf 11879653543) (lf 124807858061382) (lf 11879653543) (lf 11879653543)) (node (lf 9076798002144061571270) (lf 1153040263674527792) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3416479) (lf 918829986595848236))) (node (node (node (lf 1812062219) (lf 963882476215304244) (lf 1812062219) (lf 1812062219)) (node (lf 1107989973884518550) (lf 1153011674090078222) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 131407143297191) (lf 3506533)) (node (node (lf 1269787) (lf 1117012562409291866) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 6789122479731647971354) (lf 1613893) (lf 1613893)) (lf 16040911023) (lf 95666572230702)) (node (node (lf 2214846481) (lf 1022431475360464928) (lf 2214846481) (lf 2214846481)) (node (lf 14027382927) (lf 8191327234213792120864) (lf 14027382927) (lf 14027382927)) (lf 136905775325369) (lf 981871586225520670)) (node (node (lf 12550758563) (lf 140753059471464) (lf 12550758563) (lf 12550758563)) (node (lf 104576584825608357357895706) (lf 8191327247407931654200) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3211535) (lf 963872580610506796))) (node (node (node (lf 112159850864778) (lf 125351842578484) (lf 112159850864778) (lf 112159850864778)) (node (lf 1126002723126591642) (lf 936826793993306126) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 136904835916005) (lf 3252619)) (node (node (lf 10805797005) (lf 1022405085738827788) (lf 10805797005) (lf 10805797005)) (node (lf 4899528773) (lf 7231862355198526914592) (lf 4899528773) (lf 4899528773)) (lf 679987) (lf 102263641997370)) (node (node (lf 88253503491431971867082756) (lf 1022435873809694758) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114912656949392) (lf 8191327236412815376420) (lf 114912656949392) (lf 114912656949392)) (lf 2056379) (lf 1116979577059967006)) (node (node (lf 105015240155303) (lf 7674566187574735667212) (lf 105015240155303) (lf 105015240155303)) (node (lf 6376054815) (lf 972891874896052304) (lf 6376054815) (lf 6376054815)) (lf 3195173) (lf 117655261069356))))) (node (node (node (node (node (lf 548869) (lf 119854284357676) (lf 548869) (lf 548869)) (node (lf 8781505959783715651750) (lf 7231862344203410636812) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 69825364418591) (lf 1044949469739319376) (lf 69825364418591) (lf 69825364418591)) (lf 3260711)) (node (node (lf 9961448981879765196806) (lf 1135033558256894004) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 3959857197) (lf 140747018567694) (lf 3959857197) (lf 3959857197)) (lf 9150634525732254580904) (lf 3473785)) (node (node (lf 18144022454295) (lf 1022421578413490188) (lf 18144022454295) (lf 18144022454295)) (node (lf 7047028805) (lf 6789149504627947126816) (lf 7047028805) (lf 7047028805)) (lf 2023651) (lf 1026932874287022156)) (node (node (lf 125355601207458) (lf 1022424879364341808) (lf 125355601207458) (lf 125355601207458)) (node (lf 1728707) (lf 8560081975002093977638) (lf 1728707) (lf 1728707)) (lf 140754468946164) (lf 8412553054010376405022))) (node (node (node (lf 303109) (lf 1144052852273938476) (lf 303109) (lf 303109)) (node (lf 11879645328) (lf 140746884349964) (lf 11879645328) (lf 11879645328)) (lf 6241853473) (lf 3293509)) (node (node (lf 5436088337) (lf 981886980865081402) (lf 5436088337) (lf 5436088337)) (node (lf 69823216607263) (lf 8560009908611962896406) (lf 69823216607263) (lf 69823216607263)) (lf 1859787) (lf 86870478651422)) (node (node (lf 52228882882575) (lf 1022424877082640398) (lf 52228882882575) (lf 52228882882575)) (node (lf 13758980291) (lf 7674674284960909033504) (lf 13758980291) (lf 13758980291)) (lf 16712114405) (lf 1035947770123173978)) (node (node (lf 2751782949) (lf 1044959920871243838) (lf 2751782949) (lf 2751782949)) (node (lf 52232641372183) (lf 7969849220534656024624) (lf 52232641372183) (lf 52232641372183)) (lf 9445881521099734106302) (lf 9150611968144450551838))) (node (node (node (lf 79791760605869320014184452) (lf 1135002771931398190) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12819259559) (lf 6051252710184853962766) (lf 12819259559) (lf 12819259559)) (lf 107598678076773038304280612) (lf 3473755)) (node (node (lf 10256777027746147745798) (lf 1117004865827897420) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4228259873) (lf 8560172038198548529174) (lf 4228259873) (lf 4228259873)) (lf 16980484301) (lf 126450682658821)) (node (node (lf 122606218076303) (lf 1022439171270885398) (lf 122606218076303) (lf 122606218076303)) (node (lf 100344827939107644646129676) (lf 8560172043696106668064) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 17114783959) (lf 136348502524016)) (node (node (lf 15637749925) (lf 124808529150032) (lf 15637749925) (lf 15637749925)) (node (lf 8120901719) (lf 1153043562209460272) (lf 8120901719) (lf 8120901719)) (lf 3211529) (lf 1144009971319816236))) (node (node (node (lf 10403045515) (lf 1135019264605519924) (lf 10403045515) (lf 10403045515)) (node (lf 16711622825) (lf 1153018271159943182) (lf 16711622825) (lf 16711622825)) (lf 9076870067985174806694) (lf 3391851)) (node (node (lf 10404369013426501148682) (lf 9371981942711529554020) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 13758931139) (lf 1153009475872096282) (lf 13758931139) (lf 13758931139)) (lf 13577312605488510992464) (lf 112159246352436)) (node (node (lf 10805829777) (lf 140752723378208) (lf 10805829777) (lf 10805829777)) (node (lf 14966907023) (lf 140748226527264) (lf 14966907023) (lf 14966907023)) (lf 9445854497302812360920) (lf 1134993975837818910)) (node (node (lf 3288702989) (lf 7674485122781442850828) (lf 3288702989) (lf 3288702989)) (node (lf 1126020317460381850) (lf 936853182272372798) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3211543) (lf 1116994970222805036)))) (node (node (node (node (lf 286731) (lf 125351842578476) (lf 286731) (lf 286731)) (node (lf 8781505959233624260750) (lf 7010555458514021908492) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 17114587351) (lf 140751984623704) (lf 17114587351) (lf 17114587351)) (lf 3457327)) (node (node (lf 11745222795) (lf 139646433361972) (lf 11745222795) (lf 11745222795)) (node (lf 1024045) (lf 7010456384819777716246) (lf 1024045) (lf 1024045)) (lf 893003) (lf 3375485)) (node (node (lf 18144022421519) (lf 1022435872064864268) (lf 18144022421519) (lf 18144022421519)) (node (lf 13490512069) (lf 6789194540624220913696) (lf 13490512069) (lf 13490512069)) (lf 1859795) (lf 1117004866834595916)) (node (node (lf 56628003282983) (lf 124806381666352) (lf 56628003282983) (lf 56628003282983)) (node (lf 14564352197) (lf 1153022670817132582) (lf 14564352197) (lf 14564352197)) (lf 14093884496544902529086) (lf 9298077834343338311710))) (node (node (node (lf 188423) (lf 1116988373152989230) (lf 188423) (lf 188423)) (node (lf 12550824099) (lf 6789077437138304417806) (lf 12550824099) (lf 12550824099)) (lf 1585318752055656480) (lf 3260743)) (node (node (lf 11879456911) (lf 9372062984415078187066) (lf 11879456911) (lf 11879456911)) (node (lf 105015911243935) (lf 6789194535126662774806) (lf 105015911243935) (lf 105015911243935)) (lf 1941613) (lf 918821194462494750)) (node (node (lf 105014166282395) (lf 124804099964942) (lf 105014166282395) (lf 105014166282395)) (node (lf 1794251) (lf 8560118000500578123808) (lf 1794251) (lf 1794251)) (lf 2007269) (lf 1144034161180262490)) (node (node (lf 3288670245) (lf 1022435875822960708) (lf 3288670245) (lf 3288670245)) (node (lf 122610110881991) (lf 1153030368069730352) (lf 122610110881991) (lf 122610110881991)) (lf 141304291885304) (lf 9150620975343705309214))) (node (node (node (lf 1384593) (lf 981886979388424244) (lf 1384593) (lf 1384593)) (node (lf 16577454231) (lf 7010483402019495477262) (lf 16577454231) (lf 16577454231)) (lf 9003056068993060733092) (lf 3375457)) (node (node (lf 117658348609670) (lf 8486529212276024311894) (lf 117658348609670) (lf 117658348609670)) (node (lf 3825606689) (lf 1153040261929697302) (lf 3825606689) (lf 3825606689)) (lf 8523751535) (lf 139647037456428)) (node (node (lf 122608365592727) (lf 1022407286104293408) (lf 122608365592727) (lf 122608365592727)) (node (lf 1062963875027697860) (lf 1153030366995988512) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 2023639) (lf 1144050653250650119)) (node (node (lf 8560118009301034123428) (lf 1022439175700070488) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16711885015) (lf 1153025970560024632) (lf 16711885015) (lf 16711885015)) (lf 3326217) (lf 119852807651372))) (node (node (node (lf 7453250302387237781643) (lf 117655261069364) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 94905178124557991190806554) (lf 8560117990604973473806) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 66528037642343) (lf 3375473)) (node (node (lf 12550627467) (lf 1117019159479058534) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 828747000005984282) (lf 1630279) (lf 1630279)) (lf 13577312604388730732592) (lf 9060614196)) (node (node (lf 11208532131) (lf 1022425978070679588) (lf 11208532131) (lf 11208532131)) (node (lf 1071978771065159822) (lf 6789194542823244169252) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 1024123) (lf 783713204097630238)) (node (node (lf 34637904994343) (lf 6789077436038792790028) (lf 34637904994343) (lf 34637904994343)) (node (lf 68725718605901) (lf 1153035866970128452) (lf 68725718605901) (lf 68725718605901)) (lf 3326231) (lf 981896874993221676)))) (node (node (node (node (lf 548899) (lf 126451354222636) (lf 548899) (lf 548899)) (node (lf 3288719377) (lf 7305739392490930634764) (lf 3288719377) (lf 3288719377)) (node (lf 1144036915530088606) (lf 140753058463836) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3506491)) (node (node (lf 1140973581) (lf 8043699252721969889338) (lf 1140973581) (lf 1140973581)) (node (lf 4228341791) (lf 6125039690877872898070) (lf 4228341791) (lf 4228341791)) (lf 109412288176133264657432618) (lf 3359103)) (node (node (lf 52229017165839) (lf 140752723214348) (lf 52229017165839) (lf 52229017165839)) (node (lf 14027399365) (lf 7674638256163890004000) (lf 14027399365) (lf 14027399365)) (lf 2007157) (lf 1026938371845161046)) (node (node (lf 10847144907794660253702) (lf 140754334122032) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1777861) (lf 1153043561538371622) (lf 1777861) (lf 1777861)) (lf 141304358953183) (lf 963857189192777758))) (node (node (node (lf 1237127) (lf 918829989012013102) (lf 1237127) (lf 1237127)) (node (lf 12416606375) (lf 675618015605342222) (lf 12416606375) (lf 12416606375)) (lf 843875) (lf 3490125)) (node (node (lf 14026940557) (lf 8486484170782192386124) (lf 14026940557) (lf 14026940557)) (node (lf 17114325167) (lf 7231952421693516349462) (lf 17114325167) (lf 17114325167)) (lf 7584194605) (lf 1035914784774340638)) (node (node (lf 122606352326807) (lf 1022401787874983958) (lf 122606352326807) (lf 122606352326807)) (node (lf 1679437) (lf 7969849211738563002400) (lf 1679437) (lf 1679437)) (lf 8121147479) (lf 1117018059967332359)) (node (node (lf 7046832169) (lf 140752723673156) (lf 7046832169) (lf 7046832169)) (node (lf 118211661586583) (lf 1153035865627951152) (lf 118211661586583) (lf 118211661586583)) (lf 3162371) (lf 9372062969021915398174))) (node (node (node (lf 1138699) (lf 1116994970222805044) (lf 1138699) (lf 1138699)) (node (lf 1107989974287270038) (lf 8191075022739054264334) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 108203214782563847118798918) (lf 3375461)) (node (node (lf 3825475609) (lf 1135024762163953750) (lf 3825475609) (lf 3825475609)) (node (lf 13356277955) (lf 1153043560464629782) (lf 13356277955) (lf 13356277955)) (lf 8523735087) (lf 981880385338818606)) (node (node (lf 8191210140077751713934) (lf 1022421579755667488) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1062963875027648652) (lf 8560226086891635212320) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 13872496543863466164280) (lf 837756396002181150)) (node (node (lf 11745452195) (lf 17181728860) (lf 11745452195) (lf 11745452195)) (node (lf 52233044189211) (lf 936849883737489464) (lf 52233044189211) (lf 52233044189211)) (lf 3260685) (lf 138546787024940))) (node (node (node (lf 9887797121270329483268) (lf 119854284357684) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1126004372998078634) (lf 1153025967741452302) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 62129454227529) (lf 3482023)) (node (node (lf 120409073868939) (lf 1022395190134030348) (lf 120409073868939) (lf 120409073868939)) (node (lf 15503777987) (lf 6125057710773940551712) (lf 15503777987) (lf 15503777987)) (lf 974931) (lf 963872583899070522)) (node (node (lf 1351717) (lf 140752723410980) (lf 1351717) (lf 1351717)) (node (lf 7583965261) (lf 828752497564123172) (lf 7583965261) (lf 7583965261)) (lf 2072827) (lf 1026907583170379806)) (node (node (lf 91277957943850287122169870) (lf 6789122472035066576908) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8523604059) (lf 140750776664134) (lf 8523604059) (lf 8523604059)) (lf 3277083) (lf 1144026463994478636)))) (node (node (node (node (lf 1597579) (lf 136347495825452) (lf 1597579) (lf 1597579)) (node (lf 97318457376912) (lf 1153029266142167052) (lf 97318457376912) (lf 97318457376912)) (lf 6376071249) (lf 3547567)) (node (node (lf 2214731789) (lf 963872582355566650) (lf 2214731789) (lf 2214731789)) (node (lf 8523341855) (lf 7231844335302459260950) (lf 8523341855) (lf 8523341855)) (lf 1941675) (lf 3473791)) (node (node (lf 34636696870927) (lf 1022407284896333838) (lf 34636696870927) (lf 34636696870927)) (node (lf 15638077641) (lf 8560081971703559094304) (lf 15638077641) (lf 15638077641)) (lf 8389566565) (lf 1135024762902249558)) (node (node (lf 15503515811) (lf 124806918537272) (lf 15503515811) (lf 15503515811)) (node (lf 1761367) (lf 828759094633889840) (lf 1761367) (lf 1761367)) (lf 141304358756543) (lf 9298140884738121613342))) (node (node (node (lf 335889) (lf 8486529190285791756334) (lf 335889) (lf 335889)) (node (lf 16577454265) (lf 7010456380421731205134) (lf 16577454265) (lf 16577454265)) (lf 1859747) (lf 3178841)) (node (node (lf 1812127763) (lf 9150611993433217990732) (lf 1812127763) (lf 1812127763)) (node (lf 516153) (lf 8560117995003019984918) (lf 516153) (lf 516153)) (lf 8389500973) (lf 95666571690028)) (node (node (lf 87421577519247) (lf 1022424877619511318) (lf 87421577519247) (lf 87421577519247)) (node (lf 51132727140365) (lf 7305793446681575456800) (lf 51132727140365) (lf 51132727140365)) (lf 16712130791) (lf 1117019160485757030)) (node (node (lf 12416524455) (lf 1022439174492110918) (lf 12416524455) (lf 12416524455)) (node (lf 9076798002144061571222) (lf 999895880608481328) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3514795) (lf 981880382318559276))) (node (node (node (lf 5033287691) (lf 981896874993221684) (lf 5033287691) (lf 5033287691)) (node (lf 1515577) (lf 1153012773601722382) (lf 1515577) (lf 1515577)) (lf 135805189808295) (lf 3359079)) (node (node (lf 50031738740763) (lf 1144034160576168026) (lf 50031738740763) (lf 50031738740763)) (node (lf 11953832472922519257092) (lf 7010483408616565243930) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 2089199) (lf 1116988373152940039)) (node (node (lf 2214846481) (lf 1022435873407041568) (lf 2214846481) (lf 2214846481)) (node (lf 16040845521) (lf 8560262115688654241824) (lf 16040845521) (lf 16040845521)) (lf 141303956185305) (lf 1026907583170314270)) (node (node (lf 12550758539) (lf 5903597691702104670220) (lf 12550758539) (lf 12550758539)) (node (lf 104576584825607806998102042) (lf 8560262128882793775160) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3244303) (lf 981886979388424236))) (node (node (node (lf 1171471) (lf 1117018059967332404) (lf 1171471) (lf 1171471)) (node (lf 9224227823600260169882) (lf 1153035863346249742) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 136904835915945) (lf 3375481)) (node (node (lf 1269901) (lf 1022407284762116108) (lf 1269901) (lf 1269901)) (node (lf 5436416071) (lf 7674584212968361459744) (lf 5436416071) (lf 5436416071)) (lf 111830139851395718072385586) (lf 1116994971229945914)) (node (node (lf 88255274378863047984037892) (lf 124805710577702) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728595) (lf 999889283538714660) (lf 1728595) (lf 1728595)) (lf 2072701) (lf 1144001175226843166)) (node (node (lf 97318524477583) (lf 720652912367501324) (lf 97318524477583) (lf 97318524477583)) (node (lf 8523603999) (lf 8191327260602071187536) (lf 8523603999) (lf 8523603999)) (lf 3260709) (lf 1117010363385823276))))) (node (node (node (node (node (lf 90119) (lf 1135026961187029036) (lf 90119) (lf 90119)) (node (lf 8781442908838841073806) (lf 7674584201973245181964) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14967070935) (lf 140751447752784) (lf 14967070935) (lf 14967070935)) (lf 3309863)) (node (node (lf 9961448981879698046982) (lf 1144040757645852724) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8389091373) (lf 1153043559927758862) (lf 8389091373) (lf 8389091373)) (lf 1117020816129196200) (lf 3506553)) (node (node (lf 18144022454287) (lf 1022424876948422668) (lf 18144022454287) (lf 18144022454287)) (node (lf 5973352521) (lf 7231871362397781671968) (lf 5973352521) (lf 5973352521)) (lf 2023635) (lf 1035940071326973957)) (node (node (lf 15302172834) (lf 1022425978875985968) (lf 15302172834) (lf 15302172834)) (node (lf 14698602707) (lf 1153018272770555942) (lf 14698602707) (lf 14698602707)) (lf 139105000128748) (lf 837756399626174494))) (node (node (node (lf 565253) (lf 837765192095268910) (lf 565253) (lf 565253)) (node (lf 3959857203) (lf 5682272792713718054926) (lf 3959857203) (lf 3959857203)) (lf 6241787937) (lf 3342661)) (node (node (lf 5436219409) (lf 9298185936127558189114) (lf 5436219409) (lf 5436219409)) (node (lf 12819325103) (lf 1153009475603660822) (lf 12819325103) (lf 12819325103)) (lf 1859755) (lf 783713205641134110)) (node (node (lf 86441664369572614550798358) (lf 1022425976594284558) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14698520779) (lf 7969822190140798730272) (lf 14698520779) (lf 14698520779)) (lf 2040053) (lf 119855828041818)) (node (node (lf 3288670247) (lf 140752723623998) (lf 3288670247) (lf 3288670247)) (node (lf 103367511432038939215151174) (lf 855780692398161968) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 9408965512754617893054) (lf 9298185920734395400222))) (node (node (node (lf 1187975) (lf 1144009971320356910) (lf 1187975) (lf 1187975)) (node (lf 12819259543) (lf 6125039686479826386958) (lf 12819259543) (lf 12819259543)) (lf 107598678076771388835266596) (lf 3490139)) (node (node (lf 10256777031044749778950) (lf 9372062994310682837068) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 466993) (lf 1153030366324899862) (lf 466993) (lf 466993)) (lf 138554371768524) (lf 126452897726508)) (node (node (lf 122608365592731) (lf 1044959918186889238) (lf 122608365592731) (lf 122608365592731)) (node (lf 114912724082829) (lf 7674737335355692335136) (lf 114912724082829) (lf 114912724082829)) (lf 2089207) (lf 138547525812336)) (node (node (lf 12416589993) (lf 1044959922079203408) (lf 12416589993) (lf 12416589993)) (node (lf 8120901705) (lf 1153049059767681072) (lf 8120901705) (lf 8120901705)) (lf 3227913) (lf 102258474123308))) (node (node (node (lf 13624270987) (lf 1144026463994478644) (lf 13624270987) (lf 13624270987)) (node (lf 16644513960) (lf 7231952417295469838350) (lf 16644513960) (lf 16644513960)) (lf 1908841) (lf 3457387)) (node (node (lf 10671579275) (lf 1117018059967430756) (lf 10671579275) (lf 10671579275)) (node (lf 15369543875) (lf 7010555466210603302938) (lf 15369543875) (lf 15369543875)) (lf 13577312605488510992432) (lf 117656804573236)) (node (node (lf 10805821584) (lf 1022408385884373028) (lf 10805821584) (lf 10805821584)) (node (lf 1071978771065159878) (lf 8560289137286418513952) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 9445854497302812360888) (lf 1144001175226777630)) (node (node (lf 3020201997) (lf 8190993956846249820172) (lf 3020201997) (lf 3020201997)) (node (lf 9224371956382669815962) (lf 972881979291402302) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227927) (lf 1135009369000722476)))) (node (node (node (node (lf 548875) (lf 1117018059967332396) (lf 548875) (lf 548875)) (node (lf 1450033) (lf 7674638245168773726220) (lf 1450033) (lf 1450033)) (node (lf 14967038111) (lf 1153043564893814872) (lf 14967038111) (lf 14967038111)) (lf 3277113)) (node (node (lf 11745353871) (lf 1135043453861691444) (lf 11745353871) (lf 11745353871)) (node (lf 8389042221) (lf 8191048005539336503318) (lf 8389042221) (lf 8389042221)) (lf 909387) (lf 3391869)) (node (node (lf 34636831121431) (lf 124803965747212) (lf 34636831121431) (lf 34636831121431)) (node (lf 14027399367) (lf 7010555469509138186272) (lf 14027399367) (lf 14027399367)) (lf 1859763) (lf 1135019265344110668)) (node (node (lf 10846892702916925472774) (lf 1022439173015715888) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1777875) (lf 1153040263003439142) (lf 1777875) (lf 1777875)) (lf 14093884496544902398014) (lf 8043744273325080887326))) (node (node (node (lf 319495) (lf 1144009971319865390) (lf 319495) (lf 319495)) (node (lf 3557187621) (lf 7010438366023221690382) (lf 3557187621) (lf 3557187621)) (lf 1585318752055590944) (lf 3293511)) (node (node (lf 14026940559) (lf 9372080998813587701818) (lf 14026940559) (lf 14026940559)) (node (lf 140200551866543) (lf 7674638250666331865110) (lf 140200551866543) (lf 140200551866543)) (lf 7584194661) (lf 963857190736281630)) (node (node (lf 122606352326811) (lf 1044959917650018318) (lf 122606352326811) (lf 122606352326811)) (node (lf 1663115) (lf 1153022670414479392) (lf 1663115) (lf 1663115)) (lf 2023543) (lf 1035953265466703877)) (node (node (lf 3825541157) (lf 124807723843652) (lf 3825541157) (lf 3825541157)) (node (lf 122610110881943) (lf 7969930285327948841008) (lf 122610110881943) (lf 122610110881943)) (lf 17249059068) (lf 9298194927933650157598))) (node (node (node (lf 1646737) (lf 1026922976333217844) (lf 1646737) (lf 1646737)) (node (lf 16577257623) (lf 7231844330904412749838) (lf 16577257623) (lf 16577257623)) (lf 9003074083391570215076) (lf 3408225)) (node (node (lf 2214797335) (lf 9150621006130030886998) (lf 2214797335) (lf 2214797335)) (node (lf 1441185969377509408) (lf 999881586957320214) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 7584210991) (lf 95666571739182)) (node (node (lf 122608365592719) (lf 1022408385615937568) (lf 122608365592719) (lf 122608365592719)) (node (lf 936861435992506508) (lf 7969930276531855818784) (lf 936861435992506508) (lf 936861435992506508)) (lf 2039929) (lf 1144052852877934716)) (node (node (lf 3154485291) (lf 1044959922616074328) (lf 3154485291) (lf 3154485291)) (node (lf 16711885001) (lf 7674728341350577111096) (lf 16711885001) (lf 16711885001)) (lf 3178765) (lf 125351036878892))) (node (node (node (lf 1155085) (lf 1117010363385823284) (lf 1155085) (lf 1155085)) (node (lf 105015911276715) (lf 1153022669206519822) (lf 105015911276715) (lf 105015911276715)) (lf 62129454243913) (lf 3408241)) (node (node (lf 14698111115) (lf 9372063008604333998182) (lf 14698111115) (lf 14698111115)) (node (lf 12027664485213765386246) (lf 1153035864151556122) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 974965) (lf 136348502523956)) (node (node (lf 11476967587) (lf 1022435873675477028) (lf 11476967587) (lf 11476967587)) (node (lf 1071978771065127054) (lf 8560081973902582349860) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 1040507) (lf 837756396002246686)) (node (node (lf 26941189316623) (lf 6051252709085342334988) (lf 26941189316623) (lf 26941189316623)) (node (lf 8389369933) (lf 140750642446404) (lf 8389369933) (lf 8389369933)) (lf 3162395) (lf 1026932871938015276)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117019159478976556) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7583703087) (lf 7674674273965792755724) (lf 7583703087) (lf 7583703087)) (node (lf 6376104025) (lf 1153049062854688862) (lf 6376104025) (lf 6376104025)) (lf 3522875)) (node (node (lf 2214731791) (lf 9298077849736501100602) (lf 2214731791) (lf 2214731791)) (node (lf 8523341883) (lf 6493974572352735019030) (lf 8523341883) (lf 8523341883)) (lf 1958125) (lf 3383707)) (node (node (lf 17044242358287) (lf 1022399588314824718) (lf 17044242358287) (lf 17044242358287)) (node (lf 14564270277) (lf 7969786161343779700768) (lf 14564270277) (lf 14564270277)) (lf 8389599349) (lf 1035945571099918422)) (node (node (lf 11745435815) (lf 1022421581366280248) (lf 11745435815) (lf 11745435815)) (node (lf 2007257) (lf 7231952435987167510576) (lf 2007257) (lf 2007257)) (lf 141304358953151) (lf 9371909846634584522782))) (node (node (node (lf 1368199) (lf 9298077843139431333934) (lf 1368199) (lf 1368199)) (node (lf 12416606359) (lf 8191029986742780477454) (lf 12416606359) (lf 12416606359)) (lf 1876195) (lf 3359063)) (node (node (lf 11879587985) (lf 9371927886321861476428) (lf 11879587985) (lf 11879587985)) (node (lf 17114325151) (lf 7674674279463350894614) (lf 17114325151) (lf 17114325151)) (lf 8389501029) (lf 86870479208478)) (node (node (lf 105014166282383) (lf 1022405086409916438) (lf 105014166282383) (lf 105014166282383)) (node (lf 44535388921869) (lf 855771896305139744) (lf 44535388921869) (lf 44535388921869)) (lf 8523800679) (lf 1117018060974129252)) (node (node (lf 7046897705) (lf 1022431477910601798) (lf 7046897705) (lf 7046897705)) (node (lf 122609976533143) (lf 972874282710007856) (lf 122609976533143) (lf 122609976533143)) (lf 3195139) (lf 95661001654316))) (node (node (node (lf 1006739467) (lf 1135009369000722484) (lf 1006739467) (lf 1006739467)) (node (lf 1107986675349635222) (lf 8560009904213916385294) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 108203214782563847118798886) (lf 3391845)) (node (node (lf 5972959257) (lf 9372081014206750490710) (lf 5972959257) (lf 5972959257)) (node (lf 14161600707) (lf 1153049058022850582) (lf 14161600707) (lf 14161600707)) (lf 17114718439) (lf 1026916381612605486)) (node (node (lf 1318945) (lf 1022424878290599968) (lf 1318945) (lf 1318945)) (node (lf 14966989003) (lf 1153035864554209312) (lf 14966989003) (lf 14966989003)) (lf 13872496543863466033208) (lf 918821190502809630)) (node (node (lf 12550791339) (lf 1044959923018727518) (lf 12550791339) (lf 12550791339)) (node (lf 104576584825608357357961290) (lf 8560226100085774745656) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3326221) (lf 139646432870444))) (node (node (node (lf 13758472331) (lf 1117012562409111604) (lf 13758472331) (lf 13758472331)) (node (lf 1126004372998078618) (lf 1153029266276384782) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 62129454227497) (lf 3359091)) (node (node (lf 981886983952621706) (lf 1022399588180606988) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 15503909063) (lf 6493992592248802672672) (lf 15503909063) (lf 15503909063)) (lf 974899) (lf 981886982408585274)) (node (node (lf 55528357404707) (lf 1022424878693253158) (lf 55528357404707) (lf 55528357404707)) (node (lf 7583965201) (lf 8560118002699601379364) (lf 7583965201) (lf 7583965201)) (lf 2089211) (lf 1035914782559338526)) (node (node (lf 91277957943850287122137102) (lf 7231844329804901122060) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6376087583) (lf 1153043563685855302) (lf 6376087583) (lf 6376087583)) (lf 3490079) (lf 981902372551442476)))) (node (node (node (node (lf 1597603) (lf 138546787516460) (lf 1597603) (lf 1597603)) (node (lf 11879694504) (lf 1153035863212032012) (lf 11879694504) (lf 11879694504)) (lf 6376071201) (lf 3178821)) (node (node (lf 3288473613) (lf 9150548933142830039098) (lf 3288473613) (lf 3288473613)) (node (lf 34638576082975) (lf 7674566193072293806102) (lf 34638576082975) (lf 34638576082975)) (lf 1958115) (lf 3506559)) (node (node (lf 52228882915343) (lf 1022408384407977998) (lf 52228882915343) (lf 52228882915343)) (node (lf 15638143177) (lf 1153018272367902752) (lf 15638143177) (lf 15638143177)) (lf 8389566517) (lf 1144031962157006934)) (node (node (lf 15503581351) (lf 140752723574840) (lf 15503581351) (lf 15503581351)) (node (lf 52232775721031) (lf 8191183127821809025072) (lf 52232775721031) (lf 52232775721031)) (lf 140204310257855) (lf 9371927861033094037534))) (node (node (node (lf 598033) (lf 9298185929530488422446) (lf 598033) (lf 598033)) (node (lf 12416508055) (lf 693632414114856974) (lf 12416508055) (lf 12416508055)) (lf 1876069) (lf 3211609)) (node (node (lf 1237015) (lf 9298185946023162839116) (lf 1237015) (lf 1237015)) (node (lf 516129) (lf 7674701301061115166742) (lf 516129) (lf 516129)) (lf 7315497005) (lf 9060122668)) (node (node (lf 105014032031895) (lf 1022425977131155478) (lf 105014032031895) (lf 105014032031895)) (node (lf 51132458639373) (lf 7674728328156437577760) (lf 51132458639373) (lf 51132458639373)) (lf 16712130775) (lf 1135033558256893957)) (node (node (lf 15637749927) (lf 1044959921408114758) (lf 15637749927) (lf 15637749927)) (node (lf 9076770979996205891734) (lf 1044931877553274928) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3547567) (lf 1026916379263352876))) (node (node (node (lf 9597722763) (lf 1026932871938015284) (lf 9597722763) (lf 9597722763)) (node (lf 3825639449) (lf 7010555459613533536270) (lf 3825639449) (lf 3825639449)) (lf 9076870068535266394310) (lf 3424615)) (node (node (lf 10404224882845061103626) (lf 9372063002007264231514) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 97926681079912863791333380) (lf 7674566195271317061658) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 17114718383) (lf 1116988374160179246)) (node (node (lf 270367) (lf 124805307924512) (lf 270367) (lf 270367)) (node (lf 14966988943) (lf 1153040262600785952) (lf 14966988943) (lf 14966988943)) (lf 141303956185273) (lf 1035914782559272990)) (node (node (lf 837765199679471754) (lf 6493893502061884063756) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1126021967331868874) (lf 1044936275599786040) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3260687) (lf 1026922976333217836))) (node (node (node (lf 81604190059559036492267526) (lf 1135032458745249844) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 483381) (lf 1153040261392826382) (lf 483381) (lf 483381)) (lf 1117020816129425608) (lf 3408249)) (node (node (lf 1319053) (lf 1022408384273760268) (lf 1319053) (lf 1319053)) (node (lf 5973286983) (lf 738678305993293856) (lf 5973286983) (lf 5973286983)) (lf 2007267) (lf 1135009369739460666)) (node (node (lf 88255274414891845003001860) (lf 1044959919260631078) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6107619411) (lf 1044925280483508260) (lf 6107619411) (lf 6107619411)) (lf 14020088513050675347548) (lf 7527109338470707314718)) (node (node (lf 105015240155279) (lf 8191075021639542636556) (lf 105015240155279) (lf 105015240155279)) (node (lf 69825364451415) (lf 8560262142076933308496) (lf 69825364451415) (lf 69825364451415)) (lf 3309861) (lf 1135024762163740716))))))
set_option maxRecDepth 524288 in
private def p18721 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x112444885010af632fc2ce85990956143c13a468d8a02112420488908ccb075c2bd82291841194629b84d10b1516ee252850d07c91126224882d03ae15ec2dd8c3c8c8711a427345bb889232da2c8c1c704cd11262248c9709aa15bc2bd8591111e190c2dd8665199d190e14d84d50ade088434645918ca2112406d829b09aa08842b786430b21194632886959902223a328c651053613542b78221199a19942dd868d8d321642328c57b0ca2308c4474651996211262bd8449111e308c2bd849d185d11262248ccb0ca112f6191834c8893332c43b829b09aa15bc11085910d2a1704336868d19a2223c64788630fa615bc65a84bd0afe145428e8323089221f2668c221053613542b785910d3216ec3328ccb10ee15ec667cc23199b12b426284c110c61f4c43e8321039e10cc24a4ccb8dde0cc62bd8c1b04f6307c11683309993162461bc57b186d112626182e908920d34233837309ca222230dc57b0c3517be34485ee8b9317240224c1b8af612a40ed81dd18351846325861098a313346284cc78a1209d2662c4cd0b15199e333849499770e0c1ef4cb98a8a168a194c57b0a2208b419483e68d1f16ec3474c8f8ae20c8425d8c8e996b15ec253850f04f5327e0eb84aa993b0ba41a64c518ae2190c62886410b161704277868d0afd31ee34b864098a315c41ed83d9091e32722c3c56f0b21140663d857b18a221dc07883e107c6140424d858698a331ec64f82210ae232d44318321197e32ec65c83db01b6314265ccc9f080632e43bd4cc382be10ba660c2f7183132fe2bd8cbd8a56161265dccb510c60c842b88c7b193e100c3bd82210af632e41ed80db0a56161c24e84c104f61f4c116818716fa07845de85b1055e087a65cc2210c821704326815f085e0dd44444cb7854e20b265ac57b0c3631ea64fcc7b0af6327c078887707d2186c4314c9f98f615ec64f827b0a0614442c383e1098a21dc659c3e910c5327e24e8c2298a315ec6284c7b8af6223c64f8cb118f5327e2d98221182531ee1f58c7b07c621da328c3eb10ed190e2b686950d3217042dd868d0c86327a2dec5bd0ca132c61f58c96993f0f6c1ec848d09e215fa63dc3eb07de21dc193886298ef0aa4639c57b193d141e2bd822918f5100e07484018af608a41548276870b0e140104221880207740ed84a907e215ec377822110ee03c41c5422184420fd444842218802128c2bd82ab07e2120210fc221009a087a200c50708020cb443b4401996a32c4437840311220fc42bd84008a0f32d4658886f080622441f8857b0a0e21dc200c4010ef60ac42d3850918e5141e1f8857b196632d4201889107e215ec2838c76996b100c26e8890996703c41f34cb1880622442a283f10af6137463bc2ab0b4d30b62a680cb04b5100e616857b045209f463b877b0806325e078887698ef15ec63b8c2d992e30b2195c32f0656008264bc0e907fa1dea2c6c56f0a6e13442c64c2d8af6325c1f88403080a21dc616886e995f10e426c82f70a921192656c2b50b4932ae21c843d034132a6615858a8cc7170433184948c8f16f43234ca78af6161a652c6910c850cc6199832986620082192c329064a008262bcc570c85328e10c84e6994311a422b465f8cbe1a6a64fc22904f9327627a858a993710ec21e80208c6719d43194c998d1e1a443374c9785521dea64acc250cd9324e1c083be992308643e94c8f8d3216ec32186950b821a341f6857f09e20f5a646c4cd191715bc2c64c89843213a2643c2290af60aa40eb8c72990b10dc29484c10895320e2a680cb04a931be637869499030a343e9465f8d06197a63fc1cf042607ca614cc29092931f6059822298f70aa413a458b8ade162a63cc52b0b0131de1148c7298eb074c10b81f298e703a413e4c718c8231be34b868c8c1b19d43064c69808a183c2e4c66b0b9103960dc8c6881c7039400580e298db15340664c198a963062635cc6b161a06dc58e4c6b836606d45964c6982da060a5a3cc69168a0c0c5aa4b3d967a0bf417d8b3e967b2d1c1818b3c969731ac5a582fb168931ae1808305167931a61848305167d319e01b81bd00a52dae5b584e316ad319621c85770a86144a631c31d0abe121a2fdc68b0bf5318605980b5162918a634486288b0715d426085290b05317e18e805298bb13841b84c5b988610aa62cc6970c99315e2dd869887170e2c1f344478866148425c844698ab15d42c34c53886e1122628c27704f2140c24e8586989f179c33d85dc989b15342894c498aea03ac2058c4898970e0c2bc832707c9312619683e2988f15d426283270b0e14041f2461b898a308a2dfc5bf0c35311606e826c988730943264c1d8af23072440c5791101310621b82e9089d30fe2bd8c3d845209d261dc6990c271a443094c1d870e0cb460e4881870e0cb41f24815902a2202223c179088d20561448814986b15d461a4c398aea153c61bc52b186b16c42c24c338ade190432185c10b761a3434c857f0916162a27dc0dd03a613ec1ec4c318aea14ac26285b10b0113ee27d826c985f08a413d4c2d865a0e1c1f34c2b892a1a64614c6910cc9309e1e285350aaf146c1308556984b1a5c34a4c238a56161a610c2a704e9307e1f2851104f5307620383de98370f941c5c38b0041306621c84db033e1192240c5470b4d11fe23f80510901) (ReplayFast.packedGroup 6 0x122c64544fd89fa19f269cc0bd018134de02d80809a6b179c0604d338a961192698c16b032534be4dc897b08a6273a32fcb19176e10a45d844558a6e163432f84548d030c343404d2d8c421a6a10ec1ff015a08723ffc2810ffd34ae146828305161f1a694c5871887310c2174c4d8af608a46264d2789b206742324a4d822e2932692c22904a9346e0d885c88c9308a415586491a35348e11482ab04ed18f631e83ca9a4314c42c74d09855e342268fc5870b1e122c277856c9a3b137468dc54705561692324c4a304f9185e114851284db192432386170d3e09b268cc4d90a920bdc22f4d1782f214842224d15854a163a136c2a30b0e163c24884f704d9344e15284d50b0d19ae2a384df0cd5344611581a09a1f0c842804ce199c209ea1b3c4d906cd343629e846498e707746394d0b88ce1182684c4df03ae19ea683c04f02cd1a1e2de8686866303c4198448d8a62145c24644b7896e14742b64d0583b6340e0ee838486cf0bdc1b34c33864e32aa246cc3307ae1234247856d18de162a680c64f0c9a1a3c612856d0916162a67fc64707b133f61c1839a99f705c40c04cf9815e082267bc31f07a133d626b854306220c7c22f4cf389ae150c232845f037e1222678c381073502260ec808904110b7e31585f105bd33be31182e299db32941eb4ceb85ba1864022464b8c9619f25a6cb5f169a0e8c5534cd189823342674c0650121339e29383cf0ad133960e5848299c71464235855499b3120c2b245b78b6e176a668c52918a532762618c9c8b47137c29d85a2999f0fa419085c0988b0fa46224cbf87de32f625d856c8d2f130c34b4c7198e215b2656c4dd19713286262889098ff0eb41e84c59898a1602622c32107ad10b60af842c983f07040c44b8f8392120a34bc52d05d2314a348c3c50aa51a360e9826c8d1714ec344c4dd0b450da625083688d072e3c2298bf08d030b5417c44fb8046333a14fc29f09f515e66638c58871715e41c5467b8aee1a3233bc57b183d19d62b98c4489a715bc26946738af23362335c5771959115621a845483f700dc0fd4669838e32fa333c56f19a117062b885c08cbb133c63f465781660892221c433088505f6012817c82ff00940bf417b804a05ea16fc02705bd0b7601382dc85c3009c1704071804601c2039c02300e501d60118074818b00b406240c3805a030a064c02d0191031e01680c6818300b4060407f805601fa041c02b010502060158080810f00ac0434085805602120c8c02f0321064e0178192831f00bc0c742e3804e0b8a0cac02f03290bc601882f085e700c417942ef80620bba2c7c56f0b1d115e21a84568ca71a4432b44fd8d2e13f2325c6970cb918de34b8636802f19ac00b46058cd618122fec66b0bf9175633585d48bbf19ac2ef462d8cd618b2311c67b0c45180e33d86028bcf19ec2f3463b8ca618ea31ac6530c6917de32985f68c6319d433346278cea19ca310c6830d01186630c86268c0f186431846018c96181a2ffc64b0bfd16de34585b68be31a2c31045cd8d1617c22dac6890b69172e344860089fb19dc27e44958cd21252022c5cd008917162e580448b87171402245b98b86011200bc5b9002d16de2db80168aff132c21a8ca084db15cc136456d8ada15fa2c9c56f0b250f6e2b883da87bb15c41ee43d78ae20f5a1ecc57107b111162198444997315dc65c4c6d806a31b265dc575197931860588c6098c7072c63141a1806e068217cc03905f116962bb85a48b4715dc2d145a78aee169a240c57709010f8e2bc83e287c315e41f0427d8af609f21f3c57907cd0f7e2bc83de87cb15e41f24cab8af232ea2c2c5750b090b6621d82d888cb10e423240cd806a0332048c0330121112e21b844a889b10dc22644638872118a230c43908c1117e21c845e84eb15ec13a42778af609da13dc57b04f5113e21b844e8b0315d42c045bb8af216ea504c0371955207e0f281e1141116d62da801680cf019c25547c3903e085c10c87c2903f2114108881e85af0be421d82d70a25338625381dd03b6144c1c4c3890041337e25384a500da326a66ec033006e081a616c229055230b2269c4d30a6e164a468c5370a72234266dc53f0a4e0f342b44cd98a4e0e0c2894cd78a82331c129826500a53356024801b03092b865708aa1022e294a669c6510cab309432a46098cea1822668c37f07fe0f62665c3ff0b150c1e1838cca8c171a5c305497f834a25fa665cccb0089333e0228ccb00e9190632086970c9a10aa666c3cd0775196633a865888ab134422a45c78cf6171c02241fb83f6068231ec63d0bc71a242f14ccb8ba21712663c035006e096a33cc5210d0619e427e45d98d1217622e8c68b0ba132fe05b80528d830a3414186c0996f1c840294cb5808a05f42fd85c499631cec0294c97815e014a63cc0bf024d0ea606880d90751308e2ba8c2298b3033412d4c3d85ae0b541cd4c2f8aee150c26b85a4984310bc62c8640912315d463c4695816e059a346ccc70b4918e634186388c3b02ec02946178c3a185a330c6750cc117061bf83f307ad14062b980dd07ee0f6a110c22110aa0a043e9444981760dec13cc0510449088624e849b0d2a1a3443b85710892224428082210af63084262886311120c841ba83e9197e167413c80db01d20f6c3bd864102be1704326842e9843)) (q (ReplayFast.packedGroup 6 0x1a60358069095537e60768c9a9bef36f405e8d4e9beb17642f1808100160302105c04f07a1080e10584a3040507d626781f4877313041dc4df3892e169a6f8c3e5025e0f7a6f7c12d02760f8a1dbc3b7019917ae13185eb018137b603182f89bd70cf46f4c0571bd131062618c40832b07c40ca4de9812a01ca062c5e90189379e0b5818e9bcb009c18185c89bc70c440294d75867a35d26eec11d0101065622981948baf0cec2eb8ddc85df17a431682ee9bc30b4c1774ddf8272059a6eec0a1067601ca6edc545081a36d26ecc1cb00a5375e1c183e48c2302ac0b345eb8c2217aa6a6c095067e35326eac0951a99374e02b8095010137460818166849b091c1268512847b05240664233847a08cc2894dc78ba217c46e34dcf87060f826e6c1cb04cd372e18d83d09b930e3c1cb8d569b8f0cfc16e800f00e5371600c8052828305046d740138026002c19f85d700e5370e19f80729b8300c41698cea80c71364230406180c2018c2554dbf83e201fa0dcc1b91b2536f608b8d3699d30b4c22982f08287050c6744dbb87020f026dcc0bb044936de18d837a8c570bec16982ef05ba17c43154db589ba169a656c40d195936ce1d180c29b63007c17a81a09b5f0ebc0664d1b804a034c016830b1a350ece1d980cc9a0f341c1e84dad834a05ac0bf4dab8396070c22540058c5a172400282ee98bf02ec62f4da980b601fa6d3c2c90596260a4cbc2c9057e265a4ebc9cf083e275a6d2c0651935351e04b8d469b4700d401b8d4a9b43025c494497f8a0a143c09b813104b525ce3138644918711a4461496792ce25fc4b94d9f8152017c0484d9d80b201c26cdc437087a35226ccc1390419259e0d881ab12cd365e04e80a51215251618889449b2b01341334d7380a2099a6aec4e3131935562578d72830b10dc21e818499cf11044ab4cdb819e030a544c031005a24fa4cec953084a26724cfc5050a1a0efc1ac83bc8aa3276c4e88551133d29d6282850f087210f40d082b504a927362ce85b0938726f4499c95f126625724dec9bd0852109c4e549bd938a10944e143d987e60dfc1ec445b886e10e46728b8f08b5251621c843b075a0be2499c42312b51d36022861905c51cd618a80b506920dea36ec4370872012c02484828c7b04c412a4565811a326a2adc30f06e111762e585b8830b070c0c2445b92ca267c166899288b326f44e683a312890ee62948c54876b03bc010439989ba104c2404391899a14c464542d784ce153c31e80c4849300b41248a38849f125c24e8208849300c40178a7914ba093c22c845b08ba0b5c12485650ab6159a124c931126600bc52e803114f2093c22e82d708b20e441cc8a7f049206646ae8d9308990e660178a5d047e29bc127824b14ea30bc1dc4391805e297411f8a6f126224cc0188a79049e117416b845901ca0e6453f86dd072235521ccc02f14ba24c4499803114f2093c22e82d704920e3c28942d7806229e40178a5d049e1164544852d047e0394537874d14b5093e0178a5d006229e401a89331262093c124823f14de0b5c1d883b519b629fc29680e50e6a296c1cc8a8885af29bc0178a5d006229e416b85270a5a039452d873515121d361cc839714fd1cd60df873485af00c453c868114de00bc52e893305ae0144188831319ce29fc6c986dd951229dc52d844d0db91cd61898484873314b429386dd073229da36ec55108821cd21dcc02f14ba00c453c8459033e2a242a8874d05361b721dac3b50772144a6c9c16d030136460c280e5038a118213ac22d03b609d26c2c44f038a314a62cc5191b09055601a803302a90ca62888328871712a40ed81dd07150f9e0e18188832306c40c843338b523162194c3e706660ca2665c5391995185e2a086168aa711cc2a94d8f85b6110a30bc57b0c2d36366128650988314b46204d8b88d2132c6514d898cfe154a216c3f7085919c62aa86210ce1328e25a8ca28cb718d432d4d87838a06226bdc37509c935ce266853108e635ec6454d038a2235cc681827a8ca7194c3374d8588e6110a33fc6530cfd360e05c81669b0311a42214d7f992a162a6bec0f1189535ee64a84e49af30adc0664d7786f602bc1b84d75822e3532303c1f1031d156e2b1855b047e11822f0c6070bc10d566b285b8869f0d5424d834e9ae708b40ed827a9ae317fc3124d6f800e01ca6b2c5e30b9603040c7810303d602422f6c31f1ac90dbe30385ec86d30da41b7446f89ae169a0c8c02f004a05ac23781910b9617e42dc847502f9175e16e86190bad304605d837a8d071a0c6084d6d9abe0dea008c0c10022063a6b5c66b043d35a658f841b1781359e10c807097b30b1c5ec4cb58a8e1a22237c02508de11a465a4d658ac6121a6b1cbb508322f026b0c54b09b6067c2304d5f868e0d2c2554259835e009401680d10b91094612c850904a135761c683930a2534f60548d3c9ab705c40c24d59809a120a6abc243046e144a6aac2490a25353602b8d4c9aa717442ed4d5180ae020a6a7cd350bb935360408d4d0bb517ce05e80e10186179c2f94d4d8ba201ca6a5c50f0a0a095a6a4c1c10309351e08680cf1a6e02f42ee85e7018535162e480450bd2181c062801305dd350e42b82810fa935061448d3f84fe1f9a69ec05f00f512361ff848c9a77146429885550d0a19f432c8c250886) (ReplayFast.packedGroup 6 0x32943478c4509e20fb2294c047007200cc02586f307de14a41bd836a8c8336343f045298992162c73d86fa880f011c01c80330096190437b8407065a14a41bd836b092e308a320c6fb07e20f0c37e86f50a521bcc1ba83e90c82333a294c04b07a21bd429486f90df612bc01c803700660c8c65085590b5215743808463099a39b43f0869d08d2189c70784e50da20dcc6fe46fd8df614a437c83f1078610343808e810df914a640e8529098216042ae8c85003601240c0481d80960f442068e5a8dfb0f3437e41dd89ae150c23241db8196103c1548c7703b6077461683891c8d1ed601a803907811a362938c4c85470a8c68a8c3b0d191ece1cf83a315a91e6e01c8de28e8b1d143cd83fd11bd1d161fa83f70f690a3e40e8c87115212e446d874518360a3a25cc81d097222a414288888973380c47988f10f660ee447384b90cca210c26a81cf0a5623c41dc88e70866380c47983f50ae2390446283211856234a701c8f1190e22a465ecc23093a380a643c281103923c640e828f91120a3c47843ed87da32f2476c4dd06e11ece3d9829b10851ece14e8c870f65234e2c3858f0b1a135429c88ed108633044694e8b865a102465545938a6e164a318c4330c61332e03b8352892b10e421b848483a310cc2b981d109290ffe26085b283b708b40ed827c87bb309463d837f07fe0f746654def864e37ba3a8c2190ea13a261ba84b31c513a1e59b8b650b3a2d82348c5350d213a16254834c9d072eac2208b709d0314c462b8d2d0aa5349e17b83671a4e0caa2fec5fd0c1d39fe23487ac9cfb13342c341f5842607d264ccc991979397e2348e5e974b2cd434a8ba49cf70dd462d4e7986220be273bc32d08120f7a428c3831ced1f8642882890fc139de19683e49caf395c6554c7189760fa427a84ef18e2311273ac06901ed326664c8e289ce7019407b4e71899a33b2737c4130d1539b61fc8539198939ae2a0856a9aef0c546bb4e6986220c6c1b444118a8a104415b8db49ccf0e041e683bc9ccb14ec2d340118bce180c0084e6380ae01fa721c5230b0137761e6839a979b0b145e64c1b983619da00bc0170bea037a230cc850372118268bc4371c85338e02d8ddc81e7129c079467781e209ec2818e630ced0d56017835485af034c16b434386420fa41a1467f897211ac68b867f19c532e624b8cb888bf150c22f4c5d811e3172731c49b18a93986327842a9cbf132c2724e5d85b6119c6684e5b8b62160a27ec43309fa154a723c5491c8d39662958c349caf126c61142d585aa0baa6ccc13b1b3113e627c8c449cab0dd425984e89aab1334272462187d60fbc3f6439187221a6c3108d550846154a729c4a106a5394625c887a8aa714642a94e4f878a10aa1eec48f07b9393625482069c970fd46224e49873a17ca723c2f70781391603b80e7020115b6258856c866f12cc109833703d10f8e01a803302a103ae07583e29b1311cc6c48c5898af14c466246678cce315c665449589721252721c43908fe276a70ec54b1c3939062628c549c7f12a41044e3d89ba16920cdc19b04a538363328275034118c625786308aab06042aa8e0c9c7705c428943e3865a102c1f14c8b8536322a71cc4b51911322e26a8c8a988f03c46234c9f8aee137c64f468988121a2260dc0f1183538de5398ac1021a2cda5d7c427175d38d60a8859d02a538ce15c8e31882636d2717c7a308d61eaa22fc4d708bd383e10b8e0e9c5b0dcc1b44e2b87321de2712c54509be3892714c2171c5138962088e249c53133c2744e2789be389615c85a69c4718cc1a04e2180de0402079c50504520aa463b80f31c3f331c64d4e1d89b2117a70dc81308d2206a0fbc02f005607da70cc603032531a6634826288cb00dc01c84648c0b063c30285e89c2f1d84108876c90772014108883a83ab07640ea8020891335842448c189c2b285c19c8a129a17133c30686270cba342c65141f38c1a189c0f984e71a17062c6854e1389ae150c2304b2b88de11fa55dc4df056a120219bc33709d11e263c482810ec929ae527812515390e2e1c58b2b15320494525438b94d62aec08a8a2c86530e2c194827a9c1f133c2734c838a7a1182423c8471c1e2082616c229190630b40de81a08ca712bc2348d8b0ca6345a423c2190422211a708c46d11c9383e10b87c49c1b121c225464b8336080a2aacd8500a20c640c0844a88af14cc265846d08ae192c2aa4d85889e36140c042ad83ae0ab413e4ced99960dfc1ff8ced0d31198e331866c8913072c18984888c87085c3214d6d845209ea338c67109cd338605a8d6c800b00b4002457b8af633826e0c2fb1b8117ae06885ea853f15cc14f4dfb861637ea6fbc1171bed06560d581949bbb026c6ee4d75813635d26e3c09d1b8d17b60e585ec9c17026c69b4ce9860a33a26d9c0d31b65338e2998ce29a8b02cc6a24c59895e3162693c54b1a4d354604a8d5083f706ec0fd4e09838e195a124c02b04910e6615b839888df150c2374e07898a308a702c4e1011e0832535c10d022229aa701c2ab187d05960b280529c03071c0294d4583820892062c52d089900166a28005000603126ffc02d01a6171a0bec1ab088205ac0be420183b208040334dfd89c20daa6fdc1b701b2171a004c0270c46171c00482dc99e733cc23f4c5f820e36a2035c1c918bd))) (q (q (ReplayFast.packedGroup 6 0xc5415082eb11f60cd40118057012a01cc2e985cf0bb2020c0f5819511e2253c0f78b8f12a106564b18195072a25720cac3010c0600ac6fd8953030a25340d88dff126e08ec11f8955032a253a22dc9cb0746250a22cc4a505da127c03e837306d50d262528437093210ec1a882eb009615a2150c43708760c541a4404f8542013a203c9c913b210744e8439f88b2101c1cf83a1127d101e4dc83a512810ebe2ae847e84f7354c03840e781ce26620ffc5050a1a00d401c83be81cf09ec1ce8807087225141d789a9151224f40738033006e24944bb81ff12ae033c4b5809708b626cc180845303561a8c35a85b9080e178c4a580bd0185116e0738049009610dc21c84850aba26d20ffc0e7006e25dc024804b04f6201c4d78945135212942868499087213fc07c83e518aa26841e68453092a26ca073c807135e126427f80b71936116c073895701fe15a44838c5506be07fc46d86210fe5039e64d805504f6201c1d7893d016e26bc1ce80cf12d6039c4a580bd0be6030c2f285d10aca241c04e83e900e5159613d8807075e24f41ce896b016e326c073894b00be351c49240e7935e126427f80fd01ce315448381ff0eca0fac3ad427b900e1414287827b019a159412d85ed016e31dc20a45ed900e26644a289a90aca25dc13d80cd1a9610e42f689b308a624f401980470d6a2494086816712ad268639283eb0e81159613d8807006e02dc2b289998a1a13fc1cd4565928a00dc0668505093e129420a8999037a08e450485a50ac2372c2b2836a9333141428784ff04aa29d42ce8051037e159c1e8427b880e09ec4a54407900e141428780e7028e387a13dc8070a1a129c28784ff01b6266407f8139027609ec4d0826b0736101c66f499992ae26bc2138425059226ac4d689b5133215846e5496b820a04344a58c851249201e24c84ff18aa129424c8c8706a6241c4d889af1962252c1ea850d07be10dc21e818712d6079c3108806990f26c44d780ff190d32c64d789b101f2321e20d8956990b00cc6d249858ba236720ffc1e703ca26120fec1bb03fa28220a1c1ff028531de2ce89b4930b25ac6cd89848bfb00bc0d585c282f7098c2fe817a987700d42b481310d2930b62528499069a34f20c7c1a9031d30ae0738c9a9803025c051892095ab11ac234828e934f269c0828107122d269e49b8117123524664c08919134d270e4e18958939f0c0417f89ce9387253c22989629383276c4c084531381269619f84fa9293071c6dc493593b626d422089748f53129c28787a8924704dc0b3491983da264a46dc907067a26aa469c4370872072c18c8484915f24d448c810d129122a60dd8a089113209414088ae908f06bc0d98968903b246c164892286930d2417547b1887210ec1d882f88f5337e413d46f58a0a143c21c843d04aa07ec6a5466999ce25322b4c0ff01f2337a22dc4a50932332a05bc43d08761ec2027c45b016e16c42af8561103a127c253843d08761ea4023804f1152211c10f80ad0566083411f815101ce0082027c047009e19a405c86f50ad22222454c9c301761bd456a88d2908f20744d286f48f53207422d80b70b62157c13282250f5210dc21c843d087622a46588dc511b6008442384690e851ea60b387a90432234e469876702be258a3d4c9910f5225424d2c84715aa234a423c99112c6211c16282b313492b5610c8951122b10944c648a9903a02dc22d85b10ac2157c45486f5939e1bd44c548db886e10e465881650de21b3432987429153116c05b85b10abe158440e850d09fe15a44448315073522264e389890deb08644694569884635744e940b788b610dc21c80b708fe33942b1831d13a2272421189d4816f116c40e89db1152099446982191326382411280ad122a02ec05b8931139225941ba815f1ba9116e282850f086e10e427f88db08fe23b444485690dea0c7c12982570e02116a479c9751326078c48a48f1837e2822477c49909fe3152476c437087223ae0278d5891cf105c4ae48df899635ea46dc81d0a0a13fc44485671a2e22a621c88a88f630ed42dd47a9886e10e43d4846902be1ec23d4c15f0f51234e21b84391c3518f605585050a1e059c09b863c918b127c252836a915322a4239846911dd22a621b84391c2223aa444c49909fe31542d748439b4e254c1638950903b223414488208e0304cc0b346fd92e211044d746f58a0a10dc21c84ff08fe06fc2b4831f09051b0618d8c968d1b085c5d4464196ca30342148c068a530e04346448d870214ac62642ad884e109460041db855215341148cc701d20ab40ed446386fe12321c3c407007200cc1c3870107db19041f64387870e101c1f6c047007200cc025837b06d10e1e02583ed07a21bd41c386ff080e00e401b8033194215642ae86fb0d2e118c2668e6d0df21f8434e8469095e189c71684e487db101c01c803507021b021c3c407007200d41f686f70a520e1c360c54d078114a61f686f70d821c0420383c30dea14e41fc8c33065a14a2360c407007200cc278c32d11d90fb6203803900660fb437984f107ea1c04320c4dd06460dc2278c3ed0de60fac203803900660f0c1b4832306e60dc421584dd09b21934320870087db101c01c803306d2101c1e1837307da0fcc1fa86f50e0215141c087b487db0fac1f68e60880f101c36086fe87db) (ReplayFast.packedGroup 6 0x10416988f70126321447c80bd1ba20bba01ec03f0082027404b8253007a365c47a819503fa244c47f835b12120b4c229804311ee321447c80bd020a013c179836f19b5013e1ad8909074a0d7c4884043813a00f404b88f500663694021803d013a094c04b88f503fa23fc6cb819512260d6c4848453008210dc21c8d9b11fa1104027814902b61e82027c8f90a0a127c253850f086e10e4482827d02121f843d0814b0116169c027883c807b00f410e804105b630b201ec041012e08f4203892705a6094c0ca892f087a10dc6a4891d088200fc049803d006a057418d805305c206ec30f891f0c5233a20aec097047a188201ec097124e01041298195125e11040ab85050a1a10dc21c843d122e00f4025831b12560efc1d188cd08a6057448f879103f630ac0a8403d812e094c0ca892f012e0104129803d01260ebc48f8ce908a618bc3008d30875f00dc1d742ef807600fc177440784a6024c187803900820b6c28684ff075e1ec41cd43af9c021bd20cac31d03290bbe17780c2854318140604253900e300411ec03300be326a073c9d5086e10e41d7404181ce0e54020419185fa17220a1c1a3086e10f40c18966816f02b40a14089893e129c21c843d037a06846338239017633e2041c8fd030a240a021c0351935010604180e700820a844de40418082039c18c8083032a010c48a898a8087020c02080e70632126421b843b05d612941a880b70112010a05bc319086e10e4672408982ae0b344ce404380860b344cd40438872318c4e840418106039c282850d0a1e15a418a82a10c7a00d402180410126028c04e805311ea24041ad81fd038e0644129404181ce15a415083150c7a010c21d843d006a008402a843705d60cd404180890082035c2b2892b121a061411f835b00e625bc4bd8d2f0ba605ac70c40898ad218f402180830112206421d843d01ce00d40108055086e0c5417583350a1a0a84041850519be02bc1ad80530dba068c11e80b7019908f621b814b080e039422c823d006226e421289ba880f14142878253030a11642f6823d8b861744039890d083e2442044c03501ce0a8404181570a0a143411d808919be0d6c0c8c23d016f0d7c1dd4089990a2072021c0e70ad20c5427f843b087a18f401a802100aa02dc21b82eb066a0a8404181570a0a126403e809718aa39140c380cd0112101c02186dd06b20de402981910476092c2b581cd043e16cc55d85510d01064621e8437030e020c6ed8191037a265a340c74513b10646282849f094e143c129820d19ae071c2d588f3130224644ed897503221f02203c459012e00ac3b28de90ba6173c2e385d901ae159411d823f134625ec0898dbe811300d424f81a312ce101c029824b0176022231ec569086e10f43f98187010610e4073899f0d021b7431e8a8905421d9407382a108b2020c04b843708760c541758335093e10f402b8de90ba6173c2e385d90346259c203803703d60084029807f017602240868847047224ea3f9c7f30ad1206664286208fe7020c07382a10872267c34086dd0eca1884041809d004610e40738315133e1a04544843708760bac19a82a1087a00cc057802100a601540d187f2900f028c04e89008fe718f42e185d100e61d964868425121d1b764e789b9061626fa31ec0d7019e2502310c92b084a24b22f6c031005e25e222dc45b137515a64de80828acb035c06a899a88b3009401188fc880f068c50489668693183c131421d814a3682041c0e70c42101c041863d006603fc282850f0aca0d2422c805103fa087461d825a8acb02ac18a8c6712fe059a22cc7a91a56126427f8c55086e10e42f6845911162214234887e88b311642b285688bdb1264252835109fe31544e989c71322244c19e81e50fe515a613f88aa8acb10e423487e1050a206222cc437114e0a144084083880e1884041849909fe03e42dd80ff18aa15a42b28458880f188420386dd0ad1101e0738621080e0c641a444078c42101c0738319086e1d94282850d0a1e10e41ad848308fe0d7c0df855d077617b412b46218106039c310891a8ecb157c46946218eca0e543104765872a24ca310c95f12ba105c1af8960880f020c4b280e7072a18844988407027218421a4c4a5086e126421d834905d51886498835f13aa274420b89d88bdb04c40664459887200cc01b8927125e24b448f845313410d2607f83508107039c21b843b01060d244ac830d05d60cd422c82a106b2257c47d89611baa049449b87b111cd116603e849f094a256c1b6894512ba108c4af434981ce10dc21d8349062a0a84175833508b217b44844459854202e403e84590acb00e466f4459807230ac0b3434981ce01f41a4408381ce11642b28082869303fc1a445658aca1294176849f00fa0daa2b2c565086e10ec18a82eb066a17b66ea81031b0515961508621120203e404c82a111f217b447b81171b7a17742f385648bdb01f42f64621854201f440388f900b6178c3b2803b0c4202023b2c2a1121e02e43b281eb115223fc0f889050e0223e42f1805b11ee236c48888f182761a5246dc3d5074a17ca403c2ed093e12946c1812f06e11d96150807d11f2178c02d80870c4317742f3856511ee17b601a8cde8bc702e408e8117120a1c0447b4565817a36cc1ca890c832b10dc21c8b8e810710dc21c843b12b6)) (q (ReplayFast.packedGroup 6 0xcec00485d300e6001c00783c0832302940c841e98f120a0c1468754831b129c13e417585b63772002c03300720da41f88605000a1054196836b1bfa128c26c818d02ea1b6c40a82a509a61a6434781e90e8e19dc37d86ed050a1b220f4c1e9050e147c37642878afa12dc65f8c9d0e1507a61f7870b1afa1b2414386fa82eb00e40198369000a105419685ed05460d3416d860502ea07a41f886510d3a196434c868f053e0c9c70386cb0e7212d46c042a3806600e42f6860506d2001420a832d1bfa05d40f483f10ca21a7432c86990d1e0a7c3138c230e1e12cc370870f06ea38a214fccbf053e375c07882830de50a7e258834d05b636041938c4b01e21b0c14386f883d318140ba8005007200cc1b48415065a0dac26c87171cda1a6434781e90e8232fc3848c4b01e21b1c14387e083d3181401c803306d2001420a832d06d6136438b8e6d0d3a189c6fe86d91d12381c38441758c0a001401c803306d210540c6832d06d613642f683f10a2a13bc0ba8cc50d3e16f40f48c550e8107a628e829f0e620c9c3844175807200cc1b483f10c0a001420a818d065a0dac2518dfd0bda05d42778cc50d3e16f40f4851f0dca0a7e1ba83ef0b1907a60f486e10cee1b4436782850d7907a628a8c5509e613bc6eb80db01e20a8c37f417589de00e4019836907e21814662869d0c4e182428a8005082a0634196836b099237f42f6835100de390414f86e10d9612d40e7821303d2139c0ba846708d2112c39c429f8a3a375c1f880db01e2327427984ef0dae0a8c37c418d8d5e00e4019832d06d61adc26c86b51cda1a7432c8dfd0d4e189c74486ad0bda0d3416d818d0d76311c35286ab050a1aa20c6c4b1064e1acc234851d088500163028033007217b41b483f1183a001414f86ad0d6212e42a486bb18e206322a4c4850d7112e635886ad0a62063461186ba831b323c328858b0d6a13240c6429f800a30743028033007217b41b483f1053e1c0c1c085790e5212e41f78548897312e42a4cc230e5512e629885171a0216341ba8726893f148c65344858a46315214fc005006600e42f683810af20a7c6118047006600d40b385ad07232b4c542810d16c909b656981171509037606e826d0a010a7e1f483eb18461c3a0c6c54908c900161c08579064632741c8803900660dac26c849f099217b41a682db1bfa3074302836907e2001435986b70d6a1ae46698c58800b0e042bc839d000a063436f86d718ae195462c418d870215e40258049090a344c34e8659031a1cc462c873c831b344c34c8613194a1a7431386610cb20e042bc80330a6e12e43908737053e063225cc4af08d215fc27381ef150506361c0857908da316460a86f9091a16aa002c04b0092121401c8037006600d439386db102a1ccc25c82a508d62fcc5418c0517262b4469d82fd013606340688004872300e4019832306d613646fe8c1d0c0a18842b589a10a6e0e0464e8579008e0124025862f07d61c9c36a8cb707221ca2317c6e10e721d1c3a58391854a0e42310c033007217b46114605806600e42f68c230e9e0a3436645f1807200d429f83cd192517b624b849b06d5178e2918e40896f1d1c25b87328b93044c0918a9e8b4f011c00c807a8b1b00cc01a8ac914f604342174327864e32722bcc039006a0f3429f83be8adb011c0b3456b8d620fac35d456988462d4a2b2c2470a25154e6ca816687670ecc6ab41ed835a07b46f34551804602542dc44f5870214fc66644a184a2344412a445987fa057c6218e7c88770c6c60844078a6a0f142a942c186ea333c1f98c7b0c9a393a061c0c316760b0459740c3859a2f32046c0d3018501b60ec808d00d907260298e010392159a035c0bb00d638042b343c1804e0cec1818cea875f28440f38b7086df08a412d430d895e0a6c26a8643192a1632177ccc518de15b2170c69d0c4e355216ac4cd09cd09ee2668ca283af075c1148cc1033e152c702857884a713d4662423d86460d4a10ec4330cf107f66108cce823f047c08b8aa283f7295408d8a28832b10341e8415d95ba293454d415b95fa2d542208b3e8293015c04a827b1cc5022e619837a810700dc01984a909420832027c30d05a9010e1c783970a2500ee01d803d01fe013c4ad809b0085013e02789490de9013e01d803d01fe254404c8043847a246a01dc04105b6143427f839b008600ec050809f1312025449481fd007a256c04985050a1e248c12d40438082010c01d809f012a24841ad898712720d7c4c783a50c560cfc4c640438126010c027831b00721bd40498e0080ab00dc029404f86360ebc37a8167038e127c25284a70446366462e40438076027c04a803d123625441af835b007a06540fe89c312c6256449b804105b614142868437087225841e083a5119a366c334403f80820b6c4cc403b807e242401c88f7007a23ec01d804105b6143421c843b09fe03e448788f9073625141888c9b12220be402a83d50236392201fc8f70126010416d84a5093200fc1d283a31222243402188f50136242c18d835306f500fe02082d311ee00fc485809b11ea321447c80bd009e244408d82ee809f026c47a8043807a23ec0498dde807f00f447d804105a623dc01d803f008623d404c8901032a244c07c88f9017a178c06185e50be21bd412e808308820b82021c03d11f6) (q (ReplayFast.packedGroup 6 0x11e6068800688e311e423b847111c5152601985488dbf024c368803300a501ee6e2807a831f05ac0c7411982120464089810f144d1b7658f82c91745046e08d88da8daf045c55746d58daa02740528a0e8dab27cc0508b148d4729244f98a970d462c3a276c4ed149202544f946d18da21b5c36a46c18d82294236bc0a10136277236ac9fb012a2942368c09d014a025c4f246cf95ca296408b8aa68d972c7c362cbc10d87106c5e246c18b922cca35ec10d0222298a35acbbf08362f0a359c6b3177a10845d846b3884e106c5d9462b874a18aa352c6a5175e2eda352c429084a2ec2351c1231ba91a4e2128bc089db027404b89de89d72f042128bba891713b424584ea85872e8c58f82c317511a3e58f868d9782109c5da44db8432085c3de423d847a0dea0eac1d5042e1eea232c4db08c91a265778b57020a2b2a340c2cb058e2cba33cc973199d019e0ec8067040d19d62ae85b28cdf19bc2138429181519be602842517fd198e0a28e728cc3028c0538b5483c711cc234881680eb078c03a465b843205d2321c1071ba518f6607842516d110be10c842e8c5f086410b86bc8ba317446b34621843213ea30ec41b17c1186e18d8615816a0dea309c5b30b6237cc61144f7817215fa279c4f709e50ec618883b107a1178670585e1054d1816017802b148d175e2eb8605036a069c5c546058bae2e040d58ba08baf06a40db81b3170916ae5c681a71745164e0d581b71609159658581a9165907be02b85d6823b31cc0104119951a2b740868a3c821307bc08e8109023228a20f7c15d020e0414517400b83de002a08fc3ab0ac9042e0fd811f020a042c51b41fb8b26047c0fd459394762a2c0928ae28b1b16342c98a25067228722c9c33b067a2fba2c6cbed143e0cfc603458b8b5214521d7c81f075d161e5ec8bb48b0b0fa468741d38ae6074c26786631c510b9617280208aff0c541bd457b85b20082272c4b30c4e18cc1a08e5d09c913e62b88375064213a43378ca509f230a22bcc0330d8105be0b781808ad7140c288839a85e3338c2f082f0800300b46fa8081000216e208fc107023d02fe05f8ae1020a043451f4549815a014a29bca45152637dc56c452f806a00dc128452598b639f228ec171030d0dc624d8497006600e41b844f787ea0fe443444f390f20fcc43844f183ce11040ba44ef95d62bbc2718af289cf139c1fe83fb07ee232a273c4e70f3e0fcc3cb44e787f20fd43c744c9804e00940118a0488c314f423d846089472a3c0868a4082eb05d428e880282eb13c43ef84a3052210bc40984e701ba191c31a84c9102214ac6118e41186a12b43f7880d1c960c84667837506fa1fe40ba834089770ff473e44a389de308c24e8c3f09e510be25184f10fbe13dc3df84bb09de16a4406821f101e085c28e8803085e1d74158841308de202c23f846d177d147627784f10fbe1b0c60d44bb89e21f7c27388030a3a20441f784ba8a3b13c43ef86c309ce306c40144f789e219943ef44e787d60fa4408861b0fdd128e33587bf0946203c27387df055630bc406821f08fe13dc40544e78506204433587bf0a8e0a4c27382b70eba10bc34488028947128c15587df0a2a0a0c40845158a461612251c66b0f7e139c2a385a5094619ac3df829905261d7428387de89ef11b410b8bc689e71f7c278c27f0f9d13be264881089cf07ac406821f0d1910be1fb84ef1c0e1fbc19083e9085e140427387de89df13bc70387ee89df0fdc1f4842f1889139e36187a906fe12343fc442f82be31ec326842f06ea2032269c51307360b6c02044c985161f3a25dcd7d0fdd12e641083750fe912de259837509d9124e25988de844f12fc644421d844e0872248c3f907ea2322047c19f011d0eee02c80de86cf02546ce42a1823a0522106c5a91959075e6ed8e310199075610c8211106901fe21b85250a250036201800c802303741fa8cfe801b14e429b80110f5e0a2c00640118a6e004429c87930d6a14c41b382290a5e148c2bd40118a7214dc3c986b50a620d9c6fc8528801b1ddc0ed886a8017069c00885dd00fe002c00682a0811f136469982f5011e0acc0ea820c81bb0fd434f858f07ea1a7c2c3853907ea1a7c6908e7d09260a3c1c48815092203741f48cc111aa178c45840dd87ea123c248869f071239f440a84d50a72075c06e83ba89230fd434f83891cfa124c40a84d5092214e427b84390c2a211441c81bf081e1db433a848d0775124e34f869307ea0fac68f40dd87ea09fc06e8493107206fc207876c8927330443643bb9062330444e438989a2164a1b3c7ad03b6233a197c0cb063b153473342f7818e313c6e941bf8a9613642328caf05ee34640ce81bf07760e24197836706e20c7464b43bb9a3232bc0df819d05ee152c26c84651a4e0eec19586c106e102a601980a91bb111767268dfc88971a8c22e872308961cfc60d87e104fe1baa22ec45d08961cfc70383e90e0d117636286eb08961cfc01180271846381c1dc84ad0e0e1cbc19083450cb6111a225c28d0d8907b6012802f08ba07b2221c0bd0232037a1e0c1e503c2281a1a8c20b1b6d0cde18d861c864f0344060419189763262018c03103210b061f482c0854f0bec6f0406d865e01b20ebc2a703ad0a9604b8c5e85471024278429f89260cda143c5191b1101ce0138dc0800f) (ReplayFast.packedGroup 6 0x36dc057807114a5003e01385c70ba60cfc6e1800f19d5073616389f4817f27dc54e8b45164600b406884e3167e36dc0578a4f00ae01c45a58359168629ac04085d10bb501c602b80230b8e02fc2e9821300e106c604980a3014e026404f89dd13ee27ac4fd8db7066a0d7c1ad89ff0c5627e205ac395008a00542ac85610aba149c1c780b50d2e07340d88697066a149c052857705922c4454b8b1d12a200b406880a10a26147457b41cd869e15dc01d84ed0a2615e41b0835f1cca147412281cc816b0e5402280150ac20f3c2ae80b503c206c65058b0d172e2ab45d08b9d004600b406783051b8e06c42e141e1879e005402280b5072a15842ae80a503c236dc05782c9015b27cc5888a97163a2c643728a490046034418280ac83c30b240dbc9f316222a5c5a38479162906c60d881b68383174c6b741b782fe2db205ac09306f61b52052c17f0169011600a85a90ab215841e783cd0aba149c2bb838f072a01140db82cb155a2e5c5d08983173a00b40678513084e2e6430a83350d2e14745b681b1014906ee28e8187087a144a0dbc5270aba0f341e785610ab216a400a838f072a0b24022417f8346364c2eb40b5835e06dc5b740458aee31ac022805f164a2c345968b2312a602d4289837b0d2e147457c844102f707840ba4045858e15dc54b8b1d12a22c4458c802d01a2144c0228b1518c20dec34b851d15ee110411887cf051a21fa022cb1d16220c14013833906ee01140398ceb0142186458982d115ee0b8c17c8171087e135c6c840a582c6028202fcb0d09c62cb200ac5590ac20f3c2ae8527002a017c0dd80a502f60e540bf8ab717ae2f3c5b98a1717aa00b406781e7060a06c404e89a482f70f3c2b080b302f506ee2bb838f038105fe05d817b8e7e087c05bc2b504a10296164805e8143009422083050e99017e00a85590ac21574293857700be0e3c1ca81c1018a02943a280a0814b27d45968af909e22c8a050c5770a4e15742ac838f072a0704062801500be02844f58aa5152613c454e40a1872a15dc293855d0ab20e3c0e084c9018a16a41e7854f005a034405b8101014a2bf44f78b0315f60c1426e821f03d602fc0508a44817f15442ec8d50814b0344052843b066a087c0f5817b02fe280405f8b0a82ff110418282e30c4a18040c784f113e105ee06889f7160e02fe0b581e7046205ea05bc0370376152419b86df14a22d4459f8b4713f602b62e380570ba6370a052cb5516a22cfc5a389fb069e2c24220833f05c622fc31285ff051a05f2050c0b706be399202fc561079e15742a780b31a8a159439f839501fa029454f8b5515fa2cfc2208b2515be02f4584816b01420344118805f1aca17e40bf40a588760d1c03b834b09ba087c32b8049193615dc25581f904a1028656f8a51017a08c408b85ea802b16a42ac8561079e1574293854f0aee0e3c1ca81c1002a02fc056873f0a92068c1648723014a00b406780a1004e0c0c21385c516ea2f7c5c485ff08820d2205fc0150aee070405f825f06aa109c5ba81b117bd0d560d781b7084e2dfa12fc2c90e4613240528373005a033c0508303000e01145018a19143618642208e1505c5037e088810f021a278c2ce89e6817f00542bb81c101fa1c2c05982c9017e109c5ba40bf8e46029401680cf04be02846f285f5084e29a405f8aed017a016c13f80de84bf033c01680250e7e029405083030b8617ec2138b890e6e2f7a050c42717a100562bb81c1018a0dcc29b80ad0aca1cfc00a834f01422ca44fa8b2d15f22c8c19e8441117e0fac74588b281430314050825981a2097c39940a186e62d1c0628259046227bc57d80a1000d0966399837704b100560568373168e00545948b2d15f22c14591844106720b8c31285ff069336b4144817c802b0d24068801486930dcc5a38aa1154a1c8439e401580be03f41b98b4706921c84016823115fe2bec57a8ad9004e0ce405e837706aa0054675434986e62d1c1bb8259154a2a4c54a8a9d004a05ac2fe84410bf605fa12cc02d04b22bec6f2834884b30dcc5a382588a6f15dc0e085370e5e18143a2c1af036e2c0a0e0cd9b038238ec0c046058dca0314397872904be1812372c02d0dc91cbe1b98b47165227d4596872f15f22c8c19e85d3088233ba394c4c906e61b445a380450b8e18642e987290e9e1d2c3a2800713dd1d3e4fe800716811d163a2874b93ee37ac527460589920dcc3688b470e661814016874a8c0b0dcc1a78b2913ea2cb457c860516451d2e0688c688e670dcc1a78aa113d62a945498a9d0c0b0cf4220885e8a6f03f40598d451c6a1594062873f0c0a1c8429b8adb14962cb457c8b23022e110414587a68a6f0344399809b046214da3a2c44106720b8a399c2311489181606286050e651cfe01b81bb00a518161b98b4706ee18140688aa1154a1cf65498a95153a05ac220833902fe35c4171473395b62a645258b2d15f21ccc59146058c0a0dcc5a38537004a09642e28aa5152a2a742ff8737888236b2399c11708821dd212cc25906911cbe59489f51bd6292a394cb6314ae37ac5004723884e2ae2390ca9304622a62385c1a30cad15960d180550ac91c1e5328aeb022e2aca37cccef0ba51bd658f8a65021a2aca379cb1f020a2aca375ca2b0d7a043c2ce8a5e8dcb00ac514459383e205222b2c5930ac9))))) (q (q (q (ReplayFast.packedGroup 6 0x414344818909c62b5a062c0c5038633ea0bfc66b02fd07e602583d083af301c5e084e3182907560038e6e83731b3c0dc8a43021a2a420e0cdd514c906ee7418bc68373041c0828a38836306c43c683eb0f1506be26d83e903a906565328a11156635d457541898de62baa0b8cb6b163d0526032804500d1048e550812314a5047e1918c9c823b1264252834c81ab12642528352814b0c9417280a4817f09d408e40b586ea2122042c05107a101164a288c4801f11cc23688b8800f001c00785611ae6154c20883d0801f003c1e68399000e01142ce859b02ce16cc05c80ab0169011600783cd010a011406a4085800e02fc1cc800f079a02140b386950b660134055817081ab02b45954085832a117a007c007073203540b380b1015602e402686950b1615641e78527001e02fc1ca808501f2348c0c4811f03d234ac0d783c11a7e052208fc34f023d06de26f820681ab035400341b5855634920d7cae90dae29820cac3ad08dd05c6611824f02fd047e6958375112e09fc43240bf873236bc05f40d58732341a05fc399017e0f3406640bf800e0e641d88167017202ac1b440af9ae60f42052c021070a0b62007c55d19ed001e003800f0b2a16740eb400f814a001c00785970b6635e41cb857711de047a052cddb000e0e64066400f8ab236d41e68d79000f001c00780a50386099a052c00f014a06e412840a5872a003c0038397071e165c2bb81bb0b2e15dc21b851302e216cc015c4c11b09005611a8513094e0702007c007001e057400a400f802a001c00781250369003e00a80d5000e0e540f080af001e02b4052845f0056097c05f40df821e043453840af81aa00542ca8397071e0e5408081b7000e07842ce8b3d01be003c056845f032a3a2c20683d1009602bc032866306c609d42bd400f800e003a06fcb3f16a227ec5928a9f01be2c940d78afc836f15dc73b803b0da2144c019806506ca198c11683630af506d62068350815b0c7c0f08cf2814b103402f4015815a001c06a8015014a15dc2c88dcd15760aac062815b03f20b8a0adc397071e08ca052c57705b60e3418b8393008208cc6ed83d0805711fc0158471174200ac05240df81a2002619f8008815f1b9439782590e51005600a80ad89ba120200ec01d01ed017e105827907a1005616280d5000e15dc2cb82cd00be005423f80df19ed017e2958c23020212641c782710a250056166852b0b2e0b1406a80070aee0e3c1ca83371c0e308c24c851300be10ec6db8093015e0adc55d82450bae02b40fc8015036a1ad2056c1f90159017e2cb82cd1c0e03541ca82c502b6389c10f805f03f21aca02fc21f00bd056e166815b1846126c72b859b01ee01941b6415b81aa040202fc05f036e138c0ad865a836f31ac36a81b716190cde709824518c9017e5a38b1d168a2804552866100bd0b8e0208901132213c44b440ad815a2c32166c0070b650b162968007072a0ffc22741f98432085c3db827f0f7106d60da87a508da1e820f0c31118fd0736191836a83830824504408598a6113404285ec8233104c6cf4071823201c20dac4731cfd06c61f483ef0f3906b624e8e84832b11fc3a28471165905fe2a384a082bb35cc0ca40d581aa05741af80070b660e540ae81151a79057600380d50b66381c30d85b31846126c2cc819506220daa0a4c2190fa9035606a8007024b381c2d94115898a12f206acd3d1cd20352084c115144d039610b875081bf0e0472340d5800e03541e885450c25035600385b30c2a166c05a40bf85920b2c5cc40b59846126c1b640759466172455f407182ba042451d8123151501161dc8674802b1bac35e81151561003e1dc85b2800f149c2ae83cd079e15842ac8015008a0e5405a81b10056001c05f82cd00e2003c1828bdf058a2f2c2ce861c801f1a5c19a8577001e035455e893b00ea2aa41c7851d0a25035601680cf0c41003e01389ed143600b406780a119d601cc50182d1001e2852038c697066a2f4c5098ab500e2033c01681e509f502fe34b8335036215dc1638b2312a627d4596838f0a2601d428e8af880eb0c1422086f900e9003e0728dec801300240e0800e80e311d432d40078aba158400a8395016a00ac02281b1000e02fa015c1b5035a06cc0bf8b76800f15842ae800700e20c0c18280d51b6e02bc1668a1b157a00ac53640d5859a2f5a042c181003e05b46f6407180e20b3455a4071839a36dc05782cd1426299c015c10d0432085c0a4400781aa001c0428db7015e037c1668a2d005601c455c81591a99037e16689ec810b0b3455e84e3156d001e013802d019e001c6db80af010a003c03882cd14d10216067802d0b8e177406f82cd042e02144f04007819e00b4092800f000e0b345ea4125859a285c2718a1a81ab04940f08ab5158a03542718ac31b6e02bc518802b00e1078601680cf039a36dc0578071059a299a0e6c2cd179e138c5e94125859a284a05fc045072a02d40d880150ac2157463580bf039a2d1c5a5830506b60d645528a0114ae2d9c0928d4d16c507362ae8561008a0e5405a81b1002a31ac05f85590a4e15dc0e6805f126e2a942718a9f1b6e01340578a2900ae0e3c2898aa1067e370c2e9862305c610fc2208d5b1525017e63581e101a2017c5928db7165202bc5258d4d0716048c2ce8b2083c300b4003800f16a2) (ReplayFast.packedGroup 6 0x134426a87e1011e20c2105c7d903f70a2442441e9914a226444a87dd099a39b41ba8c95044d06560488c23095a14ac703801d18920ee412a8297032a07a41fa80dd0c8e18d40fd83e9064231141ed837d01b60e6c16d8e21068907ee13f885a83d30a043fb4195852e14e41fc858f0d32329434d81e906fe333c0ca81fb040f0a043e441fb8ae608720cac19510bd07a613f81ad85021f320cac28502e9049e2668666803b02440948497093a1314093825f003a078411a87da803b00740ca828105121dba0cac1e90ea9007620a84e702be06b45ad8b61057603140668aa307462d241ad830f03f6304400e8207033e0be2093c091024e0654451827f10e10656094849b077214ac6558cfd07e20b6c0ca87810f2a082c14b8e7c832b0ee414e826d113a226c42587db032a39f2136c1e1046b09fc3e541278252131424d83b90aea32ec1c182350a5632ac2d880db19fa0fc4093825f83e6095613f82810fad07ce42c82890fd1049e16d853904aa013c0af829d024e2cd415d81f30466306418c8b27171e0b1c58b4255841633142c78245852e1e1a105c69d0cb2082c3b78785088e1d52105c28103d309fc3a94129912212142d841278a72013c2c7869f0bee04a4093807d074617b4598857f057607cc60c88ea83c30a24140884a8123024419885af03c202442058d2b03d2057c5b281e303c20d641f88889053a082c15d8c1911a2163c34f85f702be078c0f0835907e208d406d8c790f12057c5a687ff1141078e0f1864083c30784122417382e6095420f842117f505ce5ac8b61083a2d42062c173018909566018429181109165b28c0d083e304a11ac383015a0f82105cbe9084a2cea102cd571cd507ce1198e6a83c70ab45af842316ad0316062856916b507860f9863c82e7105c20d8419169d0316212842717f902460b9809107d60a3414587cc812316bc06281e10c7a10540488400818b124406288d683c307840f1885705121f9a062c3f30189078e0f081e283e7105c20d8b5e83c70a0413f87d483c307840b9c5af16ca303415f8429083e2fac6038c1306b210545fa8147029a053c56983a302e507861f58283051a1f72050c041014201cc4b641d780820cfc19c890a83ab08a412a8d951ae6319c1b741c9958e2b5c2298aaa82272fdc60b84531729043e089810f021a29ca089cac1022628d20dbc041060a0bec4df4197832e09420dac03300720da20d8c19d004106b60af829d1671065632a844683132704398417f997216020b9ca8515a62bc46a38b6482e312c4628411185fa0bc2085c62905e5042608581fb09460444084416f853a1162085c0db0215056e0d28d308293151c0da4141899e07ca035c31b00d504fe28c84fc826b123c14f412197522bac0908bc4823f164c5d440fd828e030a078c13f0187030c16140d5881e0da2062c49111c102b6428841480ef138471f8dfc801f003c03b40a9991a325416a40a7892e127410240999c0e34f2048c0e901e21052042c0b91b6d01fe6bf84e880f312bc25a817480ef230c45e40658136029c532405f83c605d2022c045000e32d2022c05f01fa01140bf8577000e017c29d8515008a05041ca8397071e0f3c1a780d50132144c1af80f90b4a09c40a3840901ee00640ad806b0109011603b835100be001c1cb838f0826102410581e1008a01943318d0901210116204841309ba15dc02285ed06d6052425480f70cf6167c2bb85a1023d01de02f80fd0a76017c0038577072e0e3c03b8c850a26137420485a504e2198a03bc38f072e15dc003805f0a761454054807700f2051c2d084c70812047c4768db7008901e605485770a760e3c03f805f00ee09c421b847b0b42051c1e780ad1822102403c40ad80be03e403b85770a760e3c03f82710152001c2c181470ac602b2054c0071ad6017c003853b072e159c2bb8395071e03141f380770b42051c28a84c7081202a408fc51304e239d208cc16f0955041604b809d13d102b60a0808481530b8c49a842e810b07a434086f480f3007473a8e790bd901de003853b1c79017e03b8dcb000e02a409a807700be104c08f80ad03ae01e40b38171010a099c213858680ef104c05480070a7638f41e78527026a01e403b84dd0aee059c08c835f071e03340c4810519c2144c0b9826f0cd6077a0c4cca10c9207a208cc135000e06243358118831302a4209853b0a4e04d403c800702ce38f41e7832309ba15dc022836b019a00e40e481b9072a0e3c0d68513031209140db418981ca1a3a0bfcdcb072a0d3a09ac0a908260e541a7837902ce0402082c9a7115d026624b8e528017026400540b3857a2ea2054c0b3082603340548cf706a2001c65d8409000e017c0eb8105036102ce05483d119ea02141058007015e059c09a813b02fd02a62048007079e149c05481890202185429d80b303ae158c3408bc0831302a40ea80070c22059c05c80b1019a0e542c68a85046a375451240a983aa0f3c293800719760654080853b000e02a4059c66b016502a60668615036206e408280a90d0206220cac00703aa14ec71e88f10329096638783e90e5506560038cbb036218440b380b9016203341ca82590cd616340ca8217106e0fac41940b3816631f402481c884b329f45778117159508d61368af0845b1a0436e40c5818a01fa082c17109de)) (q (ReplayFast.packedGroup 6 0xf54070404381422e8c02182470165010e0508ba3132a04c40998c6d01fe010c1258a1117762f045c381b301b200bc01181330e02360c04980ab176a29941838dea82632ea405082bd174502864ca813101422eec5e08417178a06ac0b385271b2904c60988a6504762ea407c8aeb047e2e1c0f880ff1422100415081ff075d082e0f88b87047e030a103c0f915d502860668243046e0e5c1d580a08283073c1098140840309ac221405f8432017a0ffc3e7077208e20d7c219035e1f640fec27f0f9106be10c82170cca1eea031ce1d0072018a093c1ff0806049c3ab82890ee1049e09381ef0402308c2c481ff040e082c20a849d07f2057c6b68665043e06bc07c8b1a824f07bc10081fd184607fc24e812701b635b20fec1ff040e07bc10081fd041614e4646869d0c4e0ee424f88b3092e1fb46c588b50a7a342c3328832841719dc24e849e840f33240ff42058b123962100c86105121fc20ffc20b04fe081a0fec297053a0a6c10584030cca1da20f7c85b05121faa0f4c53f0a4e0e0405041d78a7616a471e41c7852230fa0dec4db1075046625984bf1041000600081188247000409141b78002089a033c00100cd06ae00083b2808700040214189800237220c1c001091901a6000806882f7000464f416180020802030c00100c1050e0008232823b000430b410d80023132085c0010ce5039e00084aa814300042894089800214a2042cd610fc101be000820480d70004126404187d207f201fc3c303d100f6037827880530344014400f899e003a00ac1bd002900ee25984f8805306a4131400f852631d2000c4ff0932129402082db0002058400780f901fe31542dd83530309003e01f80e713a6000402082db094a126407f8353121e0214007833b13890006035804105b610dc21c843d02c2012401b8039058600044e189630e62060c334400182c201ac1618039006e00a4024843d000200ec19a8143030200f201dc03b02c201ac21b8001011200cc01a80410a1602841f4833f04de07e466a810b11ee23d447e810d183a103c22087988217169c0b0403b82c201ac08e810b073a07e2000c16100d60b0c01a8947006624bc08680cf006e00e40db803b0052050c000410b80d60b0c01c81b7006a00ec01b80290082009c4a1897d1376274c06781ab05a6114c08585b882c31ea427f849918aa08e208ec1ff00d60b0c01c8037006a10e44e9897d1376116c16240a180d610dc21c870d0e1211ac382400f80d610e421b800f11762b54460408980d60b0c01c8037006a1414286843708721ed40fc839f0e361c5438b846b13ae270a035c04105b612942868437093210f40358089009200fc08e855d014212140b08353087615b40c18df1030a05ea050c499090a02820c2c25907d60fbc381411d8112010416d811d0932011c02581610479047624c8e4301430224035804105b604740b080f90b76028412c83eb03ae1c0a050c089007202840198041137624b44e2890f05a607ba0b0c0ff00d502ee0238049044901ae0358da30113126424287a9047101ae0b0803f0a0a13fc2b08563038e0614165831b01760224035879b00820b6c21b8439126a0622165c03f0ac20b520bdc04105b610dc4c689d312e21bf40bd4161807e05842b0884282c30b2c4b240a180820bec18189b6807b00f40b080a085ab27544b2842713910b2e1658992847334ac6a08d42802b08e400a42cd89c21172163c04b008e0dea162c4530e2d0b0e0258049092903960728e16836706cc2d542bf8f461d8433f87aa85770e046dd879b07790ade5da8bad14ca2eac2f08aea83db0efc027839a838b1f5c1fa87cc8233361c0e284c30231069e0d381ec84cf0124133852e83fb0fcc1ba81fc855b15bc26a81cf19510aa6298851705dd06c6234849280c7152c70e806305ea06c20ccc53d08fa0662047c54b08ca023a14fcc190fc109c6261827084fb1364641427185d214b46c240f3855208a407982710a82331a137c50504dd07ce1b9848a831b09c4287818c8333066403141e983d2105c0f94095812a37da083c1071ba906ce0d481b3170d09e6082809514b109c629386170452341413e426f89fe143c28684d284db2e9c1638bc884bf016402d89e883e707cc5de41238032006c0ef8d5e821f0b2c15f8ba88007043c0918e36800337d400085b90bba000c69a4255981a2b4c1d18bf483e72ee42128b1a83d32ef45db841f16310796352865f162a108c58b419585c239f2048c19f04a10076048801d0846109459941738cde2d545b1842316b9024600e8be3084e2cd200ecbe717ca10a459b4011807e024400e819503d2139c20a81e504aa004406d810103e603160628172802310542738c23095a126c24b8e07077200445b08423018a097c5a1826d03e60cfc4ff426d8fda1fac3fa87f107ba19b43328e290f75097e0278d768023057c21282bf0ece1d643ad837f002109565ad8c0905960b240628bb912922f6a113c5230c2d07a6611849d0a0d07961dc81e902e607cc51181e503ce2ef460f8b7c83d30ee406281f303d210944ff81e503ce2c6c60f8b0083d307a451041f39846381c24d84970132156c30a41e983ca079c5dc8c1f16f50656198801d812200746248e07032a07a40f9421d851221620f4c1e903c21f6a0f4c1e904160fa41908ced099a) (q (ReplayFast.packedGroup 6 0x11c024804b00f600d401c8a791472033c19a8073014602ec009401785f60bfc53b839514fd00260138017006e00d452e81a91472034412e803914f2011c02486e704a215341c083bf05760e5453b8a8505f600a44f48009013e00f44788012805303fc1648a58804f006c0248231004b060452d4017802e00d451c803914f20e8c53f839d03f2153c2a08025072a29da00bc035147200e453c83a314fe0e7400b8dca804b29f401a803704ba094451c803914f20e945438a5d0352034401380250052183c0188a59005b04ec2b64025807229e401a8a39074629fc12e803704ae08a413f8386802f00d451c803914f20e8c53f825d006e150412b85030ace011c6db803914f200d451c83a314fe00dc52e801b066a005c53780d103520e5453b82fb05a601cc16e86250c0209c401b8a5d0096335452d818f02b608542288b8f0025007e1118012802f0e741d18a7f0ac6372a009c0250026005c58f8043003e18443834025802e03e458f401f9782005c58f80131b06005c58f8013003e2ed400b8b1f0026059c19e8017163e02ac0e0401f942202c40b340178d262eec0ab8995021e08b41cb838f0285004e0098bbb002e1a4c58f4013802e2c7c346801f14ca004c2bc401f802e2c7c00f8aeb004a051c3624025802e043c58f401f802e2c7c00f8ab3019e025c6fb401f804a007c06d807d002e2ea41058150803f005c58f82a5020617742f3801f156600b414880c3002e2c7c4ca818909d500b60818017163e0a942ee85e7003e2acc5d48025829a2f1400b8d68803f033c69c401780862acc0178bc5025e04e409d8aeb14ca2ea402d80170bb617341004017820600bc5e28139025e2bac09d8ba9002e2e1c53281f100b6021a00bc0370026059400f81eb002e010c559802f178a04bc57580bd0272299408180251776034c1d18bad061e2ed40328d4f1b5100960178bc5027604e400f831b062201da00fc037005e2f1409d8ba9027229940978aeb002601345dd801f0342114402b831b062e0c44028401f809a2eec01b8017073a010c559802f178a04bc57580bd0272299401680130206007c0b4816d16e200940ce8e79175a059402d831b062e2ed45d58e0b05a616da028cbad176a2eac1698110809b00bc5e2812f15d6010c55980bd0206034c02685e90181013600b804315660e8c5d6802f178a04bc57581390206177c53283591a6e01945da4017805e2f140978aeb0206010c55980bd009a2eec0468017176a04e453285e90bbe016c0328080802f00bc5e2813b175204e4532805100aa00dc00b405580aa015e009816480ab040c0218ab3005e2f140978aeb017a01345dd808d0bd218b418a830f17560a9c5d64051805e103c5e2404d805e2f140978aeb02762ea409c8a650026040c028804d0172014c02a8b87040607c436981db04d60e1a026c103005e2f14097813900a2004c026803902c901360178bc5027204bc0818395056d00be009804d177600bc53285791ac500be0268bbb00862acc009802f074a2eb401c831102c900be03e80f9009a2eec081802f00a30c6c18b8311056d00be009816501f2010c5598aeb017a040c01c8bad005e17a4064402f8bbe18b46e98e0b054e00bc508404d840e010c55983a101a6040c07f8a1100b217cc1ea8bc0802f2e1c10181f10da5004e00b8aeb01f2015c0094017802e1b2c00b804d163e0d6434640178026040c02180a1156601445328139026e0c9c2f285cd002e03fc50840178142036c00b8bc080a3004c0218ab301a203fc04a8a10809b004c0288aeb01262c7c0218ab3017a02742f285cd009a04e409d8a651752016c100404d82062eb40288aeb01262c7c0098043156602f404e8bc10bca17345e283d5009a04dc5d4826b01c502760218ab302060c9a049c01302ae015e12e822c80a3004c5d68057156603440288ab3020603ec095812f142229945e283a505ed015e009825d008603c2028c01304ba35a407e8bc4809b299402d801315660344059401795d6016404940139746005c58f868d1746070c0e580130e6a06ec5d58057178e01340288c67170e0dec19a809d175a0b4c16f8ce8813b2e8c00b8b1f17820d643614057978e0c24182802f976a1cd45d540139746005c58f81c316e20094026805118ce2e1c01781cb178e28440098057017e2f140a3814f15d6299404e830906022ed41ac8bac813b02740d185b90bb2190a05fcba3002e35a202bcb1f019e08ec5594013802e2c7c508809d03862dc4026805118ce2e1c0b581cb178e068c0818ba900ae29940638ab3029604f45e28aeb00b2107c5dd80d9072a2eac05f85cf0bde2f04009809281b30c241808bb506b62eb2063c103034601340288c670396070c5b88b8702d6005c58f8a111752015c532809d178e033c06c8bbb1a3617a40638d3907422bac0a28bc481b3033c508809d03962f1c026805118ce2e1c0e181a316e20094017839517560c142e185fb075e05f205fca1100b202746e18bc080af02745c380571b7e17743018606802f01340288c67170e070c0818017025603ec0968a6514220ebc08f401795d602840e18b71004a01340288c67170e05ac0178049020603fc50883af00b232ec11c82690776005c2fa82d10baa02fc1b3813714c902ce08d8bc48143010c55980bd040d024e5758bc50242) (ReplayFast.packedGroup 6 0xf4056803a8017015c005840300861f82005c0050806008c019803500160f8c0a982b30aea000c02380190036012c1bd84c506460d740ef80e680170014201800300ae0004023804b001600b41bd83711bde12142c48039006e012402585b1090e007c1fa8112803f1ba413f86f68017001420180230006002c0aa400580b600040118589000616bc3a38051003e1aec37082b30009016e145828d0d7d015e01c803700ad014601980350206360c0dc40238006008c02882c7000201662c48c3080a3000c023804b0a46013e720837a804700040118589000600dc01980490b5e36e400980510406138466e8273009e1bfa028c62f0d92084436d404385021b1a01dc003008e012c045402384fe0a0435f400b86ba0d5c16385750006006400d84c501ce00140ef4009806e00cc01a804917222b3c5408b61019e002c6dc8bbc8003000c16380090002016400d87490de21b34138805a800300242d880008013018400085770006011c01c8019006600d4024804b06f600ec19a82a309ba167420980f7000a059c03886a70446048c35b86ab042e0a4c57386a3141a041c52f4005806e00cc0248db90405000600281dd0aee000c02380490096002426e8cad06f632843a087470e3a01140008739090611a40354009995a002401181dd0e2e00e4019804900960a8c389848700a20fac60a40238012008c0f7868b08260fbc02186ae8047149c29d800903ba15dc024804b0e321374000804519b100260018039006601b4151803515a600e45fa83a506e60e8c215864f194a0e740328dcb004600cc00483990e4e1adc08b83d880db0e7400183eb00da372c011868b08121c9a036c003007200d40378ac7159a10943d9806d154d01be1f5857d00de0e941d18c0f03ba15dc01c80370092012c26e8409030a1c943418001090501be0018039006a2fc420b842517ee2d34036c4131b05019601c803504a9010e0198003006a360c1c8400580ca1d22001c003008600140198047007200dc024822500260b343174065808e012411286cd0432004a027c04700920894009828b009d00160028747007200cc0324005836a01b4207800480db06d43a48719000a102c39383eb0506118c37d828f01d203ca021c00300da01bc02186b680df32d4206806f008e104c0b3406f808a078a036c0470206059c0308019006600d40da840901ee06e2035c039006e00d45fc868307460722030c54705560182032c5ed1121010e20981b48007010c2be80030b5d01861148cc6800700e401982a3036a16642ce8043008e0e640b380030e4e0fac0304003808e059c2be8039006600d4032836b030a020c00186a90d5a1a9c28f83750321019601c803303990186019803500061ada021c0430a9e16c40da854f0b3a099a021c06500860a3c01980390bda1212021c1b5008601b42d8852300c239040354061836a0184019803900b21cb4265807501aa1c7c037867900e501d603085f1082901ce2598039006e00cc72a8e29041e0b34371406b836a0fc40238039006e00cc02484cd044a0b343178a61170601ac72a866d184a39b43288e7d03e21b6465786d280db06d402185b106ea01b42f185b080df148c720806d8e2201ae2f88126808700e4019859d0b3216a4147804306ea073438640438086104c35c4065836a1d1c2d7859d0b32019402183990d75010e0238033006a040c0b3804280cb00e40198375039a1c3a030c40b0009016e329873a80b300e401b874309b2343202bc4d91a65014638c846d0e35013e35f82190dd9007e023804903d6085c00f404d800e00fe01f8bb71772106c58b40018646000201dc03300720fb2000c69700023102008c0f90021003e0078c81111e0884448400f8fa60a3c2d8800f10aa0884377803b02f60abc13a832a8077003c42a803b0ef60ac407482770a1238c201dc82d0426013443b81cf099e0fdc01d812510c5003e0268877001e0144659400f851e013443b805110c60c84027888f09660dd42d8800f0c8a191c63d862700ae1934714882d00b2132c44185431c661dec1fb8cc280b321f40e887d2801f16c4028886306ea12cc0268877064214042e0877b10de389441681d31c5210d433688830c1632bc0c5800e80af0dd4259804d10ee0c84319862706820b6c6688467192212da02ac3f50c8a1a7412983d680a3013c703888e809f15f42d9404d809a3a2c2d6404d8442308a021c6c101be01d201ec03d070215d4013831d0a5613d41e6806f062633c461e8042807b220401e8183114a09fc43a40439c0e0ee4175403d804e3964018c3810a5615d42a2817f000e0ef40358dda805f0dd40b7402980c201b2013c40d005214ac01340298a5633c40148e07020213dc2958cf10052040470383b9009e315424d84970c220daa014ce070772013c2958c5501321cd42f64027879a30d2012c38103d9008e1e68044802f1f0c0094009804e296407f802714b200e453c803714ba00d451c801b009209244f4802301f2290c542825f017a002453b82fb05a60cfc16e861f0b6a05ac0124009806a28e40138a5901f2290c05e800914de00e453c8049002e0e5453f83a305ad009e00d8049004a009c53b8395150a109453f4027806e29740d280351472033c01c8a7904920bec01389e9020a079c27d833f1509009e01b8a5d034a)))) (q (q (ReplayFast.packedGroup 6 0xce00081ac805309fc1fc80210052308c24e84ad00660dfc6228647038e0372019c00100660a2440240338a720fe40008375000a19940de40298a720fe400080290fba12fc452837504320012014c3f906fe0c8462283e91ce2191c67680dd09a2022c013c7e1011e010a010c39d024e01641ce85e3024d00762628001090a020a00dc01d139a031200cc02902e900564258007113d003642c80071159002600a884e80033a2c00080eb004e3074004884b0f8e1dbc42c83fb0a7221644298219096a001405a84c5025100061408e8b01d6009c60e8009007a1f2c3a987d7080a14e40af858f0d3e16f400d87d11c0e00043e483c306ea10c2004c027001209fc60e8027000e006410f804b042e003400982890fd216a43f2400d8096085c10f8589002616c42918289099e085c3ed8e6d0d3a189c00640198032009c00382890fd21f942d484090b45006614484e1183a03ac01380070fca1d5414e80190fc20084234803f02e900862a0845505da00840854019800e358423380330fca1f6c23083f91cda05d403c81950d3a14841b983750cb2363c00c4033843212d413d80a90cda14e4612806f0f0100862888c19065a0f94115802105b20f7c1f880ef183a009c027869d0c4e0a2413f87e30fc200cc1738127036205d2027c3891cfa205201ec0770efa0a5442c40378a46003a005c00b00b5008e10c84cd001b3954028400b8052013c13d847508ee133471c81eb006e16242d881cf061a0a6c10c856f0016112c006869d0d361a8401186090c1a18c431c85bf051219740fa81f70136017414087e1036e0df402f8177032621ac2e5860307f214e42dc85dd007a020202fc1eb006e16242d88523026a01467208126801b0a6c64682810019008e186828103061f82005c04f04f6119c68c81eb006e16242d885410536002c0118c8d0a720782011c29b096a1a7426c8140801707ac01b85890b62150414d84b500161a740a084970909002e027827b08ce07ac01b85890b620a6c73e83f104fa38740cc8db1033a0a24279802301ea002a027c58900520c3414d866d184a0a041448c8d1cfa14e41f8800d037e13cc013884a801b1f84037800c805300a42c4804f00a1016e2c4804f83d6013a028c02905020a344538665107d00a6140858900a2016c3328027080600dc2d881b706fa0a243ba887306ea057c014405b8512213a028c58900a216c42918e410512217a028c037194219940fd404f8b5e00da026c52300d500fe2608484806312cc02a4007800e0e6461c401588ce11ac04240079872001c00a802b881a00c200cc1150fb1001e2a780150a3600641e28535184e1a1432c8289000e0ee403c817508e611141178027010615c41bf813e800f001c00a801904fe0f141fd853500a20dd414483730fb2131425e82db050e0ee40ba401980320a2413f87da80530fdc1f48c211889006665e8c38802b30e465e800984fe0a243f14007800e087c004866500c900261dc8c39000e087c10782610a360a2403c80090a9e01cc3af40098a66016a003cc39011a30e400482610a36153c2a3801515760ad426f80690032001c015806d00520afa015c52b0aea130401582e700ce002a014c21b0432151c15a80691576153c036847f030e017c3af8bdd17962ddc22b83c9078e069a003c547056a01a455d852b04c2153c0038daf0ec2065c04887ab0cfe00fc3d140198cca0064014403f89821552014c03f173900560728b9d002a2e7c014803f9736108c5cc8d83084a2c32014c59d1b5e018200ac41b08322c346c18b98801330e42a785530b2202340048abb01ca013401f80af04fe060c3c340099872153c2c8808d1b2a35cc2cc859d009e199400a80290012319c05340098a9e35cc6ca8591011a16642ce80150a56154c0ae80090a9e072c6d58d6102e6017c71740298b22154c0f28019800e019200ac52b0aea0d7c127864b040600a400c8014809f1644046859d0aea14ac0d585531b2a35cc0728061009e0792030c547000e0754030408d8cd60394009408384fe020c6648cbd010d022e14b829b0095021e14488088107213414487dc80ff087c0de80128023012c10f801080fb221c047882e80b711b402d4077852e01da03dc433051221ea03bc29d0edd01d62d4887880e701b455d40718ec60a24007403b87d20c84266803a80df0a7425d406d9832067c24483b7016d01ae1c0810c80ab0c841f483751c46015200dc01b1b9d019e0ec806702c20822034c22b0335005e10f8016808f0fa4023402980d200a200ac241002901963bc80618f0e0a143b0405b899619c202bc08f0ecd014e1ba8866808f0c84023403b80760152028c15f0aae1a1c218404b8f720a244134037843200da024c62700a9011e25984cd19da0fd41ba80dd0a4a34a40ca86470c6a035c18583cb02c60f6c1a189850c7d010e14e8244807b05641d482ce80770fa4190837509c900e61fc86911a5a194201bc21f0025004610b801280030004008403580020632019c001014900b60008330804f000460d402380020ca2010c0010769007e0008d02803300041c2400b80020082004c00100a50016266807e800712bc72f40018006002c6c18005004600042c480190012006e01380ac801300040118003006600d408486b107ea00241f48e070d5900661e980010b12) (ReplayFast.packedGroup 5 0x9fc3ee400b8a46390400285230a9e00241e6804d19e20b6c005875700621d82005c29d00161f8c02387d880170a7406e86470b0a07f2004c005000620043eb80071046013413f87e8800b000c004800b050200141448870800b0014026821c8017000c140800b041a00ac0c1828f000e214a005c58b197a0052004c00900060814005828910d9002e02682810512214a004c00900060a0425a8589000215d400c8013000e01c400587830f0207a41e6856b05b60154703877e80170ee4026800b0cca1daa009c76f00261dca00cc52b099a162403782890d3a390472c86271c72008c02680b48027013461b40098006100c266800105120a04426884b043200241908e5507d20122004c4030b12212465080090b61003606580248013103c1974005986e0032001c005001200641dc8021199e04643228627000605d44748375043238e471484b7099621042338d6111c9000e00280090042333c63d864d0c8a189c00c811907d20cd400983f30512208425c80031c52330c00e881a804300140098019000e008461888c68043001400980190bc60a243fa401d80ae1f1200dc27f0fc500662c58013197a001c144827f0fc9004e0098e07000a006c00780190b16223200cc00f0012162c10c84b50032219c029815f199e1df432286271caa38a4265807c8037003c2c587d68033219c020888c8027381c0028013078a002400c8ccf07d231ec326842d0a9e38ac72c401990c2004e1e2854f00120fcc1ce82c1035e219c65d804500260a442ce8bb9043e112415c86950035004e0d783990ee2057c5d28295053221243328828801300041dc8009098a007443987cd10f2006443a82190025006601b8333001d004e29a83c5080e11cc143868505b6189c0f984bc801300040048013010616a404340138012000403a83b9000221cc3e6885d001e21d410c840708e61a1431384b680130004004866b00fd00261dc800110f2000446c88b7101205e446e83750432004c2248c1f16f100161dc800500520fe400783c500123a0400c40098052001400783f9078a14e46648033007a0dfc0048021074e31141768647004e0372019c51902ea0a0442740098c6e18ec33e80dd00121a42013c2970116002401c829e80130a5c004808a800b00a429c83f9073a000401385e3024e00fc00287d110ea01ec19082ad0cca20aa002c53907f2000473683750d3200146528219199e1f32013c0290a720fe401980431cda322c2c78651004e012a021c699194a148c1fc839d0002010c42640338a4600a429c83f9073a0a5c2c78699194a00cc021c37f188a014201fc0791ca21f4201ec00110e9)) (q (ReplayFast.packedGroup 3 0xd400680e901120332006c1491a3a157c155854704ca00d4114825b01da018c706400b805a0012000c0010b6500260008824800f00044494005800208e2001c0010b5e005a000c0010006001414780070fa100062c580008007000c01580008007000c00287fb000600140068003000a00042d481d70cd60aac11a80108003001400180010012002c3fb8e590a9e148c3fd8e41024e0fa401780470eb20a5c20187da801b1ff400387ca801739640028001001a002c2018012801b002400585e3000a00343e4804d04fe1f62006c0050806003400d87d0801b14fc291803b079a0032005c0050002002c02680138f9a) (q (ReplayFast.packedGroup 2 0x1c144800880030054005800505160a3400787cd07d6004c3a983f702be00043eb80110fa100063a980170f6e0004684401785323a1c34a8553055609b200ac00505160a3400587cd07d61f4400a87d7038a05c406d8527003e047200ac00d0009004e201800480230ff4154400d801a000468e400d8556) (ReplayFast.packedGroup 0 0x1000a001c2c486650005001e002800d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18721 : (runProg 6 (evenMask 217) (s18721,get4 s18721 0) p18721).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h48 h64 h74 h78 h86 h91 h96 h103 h106 h110 h112 h120
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s18721 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5164 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1174,Z6791,Z1174,Z1174⟩,⟨Z2414,(R Z7836 u64 64),Z2414,Z2414⟩,Z3498⟩,⟨⟨(R Z303 u39 39),(R (R Z5408 u90 90) u120 120),(R Z303 u39 39),(R Z303 u39 39)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z7031 u110 110),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,(R Z2714 u120 120),Z3860⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z5982,(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u4 Z1828 4),Z7408,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u121 Z2933 121),Z4420⟩,⟨⟨(R (R (R Z911 u66 66) u86 86) u90 90),(R Z6446 u64 64),(R (R (R Z911 u66 66) u86 86) u90 90),(R (R (R Z911 u66 66) u86 86) u90 90)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7567,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R Z3205 u110 110),Z4970⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R (R Z5189 u86 86) u120 120),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),Z6875,(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,(R u48 Z2463 48),Z3633⟩,⟨⟨(R u4 Z347 4),Z5557,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1568,(R Z7198 u110 110),Z1568,Z1568⟩,(R u117 Z2744 117),Z3886⟩,⟨⟨Z721,Z6054,Z721,Z721⟩,⟨(R u53 Z1879 53),Z7435,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2955 57),Z4628⟩,⟨⟨Z966,Z6570,Z966,Z966⟩,⟨Z2196,Z7641,Z2196,Z2196⟩,Z3257,Z5042⟩⟩,⟨⟨⟨(R u4 Z155 4),Z5302,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u91 Z1376 91),Z6929,(R u91 Z1376 91),(R u91 Z1376 91)⟩,Z2576,Z3733⟩,⟨⟨(R Z514 u27 27),(R Z5698 u120 120),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u32 Z1611 32),(R Z7261 u110 110),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u117 Z2784 117),(R Z4136 u86 86)⟩,⟨⟨Z744,Z6214,Z744,Z744⟩,⟨Z1945,(R Z7464 u110 110),Z1945,Z1945⟩,(R u121 (R u91 Z3029 91) 121),Z4704⟩,⟨⟨(R u68 Z1008 68),(R Z6650 u64 64),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2241,(R (R Z7684 u64 64) u110 110),Z2241,Z2241⟩,Z3341,(R (R Z5069 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5359 u90 90) u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1407 32),Z6976,(R u32 Z1407 32),(R u32 Z1407 32)⟩,Z2661,Z3789⟩,⟨⟨(R Z621 u14 14),Z5837,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1736 u42 42),(R Z7303 u110 110),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u117 (R u103 Z2848 103) 117),Z4248⟩,⟨⟨(R u48 (R u32 Z777 32) 48),Z6338,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u103 Z2013 103),(R Z7483 u110 110),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z3097,(R (R Z4917 u86 86) u120 120)⟩,⟨⟨(R u30 Z1087 30),Z6720,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R Z2344 u110 110),Z7730,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3390,(R Z5110 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5171 u86 86),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1179,(R Z6805 u64 64),Z1179,Z1179⟩,⟨(R u103 Z2441 103),(R Z7843 u110 110),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3531⟩,⟨⟨Z310,(R (R Z5412 u90 90) u120 120),Z310,Z310⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z7036 u64 64),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,(R Z2718 u120 120),Z3866⟩,⟨⟨Z708,Z6002,Z708,Z708⟩,⟨(R u4 Z1837 4),Z7417,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u121 Z2938 121),Z4496⟩,⟨⟨(R (R (R Z916 u66 66) u86 86) u90 90),Z6470,(R (R (R Z916 u66 66) u86 86) u90 90),(R (R (R Z916 u66 66) u86 86) u90 90)⟩,⟨(R u121 Z2123 121),(R Z7584 u110 110),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3211,Z4977⟩⟩,⟨⟨⟨Z88,(R Z5196 u90 90),Z88,Z88⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6902,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R u48 Z2472 48),Z3642⟩,⟨⟨(R u68 Z361 68),(R Z5581 u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1591 91),Z7204,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u117 Z2751 117),(R Z4060 u90 90)⟩,⟨⟨Z729,Z6078,Z729,Z729⟩,⟨(R u117 Z1907 117),(R Z7440 u110 110),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 Z2977 121),Z4640⟩,⟨⟨(R u4 Z978 4),Z6602,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2212,(R Z7659 u64 64),Z2212,Z2212⟩,Z3291,Z5046⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5328 u90 90),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u91 Z1381 91),Z6934,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2607,Z3741⟩,⟨⟨(R Z519 u27 27),Z5794,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u32 (R u30 Z1618 30) 32),(R Z7279 u110 110),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,Z2806,(R (R Z4176 u86 86) u120 120)⟩,⟨⟨Z748,Z6234,Z748,Z748⟩,⟨Z1963,Z7471,Z1963,Z1963⟩,(R u121 Z3039 121),(R Z4720 u120 120)⟩,⟨⟨(R u68 Z1015 68),(R Z6670 u64 64),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u48 Z2261 48),(R Z7701 u110 110),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3355,(R (R Z5076 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z5382 u90 90),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1447,(R Z6988 u110 110),Z1447,Z1447⟩,Z2667,Z3808⟩,⟨⟨(R u78 Z628 78),(R Z5859 u120 120),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u106 Z1755 106),Z7337,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R Z2883 u64 64),(R Z4284 u90 90)⟩,⟨⟨Z811,Z6354,Z811,Z811⟩,⟨(R u103 Z2025 103),(R Z7487 u64 64),(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z3101,Z4925⟩,⟨⟨Z1099,(R Z6730 u64 64),Z1099,Z1099⟩,⟨(R u48 Z2350 48),(R Z7790 u64 64),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3427,(R Z5114 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5181 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u32 Z1184 32),(R Z6828 u64 64),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2446,(R Z7848 u64 64),Z2446,Z2446⟩,Z3586⟩,⟨⟨Z328,(R Z5416 u90 90),Z328,Z328⟩,⟨Z1553,(R Z7187 u64 64),Z1553,Z1553⟩,(R u53 Z2729 53),Z3875⟩,⟨⟨Z712,Z6018,Z712,Z712⟩,⟨(R u68 Z1853 68),Z7426,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u121 Z2944 121),Z4512⟩,⟨⟨Z940,Z6486,Z940,Z940⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z7627 u110 110),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,(R Z3235 u64 64),Z5023⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5231 u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u30 Z1299 30),Z6909,(R u30 Z1299 30),(R u30 Z1299 30)⟩,(R (R u48 Z2479 48) u64 64),Z3651⟩,⟨⟨(R u68 Z371 68),(R Z5676 u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1595,Z7235,Z1595,Z1595⟩,(R u53 Z2755 53),Z4092⟩,⟨⟨Z736,(R Z6098 u64 64),Z736,Z736⟩,⟨(R u117 Z1914 117),Z7454,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z3000 57),Z4676⟩,⟨⟨(R u4 Z986 4),Z6618,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2224,(R Z7674 u110 110),Z2224,Z2224⟩,(R (R (R Z3315 u96 96) u112 112) u120 120),Z5050⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5335 u90 90),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u91 Z1388 91),Z6940,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2613,Z3762⟩,⟨⟨(R u4 Z554 4),Z5809,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1659,(R Z7288 u110 110),Z1659,Z1659⟩,(R u53 Z2817 53),Z4200⟩,⟨⟨Z752,Z6302,Z752,Z752⟩,⟨(R Z1974 u110 110),(R Z7475 u110 110),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3072,(R Z4904 u86 86)⟩,⟨⟨(R u53 Z1032 53),(R Z6686 u64 64),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z7708 u110 110),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3373,(R (R (R Z5084 u86 86) u90 90) u120 120)⟩⟩,⟨⟨⟨(R Z249 u14 14),(R Z5389 u90 90),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1485,Z7003,Z1485,Z1485⟩,Z2673,Z3828⟩,⟨⟨(R u78 Z635 78),(R Z5869 u120 120),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1788 u39 39),(R (R Z7394 u64 64) u110 110),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u57 Z2917 57),(R Z4312 u90 90)⟩,⟨⟨(R u65 Z845 65),(R Z6386 u110 110),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 Z2029 103),(R Z7511 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u57 (R u53 Z3122 53) 57),(R Z4940 u90 90)⟩,⟨⟨Z1146,Z6780,Z1146,Z1146⟩,⟨Z2401,(R Z7826 u64 64),Z2401,Z2401⟩,Z3443,(R (R Z5134 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5185 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u32 Z1197 32),(R Z6835 u110 110),(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u48 Z2456 48),Z3613⟩,⟨⟨(R u4 Z340 4),Z5551,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1561 32),Z7191,(R u32 Z1561 32),(R u32 Z1561 32)⟩,(R u117 Z2738 117),Z3882⟩,⟨⟨Z717,Z6038,Z717,Z717⟩,⟨(R u68 Z1860 68),(R Z7430 u110 110),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2948 57),(R Z4608 u120 120)⟩,⟨⟨(R u91 Z952 91),Z6502,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u106 (R u74 Z2182 74) 106),Z7637,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,Z3245,Z5030⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5281 u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z1372 91),(R Z6916 u64 64),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u121 (R u117 Z2544 117) 121),Z3719⟩,⟨⟨(R u68 Z378 68),Z5693,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1599,(R Z7244 u110 110),Z1599,Z1599⟩,(R u53 Z2760 53),Z4112⟩,⟨⟨Z740,Z6186,Z740,Z740⟩,⟨Z1935,Z7458,Z1935,Z1935⟩,(R u57 Z3011 57),Z4688⟩,⟨⟨(R u68 Z999 68),Z6634,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2235,Z7679,Z2235,Z2235⟩,Z3323,(R Z5059 u86 86)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5339 u90 90),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u91 Z1392 91),(R Z6945 u64 64),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2649,Z3780⟩,⟨⟨(R u4 Z566 4),Z5827,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1706,Z7293,Z1706,Z1706⟩,(R u117 (R u103 Z2844 103) 117),Z4236⟩,⟨⟨(R u32 Z764 32),Z6322,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u103 Z2008 103),(R Z7479 u110 110),(R u103 Z2008 103),(R u103 Z2008 103)⟩,Z3084,(R Z4912 u86 86)⟩,⟨⟨(R u117 Z1065 117),(R Z6706 u64 64),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2318,(R Z7722 u64 64),Z2318,Z2318⟩,Z3382,(R Z5103 u86 86)⟩⟩,⟨⟨⟨(R u78 Z269 78),(R Z5396 u90 90),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R Z1497 u94 94),(R Z7021 u64 64),(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2684,Z3837⟩,⟨⟨(R u78 (R u74 Z679 74) 78),Z5966,(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨Z1815,Z7400,Z1815,Z1815⟩,(R u57 Z2926 57),Z4400⟩,⟨⟨Z882,Z6422,Z882,Z882⟩,⟨(R u103 Z2060 103),(R Z7556 u64 64),(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u121 (R u117 Z3148 117) 121),(R (R Z4948 u90 90) u120 120)⟩,⟨⟨Z1157,Z6786,Z1157,Z1157⟩,⟨(R u48 Z2407 48),(R Z7832 u64 64),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3488,(R Z5159 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5166 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1176,Z6795,Z1176,Z1176⟩,⟨Z2417,(R Z7837 u110 110),Z2417,Z2417⟩,Z3501⟩,⟨⟨(R Z304 u39 39),(R Z5409 u90 90),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z7032 u110 110),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,(R Z2715 u120 120),Z3861⟩,⟨⟨Z705,Z5986,Z705,Z705⟩,⟨(R u4 Z1831 4),Z7409,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u121 Z2934 121),Z4484⟩,⟨⟨(R (R Z913 u66 66) u86 86),Z6450,(R (R Z913 u66 66) u86 86),(R (R Z913 u66 66) u86 86)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7572,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R Z3206 u94 94),Z4971⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5191 u86 86),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z6878 u110 110),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,(R u48 Z2465 48),Z3635⟩,⟨⟨(R u4 Z351 4),Z5558,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1569,Z7199,Z1569,Z1569⟩,(R u117 Z2745 117),Z3954⟩,⟨⟨Z722,Z6058,Z722,Z722⟩,⟨(R u117 (R u103 Z1900 103) 117),Z7436,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u121 Z2973 121),Z4629⟩,⟨⟨Z970,Z6582,Z970,Z970⟩,⟨Z2198,(R Z7642 u64 64),Z2198,Z2198⟩,Z3258,(R Z5043 u120 120)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5307 u120 120),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u91 Z1377 91),(R Z6931 u64 64),(R u91 Z1377 91),(R u91 Z1377 91)⟩,Z2581,Z3735⟩,⟨⟨Z515,Z5699,Z515,Z515⟩,⟨(R u32 Z1612 32),Z7266,(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u117 Z2785 117),(R Z4168 u86 86)⟩,⟨⟨Z745,(R Z6218 u110 110),Z745,Z745⟩,⟨Z1948,Z7465,Z1948,Z1948⟩,(R u121 Z3036 121),Z4708⟩,⟨⟨(R u68 Z1010 68),Z6654,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2242,Z7685,Z2242,Z2242⟩,Z3351,(R Z5071 u86 86)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5360 u90 90),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1418 u27 27),Z6979,(R Z1418 u27 27),(R Z1418 u27 27)⟩,Z2663,Z3801⟩,⟨⟨(R Z622 u14 14),Z5854,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R Z1738 u42 42),Z7304,(R Z1738 u42 42),(R Z1738 u42 42)⟩,Z2878,Z4252⟩,⟨⟨(R u48 (R u32 Z778 32) 48),Z6342,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u103 Z2018 103),(R Z7484 u110 110),(R u103 Z2018 103),(R u103 Z2018 103)⟩,Z3098,(R Z4918 u86 86)⟩,⟨⟨Z1088,Z6722,Z1088,Z1088⟩,⟨(R Z2345 u110 110),Z7782,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3422,(R (R Z5111 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5178 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1180,Z6818,Z1180,Z1180⟩,⟨(R u103 Z2442 103),(R Z7844 u110 110),(R u103 Z2442 103),(R u103 Z2442 103)⟩,Z3536⟩,⟨⟨Z321,(R (R Z5413 u90 90) u120 120),Z321,Z321⟩,⟨(R u32 (R u30 Z1513 30) 32),Z7173,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,(R u53 Z2721 53),Z3868⟩,⟨⟨Z709,Z6006,Z709,Z709⟩,⟨(R u4 Z1838 4),Z7421,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u121 Z2939 121),(R Z4500 u120 120)⟩,⟨⟨Z917,Z6474,Z917,Z917⟩,⟨(R u121 Z2126 121),Z7586,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3232 u64 64),Z4994⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5204 u90 90) u120 120),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6905,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R (R u48 Z2475 48) u64 64),Z3644⟩,⟨⟨(R u68 Z365 68),(R Z5582 u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1592 91),(R Z7226 u64 64),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u117 Z2752 117),Z4068⟩,⟨⟨Z733,Z6082,Z733,Z733⟩,⟨(R u117 (R u103 Z1909 103) 117),Z7441,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u121 (R u106 Z2978 106) 121),Z4644⟩,⟨⟨(R u4 Z980 4),Z6606,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2219,(R Z7666 u64 64),Z2219,Z2219⟩,(R (R Z3311 u112 112) u120 120),(R Z5047 u120 120)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5331 u90 90),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u91 Z1384 91),Z6935,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2608,Z3756⟩,⟨⟨(R u91 Z538 91),Z5795,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z7282 u64 64),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,(R u53 Z2807 53),(R Z4184 u86 86)⟩,⟨⟨Z749,Z6262,Z749,Z749⟩,⟨Z1966,Z7472,Z1966,Z1966⟩,(R u121 (R u91 Z3040 91) 121),Z4724⟩,⟨⟨(R u68 Z1016 68),(R Z6674 u110 110),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2266 u42 42),Z7703,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3357,(R (R Z5079 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z5385 u90 90),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u30 Z1450 30),Z6989,(R u30 Z1450 30),(R u30 Z1450 30)⟩,Z2668,Z3823⟩,⟨⟨(R u78 Z629 78),Z5861,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1761 u66 66),(R Z7342 u64 64),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R Z2884 u64 64),(R Z4293 u90 90)⟩,⟨⟨(R u1 Z814 1),Z6370,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z2026 103),(R Z7488 u64 64),(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z3102,Z4928⟩,⟨⟨Z1129,Z6749,Z1129,Z1129⟩,⟨(R u48 Z2351 48),(R (R Z7793 u64 64) u110 110),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3428,(R Z5129 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5182 u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1186,Z6831,Z1186,Z1186⟩,⟨(R u103 Z2447 103),(R (R Z7850 u64 64) u110 110),(R u103 Z2447 103),(R u103 Z2447 103)⟩,Z3591⟩,⟨⟨Z334,(R Z5417 u90 90),Z334,Z334⟩,⟨(R u32 Z1555 32),Z7188,(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u53 Z2735 53),Z3878⟩,⟨⟨Z713,Z6022,Z713,Z713⟩,⟨(R u68 Z1854 68),Z7427,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u121 Z2945 121),Z4592⟩,⟨⟨(R Z941 u27 27),(R Z6490 u64 64),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u106 Z2176 106),(R Z7628 u110 110),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3237,Z5024⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5250,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u91 Z1368 91),Z6911,(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R u57 (R u53 Z2512 53) 57),Z3675⟩,⟨⟨(R u68 Z372 68),Z5681,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1596 91),(R Z7237 u64 64),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u53 Z2756 53),Z4100⟩,⟨⟨Z737,(R Z6100 u64 64),Z737,Z737⟩,⟨(R u117 Z1917 117),Z7455,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z3001 57),(R Z4680 u120 120)⟩,⟨⟨(R u4 Z987 4),Z6622,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2228,Z7675,Z2228,Z2228⟩,(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z5051 u120 120)⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R Z5336 u90 90) u120 120),(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨(R u91 Z1389 91),(R Z6942 u110 110),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2623,Z3763⟩,⟨⟨(R u4 Z555 4),(R Z5811 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u1 Z1663 1),(R (R Z7289 u64 64) u110 110),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2819 53),Z4220⟩,⟨⟨Z753,Z6306,Z753,Z753⟩,⟨(R Z1975 u110 110),Z7476,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R Z3073 u64 64),(R (R Z4905 u86 86) u90 90)⟩,⟨⟨(R u53 Z1038 53),(R Z6694 u110 110),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2295,Z7710,Z2295,Z2295⟩,Z3375,(R (R Z5085 u86 86) u90 90)⟩⟩,⟨⟨⟨(R Z250 u14 14),(R Z5391 u90 90),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1487,(R Z7005 u110 110),Z1487,Z1487⟩,Z2677,Z3829⟩,⟨⟨Z639,(R Z5870 u120 120),Z639,Z639⟩,⟨Z1789,(R Z7397 u64 64),Z1789,Z1789⟩,(R u57 Z2918 57),Z4376⟩,⟨⟨(R u65 Z854 65),Z6394,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2030,Z7516,Z2030,Z2030⟩,(R u57 (R u53 Z3123 53) 57),(R Z4943 u90 90)⟩,⟨⟨Z1151,Z6781,Z1151,Z1151⟩,⟨(R u48 Z2402 48),(R Z7828 u110 110),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3445,(R Z5136 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5186 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u32 Z1202 32),Z6837,(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R u48 Z2458 48),Z3619⟩,⟨⟨(R u4 Z341 4),Z5553,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1562 32),Z7193,(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u117 Z2740 117),Z3883⟩,⟨⟨Z718,Z6042,Z718,Z718⟩,⟨(R u68 Z1862 68),Z7431,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u57 Z2950 57),Z4612⟩,⟨⟨(R u91 Z954 91),Z6514,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R (R u106 Z2183 106) u110 110),Z7638,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,Z3246,Z5033⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5288 u120 120),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u91 Z1373 91),Z6917,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u121 (R u117 Z2550 117) 121),Z3722⟩,⟨⟨(R u68 Z379 68),(R Z5694 u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1603 u96 96),Z7245,(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u53 Z2761 53),Z4116⟩,⟨⟨Z741,Z6190,Z741,Z741⟩,⟨Z1937,(R Z7460 u64 64),Z1937,Z1937⟩,(R u121 Z3026 121),Z4692⟩,⟨⟨(R u68 Z1002 68),(R Z6638 u110 110),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2236,(R Z7681 u64 64),Z2236,Z2236⟩,Z3331,(R Z5061 u86 86)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5354 u90 90),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u91 Z1393 91),(R Z6958 u64 64),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2658,Z3782⟩,⟨⟨Z599,(R Z5832 u120 120),Z599,Z599⟩,⟨Z1712,Z7296,Z1712,Z1712⟩,(R u117 Z2845 117),(R Z4240 u120 120)⟩,⟨⟨(R u32 Z766 32),Z6326,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u103 Z2010 103),Z7480,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z3088,(R Z4913 u86 86)⟩,⟨⟨(R u117 Z1067 117),(R Z6710 u64 64),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2319,Z7724,Z2319,Z2319⟩,Z3384,(R Z5106 u86 86)⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u86 86),(R (R Z5404 u90 90) u120 120),(R (R Z277 u66 66) u86 86),(R (R Z277 u66 66) u86 86)⟩,⟨(R Z1498 u94 94),(R Z7023 u110 110),(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2694,Z3854⟩,⟨⟨(R u78 Z680 78),Z5970,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u4 Z1822 4),Z7403,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u57 Z2928 57),(R Z4408 u120 120)⟩,⟨⟨Z885,Z6430,Z885,Z885⟩,⟨(R (R Z2082 u112 112) u120 120),Z7558,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,(R u121 (R u117 Z3149 117) 121),(R Z4949 u90 90)⟩,⟨⟨Z1160,Z6787,Z1160,Z1160⟩,⟨(R u48 Z2408 48),(R Z7833 u110 110),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3489,(R (R Z5161 u86 86) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5168 u86 86) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1177,Z6798,Z1177,Z1177⟩,⟨Z2420,(R Z7838 u110 110),Z2420,Z2420⟩,Z3503⟩,⟨⟨(R Z306 u39 39),(R Z5410 u90 90),(R Z306 u39 39),(R Z306 u39 39)⟩,⟨(R u30 Z1505 30),(R (R Z7033 u64 64) u110 110),(R u30 Z1505 30),(R u30 Z1505 30)⟩,Z2716,Z3862⟩,⟨⟨Z706,Z5994,Z706,Z706⟩,⟨(R u4 Z1834 4),Z7412,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u121 Z2936 121),Z4492⟩,⟨⟨(R (R Z914 u66 66) u90 90),Z6462,(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7576,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R (R Z3207 u94 94) u110 110),Z4973⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5192 u86 86),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R Z6880 u64 64) u110 110),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,(R u48 Z2467 48),Z3639⟩,⟨⟨(R u4 Z352 4),(R Z5562 u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1573,Z7200,Z1573,Z1573⟩,(R u117 Z2747 117),(R Z4052 u86 86)⟩,⟨⟨Z723,Z6070,Z723,Z723⟩,⟨(R u117 Z1903 117),Z7438,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2974 121),Z4632⟩,⟨⟨(R u4 Z973 4),Z6594,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2207,Z7655,Z2207,Z2207⟩,Z3259,Z5044⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5308 u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u91 Z1378 91),Z6932,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2582,Z3738⟩,⟨⟨(R Z517 u27 27),(R Z5702 u120 120),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u32 Z1614 32),Z7270,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u117 Z2787 117),(R Z4169 u86 86)⟩,⟨⟨Z746,Z6222,Z746,Z746⟩,⟨Z1949,Z7466,Z1949,Z1949⟩,(R u121 Z3037 121),(R Z4712 u120 120)⟩,⟨⟨(R u68 Z1012 68),(R Z6658 u110 110),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u48 Z2248 48),(R Z7686 u64 64),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3352,(R Z5072 u86 86)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5361 u90 90),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u91 Z1429 91),(R Z6981 u64 64),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2665,Z3803⟩,⟨⟨(R Z623 u14 14),Z5856,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u106 Z1743 106),(R Z7306 u64 64),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R Z2880 u64 64),(R Z4268 u90 90)⟩,⟨⟨(R u78 Z786 78),(R Z6346 u64 64),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u103 Z2021 103),(R (R Z7485 u64 64) u110 110),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z3099,(R Z4919 u86 86)⟩,⟨⟨(R u30 Z1090 30),Z6725,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R Z2346 u110 110),(R Z7783 u110 110),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3424,(R Z5112 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5179 u86 86) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1181,Z6820,Z1181,Z1181⟩,⟨(R u103 Z2444 103),(R (R Z7845 u64 64) u110 110),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3540⟩,⟨⟨(R u103 Z323 103),(R (R Z5414 u90 90) u120 120),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u32 (R u30 Z1515 30) 32),Z7179,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,(R u53 Z2724 53),Z3873⟩,⟨⟨Z710,Z6010,Z710,Z710⟩,⟨(R u68 Z1848 68),Z7423,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u121 Z2942 121),Z4504⟩,⟨⟨Z924,(R Z6478 u110 110),Z924,Z924⟩,⟨(R u106 Z2164 106),(R Z7587 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R Z3233 u64 64),Z5000⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5205 u90 90),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u121 Z1279 121),Z6906,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R u48 Z2477 48) u64 64),Z3647⟩,⟨⟨(R u68 Z366 68),Z5585,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1593,Z7227,Z1593,Z1593⟩,Z2753,Z4076⟩,⟨⟨Z734,(R Z6086 u110 110),Z734,Z734⟩,⟨(R u117 (R u103 Z1911 103) 117),Z7442,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u121 (R u106 Z2980 106) 121),Z4648⟩,⟨⟨(R u4 Z982 4),Z6610,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2220,(R Z7672 u64 64),Z2220,Z2220⟩,(R (R Z3313 u96 96) u112 112),Z5048⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5332 u90 90),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u91 Z1386 91),Z6937,(R u91 Z1386 91),(R u91 Z1386 91)⟩,Z2610,Z3758⟩,⟨⟨(R (R Z541 u73 73) u76 76),Z5802,(R (R Z541 u73 73) u76 76),(R (R Z541 u73 73) u76 76)⟩,⟨(R u32 Z1623 32),(R Z7286 u64 64),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u53 Z2808 53),(R Z4188 u86 86)⟩,⟨⟨Z750,Z6294,Z750,Z750⟩,⟨(R Z1971 u110 110),(R Z7473 u64 64),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u121 (R u91 Z3041 91) 121),Z4727⟩,⟨⟨Z1018,Z6678,Z1018,Z1018⟩,⟨(R u106 Z2271 106),(R Z7704 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3359,(R (R Z5080 u86 86) u90 90)⟩⟩,⟨⟨⟨Z225,(R (R Z5386 u90 90) u120 120),Z225,Z225⟩,⟨Z1473,Z6990,Z1473,Z1473⟩,Z2671,Z3826⟩,⟨⟨(R u78 Z633 78),(R Z5863 u120 120),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1765,(R Z7349 u110 110),Z1765,Z1765⟩,(R Z2885 u64 64),(R (R Z4300 u90 90) u120 120)⟩,⟨⟨(R u65 Z840 65),Z6374,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z2027 103),Z7501,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u57 (R u53 Z3110 53) 57),(R Z4933 u120 120)⟩,⟨⟨Z1134,Z6753,Z1134,Z1134⟩,⟨Z2356,(R Z7807 u64 64),Z2356,Z2356⟩,Z3430,(R Z5130 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5183 u86 86) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u32 Z1190 32),Z6832,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2450 u112 112),(R (R Z7851 u64 64) u110 110),(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3595⟩,⟨⟨(R u4 Z335 4),Z5524,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1556 32),Z7189,(R u32 Z1556 32),(R u32 Z1556 32)⟩,(R u53 Z2736 53),Z3880⟩,⟨⟨Z714,(R Z6026 u64 64),Z714,Z714⟩,⟨(R u68 Z1857 68),Z7428,(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2946,Z4600⟩,⟨⟨(R Z942 u27 27),(R Z6492 u64 64),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u106 (R u74 Z2177 74) 106),(R Z7631 u64 64),(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,Z3243,(R Z5025 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5254 u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z1369 91),(R Z6913 u110 110),(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R u57 (R u53 Z2518 53) 57),Z3677⟩,⟨⟨(R u68 Z373 68),Z5682,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1597 91),Z7240,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u53 Z2757 53),Z4104⟩,⟨⟨Z738,Z6170,Z738,Z738⟩,⟨Z1924,Z7456,Z1924,Z1924⟩,(R u57 Z3002 57),Z4683⟩,⟨⟨(R u4 Z989 4),(R Z6626 u64 64),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2230,(R Z7677 u64 64),Z2230,Z2230⟩,Z3317,Z5055⟩⟩,⟨⟨⟨Z175,(R Z5337 u90 90),Z175,Z175⟩,⟨(R u91 Z1390 91),Z6943,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2634,Z3775⟩,⟨⟨(R u4 Z563 4),(R Z5812 u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u65 Z1689 65),(R Z7291 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2821 53),Z4224⟩,⟨⟨Z757,Z6314,Z757,Z757⟩,⟨(R Z1976 u110 110),Z7477,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R Z3074 u64 64),(R Z4907 u86 86)⟩,⟨⟨(R u117 Z1062 117),(R (R Z6698 u64 64) u110 110),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2299,(R Z7719 u110 110),Z2299,Z2299⟩,Z3376,(R (R Z5086 u86 86) u90 90)⟩⟩,⟨⟨⟨(R Z254 u14 14),(R (R Z5393 u90 90) u120 120),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1495 u94 94),(R Z7008 u64 64),(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2678,Z3830⟩,⟨⟨Z645,Z5954,Z645,Z645⟩,⟨(R u103 Z1803 103),Z7398,(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u57 Z2921 57),Z4388⟩,⟨⟨Z864,(R Z6398 u64 64),Z864,Z864⟩,⟨(R u48 Z2044 48),(R Z7518 u110 110),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u121 (R u117 Z3136 117) 121),(R Z4946 u90 90)⟩,⟨⟨Z1153,Z6782,Z1153,Z1153⟩,⟨(R u48 Z2404 48),(R (R Z7829 u64 64) u110 110),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3446,(R Z5137 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5187 u86 86) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z6862 u64 64),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,(R u48 Z2459 48),Z3620⟩,⟨⟨(R u4 Z345 4),(R Z5555 u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1563 32),Z7194,(R u32 Z1563 32),(R u32 Z1563 32)⟩,(R u117 Z2741 117),Z3884⟩,⟨⟨Z719,Z6046,Z719,Z719⟩,⟨(R u68 Z1863 68),Z7432,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u57 Z2951 57),Z4616⟩,⟨⟨(R u91 Z958 91),(R Z6518 u110 110),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2189,(R Z7639 u110 110),Z2189,Z2189⟩,Z3247,Z5034⟩⟩,⟨⟨⟨(R u4 Z153 4),Z5298,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u91 Z1374 91),Z6923,(R u91 Z1374 91),(R u91 Z1374 91)⟩,(R u121 (R u117 Z2551 117) 121),Z3725⟩,⟨⟨(R u1 Z398 1),Z5695,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 (R u30 Z1607 30) 32),Z7246,(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,(R u53 Z2762 53),(R Z4124 u86 86)⟩,⟨⟨Z742,Z6202,Z742,Z742⟩,⟨Z1939,Z7461,Z1939,Z1939⟩,(R u121 Z3027 121),Z4700⟩,⟨⟨(R u68 Z1004 68),Z6642,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2238,(R Z7682 u110 110),Z2238,Z2238⟩,Z3337,(R Z5065 u86 86)⟩⟩,⟨⟨⟨(R u1 Z188 1),(R Z5355 u90 90),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1394,(R Z6970 u64 64),Z1394,Z1394⟩,Z2659,Z3784⟩,⟨⟨Z615,(R Z5834 u120 120),Z615,Z615⟩,⟨(R Z1734 u42 42),Z7298,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u117 (R u103 Z2846 103) 117),Z4243⟩,⟨⟨(R u48 Z767 48),Z6330,(R u48 Z767 48),(R u48 Z767 48)⟩,⟨(R u103 Z2011 103),Z7481,(R u103 Z2011 103),(R u103 Z2011 103)⟩,Z3095,(R Z4915 u86 86)⟩,⟨⟨(R u117 Z1069 117),Z6716,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2321,Z7725,Z2321,Z2321⟩,Z3385,(R Z5107 u86 86)⟩⟩,⟨⟨⟨Z281,(R Z5405 u90 90),Z281,Z281⟩,⟨Z1499,(R Z7026 u64 64),Z1499,Z1499⟩,Z2701,Z3858⟩,⟨⟨(R u78 (R u74 Z683 74) 78),Z5974,(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨(R u4 Z1825 4),Z7405,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 Z2929 57),Z4412⟩,⟨⟨Z887,(R Z6434 u110 110),Z887,Z887⟩,⟨Z2083,(R Z7561 u110 110),Z2083,Z2083⟩,Z3158,(R Z4951 u90 90)⟩,⟨⟨Z1161,(R Z6789 u110 110),Z1161,Z1161⟩,⟨(R u48 Z2411 48),Z7834,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3493,(R Z5162 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5170 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1178,Z6800,Z1178,Z1178⟩,⟨(R u103 Z2438 103),(R (R Z7839 u64 64) u110 110),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3505⟩,⟨⟨(R Z307 u39 39),(R Z5411 u90 90),(R Z307 u39 39),(R Z307 u39 39)⟩,⟨(R u30 Z1509 30),(R Z7035 u64 64),(R u30 Z1509 30),(R u30 Z1509 30)⟩,(R Z2717 u120 120),Z3863⟩,⟨⟨Z707,Z5998,Z707,Z707⟩,⟨(R u4 Z1836 4),Z7415,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u121 Z2937 121),Z4493⟩,⟨⟨(R (R (R Z915 u66 66) u86 86) u90 90),Z6466,(R (R (R Z915 u66 66) u86 86) u90 90),(R (R (R Z915 u66 66) u86 86) u90 90)⟩,⟨(R u121 Z2121 121),(R Z7577 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z3209 u94 94) u110 110),(R Z4975 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5194 u90 90),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u57 Z1242 57),Z6901,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u48 Z2469 48),Z3641⟩,⟨⟨(R u4 Z353 4),Z5575,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1590 91),(R Z7201 u64 64),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u117 Z2748 117),Z4056⟩,⟨⟨Z728,Z6074,Z728,Z728⟩,⟨(R u117 Z1905 117),Z7439,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 (R u106 Z2975 106) 121),(R Z4636 u120 120)⟩,⟨⟨(R u4 Z976 4),(R Z6598 u64 64),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2210,(R Z7656 u110 110),Z2210,Z2210⟩,Z3263,Z5045⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5309 u120 120),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u91 Z1379 91),Z6933,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2585,Z3739⟩,⟨⟨(R Z518 u27 27),Z5706,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z7277 u64 64),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,(R (R Z2805 u86 86) u120 120),(R Z4172 u86 86)⟩,⟨⟨Z747,Z6226,Z747,Z747⟩,⟨Z1954,Z7468,Z1954,Z1954⟩,(R u121 (R u91 Z3038 91) 121),(R Z4716 u120 120)⟩,⟨⟨(R u68 Z1013 68),Z6666,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u48 Z2259 48),(R Z7687 u64 64),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3353,(R (R Z5074 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z5362 u90 90),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6984,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,Z2666,Z3806⟩,⟨⟨(R u78 Z627 78),(R Z5857 u120 120),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u106 Z1746 106),Z7334,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R Z2881 u64 64),(R Z4280 u90 90)⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),Z6350,(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨(R u103 Z2024 103),Z7486,(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z3100,(R Z4920 u86 86)⟩,⟨⟨(R u30 Z1093 30),Z6728,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2347,(R Z7787 u110 110),Z2347,Z2347⟩,Z3425,(R Z5113 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5180 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1182,Z6823,Z1182,Z1182⟩,⟨(R u103 Z2445 103),(R Z7847 u64 64),(R u103 Z2445 103),(R u103 Z2445 103)⟩,Z3585⟩,⟨⟨(R u103 Z327 103),(R Z5415 u90 90),(R u103 Z327 103),(R u103 Z327 103)⟩,⟨(R u30 Z1518 30),Z7185,(R u30 Z1518 30),(R u30 Z1518 30)⟩,(R u53 Z2728 53),Z3874⟩,⟨⟨Z711,(R Z6014 u110 110),Z711,Z711⟩,⟨(R u68 Z1851 68),Z7425,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u121 Z2943 121),Z4508⟩,⟨⟨(R Z938 u27 27),Z6482,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u106 (R u74 Z2166 74) 106),(R Z7626 u64 64),(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,(R Z3234 u64 64),Z5021⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5207 u90 90),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u30 Z1293 30),Z6908,(R u30 Z1293 30),(R u30 Z1293 30)⟩,(R (R u48 Z2478 48) u64 64),Z3649⟩,⟨⟨(R u68 Z367 68),Z5586,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1594,Z7232,Z1594,Z1594⟩,(R u53 Z2754 53),Z4088⟩,⟨⟨Z735,Z6094,Z735,Z735⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z7443 u64 64),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,Z2999,Z4673⟩,⟨⟨(R u4 Z984 4),(R Z6614 u110 110),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2222,Z7673,Z2222,Z2222⟩,(R (R (R Z3314 u96 96) u112 112) u120 120),Z5049⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5334 u90 90),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u91 Z1387 91),Z6938,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2611,Z3759⟩,⟨⟨(R u4 Z551 4),Z5808,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z7287 u110 110),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,(R u53 Z2810 53),(R Z4192 u90 90)⟩,⟨⟨Z751,Z6298,Z751,Z751⟩,⟨(R Z1972 u110 110),Z7474,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3052,Z4732⟩,⟨⟨(R u53 Z1027 53),Z6682,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u106 Z2282 106),Z7706,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3372,(R (R Z5082 u86 86) u90 90)⟩⟩,⟨⟨⟨Z228,(R Z5387 u90 90),Z228,Z228⟩,⟨Z1484,(R Z6991 u64 64),Z1484,Z1484⟩,Z2672,Z3827⟩,⟨⟨(R u78 Z634 78),Z5867,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1787 u39 39),(R Z7387 u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u57 Z2914 57),(R Z4304 u90 90)⟩,⟨⟨(R u65 Z843 65),Z6382,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z2028 103),Z7510,(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u57 (R u53 Z3116 53) 57),(R Z4938 u90 90)⟩,⟨⟨Z1135,Z6779,Z1135,Z1135⟩,⟨(R u48 Z2362 48),(R (R Z7814 u64 64) u110 110),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3441,(R Z5132 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5184 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u32 Z1191 32),Z6833,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u48 Z2455 48),(R Z7852 u64 64),(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3596⟩,⟨⟨(R u4 Z339 4),Z5530,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1557 32),Z7190,(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u117 Z2737 117),Z3881⟩,⟨⟨Z716,Z6034,Z716,Z716⟩,⟨(R u68 Z1859 68),Z7429,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z2947 57),Z4604⟩,⟨⟨(R u91 Z948 91),Z6498,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u106 (R u74 Z2178 74) 106),Z7635,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,Z3244,Z5028⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5256,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z1370 91),Z6914,(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u121 (R u117 Z2538 117) 121),Z3716⟩,⟨⟨(R u68 Z377 68),Z5686,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1598 91),Z7242,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u53 Z2758 53),(R Z4108 u120 120)⟩,⟨⟨Z739,Z6174,Z739,Z739⟩,⟨Z1928,(R Z7457 u110 110),Z1928,Z1928⟩,(R u57 Z3010 57),Z4684⟩,⟨⟨(R u4 Z990 4),Z6630,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2233,(R Z7678 u110 110),Z2233,Z2233⟩,Z3319,(R (R Z5057 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5338 u90 90),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u91 Z1391 91),Z6944,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2635,Z3776⟩,⟨⟨(R u4 Z564 4),Z5816,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1700 65),(R Z7292 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2843 117),Z4232⟩,⟨⟨Z758,Z6318,Z758,Z758⟩,⟨(R u103 Z2005 103),(R Z7478 u64 64),(R u103 Z2005 103),(R u103 Z2005 103)⟩,(R Z3075 u64 64),(R Z4909 u86 86)⟩,⟨⟨(R u117 Z1064 117),Z6702,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2316,Z7721,Z2316,Z2316⟩,Z3380,(R (R Z5087 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u78 Z263 78),(R Z5394 u90 90),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1496 u94 94),(R Z7015 u64 64),(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2679,Z3833⟩,⟨⟨(R Z651 u73 73),Z5962,(R Z651 u73 73),(R Z651 u73 73)⟩,⟨(R u103 Z1808 103),Z7399,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u57 Z2922 57),Z4392⟩,⟨⟨Z871,Z6418,Z871,Z871⟩,⟨(R u48 Z2050 48),Z7520,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u121 (R u117 Z3142 117) 121),(R Z4947 u90 90)⟩,⟨⟨Z1154,Z6785,Z1154,Z1154⟩,⟨(R u48 Z2405 48),(R Z7831 u64 64),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3465,(R Z5157 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5188 u86 86) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z6873 u64 64),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,(R u48 Z2461 48),Z3632⟩,⟨⟨(R u4 Z346 4),Z5556,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1567,Z7196,Z1567,Z1567⟩,(R u117 Z2742 117),Z3885⟩,⟨⟨Z720,Z6050,Z720,Z720⟩,⟨(R u68 Z1864 68),(R Z7433 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z2953 57),Z4620⟩,⟨⟨(R u91 Z961 91),(R Z6530 u64 64),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2194,Z7640,Z2194,Z2194⟩,Z3256,Z5035⟩⟩,⟨⟨⟨(R u4 Z154 4),Z5301,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u91 Z1375 91),(R Z6928 u110 110),(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2560,Z3726⟩,⟨⟨Z493,Z5696,Z493,Z493⟩,⟨(R u32 (R u30 Z1609 30) 32),Z7259,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,(R u53 Z2763 53),(R (R Z4128 u86 86) u90 90)⟩,⟨⟨Z743,Z6206,Z743,Z743⟩,⟨Z1942,Z7462,Z1942,Z1942⟩,(R u121 Z3028 121),Z4701⟩,⟨⟨(R u68 Z1006 68),Z6646,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2239,(R Z7683 u110 110),Z2239,Z2239⟩,Z3339,(R Z5067 u86 86)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5357 u90 90),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1406 32),Z6973,(R u32 Z1406 32),(R u32 Z1406 32)⟩,Z2660,Z3787⟩,⟨⟨(R Z620 u14 14),Z5836,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1735,Z7301,Z1735,Z1735⟩,(R u117 Z2847 117),Z4244⟩,⟨⟨(R u48 (R u32 Z768 32) 48),(R Z6334 u110 110),(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨(R u103 Z2012 103),(R Z7482 u64 64),(R u103 Z2012 103),(R u103 Z2012 103)⟩,Z3096,(R Z4916 u86 86)⟩,⟨⟨(R Z1070 u86 86),Z6719,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2342 u110 110),(R Z7728 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3386,(R Z5109 u86 86)⟩⟩,⟨⟨⟨Z302,(R Z5406 u90 90),Z302,Z302⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z7030 u64 64),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,(R Z2713 u120 120),Z3859⟩,⟨⟨(R u78 (R u74 Z689 74) 78),Z5978,(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨(R u4 Z1827 4),(R Z7407 u110 110),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u121 Z2932 121),Z4416⟩,⟨⟨Z888,Z6442,Z888,Z888⟩,⟨(R u57 Z2095 57),(R Z7562 u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3179 u64 64),Z4967⟩,⟨⟨Z1163,Z6790,Z1163,Z1163⟩,⟨Z2413,Z7835,Z2413,Z2413⟩,Z3495,(R Z5163 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18721 ok18721)
