import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s41823 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277089) (lf 8560081975002093977638) (lf 90117)) (node (lf 1368103) (lf 1080981567239487574) (lf 1368103) (lf 1368103)) (node (lf 127008023044291) (lf 8855401037858544992332) (lf 127008023044291) (lf 127008023044291)) (node (lf 843875) (lf 84671790792716) (lf 843875) (lf 843875))) (node (node (lf 1384601) (lf 3424599) (lf 14898937916) (lf 1384601)) (node (lf 90673421238059478307651596) (lf 1026915279751790636) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707800064226900869260) (lf 1022439170599796748) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136905372803273) (lf 96766553096206) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1812127763) (lf 9060139013) (lf 1812127763) (lf 1812127763)) (node (lf 8855234388183685070992) (lf 8412634127599762243630) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5973368901) (lf 1022408385615937568) (lf 5973368901) (lf 5973368901)) (node (lf 1958063) (lf 7231817313704694988822) (lf 1958063) (lf 1958063))) (node (node (lf 14832328853) (lf 1116991672560844852) (lf 14832328853) (lf 14832328853)) (node (lf 1414163272302936090) (lf 1008908577555300406) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 52232909840411) (lf 124809468690492) (lf 52232909840411) (lf 52232909840411)) (node (lf 66527500640313) (lf 972881983452151834) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1335431) (lf 3244337) (lf 122056931524646) (lf 1335431)) (node (lf 1035920284480454790) (lf 1026943869403299936) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564270279) (lf 9150666036628746534988) (lf 14564270279) (lf 14564270279)) (node (lf 134705543946405) (lf 101164465455116) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 13624369291) (lf 3514795) (lf 7969930296323065118788) (lf 13624369291)) (node (lf 11142328842871013457958) (lf 8855355984270085161004) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 16040845511) (lf 1044959917650018318) (lf 16040845511) (lf 16040845511)) (node (lf 811051) (lf 108861181181966) (lf 811051) (lf 811051))) (node (node (lf 810731505810817156) (lf 981879282806915079) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538661834773) (lf 8855446057362144362542) (lf 33538661834773) (lf 33538661834773)) (node (lf 103367511432038389123694614) (lf 1022413883442593828) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1085498367919587504) (lf 6494001593950499291158) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 6375612431) (lf 125353386082358) (lf 6375612431) (lf 6375612431)) (node (lf 1423171021246464044) (lf 1080981565829988406) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9224371956382669815962) (lf 15235317828) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1121531562716496056) (lf 7969822190140798730272) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1351813) (lf 3391803) (lf 122057602613296) (lf 1351813)) (node (lf 12416524455) (lf 1117018060974129252) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 8855446081551400173658) (lf 13758980235) (lf 13758980235)) (node (lf 8781695141208057757862) (lf 6789077437138304417806) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1171471) (lf 3457387) (lf 8560262142076933308496) (lf 1171471)) (node (lf 131404458745999) (lf 8486529189186280128556) (lf 131404458745999) (lf 131404458745999)) (node (lf 12396644407632368042000) (lf 15234924564) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1663147) (lf 6789122476433113088020) (lf 1663147) (lf 1663147))) (node (node (lf 5972893719) (lf 918829990555516974) (lf 5972893719) (lf 5972893719)) (node (lf 1098979476296319124) (lf 7896044232040197341236) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8191327264458147414166) (lf 1022431475763118118) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007219) (lf 936853186164686870) (lf 2007219) (lf 2007219))) (node (node (lf 15100813465) (lf 1008908577555300357) (lf 15100813465) (lf 15100813465)) (node (lf 13624713411) (lf 1117024657037197366) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195735) (lf 1022439175700070488) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293443) (lf 114359947362336) (lf 3293443) (lf 3293443)))) (node (node (node (lf 335897) (lf 3260743) (lf 114361960628284) (lf 335897)) (node (lf 11611234443) (lf 9150368781461153497132) (lf 11611234443) (lf 11611234443)) (node (lf 114912724082829) (lf 9150666050922397696102) (lf 114912724082829) (lf 114912724082829)) (node (lf 108807751456828358694338600) (lf 720654009731645454) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5436088337) (lf 3187075) (lf 5436088337) (lf 5436088337)) (node (lf 11216124826914660876304) (lf 1008901980485500974) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709085556881) (lf 10067140630) (lf 123709085556881) (lf 123709085556881)) (node (lf 15906676941) (lf 882786895388966932) (lf 15906676941) (lf 15906676941))) (node (node (lf 14564139161) (lf 98965106638900) (lf 14564139161) (lf 14564139161)) (node (lf 11511025036863824265240) (lf 8265123228703135580212) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8120901657) (lf 124807321944120) (lf 8120901657) (lf 8120901657)) (node (lf 2023543) (lf 127553416003606) (lf 2023543) (lf 2023543))) (node (node (lf 88255274414891845003001860) (lf 1026932874152804428) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026930679425286276) (lf 8486484160886587736122) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123710025212121) (lf 6124958620587021942796) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162383) (lf 990893084097576996) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 155659) (lf 3309861) (lf 101166210285606) (lf 155659)) (node (lf 30239724199971) (lf 1008926172224684122) (lf 30239724199971) (lf 30239724199971)) (node (lf 4899528773) (lf 8486484170782192386124) (lf 4899528773) (lf 4899528773)) (node (lf 1859747) (lf 87970325725196) (lf 1859747) (lf 1859747))) (node (node (lf 1138699) (lf 3277145) (lf 13289111622) (lf 1138699)) (node (lf 97318390243469) (lf 7527109346167288709164) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027415751) (lf 1022399588314824718) (lf 14027415751) (lf 14027415751)) (node (lf 8855486620552901755048) (lf 101164599672846) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14161191059) (lf 783720902088310828) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 8043744282121173909550) (lf 3959873587) (lf 3959873587)) (node (lf 186922882973764) (lf 124807321747488) (lf 186922882973764) (lf 186922882973764)) (node (lf 62129454063665) (lf 6125039690877872898070) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14832377997) (lf 112155286749189) (lf 14832377997) (lf 14832377997)) (node (lf 105015911276699) (lf 1116994970222805046) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558295504352788506) (lf 2056252) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1693419987324829752) (lf 107762474844186) (lf 1693419987324829752) (lf 1693419987324829752)))) (node (node (node (lf 1597579) (lf 3424565) (lf 101166881374256) (lf 1597579)) (node (lf 2751782949) (lf 1117015860944044037) (lf 2751782949) (lf 2751782949)) (node (lf 15638012101) (lf 8412724221582542372950) (lf 15638012101) (lf 15638012101)) (node (lf 9003056068993060733092) (lf 114358605185036) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 9887797105876965343236) (lf 3457381) (lf 14765555780) (lf 9887797105876965343236)) (node (lf 97318524510375) (lf 8412679162496524402732) (lf 97318524510375) (lf 97318524510375)) (node (lf 1071978771065159878) (lf 1022405086275698708) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1941731) (lf 14765113358) (lf 1941731) (lf 1941731))) (node (node (lf 5838659603) (lf 1026915281966759980) (lf 5838659603) (lf 5838659603)) (node (lf 33538661720085) (lf 9150611976940543574062) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610110881991) (lf 1130511269615927332) (lf 122610110881991) (lf 122610110881991)) (node (lf 1085497268139327664) (lf 91269531746326) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 6375530511) (lf 131950321729590) (lf 6375530511) (lf 6375530511)) (node (lf 12819308705) (lf 1035947767908483126) (lf 12819308705) (lf 12819308705)) (node (lf 15101305037) (lf 124809335324742) (lf 15101305037) (lf 15101305037)) (node (lf 3113068) (lf 120957016965152) (lf 3113068) (lf 3113068)))) (node (node (node (lf 188423) (lf 3522875) (lf 999903583229689912) (lf 188423)) (node (lf 15637749925) (lf 1117024657037197317) (lf 15637749925) (lf 15637749925)) (node (lf 14698504387) (lf 9150612001129799385178) (lf 14698504387) (lf 14698504387)) (node (lf 62129454243941) (lf 7305586271203111387150) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11745239183) (lf 3457393) (lf 122059750096976) (lf 11745239183)) (node (lf 8781505959783715651726) (lf 9150666019036560490540) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027432137) (lf 1022407285433204758) (lf 14027432137) (lf 14027432137)) (node (lf 925805) (lf 990882087907393556) (lf 925805) (lf 925805))) (node (node (lf 3825475609) (lf 981880385338818606) (lf 3825475609) (lf 3825475609)) (node (lf 31339772796967) (lf 8855274923874838855732) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798001593970114710) (lf 15235072038) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023603) (lf 1044939577221775382) (lf 2023603) (lf 2023603))) (node (node (lf 2885984291) (lf 1026922978682372154) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 8412634134196832010298) (lf 14161633475) (lf 14161633475)) (node (lf 123160269373654) (lf 124809469722718) (lf 123160269373654) (lf 123160269373654)) (node (lf 3383707) (lf 14765260832) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1106053) (lf 3211601) (lf 127556100358204) (lf 1106053)) (node (lf 12550758563) (lf 7896017206044386557996) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301381) (lf 1022401787203895308) (lf 121510062301381) (lf 121510062301381)) (node (lf 136904835916005) (lf 990879888481452046) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11879456911) (lf 3416479) (lf 11879456911) (lf 11879456911)) (node (lf 11879702697) (lf 1116988373153005614) (lf 11879702697) (lf 11879702697)) (node (lf 8855446076609772716176) (lf 1022408385213284378) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1957999) (lf 7305793440084505690132) (lf 1957999) (lf 1957999))) (node (node (lf 12550627475) (lf 918833288956182580) (lf 12550627475) (lf 12550627475)) (node (lf 12416622761) (lf 8412724202890844700724) (lf 12416622761) (lf 12416622761)) (node (lf 136904298930391) (lf 1022435875017654328) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147447) (lf 8191075029336124031002) (lf 8121147447) (lf 8121147447))) (node (node (lf 99517413499043) (lf 1080976069681348684) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687899719) (lf 8486511182484352008250) (lf 56630687899719) (lf 56630687899719)) (node (lf 123710025179297) (lf 7674485122781442850828) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277077) (lf 120957285400612) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548883) (lf 3309863) (lf 882809991709884454) (lf 548883)) (node (lf 88859811084653856798556166) (lf 1035947769988956250) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416069) (lf 8486511192379956658252) (lf 5436416069) (lf 5436416069)) (node (lf 13134568226422340206628) (lf 90169349013516) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 9597722763) (lf 3440987) (lf 1044953873557291096) (lf 9597722763)) (node (lf 1062946280693907620) (lf 8412553061706957799468) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040730823) (lf 1022408384407977998) (lf 16040730823) (lf 16040730823)) (node (lf 909421) (lf 9529950222) (lf 909421) (lf 909421))) (node (node (lf 12013756563) (lf 94566925910060) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 9150548926545760272430) (lf 12148170915) (lf 12148170915)) (node (lf 186922882859028) (lf 1022431475360464928) (lf 186922882859028) (lf 186922882859028)) (node (lf 132507192074449) (lf 7231844335302459260950) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 120957017735308) (lf 117656670355510) (lf 120957017735308) (lf 120957017735308)) (node (lf 1126004372998078618) (lf 1026932871938015286) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122610379350171) (lf 124809469476958) (lf 122610379350171) (lf 122610379350171)) (node (lf 136905641238745) (lf 14765211674) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 7158066364012550996100) (lf 3473719) (lf 12752126000) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 1035953267547095140) (lf 3288670245) (lf 3288670245)) (node (lf 8560262142083443769540) (lf 8486529212276024311894) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108203214782563847118798918) (lf 122055186694156) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11610988683) (lf 3424615) (lf 114362497499206) (lf 11610988683)) (node (lf 97318524477583) (lf 8412697176895033917484) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978771065127054) (lf 1022418280415428628) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1958115) (lf 6124994653782087483412) (lf 1958115) (lf 1958115))) (node (node (lf 83573018345606) (lf 1080958477495304236) (lf 83573018345606) (lf 83573018345606)) (node (lf 101716973740197) (lf 837768490630168628) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 1022439172210409508) (lf 119311441649815) (lf 119311441649815)) (node (lf 811091) (lf 96767089967126) (lf 811091) (lf 811091))) (node (node (lf 1318945) (lf 136348368306230) (lf 1318945) (lf 1318945)) (node (lf 12752191664) (lf 1035951066443415606) (lf 12752191664) (lf 12752191664)) (node (lf 6510338139) (lf 16845946950) (lf 6510338139) (lf 6510338139)) (node (lf 25502253116) (lf 120959031050272) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 1237127) (lf 3309885) (lf 108863999754296) (lf 1237127)) (node (lf 8560118009301034123428) (lf 6641611587432091074604) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 42336231399437) (lf 8486529217773582450784) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454243881) (lf 5903651735997144842254) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1140973581) (lf 3424627) (lf 122060286967896) (lf 1140973581)) (node (lf 26941189365777) (lf 8264952088618760306734) (lf 26941189365777) (lf 26941189365777)) (node (lf 15101206729) (lf 124804636573718) (lf 15101206729) (lf 15101206729)) (node (lf 7315693645) (lf 7231871355800711905300) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805780631) (lf 1035923580733145134) (lf 10805780631) (lf 10805780631)) (node (lf 11437512781245968695318) (lf 8265060178308352278580) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 8120901719) (lf 1022431476434206768) (lf 8120901719) (lf 8120901719)) (node (lf 1859795) (lf 8191246163922941165590) (lf 1859795) (lf 1859795))) (node (node (lf 11476983971) (lf 1080966174210916410) (lf 11476983971) (lf 11476983971)) (node (lf 6778626117) (lf 8043744288718243676218) (lf 6778626117) (lf 6778626117)) (node (lf 53332689952801) (lf 1044959923018727518) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260681) (lf 747687702123823140) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1646727) (lf 3342673) (lf 120959567183932) (lf 1646727)) (node (lf 24741897609229) (lf 8486313016404165951532) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301325) (lf 1022413881831981068) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789404841) (lf 6493992582353198022670) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14026940557) (lf 3539325) (lf 14026940557) (lf 14026940557)) (node (lf 132503030849681) (lf 8264979110216524578862) (lf 132503030849681) (lf 132503030849681)) (node (lf 6107619411) (lf 138001461231642) (lf 6107619411) (lf 6107619411)) (node (lf 909415) (lf 114359142055956) (lf 909415) (lf 909415))) (node (node (lf 14698373275) (lf 1008905281503756340) (lf 14698373275) (lf 14698373275)) (node (lf 136901614280857) (lf 8486529193584326639668) (lf 136901614280857) (lf 136901614280857)) (node (lf 136904298930377) (lf 15235219512) (lf 136904298930377) (lf 136904298930377)) (node (lf 7986798679) (lf 91269800181786) (lf 7986798679) (lf 7986798679))) (node (node (lf 125905692598437) (lf 981902375437156438) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821732469624815622) (lf 9150611983537613340730) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709622460577) (lf 7231790286609372577804) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227927) (lf 12752027684) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1204357) (lf 3440943) (lf 114360350015526) (lf 1204357)) (node (lf 127005338443943) (lf 1117012563281772634) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047094345) (lf 8855464088253328293964) (lf 7047094345) (lf 7047094345)) (node (lf 134705812644037) (lf 7231916387398939181068) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 10403045515) (lf 3318163) (lf 14899724382) (lf 10403045515)) (node (lf 1062946280693858444) (lf 7896125292435443646508) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040730767) (lf 1022425976594284558) (lf 16040730767) (lf 16040730767)) (node (lf 909411) (lf 999903580411117582) (lf 909411) (lf 909411))) (node (node (lf 10182836929063844724740) (lf 918828890909671468) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 837768498751226002) (lf 8855419035764380090414) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48934106488855) (lf 1044959918857977888) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507057856689) (lf 87970996813846) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2214813711) (lf 123154228576310) (lf 2214813711) (lf 2214813711)) (node (lf 33539064504365) (lf 981902372551442486) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224371956933029675210) (lf 2056382) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1121531563521933528) (lf 8191102054232423186464) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 303109) (lf 3227961) (lf 114361021104176) (lf 303109)) (node (lf 7046832169) (lf 1080989262411497479) (lf 7046832169) (lf 7046832169)) (node (lf 6107521035) (lf 9150621006130030886998) (lf 6107521035) (lf 6107521035)) (node (lf 128108608413863) (lf 81373390077966) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13758505101) (lf 3211625) (lf 14765572166) (lf 13758505101)) (node (lf 131403519221903) (lf 8412724198492798189612) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192781) (lf 1022431474555158548) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859787) (lf 8191029990041315360788) (lf 1859787) (lf 1859787))) (node (node (lf 1253401) (lf 810743599498428462) (lf 1253401) (lf 1253401)) (node (lf 134702591025301) (lf 1008905279020384308) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976533143) (lf 1022413883576811558) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023669) (lf 120956345876502) (lf 2023669) (lf 2023669))) (node (node (lf 15100813465) (lf 963872583764852794) (lf 15100813465) (lf 15100813465)) (node (lf 12349472928) (lf 1080989262411497526) (lf 12349472928) (lf 12349472928)) (node (lf 6376087639) (lf 1044959922079203408) (lf 6376087639) (lf 6376087639)) (node (lf 25636552798) (lf 107762877497376) (lf 25636552798) (lf 25636552798)))) (node (node (node (lf 335877) (lf 3342661) (lf 999920075904106552) (lf 335877)) (node (lf 3959808043) (lf 8043564137036567134252) (lf 3959808043) (lf 3959808043)) (node (lf 12249124496039062568972) (lf 9150621011627589025888) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129454227529) (lf 8191048001141289992206) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2214731789) (lf 3408249) (lf 127558247841886) (lf 2214731789)) (node (lf 62125695672361) (lf 837765192095285294) (lf 62125695672361) (lf 62125695672361)) (node (lf 16174948497) (lf 120956346195990) (lf 16174948497) (lf 16174948497)) (node (lf 7315497005) (lf 96766955749396) (lf 7315497005) (lf 7315497005))) (node (node (lf 12416393365) (lf 1116988374025961518) (lf 12416393365) (lf 12416393365)) (node (lf 31339772813337) (lf 8043744285419708792884) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288969) (lf 1044959919931719728) (lf 6510288969) (lf 6510288969)) (node (lf 16712114405) (lf 118757322850326) (lf 16712114405) (lf 16712114405))) (node (node (lf 29140078370853) (lf 981896877879017548) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907840311491) (lf 8855401027962940342330) (lf 125907840311491) (lf 125907840311491)) (node (lf 1585320401457315872) (lf 15571116136) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244301) (lf 8191147092427720228900) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1646725) (lf 3473749) (lf 120960775290940) (lf 1646725)) (node (lf 33538124849165) (lf 918828887084285996) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886822541) (lf 1022425976460066828) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789388489) (lf 7305658328797149446158) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7674638256168252850316) (lf 3441023) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16174686381) (lf 9150422825756193669166) (lf 16174686381) (lf 16174686381)) (node (lf 14430134419) (lf 1044959918455324698) (lf 14430134419) (lf 14430134419)) (node (lf 1974511) (lf 122055723565076) (lf 1974511) (lf 1974511))) (node (node (lf 10805797013) (lf 1026919680147488820) (lf 10805797013) (lf 10805797013)) (node (lf 1531963) (lf 9150620987438333214772) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570648) (lf 124807723647036) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712130775) (lf 104463939895322) (lf 16712130775) (lf 16712130775))) (node (node (lf 8412490009117514285188) (lf 1026938369496236039) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503794375) (lf 8043744298613848326220) (lf 15503794375) (lf 15503794375)) (node (lf 1013431976714698912) (lf 855766401967898636) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3522847) (lf 122056797306916) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 548869) (lf 3195173) (lf 96768163708966) (lf 548869)) (node (lf 30239724216359) (lf 1080981567373705302) (lf 30239724216359) (lf 30239724216359)) (node (lf 15503909063) (lf 9150548943038434689100) (lf 15503909063) (lf 15503909063)) (node (lf 1876195) (lf 6493974566855176880140) (lf 1876195) (lf 1876195))) (node (node (lf 1646745) (lf 3178841) (lf 15570108476) (lf 1646745)) (node (lf 90673421238057828838834188) (lf 1035922479140749356) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898132620) (lf 1044959917515800588) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905372803241) (lf 855785093800067086) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10134659219) (lf 8925921287) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 8486421103894734667822) (lf 1466419) (lf 1466419)) (node (lf 5973368853) (lf 1022413883174158368) (lf 5973368853) (lf 5973368853)) (node (lf 1974385) (lf 990876590483390486) (lf 1974385) (lf 1974385))) (node (node (lf 14832328845) (lf 1116991671687872519) (lf 14832328845) (lf 14832328845)) (node (lf 11584825526706189451290) (lf 1026922976333217846) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1558297154224275530) (lf 127558583386172) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1693419988264484952) (lf 999903581216423962) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 1597575) (lf 3260721) (lf 127554489745446) (lf 1597575)) (node (lf 1035923583082487942) (lf 1035951068523839584) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638012103) (lf 8265123247394833252438) (lf 15638012103) (lf 15638012103)) (node (lf 9003074085041039229124) (lf 999876089398919180) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7453250302387237781643) (lf 3375461) (lf 8560226106682844512324) (lf 7453250302387237781643)) (node (lf 11142328842871013457934) (lf 9150503889449974857772) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14966907023) (lf 15234875406) (lf 14966907023) (lf 14966907023)) (node (lf 614443) (lf 114358739402766) (lf 614443) (lf 614443))) (node (node (lf 1237015) (lf 981879285827190828) (lf 1237015) (lf 1237015)) (node (lf 33538930286629) (lf 9150593962542034059310) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110882003) (lf 1022418281489170468) (lf 122610110882003) (lf 122610110882003)) (node (lf 8892402629997261095088) (lf 7305658333195195957270) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1812127759) (lf 126452763508790) (lf 1812127759) (lf 1812127759)) (node (lf 12819325103) (lf 1117010363385823286) (lf 12819325103) (lf 12819325103)) (node (lf 123709890977997) (lf 16845930564) (lf 123709890977997) (lf 123709890977997)) (node (lf 1121530463204868280) (lf 8191183119025716002848) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1613957) (lf 3440955) (lf 127555160834096) (lf 1613957)) (node (lf 15637749927) (lf 1080990363332509798) (lf 15637749927) (lf 15637749927)) (node (lf 1663171) (lf 9150593986731289870426) (lf 1663171) (lf 1663171)) (node (lf 9076843046387410583718) (lf 675618013457858574) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3154255887) (lf 3285391) (lf 118761215164496) (lf 3154255887)) (node (lf 7010555477762724118670) (lf 8855464070661142249516) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396716465226405969936) (lf 16845537300) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 9224444023323630321834) (lf 7969714097152671875092) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2214797333) (lf 963865986695086126) (lf 2214797333) (lf 2214797333)) (node (lf 9002839869819446395028) (lf 8043618184630142189620) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571222) (lf 1022435873809694758) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056439) (lf 972881983183716374) (lf 2056439) (lf 2056439))) (node (node (lf 15100813457) (lf 1008908580038639674) (lf 15100813457) (lf 15100813457)) (node (lf 14161584323) (lf 7896125300132025040954) (lf 14161584323) (lf 14161584323)) (node (lf 15101321435) (lf 1044959922616074328) (lf 15101321435) (lf 15101321435)) (node (lf 3416479) (lf 990910676015448096) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598041) (lf 3342663) (lf 118760007204924) (lf 598041)) (node (lf 11745452195) (lf 810742494550982700) (lf 11745452195) (lf 11745452195)) (node (lf 121509793849541) (lf 1022395190134030348) (lf 121509793849541) (lf 121509793849541)) (node (lf 108807751488355205487591464) (lf 855771899660337166) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5436219409) (lf 3219847) (lf 5436219409) (lf 5436219409)) (node (lf 11879702701) (lf 1026916379263418414) (lf 11879702701) (lf 11879702701)) (node (lf 132505178579089) (lf 15234940950) (lf 132505178579089) (lf 132505178579089)) (node (lf 15906676909) (lf 120956211658772) (lf 15906676909) (lf 15906676909))) (node (node (lf 7969822190145161576596) (lf 837768490630152197) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11511308765289750364184) (lf 8486484157588052852788) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 66526963769369) (lf 882806688678707256) (lf 66526963769369) (lf 66526963769369)) (node (lf 991351) (lf 855771900465643546) (lf 991351) (lf 991351))) (node (node (lf 88255274414894044026257412) (lf 1026932871938015239) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1026932878448541828) (lf 8855419042361449857082) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123710025212113) (lf 6493893502061884063756) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178773) (lf 8560118002699601379364) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 286731) (lf 3326245) (lf 104464745201702) (lf 286731)) (node (lf 56628003266595) (lf 1008926172358901850) (lf 56628003266595) (lf 56628003266595)) (node (lf 5436416071) (lf 8855419052257054507084) (lf 5436416071) (lf 5436416071)) (node (lf 1876069) (lf 6125057699778824273932) (lf 1876069) (lf 1876069))) (node (node (lf 1006739467) (lf 3342681) (lf 120960239255632) (lf 1006739467)) (node (lf 130304007577765) (lf 7896044227642150830124) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966989003) (lf 1022401787338113038) (lf 14966989003) (lf 14966989003)) (node (lf 9150634525732254580904) (lf 104463134588942) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10403111059) (lf 810742499852582956) (lf 10403111059) (lf 10403111059)) (node (lf 3691405347) (lf 8265105211006091182126) (lf 3691405347) (lf 3691405347)) (node (lf 186922882973716) (lf 138001461280800) (lf 186922882973716) (lf 186922882973716)) (node (lf 13577312605488510992464) (lf 6789122477532624715798) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14832279693) (lf 112159112134710) (lf 14832279693) (lf 14832279693)) (node (lf 105015911211163) (lf 963882476215304246) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765570287405265141786) (lf 124808529952848) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 136905775456473) (lf 114359544709146) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1335443) (lf 3359031) (lf 120958090706992) (lf 1335443)) (node (lf 3288670247) (lf 1117015861816655968) (lf 3288670247) (lf 3288670247)) (node (lf 14564335817) (lf 8486511197877514797142) (lf 14564335817) (lf 14564335817)) (node (lf 9003074083391570215076) (lf 118756651761676) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000834017446539126980612) (lf 3506533) (lf 122058944790596) (lf 81000834017446539126980612)) (node (lf 105015240155307) (lf 8855401020266358947884) (lf 105015240155307) (lf 105015240155307)) (node (lf 999913480043151502) (lf 1022407285298987028) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2056429) (lf 122055320911886) (lf 2056429) (lf 2056429))) (node (node (lf 5838921751) (lf 1026915282100977708) (lf 5838921751) (lf 5838921751)) (node (lf 11363464596172608782372) (lf 8855473078959908634670) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 135804653084887) (lf 1022431475628900388) (lf 135804653084887) (lf 135804653084887)) (node (lf 974947) (lf 855780696290361366) (lf 974947) (lf 974947))) (node (node (lf 1288081172622163990) (lf 131948911968263) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 12819243169) (lf 1080983764853276726) (lf 12819243169) (lf 12819243169)) (node (lf 123160135155916) (lf 1022439174492110918) (lf 123160135155916) (lf 123160135155916)) (node (lf 25502253116) (lf 999887084515196960) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 319495) (lf 3195197) (lf 12752191544) (lf 319495)) (node (lf 12416589993) (lf 1117024657909678192) (lf 12416589993) (lf 12416589993)) (node (lf 14698504331) (lf 8855473103149164445786) (lf 14698504331) (lf 14698504331)) (node (lf 66527500755045) (lf 990874390923231246) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11745222795) (lf 3482023) (lf 127557308317776) (lf 11745222795)) (node (lf 8781505959783715618958) (lf 810743594062610478) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101206733) (lf 1022408384944848918) (lf 15101206733) (lf 15101206733)) (node (lf 7584194637) (lf 90169885884436) (lf 7584194637) (lf 7584194637))) (node (node (lf 5972959257) (lf 1008901982968873006) (lf 5972959257) (lf 5972959257)) (node (lf 31339772698647) (lf 9150422829054728552500) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 16845684774) (lf 1777753) (lf 1777753)) (node (lf 2056419) (lf 12751912982) (lf 2056419) (lf 2056419))) (node (node (lf 11208532131) (lf 1035930177802911802) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 8486421110491804434490) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1843297) (lf 127558584336488) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 122056528871456) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1187975) (lf 3244369) (lf 1556540) (lf 1187975)) (node (lf 12550758539) (lf 8043591158634331406380) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323589) (lf 1022405085738827788) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108608659657) (lf 8191075022739054264334) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14026940559) (lf 3441021) (lf 14026940559) (lf 14026940559)) (node (lf 132503030849705) (lf 7527109347266800336942) (lf 132503030849705) (lf 132503030849705)) (node (lf 1728595) (lf 1022413882771505178) (lf 1728595) (lf 1728595)) (node (lf 7584211047) (lf 8560172037099036901396) (lf 7584211047) (lf 7584211047))) (node (node (lf 14698111123) (lf 918833289090400308) (lf 14698111123) (lf 14698111123)) (node (lf 12416622745) (lf 8486511179185817124916) (lf 12416622745) (lf 12416622745)) (node (lf 123709622509721) (lf 124809335210040) (lf 123709622509721) (lf 123709622509721)) (node (lf 974951) (lf 87971265249306) (lf 974951) (lf 974951))) (node (node (lf 125905692565667) (lf 1080976069815566412) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687883331) (lf 8855446063959214129210) (lf 56630687883331) (lf 56630687883331)) (node (lf 123709890961617) (lf 8190993956846249820172) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293461) (lf 999889283538452516) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548899) (lf 3375405) (lf 999903582021730342) (lf 548899)) (node (lf 88859811120682653817520134) (lf 1035947770123173978) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973286981) (lf 8855446073854818779212) (lf 5973286981) (lf 5973286981)) (node (lf 13134568224772871192612) (lf 855775198061051916) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 10403029131) (lf 3473755) (lf 14497071192) (lf 10403029131)) (node (lf 8707655931444491223180) (lf 8486340038001930223660) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027382927) (lf 1022413881966198798) (lf 14027382927) (lf 14027382927)) (node (lf 893027) (lf 936853185627815950) (lf 893027) (lf 893027))) (node (node (lf 14161240211) (lf 94561624227847) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 8265123225404600696878) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 1022435873407041568) (lf 1761367) (lf 1761367)) (node (lf 132507192074417) (lf 7969714098252183502870) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 120956615032972) (lf 117656804573238) (lf 120956615032972) (lf 120956615032972)) (node (lf 1126004372998013082) (lf 1035940071326974006) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 121510733439131) (lf 138003609010270) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905641238713) (lf 122056126218266) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1089541) (lf 3522871) (lf 107763951239216) (lf 1089541)) (node (lf 3825541157) (lf 1035953267681312868) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 8855464093750886432854) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798886) (lf 127552744914956) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13758472331) (lf 3457383) (lf 8560262136579375169606) (lf 13758472331)) (node (lf 131403519221927) (lf 8486484153190006341676) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071978770662473870) (lf 124804502355988) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2056431) (lf 6789077440436839301140) (lf 2056431) (lf 2056431))) (node (node (lf 963853893275631750) (lf 1080958477629521964) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101716973740181) (lf 918833285130797108) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415255) (lf 1044959919126413348) (lf 135804250415255) (lf 135804250415255)) (node (lf 811059) (lf 855785094336938006) (lf 811059) (lf 811059))) (node (node (lf 6509830161) (lf 136347495350279) (lf 6509830161) (lf 6509830161)) (node (lf 12752191648) (lf 1080987063388209206) (lf 12752191648) (lf 12752191648)) (node (lf 6510338135) (lf 1022435876628267088) (lf 6510338135) (lf 6510338135)) (node (lf 25502253116) (lf 999903581619077152) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 1368199) (lf 3350935) (lf 114361557975096) (lf 1368199)) (node (lf 1400875) (lf 783720896786710572) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 8855464099248444571744) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500755017) (lf 855768601125404686) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 2214731791) (lf 3506547) (lf 127557845188696) (lf 2214731791)) (node (lf 62125695688749) (lf 8486313017503677579310) (lf 62125695688749) (lf 62125695688749)) (node (lf 16174948553) (lf 1022425977131155478) (lf 16174948553) (lf 16174948553)) (node (lf 7315693613) (lf 990883187419037716) (lf 7315693613) (lf 7315693613))) (node (node (lf 12416393367) (lf 1080959577006932014) (lf 12416393367) (lf 12416393367)) (node (lf 11437512781245968597014) (lf 8486421107193269551156) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 5973401625) (lf 1022435874480783408) (lf 5973401625) (lf 5973401625)) (node (lf 1859763) (lf 108861718052886) (lf 1859763) (lf 1859763))) (node (node (lf 12013854883) (lf 1116994971095728186) (lf 12013854883) (lf 12013854883)) (node (lf 97926681079912863791333380) (lf 8265105217603160948794) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332287299617) (lf 15235530846) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293449) (lf 855775199671664676) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1187973) (lf 3375445) (lf 13288128572) (lf 1187973)) (node (lf 33538393350181) (lf 8855247897879028072492) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306155323533) (lf 1022418279878557708) (lf 130306155323533) (lf 130306155323533)) (node (lf 136904835915977) (lf 738668408241160206) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11879587985) (lf 3359103) (lf 11879587985) (lf 11879587985)) (node (lf 11879686313) (lf 8412553062806469427246) (lf 11879686313) (lf 11879686313)) (node (lf 5839151171) (lf 1022431474957811738) (lf 5839151171) (lf 5839151171)) (node (lf 7449927727) (lf 118757188632596) (lf 7449927727) (lf 7449927727))) (node (node (lf 120409073868947) (lf 1008905281637974068) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622825) (lf 8855464075059188760628) (lf 16711622825) (lf 16711622825)) (node (lf 136904298930329) (lf 16845832248) (lf 136904298930329) (lf 136904298930329)) (node (lf 7986798647) (lf 855780696558796826) (lf 7986798647) (lf 7986798647))) (node (node (lf 125906229469349) (lf 981902375571374166) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027736550504451858438) (lf 8855473085556978401338) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1013431976714764496) (lf 81373255860236) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3277079) (lf 114360215797796) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335429) (lf 3457327) (lf 118758396592166) (lf 1335429)) (node (lf 127005338427555) (lf 1117012563415990362) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047159881) (lf 9150611993433217990732) (lf 7047159881) (lf 7047159881)) (node (lf 134705812644005) (lf 8191147079233580695564) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 11476787339) (lf 3375457) (lf 15570813032) (lf 11476787339)) (node (lf 1433647) (lf 8043699245025388494892) (lf 1433647) (lf 1433647)) (node (lf 14966939847) (lf 1022431474152505358) (lf 14966939847) (lf 14966939847)) (node (lf 909387) (lf 1044939576684904462) (lf 909387) (lf 909387))) (node (node (lf 10268876947) (lf 963864887317676076) (lf 10268876947) (lf 10268876947)) (node (lf 1482805) (lf 9150566940944269787182) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 15235022880) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507057660081) (lf 6125057705276382412822) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6375612443) (lf 123151745204231) (lf 6375612443) (lf 6375612443)) (node (lf 4094124085) (lf 1008923970718318646) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029675162) (lf 1022431477776384068) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1121531563521933496) (lf 91270202834976) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 565253) (lf 3277113) (lf 118759067680816) (lf 565253)) (node (lf 7046897705) (lf 1080989263955099748) (lf 7046897705) (lf 7046897705)) (node (lf 1679563) (lf 9150666042126304673878) (lf 1679563) (lf 1679563)) (node (lf 135805189808295) (lf 5682272792713718054926) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112711552868493) (lf 3309929) (lf 122059079008326) (lf 112711552868493)) (node (lf 96218744414351) (lf 8486511174787770613804) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395921) (lf 1022435872601735188) (lf 53331750395921) (lf 53331750395921)) (node (lf 1859755) (lf 82473304375316) (lf 1859755) (lf 1859755))) (node (node (lf 1677910037) (lf 95666437537838) (lf 1677910037) (lf 1677910037)) (node (lf 134702322458773) (lf 1080962874132054068) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068439) (lf 1022418281623388198) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056437) (lf 999881586957058070) (lf 2056437) (lf 2056437))) (node (node (lf 1319057) (lf 963872583899070522) (lf 1319057) (lf 1319057)) (node (lf 1597507) (lf 1117018059967332406) (lf 1597507) (lf 1597507)) (node (lf 6376087639) (lf 15235416144) (lf 6376087639) (lf 6376087639)) (node (lf 25636487262) (lf 8191246169420499304480) (lf 25636487262) (lf 25636487262)))) (node (node (node (lf 204817) (lf 3162439) (lf 14765457464) (lf 204817)) (node (lf 11745468587) (lf 8264925065921484406828) (lf 11745468587) (lf 11745468587)) (node (lf 12249124497688531337228) (lf 9150666047623862812768) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 62129454227497) (lf 84671925010446) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 3288473613) (lf 3424633) (lf 3288473613) (lf 3288473613)) (node (lf 62125695672337) (lf 918829986595913774) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085556937) (lf 124809334931478) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175177957) (lf 7969822183543728963604) (lf 16175177957) (lf 16175177957))) (node (node (lf 14563877013) (lf 1116988373152940039) (lf 14563877013) (lf 14563877013)) (node (lf 66524279136309) (lf 8265105214304626065460) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120967257) (lf 15235153968) (lf 8120967257) (lf 8120967257)) (node (lf 16712114357) (lf 999920073622405142) (lf 16712114357) (lf 16712114357))) (node (node (lf 55528357437477) (lf 981896878013235276) (lf 55528357437477) (lf 55528357437477)) (node (lf 125907840344261) (lf 9150548933142830039098) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457250336) (lf 16846225512) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260685) (lf 8560081973902582349860) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1253521) (lf 3490133) (lf 14496235580) (lf 1253521)) (node (lf 59927477723173) (lf 963864884029079596) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306960629901) (lf 1022431474018287628) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789388457) (lf 91268994875406) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1204243) (lf 3473791) (lf 1204243) (lf 1204243)) (node (lf 132503030833297) (lf 7896125293534955274286) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569923) (lf 15234973722) (lf 14698569923) (lf 14698569923)) (node (lf 16175194287) (lf 127553281785876) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805797005) (lf 1035926879268028468) (lf 10805797005) (lf 10805797005)) (node (lf 33539064487963) (lf 9150666023434607001652) (lf 33539064487963) (lf 33539064487963)) (node (lf 1117012018962432152) (lf 124808529051708) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16577781975) (lf 10335256602) (lf 16577781975) (lf 16577781975))) (node (node (lf 8412526037914533249156) (lf 1026938371845161046) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 8265105227498765598796) (lf 127008023060679) (lf 127008023060679)) (node (lf 1013431976446263456) (lf 990874390789013516) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3178785) (lf 127554355527716) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 90119) (lf 3227941) (lf 990893084231794726) (lf 90119)) (node (lf 56628003282983) (lf 1117010364258517078) (lf 56628003282983) (lf 56628003282983)) (node (lf 8486466154191170060422) (lf 8265123241897275113548) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892579) (lf 7674566187574735667212) (lf 1892579) (lf 1892579))) (node (node (lf 1646761) (lf 3211609) (lf 972885284402954308) (lf 1646761)) (node (lf 97318390292645) (lf 1080958476085542956) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854107422429315212) (lf 15234859020) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9150666052579048063176) (lf 990893082621181966) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10403094675) (lf 112159246352389) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 8855355985369596788782) (lf 3691421747) (lf 3691421747)) (node (lf 5570600981) (lf 1022418281220735008) (lf 5570600981) (lf 5570600981)) (node (lf 62129856913489) (lf 8191048005539336503318) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10805747853) (lf 1116991672695062580) (lf 10805747853) (lf 10805747853)) (node (lf 1414162721943142426) (lf 1035930175722176566) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224275482) (lf 811068) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1693419988264484920) (lf 1044939577490210842) (lf 1693419988264484920) (lf 1693419988264484920)))) (node (node (node (lf 1204363) (lf 3309873) (lf 8191183127821809025072) (lf 1204363)) (node (lf 1035923583015338118) (lf 1035951068658057312) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027399365) (lf 8855419057754612645974) (lf 14027399365) (lf 14027399365)) (node (lf 9003074085041039229092) (lf 9395732492) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1155085) (lf 3391845) (lf 8560262135479863541828) (lf 1155085)) (node (lf 11142328842871013425166) (lf 8043744281021662281772) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 16040648847) (lf 16845488142) (lf 16040648847) (lf 16040648847)) (node (lf 13355938164704931299370) (lf 118756785979406) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 3691192343) (lf 1008900883457245228) (lf 3691192343) (lf 3691192343)) (node (lf 33538930286613) (lf 8486529190285791756334) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748167) (lf 124805576097828) (lf 119311441748167) (lf 119311441748167)) (node (lf 1085498367919390896) (lf 990883187553255446) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 6375563287) (lf 126452897726518) (lf 6375563287) (lf 6375563287)) (node (lf 12819316910) (lf 1008926169741606966) (lf 12819316910) (lf 12819316910)) (node (lf 15101305051) (lf 1022431477910601798) (lf 15101305051) (lf 15101305051)) (node (lf 2056411) (lf 101165807632416) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1105927) (lf 3473723) (lf 120958627577912) (lf 1105927)) (node (lf 11879653541) (lf 1080990363466727526) (lf 11879653541) (lf 11879653541)) (node (lf 1794251) (lf 8486529214475047567450) (lf 1794251) (lf 1794251)) (node (lf 9076870067985174806694) (lf 855766402102116366) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3154239499) (lf 3375473) (lf 999920077514719312) (lf 3154239499)) (node (lf 8781505959783715651750) (lf 9150611975841031946284) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716473473078722576) (lf 1022401787874983958) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1941613) (lf 87970862596116) (lf 1941613) (lf 1941613))) (node (node (lf 3825410069) (lf 963865986829303854) (lf 3825410069) (lf 3825410069)) (node (lf 1098977826827436180) (lf 8264979113515059462196) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076770979996205891734) (lf 124809335062566) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023651) (lf 120959030968342) (lf 2023651) (lf 2023651))) (node (node (lf 1335331) (lf 1008908580172857402) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 8043699252721969889338) (lf 13624729795) (lf 13624729795)) (node (lf 15101321431) (lf 15235481688) (lf 15101321431) (lf 15101321431)) (node (lf 3514795) (lf 118757993938976) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598057) (lf 3457357) (lf 14765506620) (lf 598057)) (node (lf 12550791339) (lf 6862999537914772619308) (lf 12550791339) (lf 12550791339)) (node (lf 112713566560397) (lf 1022398488668962828) (lf 112713566560397) (lf 112713566560397)) (node (lf 108807751488355205353373736) (lf 7231844330904412749838) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9731956877) (lf 3375485) (lf 9731956877) (lf 9731956877)) (node (lf 97318524526737) (lf 1035923578652377134) (lf 97318524526737) (lf 97318524526737)) (node (lf 132506252353737) (lf 16845553686) (lf 132506252353737) (lf 132506252353737)) (node (lf 15906480301) (lf 9932603412) (lf 15906480301) (lf 15906480301))) (node (node (lf 1269787) (lf 837768495663366196) (lf 1269787) (lf 1269787)) (node (lf 11511308765289750265880) (lf 8855419039062914973748) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103972048137830297584074776) (lf 1022425979412856888) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121147495) (lf 7231844337501482516506) (lf 8121147495) (lf 8121147495))) (node (node (lf 88255274414894044227608580) (lf 1035940073407561804) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1026932878649892996) (lf 9150566947541339553850) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123710025212065) (lf 639588116927201292) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195157) (lf 101166076067876) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548875) (lf 3162407) (lf 120957419618342) (lf 548875)) (node (lf 56628540203047) (lf 1026940570734198874) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286983) (lf 9150566957436944203852) (lf 5973286983) (lf 5973286983)) (node (lf 57731139018789) (lf 7674584201973245181964) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1812045835) (lf 3359067) (lf 13960200272) (lf 1812045835)) (node (lf 130304007577741) (lf 8043618180232095678508) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027415695) (lf 1022405085873045518) (lf 14027415695) (lf 14027415695)) (node (lf 9150666052579047833768) (lf 120955809005582) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 12013723795) (lf 810742499986800684) (lf 12013723795) (lf 12013723795)) (node (lf 3691405331) (lf 8412679163596036030510) (lf 3691405331) (lf 3691405331)) (node (lf 1531272257321074708) (lf 1022424878290599968) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 13577312605488510992432) (lf 720658407778156566) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 87971266199692) (lf 112155286749191) (lf 87971266199692) (lf 87971266199692)) (node (lf 102816351084699) (lf 981896874993221686) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610379350227) (lf 118760007295064) (lf 122610379350227) (lf 122610379350227)) (node (lf 136905775456441) (lf 118757591285786) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1597587) (lf 3408183) (lf 999895880608219184) (lf 1597587)) (node (lf 3825541159) (lf 1117015860944044039) (lf 3825541159) (lf 3825541159)) (node (lf 15638077641) (lf 8855446079352376918102) (lf 15638077641) (lf 15638077641)) (node (lf 1892455) (lf 999920072951316492) (lf 1892455) (lf 1892455))) (node (node (lf 9887797121270128132100) (lf 3359079) (lf 7969930297422576746566) (lf 9887797121270128132100)) (node (lf 97318524510351) (lf 9150548925446248644652) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071971074081079438) (lf 1022408384810631188) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1941707) (lf 127552879132686) (lf 1941707) (lf 1941707))) (node (node (lf 84023517546404981246148614) (lf 1035922481221517356) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11363464596172608782356) (lf 9150620984139798331438) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 122610110881943) (lf 1022435873675477028) (lf 122610110881943) (lf 122610110881943)) (node (lf 974931) (lf 8191147084731138834454) (lf 974931) (lf 974931))) (node (node (lf 1288081172622131214) (lf 131950455947318) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 12416589985) (lf 1117012562409111606) (lf 12416589985) (lf 12416589985)) (node (lf 1826911) (lf 1044959921408114758) (lf 1826911) (lf 1826911)) (node (lf 3113020) (lf 10737909792) (lf 3113020) (lf 3113020)))) (node (node (node (lf 581639) (lf 3244349) (lf 990899682509619256) (lf 581639)) (node (lf 15637815465) (lf 1117024657037197319) (lf 15637815465) (lf 15637815465)) (node (lf 1679437) (lf 9150621008329054142554) (lf 1679437) (lf 1679437)) (node (lf 66528037642343) (lf 8191029986742780477454) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 783705509597364358) (lf 3359091) (lf 999920078051590232) (lf 783705509597364358)) (node (lf 8781505959233624260750) (lf 7527082325669036064814) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174948557) (lf 1022413882503069718) (lf 16174948557) (lf 16174948557)) (node (lf 7584194605) (lf 6789149498030877360148) (lf 7584194605) (lf 7584194605))) (node (node (lf 5973155865) (lf 1008901983103090734) (lf 5973155865) (lf 5973155865)) (node (lf 65424767508519) (lf 7896125296833490157620) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288983) (lf 124806381404208) (lf 6510288983) (lf 6510288983)) (node (lf 2056403) (lf 107762206408726) (lf 2056403) (lf 2056403))) (node (node (lf 11476967587) (lf 1035930177937129530) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 8855355991966666555450) (lf 1613893) (lf 1613893)) (node (lf 53332690018385) (lf 1859804) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211529) (lf 127554087092256) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1253511) (lf 3260753) (lf 120959432949820) (lf 1253511)) (node (lf 6862972516324592599178) (lf 8264952087519248678956) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724033677) (lf 1022407284762116108) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803303) (lf 87970459942926) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10805715085) (lf 3473789) (lf 10805715085) (lf 10805715085)) (node (lf 11879702673) (lf 7896044228741662457902) (lf 11879702673) (lf 11879702673)) (node (lf 712787) (lf 124804905009178) (lf 712787) (lf 712787)) (node (lf 925807) (lf 107762072190996) (lf 925807) (lf 925807))) (node (node (lf 12550627467) (lf 963869285229969460) (lf 12550627467) (lf 12550627467)) (node (lf 16711622837) (lf 8855446060660679245876) (lf 16711622837) (lf 16711622837)) (node (lf 136903762043081) (lf 1022439173552586808) (lf 136903762043081) (lf 136903762043081)) (node (lf 974935) (lf 90170288537626) (lf 974935) (lf 974935))) (node (node (lf 125906229436579) (lf 1117004866700378188) (lf 125906229436579) (lf 125906229436579)) (node (lf 12027664485213765386246) (lf 9150593969139103825978) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 123709890961569) (lf 78074720927756) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162391) (lf 11006345252) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457325) (lf 12752044070) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 1080983766262743130) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047028805) (lf 9150593979034708475980) (lf 7047028805) (lf 7047028805)) (node (lf 130307766132933) (lf 7231871351402665394188) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 11476770955) (lf 3490139) (lf 122060556189790) (lf 11476770955)) (node (lf 1062946280693907596) (lf 8855274919476792344620) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040845521) (lf 1022418280012775438) (lf 16040845521) (lf 16040845521)) (node (lf 893003) (lf 972881982646845454) (lf 893003) (lf 893003))) (node (node (lf 7748434236364146507923) (lf 837764097616855084) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 8412697177994545545262) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721031) (lf 124809335013408) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507191877809) (lf 990879889018322966) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 120957017686156) (lf 119855693643830) (lf 120957017686156) (lf 120957017686156)) (node (lf 1126002723126591642) (lf 1080976068271767606) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 122610245066907) (lf 1556579) (lf 122610245066907) (lf 122610245066907)) (node (lf 136905641107641) (lf 127553684439066) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 106501) (lf 3178809) (lf 108863462883376) (lf 106501)) (node (lf 7046766629) (lf 1080989262411497477) (lf 7046766629) (lf 7046766629)) (node (lf 6107537483) (lf 9150611998930776129622) (lf 6107537483) (lf 6107537483)) (node (lf 108203214782563297027211302) (lf 6124985643284297842702) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 112711552835723) (lf 3539303) (lf 118760544075846) (lf 112711552835723)) (node (lf 105015240155279) (lf 8855419034664868462636) (lf 105015240155279) (lf 105015240155279)) (node (lf 1712209) (lf 124807321649172) (lf 1712209) (lf 1712209)) (node (lf 1958091) (lf 855766402504769556) (lf 1958091) (lf 1958091))) (node (node (lf 117657945956486) (lf 1116987274514333740) (lf 117657945956486) (lf 117657945956486)) (node (lf 101716973625493) (lf 963869282075590708) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976631447) (lf 15235055652) (lf 122609976631447) (lf 122609976631447)) (node (lf 679987) (lf 8191183113528157863958) (lf 679987) (lf 679987))) (node (node (lf 1297089471455625232) (lf 918836587491065914) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12752126112) (lf 1117015860944044086) (lf 12752126112) (lf 12752126112)) (node (lf 6510338135) (lf 124809335406672) (lf 6510338135) (lf 6510338135)) (node (lf 210014640652382) (lf 12751994912) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1630343) (lf 3547567) (lf 990910677626060856) (lf 1630343)) (node (lf 3154485291) (lf 6862972516317008347180) (lf 3154485291) (lf 3154485291)) (node (lf 12249124497688531386436) (lf 9150612004428334268512) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 66527500754985) (lf 7231817309306648477710) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 3288473615) (lf 3252619) (lf 14899970142) (lf 3288473615)) (node (lf 62125695688745) (lf 8855247898978539700270) (lf 62125695688745) (lf 62125695688745)) (node (lf 16175079633) (lf 1022431474689376278) (lf 16175079633) (lf 16175079633)) (node (lf 893005) (lf 91269397528596) (lf 893005) (lf 893005))) (node (node (lf 14563877015) (lf 1080959577141149742) (lf 14563877015) (lf 14563877015)) (node (lf 11437512780695877238806) (lf 8855355988668131672116) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769431) (lf 124809335144496) (lf 66526963769431) (lf 66526963769431)) (node (lf 1728691) (lf 990906277297782806) (lf 1728691) (lf 1728691))) (node (node (lf 8338730055520019054755) (lf 963882479369502796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713432342723) (lf 8412679170193105797178) (lf 112713432342723) (lf 112713432342723)) (node (lf 1585320401457315920) (lf 16846143582) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326217) (lf 91270471270436) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1253509) (lf 3391829) (lf 120960238354492) (lf 1253509)) (node (lf 26941055082509) (lf 9150395803058917769260) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629957) (lf 124803965485068) (lf 130306960629957) (lf 130306960629957)) (node (lf 136904835915945) (lf 90169483231246) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14027071633) (lf 3383707) (lf 14027071633) (lf 14027071633)) (node (lf 132503030833321) (lf 8486340039101441851438) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698602707) (lf 1022435873004388378) (lf 14698602707) (lf 14698602707)) (node (lf 909359) (lf 999920073488187412) (lf 909359) (lf 909359))) (node (node (lf 120409073868939) (lf 1026919680013271092) (lf 120409073868939) (lf 120409073868939)) (node (lf 16711622809) (lf 9150611980239078457396) (lf 16711622809) (lf 16711622809)) (node (lf 1117015867454570696) (lf 12751495228) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 7986667575) (lf 96767358402586) (lf 7986667575) (lf 7986667575))) (node (node (lf 125906229502117) (lf 1008923973201428566) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512067) (lf 9150620990736868098106) (lf 13490512067) (lf 13490512067)) (node (lf 8302034753247350751392) (lf 6051207673089068548108) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3293463) (lf 118758262374436) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1138823) (lf 3522863) (lf 999920074696146982) (lf 1138823)) (node (lf 783718705347707014) (lf 1026943869269082208) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13490512069) (lf 8855473095452583051340) (lf 13490512069) (lf 13490512069)) (node (lf 128108474179749) (lf 96766418878476) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 13624270987) (lf 3408225) (lf 990900782826569796) (lf 13624270987)) (node (lf 26941189316623) (lf 8265060173910305767468) (lf 26941189316623) (lf 26941189316623)) (node (lf 13624729743) (lf 1022435872199081998) (lf 13624729743) (lf 13624729743)) (node (lf 909355) (lf 12751847438) (lf 909355) (lf 909355))) (node (node (lf 12147925139) (lf 981879282806915077) (lf 12147925139) (lf 12147925139)) (node (lf 31339638579221) (lf 8412724199592309817390) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038939215151174) (lf 16845635616) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132506789224625) (lf 738672806287671318) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214780943) (lf 123154362794038) (lf 2214780943) (lf 2214780943)) (node (lf 4094124077) (lf 1026938369496236086) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029609626) (lf 124809335308356) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1121531563521802424) (lf 96767761055776) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1155205) (lf 3309881) (lf 999920075367235632) (lf 1155205)) (node (lf 11342766245) (lf 1117018060839911524) (lf 11342766245) (lf 11342766245)) (node (lf 13758980291) (lf 8412724223781565628506) (lf 13758980291) (lf 13758980291)) (node (lf 9076870068535266394310) (lf 5903633721598635327502) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13758734477) (lf 3342697) (lf 127556637229126) (lf 13758734477)) (node (lf 105015105904783) (lf 8855446056262632734764) (lf 105015105904783) (lf 105015105904783)) (node (lf 62128917192777) (lf 124809334915092) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056395) (lf 84672327663636) (lf 2056395) (lf 2056395))) (node (node (lf 2214797335) (lf 837765197128482862) (lf 2214797335) (lf 2214797335)) (node (lf 828761849185206420) (lf 1116991671687888948) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 135804116066455) (lf 124805710315558) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007267) (lf 10066821142) (lf 2007267) (lf 2007267))) (node (node (lf 15100813457) (lf 981886982274367546) (lf 15100813457) (lf 15100813457)) (node (lf 4765294659) (lf 1080990361923141686) (lf 4765294659) (lf 4765294659)) (node (lf 778331) (lf 16846028880) (lf 778331) (lf 778331)) (node (lf 210014640652382) (lf 108862389141536) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 335889) (lf 3211591) (lf 122058139484216) (lf 335889)) (node (lf 11611234467) (lf 8412499018511429255212) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082885) (lf 8855473108646722584676) (lf 114912724082885) (lf 114912724082885)) (node (lf 66527500738633) (lf 6493974567954688507918) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5435957261) (lf 3449251) (lf 5435957261) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 963865983540707374) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132505178579145) (lf 1022439171270885398) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175177933) (lf 990893083023835156) (lf 16175177933) (lf 16175177933))) (node (node (lf 12416458905) (lf 1116988374160179246) (lf 12416458905) (lf 12416458905)) (node (lf 66524279136297) (lf 8855401024664405458996) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510288921) (lf 16845766704) (lf 6510288921) (lf 6510288921)) (node (lf 16443547829) (lf 14765178902) (lf 16443547829) (lf 16443547829))) (node (node (lf 55528894341157) (lf 1008918475643289676) (lf 55528894341157) (lf 55528894341157)) (node (lf 918844288368394372) (lf 8265123232001670463546) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 12986944728738332016672) (lf 5903597691702104670220) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3293453) (lf 96768029491236) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1384593) (lf 3359063) (lf 122060555403324) (lf 1384593)) (node (lf 90673421238059478307651620) (lf 981879282806997036) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132676) (lf 1022435872064864268) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136904835899593) (lf 792711603769704462) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1543675923) (lf 3506559) (lf 1543675923) (lf 1543675923)) (node (lf 16174686377) (lf 8043699246124900122670) (lf 16174686377) (lf 16174686377)) (node (lf 14698569875) (lf 16845586458) (lf 14698569875) (lf 14698569875)) (node (lf 1958119) (lf 5903651740395191353366) (lf 1958119) (lf 1958119))) (node (node (lf 14832378011) (lf 1035926879402246196) (lf 14832378011) (lf 14832378011)) (node (lf 1414163272303001642) (lf 918836583665713206) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 9150593986187843141784) (lf 124809065988156) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136356019618006) (lf 882809990904578074) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 8412526040113556504708) (lf 1035945570965700694) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430036163) (lf 8412679180088710447180) (lf 14430036163) (lf 14430036163)) (node (lf 1013430876934635680) (lf 8191029985643268849676) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3211553) (lf 6789194543922755797030) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 155655) (lf 3260709) (lf 8560118003799113007142) (lf 155655)) (node (lf 56628540153895) (lf 1117010364392734806) (lf 56628540153895) (lf 56628540153895)) (node (lf 1646665) (lf 8412697194487219961932) (lf 1646665) (lf 1646665)) (node (lf 1859779) (lf 8191075021639542636556) (lf 1859779) (lf 1859779))) (node (node (lf 7379454317793767374980) (lf 3227993) (lf 13154893892) (lf 7379454317793767374980)) (node (lf 97318390292621) (lf 1116987273641377836) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898083468) (lf 16845471756) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9150666052579048063144) (lf 8191183109130111352846) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 12013707411) (lf 119855827861509) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 9150503890549486485550) (lf 3959857203) (lf 3959857203)) (node (lf 5973254165) (lf 124805307662368) (lf 5973254165) (lf 5973254165)) (node (lf 62129856716849) (lf 84672461881366) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14832378005) (lf 102263507337270) (lf 14832378005) (lf 14832378005)) (node (lf 105015911276715) (lf 1080966172666970166) (lf 105015911276715) (lf 105015911276715)) (node (lf 1558297154224209946) (lf 1859644) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 1693419988264353848) (lf 12751945754) (lf 1693419988264353848) (lf 1693419988264353848)))) (node (node (node (lf 1335435) (lf 3375413) (lf 8560118009296671146032) (lf 1335435)) (node (lf 1384489) (lf 1080987064931844192) (lf 1384489) (lf 1384489)) (node (lf 14564270277) (lf 9150566962934502342742) (lf 14564270277) (lf 14564270277)) (node (lf 8707908163813707907236) (lf 12751831052) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 9887652990688889487364) (lf 3424613) (lf 999920076709412932) (lf 9887652990688889487364)) (node (lf 11142328842320922066958) (lf 8265105209906579554348) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16040845455) (lf 1022399588717477908) (lf 16040845455) (lf 16040845455)) (node (lf 1958125) (lf 999920073085534222) (lf 1958125) (lf 1958125))) (node (node (lf 5838675991) (lf 1008900883591462956) (lf 5838675991) (lf 5838675991)) (node (lf 31339638464533) (lf 8855464071760653877294) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748119) (lf 1022424878559035428) (lf 119311441748119) (lf 119311441748119)) (node (lf 1085498367650955440) (lf 8191102048734865047574) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 6375563279) (lf 131948911968261) (lf 6375563279) (lf 6375563279)) (node (lf 12819308721) (lf 1026940568519524406) (lf 12819308721) (lf 12819308721)) (node (lf 14832853197) (lf 1022435875957178438) (lf 14832853197) (lf 14832853197)) (node (lf 2056379) (lf 104464342548512) (lf 2056379) (lf 2056379)))) (node (node (node (lf 122887) (lf 3506491) (lf 12348522552) (lf 122887)) (node (lf 12416524453) (lf 1117019160351539302) (lf 12416524453) (lf 12416524453)) (node (lf 1663115) (lf 8855464095949909688410) (lf 1663115) (lf 1663115)) (node (lf 1908841) (lf 7231799294908138962958) (lf 1908841) (lf 1908841))) (node (node (lf 9961448974183116652550) (lf 3408241) (lf 14765654096) (lf 9961448974183116652550)) (node (lf 8781442908838841073806) (lf 8855473077860397006892) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 101553901350691461164236816) (lf 1022405086409916438) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584194661) (lf 7231862348601457147924) (lf 7584194661) (lf 7584194661))) (node (node (lf 5972893717) (lf 981880385204600878) (lf 5972893717) (lf 5972893717)) (node (lf 1098979476296204436) (lf 8412553066105004310580) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9076798002144061472918) (lf 1044959919260631078) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023635) (lf 999903580947988502) (lf 2023635) (lf 2023635))) (node (node (lf 2617548835) (lf 1026922978548154426) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 8265060181606887161914) (lf 14161600707) (lf 14161600707)) (node (lf 14967070935) (lf 16846094424) (lf 14967070935) (lf 14967070935)) (node (lf 3547567) (lf 999920074293493792) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605869320014184452) (lf 3490125) (lf 122058542137404) (lf 79791760605869320014184452)) (node (lf 11745452171) (lf 7527082324569524437036) (lf 11745452171) (lf 11745452171)) (node (lf 121509793849485) (lf 1022399588180606988) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789404901) (lf 7674566188674247294990) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10805715087) (lf 3391869) (lf 10805715087) (lf 10805715087)) (node (lf 132503030849709) (lf 1080959575597170734) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353681) (lf 1022405086678351898) (lf 132506252353681) (lf 132506252353681)) (node (lf 1080994217999302828) (lf 12751896596) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 6107389979) (lf 837768490630152199) (lf 6107389979) (lf 6107389979)) (node (lf 11511308765289616048152) (lf 9150566944242804670516) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123709622509769) (lf 1022431476971077688) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121147479) (lf 990879889286758426) (lf 8121147479) (lf 8121147479))) (node (node (lf 99517145063587) (lf 1035940073541779532) (lf 99517145063587) (lf 99517145063587)) (node (lf 1630279) (lf 8412724206189379584058) (lf 1630279) (lf 1630279)) (node (lf 123710025179345) (lf 855762003921321996) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227925) (lf 104464610983972) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 286739) (lf 3260711) (lf 11140562982) (lf 286739)) (node (lf 88858040197222780681601030) (lf 1026940570868416602) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047028807) (lf 8412724216084984234060) (lf 7047028807) (lf 7047028807)) (node (lf 13134568226422340206660) (lf 8191093036038052151308) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 1812062219) (lf 3391835) (lf 120960776126552) (lf 1812062219)) (node (lf 792728653582860428) (lf 8264979109117012951084) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966988999) (lf 1022407284896333838) (lf 14966988999) (lf 14966988999)) (node (lf 9150666052578913616040) (lf 999877188910546958) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14161207443) (lf 94561624227845) (lf 14161207443) (lf 14161207443)) (node (lf 12550840499) (lf 8855401021365870575662) (lf 12550840499) (lf 12550840499)) (node (lf 186922480205844) (lf 1022425977802244128) (lf 186922480205844) (lf 186922480205844)) (node (lf 13577312605488510795824) (lf 855771900197208086) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 120957017735316) (lf 112159246352438) (lf 120957017735316) (lf 120957017735316)) (node (lf 1126004372998078634) (lf 1008918473160097846) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 122610379350219) (lf 124809066823768) (lf 122610379350219) (lf 122610379350219)) (node (lf 136905775325369) (lf 999920073890840602) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1597603) (lf 3424567) (lf 11811651632) (lf 1597603)) (node (lf 7046766631) (lf 1117015861950873696) (lf 7046766631) (lf 7046766631)) (node (lf 15638143177) (lf 9150593984532266614870) (lf 15638143177) (lf 15638143177)) (node (lf 57731273252903) (lf 14765096972) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9887797121270329483268) (lf 3408231) (lf 8560226107782356140102) (lf 9887797121270329483268)) (node (lf 105015240155303) (lf 8265123224305089069100) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071978771065159822) (lf 1022413882368851988) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1941675) (lf 5903633724897170210836) (lf 1941675) (lf 1941675))) (node (node (lf 118207768879251) (lf 1035922481355735084) (lf 118207768879251) (lf 118207768879251)) (node (lf 11363464594523139899412) (lf 9150666020136072118318) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 135804250415303) (lf 124809335046180) (lf 135804250415303) (lf 135804250415303)) (node (lf 974899) (lf 8560081966206000955414) (lf 974899) (lf 974899))) (node (node (lf 1288081172219478030) (lf 136347495350277) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 104465954111648) (lf 1026943867054456886) (lf 104465954111648) (lf 104465954111648)) (node (lf 53332690034775) (lf 15235334214) (lf 53332690034775) (lf 53332690034775)) (node (lf 25502253116) (lf 882809991307231264) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 1171591) (lf 3277117) (lf 107764488110136) (lf 1171591)) (node (lf 15637881001) (lf 1117024658043895920) (lf 15637881001) (lf 15637881001)) (node (lf 44535388921869) (lf 9150666044325327929434) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454243913) (lf 82472901722126) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1187857) (lf 3391859) (lf 14765719640) (lf 1187857)) (node (lf 1450033) (lf 8043591159733843034158) (lf 1450033) (lf 1450033)) (node (lf 14027432081) (lf 1022418280549646358) (lf 14027432081) (lf 14027432081)) (node (lf 893029) (lf 855775198597922836) (lf 893029) (lf 893029))) (node (node (lf 10268893333) (lf 1026916381478387758) (lf 10268893333) (lf 10268893333)) (node (lf 11437512781245968695334) (lf 8043699249423435006004) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 5973401673) (lf 1022424879364341808) (lf 5973401673) (lf 5973401673)) (node (lf 2056371) (lf 990900779739562006) (lf 2056371) (lf 2056371))) (node (node (lf 12013838499) (lf 1080966174076698682) (lf 12013838499) (lf 12013838499)) (node (lf 6778593349) (lf 9150503897146556252218) (lf 6778593349) (lf 6778593349)) (node (lf 53332690018337) (lf 2056412) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227913) (lf 6789149506826970382372) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1384583) (lf 3293521) (lf 13153894460) (lf 1384583)) (node (lf 1417261) (lf 8412526040109193527340) (lf 1417261) (lf 1417261)) (node (lf 130306960662733) (lf 1022408384273760268) (lf 130306960662733) (lf 130306960662733)) (node (lf 132506789404873) (lf 6125057700878335901710) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11879456909) (lf 3506557) (lf 11879456909) (lf 11879456909)) (node (lf 16174686383) (lf 8043618181331607306286) (lf 16174686383) (lf 16174686383)) (node (lf 745555) (lf 124807321698330) (lf 745555) (lf 745555)) (node (lf 7584210991) (lf 108861583835156) (lf 7584210991) (lf 7584210991))) (node (node (lf 14698111115) (lf 981883683739484212) (lf 14698111115) (lf 14698111115)) (node (lf 136901614280873) (lf 9150593965840568942644) (lf 136901614280873) (lf 136901614280873)) (node (lf 136903762043033) (lf 1044959920468590648) (lf 136903762043033) (lf 136903762043033)) (node (lf 974903) (lf 747682204565684250) (lf 974903) (lf 974903))) (node (node (lf 99517413531813) (lf 1117004866834595916) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736542807803314182) (lf 8855464078357723643962) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 123709890896033) (lf 6051198665889813790732) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211543) (lf 999903581887512612) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1138821) (lf 3522861) (lf 108862791794726) (lf 1138821)) (node (lf 96218610196643) (lf 1080983766396960858) (lf 96218610196643) (lf 96218610196643)) (node (lf 5973352521) (lf 8486529206778466173004) (lf 5973352521) (lf 5973352521)) (node (lf 130307766132901) (lf 91268860657676) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 13624254603) (lf 3539291) (lf 1802430) (lf 13624254603)) (node (lf 1062944631225090188) (lf 9150422824656682041388) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966988943) (lf 124804099702798) (lf 14966988943) (lf 14966988943)) (node (lf 892971) (lf 120959030902798) (lf 892971) (lf 892971))) (node (node (lf 1220629) (lf 837764092583575559) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 8486484154289517969454) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 1022439171941974048) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507057856721) (lf 8191075027137100775446) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2214813719) (lf 119855827861558) (lf 2214813719) (lf 2214813719)) (node (lf 9224227823600260169882) (lf 1117004865827602486) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245001371) (lf 1859774) (lf 122610245001371) (lf 122610245001371)) (node (lf 136904835801273) (lf 90170691190816) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 172037) (lf 3211577) (lf 990906279042613296) (lf 172037)) (node (lf 3825606697) (lf 1080989263820882020) (lf 3825606697) (lf 3825606697)) (node (lf 6107521091) (lf 8855473100950141190230) (lf 6107521091) (lf 6107521091)) (node (lf 131407277777063) (lf 8191020979543525720078) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11611021453) (lf 3178857) (lf 999920076843630662) (lf 11611021453)) (node (lf 131404458762415) (lf 9150566939844758159404) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843418185) (lf 1130511268542185492) (lf 62127843418185) (lf 62127843418185)) (node (lf 1958059) (lf 7969669061156398088212) (lf 1958059) (lf 1958059))) (node (node (lf 117657878806662) (lf 810743599364210734) (lf 117657878806662) (lf 117657878806662)) (node (lf 134702591025317) (lf 981883680853508148) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211661586583) (lf 16845668388) (lf 118211661586583) (lf 118211661586583)) (node (lf 1666396739890462770) (lf 101165136543766) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1319065) (lf 918836587625283642) (lf 1319065) (lf 1319065)) (node (lf 104465954111648) (lf 1035953265466703926) (lf 104465954111648) (lf 104465954111648)) (node (lf 794719) (lf 1022439175163199568) (lf 794719) (lf 794719)) (node (lf 25636552814) (lf 8191237162221244547104) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 598023) (lf 3260741) (lf 118759604551736) (lf 598023)) (node (lf 3959791659) (lf 7527055302971760164908) (lf 3959791659) (lf 3959791659)) (node (lf 12248998395249496195084) (lf 8855473106447699329120) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 66528037642341) (lf 990876589946519566) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5435957263) (lf 3375481) (lf 15571058792) (lf 5435957263)) (node (lf 62125695688721) (lf 9150395804158429397038) (lf 62125695688721) (lf 62125695688721)) (node (lf 15101206673) (lf 1022435872735952918) (lf 15101206673) (lf 15101206673)) (node (lf 892973) (lf 8191147083631627206676) (lf 892973) (lf 892973))) (node (node (lf 10805780629) (lf 1116988373152940037) (lf 10805780629) (lf 10805780629)) (node (lf 1515577) (lf 9150503893848021368884) (lf 1515577) (lf 1515577)) (node (lf 53332287348761) (lf 1022439173015715888) (lf 53332287348761) (lf 53332287348761)) (node (lf 9224480056518695862450) (lf 114359276273686) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1351717) (lf 963882479503720524) (lf 1351717) (lf 1351717)) (node (lf 125907571876035) (lf 8486466146488078221370) (lf 125907571876035) (lf 125907571876035)) (node (lf 12986944728738332016672) (lf 15570108515) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3195149) (lf 6789194542823244169252) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1384581) (lf 3424597) (lf 13959299132) (lf 1384581)) (node (lf 33538393350157) (lf 837764092583657516) (lf 33538393350157) (lf 33538393350157)) (node (lf 121509793800333) (lf 1130511268005314572) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905372803301) (lf 855775198195269646) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14027202705) (lf 3408255) (lf 14027202705) (lf 14027202705)) (node (lf 11879686289) (lf 8855274920576303972398) (lf 11879686289) (lf 11879686289)) (node (lf 14430134467) (lf 124809334964250) (lf 14430134467) (lf 14430134467)) (node (lf 16175194343) (lf 14765162516) (lf 16175194343) (lf 16175194343))) (node (node (lf 981886983751221386) (lf 1026919677798285319) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1116994424494424216) (lf 8855473082258443518004) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1008925627905540248) (lf 15235268668) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16712130791) (lf 101165404979226) (lf 16712130791) (lf 16712130791))) (node (node (lf 6641602578041397330052) (lf 1008923973335646294) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14430052551) (lf 9150666026733141884986) (lf 14430052551) (lf 14430052551)) (node (lf 1013431976714764448) (lf 6124994649384040972300) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3490079) (lf 14765293604) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3211569) (lf 14765309990) (lf 1204359)) (node (lf 8486285992611741450374) (lf 1026943867054456839) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399367) (lf 9150621000632472748108) (lf 14027399367) (lf 14027399367)) (node (lf 130307497435301) (lf 990893082486964236) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 11476885643) (lf 3490145) (lf 108864805060676) (lf 11476885643)) (node (lf 11142049619144025096206) (lf 8412634126500250615852) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 14966939791) (lf 124809334865934) (lf 14966939791) (lf 14966939791)) (node (lf 811083) (lf 107761669537806) (lf 811083) (lf 811083))) (node (node (lf 12147957909) (lf 981879285692973100) (lf 12147957909) (lf 12147957909)) (node (lf 33538661834789) (lf 8486511175887282241582) (lf 33538661834789) (lf 33538661834789)) (node (lf 103367511432038939215151126) (lf 1022408385884373028) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1085498367919587536) (lf 90170020102166) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 6375612439) (lf 125353251864630) (lf 6375612439) (lf 6375612439)) (node (lf 4094074925) (lf 1035945568885194806) (lf 4094074925) (lf 4094074925)) (node (lf 9224362949183415074970) (lf 1044959921273897028) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9187586568371679461560) (lf 855785095008026656) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1220741) (lf 3359035) (lf 14765391920) (lf 1220741)) (node (lf 11879653543) (lf 1117018059967332359) (lf 11879653543) (lf 11879653543)) (node (lf 14698520779) (lf 8486511200076538052698) (lf 14698520779) (lf 14698520779)) (node (lf 9076870068535266394278) (lf 6124994650483552600078) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7527046280383705464964) (lf 3359083) (lf 990910679236673616) (lf 7527046280383705464964)) (node (lf 105015105872015) (lf 9150593961442522431532) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192721) (lf 1044959918052671508) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056363) (lf 6125039689778361270292) (lf 2056363) (lf 2056363))) (node (node (lf 3825410071) (lf 918829990421299246) (lf 3825410071) (lf 3825410071)) (node (lf 1098979476296319140) (lf 7527109350565335220276) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076798002144061571270) (lf 1022425978204897318) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007251) (lf 882809990636142614) (lf 2007251) (lf 2007251))) (node (node (lf 1843361) (lf 981886982408585274) (lf 1843361) (lf 1843361)) (node (lf 13356277955) (lf 1117019159478976566) (lf 13356277955) (lf 13356277955)) (node (lf 778327) (lf 124809335472216) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 990906277968871456) (lf 3162371) (lf 3162371)))) (node (node (node (lf 598033) (lf 3227975) (lf 127555697705016) (lf 598033)) (node (lf 12550774955) (lf 8486285994806401679404) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301387) (lf 9150666049822886068324) (lf 121510062301387) (lf 121510062301387)) (node (lf 108807456308923179341512744) (lf 6789122473134578204686) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3288604689) (lf 3473785) (lf 3288604689) (lf 3288604689)) (node (lf 11216124826914795094032) (lf 981880382318624814) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132506252353741) (lf 1044959918186889238) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175177901) (lf 101165002326036) (lf 16175177901) (lf 16175177901))) (node (node (lf 14563942553) (lf 98964972421172) (lf 14563942553) (lf 14563942553)) (node (lf 66524279119897) (lf 9150548929844295155764) (lf 66524279119897) (lf 66524279119897)) (node (lf 8120901705) (lf 124806918275128) (lf 8120901705) (lf 8120901705)) (node (lf 136355885383860) (lf 122055857782806) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 88253503491431971867082756) (lf 1008918475777507404) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412634141899923931268) (lf 8412697184591615311930) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401054597152) (lf 6051171644292049518604) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326221) (lf 828752495416639524) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1646737) (lf 3408215) (lf 1802300) (lf 1646737)) (node (lf 90673421184014633310388236) (lf 1008900880973873196) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8117504253868195217548) (lf 124809334849548) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835899561) (lf 855780695753490446) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1812111379) (lf 3539327) (lf 1812111379) (lf 1812111379)) (node (lf 16174686353) (lf 8265060175009817395246) (lf 16174686353) (lf 16174686353)) (node (lf 981902380672499858) (lf 1022407286104293408) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16040911023) (lf 855768601662275606) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094669) (lf 1080962875541815348) (lf 10403094669) (lf 10403094669)) (node (lf 1414163272303001626) (lf 981886979388424246) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 1117015867454455960) (lf 15235514428) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2039929) (lf 936853186433122330) (lf 2039929) (lf 2039929))) (node (node (lf 8412526040113757855876) (lf 1035945571099918422) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15503777987) (lf 8486466156383682871372) (lf 15503777987) (lf 15503777987)) (node (lf 827491) (lf 82472767504396) (lf 827491) (lf 827491)) (node (lf 3244321) (lf 8191147093527231856678) (lf 3244321) (lf 3244321)))))))
set_option maxRecDepth 524288 in
private def p41823 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe4a90bc2650d85485621a90eca3ab227c44691d4a427132c2fa51f9a3f22202908c6e52395483e12f91cb817a0a52446d1cb1119483647a888ca3ab161c2c2869b23a9482e37a9154a27b1e9c0ba844b227a48263d3826b02ea0e52903d0e11679481637c9182913f23cc47b87c90f86239444792048f8b1f1444f519f80ce467c1b352058b0e480e34a87a8a403042c09b51eb8a9a147a8f4c6d70af31ebc3da45758aea020c2bc417382e616dc5b74173a3d609ac13482650d821adc2d687a7130a26042de85bf23d22d9c5af817300620ff425984a909ae03328f7c6d523ed47ae8f787a723d60e5c2de854782e22d9a2a0c5470e8e15028ffc6f523fb1dbc3db51eb8eaa16fc5af8317062a1d242d68985130247ac2de85b716ce2dbc0ba803107fa465c2a4856b026147ee37c86c2a3df47bc8f551f991ba23e28f9c447088600c28f7c5bf16be16b43d38985130216f42db8b6716de11140ba817309ea474c2cc85a316ae1b548f791f316f247de3d491f5903a47c28f9c4030ef6191425984a9057e03ac06651f18ed61bc43db51ef8dfa1be45bc8b7b0ed647348e451ed8c0218d28f5c7a723d316b42de85bf16ce43cc5af51e78c0a1bf4201877b0c89479621d91ce8f671b543d947af903a1eba8f1c243047a18928e3c6b9010a090c11e91c6a1bf1814304821e912b225486f9154a3c31f1444a51df91d2223a8eec44b23b7112401851d9888210f4018513f8f6a44fc44751d7a38223e28eac72d0f69474e3038609006121964658864918f1c3447388e9118d474687388c4a39f1b948c151cd91e6472e3e488e50f51472637687b6a38f1ab421d844307ba189a8e2c1d30449470e30186e3230520768d688f28f8f1f1c40e48199032470646e88b0a37f095416982a0a37b1dbc59e51bb8f7a469c15051b9817a0a5a8dbc259236b0c241c251b389da14728d8c4f50b3146be44691ad91ea23928d5c7bd234e0a928d4c8cb1035469e40d88cb11f5469610e86ff0441468e0818120a3430d94033919f907618de46187d08567014c31b82b3043d0d1e020823d039607ea19ec33d0e820d1a8cec053047e0abc10e519b89ea166a084c109020e1d5a02cc05d00b202340535199861e0e3a8cbc7490eaa14fa8cac5230a561d5a8c9c03f02b2021a8bac639084645d28c8c1cb03f1463e1ce8840a31b460c36187a502ed462e11f823d0521462637086dd0d11461e24d9185080a123c1df847ca30b107420f847ca3071e9c12f86c2a3031bf48bfc43b0d8545d60299174a2fb014c1208086a2f708dc1b040018016000411981dea2f310fc361517791c6207a8bac221005e10128b9c0550846021a8b8cfcd0e123f028b7c3a71f3945b60bc8344a2d706141a2480391c6200a8b3c23d22cd45a61d49014a2cf014c0e58220a2cb014c11f8222800b0034002800100ce0fb43e5885b91c2216a8b1c4db010d4586446915f8f92457647287b0a2b720fc42387c90f8a239444a85870d2a1ec28acc25f052e060c1ca515786e60dd404351558ede1ef28a9c42d010d45468a887b111ca1f2441f88cd06fa1a8439b51518d261a5c39b837d11a22374421514f80f615da8a6c4ed0a9a14728a5c701096545263bc856d0a7d451e47a883ea28b0c243b783852287447c3db5141a236175289fc7c311ed44f63aa85a08d0f1a1c2d051038f4e440a88bc5ff0da6445a89dc30f068944e62a685d4a26f11142ce51358c06188a899c7a5087e167a898c7a521e544361b68340958f44345638c60a25f109c3cc512d82ce0e1288dd0e71135438e09581aa958f16dc8718bf322361f244728ac6a2571ebc62ec69706f92b1e5228a430f5a1ea41ce839b0d8a1b3c36a8ac716ee317460e80bd06da1d6c30181f5052e0cfc1a3862b04ba0984083912987b200c2893c1b703de021a892c7a509ea171c2228598a23720fc47987b90f761cbc3b6869d186e0e140b28167189644163d284f50b8e11142d050e38b6e441447287c911e6438a882d105223644943d3839504be4394563512582ca1ea434886950f7623dc0b887c31896223c2c3511b94861d043a48317061e0e241c38b7722162b1c3d486c50daa307405e829507560e9c3ce818d02b60482885c6d722154416882826504be2cac56386f50f76445647987c911ca4392885c39f0f55441687188f70f86223c882910b1895210688d87c911ca445442087c3224723dc890c7bb0d221eaa88fc8f7223b23a4420511b907e23cc1bf872f0f714466183837ca22f077430951158702444e34b87aaa21b1d8c2db910d222323943e488f30f71443e3d3838ea21b1dfc3d487ad0d8a1b3c36a86d718ba30745638603221a2fcc1cd8b77017a1d740fa82990c4a18ac17984290d1944363d3910104be312c21f81710b4e4372885c7a702e20e4a884c88d111e1f243e188e511ee441e3d486910f6944163d390e311e61f2447287a90d2a1b5c2c38ac702ca440e12f8392a20316dc87fc76321fb1ee487dc8f70f86223c47987c911ca43e63d490f78d2a43b287ac16704b2161439a8384a1e7111427a85a0a1e30c241c150ef862a0882876c4ef0b0543ae1df841d0eb20f82874c1670701439e47a88f2a1cb1b5c3d450e3977a43863b787b8a1bf1f1447e50dd8b3e1d541ca50db8b3e1a1e27d84fd00611a1634280850d0d) (q (ReplayFast.packedGroup 6 0x16f43618991132a0e2c87952cb8c0a4b2a96bc2f904be0a4a96ac5ff1146204c308827d25a7191c1678720902b232c40a52d19fda3b941939046a59f00fc020875b22754b3637c84d50961446612c9118a59719b43bb8cb6a593080416782a0a58f07747f652c58df2135439252c38cda1bdc390524b89e216e42c251ad8f5646b492552c18b721ed295fc03f007a006400b8195031a16440bb515fa2be20fa95ec5250ead4aee12c837ca5730be414c52b7807e010495752b5807e010489d52b3807a0104173825b05254ac61068fd4a55f0db419e52a38d6e1c9294fc5c50bf54a063068dd8a4ef08a46a35275a546019a775c067254602ba774c6f9099a1c7a768c03f00863b44774862f1dd549c647a883f06f947a637c84d50e3d34a637c8720996f1bdc31f4c778ef215a43cc49798df60bbc390492f8c061d6433b86228e971d2c01e8041125e25e435f8cb70e3a0a4c266866d0f4a1e9c694864718ed22a646588a89a5327944da891913b21dac378839d1a5213544ee4cb78e9600f4021892f0cda191c4bc86bd0d661c9424082f9196d34a62d891e8996f1e943d38c7713ca26d448c89d90ed60e7427791510612262a63bc6cf007e00f402080430bfe1d3c39d83d10c1e31dc65b8d29114e237447587b104f20ca41a2890aa2fb1bc43184db191aa1f3c0334887898a21a693880668faf0f9c256474b8e761d0c940892f0d061acc94f872512f245f493b866d0c161d3c3a586bf0e061dfc6de8d1d01c21f5c3cb82ff010e15bc0aa815b198600dc4438db108160d0417c82ef03fe21a48b281d49b47019c93a81de990f229c46e88ea910f330c01b80e1080a00bc1df8da308220bbc434cce5009235cc0a4821f1a960d2c11691a08faf36f439d874324ee3474070877f0f3a371c20b814b0ba61314435886911aa238c44387d70aca144c9578405077e368c01d83d10a0e330c6e79193031603a46438ca5011602a2957c6bd0d6636c428c8ce502a6021c07484aca55b054c04352ab855e087a93bd28324ee1e723f6c8e10fd94aa62b98086a4ef057493b48cf91d2233c39b47e591c61f928bbc7d722ee0b82953c39b151d4a9603380a725474a143e652a18ffe06d294fc4d50f4a13342d58dcea53b0554098529b85be0d9441c8820a53315cc94bc4e7010d4a5646e882ea52716ac0ca48d191ba234439b529191aa221a3f0c8e10fc14a3e3b586f1095e12b42d683e70f7a475c318528da4a621128bec6bd0d6645f2943c869250b238c3eb528382be49de0798086a2fb013c02a84ac925f25e494086b30e421c7c49780410086376c69b860d1b4525f61ce839b121524be07b873b0e861e6c12592830e961acc3d3808722fa008402a863f06da0be41d39277250a27344be892f03ba0e6c7f352859bb6352c3178db092f34a043a587430d661cec94289790cee1c8438f86230f36189412580f70086021c010927784960db417c81f692f34a04359927712f2092c3418720a5031d0c359873b0d021c7c4e4c42b0f3125e693b89c90f4e362417f8978939349dc94286bf0d661e9c3928d8912f203c414a836d13924a045a349c987364a1a4bcc36d12f2455c4e3839b12e925e64e4839b12f14a2e07a8086a4ef4a143a1873b0f361a0c3409276a51306c41dc52779b1249dc1cd9288a4ef1acc3d389c9138e49dc9458086a5131d3c35f873b250e4a241a0528b8e4a03d41dc5289873a00fc944892b010e499c0dd83b8a5131afc17c83b9030a0a52943c97912ea0e74043926714de02dc14a52858e9e1d0c3d3873b250619dc6c483750f3a35cc0af815b0682330c1928b4707720e7417c8a6ea5071d0c39d879902c21e6a940c39f152149fe1e68508a4fb1364392527b941e28340435279943a288404352779392271c933527590061f32938d2710f9d49ce443927191aa21aa937c2fb010d201646a8804a4db03ac043526b82c2021a934c5690a85499e17f82fd010d499612b839d0701498e37d82c8a4c304fc0a6851e90930e04424858aa36311148d8525fa47e167c36184fd09f6098492ec25d0061496e18b831523b149661848167225a1614424c84910aa225a91dc77524752cf659e81731695495e46e8880a4ab03dc04351bd90aa212259ed1bd167a29d436f8b7b0dda1edc921c8f311ea23949215253919622ca59ec6c5073a457c1ce883f167949462a690d0967b095c59e924f86120df2926c4030c79492e479883f0f6e4926397837ca48f1db42df87b4a48b451c47252438d8a1ea22d7c4f10b5e160a3e4c8e911391f0e0b892188a8f05c488141738a8e223c3e188f702e6481a2a3c7c902e605942a352418ed61bc43da523f8d721d442cf523d888a1b0a91dc12b06a9151e91b8546a4731c0436147c98f92486456b523789de161291ac4cd095948ce21d847ca46310a404347c982e61bd43dd88f30f92239490d8b5708761ea436b86c90d9e29d45bd8b750df2470a8eec7a721b60e5486e8315062e477231bc63700cd436e3d386c104d209ac86d522f8ffe20e646a8838a45b1b24387483d913220f2915c4f10a3d48a631c868aa44f1b7438f52258dda1ed2911c6fb0e49230646086a4a4431b7c22291faa3b71e9c3aa8315062e476c2d0521f8f4e166c3aa8396a26f1e9c89b521d8f86239a90dc6d5239948663d382650746) (ReplayFast.packedGroup 6 0x57c0ad8fcd1df603f44738ae5053a065c75692e31f29239e01b87650f06237c46c88cb11d222cc47386310f56102c192806702321f943e64add80f62b74169829d1d5a4b4c0668a7b0136024414a4adda1a63d8456e92d30aaa067457081c122e14b6e111808725b64bbe2bd92cea5b74bb497292db0c9a1c24572829d25e23a8a96dc13525de2b9496d8b9ea5df4bbc979c29d1d5a4bc607383b8a5df1d948658707026a3d846eb8add25de152c3c188df11ae232c47a88b311e618c428d9224a5df2b747b092d321a606742aa917103862b82976d2e925d604d40aa92cf0e12414c3c090c2a5d74bac801902906963cc2975d2e50e12414c1a58f56a5d3408c82f834b1ec2480409a8151026e01ec970d2e11f994b9e7b88f9b033239ea972d0230e124062971c09901994b8601280cd25bf3ab40cc8f949e5f4004813834b1e5d4b76106812b1e514b6e14e92d325b315f496ac1c307714b4e7b090d31d5a145c28c90d9094642f2790c12b041a3c82967d04320761e0481443c5896212bc1e28404a563101430383c70ead4abe35d826b04d21d5c954c4f709f200c293ecfad20ee174c83d52698d761ae405191d2a49b06540c78093017d469e3788632a25f1cf43a28798a1df013c02982c6a023469c1534fd18eb219dc3cc4f658da6077413e4f1d8ef21be4302866d24993c6e02a85408d4b1bcc3b587bc85f70bec3524f119d3a0a7480a4ed18eb244bc3114ecf8ef2150c39f879c8f47097c0bd82948f431e8439c87a29d9b39bc2fe4ebf89f23992758c421084e0f2a737c571255139a60aa81530f3939962b785449c6b15cc2fd4e158df210ec2574e0b8ade1502511c06f004207ea496ce651e22068c7b2490b9ece3c540d18e68907f1be426687248d4b1be493e438f8e9601dc0208069007e1a944bc866d071e20fc957890a907f00fc02092af0e9601dc03486a512f219b41c78043125e20fc36b892d138e28c412b8a22925b01dc4bc866d00d20e3c4964df7914e237447587b0925b1b5c4bc866d0c8e0bbc37d8725125a13542ff86d712ca272c4e181dd0b6e184492090e7114524b612b892d12f6288e37891ac925b095c0ee830724e24b5241fc6a512f219b49598043125e24b449486cf23ea1eaa1c7c2ef0df609941d182c521de0e3a352c03f00824abc352482f8c021bcc3b98df69027096441347c98f92239a352c74b0d4a242c021892f00d2006c03b8813043a4b2c417893712ea25944bd85ff04b20c2441f837c905f01a403b801b0e961a944858813043a4b2c021892f144620bc4a789c71462095488c8601107f08343b986f3108a232c40d88b30df20a849698632905f1d2c352890b1026288c182883f105e24f241fc74b0d4a242c4098a2303ba006c36b806900ee087412a8e0b223220fc47a86f925a9382e0ee92cb00824ac44e54df7841a18ca485c03d00824ae44be8965073e2452409c6a51216204c4af48278dea46b2409c6d7008624bc019877f130e267c481893b04b20c1c88c85ff03ba20fc47a88a31026209c308861304fa0cac1978239082a0b446f0c145234120be12b882f06f9242e01e804114464ae44854a238d4a00f402092b9008624bc484891512524464417c6cf22bd206639f85270f391a96967806900ee006c10e92cb008200f496b8043125e1a945118819105e0e7c49b897b041a3f4c13c8e12905f00fc0208909121624b41068fd306523b3a40cc06900ee006c10e803d0082010c6fb876f105e24dc4ba897b0dea09542ff820d20223f4c709860d04ea18cc40c82a0905f01a403b801b043a20bc4a78de1146137de484892d1bc308348054a23808200f496b899f12be2444417c1dd105d22fe478910a905f01047f846a580d201dc00d8075043a4b2c020803d25ae010c49780730032005c06681310d4a1dbc41788bf073e24dc4bd86f504aa08345118f1b1cde382c0d482772375288e12a86f504e609e48dd8df70352378245fc01700e601a4066803f00822424485892d041a3f5419183291d9a38d475883a9033a3afa417c043125e01dc00d8069008200f496b821d2596288c4a78975125228c412a8305041a442c37a876f11da23ac47288cb11ba23d440d882f11e60a9c45f8354944701dc00d806900ea010401e92d7043a4b2c3b7801902621b3c7688a23126e25ec37a820d1fa2385446588ed0f55385612a85ff007a010c40d88b3054218cc13a860d1c29288e3b78041060a07747e892d912a21bd451187791e3a27f2511c6cf0bfe49a496e88f5119a23cc39b87bd09d616b42df8a22a4d317fc39f915d11ea233447987370f7a13b42d68a238b6e27f49348a22a5b30c143b780410de2083496c877912863c760958f1ca5b31b3c2ff92db25ba23d446688f30e6e1ef427585ad0b7e4b6296ec5ff1146209c308832b0c8e0d5c3cd52db8bfe1cfc8ae88f5119a23cc39b87bd09da16b496cc5b7128649a44a5515d8d9e4572768c6cf0ede4b2c0208909121624b437a820d1fa21eac18285ff11da23ac46588dd116620bc31a8633069e0f9c323860d064e3b42879c6cf0f551a96020803d25ae006403a80690262005c03980cd133e257c49d891113461b3c37a839f04aa07743b586f900824b5435288f51992323c47988bf83521ef2352c5ff25aa23d445f88f30d4a1ef421985ad0b7e))) (q (ReplayFast.packedGroup 6 0x166e3d2859a872f1e9c1cb45a18f4a16822ccc7a50b31167e3d2859e83ab18240ea43cb8c0e0f2a322c6050c8904ce0288132826f014409b413580a204d2066c04f019902fe01e80be824300fc090413180a204c2312c6030c4918a630186288c87181432146418c0a190231fc6050c7d18f6302863c83ef01040fb41ff808207fa0fdc04103f507f602081fc87bf010c1ef43dd80860f721f1c04307c50f8602183e087cb010c1f243918f4e0e421c9c7a707250e563d383948c4f180c313462b8c0618aa4d7c041144524be36d892e91e71b7c95948b38f4a48fa440c05321bd1f4602190ea8c471f44311481b873a059c8ad90e88fa32e845de8ae724861f3a383c27704e63842311cbbd17421dc409a86230e0e16fc8f888f911ba22043e886470f42152c8d98135177a2e8438387d115ce47c447d88cb10361dfc37989ab134e103c31788b320523cc4152823b024e23ca459c135177a2e8438387d10c5e103c3bf89ab134e08e4459807d04464b3c80448b3826a2ef45d087070fa208e4317840f07ce2b9c8f888fb1196206c3bf86b50de626a404388b3018212ac32387a10aee17a41dc48b38b7e2b9c1538255150a1adc4d589a71042462c07190188fa32b9c8f888fb119622cc2df877f0ee21bcc30089ab134e18c48d383e9040a1f448148f312082049c2538e8111e7030c8d047d1934e26ac3bf8ae70c0247c447d88cb11661dc48d382050de618c41f487d10b7e26a414e88b1177219fc04380cf1043471c2538e891e5e393a383cbbd17421dc457386f30c0226ac4d38135178247c447988fb11ea232c46b88b30e0e18c43c18785234e053428c8555040a3d5c6de8f308e0f2ef457391f111f2237444088f311ea23945d085bf178226a409a87071042088c56e808690432f044108ba08e0f2f045de864b1772191c5d087711352080431792ef053a18d404387070f0246ca31ac25103e607c44d74623977a18d43118135134e26ac5d0877f15ce18043b891f111f6232c45991a7040a1bcc31883e90fa226a44588bb90cfe021c79085cb019e16fc30091c70b921114978928ea38f3d7c797905c9e434b545d949af950a442c59d48b18d9e47da3e8d0cb20be410c8fa8f608f9f16fc35246238c6a2ef45d0877115ce1bcc30089a9026a2f04311807d044e1f443428603135e1f3c31988b111ba23e48f849af977a18045738ba11356269c09a90391aba3cc447381271d020f1406189af0b9626cc81a849b251d26be5e08ba10afa2ecc2aa903a8f9f2f045de8ba10ee22b9c3798601026a0a743e785bf0d4a23cc47d88f51196235c45987830a3218c23e8c7710de618046ed8dd920863d844738ead053a408c3198225115a00bc47a840511ae42f428c87828c6b26a43e889af0c6a400c6ae8d5b0446459c11281d11fba00bc36191c708762ee41ef860d206518d63bf8ba11356269c09a82390c6a01f406782232032402479484191e5d18d611c877f177a2e843b88ae70de618044d589a7026a3c842df86a511f6232c459863507ce103c9678225004e0334256843b25a7486c5ca52cfa0323ca48fac0e31e5f049c8d04f2195ce2e845de8d73201235c411281d10d8610ec5ca85bf1baf486c35247bf8f7e00526dec0e3136526be3e88ba113522f0431188218af62ef43258bb90c0626a441087812036459c11291e31fea00ac3ae812116760c9c77948218aa2415a3e8c7d10c8e1e842a58bbd0c5e2e843b88ae70b7e1a9447c88dd110246ca3e8cbbd0402191c4d48bc10c46192c1288bb903e607c459d8dbd15091f3e7278ce319ca239a327c7d101be038c7e046238d1a193c1118135010e188c3e78c6117822cbc7908c3a8f9f1a349774623826a088c3118c6117822cbc96e8c3a8c4726bc11c80cf026a088c31189a713562ef45d08ae70ca6208479490192012049c3c0806720361f3c2be88d50b9621ac2624821977a194c5d08239019e18bc14e87070f023cbc3e88149024e3c623e8c9ab134e019c3e787d111aa230c410883b1bad3cbe0738ea50afa17a41e24dd785c20d846ded1f522151c1e79b8e8920a2039c7d284a3033e4172311c9af026a088c3468add1b7a2cac383864b0c5e3cdc6718b271ea60d6c2028ad5077e1d743114dbd841a0a7461b812b25e2393a56ed0090f024b6480d49af84461a344d78ae725e6408a4d9c40b110d26be111868d25d11c1e0958b0e8c9f088c3838dbd00f604e456e8ae9177e26bc4d98f2f2086193c3288223200640e43179035080a00a401680cd026e3a0406b8dd69e5f4b9416b82d5053a3cbc384864f2342414a797d0cb20be3ab48d080cd081600a420290bc95bb01ec56e920102a204dc0168025080a03347978f9d1eea06647404f2fa5ca45c496f870921623a8c317829d165936f63838223026a021c0678add15d22efc4d789b31b7a410c32786511baf40a46eb8f309b7b04d456e89b3135e2efc06792e505aa0a746de87090c9e414c7ab8dd7827e46826dec135174615ec9694add95ba4bac7974adda5ca4bac82f834b1ec11c1e11192db00f61c1c967815f02aa3e74798819d032e3a049718f748e0f01ec97692e515ba1c1c900815125c204da56ec64d0e122b946de8dbb053a3a8c473c0cd0136027436147078456012c09c807b0d92375c865905f1ec21c1c0718add0a96) (q (ReplayFast.packedGroup 6 0x490c5d086a524bf23f43e29138a487171c5d590f78ed6442487b91f6a47f1d6433f879b0f421d1c2f58598a41f13c4900c4350b0547d62d18598a3c716942cc51c7848a07fa8e2c24d0d1146fe17b82f3010d46ce2848877112146ae27a85a10eae15240889190a2df0e6c3d89245223108160168130824f049c5de82050b5a16f42db8bab176626ce22284f50b32168c31ad1ef17290fae0858130840b049c5de916f0c6a45944108bc115ce1a9447b921d23be23e445388fb24a608141f58655978217145d9857f23de156c8678b9521f2169c5d543eb95ce1a9447d91a90de60fac8d190210a6218bc85d42058ed62b9c37989a720be432c319863121361e0c10283ab029a3f3407085d3136518d65de917d0c69193e2ad87828c6b45bc5e08ae7177a1a9447e87c50c6a2ecc2ad91aa8c6b2ef48b78bc115ce1dac35288fb24a623e445388f7243a049c8d988b11772193c32986550c6a1d7459d910b237e17148d151bf934e26ac2a5878706be171482090c901c60b863e6882505c118d65738bbd0d4a23dc90e89ad135218948b3863525aa021a327c6f3135a26a482f90cb0c6618c43c19043046e102c100814d053a193c31a8ead01ce021a8d9cbc1177a1a9447e87f711f2229c47d92530ed61bcc32386330c621e0c1f3854b2366156c5d951b38b8a150482085fb02460a740d881aca34f150429f84f9026145be0938bbd0ef2469c8b78bbd135a26a4126808723ee0bdc36b8a84a363170427a8598a2df1e6c3ac916ea34f2ef457386a50ef223f43e291a70eb21e742a58569176646ae94485d8a34f2ef48b7c8b11771188e3ac8688824f049c1e2c5bf1741049e311812710420f145e04ddb873a2e1a47ac25907090f168b28bbd17421dc409a8ae70de61a9447d88f9078a46a492988a707d623d4325862f1772376c25084050936466c017916f22fb1b148fb516f8c0644d4313873b0eba0914361828503ed376e57390891ea6469c1d58ea1033a3ef247ac7710c621e0c28c8f609043093434643eb95ce42647af91a707563aac0ce8fca824f2e842df81270c4645945de8ba10ee204d457386a511f623e48d4925324ae0fac32387a10a960f1431791b287d72b9c35686a70ee21bcc31883e7234e12b2105d2570a39049e3bf8623177a2e8409a8ae70de61a9447d91a90416049c32387a10d4a46c447b43c5859e405447a8f29075606747cd412795ce269c4d5905d213243247af823b0756106409391a71f9646840698eaa84172b9c5de86a511f6494c47b862317421dc43798601135a26a43198631041608141f383e907d60f14410916f010e09346ed8dd92356239c2e48445251d45be47b860101d24a3c22291ab0b9120865d0813515ce269c4d584a710423d848658ead024e04a406b80c522dd208647b877f174204d457389ad134e26ac4d4824d010e033c8d891b917662084062917d1e6e3d642ab91a0a37346ac47b51b18aee46ae90e91df0b8643e45d543c595ce2ef435288fb23521bcc4d691a7078a12ae35a84aaa34f0b3c4d689a9018203a4151808704aa0bcc5424623935a188a8d2d01b0c5e42d28d1d05d0f0243428cdc3bf080946661e8860ea30f05248d0517d824e04a48b7c7bf0f8145662a88782a1bb48545d549b3809a26ca775c0351dd53b463d2925e9d7f1e9c8ac481b84ae206a473c04f11cd3996272929891eb1bd48d546878f4a1a1a474c6031da1238e36491cc91c301548c348dd8f4e437246dc601234d23560978ebe90331d1c40c48d38c0245f2466c6df2571232e36f92d69193014c95548c38ef23992460c6ef237d22b637291b8914b0ea48b7460f8bfe183a08cc037023118c6300863083c700e40f141e1807207820efc03903bd0f4e01d83d2815700d405540ad806a02b2053c035014d02a601a80a8815f00d4057412d809204b2063c047018d084602582108427012c109420f8096083a0f2c03903c90856025821487df01341f743f1809a0fc21f6c04d07d90fce02683f28c671804319487591d221d2450c8e911491f4e47a87d290fb23d4456486d91ea21f2415c8f51055215e4618856901f230c40748079186201a3edc8c30fb5208e461882290c3230c436485f918621823f8c8d50fe11f9e46a87e690ab235442f483390aa20ca40bc855102d1fe642a87f890f7228443d48679142219a3fbc8a10fed22f646588c09177232c46448a791ba236a414c8dd105121de46e887690b32374453485390a6216244cc8531179222e429888a90e3214c438486390a6218a428c8991175212e44c8850904b2264412481191322042404c89910112036471884a8f7f23843df47d591c2203239bc8d30e6d1f4e466873680cf1f5403347cd8fa6019a3e5c7cd00cd1f063e58066802b1f0400a488f87a21b4422c80a5052e075c30943818b7a059c1bf873507021a8c397869d0f7a23dc474888f0b1518462ff86108c2717fc30942fb8dbe0bea758c6071d614646028929c996f181465b4e15899a385241fc6dd107d45d6372920ea2b71e948d850eb80a64712159c23f056543a602991a4a1bf180c8f15019807e468a797c05124013c863d2919a9b7b1e9c8cc4add847a4642511c24322e90876029821c843f014c10f422180a60882112c0530449101602a84048447014c11141f9808207e22cec7a50b39) (ReplayFast.packedGroup 6 0x4bca05dc0bb0c4646e498685f3078a020c89883f70ace2ef61f585408be746e49868445017613443118085177a4bec5d085f3178215448688421085e42ec25490d90e0218bc11190208be746e498680bb09a2188c2b885f2a61f141c77c45f38b4a17ca986cbab0b7a2eac87b8bbca5f746e431192faa617477c2c152b987ce12a2955c1bf0bf546e68dc8bb30b6e188c5de924111ee487486a85a7257146e65d58bb30b6e2ef4967924095cf154428e4623a37216b405d8085177a2ecc9558bc10eca188c5d08555248223e445387830c8e2b9a984c8e7095921f643e88d6a60f0db43d052ff9f8a3ef428c8f18a5572ef45d992ff174216b42e4844525554c162a684ed0a3a1ea4981d21d10fd4bfe2d680bb177a1de497f87a911ca4c068739240a5ff1b143678bb925fb19f447452f9837e17f2970c6e107b644d296cc8cf11ed46ce1ab833e8e6f478439b51a387a246ca093c099019902ee8d180bb024e16fc2de92d91741437690e88d8824f2ef497c80bb2346049c9708ba121ba05740a981611f963d7c86885fb033a1464755849321754be605d91a325f22ef492088f7243a43ec5d592df21a94bee5de92e1a48223dc90e90fb25c14be61e280bb2346049c3bc85690b7a2eac27a913125ef150c97ac10b25e7054c09852f1a2ae4b7471ac4d70bf502ee0938bb30b6e02ec71a52ef82c215fa05dcbb30b6e049c5de924111ee487405d52e38aa21e1a8d1d1b923454b760e19156a5a7093c34451a38b5a049c5de8bb3248223dc90e80bb1c6b2ef492088f9114e1dac1ab8bc10ab61e1a5c3c64b0f0926ce12f8394817718d405d8b949357093c34640bb86da2cec3d687a922161b1454289ad13520db41ba9157167646fc05d839b052a097c5c349a7a3be43b2412c8250f9906ce183837e824f06cc96e8127078a2ef42de89b3175518c67e68fc50f023e92093d2dd024e04e403d8081177a269c4d5905d0c622f0434690d9234608ec329815f02aa3f2c7af8197033a3e4c75590990132033415a829b2082037c16fc7cd104a0b7a318cbbd024e06cc96e92e317421dc42b987a121a2191c378924111f6494c31885191ebe054471a84cb25a54b8e04092e2a5db192c975c6d1233146ce8d99214a5d307d419f52e385ca15ac5e0868d2346436296ec1b323732ef42d691b924814b5636b87b0a39716a42fe51a584ca443a0d9c127176616dc8e58ba125ba06cc46dcbc10aaa15d486841b38b6e2ef44d389ab0ee2417492088fb24a6236c3bf81390a9a13b486892d502be0fa47e581b32341236e11d822d11b52b9e5d985b7177a490447c925717422f042aa87710aea13b457390d3044614741f391a4a5bb472c5d08bb30b9211142db8bbd2557490447e87c511ee487447c88770a9a13b489c84b523ee142431a86c5079a2e5494cc5a708f943e68ef921d21f1490e2a6923f89da14228e5cbb30b6e049c09c8081177a269c4d5851305ca2f04346862320ba43648d1823b0ca6057c0ad81551f963be47af81b301fa376e09687ed0f812b9e2db924111ee48743d486350f5a1b1436b8b951bb62a1417191ca8c472ecc2db924317790b963bc80810ade1e84311879c824f2ef44d689a9024e0b949558ae7174216fc86e92410e024a645d5844509da4b541f384a9247e135c0435299a48223dc8ef84f125aa0f9c90a92dc95cf049c17292ab15ce4a642de92d9975616948ad5299977a37546e9924111ee487494c92d925c32eac8ad92df8b464ae296cc70111ee447490d8b9508761b8436182651bb60e045c34ae7a5560b9457392dea5570b942e185ad024e2eac9558ba1177a490447b921d23be23e43b5860125b14b7e5d585691d9e04c40859130a5bb2e5496dc4cb087612a2573c2e5177a18043bc85690f42469c3ce876b09de191c1f3875b0eb2234c59d8bb9115e1b3c450921d15ce233a96cc4f111a20c0c876924b0d2a05940b387b1170e376c1ca52d58ee223ec96a88f8a5af0bb41748086a5ab494c92b88d30a3a191c2a587a0a55717141724ae78c220c7c3d842e5976616dc9558ae7024e4aac5d985b7177a0b9496a45af886a16ba96acba1176615dc92852cf91ee48748ef85b721f10b962db924111fa1f1447b921d05c94aae9558bb30b6e2ef42e4924111ee487495992b98c6a2e526edc25b04ca376c54252b397422ecc2bb854d0b4e433a955c1270e022ecc2db8bbd0b8e2eac920929d91ee487490d889f0f522e540b386cf0dae10ec5c38bb923862a12172c77905c91956307850910f622aa31ac6d50f510b962db89ad13521ea436786d717722a143ac879d0f36152c33f85d9010e06c417283b8824f2ef409386550b6e18d45d951e3888a478a32ac127177a195431ac4cb0c694a665e08bbd17721a1432590d8a1bb2e845e0857b0aa2434232ad0dd024e2ef432a8ae797662f042bf855b21a1195625a8ae7092e2ecc5e086a511fa1f1432a8135174215f42aa8ea51eb206742ee465591ee48748ef8654a51306642ed517d8a5215f286ec12715ce2ef44d689a922fa1a9447b91df09ae132c0438b952512437491fc4cb172a111491f83e517720f44855528989962e5447b91df0b8643728bec127177a4a244d689a923de43548fb917d172a11a436786d7099e2ee454280870eb207c43155289824e2ecc25a8ae7177a)))) (q (q (ReplayFast.packedGroup 6 0x4d2c5fb525989de1dbc99d934b26d22f649078bcc912b49640b38bcd17e648543788894a71b21b49c7938d184248548f088fd22aa1bd49a98b2ea71f4e3c2c1843526e22d529c7d38f27230c149b4538fa3c223f48aa86f515aa0e8c9b4830323494e3618793890eb60db43d083b306820cfc1dc86470746060412483950d6e1b0412f830101d212b41f3938d0b061a7c21a928f18394e363b7889323c2494c47e88d322aa4e2e37a8b2aa7131ddc9bb52598b0a478447e91550d3a1bc492c8bf2a6a70e8c9a953878b8a4cf29c2c3a327070b8c1da5323a6ba234462585ff2646311a9c0c77926ed4dfe3bd8644a6fb0c149ae53238eb24c8a9bdc12b26f3154428f533b86124cea9bbc75b06da1e7261bc7730eea30da9bac30f07294dce0b392590b0a1a7444a537189de1dbc182936ba6d24dac2c1533d8b9202ec9b08c410ede438447d88f911ee46a4453921d267a313c31a87a90f5a302c34b86c50d221b3c36b8c47156a4db45f1855b07361e0c5b286470eba4dbe0fa8624a67b02ec3bc85ab0f521eb434b86910d9e1b5c6238ab526da4cf45f1536d8876470c8ba87010dfa0b3c58c8c4b041a0a829b5c69b0d3e4b648aa53698ede22448f088d111fa1a648aa53678dae2a829b2c6a526c7475c417536181764d7e3b790fca6bb18043b988d0a6b71b5c0ee8610a6b31e9c3bc875b06da0c3c957834103020e529abc30f07214d5644f87b8a6a709946de535182563d0a9a7c257073a493a9a6c8a70f0d4d2e0b383090e6d4d2605e86e5268f096c1718294a68b21343f38118a6871f4c472523b861248ea9a0c085010215fa99fc20d20294cf650b8a15073a0e6c55a8b65017a1b943ad836d0f361e742b7856d237e0a641dc82490376021a8f5c12b0eea13b48f5533b860a2d22915c12b24551cde92c85850d421cda886c75b22194ce63608294a66f04ac3ba922aa66b055409a532f8482088a2c3d1af0b0d4cb60fa88aca64301ec274531d861e0d0297dc15102612b9e2768ae6a5e31f943e552df83ea1b8c315513da27a476c1c852b380f615fa94ec635235e48528fac43f264d46ae0b88ba0a2b7097c8874ba1887e169c2cf4869861e1d5a261c419047621a426148e982ca4862436c76326410f1690e87a886431b3c3d4420b84be36f205dc0bb11d221b410587390e7e0c842de85bf17562e8437e844522b6100c29f85eb09510c8643688e906422eac2d290d48643082c95991f4841702ec47483c506422f0494e8bab017623a43b18dd510da1bf48d58ba10aa213b486890d5088a4b7c2f588eb041612a294ec32123eb43fc5e0432181761ddc43692fb11d226b44d48320972b05740434875887e47d21e2c5bd0b7e2eac5d087a523550c8643a80bb0dfa26a44d688e910da1ddc98e8bab0c0a0f145d0854b25e24c445ca86d509da1db43bb929d10f223e45dc88db07ce0c8434c87bca623132c2d185f8a5e31ddc97d81c325ba39bc33a879aa53b13b443b92570a124c4c1e88bb891b71ddc98843c58f4a13d42b487570a860f143ce4875a5e21e72190c51d10fe21d490e832090db23a405d8bb310da236c5d585b7088a4a745e08763264a2f0437e8bb30ab643442ea8575096a4b3e20184a8a53b21b447480bb176616dc3ac8bb90d9e1ea447290e7265a1bf439f8739080618f43c8853e91b716dc9598bc10ec616dc96787b50dd24a72436c0bb11d22ecc2db8dd5265e46ac5d0886d11b546ae3bd91aa90db23a45d985b7265e02ec37e8dd50eee46ac43653338eda1534998d3250bb14cbe5d580bb0dfa2ecc2db932f253a2f02997cbb30b6e4c7605d877709de4c8498e876d17722e8433484030c854c8e3348798a357111430284f5080646ac29f531f87860f72474c5ad264623a2959c759263d23a65d980bb11d21bf42d6932f17824a745d585c725662e82997c5ad0eb22ee436787a911ca439c98e8bab0b8e4cb65d0932b8eda1ee2994c3a3234923a62d688e92647170c2e28bab26462e82993c6e5017a120a991c4f10eda4c8687c91090b0623dc991530586da1e6a94ec763253a1ee2105c3e7041523a65d980bb0dfa4c842e38ba111d24ace2ba854d09da1db42d69325219e17642c88f8d032e1ee48ccd1f90a3d23a62d6886d8eee2e843b68bb3264a21b436a8635260a23b41f388a9233218f2436cbb3174215342ec913901c21ddc3168b950b4e433c4748bb90d9e4c14436840b077a130c1f7885510d523a63bb86690dc21e6c474816125654c9644e889b243a439c8835321976602ec37e85ad175613bc2e484030ef618f4323932117821d8c2ad878311b2235c8ef90e70b064c8e34d87b4a64302ec37e8bab0b921dec201863d0b5a19a498fcbb9263b13bc87c86cf11ee1ea4472920d0b061a6c3dd531ba6361e0a8ccc6470cd246645dc487987a21b44436c4ed0a1221e443988a910da183c98dc51d0c8e0f9c31e53118cd2190a190c321119d190e31e86430d4e1bfc86f931104394c66323854b0f054c5e37f863ca62b073c0fb487b82e24772285c87b11dd0c86181850b0f62045c190910d16754c4e3bb86690f321e6c2a583730a3a0f9c31e86430d4e43a4988c1cb0c490dfe1cd837ea61b065c28f437f8f5649141bf52fb8ae219cc3cc51b9830603e2898c1310a89188e121821c8be723bc3d443c5821a) (q (ReplayFast.packedGroup 6 0x1202a71c1710b4e4772a35c55b0ec651ac2ec54e181ce049aa6fc71b0e2a1b0a8edc75523b55376360826904d61a1aa6dc5fb0382070ca6b868129b31c9c1d687a0a9af455c04386830f41535617c8720a9a710ec26692cea9a310fc2cc54cf848e07faa66c02b03f5532e37b866d0e3d4eb639381d727595326a6487a10ae215cc394d2670e4f1ca43538726a993139c2f384e522ae1e82a63c6dd09be1c7aa62c1510265530e3aa858d0b2a436c1cb54c18f5243743c154bf88064edca5a85490c8a464412194bd80560872a5dc153026952e62a58542a3b7168422591daa96f13d429f47d78fae1482a5ac4030ef614fa960c76d258152ce2ca91dca54336c495054b18dc60a52a57c6570f0552b632b8784a30318148c054aba1564c3c86854a991f2229c3c14f218b823c82a53c445095151dea3b8610a94b170443a481f81b60b740539285103d528e3db869d06f9528641488a711a20cb42818786a93f1dec31e549d8cce1bdc38f549b8ad617eaa4cc7810a11525e9ef87b6a63f4c7c1ee83bf0a7d52564548892a923524422c54938c1e1154a48c8671155523e12481fea91b10a41f2548b860a1f4aa44c42907bd521e334879ea90b095c1be54838c8e0b3c386548183960872a30c6ed0ec6195ca3087b6a467132c91951b391f623e445488a70c221e140eb91b2a8ff1d2419f5471a8e223eaa3ec1f50dc60a429f7d3ef11f151ee32b861128ee1e12a3cc6570c1d51de45088d8a8eb439c3db5473862604741a0547191761c32a37c7470f3d4cb612f932ca8db0e6c3d5546ba2361ed2a34d1d10f69519e31790d6a8cb05c4a31c4f517414dbe371936ea8c34744385545f958e315a419c82f041a22d44198354a8b351648c8545d8d060e3c043545b89d203ac2595459821a043c8ebc7910f161d5a097c02b004a04bc8eb5457864e077aa2ad1810809514e0999451821e04343ab544f80564beaa26c6a70d6a1202243c68926461a3a23fc4870d5a11faa25c47b08ce1b0aa24c31504d20e52a23c11906c220f43f542118c5e0842435c86b098151160a9824106ed45fe1f083dd0dc245faa21c7d5041e0a6c066537f8aea15fc040937f0d19510630a846b07bd50fe35786c109051c4621684e90e2e1c44361543d866a0482a1dc79728521b6c34554398bd61c92258c75d0c5512ae25584b0a86f174c868485390a61f7aa1ac0810af950ce07b84e8a86311c4274542f801e083a8fac5a723e950b635386b509054ea637293a8a8571c2486c54298f2e1a32463c6c9118d509e2078db0a84b1ab43608290a847118423986c2a843053c0818130a83f08cc01c8049027e18daa0ec43b09054fd607293f4a83718741f0541984de07e2a0bc1110ead50560e781faa82717ac2bb54118c3607eaa07c61d0d1d2026031805f00ca077c40487eb0fba503608c8009014d502e40487dca8131f64053540788d20f72a02c10f026d500e40487eaa8030efc8cd866907c1031e04580c6a7ff4a1405447338e561ccc9fec7b7223e0df29fdc24503f5231e46387a8a79b47cc9e653f98b624d52918c0432461221e20b85d301c2221a9fbc61d07c94fd604880bea7e710ec2d49326a7e313d42a153ef914e1e129f6c5b910d9237e3b1878511be235c45490e70c1e4fae34887b6a7d31f4c46b4ec7806e00ec01c8ec6a7cf105c6dc486f90a221ba9f2cda71a8618bc6e153e38b4e17229f0c7cd10a219928ebd2a90a85234e3b591f123ae234a8cdc41d23354f7e45388f8a7bb071c0ef53db851207e29ecc6cf0dae2aa29ebc76f27353afe88d85da912b225405d85a70ede4f5c9cd87b90d261b5475f88f718020c1427688cea7af171c44a53d58ef21e9c187875b072a1aec3ab53d38e820e529e8c15102691fbe08c87e50fdd4f3e9db8c4aa79b1bf436153cb8346398a9e4c2350c6d4dee276937aa78f1b449d053c58fb61fa29e1c43508b14a1e3b187b881570374263928701554f060858132a77f1cb434d8582a77b1eec34887a8a7771d8c9cd53b1912e47848de88fd27614ee687080baa3771bd48dd53b78dfa1dec201863ca76b10bc34753b3860a23429d8c7bb0f721a743978384a75f1bd43dd53ad8c8e1842896c25922594eae12d8294a753096c36153a782ce0e0a9d2c1dd06554d9e36a9366a7471b3c36b8ac2a7430f44309539f83ea0d1275fc6d516aa0c3c36286d50d9e1b5c5508c1903ea3afa9b6c20d20114d868f986c2912b02ec9b088950ede4db42d48c0b273b1b549cd536d8ede1ee484c88fb11ee0e8c8d4921d16321bd42d587a90d2e1b3c36b8c4726da2ad2974c75d25d14e6e88887a8a73306fc1b683b907664e5e17183a4a72b4abc1ca53938ad24e029c7c77b0ead4e36265938788764b3e37e92cea6f31b849b4c75d2269236e3ac88daa6971a7c2c1533d8c8e20ba99dc09100614c8e3bb8644912b4e1c99e85e50bc202ec44a8c250ede04ac9918c4f0f7223e492b84ed26f14c8e2d48c0b09da1b5499d8b65060a4c8c47588f90f6245541cd839f0dea2f8c55a938516314cee9c493770eb60db462587490f421bc498983410c8e4554184818111f62f8c90c9253105e2c62991c76f26264c8c3bb8c4aa6271bc49ae88f922a922569c3933d0bca178c2f080bb0b52225292cc75926252256277886d0ede4e3444a92592712) (ReplayFast.packedGroup 6 0x18dc4448564abfb12ac8cd95b908761bf425755fb87ba56e41e084a8abf30efc8bf55f7a50a56caafac6db0c4957ce23680beabe311b41ee55efaa2e1982a0bd59f0809044e0899416abd3022caf455ed8a9257ae3bc857eabd3034405455e78dc21892af2c3bd2b61578e01d84110c6d57862108086aa5754aca2f55df8f1e1e5408455dd809a4a823efc7df2bb721c426055d990c6019aaebc44d0151575604695b4aba710840af85290bd215daae8c7d90152573e22683dcab9b023406e92752b69572e1938366ab931fac41e8366ab2f17b40af857e853310bcacb428f851e1abc14c55c790b60fb2acbc15f2b2d53ee2e994fb036957160b0879706ed18e631c8220ab870ef41f655c188520f82adfc423080956f60fb863b03f556ee0b08797085e15eaadcc3bf083a0f72adbc4270aed56d606e8453015156ce04680a8ab63102c1f655af849e021aad6c6770db61c82ad5c7fd036956a60818132ab4f09248b95427809a509aad2c019003e021a00bc017003a021a19bc33706621d5aa06d2852819568e1e083de915f233c45791ec86730cc40fd433382420ccc19c8756ab43135c737559f8dfa18fa04ac095012e1b0aacec52d2b31506e214941aa9e708f4a79559b877a18bc1f7559982aa4f02acbc03d01da021aacac48d09321b0aac9c4ab087612a4a1695558e025552ac8c6db23d1563e24e84a50d850ae615682b90d85502e0788461012e02fa056c0ad28164f72ac6c0ff064e0462a07c429281d562e0aa852d026556263e6883d06c12046025840f0c5e1f344088212ab0f00bc01583e101060482ac2c02f03f5560e0859190a29f01fc8a75581888a167aabfc21f2afb009c066485f8452071c0f0400390be18dc00183ecaaf71b74242557981ee454aabbc03b082618daa03c425280d55d628c8cde9143184445088aeaae705241b155719b86173c6e8556f8132474aab6ccf50ba633caab4c6bb2ad1357e2e98d68995732ac6918d5f065232c2ab5c0d3193555a614b95310529559e3848d10aacb32a40a38d12aac7114c06e80aeaac30c940a28118aabf1f6c427555d885615fa60ec605183a0f44610954b8c92307a60ec6570c960f4460e4d9f8c0618145bacb7116ea19345b94d9b9b36367c2088db8a4ef552c93b8d32801f003c0ef555b86524f72aacc14b028632ea8c5d18b0441555e072955581220332aa9c041007a0a5aaa8c6370f0220ec1b3554f81b2553604680a6aa63180c30493fa9967056c2bf4b79aa622de2655d54d19660c8c655554d864a0c9c692554b846a08bc68f4d9b883210546cd4da3838e368aaa4c0d901c231eaaa3cdb10f961f64a06c7e52819551623b83e2aa871fa408c55418d621ae4254553f866a54b2a9ecdb90ba6370aa9dc04b008e3242a9cd5391ab208ac6a35539847208bc69c551588425452a9bd5371a26345c2e68d10aa6f54dc6d985cf1b6d54de2e985d11b8154d665d85d3197154ce0b084210afd51863639460aa6319245bd552f96e6192c5bb552d8c0618246d54c57aa56314432b8c56aa57192c3268c529a1b1834686552981be0b82a93c7450ea215142478542aa4b37646e287811ae1548e68a95219b6a174c6df551f8d461622a8ec24903f5195636883d10ca9546e6d085071b895466301860707c1545e42887ccaa2b181430385290809544e6e28dbb0ba6346aa88c4692a1f10941ef550d8c92376217ac2f5049e1c82a85c34b198d542621280f108da13a2a18c0f12861209641282dcaa0f1a0438f49c98e8a1cf421689c89b57091c0fd4cdd9b56370428c8cdcaa0b180c302950381060204344550182de05ac01854ff8dda1d8c3db536f8eba4dbaa22c5b90b622f4a51fcbd10b662f7230cc0490c32393a4c1c7cd107a45ea4bbc34729e618ee37191348c4310842bd46198c76013475089770a623a944c18a3f1c72511474f87d1077e287c3ae86190c423ab2a22ca3f1c72013475089770a6248a62838ea4947f260c0268ea112ee14c4752863b009639ec80c833b06721d6c3ae8e751d12287c74f8a3f1d5a090c9144a3f8f02183451f4a1f877e0f824c1c04d1d4225dc2988ea50a723aac31d804b1cf60fec211841f083a459c7568ea31d3e39d42e6860d0a0e38e47549019030e1d742fd8a1e92ef25dc041813492ef25dc752804d1d42012c73d8a231d5a04dc31d802d020638e4a7f86210eba0f84a7c46218c76012c73d94451d121e044c18507064e3a7c73a862107c153fe0268ea10fa253e62838e9e92ef0134750804b1cf6288c756863b02aa1084099857b02061d6c3e887950eb238e474f8e89068e39d4193860d12ed18ee0258e7b009a3a846528ca329f205542988421026600b4a28863b080953f622284aea9f3012c73d804d1d42329465194f90a6e14f43ab945103a653f41108081026153f602684031d4153ee3fe87e5023153e60258e7b009a3a84a7c863b19463294a288136a9f33a940258e7b009a3a848cd8e9f29f2459c5118e750c523ab430689f90aa228faa7cca2329f2054c3d054f98266288c01587a129ef090411054f58c7218ec3cc5019829e4062a79c1cb03ed53c60fd8347049218faa77c31504d2443aa76c6450c4618f2a75c62b049244d2a74c6e107b218aaa73c6e5052d3fae07a80f70769388e7118feb04ea40b2a72c0ef01ee))) (q (ReplayFast.packedGroup 6 0x180c96f81f527510f0630186e325be0f04b6756d3808200f4147444f889e1c3ab68c3c32d995adeb1296b689b7136c1f056cfa5be4dbcb66c42907b95b2e0168176a767044c0bb539f8eba4e7a8bcc6dd22f13eae3b493b29e6b56e43134f0d8ef632da785c0ef017d3a3e0bf82969cc305fc19a828e9cbf398478681a91f55390e721819f033a3a3a720ce411cbd3a1e0f7833c9cbf3e8c78581a91cbd39067438f3503423902b64c5a9017a0652b63d4dd23b60e52b4bc75d2d2d119623284790d855b1645d870ead8713bcb61547b8d8e51eab61c4350b115b069798131023e0d021e0c3c10d855afe35396bd8d6a11f2b5dc42707c15ae6377870cad6f07b419f56b58cd25ace3bb863ead630654077924c9d1b3a347d4819d1e715a5e37091352d2e1892aedd5db00cd5abe3128629083a0efc37083dca5c71d9c97155ef883257bab56c15b0241100602a840100615aae042857aad531c0416253098d6e1aec3609308ad4f0554099567bacf6166282ac6ff04360754a47863ea09b415476e850720995a96277858887930f2427f521fa43e1b042ce56a3a32e5a868c88548ad3f1a3431254eba9d61a3489a569dad2a021421481f70c495a6e3668280ad3313bc467569783da44a2b4ac62b29d607da985d2c109e216e498588f6ad270be4b48c6df0e4920c61a782a1235220c2964c6f70e464b2465b56719fe209e4713547f8e7251fab2dd4712cb659c2b47c8a911761844139870cad1b1bfc16294830c7d5a2e04d8394ad1352ec09a814f06815a1e37d82e70dbe1c8414886472d0b075cb41c6cf0c21166eb4095010b36167427e844b00615a0627d84490b3159fe21f80bd2cfb1b942424587886a161c190567b8ea21b0a8b1c30f136513862709162acef59ec3aa859885af0cf4a12828f02fe167a16ad47129fe0b5416b88fb2cee46a40258047054d59ee2ce85990e7e13ec19f81e92a0159e63d59245249d59dea7f88fb115251e447c88a728e2195c3b196710f060534abb883b22f559d637c85c3095d59ce36f825f052159c632b93efa7de53fab37d449136607e2a38c6ed0d8e53fc32b9470acdb192c41752718f5e239434e9270acd7096c36f86c2909316f40b387bb0f721a7434d872d10914fce26593f2acd31eac40e90e0accf169443d5661a21620749d752058dbe111490254a589ea52929fdc6e529ce4fec14a48a18d8e19244509660accb0e7c12a82d322163d9440bc81711e11ebe3d787b6a52f139494b56638d921d8ca7f865711f623e447b88a9114e4874308878506461eaab30c649105d521618383992909596e1678357076158e61ad87690f0922be30088aea6ff10bc9bf545d8d0251729e6c60527994e563d39394a51f180494755f98d92596aa23c41d2bf102b611480ac902308bc408433382b20cca001c04d000551160a29446910f052c44352af8f4e4aba958c0552561450e3b79142a1c7106cb1c45798ec615e251fc5bf21c520cea228a3e825f01d409747738ee620caa59c58d29651cce34c8732a6f71dd49bd53738b7a4dca172c08305c947f637691fc90a70934429562b884a58aa945c05125150b2e12582caab1b0514ac6559b882a566aaadc2292ab50bd636f82f4842308bc10854578466515aa1dc42f287550a61279428a80310a4a0048958b5a2252b2fc5b721c14c462e19310970f1d945c3563b849258eaa20c42d2881588e2129622a8230924a0840b5888202d219cc247067156a60a795a8a81f0924a0755c5849e571231cc2430c714f7611493dca8f31b1ca3c55698d5255a2a1ec1592879527636d949c818f034406353db848a4f6a9b3c6c926cd4e8e36493a291ab1de446a48c9847e2322aaac0e52aa9520611e94808c33011c30c4a1f883a287ab2ec4272a314b7e3ae92de8e971aac3a54add80822b728a1d143249d3a1e0ce819f1d0d596e8e691fcac4b0c4cb125659a3b2496c0b48394a7534ea42328292a4bb02f4301843f1da21214361816b02de0f6492e565782ca3b42b2ac2e7275553a68de88f10f5909863ae81f5115a53a4130825d00620c4c08e8344a7fb1a4434b93fcaca710bc2bf526b849649aab28c6ff0c81593e1ef8029017d593612281f6ac9710b438e824d0d1d579e1ee95e707c15926215857aac8f1c040935645810a01fc14493db004e02fab21c049028236c29b4c1f726d207e2b20c7590c49214e38c828b06010196032805d015e214c1e9563f8d5a12bab1ec70109594fde21493f6ac7718740fd5639847658de0a68db0ac6b1b7c391563381d2049ab18c6b70d8212cab17d2852bd158b635386b7052158ae02180f108da021c01183deac53208c40055f38ef21522abcc0f12be502861269578813f028404f86c289131224361562781ee093438e83009e7703d42744e439e7606847215625862200c2b11c46b0c3e0f7ab10c0f10329587e37c843b0dba1b0a945c151251521a63d38868ac3b26cc8c1961b82da05a48e956198dba10ec70a96178572585607488e6ac231cfc3a3879c903315043bc88190a7d0b2e123828e85870b2c35b82c2a1c758448715613861e4432b08c7f92c1f23fc8aa560d8cda1e82b04c5bf2c11582e47688a90c25582687090e32c0f1fdc47e526385de498ab02c6c928d902d605a82610145580e12c9144ac031d1c39f8798abff) (q (ReplayFast.packedGroup 6 0x30aa6bacd952ed21da49018d7509de5fb26bad7691aea600e62098018dda57e28a9c1b703760bd48a95769a4062e045d284ef133a26646ca90972ffa16ac53f906b07362ce41308baf064223ac3b188d0a407480c1848305168a5ffc3d488e521ce5da48fe8beaaed343fc90154ad8efe15d4be18bd2a4075da45c08307167226744cc872f212e41ac2d5839d06f629fc7c3920304c205f446c8baf2fa60ecc5d983572959547ea8f8384aed32f741848ba4ae8706440b291449aeb43fc3b48bdd2ffa2abcb6f8b6106b60e6c3998d752df95b7e36f82f92dbe1ea447688e51152219487387b70d361bd4589934904b63014a3e888f18795b7e5048a0b0daa1b3cba18c04a1ff0c2418290ff17ba5da45a285ad2ffe47dc3d48be929a64edc5e385ab0cce5b7c5f357ff9386271436a86cf0dae2f1c5f38261151d51e632b9478affb095c1ce97b1248a0df2bfdc31707215fe688f8384afef1dec20194b52feb560c2a457f38d3a0e12bf8c5bd0e6d5fbe12182228c6708343194737861213bc0b38736afdb233c46888f711d64faabf5d10b29162392bf4c76324495f9e177883eafcb0be441f576f91f25dbc47b53e989da4fa2bf1c6050d0a3762b84c8a710ee1444b848782ae331f4c43988d72e315f8650f847ca4470bbc911530d8b7e4c32befc6f50b7a5ddabeec5ad0f715f6e46888910b055f6632b85ff0ec623ec47c88a9114e51e446853a18da24e8497581d70c8e58b439048a3a28e228abebc6670e415f5637d87a50dba5bc2be9c2f907695f46bc48384af9f44940be9104af9b169c89257cb8d6e0a52a68c5a729a115e62d686f50af15f2636d9134a7d74fac3d457c78b7e2c2abe2cbd324e22d6abe1c55121255f061ec83ca86bf15841af8786af7f05bc22585a0a6334edc98c94b4af7b1b7c14a57bba4ba0be4bdcc6b7242147b637891ecaf6f16f44364827873a095c36b8826af6b2d843b1927187360c1c9fe927128d9404680887b698a3195c628531b8ece15442769257114e4c6abd9c5a72cfd5ec61ce92d4a2330e6c88c57af823e0cf2bd6c0ff28895eae8a393a6ad3f063c0ca809302ed5a760fb969d2d3d5ea60bb818caf4f08fc18057a5a7461ea2bd1c73d0c062b7419f57a192e62d448ed979f8daa5e3abcec17113655e6e12d923ca93323ac43b88ed11522e6cb8d8baf09da5262bccc8f921c15a1e12d9686af2f41ec8418781208d5e560758126aaa71b04224844b2aa600c2b3cc2572cf15e4e2a885bf21a15e4654e86d527755c6e5cd971b0c695e3e2d6939aaf1b05c4882578b808200fc1a2578982ca4412bc3c35707a2216443b93a125d6075c3c0833d022e1442607c5ff181d5e16201877b2f071bf4a765781880653b2bbfc8ef0c695df65b08ba50c6a5deeb7e88eaaef31dec9ca56db90ca22a42ff86d12db6223abbbd13f24295dd633393b6a763059c2de93b10b095dce2df8c22aee33bdc867850721515dbe46891df26955db6a698bb0aed716e487e5769906643fabb3c6f50f6d5d9687394fe93eb27d44fb94e32eae308aa74c6ed0d921ebaa3ad47511c9528e05c8a1f26111cce42188f929451a863508732a23353a488c57639d2206847d657618df6485abafd07b20de141c77250ffa1fe2f72baec5bd155d5d6e5ee97598ec65d5e2de90fcacd71becb35575588461502ba9c73f0a915d4605e8190ac33586441f574f8dba010c01e973eae9b027c0bb574b82e24d5aba4cea5033a3d62ba3d4a111d55d162a88aa6ae87098461e57418cce1c8ab78c43f0b4e2e8445984fb09fa5bc436156df91ca4834475887711da219427796c307a20594b6f93c2ae7f133421d8480ae7b0b9cb9dc25b24215ce6266843b264d5cde187825f2c3a22b40f49658ae6b10941f257338f520c8436a8c0ea40713bc8ef921d24061622b98c40129d95cbe9d48484a9171da4a4553e98ece4fa48ac572d884e0f92b95c043008218aab94c0e711cd5c9e32393b6a4ff06941a8478990ee229c3c487870c8e1cb493f9134ae4b0a3c0c5833ca34713bc8d1572389fa2e82b90c43f09055c6eb8d88eaae3f0564090571d82e209949ba571b914e4b8aa4cd2eb07a25262b8cd1592e121422b72c1f509625b949cf44db8906136c24257178d721d5a8a8c30922a15c5620d95feae271de43ad830f255e4dd2b79c5a52de55b7627696dcae2311142ce515189da45429f8c77927e151be39f946eae1f10646d8570d8e0212bab85c6170dcd5c2632383cd22695c1e1ff97058eee18f2b81c7410e921e7ab80c1a31d4d45463ba9150a8f31e0c2809478adff014c02a8644adfb1da418294a0adf705c48b146eb8396087a319c6eb0c9a1d943194f218b4a05c479056f98b4a05c489b56f781fe046257acaed276e2bd2b6ec6012db95bd60b296f3888a170c2ce56f184ce098c018470587a217fc21a86cb1152219445e92eb0e0a1152b77c44b0892589401881e9067d5bb608e833cadd713d43ab56e98e0211142e1859b04c659ea91ec70124795b9e1e89478adcb0f3408b850eadc71c0425451598ece4562b70c08301021a3ab6fc50f014a045c0c956dd8ee223420f7c5a9017a5b540f756db84a622f2b6cc10502415b5e21383dcadab06e408f96c883df1b9435b942d29ce554c0f784e0a7531ab436082968783096c1e086e504b6) (ReplayFast.packedGroup 6 0x1da4b319271181e60043dc85bf1859598ec008c130daa47dcc05945ea3f360045f54abb87822aec8fc548b826e3cbcb9151f98ed2522c18497fd154e47e455e548b8ed22f4c5f591f9a69616fc8fc922495770f04be6936715754c0e31a881d2ecd0f061e0948b2cc64c0ab61c2f90b4e02f4908967f119a0974b1d530386f60e94b9e92718ed25c643b492712d864c0ca785719978e2f4c36a96fd8b7e4e6ab31d48b07820dec1d2973d2cc61da4b7e46a187361a82b7ed27116a21b548fb980b16d5598e36f8bc7168a18d44bc88eb0c8e229cb1c548b87825bf4b31948b0c6a23ac92b96c38ed24d2cbe2566386f65b0cb3156fdaf9a522c36a8abba3ee602c55d56638b4e5d3cb3183a4981f1da447c88f7114e487431a8bfb178e13b48ac83090c8e23449b78c0eade3169cba843c18f4a1da41bd83a505de1becb78825b07821b7cb9e88f3052a0a448779733016207a447290e70f7216b42cd8183088a1a1ab78c3a52d865bc4a4586d5273647dc2df8abb30162f4c2bc8aa695772fa42bc8abaade3169cb78873f0eaa5e2cb3156f18b4e10fca6885ad27361a5ca5697feacc71b7437d87a52cc65bc2b61c9c50af2249ab31c16f02d61b7421f86fb0f4a474c8bc82bd04c65404266847d077e58f2a45cbc7153a15e618497fc878b1004322437b878a1d8c1bd975717490dee1e2837b2e962ce44ce899902e2538c881921907262e3c53f8ae129ba1b541cf8578a6a31b243d4534380da0482901c83f099a58cc25651af8c8e231a894c24b2325421689d836903f13eae02a93089e6b01ec1804d8dafbe2b4261fc2f922e930a61b5836924ce021c2718724963f1dec58f4c238bfe4d0c1904a5b8c6a46bcb6143c5878a28263b4975690f30ff41e547a384ea38ba1e2c76906f653bc1e288791416282452d8b6106b61e8c589976720d6365447c88f7073e229c7d5921d155e1e1c280863522b6440c8438c05062e05b489447a3a43241ac1cf8aaf05c64e1437187a294b72824505876906f64d4c18793571b7a1d74589816d02d25d9c47d88f911ee494c92b921d269618d46118c05255e5a5c3bd8647105e30fa43cc37b29de5d2c0b8910307260e4490c86af0d6e1b043a087490eaa5a548d595b929da1d542d085ad220a296a1e2c37b185230f443c9745078a0c3c620966316c130a61bd8171220a21e258fc6670dee1b6ca768cb729023cd252dc7412e560c0c1bd91030ed25e841ad8a5b2ece480cb7e4a5b96162c7c27686012e3121e63bf857506f621e461e8c231b1a17fc2a88a5b16c20d6ca4588d725c5296e61193571e5e4d4243cc37b2e9605c488183930722486435b86c10e921d542d091ab0b5a1da443c908506b630a458e8b0b14b617fc27697ea90f31da4bbe835b10f230a6bb38c292dfb5e4447c839f2df921e658e8b0b10f22bfabbecb5b16d22d4443cc55110f153c631a8b50878b0dec187978d187a2d841e285ff06b61b7436f8c05155e0e7cbbe43c586f60c3c61e8b6106b653c43678c3f078a2e1aa78cc3d0bfe0dec1878b610e9253bc37b94f12f863014bbe839f155e59ce17c9672af871d2437b96ff062e1d543a987a72356282492d97610d8653b41358400ae8b53bc3b491a5221e0e4435b826b02e205a45048c3d16261bd43db88fb24a659b461f97318ef65cc2b8cc5512e31596e1719768a71f1d8cbf8473389ea4e3a350c35b06121d8c39986a12df95766aec95b0a95b0c242cc859f0b5a0594bfc87b8a1235f64a7f50858efe15d45ad8b6b16d242142a8864b291a424217ac2472c5a0bd29d0c2f92741363627784ed184530a63bf85750bfe36342a88c28a6f723e43de50858efe15d45ad8b5116d215441e89084a69716fc9bd528d91d62394468920d2695454ebd8863514fe4d245c7512ba23a48748954d75a36e4a34417437b86f652b41bd8d7522a62fa48f888f7243a18d4be68bc6878b0f1446c533f873e1eba8a9d80b1ae90dee1bd8d7498571b6cbeb437b86f61e943bf91530aea5f0c61590930aa260046164c2b98561bdcb2d86df05f25f4cb4983b12da61c840db81bb085a0bd43238667010e28844fb85ff27d130aebe1965b05f20ec43bf85751b2e424cc04855116164cbc99f8c2aacb71dfc2ba97fd2e8a424a8a9c37b2cb6602c8a990970b4e6004a2f91ef18255b9636491f6a2a71da4b7286f70ef65bfcbe886df05f25f4cb4983b12da6454c39057d1affa5f42b72d7fd09ea601cbe797d2acb70dec4cc899d0ec65ff453f906b07362ce4b728bb32cb653fc5d788f704c2487431a8b8eadcb0decbfe8a7f20d60e6c59c8d9709ea1e94b7282f92fa6425c5d883b103121dec19b88ccb01b5e248a2580b89ea171cbfb9104afa35f4427a8a9d0b8e5342be8c63511ca439c8a387b70d3a5f42c04c6fb2cd6096ca1291670589601e55d91ef0f4a249c4928abb153a1bc48f88ba111ee05940b7816b223a45148db91d304a6296c37d9178aed3096ca3e56e58ec65da48fb8b3907364ff21bdc73506061cbc1848307167241ac1ce8a7f06f62eccb2d94ff175e23e437188772dc90dee184906b06f63e1c1ce8a7f2fa660160be9096af871dfc2ba97c317355da68fb97690daa2e3abb4c99d133247c447d88f711524874bd88a7f017a09844668baf03ae192cb4152038efe15d43008d8d0aa2))))) (q (q (q (ReplayFast.packedGroup 6 0x4ba61b59296a57f096c14848498702447c424527189be5d127d5c76910553c362d28faa96c72d647868b62a2a753fc87085b11569445620185489f57170c2fc482b86124ff43d58fab22291a86415837b226e0c24bfe86a10efe16940df9271300251d4bc083b92ef616b487088f911ee229c90e8635037e0ee41da835725c629a48a98b4ca4e306fc2d287690efe49c4b5b835706d60da4bbd85ad257e438447c88f7114e487497187870c6a152c2fe84df13ae4a5a938c5a5296249c41d39096a4e352c4167877f037e169418497fd07660e9417182e92f3210fca4592e90b5a4afc87088fb11ee22ec90e979f2f4217f42bd807124e15e8625a84e112661bb4916579f887e1694036811f02c6179c938d2712f495e663bf85a50ed24d9cbc8978f2e655e4603a811f2d6152c63bf81bf0b4a0c24bfe876907720ed41ab836b06d25dec1d285ad257e438447d88f911ee22ec453921d25c61e1c31a854b0bfa52c49a4891b09c152c618497fd0ed23004364909129615e0617e82f90b4a5adc1bb807502c205642fe84df2d615df612d82c6aef75ccc0b085f6aedb127c36157698d5a1ad4390575b80fa01ec1bb52e98b4621d4b9985f70e7e1d549745759837e0ecaba8c1bf07695d1636e9222ae6717dcb2485f8ae4b0a1414586c29d0f05e47438086ae470cd40ca5499837e237e1d283b490570dec415949911be2d0cb918a8d300224745f1572386b60e7c8858d852ef5237ec008be30ed2237c577976711ee487431a8bc5037e1714b8c48df85de237cb8dc1bf0771237e17789bd137e0d5c1b58369252e488c39386db0dba191c5ef8bc507a2237aa6ec3b9233a0eca415c37b061220ac35097fd14d62474c008b64a79f0414b56491d85f22472490c3a52fa5247636f92c490570c243b4837b30025ff40df882b29ba5c8c490891d0c8e4f3c17c96d307721c9c1ab836b06d24b8c4f99296a79f0c24bfe8aa509da47e2490c8d71062439cbee9718923b45643c2971b154920ae1bd882b279d20c646c88d7243a439c31a976715f920ae1bd9723037e0c24bfe87692d6e0e941ab836b06d23ed41da97d310560b3c491891d123e248452c8787252e1bd412c855f0ac2423441880e104064a82b91c1bf06125ff43b486fb05de0ee41ab836b06d220ac3c2864712f21c9c35786df09ca139c877891f010d20ae46b90e70f6e1a7441553cf837e0c24bfe8769156a4f3c58c86f504b25d9c8a288f702ca487431a8c0b0b525d429e7c1bf05c65da49a483b9188e302c1ab86cf07a2237c8fb8647279d0fee337877b0dee0fec31e571b85f20d5c1dc57198b52137c2fc482b8612236446b911d21ce20ac1c2927f21c15ade1dc96858766580e17783a4a9e34fcc60354ddacc63092a3ac6a128e952c63768a9917fa5b3c9b784fb0892191ca56870d04a60b3ca3e549f8dea580a9c6c5c527195266b318bd087831b848ec83c1006151e612f94b0a8eb598c5ae530382e25bca974c36b02b60d02938c75d28e61b84241847d01660f64b5b8030a26f169489243c187b211f21bdc3c126060f043b1899d13320dec93883c10ec60dec3bf8b81226e15d45cd84ed0aa241ec1cd839d167229fc8a98b8f0c6a5c6ca4c91f906ae0c0c9745153a6920e9289bc3c117020dec89b8bb329fe23dc90e915307494c0ebac8ba4a4e30e8c57086f50f6e23dc90e863529c62e3a89bc3c10ec60dec89b8b8f0daa47dcc058bb0a26f2e041d2915311ca439c3dc91f10b5a5db258fc8a70bfe2c7a88ad3fd0f5d43fe27791f89f57239434e9147249d3046167968505212c7ea3c88d08e6718143994b0b8dfe527a568c6f70ef6199c31e49f58df258621e0ca090781252e3bd97808783252c4fa83c106f60e8c3b4980124e127d64a5980307820dec1d187690b4e5194b8c976711f251d44fa494b86f60f041d1876918222c7c1bd8ad107520eac1e0817128920dec1d187691f562c2c4a54faba1fe1b547d54b0b86b60c1458550ff82e25e3c89b4fab93be277443d4ad187820dec1d194dd02e251243b491f9161613b41ab835b15a20ee4bb382f911ee445490e937529e130461bd8c1107820dec3b483a31f5530461d5883e963f30149818b12961747e42768ad12ece23e447b9295243a0d3cb998635041a2fec58f8c1095a34414585494b8ed2252cbb388f7243a5ccca7890e50c6a43fc54e494b82e22b444a59374a9bb05c43b483032f3a0e5488ac94b2ece23dc90e90e50c6a2a724a5c94d12962bfcbcf94dc9f5730fc7d58b13155e4454bb34fab8dba1e9c0b8843f0b4e5d3c46e819123ba133405c8faaa687007c9a149f58ed227d2b8cc94d129621ec58956e781665a5a614c2f924221adc61456df821a04dab61c39b15a159e636f8720a2bf1b7417c8c292d861c821bed15f06f9449e1ce967898571bdc61547378b761cda614c6df05f21c84b49842d017a138c61488cd224e0ee2a3ad257269543fe0fa9724878343fc1e087692eb60c24c0091f909de31028fcd7ed0d261a64a3a87a8a1ff0f0487f975b0ed25fc4b6f97b4a1ff43fc8fc83092ffa600455e50ff878243fc3b4975b2fe25ff45575663a69616fc92b9798a4e32c849818c1285af5c9416b4c238d921ea461188ed11d622a44539478981f18d464396e695775ee492e43c195760f041bd83a52692) (q (ReplayFast.packedGroup 6 0x1b24549915f17e52f5e2ad876326612e1628e8bcb170a2f5c2df876d21fa2f840df9310970b14745e594a517c216f487e876f1709147631a88e5241a14745f085bd24291476c0e913717ae607431a88e521ce170c28e85bf0eda48945f984d521911476c0e85c317ae18d447290e71396273425a851d0a9615445fa94db17e64ae637692468a3b12d4c0e85c3088a2f5c276863511ca439c47592570b7e1db43da851d0dd24ae2c10c4a9303f1084202581d97d218d447290e70b6e606e8708b84b033487431a581785f24842c0ac2f92f79604e16f823704721e12446c6d50e5a223490058118f92176a9d9c09f276517ce44f92370f76478434885f2b01f09dc717580d813205dac04c5c52b5156be21695aeb00f3aac0ce8f5eb00716cc3b69224afff098c91e57f98b6243f2bf9c305119d5fb62d897eba1f61eeabf1c5c909510aa611f81d1055208726d1c2291b455f7609a81310ef25142bebc7950a4e1d5abddd03b1db2141c81957b99f723f142838ec4af470c5c1cb579b899a11f2bccc16526e9489e26686f9244d48e61329238a8fb096c173947caf03180cbf157758ea65e8abb0c7a72ec145e63d29178aceb1354b3a412f80da04ba7d5c6db1f551cce3d28732a3db1dac8f6573f8dba5cfaa14c42f28510ce60e78338ae830da4ba0574d85c60ee295fc2e3257d5d1636e8720ae870ee417c924ca5d30ee4392836925d11a4e277928d0f621a4c34a97daad9306fc2d480bd0dca5b240c881052e99457e17c915ea98f137c241847f285a10f4ae094c6ae83092419e42f585f20bd2b95c1612d575aac1bb570982563d2ab57d4812d5d5b9e0e88224ad9f0ffca76567f848a0ee2a56c64d0c962dca97cc4df0b524be28afd2110d6e457aa35c19f1eb92aeeb6987a50b4e2aea967c5c109ea111489294b50bd64b3a959c07f25654fae0f59424a74722742ea538fa1ba193a43ec87d0c9d1f1e3e382a6a5770c2495d52138b8a484a9bfc6df0df2111427a85c7220a5efc0b2816b070a474c129918ca22b1dec88a536b82fe4ea28a9c3bf07bd2ace37c84ac92471bb43854831892a1b0a3c4c43b09091a8641897990ed20c243c491f90d42169c55986970d221b548a2816509da441454c46a18f121a842e589230b553eae37b974092471da43c48b6310623eac1cd97990d424e8c34b86c50d221b3c3db914511f20594a56967f0eba156cb848783022e191c89a8477031a06c42db946a8f131e243b4844512452ace22293ea8f131e2441897990d421da48a9980126d62acc36a978115352acebda939b23ee16cc55997751549454e3c488311f560e6cbcc86a10ed24e3c8a986d50d9e2a7a8a9d7b50f522a6c558974511d51e263b48789087e248e184937e8f1320c4bcc86a10ed2454c37096cf0eba5cac5b193a30d2e1a448a287b702ca23e4ba189230ab61e24b84878306ae045c32394732dce064aba1c6a110621da4bcc93a30d221a5c0b39144a6d74dac55a53a3b0025ed43d48ab511ca439c9d156cf9f560e6cbcc967faf0229aa8a9c8312f321a848a986cf295b5e0455851538ed21a84bcc883122a65ed48e693a3a1c247c42d685b31566534c552538f94de4e3c5355153af32454c9d191cca7d747e4275939b0f5216b447285a121ce451cbeb538f8d9e5ed29bfd1f909d652b42cc86972f1d20c635087692e862d8c9bf97d110614dfe9b789398c8e193a418c76910620c248fc97430dc6180c7d5839b1272169c2768b4d26fe2b34bc4949ea6ff1e94bcd52dfa64a17525b1c8d911ae487487393ea92730c243b4883123f260047d5839b0d42172c2d59349017a24e437a82592ece23ec47c88fd23524a5445387c5271e2d9417c88cd0ab613b490894810f061adc3238b632c6a083425a82a706aa06742ef4939a6d62b3a418c6a10ed25f44ba198010ed220c449c937f25be596cb6783c3089252b4129825928fa0be4582537f927220c47d5839b0ed20c248fc84ed224a2d3249cc8312e8660047d5839b0d42172c3b4877f017a59fc021893926de07d413088ad119a014c02a86b726fe156c8674939887e02f449c8259293e52b40b284fd03265bc40ab8120927359fc02193490f4a1b8c56a89392f7520c6ba198011f560e6c3508769271e5ee45a7855b26de596c32388310f055ee637180bd2f721d740fa972b119a285c13057d9896a1752ba2c8a72e895d0e35097430642222e44588e4afaf1edc0b297f2ae871a843b497432fa31b54be15743a71e600435085cb0ed20c24ba191f92fa216ac2768bfd2fae1a5c348980cafaf47dcc058c16afa31da42d39349188e2c542ad82f92ece484447c86b7114e1e0c32384cd2c695d0e9c798010d421da4184855b23f213b4ba18c07224a2ff2ba1c30923f213ac05e97d127364c942ec86970d2206c4ba157d18b5a5344b9c8c46a6c31be49b057c5888a1682be1c5b727355ee6b9c8b64af6b16c49cd523d8f4a48f21f7c86307dd520e9b7948328f95e862d484df017a50b4b4956578d6e595ca4f579f89aa17ea350d38f06f21a82bccc39d1f555e1e35a8484af031da49b557458ab65e1c3c3488ba1ce597a405c88b10154dae18485b109de4daab5ec6dd09be10bc21396bd298d52c66159166a8eb485437a913ea87713542fd83b9258a1c9c35692cf049e50ea9fec4d51e19) (ReplayFast.packedGroup 6 0x313c37695f917590cee19d85ad0e7e534419d85b7067614443ad97a118b6305431a88ed11524bac3248c590b7e602c617433b8a220c8419d86ed17ab239487387ba961b1d6c5c44b018ede2eb252ecaad2692300a19dcb0106761d6c47290e7248231840e48c4f259e297219dc75b0392313c5278a4b0c6a3084b338bf72f620cec5644b018eb6316c28886cf0f5223948739241158e0724627980b14bb4cac61d41c98eb607243828c5b10175fe43b78bc08e0b16f432fc6ed2fd5196e3b6976a83931444367831b0eb6172c32d8bc10dda0c8447290e7258207245d18b97271a47dc5df465b8ede1d6cc16980117ee4d4c597865b2fbe308232dd80126a6132c3ad8b2f0dea1d743a0873b0b7a455447b91df246e05941ca86af0b524cc4a1f46598ed65d5a2c0c72f0b02547a284c6ed0f7509c62dd920e839323ac43b88ed10ca22a427786cf07a21c149e392eb2786143c28481c90cb61964138814703be202c2b2433b817a1cfc39e873b0e725ecc5d091f50676109419b836b0cbd28f66fb92ea941b16a483f49f991da0c82319c5ad095d1446288875b0eba18cc5dd49a18ede5fc2319c76f0eb614443ae89a117e218ccbf88c488c671d6c288875d13422fc439f8633165247fca4f88f702ca48745d08635183518ce3ae85110eb626845f883090ede5ff45628a3d1482096c1718633300247e44728c5f09da451c9bf8c34934314443ae875b26a62ca444c8c490e7e47fc47b921d0c6a46ac60d48998ede5d5a43ac76f105518ce31a921118350cee2d380bd23ea5ecc2128633032a0cec08f865fa37e0a3a319c1b703763a1a288c7630c660dec28885d98d92608c3d4451190ea1d8c319837b2ff2156c3ae85110c6a43942ec8b15160229748fa85b7096a4b7a2ecc63306f614443d486910d8a17643ae887513421bdc2db87630ab61ed499285d511f212d4453864f0c8e6092288c8750ec618cc1bd97f90eba1444b648b148a231d8c319837b0ab623ac45387870c9e08ec43b851111de1f142ec875d10ea268437b862d0e7216dc5eb85d52636052407084190cbe2264033980b13f126865939353294521d63b1863306f65fe42ad85d90eba1ce437a8b630f6e193c47d88f711fa191c8d4921d0f8a18d43d490e50d2e1b1436485b70baa12d49648c19158647d462346338ec618cc47290e72ece18cc47290e711d6229c43a85d90eba06fc3b187b929fe16b459384d513423c3458685b91629268639f93188c671cfc8f186330ec617643ae89a117aa2f7cbd88ab0934318d43b197570eba53c2319c6350ec61d743a086332f3a5d5c5068a0f180e1b944d046338eba18d43b185d917aa43943198ab097ab18d487e85b90f524394bd285ad27b2534c54f4875a6a6176437f875d0e7221d42d68bf511d64c6c2e28bd497eb1d8c43a85ad21fa1d74c1585c317bd21d63b185d90eba1cfcbab96c910ea2fd436a939b0b7e4b3c5ea4a5b82ca296ab64d8293039530621182490d1d2f565ea86a1173952fe37e94bea3df1c64361510189aa1c9a4d0c1ef2e6d1d962d697d88c671d0439f91ee8a2300dc01d85108bb31d8cbab87650dea1d8c3db88f7243a18d42ec875d0c66267c4d08b9129c62e9a319c7650dea1d8c3db88f7243a18d447d92530bb21d74a608633220230646238a3b146e538aa60ca331462305ca718c44a2031d9437a87630f6e23dc90e90e50eca1bd43b187b711ee487431a85d90eba1d0439f910123df5e748d58a9ea203301c61f8ab09dd305e41dc4a35aeae2e9a329c3fd0a9117663b2875d2d920dec2ad85d9146a209c774982d188a47bc3298c069dd360b462294c1188d28d68808bde8ca71d8cbfc8a0f141a30a455845d9ad920dec2ad87650eba1cfc3b186f50f6e2d8c47b88fd0c9e1e1c90e87c50c8e18d43d490e50d8a1b24bf286a10bb2306454f86f929a91766323831b1dd208ec5638a39146a194ca6885ad0bb15f965e48a912fca2fbab64d6c92f431cfc8f156c98eba1cf439d97a1305a311450791f111ee487431a97b1180e2ac40f796c8b05b13bc9d857a18a3a47dc36486d50dae2fbc5e497a1152160a63508ba68bb317642ea814901c25622becc7410e7e05c41ca86c10b41437686e8634aec316a405e86e5298d2fce36e97608ecb1d941bd97d926a61d8c3ae873f305247c447b921d0c6a60b45e4975717e62f7ac16d21d30575ec435086350eba2fd49a48a80b05314743508bb68b47168c89951e38b86478ac0ed35317bd5f663ae873f0eca0dec59297d9303a16f458a581d8eba1cfcbec85ad10ea47bc58057d98ec643f49208b1511ee487431a8bf316011d963ae981d164a1d743b297f9162a156c3ae873f304e23dc47e921d0f8a18d48728b0114ba53448fa85ad2fb1609e2db9240b03b60742ad94c10eca1d7437885b70f6a4c942ea88f911ee12d4453921d0c9e1ea432386c526a6528c37d982585de1c8ac0ec75d3039608e47290e70b6e4892c0ecbb70d424d4c28e581b8a5a15d2a60c7650d921934a6054a397de1a845dc524b81ce033289fc5b9227e492a998d4a324652fd65e486a117212fce2e1887497d3201c4274be185f219dc3934bcb84e21162549d5170cc5273625c914093974854a4a93c68a3b2e145f485b70a3a23dcc0d451d8a3a2f2c4e589cd243a43e43d490e517c2))) (q (ReplayFast.packedGroup 6 0x97c52d83952f3a059462185bd26a9296e2c38c550dc6097c3d38a2f14560c5418b93cc914313bc98945878b0e310c0b8858718862ed43b788a1182a1b4412f8a2f14560e54bc791da8b0f2ed43b788a1182a161c1d197df1645161e2de825f07260594450858718292286372825f115a075c3d38c3f26922ed462d8b231142460462c458994b630549968c552df6310c9278a5b182a1b9462d916302ca097c3d3832111da239494c88a9241a162434d918118b2192460888c694b70c3c52d979d18854a6647290e7249e316c39691c894b7296c8b15271812600c2927c6f9145e1b7c5159163061e072412f87a702da05a4b0e91d326c207a49b5913aa47f1dbc5da52338f4a5baa908c1c9008200fc1a15085839251cc08e90848c7f1914a60863e8c87199c32196af0c7d21f63b4864b10fa59b28e5ce891e6e06747d24da38096368a1e7c3cf0cba183a8d8c6e52e5d31364549682912f225c2c54c0f891e0f2a44bc8970ff206ba5fac2ef2e352e1637b94ec96131b7cb2a4ae7839a09b2449c43f0dba4a62447cbf525d5204e9c787a88ecf1b7ca6a475b8d8211f2288c76715cd0b562d291b08393072444982d50e7e16dc8f1837a8a170e743d742db8aa2142a16ac8930b7a07243b1851105aa0b6c44784598c665d9a16dc5110d9e0b6c44985ad0e7e1ce42df8459161252fc8fb8b1688b3144431991fe85ab144436782db1126072418d86a115be16dc37a825910260b541bd839d175606fc22c8a7c85b74d4c44985ad0392144436782db0b6e16fc1bd8bd10eb647dc5c242db8a221b3c44985ad03921d8c35082db0b6e16fc1bd8b990f5e1d6c3788ba885b70724288839d14fa4d245c68c0f05b62eaa285c3d10c6a142c91f4bf5990e18d23aed0e723fd1d6e380875d0eb61cfc39c96ff296a100c9db85670ad619145fa8243003256943479297019212aa614c6f909512f2e14180db04f92c362ad837a930722a4975495d874e1c9a449c1c90ec61444367939a911f2dfc9a98ade90df05240da922f06c11d9622296748e77171429f472f90460b722b0c55f0ac21cba16dc3d10da21b7c39e873b2cd60b9c12d8433284a0a540eb80a529224f1a16cc2db05b25622397c23701c6260a319c8f7243a0c820edd3b70a3907263198511039243cc472920d0d9e1d6c3b296690e5e07240ed8511111e43ca397d71d04ca4dd40b292371759076e0ed85b70a22072487988e5228e439c743463383b607242db851121e6239487391470eb64ebc3198e8715f1072643781db0a221b3c3d488e5228e439c906863303921d6c449839d17962c342db87bb27361a6c37a872f21da25744ac8a6126fe2c6a5e5c1db0eda16cc3dc4b0d962227e62db93ae9127144436787a9111f2394873888e90df144436787a911ca439c319886f111f076c2db90e1161921be1ce85110d9e1ea447290e710de076c3ad85b721c22a1a437c1c903b6144436787a911ca439c476886511521d6c39e873b0dbe5cf4b35825b0866223c2db90e1172d18ce28886cf0f522394873875b0eca4d4c31947658b6e076a319d3af21c22ba21c0c2f92c6a233425a80a508b5076e3ad81db0c661d9455f8bb50ede0e049a98bed073a20aa1c0c75b2396076c1c08765839249c426f86dd0eba1cf439d961f107e0bfc98485a9143e48ca319c1db0c6607243ae97608c671d6c5158a2f03b630a40e44381964647fc5da41db8392076c36f875b070230545148a2d0e0614443198c43086a16f490a850f11261a74b6d46338eb60e0460a86350eb60e040ed87412f3a2fb40e485110bfe23945da9147145628bc3b783090fa64dfc22ac4ed185d076e3ad8381182a18d41c0875b157e144460a83d123961b3c0e487030bfe23b44548865278e4bac5e581db08aa1a6c21a8c430c660e745f697d9176a16b48aa463387021d6c28885ff0d9e23b460a83d1157e22a49e381c90e064bac4328bcb03b6115421a8c430d3623948a391cb176a493c8aa876517d90e06288838113f111663ae875b0e7e1cf439d87390dbe0be4b6983b9066e0da41b588912c5a4a5c27287212dfe1a2a1c0d1cb0702472c31991cb115214449e392eb046a191c1e888650d9e072438185ff1796135422a84330d361c9c16782ef1899115643288bd08aa1164378841901ba198c43784c4989b46a428886cf039217fc3ad873f0e7222f421a8c4d23c62c6a626c4d50df20a8c15080c1040259d42578cb70b5a1a9462646338a22072445492c125d6191c3ad874125921a9c35686af09aa1c9c17782ff14c21bd49088a97072a2a1c093863322a9484628881c90eb61cfc12c91e324214b268f481c8a5831b7c9d04bcb8d462f2a908c8a90d9e17fc45e843509aa484455b43818eb627b44f78381179e4d4cb338b07172e30346fbc6f50b7a45521c0c1bf0eb627b44f785110d9e072439f86f923c637dc6068aa3073a1ec447291470701492605288cca4230be49d68890a39723dc90e83210a21468e61393b718993a1e3dd87b90d3a49226fbc6df05f24ba2624c4df23951cde3ba873693970f3492148918dbe58b439247ef81fa04ec3f7450f886a13bc36883d10bfe272c90a91a3112622444548865117a21dc975845908aa1bc42878235083203740a38a9297eb1cfc39c96a10a7d0cee2d281bf0bf107263ad833b0392) (q (ReplayFast.packedGroup 6 0x1dbc4338c4f0b7a2934524816502ce2fdc1018b2f0f7223ec47c91a924a64a540df94492f0a3184112820d105e3e648f68199032e103c14f835301be08e40a492a0840700544338271189d06b600a8867189e06b4597820304e305940b3921917ed080e095801510ce313c27885bd040606bc44b87f90d36583a101c01510ce313c27885bd0182080c2c591e111fa1eda101c1ad165e1c04095801510ce313c278876f0b7a10cc34d843522aa308447c84cb24ae1f5a0d6c12b002a219c62784f10ede16f45268a490dea1ee447c88f711fa495c8ef87f72456148420682a5041a080c0d68a3f0b1606bc069814b086e0fbc03341ad802a219c62785bd0ede13c409587b911f2495c29083e7054a083463086fd040219143a482032456103447e87f711ee477c47d91a90dea2934524816502ce2fdc4d98ac904aa09c406081ad0546052c16892a084e300544338c4f02ce2fdc0b283950d8212b42658270854b1dbc00a8867189e16f43dc88f9252a23ec8d486f5053604ac2898a4d149248ec1aa8bf706060c145bd81c9054a5e641298269054e13ccb4481bf03323c22152c12b0ede16f43dc88f9252a0d54186830b09e2495c1a992610a4248ac20688fd0fee23dc8ef86f5147e162c0d780d30d4610dc21c91bb0f7e08dc3e0429f854a1a7414f48ab84960c02433c5a50b8643542df91251875211e0cc8e9884e309c461047b7a1c22f023aec43b2e191b664c188fa8d17107c2024663a23e4992312c30706f9183e3d297170b41116e27788d088af116c34a84568b131814301868a88ab02dc1474209a45e06d200ac2090dae2afc3678c550daa30543078c5b002a2fb422a8b6f2e7a44645914455945e28ac1304209802a2fb422a839b073a2dbc55f8bb50412596c2c48b2307031d74472420998aa183c62d8455176a1dbc00a8bed06120e7455f82f90412219c87f8c430c4a30541e8888f0c26191c0eb962d0701189636f801517da28bc515973d302e10fc2d396571645184e31a8c87278d115600a8bed08aa184c55f85791769184e3788c590c0a1bd4591860f18b600545f686df04b648f44248c4288ab183c62d801517da46b422a88e521ce48fc3db4455802a2fb412b8abf04b22c8ca3684548c1f2ed4376801517da1dbc3db88f7223a4874b028b6f269e2afc3078589945e28ac1308588841300545f68209073a2afc1cd8b6f11de28bc515977f182a0984307c32118a9162631a8c148413183c5918589157e082462d88ef002a2fb4879960518aa596c5b7460f908e00545f692bb1769162647792d48b0f1b243d5445596de51f48798c54841323bc00a8bed04121154621858718aa162455f965b16de0c1c1cd9113108e00549d38bec8b13211c22a8c43002a2fb412b839d02ce00545f690f11769161e477801517da161c60a8589157e0e7436887b08b13082445596868b0f5f9c1044455802a2fb422a8abf04120bbc477883f182a1b641ce87b088ab082445586df04b648f4301968718a9082600a8bed16462ed442391b702ca23f437a876f0f7a082462191050b7e30ba104c01517da2ed44238309225900562c38abf0b1248645918255176a1bd400a8c59041a082418783950d6e1b0452d88fb2352494c15388c123da030462d83e7095a133490d8c14841316245da8b6f060a4864591801518b20834a2482250ede1bd42c38abf04aa082494a835514b623ec8d482a703460e7c7b742098b12486459186f511f2296a062c24f06ed00562c4921916461bd42c38abf04aa512400a8c550bfe1b4c52d88fb115222f421980c516de0c3c1ca86b7041213cca7686410e8e1152279c1c929020874120833e88ab1624187839504d6161c55f8c550da651245178a2b0c8e183c1e683cb210a00c21acc24903f108262c48bb5018a2dbc1878a2b145e0724bbc8c2f025616fc90c8b230dea296c47c92570ede252a062c58924322c8c37a8a5b11f622a447c8587157e005462a85ff176a1dbc182935b11a2191c062959f0ef61152062c01518aa161c55f86d30b12486459186f514b623ec45481dd0c264d6c20a8bb5060a23e494a91a90c5a1dbca248a2d1452080410e901111820d541a782270186198c09f9516802b182c3168589176a1dbc90c8b230dea161c55f8255289228bc5158a2d1452296c47d88f9235222ec92b835916de07241879779072a30bc35b826b0b7e04ac3128c5b0d9a0b4c460870f0e1a0a8c1008209040610643238661018a19041ff885107ce00c429080fb09e60052312c589061e0e5435b86af145628bc0e49779185e48643338625290219044a5c3e709da14821acc58924322c8c37a8a5b11f60d644a582cf1855252e36d8667235220542c38abf0b12486459182550542080465b87390c4a075c36b839f04f90d662c48bb5060a486459186f514b623e494a88fb117646a4305862d0ede161c55f8255289228b45148c5b0d9a0b4c46082a30406030c37e894b185e04ac1a883590e1e57bc38650118b122ed43b7921916461bd42c38abf04aa08048084c11862a09a41cb4a5b8b122ed48aa85bf0b7a30bc8828c428b1316240b88c4291433cf40ce8e908b1316f40b2889f21c22ed22c3cbb50b0e31545178a2b14b631642c48c4302e221ecb63858f3002470c37c8c5a8b1316245b783050b7a228252dcbb50ede) (ReplayFast.packedGroup 6 0x181430482209b3f370caba8dac96f318146cf8b79192e195c5bb53c7abae0f8a66ed3c719ba346aa51c24f232533766d0965d1b424dfc6d094a31946530466e4b798c0a2de46cf54c18c06181c2518dcd02fa061c0c494c129a311341f154c1a23e36bc6dd8dc51bb2321467d8cc1009a00d406e95b3028e1f646d890e3047235c41d68d5a99bb06fc35486b10e3e44bc6ec8cdd2635528e9d08da0a9271ac430186a90c0a1a146ce8724a92308ac13b829d103d4fb635886a9147e0eb439053e781fa4f361a59444a78f36849d08da101821ac435c936b09594f0e3ed80a6a75b180c30383e31b6a113423b95e918f54e9e35886b909594e3e3018605271d4e8e2069636a7431094a8c538f8e3a47129bfc6030c0e57025b7cdd916de36ea9b5c603143d33766dd8dd30b9a3712669ccdd26d6145428b8cd2a6d7369c28d8cd6a67705449e0527180a2042c93853318d721ac42574c59884231623efc7df2bd14cb63a287512657014402a8544a637315c00a5319809e4cea659c42b19654c36215857c98af180c3028c56a603040c8e94bc18d721aa4bcd480f827e0d2c5e08365101e20ea917c04f245d4ba60eb90f08d171814303868aa5932c342b252718c12181c01e9270a58308fc1588880a577023406d80a68da31b44a49529b8116029a108c2b5024d004e108862f00260fc294cc5e70aed28fe1278797147d49be21184a8a4db012c11787caa4cb002c053522b8ea61cf41a095309aef101c6ce8d9a99a309e49ee4bc1845a0d2c107497981a6037c649421f8d621aa410f897917821c824bcccd10d5225e49118243147d33463a2873d210a48ac3cd4c978c9619240d64b478ea648ac64b93290c062d1c302851d0d5225e4a868b48992f42143018add1aee0afc655942119a2325c0d1819d19da05e46835235a46a065c0cc8c88a4c31ac435d804f00a60b32927c7450e7a1e6c3ce815b0ee148fe35886a90e4a03d4a2e4a5b8e8a180c302873d14b61e6a91dc6050c1208fc110512da25a341291accc703463232917c03f0c12181c04c8105006148ae302860904860882907cccb19be18bc66951ed85c60b1a896d50b1a0136e66dc8da4a227444c687511fa23e106c20c8db2a23f4f9c6e151198c06181ca884db99b7218bc6a051139a0218bc68c5011a0223762878c6cf2c160c82842c6050c1253da836c5192bfd40466a4862f1b5d34b63068d2c9fd337646d0860d1a69354e6218d1897ef2fdc6a94c4f8d761d4c62748a3a6b6228ca424f6f885e3672784c24f147d367612685889af3180c3048b2e9a4f34ac63684531a4d353e68182731a0d343635886a90e49331663a8d7908a635ea55fc6030c0e54641f185a9157d28f63678a3c996f546c6604c8b998a322c0ce8ce6995f08fc440421f8c0a182417e82ef043d31863a2873d0f39317e38e83b898b7180c3048041048a49bc0fc4c598c0a181c298840498ab1e048d04c4fac360e52621cd0d19fd30ee1939444985f1d4c39e8340985b00e411992a098430924244842f090d22ce3048607116530561938d2c97ef32bc2838d4e97db34d46ad827519092f061218880976b180c3028b7b80fe01f434448b3aa0222ca5b7c7091ab52cbe12281f896473464ab38d02959334bc3068d9c957f1ae430186a90c0e109424183e294b71e7421791c4949f042cab74a4d885e1a22525c325064e3fa2524c305069d28fe2168588945f1abc35b8720945b10ac94b857e945710ac9364a2986f600524e6cfc9218e174486a49839f92433c2e990c692971e548ca48f58d4e58fa3d1c03d00823fdc3d1903e8cd31b8c3349640918310a4afd4897961a1e1a433c4f127d91dc63408683010d01a63b889c5009e01a402a84ab0be217ac424c05110173aa47ae819d1f911dc62e5806900da015402880710ee226fc40584f52bd9202e2e587f88ee316c43b889b700d20154027854b095610ec25a84b30baa1bf4433889a8ee301a402a804f0956152c25a85b1078b60649d140698a9616b43b889c5101626fc44b89b7111a21242a58771138a202c4df8897136e16b4029801f003a01a4010921b0c6a2394906920f137614ac1e292410a39225e2d68055009e10ec44b84ad096a175487c889c912f1bf428e876b2ff1202e3b8806d00e2202a433d3010a39212637486f90f6a27344e8480b8b8e15da3fcc07100da15da3ebc6f900aa013c21d92348f7f01b4038857a8ee317a42f0806d00e2152c2e285c3137626fc27887710a3a1bf4b7f87770af51dc63b885ad003e007402780510b8605dc4df890b0de21ef489f88f924ae4c323dbc6f90d5a122c38f47ad884210ac254458b8cda5c12244c0412b4d10de21b978d091113ce02880550a91122624485bf0b6e30b2244d303086d10e63a496a2886f10dc2db8bea886f169489285bf17b10fbeb5a86e30cd25204b2043538572239a186c7b9223e23d2185c49109110b4602a95e084e310ec23683bf095906b60d68bf704e2313c5278a4b05a2225443d42d1835a2fdc1388c4f149e292c0b896c6835b0b4447290e70f6e16dc0d642d1949e292c19087ad0c6a5ec462f839b18422b241308b7a854f13d4bfb42a5846e4a6a14fd06d1dc6141c83c4271901606b60d68bc084070e6c42441ad8ede00544338c4f0b7a1ee447b91df246e00540d68c3b0b8a)))) (q (q (ReplayFast.packedGroup 6 0x32360b8818c9913052476d49298d9e1b5c4944c83932a25bc1ad8a1886ff0c1c36a837e98f30b8cb694c6980a6013c36086b50599319e07497a698af10748a94c43a8ae500cac642dd853a0b72618c70908320b7a5dfc0d72bc5142e36b850a819f25e40678bbf198e062466d4bbf819e2efc4bc81851a352efe0678979177e05ec0c18d14977f033c4bc87510ea604545df8c310ea21d4c08a80cf0312310c0d18cf6988706245df8c9e949f36fc5278cbc986348d46734bf79a26293c6544bbf807a18243039318949f141c00249fd879a2fda067c979000a0f3464280db13fa033c6818d55030e2fda067ca4f13fa549c3458c8501a225e40678005079a180c3028c73177e48ec1d68cc7191a344c68c91131a1e14646848c31056a310c093953f03192efe5278c7313fa549c3458c8501a225e43a286050e7a1e7c91d8c5718ce335c66f8ccf241e1e045df4c67a4761d14639873d0f3e549c34586052a4a2efc5d193e50a32334c24b8c9898af48ec8968c5719c60d2c6a44c5787563582527cc57190927f664280dd1b76319c64280db01a2324c24989fd02be10ac5278c6898cf27f45278c8501a2319c2498ca298cf319c639923b18f2328464c862f1921319e639842b24760eb46338c7982be10ac634c7450ea2125c2a4857698cf00143018605191232846488c95069626945db89a30c1a4a0c1228c8e93fb321406d80d112f232346818497092625e463992c122263464687804f198e10ac0678005079a1d143a886030c0a345c2a4851b186227f4621926b048a48ac0ad8a2a949f32144bc8a4f18ae17c42f58d1498af03746dd4a4f8e8a1d4452785c50a85293e6428979149e315c6348c7918ce331c2f78cda98f3344c2f78dbe98d300141e686b90d5212142f78d1a98cf036c0688979000a180c3028c67191a340c6878c73258214648898bff07a230c2633c5ef1b99315e5278c8501ba25e435886b91a2236d42f284a8949f321406880dd000a1a2c66a8c9b1b66128c6db81a519e648bc2838cb892f303640698c572a92318c4bc8c67092e067c640497981b2315c4bc954918e6320c0698c63258231bc2498c790c5e32740278a4f18d1327600286030c0a010464e8a3098d3315c06c80d318c6552463484970336320264ec60d18d9315e4bc80e1019e315ca6a809118f6362a62bc0d31946315c0c1849724e2336c0cf8dc898af25e4048849718ae033c0cd8cef18f70ad40664c5792f2033c62b4c73885a4e3a62bc0cd056a36424bcc0df2a2225e40708d5118ae067c24b8d5698af3334938849719d6066c6ab4abf881618da030c40f0c6d00166d0965d1b424dfc55f800500c2370c11790851a8501866d08c570c06181caa28060982b180c304953927b649da030c005182a08bc6398abf1b42315c88c8cdd18f635042e9806098f7421455f406180c2017411386030c1242146568c6f24ee54b40fc831b04de31ea60acc73000a018402e8227157e368462b911919ba180c304953d197e542ca9681f9063609bc60a8c8318f75034ad5421181d20842639c005157e54fca8540059b8a368462b911919ba06c4a89800498cb57dc3e540059b42180c30394d118ae368488c911f157e545c61c8cdd02960d5c6d091190086180c303951907c601c423b954918ca1f2c033928510e213046d28c7b2b6633cc05495e9000a326c28c8a4f19a9319601b8039006a546c6324c39a10a34fa60acda118ae180c3039544957f368462b86030c0e305455f8c392a8a320a61ccda118ae305455f87450e7a1e7c66e91190c06181c1f1847718fa31ec63987810ba616a400a4c158d76180c35486050c12089c60a823b046a08bc6918d3b231607e260ac2270c0a18246b7822d0442351a55fcc3919ba53c46d08c572232447c55f8cdd01b200d46d08603143e57746d64abf9b42315c88c8abf1872337406c803529e2447c9b595dd1ac92afe61c8cdd01b200d43a2873d0f3e53c46d08c570c06181c55f8c1519760f8c50f844d1b4e509c3ec8c9c982b1e0400a8da10c06181c2d483e2957f30e466e80a50e8a1cf43cf94f11b42315c88c911f26d630543c08abf0029305660a8da698733374a788da118ae446488f86032a7a357ca9a8c391ad2305450f8da6982b08ec66e80d9006a368402694270fb200d43e587e50c061824303951907c6021422680a91dd60024137811903f2305261cccdd1b42315c88c953d01b200d43a2873d0f3e53c402187510c0a174c6b3878104764f1ca8b8da5284e1f642a693ad2a32326c0388085149e53042a28db91871545e9b58da0a78f33746d08c5722320364ab693c726d636929e3c08d006a180c30394270fb24f1a6afccdd01b200d4a788da118ae4464301860707c6287c22681812ada023405487d91abe509c6d385d31b49357ea8b823b1abd547e11c8231046e34cca9f8d6e99eb093c9184c9d815257a40468c9d245e33d2a8dcc6d2a7e31caa8bc23b046a359ca9f8d2a9467180c30286570c9a28ca980c0512601315e6d086030c0e570462b53a1836a58a416e4c579b424e8462b551181be0364638550d829604f466b4d3f809a012c69f4c5798ae3372a85d08524ed315ea9081b10d621aa42fe912f002a1c7c62b8dd8a9e3052ca76c1491ad12206113888124ed5356070956aa9a733e40cb8cdea983) (q (ReplayFast.packedGroup 6 0x253c4588950807f01e48ff88f7243a18d401f8073071e1b7495b896880e701e401f91ff11ee487431a803d008601ccb9f896880e74394039403fa3fe23dc90e86350ede01d402180770636442c2818377007e27b4bd989348a0747fc47b921d0c6a442c1c785018dba1b7c48c403f91f2229c01f804306b61e1c2a58b0d0b4a413203cc019007a010403c85010a0614144a3896f143247fc35088f7137a4874465910b123d141603b807506ee1dbc00c803d00865fe4514850512b224dc1ad84d52e7e413c710905308a624fa282c76f007a010402191ff21fe23dc1828309243a259431a90e52e7e232c48c450180f21dbc50a850112fd140e3bf807900ee006400d821d25960e3c362850509de1ea447290e723fe24dc18285028a0b47dc508450380ee006400d821d0ede23ac946935d193616e42828503140a5e1452345058032006c50097851485140e021892f259628c2280c30521fd0b6e0e492b480f34adc03986d7224e07243b7803f00825e2c89d830321fe26f2039c1c9007e00f402080730d4244ec48a88cd139d01ce01e8041035a233449a401980324adc16d807318f2274c63c80730ede2442039c0790ed61dbc3b680730a0626444cc938d134501e603c839f00e6240c2268659136a17fc28081dd221623ac47288290a0a26a232cc6d700f20e7c37687ae80f301cc28182db12de25c432d896d271a19644bd407380f201cc9af892892fb0c1464d492980e601e494e898a924b1b548b0921480e70b6c4ca82db00f21dbc0398a1511e7238c912407985b601e42de87a3b002265203cc2db00f216f450a40798b7a01ce4798043003224bc49482db00ea01cc03b807913b2265448f927b224e0f444de850126a625ba281c2db0b960d7c28185b1142a1e8c48185aa8a070d7c16d803d0086140cb9f8a152ff21dbc4d4450386be172c16d80190b561e8c32d97f9253a140c3b589e91e3a27923d1c35f05b6285447982ef0f46247a481c9030031140e16d89f1253a27521afd35111ca439c1be42db85b64d4447290e700324adc63c87c3228e271c1af837d8dda16dc3dd435f92e22494a4289c285b7271c16d8019008631e43e1837d125e140c49489dd0f5223944be891506be26024eec92512e227744dc8a1c86fb1f0c63c82db12fe24c44e78399060e1b5c12b837c938f00fc01e81bf0b4a06524dcc3d10a0126d600c89b5105728dc4f48759105526d600c8043125e0e3c36e89e092fb006495b86d7195a2394873897d0b6e32724becc7900324adc4be8981a28e439c2db8e8692071b741c748c783924c12415c04100861b84315470d8dda1c32282c76f060a1f4c282832e8a03442c6439116879f0e8c1da435f98f225f448a42dba56e006216cc7770cda1e62019d73f1315006600c89810dae20ac3b1829b0066140448189b5130e0e74bd888ed11d622a440a88a7079e0d7c16d898b2e9e26a43768657295e1e14463814d05b10b6e45482db111e4bb44c88647276e268a1afc3cf114e095c3b1830703ba3d941af8b1f1796604a4dac50100322604415803d00864d4c4af910b03ba23b430988a913164d6c32b973f1351140600c85ff130220ac3b186a112ea14044b2921902e25d5c4b745018a0220ac35080190ec607249a9978b060626d461189ce936b260441586a1003200f402182ef2e7e26d41e8861304f209cc70c4503807a010c21f85a72af5140601f80410a020d5c19e882b0ec600642ff90f311d6140428188d109de13b447688a9163e26044ba86a104de006c03b896512fe25b464182650df60e8c17782c504422d1c8bc89692e4e223a281c82b06ae00643b189810bfe25d4350830324224ca44b245019056006487988eb114e1d8c4c085ff12ea1e145c3878725c6191c28088d10606140c908897b276e25b2281c07500ee0ddc0e4978a8a0300fc02185030a023b824bad10b073e0d6c182974680332604415876300ea010c03b8ccd11d6229c00c83771372267c4ba835b073e0cb43c349b9803233344729147130220ac4dc86a1290a257a4dcc019199a2394873882b0082010c4e386290c4e1d0436d89b9199a23ac453882b0ec6333c3c3835b1975333e4c0839f00ee01d400c8377199a23ac415876300860cb465dd329130d0cb6414835b060a528419685071ac5271e66688eb114e20ac3b186470f06154466688eb114e20ac3b186470f06152c3c288e521ce23b445d8cbb13021b5c03a801b138e0d6c4c389a3132209941d186670ef626a437697e92d1a16b431c91a6938f3334415801911ca439c65d897b0cce26e6a7f897e8033333447588a711da22ec4c086d710561d8c020804300ee01e418d81c926a6271c25886290db6191c34687850f060d5c2a592110e921d546678551003226e2667c14d00661a8448189a90abe1bb416c870c938f267c35089c6999b43944c04cbb93021b5c8fb4981930231e44158763243205c44e9d757123d26064158c79122a1a84488482b905631e449a482b930226c43b7882b13a632ec3e18a18997722644d84981873e0e744c0935313a532e628390a6995b442c3d5839d12c932a616490e90585328e21a930a86570d6c182832a994301246ed401980ea00642019130993b43844c34c9b8bfe234264ac2771fb1324e0d381a31e2d324673581a51c79323e7b193cb1e1d) (ReplayFast.packedGroup 6 0x9cc6ef4a1584ee09cc7064a119c4a09d47f64a058d2e1a745ea87a88b0f2f542c34a01803210ac92a46438dee190a4f8c7792fad27b62e2943a934b10ec4d24649809a192216ec0d505b927a602693a2901f08b440746258736189221cc7550871279601c8da293231db489f46bf8d7e26424f0c7a7247127760238bbe854f171c15345bb8b764cda4ecc5b3266527560e4916c8d2b04ec34a49d381fe55824e7c4092b85111e187833e84cf111c13349cb81d231ea4e3c2b118cd21e627b88789387072498e4869839221a24dec1c928e50d160e48344868307241a0475f83921d7a4dac1c9282126c60ac815b0f4126a60e491b2934b1be490149a383925b024cfc6e11575266636e94c6932b098c82a49918d5e4c224c5c1c92d11261ea8c917e92ff1deca5f4955839245aa46ec6ad2aa51f3e3d2967a8f571d8c9f747a3983a0012352c019085e0934941469581fa0462324c0e1157d184622987a28a173ed484c81a11d390e0690e911d060e3174a36431f870218d213fc04f00aa12ac2d6896d04fe172422284ad2c7a1be437e831f144e2554501945f0d4a23e447b8877243a18d44f589cb08f90c7e13f8055009e12ac2e48445095a1bf437486b72c7a01b4035806f00e20c7c4fb894d144a1db43e788fb11ee22a445d921d0d921eac28592790c921844386968f03ae0b3cb1689268a171b2446e89c50a1645bc493948312e50c7e027805509561a542d6831e91bb05c446e469584fe015402784ab0b92111425686fd12a227fa13fc27f0d2a44944ed804f00aa12ac2d6863511ca439c87089968d2b09fc34a804f00aa12ac2d6929d2ff21dbc4c7497ba48243844d249719eba068c754496f8332392a34ac27f009e015425585ad13be1a5451386f9095a25bc51289711bae25324b8c6c105de43ba34ac04f00aa12ac2d686ed0d2a1c044b78a250ed6238c3de496f8ef65bfa34ac019224a282c00f801d0042253434a8a250dfa5cc234ac76b2fbd09fe02a804f087612b437e86e90d6e25b424180a52c7a1f5c89284ab0b5a09fc34a97ed142d1a5624180a504fe0c7cbf68a12863f238c920427f9416289c4a68a250c021dac27786a511f623e447b881523be44742c2858321ea05943518695138a4dd49938973124e0b4c13f88d1063e5a6a4b6c6a70d5a12b24b4c7390e7e15124b2c14b02921e1a4afc05500a213d4af9495989964b6c25595552859254e90a949525d525469a8881d3005253e91384cd08761be43038605000a56fc1e684a9178216a49f149478032489c41f824d099a1be421d8e1509525864074842322e61cf43a887450b1215bc73485429287071c621493f894e5db21a1c1c9068524f629693349277054c09881350a76514249bc4a72c2924d613b92ba926300648ab4929803256ba48fc0e9024e10ec15c4919806a319248ac1c710be192c1094911848e0cd4a66943c9213104401d80e102921f2a481c03501a21f02465c0d901c238a22aec04d0aba1534aec485980321d1c3cc9611049e2e52415c0190382499a056c27901591e8e06c95b28e9f00643a7925b242d0cfe0e4833e8cb300e49e4458b828e0384a7d450583920c4c1a24501961a28a42a68bda89c305441f5426784ce032c05144b18032138499344518032021c935824d0f350e3e00c80f7014249ac3cd42db8db619dcb204283803201449564043a2c25a92020c6a70d6e0a5a01ec6c1090100ce37c84d50b86529a00dcfdd1c3a09e48174019807a006c00c88270506261a00cc01b007a006449e85791275006e01e801b0032010c019893d12762424184876f21fe5ecc4a34033807a006c01986c90082010c1418987122245bc372895f09620724bc592b7133e0c0c84889b085076004019403d8066006c01e86c90dda006416d838f050624ec49b876f267d0a0e019801b007a0b6c1c782d30dda0104021845105061b848d7862688a300cc00d803d05b60e3c376839f2bf2257a1c7c0330dda57e4488428380664b5447290e723fe257cb32899e807b00f4020825f29cd006e228801b0a020e3c141803326a26004472899921ce14242d696f8803700cc36486ed0032006c65191f730022644bc289a28a031e8c019445180661bb4afc898a871f0064228893f0c6a2394873838e88a300cc2289801130d114601986c922de11444c589690d424adc4f6445188a200cc376863511ca57e487394ff256e26c2228c0333002257a1c7c019006647f449d42838066238c141432da43a4d42141c0330d921bb400c980313f224fc4a184b90c6a23b445d870b0c8e00642db9241276e254203cc4b9218d01de1cf86d50bfe077403c9117221623b440a8077117901e642c88eb221501de228828280eb1d8c3c340738dee162a01fc39d235900ce0208043007e01cc019892f071e1b7495b807513c214044b4839f258d01d601992b7071e1b7c021892f133e24444dc895e8067006449d89b10ec65d9c01e804311ee487431a803280e726a401fc019008601e401f895300e606b435091ff139e23dc16d921d12fe18d488589e92f6624c2039c019007e254c8ff88f7243a18d4190882a807f00643b7803f00e62564350893d0032256403a803d0082010c03b88cb12120b6c1bb893722160e7c1ad88eb065a4d32281c1c9227501ce03b801900360874021892f2596))) (q (q (ReplayFast.packedGroup 6 0x473a93cc15d01ea24a293ac25b24e3180c37186c28e9f1d4c3a7403f84ae00fa8a1c257073a450a515d36323fd078e0278a2a80bb1a543f487db100e07940f1805d24c949ae2129432a4d307340fb4ec1828e052c0a68ec0a4cf0094066525d806e551a009c7d510b6004a92dc0eb009e0584494525583960acc02984290c3a2b74b928a472b45493e0af8576a49b02ec1ad81ac992706646494f3581023cd232ac54b0c8e195291cc54d300616cc8a0522f8e025f8a90bc1d30441395e53f812b154d048e091890b032e067472b4319a5620c642024d95a42e365455752178b6216cc55252118ede1dac3b68b9ea3bb174c7c551db96660c2459f4e23860e388a87cc5d31de13c16074808697eb16dc5fa4ecf9f4a415c2e990529ce71874a474e5988761bf42564c5d8b8a3172711c305170132560298243010d2cee64a8ece95ab2cec56a876f2fbd386e0ff948f06e61e82707d1410a1137960e781fc9b73095c8da4d958b722a9a6c5c4d709a2021a656ccad0b6216cc5ac4cad96c216e45ad4c958ef21504548879908064b4a5fac5bd2ee52dfe7118b7f04e609e470d4b7f992a383a562d43721912b0e11d8149041308241b34ac184f22ae630681c2956301fc042830095533dd47c587091f29286650c8e7304ea3792548c77915212a7e2e885cf21852a46baa8798950353cc0ff82e905890d3e3b7834e863300b4017831894df3c140ce8e58929f02140408576928f183420a93e092572df41828b3e8e6b2d0c1828b7e854f0af424686c283870a9c0e18ab08b07251c4a789f4854f160c55c82a7152224ac6af45f38df253f22c1c5f3156213bc2d8911f23c2160c34d97ec8be70a9c548892b0be6333c54f45f38c6a239487385f28b830e6c43a42a78b822ae4153835f15850a9e2e08ab90be60a9c47b45f3acbe2a02153c5c1157216dc1bc82a7125648743d490f90c6a1a5c3488ab1153e2a041d2914502ca362a2e0c5c114de0e6c43a8a808b8317041bc82a70be62b141b68bf5074917ce2e08763037e5d5c9fe8ab08b832b0c47186ed248e2aa428485bd15624b3c56045558b6e059c2f942a7950215541538a9110ea0e6c537836d07620ecc84b9801030e2b0c886833d05fa168e18881f8854f070c55882a71572168c9ab8a6f15020c143b7965f1b2a47e439a88f68b4716dc84b859121310a9e0e18ab1150224ac15390e1213223dc64e85c1243a2aa431a812b153e3d2c79785a2854f24ac2d691dd0b7e36e44728aa9054e439c560d1f115811556540876f195a2ae42aa97f9156115566568ab915022b142db90990aaa171c55445558aaa04ac849893d1e9532b65408ac50d422a440e18ab12cc6476a0e1c899150107060e181c1195a1dc42b885f10e5132b60e181c1195a1dc427294d8a41f139c27289310f421c741db520386da5d628f9c23725411cd639a921d09da5a6431a8aa91562519454f51dd8b7a16dc2df8ab115722aa4a528635153d476e7908aa8a3b307e41b4967ea3a70d6c3b48786a37f5b1447d51b381064c828d7ce091f72114c7e051ad8492093c1a1519989b20bc4064896d0e49462e535839d168545fe37886ed271545e621483c387860f8261dc0ff187545ce19f8311043945b607e9560a2d700d406d86368d97050420685192591113e36588bb089e22f28b0c0dd2b6525961ca94490ea60c5c6d1438187360e02261c0e10f0e1e0c4b284c2a2bf1a6c34c97daa2af180c3ac8756a2a716c488f87b90f7647849df513f8dc65902618c239186144f60ad95b6a277060c8925131876244b6122833e859309941d182c8a24f5fcc47b511f91fa23bc2d893bca2330534ac446eb847a1baa879c095017d43be21684e89d1f458c12f830f273e1b8c0fa8e8ea1b70b4cb5c5091817a4ea49935055837606dc3b8504d8cee1c7a7ecc67726dd3b8618b8aba9db716fc09591991cc93b4607783009c6b0424b564c5d8eb215a43bc87990f3a19f433f83751c6a015462e8a369c6b1de42b491a698bb317471a4ecd8cee5642737c3570f4120ae36d85c509aa47a496286791056526c58f4e658b7e455271ec797077138661b6971a9c1b036c11592752575377eaad8329100e376e3f486949baf08ac1a58dc3864a511200cc019249d36fe00c9300945700645154c4f8032313a459c019116528b600c8a2c8ee300643b842d180320b426dcc01922791ca600c87289b6f0064ba14da380324d826d0c01922bd0f0600c83c09b230064b634d8b80325f526b4c0192e25359e00c96ee880300642004d6580325a5a6b1c0192d61358600c96e88b3700642cd4d5f8032599a6abc019252d350e00c96769a4700649454d1580325962130c01904c1342600c962499e700649354cdf8032497266ec0192b4121ee00c887a999f0064a714ccd8032540265dc01929b5028600c80a0995b0064a6b4c9d8032530a64dc0192991321e00c91da99070064a594c7b80324e5263cc01926b1319e00c92a898cb006496b4c5d80324b72621c019255d308e00c924c983b00649344bd5803246fa5e0c0191d992efe00c8e6e972b00647324b878032436a5a3c0191da12c7e00c9266957f00648ee4abb803247ca523c01923b1290e00c91d28d0f00643434a37803245ca018c0190061021e00c808694631bd44c84a1d806a09dc1704a1984ee) (ReplayFast.packedGroup 6 0x3c567b38f15034a3f1a783cf071ed63c640d28fca9e0f3c1c0cb819b1ebd552eaa58c1aab6f05fc7eb55b386da0ee2ad7d59121aa569e0d0819f1c9d568e0f5862aab430364054559f837e15d2ac8cf191f9606a473646158c2a1a12153c2a711cd55ee06d80dd207155e682f870920a54e56119822d1fa9378e9ca8de2aaeb050c0a48ede9e0f3c1c0cf8f92aadf10ac23f48a191423eb2ab5cd090689559e2d48574a7174e2c7e654959c06432c9504da5800a4a84a4a84091b49556e0b08576aaa7034c06c8dec87830c441e085a2aaa3485c0ca5549824e12b29f1d3e31f81551e1d4879aaa8b3e9478c834b1f3554f60e8821caa6b04ec0a28f36a46b10ecb1e4c8ba46a322a9cac0df27295486a6b83b2aa371b9414a5519827a052479b55179ec23cc43848f56aa2b1c2484d55118d4e5e1aa85c34b20953d061b6833e9d273dfc74981a31e8154061ce851ca9f71e6c0848332a7cb3a8c7c581a31ead25c64b88f90a75345c45548197275225bc3848f609c67387471987091c513bc67788ed886a7127c1a94ef19df61c247784e5583323a72723d0c7207e1c2486b492d925a39540cc81971c8d3f5e7eb93e4a80b10ac2744fd79fae396c0ce8f069faf06640cb8e4e88a303a4228496fa80a3dd2485d35b218d048e7eb812312de242aa78c675010d45c68b88f9ca9c73e3c0cb8f5a9baf03f46eb54db888a10ec2d554d9812602fa01ec6af0079485e2c885aaa2273d540c59006888311040514343a2ce485c1a14f4f80923d3a7aac6a90d7211f22d1c3410b460cf2780c7530ea23c0268bcd090681343e862819f1ea92e7e3028d171a0a343c6638d012226146c1a58b9e9c9301247244fe3810a3f8a813c07f00f615ea7f1c0810af53f5e0918f029ab335647f18fd7046a409aa6bc16106ed50d60429434a9ab1b8ca7553a7aa2a4e9aa66c43b2cf9467e0a4919e852f1aa435d8296a9930a1c14686c2a98f1aa435d8294a6731ab499c54c38d4e5f2a60bc6570c9a305aa57c1cd03f951de3639477295d52fead2801702ed526e55d84ac96e31c0ca56865716e12a5e1cd8a969cf3013402580471cf145f601394be9be300dc01d80351be13f6eade941529353df612092169c9301347244def832e3df26accfe31fb52c8e38186050d0a2c8a6a6c037007200d46f7402980525b2a690c005051e31c46a68d5915823482210c42122f9530621d84aca97f00ac0bb54b3a84a12ba3adc6af0eb53c0608a8a429c7f012471f4e559caa06747804e3b834238eaa4ac03b01c25252791c0491e45529e0cb819f1f054e8606f93a09fc708e4118823712ee3f8aa52c047011600d46d889030fb20b4c0534fdb92ee3f6aa50c09f0061526e3048756880b00a42024977844e25dc7fe4fdb846608ec7ed549588224a82a41c273038551ce0b68030920738144814f23809a012c7914e3f8096011c71f5443a88620d2a32c053047e021aa2bc4a3206950ee886874926ed3cae7958f72a86f3a047ba81a31e613cae0d18f2aa8233e74740819d1e6150167ce81971e612b1674e8fb5033a3d2a54fca9f1589500e357826304b64da29fec0dd01a23a8a9f7c23b26bd32267608c8898a3314400a53cb85165c2a865c0e1279542c6714929b1d453c16ab180a701163a7a733c04f1e09397600b80be9ca31f8c702c7e1018d323e6478e509c07380c865840f2161380e20c840b21791e7e0e4836f0f3d37a655d914a9bc7378c72e80d11c0537766f48e0501ba035c6ee4e059c0a03447334de981b203840698de88027103c00953e59ed639b40d18f18a7c73a8c0ce8f56a7c3013c0728086a797034c7514c518c9a31429b5c42526d5378e06c80d31bc506f60dc81bd010d4f2690887bca6d703c49b547898f1213a2956c04f093e128c95653c7869656229dfc0c901f14ef609f8ebaa7671bfcb7f53ad9e6e3ddc0d18e88a7533e2c7e081971ead4c661dc815f26313c4e0a18f12a167102c85953a3a42e459c1a24e49808e392255cc27515714e5606a80db1bb94e3e01280bea71b03f4096538b9ec206747564eb98342067475c537f833a37f2789c14702763c4a75bc13d02963ada9b5c0172af101860268060a6c703ac94b5361857e52029afc41b2aa14d6e07884e892131f9448453598a7204da9a6c9bd02614cde37193338eb244d2990c51913fd4c760af95b6a63306ec043513186d244c2985c4112b994c263d285c8a00f1aa435c8480a0030a247854ffda0023ff411c822b200d3ff68008ffd045e409a800c22d047608dc8005305a01208ac8145301839646727d1cfa3045a3e62976c32507414b76a1180bea5af1b0c2cb93b2a59f14d4a024c2d829230b2963c15505a14aee11d970ea56f08ccae552b58bc611bc8d952b1851259327b4c2b11dfb08fc10e4ee18eda3b6a73ec317087139c6b1c864f16d927861d1932913c253bc7704e519dfe3d8c0ce8e52991f323c0cc81971c89324e6488c93032e066c7264c919ca2324c6484e519ca23bf40d48f689433286473e8de304f239c2957d0c71c5e114c85452ad87963422508c233046e3f7200dc01b0e0f1c1c50852a99c723af40d18ebaa52f1094274528d8cfa19fc043528b86da0eca523c04f27ea024452383cb0061483e07788aa972b483c27284e7172a24c417e83b6a50715a494f527b948e)) (q (ReplayFast.packedGroup 6 0x4a5c1f2c02f00fa07ea1eac30526250f061b6910d0f3e0f02160c3e5073e4a9a138c0b90f4a11e4bff8ccd04e20f5448f82c112620eba1f2cb45073a29b218cc3e507c60214ac240958b2e1e94a71809303a21be4b49831901725f9c04a43198df25a4c0bf943d28ca12b4611807f063250ec514431994521c9c1dc866d0f1a1e4c18c546581ca4fd4b358126a87b03bca6494d8a84f08eca135417849a28dc91a8300a7b3433c7ae851921714b7e38d82f92c81464e26984d923251e7e88697410e921e7a946d5a92b5d3eae62b8fab2335498e1d7922d832a0414a1e41d183a21724b2a48cd85f21b7c4668295059609740fd5179899e132449851398e0249d2899c0a10f4107460e88982a15b2a541cf8b489ce35e44607d28d1f8607b40f98ccd010e0f5c1fa84308b3b49a4163426d881e42b20e8c26d0b3a0744899818f032213f405c8c0f02b204841b484c9010d303e89984fd032202cc27d803108e602e40c7843f2de21e941dc83b32bda2ac479a92df0241121ea2a848683a3167413687a5181e03dc0e8824b2caa12542649193032a542405e94230b2a098c90741d183a2595266fc7470eaa45e48e297b3132a3cd20e8c1d1032a303c07b82cf02d6167421f84b510f609b42d68495091e1324931802f25be337c1d9913901020f84bd98485238e3cd435782af03aa121c32097031ce144e607b82cf096a0284a328c650c8248b489c4cdf887e1e943708cdf0d8604841318f34a5bf0c4408f833f048a021a931c59d181e10fc43d87a50b2a11ac1d995ed074948b68bf926311f622ec9165139a8ce517a738d21125be23e445393d928be06b405d86a11ce2325c5f741d1981e167413687a52a121654b2a8473017a542425a8495091e508c13181cd03a2589c31386410b5a02f489c9262a7b31b1ca344c0f8b3a133c2648c0f032a05ac9ec83b8981f59542ce826d2a1221ec3d284950b2a508c13188de8b3b1114a0b859d092e063cad48fd68b2b11142cd8ccd0b2a303aa1ec195287a0a3a9f7c14d27dd579e07894d8aa934d6c0ca5417a82e125cb2a541784da46cc0b5813310154b7e90887b8a4c745fc3dd426d90f609b28c2c2650746498a5a3d211273524863b1855b25bd2386212841f079509b64908982812b587c37c86dd08fa555c04a826d0d7e09c44709185143e199ca0b87392bcd2486266892083cf079c19f49219242260a573c6d72bed0256361809515cd2486490819101e21e9422286f90b3e13f45a390f30e3655241dc4b478df2111436f8b46abf7134c26c893118be1e82490c983124205acb5b954989a6136461193d982b2464c1b48120a27323f43e288f7243a1ea489c93d881f302dc07c49218f4a1114b358920a11f0f7c62b807f2a91422e847908b0ba63ec2a44d4892a1e1c8a96ccabd154e070c53f8509218b13b43b685ff06124b6285fc3712bf53f0eb81833e9f7f3efc86285cf0ba242fa7dfcfc31f8e17347df565d8ee21e62b2cc4e309ba021ab2bc1cd048a4da24a3c235128d431686285d3219959567e490cf0b9e4352910c7a52441590607890f2a3f71b7c8fd563f8d5a1ad4392531ba6365e02b02c6f9099a581441f56378ec646eab1acbc50d422e32709ce131bcd524e35886a929261c7a7c7cf5b2e023e3a96ec0f125b958a67a98f610c5e3ca285dd0bb21b218bc81054a1a2fa00a408594a09e8b10bc21587229d2f3d140ce8e96ac4b393c14e8f28a13b102c208909cac3b1be4259561b885e10ac393556f884e55ba6d6c005082a10246d64a2194420f444ef5619858e0e92b07c59112bd582e2d388b2ac0b585c25654c1809e01542555467a172519c80f42f18df25302175c2eb05e2021a22fc45f0e4957fe90d9240abf70dbc04355f986120c1c59b4bdf978a2a345ef89b9168557de36781c2a9a7534c68c475d88760ae43ae4451809e1142af9c3fd006157c615b82af0c8957be36491d4abdb0aac15b86c2ab4f069c7314f2b9d3a3d2c0d18f869cff3cac73f55918d561af4240546b8806396271dcabb2dc5324688285aa94df324c6488a6f033e38ea685ccfd032e3392678ccf11a154f2eac895a7300d397e86a946b1f91161e37685868fbf102c3ef4e439c86397a6b0c5a51ac132260a18c889927059464952b7828a4ada9d3c719279544ee89d9104a3331bec8cc50db8d9a436a16ec22b05b94cc69d39330a71b04ec9c64eb782863adaaf1c4252be110f621e97c083e319fc0f84879888621e21c7c42b071d337e3718cde922b08bc48a491981b224623efc0dd0fbd30c60718c309acf07246b34d618f4a358268ac6c11a29364e86a8fc903363e42678cd93033633c2af0cf9b1e52067473d5515aa2a4232aeed555095140de06f80e1206d3d3e0268f4e8d671acc35e84b2abb3133c04355cd8eb219fc3cd5455849207526acc7392ea525de4bb8d58a82f51540e894169c270a7470955cb88765afc254542ba19250ac82055c388321982aa5d0c51c5a114c8534c17982e552a160c3cd000a0b0415e8464a3a347248e8870cab7f181c30286b90d626082162c6a70d5e0b12adeca9b05a62bf2a71c1710b913b8e1c483a49dbb091478a4ec99dc63b741918ec883e307c489f4de1806e3782a34c6ed24223d9ea34870e8d8f1b1c36681c29e2b168c0ff4f039e2a538c0cd819f1e05) (ReplayFast.packedGroup 6 0x3447364deb800a0f348034de784d6028a64ecc9d0b3d372612381f69acb270c0148d1699bf3e047a181a31d29127624e8cde9a8747747b54d0f9c12174c714459d8e0249a430b893f0b392a7e11b881e893b2a7c24e4cdf953e3f12561cac31f19303e1248f148cf7036c11b89c08cf319ec33c8086839b0734597408f811a023c6f649f593ea3e4a5a3c48d0e361c54b0b49f593ea4102561d03b20f6415c71589951de527d67188ef92102265482e49c184ee45dc49a499593a64f1449a459da9e6167245fce991f06068c7a348b38952591c255484788523252420c141028e053475947cf81b603546f34735a0fe603c81f47118282051c75a46cb856a0e922cdc8471f050f961f285948b2f0bbcb194595a94e3bfa2a9c0f70e3a43ba2a7c7930f1a1d5a252c6af0d6e1c8a24ecfcb0b9a3f0208cc147023111fe0d28f0e88f31c5496f43e5832e3d1a0e8c0ef299243ca04aceb91c6d01fe04a807f17ea17246e44095916601fe03f809510f62fd204ac07f012a074490c818f032256a4aab8a6e83a301fc04a81d120fa3f1c866814b08fe0f94226847902fe38b406c81b50ffa4a14af480af1d4e09dc81e8211212911fe8668fc702960c6c187935308fe05fcad48e2d1eb628a406c877f06da06d419f90590ffe520441c901d069655ca23fc30f221a28a21f2d0cd1f8e052c23c817f2b5238b47ad80d9036a1ff43ff928525221b2c85b854f08fe3f1c71680d92b523d6c83e83e51cae4a3413b963320790f9671687a704de097c05380af01163a9cb198493094a563c24e828f2a961b8c1f2454fab5238b47e3907d251a42541d19633092640f47d58d0f04ee558c85344fd84be605223cc47908ff0e8c84a4479832a555c79795ae87ff0bbc1e743839c0e4dfc6f5429f9d323d1c0ce8fb284e31e9c1d182e326520ebc1479339298649d419c416baaae4f2a040d71117e901fe03f818f012a56a4781407f82d60744514836d137a01fc04a808082d705ac03f816503a20b041388833195a36541838257070646f445f427183a205ac160809520f9097628a840d0ac905ae03f809503a205ac514836d137a0206040969e82d701fc5fa809503a205ac05e9349032a56a44e0416ba0fa43341ff80812d3e3bd408585071eb6429c28c95b9216d0206082980d251901fe04a968103a209c40b5807f14520db422285990eaa51bc886833f283611142cc8755067e09242cd817f023e07b40e680810dce11fc21695d8810311143e797ff0dfa0e945bd855280ff0744138816b012a097451482c12d02166c23c807f0dc25ffc27e817f01020a7a27ec1d1012a09c40b5825d0b3611e41608a2900fe1b84bff81952e4256a426781271c850206af195572bf901fe2cd84450b325a0403f829f09fa1d1c3aa8445024205fc041808102b21214a378cdf23120ed44ca83a480ff287c1f0807f0992564a23cc16508f10976160907c82d702540e88a2904ba0db40b58d671a8511e62df8bd316b60dfc5fd43ff97a60e6c5ad425d812a11142cc873f03a228a42cd825d07fe07ac607913f115a5b421ffc25d088a166427e87470e7e1e941ff961110821e641b98375032a02dc3888a372bba12aa1ffc0bd2f66561c0ca43c186da5a14ad9427183a2025413884450b3213f437c87a5145257eca7e89f510824fd40ca4271a44209742cd416fabf21cd204ac5c91586025443d85ad03a205942cb816b02de35947978e8d063628a41b683ff168e09c40ca8479023e153a138c70102de05ac0bf8271221a0f041888594968f3cbc6fc43ff9e5e074443d8d651d1a28a41b685ad012a05bc2cb8df907fe065408f8b4706da165c3d282ed1d2e125c15c8e710dcd3a5e17682e918ca1c041b685970f4a3a5cb1e8e71084610743738fc328061b0a74bc36d22652d1e43d8f2f1d1a56cc51443ff86da05fcaf393f51a2e58f41ff9367168d37e61d28df9075d3a3616090791f523ce48328e8d02960e9424b84a304220afc81b907520e240ac80681b5082e14641158e49800620026fccfb12c663a5a6b2c87b1e5e27041718d65245a5d326b2c59702de074443d8f2f13821c040b5825b231a02dc3628a290b5a5d344988b470ce61ddc1fc931693830e947d88e972aae58cc931467f8f421e743ac948c812b074404a89c1031d02560b58d6510f607447978a29211e57ec1608e8d012a419410881950cfe0ee26b2c1d11aca28a26f1c6a11749359637c95fb2d25303e37195a29587560427e81d1145221040c749c19452560427e88418e8e58449bb867f86ea04822c3c42d26b5154e18083ae8a9f0ebc167855306f6153c9538be717a62e045f586cf0eda04acb0491d11e6637e406c8ac28aa7359437080a1090511e60e894e3032a423c514836d023e0e9423c821122660bb4a0b87a088f30744a7185ad02ca423c23c854f9082161c5f5447983a2538c3d281952b52423c1d287010b5a0594514836d023e05bc082854f08fe50fc9df8c0f288e4a9c91a8bd317022fac06084788a9f16b40b28497091e133c2648de31c92021c113867f254e2f4c4e08b8117d613b43b686ed2c123b6c2a9854f25414a9e1ce92d88cff19fc6b2508fa11e4a2c514508f94520e9417795b2906311ac418479f8256545a23cc6ed02564554b0381ae87cb315c23c84ad211e0f940934479aa1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33ea636c27304ee31b267fc6090c0e16ac666818c99ab332c3a2873d0f361aa435d8cd519f70a5466bcbb5052533560568ccb0e8a1cf43cd8cd506da54b266ac6a90d760a449fa9330999738f40564947800a00ec6978cbd128e372a65ad53f052532c6002803b12f2050c9504c7f828605246584bed808e24260028d1b1b7634d46608cfb1ae208cc484958c85271aec3548293000a0f343018bec98e300149408d34949f02b42b485e12b7d02b60568c60808f011c9608d3e93fb55b40cb901919aa174c66b40ad93fa056466580ac939333fc6a98d4f038502b64fe80ad0e8a180c302873d0f32272412792d3232601440278c8a94430db416040ad93fa54fc0ac8c71000a0f3430186050c12181c52781052db20c6ca7b8cb51eaa548c0bf8a21006202246da8d2f18fe35fc6a28453015932d64fe8181149d318e14b80050c06514a527c005079a1ae43548a4f090227f4a9f8c712a260a5c6318d1119fe31ac683845304f22a72631ca4f13fa54fc14b86bb0ea60e54a898db318e2001401d897906da42141608d3d198e349402582292541293e4fe818b1b9927f652789fd1a352ae6002860318ea349455c8d8293fb180c3a2873d0f3218144fe89c925a61c0c6398979196a060c6c7800500761aec3548609052a0d646ad8d8706ea42146a48d1f07d6012ca93868b19920b7ca94829b053a09dcbca8c62996b063c4fe818d196a31cc8974cb588e203c435d836d2a5a1aa414893f5017e00949798c8a97ef25e468180db18d527f64fe83a719692ed600283cd0d521824123936893fb33bc6868db30e8a1cf43cc9513049e54145da9377210a28dca968c3913fa2fda677c9791a22038c6814ccb86da5b624fdc0050c06275c1e889fa98e31d1439e879d18e21d1430186a90c0a1cf43cc89c918e64b149694cc99b4e0012638c7450e7a1e7465b8c71030217f2638cd13196e172c1b6953f1b6618143049019019e0504a7b94471aa2340463883a71992065c6774cc9999208a46654d51800a00ec3e592a1250a344467395d518d5344e65b818b0bf9340667f82291a0133ae69a82291a9131c6002803b036a4a843fe8d1f250a31c46a8861119d5331e683814b1af92fde6c7800500764a845fb49fd800a347c4fe4141aa1a050264cccc729da344a023c04d008e32626d9c0050822104c6d94d8faab2559265ac0051b1e141c65a4cb7800a0f3465b4a4d84922932a32c249067d514e67f8d0718d62b0468c4cc7829a052c68241419a2605046635447809601246654d2b9a8208a46954d1f846208ac68f543f80e201ac274457dac3615f2a1ec57500fd40de81b8a88a86b106cb214bed9fd22fb40e154178d621aa4a0b87209b7f01c403785888147028c6df54179e121c9213ace271fe209d481853c5893e1be424b96170e494ef684685d3212547be38991eea6ff04fc0a48f1888bf1b7422f86c2a6f71b6c597531785fe1adc3578b1f0cf21c7c21297c8a60b59648504e079c0e4c12978cebb033a38e2970c0f306014b7ea61828f2672470c0fd52d98df21b0c2458724a1af1e0486b4d439a863e3295ed0152a163d2a953c083010a0dda6d3c4090826369a951c02f07b942ce20c841721654a36a1a94d690b3530c99c84ac8a871de42a08eaf0a8601545488858a1870b442a147878ec6525c3c350a5a14a430a030c22f00c149cea9a93bca4d308cc11d8ffa9ddb00dc01d8eeca4c75e046558b78a46b554c6fc8e08a45b107c24e50a58e12434a151c6f505453c4678890309a1f343c71550a38ef258442a250a18d5e4a8a84fc6f911ea1c927efc5f72caa28a27e7c40d0826427a7d0c23b046a3f7a789c5431d5e1d5463d4ef58eaa151275bc231046e08ac7e74e379d6e38da329c03118ce194a757c7390e7e150a65ccef519724332297c52f25792d0e5a18b669c6f3c4c71b81411d5d3b0676090a3218210548504ec1882e4292644cc891d823e828eed62d29654636215959694cb299453a86a114c53e867d08ec3828a052476150a5882210648525133a2665aca851c4130836428a83ec417098249cc83e51898ade15b4043513f94da16c453551338ce653c2853c01516721a845a2509586720e52847c24903ed2c963268657164941f620b8564a0f354bc0d65075883e3cea5a1cb430d422cda479c76311e5413636d904ca0e32c7c1d850658eb219f497048af809e0154b0e4355841a1bc430083050eda419446788af105a146c1aa4fc78eda3f1a3bac77512f9419637a830526ba4dea82bd6270f411d3e37f874ea07b1bfcb824fc78ede3f1a140c6cd05a60954140503795461a8453c502b8cae51da1fcc6fd07f219ccb824219843219d4b59500797aa56ca0a9c15328a53f1e3b18ba29f632efc3cc4fab8ec65d9a7d4cc030d422e2a334c1f50cd13e0e37e96b29b931d243ce42db8cee0b6c6e487a09f035dbc3de4517a0f63cf428b90809e87191c5154f0396f61a2451b842d09553b6e3bb8759290d11f6753847c9d731dd418488d09d6b1bec1739690928f050c4a34903808e240a759c6b10d1612ca753c6ad0d6a1c7a74cc1c906823a5e3a4879a9d2b1cfc3a3879a8f6f1edc5594c51802a3144a954e8daa2a40c21f2c3e51f6539c623f8f629caf022ca484e379d6e3c4c7614e2d806e4bc44e94e07845a08dc8014df9aaa6) (q (ReplayFast.packedGroup 6 0x141e68d51098e06d469387fd04524a146378ce90c223502306cc991b66172c2fd980924762464a238d50815b318c00283cd0c063314663860d13c602b200cccb7189e06043c485a90b96005c3018961147200646358d0719ce2c8c681867b1a09006664c86bb0d520a546778db3036a1ff494280190e465dd47fe8d51009631bc69c893519d11c8e64c86a90d621c8c35d829519de36cc00b8005079a180c304873d203207f44bb94d312d635445bc8a150736245a51cc9610c0654fc690951f0d521ac43918cef0b962dbca10896b9b66005c301814129a635443d18a3892c3005c35886030d5218143928684921b1c7c93147898b52062c0c1878892132ed41a047898b96180c30286090f124f6c4b093f5121a0ecc464953b121124362e593f50c0618249ed8d8f1b664214a9d80050076346c675890c92c3180c30493db01de36cc00b86b10c0a02c4b4982e314861a144408caf1b1e499ca9d8d1b1287001401d890d92f24a823c4c5fb189e005c35886bb0c061aa430287250f120ed4342890d27ea4214b0c490d800a0f3435d86a9016202dc1488f01048e0a0c2188539297521c660b8c18898f21c468081b5100221842638d2a90e3001401d8067254221c42638d108f13005c35886030d521814392868516de54940d64017921a005c3c48179128601440278b768f13250c00283cd12c21aa4486806b00e22b2400b85f112d61e2402a8051194e21749f68d7f19b632f43f2916d1ad525ae00b890d1286013c0288c6092c32b2452d8942921b005c5648943030e1aec3a9860302fa06241ca806912d60d044d79569195625842bc890c92d7005c0c4896b159228fc1d686a9128601bc35d86030c120a540fc8cd492d72b2435d8753002e05f41ca8c5b128601a40c48deb030e00141e68c75068248acab48cab12d624341ce8cc498c305ec5bbccf719b6068c64f4b7399a627ea4a1cb73195a005c630815f190203d421580870be21aa400283cd0e8a1cf41c7879b247e090c1248789030a05ec6bf8d551ad635146978cbd19ee09cc4a14b73802e32043a2873d18c2057c1c78cad002e061c30487530682180c0c4956903fa32ac6278c6102be152c64085ef096a1d14302873d0f3648fc6c382c10b6e383c5b988b116ed31866308cad802e320407a8cad085624c2656c01702ba320407a8929225d2fb65f68d809903373400b8ac90e8a1cf462d86a50f3631d61d6801698b7005c0c48c5b0e8a1cf43cd842f031237ac2f685ab2f9e493a62dc6bb0d520a543cb8bb519a92b265648dcc906732b46ca839910652fb600286031ba232045608d309593005c0c38cb68c1b0014692860d1b05246648c823b045e34ea48ccd6f045a351a056c0051b0631d46768415123100660028d7b18ea1844676401795921d1439e80170f3631cc00c80ad14b7013c998401995921d1439e80170f3602b42178a5b17da00646e64bed8ea60d0419f815b18b5006656487450e7a005c3cd8c7314b61aa40568005079a1ae45f694e509020064a2e81550166060c7804bed959254c467d87450e7a005c3cd8c73015a1814304860719fe15bc0ad85ab303e33345f64cff95921d1439e80170f3602b42178b1f14b533ee56487450e7a005c3cd80ad085e296c2b98b1e994f00143fc8513139e36a200bc0171b9930e62f58c90802f005c05687972a7e062c4a3c29719a9005e1b686a9015a2b241258161000a0f3435c8017128e53947aa842b03c6293e14183a71589251e00b8ac91ac6005c5649531015a092c3cb81610efe0a5c07782d1187233ec21581e30506346c0678a4f28661c0c4a34a4f8bce4f2a00bcac9049602b40b08005079a1ae435d87530d52329ca728cff149e10ac23895a5002e0e9c88785a72f51293e0568ac90496058400283cd0d721aa4a7282d10f2e1ac438f8301074e4984527960b231248ba67fcac9194e54c405e829699ab00143018d871bb232145608d34994f34340568ac904960584653842b01ee17acaad8e5d19a9329e6868ac92a621aa405687970d621c7c84283a724ee344c6318ca719aa1fe467f4ca792f202b43cb8005079a366c01d86050c0e172c2b4981f18723694658813d266a329a689c6b10d764fd4166920e9a1b2b2405687970d621d9c67d842b0bd650ca67dc0ad15920b8ca9882972aae4cc2638cd8719820ca469a4ac987720db4056879718e254b45644ccb9a3632c46604c7187721aec3548ccb18e211c414a80ad0f2e335a638cccb000a0f343a98c7119f6444c1a04cfb98e2332c6f580ad0f2e33ec05e8bb499f700141e6875322260d12638c3b9199600141e691132a5a02b43cb8b6f1a1a332c6f586030b5202cc05c818319f60dcc8c48c71147533ee3fc93351e012b2635d86a9052200141e686031afe35546e58d2f1592520a50ac7530c060cfc69090191572285438494d299ab16ac67f960f0319332e05687450d621aa439e8cfb19961c843cd953f1a263354215935b0525344e67d87450e7a332c3cd80ad000a00ec30286070b9615a4c0f8dad18724214a9c8d1b12f24a8409e95a919c533ee35480ad0d6233542158ccb0e4233ecaa48cfb015a1d1439e8ccb0f3605843548cd50d721aec2b485e7031e0654af382911d66091c0f14cfb999602b43a2873d0f36335421586a90d621c8435d85eb26b6) (ReplayFast.packedGroup 6 0x24260029194919300148c146c3800a1b0a3abc0050ead22061b4836b1aad21c61b4836b1b150d3e417820d0c8e39bc1a746b98d7206b23dfc0050df21abc36087be903b1abc35b871e8f7f4f1425647b7956e2d9c888910a8f471114b7147899d0639dc1a58e448ea70e6c51e4751989a23ea3a2c635103a3eaa39ec22b04623f4a056c6df04be02b2354c7b9275e4a1c3544723ace60be412f909507711aee92093c90dea2c5a35ccbab0d422f8a358c5bd096116562de95ee88ff439c95c43e587ca11fc2ca8e708d531db4588468b8ec61e122cdc59b0d16569c7b1468b83360684729459b8b363eca33dc7411b91183e3db84aa8c1b327490f4609a98238ea303c1c117291816b6f898a8c070d5c939447f833611fa2aec0a51bf1011e2b680468a7f16d48f544f38bd632ca263c14d1d85086637f8218839b0a140e644b1a436223491242978c325252149c40b0ab9087e7578b3a828300d4706411d806e4c2a067d4af150102b63d38964815747640fe40a38b5212c201fc6d7007d011e7578a90803308cc61d401781b62702002cdcd000a006400b806d00e215fc002932d002e36fc02a805300a218146e28ce320224c846d74019800a015402880170e8a1d442d4801909e61efc5b940198b52005c0028dbf00aa014403886030bc2178ca49932d003227ec6cf8a330f46290200cd32d002e36fc02a80510c0618145018a3b148a325c6cf4005808e02ac0c380050032005c0568cb318e6005c06780a30496464a067c01702824c6a056c0ab03160a5a051d52502820052002c0ab030e02b405580470032005c002803b079a1d143a886bb0ea6180c35486090c0e1cf45fb8181052a183c14b8cb30146033ca9f936903fa2b7464c8227063604742d58031183a113404484931b5a14fc69f87cb2b52087c6d892850ffe02a45cf81b50b9e31f2067c6bb0d520a5400b8603052634845f68ab918da070c0678a28852f1d4c39e8751008e1d1405581810c1e00646f585aa843f001401d8dd11ada4d7c6e040cf800a55c42e78d2c815b062c055c21f015602b406783ad098d087e35d86a9015a0a54067821f0d621aa43908788815b0624055c0ad008e02ac14b84c7052e001401d8d1b198237646428979028610544a395311af20c6c137940d24da42146a444c7a456251a14bc0170d621ae4639926f1b3905066e98d1b0b9e3712056c7530e7a1d4402387450306183c00c80ad08e216aa056c019008e02ac0a080ad0d621aa438f4141815a180c30493db0f1102b600b8f6f18e654dc51440ab808e006435886a9015602b43908789043e531c0788471280a32da056c0170c061814263868481571ac43548725002e4c6c6e98dbb0ba2346a023c141015a011c0c38189075a48ac14b8c7319a9011e0a080ad10e2011c0c5818118e6251ca9889bd0c19011e4388141245630bc0568c73003219ec639922b195630bc2478dad008e005c358818308e2220424b8b790ece3c2c01280ab0b5502b60a080ad0756365a056c141003200141e688710e461a2c0c58181222602b4a988d79023e26f45ea85ab183a005c00283cd0b8e128c2ba8430815b00141e680190282313c438868b222606040c58723002e02b46488574815b0a5c6318753067e23246c18fa1015923264fe82c08d171c8c9158c2f0d1522066c18d191ade34cc65f8cf912f231fc1198e2c90e305041d38d968f13376400b8005079a1d4c30186051fd20d146388b748e47005c7b7951314511a2e00b86b10d52243233dd56919a9184607b842b19e516260b081e2828305040c385890771183624b8c1c8b1305040c580a31969131e7848c5e85271aec3548291000a0f3430189c8828332dc00b86b10d5205041498f452b2d108e0a28e2c85271aec3548189052a005c30186050d0a0a4c10fc7530c06182448481fc82830ee40678cb70032005c0a08bb5298e02c40c1981b1e01050635486bb0522335435486b10e4205045b7842b2861050600b81ad0ea60d14301860528be31c4a568dd8819f006400b8cb7085e4d042c440ab991644ec09b40a3802e18143018685282e1ac43548c5f0e49006600c80ab019e31cc2f585ef0b961ae435d86050c12062c0c0814119320ecc46489191a36087c34584930146549a10fccc9008e250a0a0cc730281033e00c85ef002e02ac06794170771033e2f780170c061814342818b196a0ee2055c0190bd632da00cc0ab1bd61ac400c8017000a180c3548605019e3dbc38f8dd91b7632143d1845310e1033e05586b1003217b400b86bb0c061aa430294390d0a0a5466b83b88157062c00c86a90d62005c3a986030c1202ac9ed8f6f068a1c7c93180190d621aa405586030c124f6c3a98345002e3dbc38f8d8701de00141e68d770bda172c12583a702c20b4402385a9019e4e0c8428d12819f34d435886a90e3e005c4408cc1065232c45bc8d188157006435486b10bc217b42e58017000a0f3430186050c1250e43428d9b077216a40c180ab27ea53dc60a953b199502ae0588f0118b2550200cc1bf0b5236cc2e58017000a180c3028789196e060400c80cf0282087c6888c6b18c6339c68c84531af2023460b826f0155087e06789790c190506a9f8946819f005c6ce8423008e181430186b10d0a5a4c6bc821f0e0636cc2e59421019e05046a88d0112f2))) (q (ReplayFast.packedGroup 6 0x169405584ef07fe1e9c26a92ab0b5a17144368fc701821bd45f987bd2eee23e447b8c031546495c90e812b14621484885816507ce2d5c3df937481831c0c4ab8b1b12b62c1c34e86f10a1e2cb4a4e8b28815716a42d286bb0f4e135495585ad0b8a4eec7e38c27175a1edc276812b0f7223e447e92570fee14841f387bf1b7a4dd40b28181035e270c06083a712da4b12021c34f123a0d3c00285a50b52010c27780ab05de0b6426a92c525561c9c36d85ad0b8a191c436816f1f8e307421a830917750b6627784d5258a4aac39386db0b5a191c4368bcf086a2fc2055c4ef0156135495585ad0b8a21b47e3816f124a5ddc1ce86f514c105be40d9036815713bc26a92ab0b5a17144368fc715f25f7c5e740438d76010c3b18bf72735010e5f28bad0af22ada002c34f0b4a16a40028043078202acbe983a509aa3ad2055c16f01561bec17795ad17be5ff416c864722010b6654d81c30ea629aa055c6bb02de3b345ef843322de5ff45354043869e5e7c1a780ab000a16a42f186fb209a3ad417792230e4e1b14323866d078216b416c85c509de010c28e8b7d12564c4a16cc43505b21dbc3b58bb685b3249421a977703861bc4a8040ab800a0d3c1d280ab0c0e17ea055c5a50b52178c1d2874b2fa64a2c05582d92c1a19b496587770e7e0dcc393821d004e00ac8be8f0b0d4502ae27785ad0b8a484405583d50dea4f2447c88f723be4474876869f11a243d449540aba8ea02aa35dc6d70daa2a6a219cafd162a29644dc8ace800b0d3c2d484d5086632ec1ff80050b5a169437c8ecd0b8a1cdcb4986bb11f622a492987b10c8e1dd45c68afd105e30223bac77525d62e9c4178c448f63257464d4775962a296497589b90c8e2b3c1b68c9a8867583433687770e4e0e9c3ba43d595b62c0c1ea8acc815748548f088fd09de4904572939115a5001627785e30b5a0d3c3a585a90df23b342e287372d264a743d892110dea4f2447c88f723be43b491b84330d3e05944689449060602ac1ca86af214200148f483a70c8e0cfc9478b53060a2e4a3d8cadb15f62c0c98986f106060c144c88acd02ca0db4ad99449165e0cfa3bac3b507660bf417f83750ee23ec43a0881d221d1c8e27e81830e451cde1da83b305fe0dd43b891e90d5e2e543a087490f311a8e199818c8087010c5998737169918961d19219265253bc0b4816d2be639f21bfc16928e50d3e35185a50f6216a4605834f0d722f8c36a80bb0ede0c242bc8ab50eea5d341ab836d16ca0e6c1bf862522561a7441688f724fe45523bacbe3074a2c64945916f16c90d3e35185a50f6216a460588950bf60d3c0d686350ec65e4c4728c2521ce5d9c6178b18869f31ac05d8b65060a254c47d88f911ee494c94a921d22162ad412f938516320d3c6258775189e30923bad2570ede13b42df877524b2311a4a9c0bb09a2135c498867b0f420ee499496271632097c37a8c4f1cca30923d8c6a30b4a1ec49a888e521ce23b445d86c90dda4ae428485ad0bf612d4385864726a2239487394ff2dca468a3d8d35111ca439c95c980117325b9462c8ba88d4716a456a86a30f6202ec4d08bcc8f6313bcc0093b116f91a8e2de8c608087059c183839b0f62010c47286a32f551b468f3851c886b10d41e889530da216b425a92aa98d70db4a1d95b30f42047c0504c6382ca1652630c4b124364ee262ec93b0f39316e3bc8c6710d12b5656a84ef0e0a5edc0d64c4d8b7a5faa617d21926520e8c3a4875525ee0eca56ac5a9185e2b5462685bd09de197c05d8b0516aa1dbc18286f51f012b566268ad50b7a13bc90a84b1272202ea56ac6b115a9313e9418c5d09ae13442e28c4f043e24c45d5867b0729316694185c5189f135c268840312622062626d21926520f3c0b4816d0e821d243aa867b062a0ba417680310f320dd467a8a3708860f2a61dd057077130be3d385a918f24d4c187943b26ee4e241b695b30302047c3b0947f0f420e549d3864701421adc36089e3255616b48bf928f2eee196c5ff464d8de25dda0edc6470c9a076a60ec4ef22be5dda60acbcf0aa22f0a5fbc5ad2f3d2fce5cb97df17592c6e583977716352fb65178394918b5d944624bb5824e4f2a5d5c10b07d64bcc1724b9faf2a4f2a5cac3a7221d001600293c496f300148f7445f800a117a5bbc0052e512dd600292d88a5f00142974153800a054a0e8c00503a11676002859c8a9f00142a74b47800a2d1a418c005106111e6002847896e70014b024b6f800a590259dc00524412c8e00291fa962f0014a50475d800a1d72564c0052bd92ae600292dc854f00141534353800a0d4a548c00529f5278600289e09503001496b4a5b800a49ea521c00524a9290600290f2947f001471a493b800a24ea48fc005123d24de002893688cb0014232493f800a24fa51ec00517e528ee0029724929700144a54a39800a585a185c005061528ce0029232942b0014bee49f1800a27c24fec0051b4527ee00291e4813f001404f49e3800a58524e4c00524792706002966a931700149024979800a587a434c00510d10ae600282b8822700140894977800a563a4b5c0052b290cde0028336866700141994965800a577a4b0c00529bd251e002945092870014a2c4935800a512a48cc00523ad245e002942291cf00144734109800a0422486c005239d) (q (ReplayFast.packedGroup 6 0x2540f5802f017a1b9435a80b50b52136a05ac6b50dca0254a2491750f4e247ca77825f115a072c0f581cf005e02f422681b904de02d4993944d030205f4a0d8a1f07c25aec6ee8e790106101c5ca81310f42322451495e1271608bc7758d0e816b45d412f8b95075645d438a825f115a091405e86e50f4e4604264849509221a2405a83e1299902d612f88ad22ea091407b80871cf202f4226826f030211a46f893cb1e5e05545d58a290146157405787d90b6e434482e90e321b1028e7188e090b9e38aa04ad175199e02f437281b904be1e9c9fd8d1514b6028c05a8c3f05c605b448f8efd00620f642408485087a06040be8b95012a1cfc1bf409587b237c43728481089a097c13787a706f244d421680a1230221e424a8491027253545fa8f2f1e461dfc7208e43070602547d18e6b1f323eec7db80d1081246841a58f16812b036404a80af2abe4bb221ec75506ff124421e40b5a2ea06e41718c3f017a097c9fd8a5b0dca1e9c88189b307560e9c3a08191031a406409096ad010619ec05a8469230253aa05ac6e5289a0f6401880b5126e3c1a0dcc31702d226ca051cd152386097c4569175048a02f405185a9037254440c883d906fd217637e91e70d86437ca9e45b58b6a494235dc5e100091a0e38e85fc86df15a43bc868318ee1cfc99587a106de1c9c27284e712610dbe35d85690d061e84125877918ee1cfc9958375000a355c1b746bb8ad21a0c3d083ad22021a0e2e286810d761a0c0de85692f3d1aee2b485c50d751b665078a130db24902228d2f908a2489c34187d701722efa228d2270cee16a44cc436f8f420eb42fe403b8a4e149427b84f909ea148c3a6856d0ef215bc22885690a2612a4360843b130e16ac863903f217242a47ae8f4f213a038c4e7803b10ba218c94288d1044e019c09d813f1dee416c1b796ac91a315bc2b693e10e6a558c7174893a2ce072c874970490ff10bcba08086903739ec1a58e4e902f251c8c847bf9e5e0a523dec0050bed1ede7cd9021033606847b883cf1cf51ec624d8a3a8c9b08fc3264775893a28a23a9cf2f031d1cde82a95468e3f462c1cf839b15191bfe00285f484fb1b5c96a881704f91aee0288f1a8d4f06fc00a46a3899a1b7421f94cb0b062dcc44985c723351a6eba08249030a0a3a150c7a5088a270207cc7791465033e5c580cf0d362f0a067c6a318022e2c3b7869d13ae1aec06782cf05de0bfc17e8afb09aa03e43dc8fab0b5a300c5df8cba81f31a743518c0117162a6412a84d50dea23ec47b91a9243a0a841068bff293a0c845fe40cf8d46300434e84d5019e2bec37a86a318021bfc36d8bfd0d762a6436b8b8b0ede1c9c32380f918063eac3d7839f169a0c3c4d440f98c8e1a743518c011716275c0e080f90cda17e45ff85ad26c9033e3518c010dfe1b6c35386bb15324d4c1d19185019e4fd413a46ff8d3a1a8c9628c008d771a74351891d18011a8e5c5876f0d3a275c3518b4d0b821aec5e146a397161dbc3518bc30d3a275c35dcd5f2eae2fe2351cb8b23fa23dc88e869d06f23ea49a7939915311a7e2db839b13020e0447291228d3b1a7c5c58bfb0d3a1dbc5e187c30d46486234fcb8b0d3e2d345fd8afb0b6e1a74b2f876f2cc22f0c47b8a99243a1aec5fc85c927f243549a88165180226cc27e96df2aae062464946bb84be1e9c4eb81712f3a512418b935111ba2c8c60046a382ca4fe45fc469f97f61a7c57d89f911ee48743518c0326a20c848728c0117fa3f6454c46a397f61a7c57d89f911ee48742db83210c9e43945fe864726de2a6234fd35317861a765c5869b9f5215e4c008875153230041cd86df05f22d349618fd917fe22c45fe41238322063caab94210245193e3b1928727be193a33cc56d0ade41c2326d48122e5181e1d68ac48bc7178c64b8b2b0cae2cb22f1cb29164a2c9a235c1c90ef20db49bb879b0ade1dc222ec46b08ba1b0a287c4d50052143c94f85218ace15ac58f450f93da00a2163d0a1058d00a600285e1266a05bc01490271fc60a549a983a32a4100a600285eb0bc205bc2d295671fc6409c99a8f0727960a540c0818322fa00a404c83cf2dae0584add83770c4255ac45986ad268e4da21e7c3b304220ee216cc7272b760ee214acbb51e0d08660cf942a82df0b641a78569266a169407c85e1043103e62d282d9069e03e42b985710ad2152c05d83cf0b520a546128c01161e10cc0b7429589da16fc14a843589da16ec770887f0d36269a14ac29516310f3e63283ce852b1bd477040f98b4a0b641a785690bc203e499a82199e0e05942ca935111ca439cc0092b9173103e616c80bb069e15a499a85a50bc210cc07c928b1e8e04ac8338bd907362d7207cc2d9069e15a42d485a50bd615c42b980f9052a4cd42f083a518ca08645df8435057e46e453744358dfe38f4b594295886a02ea07cc0f917aa237a07ccc652e9a096c498829501f110d661b843308690a5663290072e9a1e3c3ca837327c20a3c14a86ab0dc628fc0fd917d031910d621a97f10af22ad221ac51d179a19345f144338b7a16fc61243d5a1323ed40cf8f4a87831b543678c1885b300142b985710bd62c7c71e8728835f1b6c33c871e82df1dbca3a40c189ca22044e1971b023e2c7a055c4d50b8a4aaa021c4f904361822002c005069e010c48e85a9069e) (ReplayFast.packedGroup 6 0x4dac3248ea287a7014c73d81e100a2393c6f682791bbe24aa198c0531cf608a401c80511c9e04f402a8ea10c3210241988ded2aa609e43e58ddf250a38e4754954f0302396a198c3311c7207849a1433180a639ec114803900a2393c09e80551d4201b4035806f00e2377c2c5826f0fd2397432483311d4507860298e7b00a2393c036806b00de01c425f8e3903c2554c06f90cb040a0f4c73a8ddf04de0cc472e43d3803a4004198c4711d51078618d80511c9e12fc71c86950fd2215c3ed87e5006e04f40d881011d12015475080531cf601b4035802300de01c430c80611d5a078473a833109761f2ca0d8e9f077a146c305939f07a6211c2268ea31cba114c6f6451b80a639ec115820502023a2402a8ea1004201bc0fc93db04de37b40e781192c961e5c75244bb80aa3a8401184090975078618d80511c9e12fc71c86950fd2201c01b813d00aa3a840298e7b00da01bc30c8229038e33440f086490c6e37b43058ea3081258ac74f44bf86360144727813d02023a2402a8ea100a639ec0118071066a39d425f851b1bda09e466889e5100a10243ec8e9f2b9e02ba28dc051036256da25fc1b12aa605fc178c0511fad040602980511c9e206c178851b02021fbc71c410180a2393c080818502fe39b40cb8e5a820337b401a82f100aa3a8401181010aba12fc20784091d5a3a7ca0d95c11cea182c46e44bf8a36014c028881b1cf608b4727813f0c325622080c51b05e2014c028881b1c9e04fc0bc8e5b020204b43fa883d22f612fa28dc51b1c720c94748451b86364d0a25fc20507563a72178c0511c9e0154750806d00e2144c28c851b1d4a3aac94c80511c9e015475085191d4a144c029881b1cf608b409f806d00e20bc441d857b0efe0d9225dd41b1d3d0bc602a8ea11d46102c029805110362404727851b1d5614647528e7b045a04fc30c86490c6e39b42f4899d097e12ec4d682f1131d24ae9a18e3891bb014c73d822900a2393c09f881b11ba38e49a1831b10be200c41b836091bb0c9c3f7c7ef2719234628985191d4a1e5c9864119844e04641158e89040a10b407b8a4e8233103473681430aba00d430c822d0c6e1f2c3f492851006141c74f88d11cea0c9c42f81190c160024aeb948c91a3092430e93f72836113401794191dd52296116834b1941211e2838ea51d5205843cb85eb2ca5162e194869480bb09e4194805c890b105c0a687cc857b1be4a844205857a3e741028187207d081615e8f9d040a10f4a1b8f311eea40c41d4902902023b642428e1d2aae40bc15f83252006381c9e644859db20af47ce8205087a3cc47ba9031075240a4080902f064a45b43f4858b036e1214a22458b857a3e74102843d286e3cc47ba9031075240a40d290410696400c15f8497290240e4abd8fdd108e507a242ced9057a3e74102843d286e3cc47ba9031075240a4817916d0fd21f6c073804f044e381c508823b00b2021c15f904304de55fc3358c0e887b0af42428f9c86ff0c94ae4916c840b05441f5820520520ea48184205a8420dfc81c820508561094bdd42059eea162c3f1885b06fe40e407a815100a210f40438205206622944a785130a62273c81a48a5840a5084bdd420582a20dfc81c903f08d208141ee48198ef21e743e888188b17508476c89d3205d0dfe81894211db206c44529029205e13847ba89d327a2162c296903b0a7240d42068145207e01340288151026200b40128d170fd21f6c0dd81891c3a037404680a71c5a56d4137837f2065162e02894212062054476c81b1114a40a481784e11eea274c3f5883d026200b40128d1727a20c940a2843d2082069c74080e7019a0afc3128e0706ce1dfc2db90a689b716fc5ac443d837e10f2242c17d207d10f67ce82bda07e06c415e896f087a060c70e443d857a3cc40d8896f2822067c82081811db240c48178591087a237424b9039108e136c02484850b16410c39388d1254218dc2e587e90d2a0c6c1948fdd048e24ac8be81f704de16ac2268eea9257225425c839f1dd5162e15e8f31036225bca08819f2082060476c80fd205e10f424b9039123e40ecbdd858b06360ca47ee941b005e58ea48fc1610bc21e5cb2948d1846a08bc7ee9361200510f60d882bd12de2374468902903620af44b7941111ba3cc40cf9041092e40e4423809909b6013c0248485087a387481f81810b223b646b2902f22da1fa43ed941f0c6e3f74703823b039653cc821963b04de558c81948dd806e00d476c817f1c39234615e8f31033e41040d8941109b6121481484972072211c0248c2d1fba40c495093611c0d211e2059456857b0af482081a103363a047ba81b102164bcc1e742bd857a06c435ad2f3077112462ad919e857b124481d8485005a0094081810b1eea0664740903109b6129c24b90390ba61ad409a8d5d010601ec06682bd130e5eea35ad03b020600b46ae85130a7617144a3837b2f76005483e875929a1124649e849089b7038424b903889230554820819b07d63dd2242c13d02863cc4a108ed8887b10f4820819b1eea060c81f443d8362125c81c85d3207e40ec0c1893d12dd0f8652086db2c9d0f66aab848d13824fd21c1c24f146d0dfe1bf8e73108e4e521bfc22d047649a4a799022839f4ff485893fd1e0904e687c8ef2816b06c49f185d32e9102564fd825f115a)))) (q (q (ReplayFast.packedGroup 6 0x8bc25a854b00d21fb4707829702ce282a00fc01f003a06fc029822f00d601c48f385ad12f623f43e284e92f9a06c425a804f00a225c42ed88950cbe282a00fc01d009e00840be817b00a638bc83f901f212e395c1d5843c803b01c42e2806d0b0a15fc460822f00d6125424587ef05e20074be6801f02ee24343d3804f00a201bc35e932906020ed41c586c308de202a2c2c8c10b8a0bc43f7822f2f9a014c8f381650b5a12d402a80510ef225ec47b88fd23be48743e288d10a8a13ac2c29351142d23462d6854b0baa4d445134663944a249c3319240918308bc26687ef8b8a0bc490b87ee85e3013c17848a5a2821ed242ec5b30b6227ca423c6fd108d215e2db966090931be4a1f484780aa014c99148178b7a16dc505480780aa01442df8f5b216e146486647f582fe5ef2196c5db065a22723f7c04f10911ace02a805127b109fe09f88a4845f1acc117827f2982171450185c30cb6285a13fc6b3045e530413f889513a21fb651385b70aaa285c2d389ad13d61dbc9ce422f809e014411793cb0e1b16b436cc8e30a110a5e2ca8a0a845f08bc13f804f00420154029805102fa061c0c48f2b27ca0ea41d580d71c0e4aa410295350e120a5c25b840b097a277c4698e5914490a5e027802100a252946ff81a31c0108be0278051037e3f5c9e58ac5003e007411783a30b8605da117c6b300a2013c0df93e300d60154037822f27e639642d483010bfa08141dc94290e124e2a117c051009e06fc9e585c50b86014caf086ed004208bc14e89451282328c4a4422f809e01440df8ac50d924f2c2d6850911f622ec9f180532bc2172c02a82050e1a0e9c323822f08321b642588907132e5514a8c82968db3013c01080d700a601140288905131e576ca8c95448d67015402786b30b5a12aa359c6d90e0653043eb804f00aa183c3238ab3088a1acc50d929d13dd1ace943876311f2229c3c188f9114e2c348ac86b28ecb1fb43ea942f02591b663eb805500e6013c3078ab30c8e19dc22286d913ce43dc4ed46d9a53a1b623a7c9bf132e527c4a446bd80aa01443a48ef48d67171450187d72436275a351c95f0afd19b63bb93b28c572c342a68a068a9f479c2e440c58a9e03122ccc4450b3205f4be245f587460eaca7094c3267212ba267c4f50f4a1de48ab42bb83224f3c0ca421baec642020f1c763295253fa01dc77b0dfa479c9db96ff048610bc01d856b0bea362c04392cd095203a4b1f403b807644540aa93b72ca61bf49db91e7048600ec88a81550f22086c0f186b30231086e25486bd142900ee9db842f23ce090c3bd86fd2dfe086cb2980870cda149c01d84cf03c63cec9e5421b8a4e13e43a691e70ef61bf4b7f807b02c2057c15d84a909561ab455d821b11cd0aee70593b718be1d3439f93b723ce1bf4b7091b308761b8425986c30576217201dc73f007612aa2fad3b7085e479c121877b0dfa5bfc2b492db0ad64ed46c58087095212ac46086ad019225fca40873f0c55162e07880be8abb0724684875683cf009c68490bf03cd141e20188da897f1bd4923447f8eda5bf21efd42103250a861ce8a6282e70a8425f8b670f4a05cc5a58b3d088a11fc0d686ed007e29d416a93f307be2d7a150c50715ae0a840d684bf16ce05cc5a58b3d0dda00fc53a825b1391141e1508015035a238c4fc42a1897e2d9c00a81731696141c56b82a114ea146e1ce898111ca4b52283c01502e62d2c25f8b67130a209c4fc8a7511ee368490e863516ad0c36184876f061912fe2de90fb240d11fe22287650df228e4962445387461d3c8d243df96ae18d423f88e487a70d3c2fa43bd8292037c8f942c98e020b22198cfa51eee066c82e43139e92068c74d4229a77a3ed20f0cfb51caa3e1a0e7c09b127d046640b8533266904063bc81f117c23f442b7965880cb0c3c7a0405d8e961a8c2e4402386260d02010ce9100ca39b4010817b02023a2402883a91e5500860328e6d0042061c75440219bda019473681011d12014c73d80511c9e00840378e390276046473a805d004607dc4d7826f03c20cc2011c0511c9e014c73d8e39023239d40328e6d02023a24010802300de01c418d86950fd21f6c0e781f907be09bc22680af03c3036c0f041cf9c720144727831b0d2a1fa40298e7b023239d40808e890276019473680551d42186430e8ead045e103c8b581e080bb37b40328e6d02023a2402e831b039e09dc0f0c3ad040901760288e4f00a639ec08c8e7500ba26ba0e7ce9f00a2393c6f686950fc61fa442d87db039e48a402a8ea1077a10240288e4f02023a240298e7b00da17c41f6959b11a23ab208cc2791bbd017674f80511c9e019473681011d12008403780710c16017473a81f70a0e3aa475295970f2e4cda032c0551d42014c73d80511c9e008403781b1027a07841148e7503ee26bc137860b07a637b4aa993431c7206541988e9f077a12fc117822b00ca3ab4102844d08a63a8c08c85530bd63a9225fc0551d423a7c204826f00a2393c09e81011d1201b403886191dd6114c2838ea31d4a211c2f593370afd0cc602a8ea100a639ec30c861d1d5a08bc2078eeb089a0cc225dc1811d510f4e02881b11fae060c7544331804601c41ee422983c20144727813d00aa3a840298e7b00da01bc01c822906623a7c1e993431c72377c2c5826f0fd2) (q (ReplayFast.packedGroup 6 0x42ba468c2ff0cc51576084971e803b00742ae41e7803a079a229c01d08a50f4e00e83d290ff007443f4101803a040235dc01d0d751bfe00e86fe8f7b00743de4737803a1cda04ac01d0129143e00e850e8cf3007433c446b803a11aa460c01d18b506be00e81ae910300744404871803a21c2290c01d0a410d3e00e834e800b00740024625803a1892060c01d018100a600e802882df00740b740ad803a02b2308c01d0c2122be00e9316914b0074982489b803a49e243dc01d2935217600e943c909300748994847803a4622329c01d0ca5210600e8f128c1b0074306482b803a359240bc01d2251201e00e91928ff300748bc47ef803a59723f6c01d2bf501fe00e807e8faf0074b2c4771803a2c5a175c01d05d51d3e00e89e08e6700746f441bd803a06f2394c01d2631070600e81c08dd3007482a46bd803a20aa359c01d19e91a9600e8a008d470074352438f803a0e3a34ec01d12511a1e00e94a28cdb00745164663803a1dc232fc01d0e5118ae00e89fc8c0300744cf45dd803a36422ecc01d1ad116ee00e8d668b7300746b041ef803a07ba2d7c01d1aad161600e8d1484c300741304557803a33ca21ec01d19b90a6600e8298878b007443d432d803a333a178c01d1999028600e80a085bf00746434297803a320a129c01d246108be00e8c7a840f00746334177803a31920b3c01d188504f600e8bd4810f00745e0406f803a2efa036c01d170d01ae00e8b1e80d3007455f4055803a2aea029c01d0d0d00c600e803080a30074043404f803a24c2022cf591e32174c7ab402188de1b0a00fc19f1cc50076035802100da00743b68045003e06fc03489d1135a04ac3508309035a19b4522924111f223dc94a911d06a24d3c1ab974d12650086027802100da014c11784b5008a00743b686c900e20b3c16183a300aa1bb43da88fb1176248c3239651047223dc90e829b003e06fc2e580512796179c97f806f033a4e84b1497b10a3901c63768f6680d701b402a804f074601ac634914a80db007432d806d02ca007c0df82f080db04f4364822f096a1bb4022801d0eda489447d88bb0e1e007c038930300da252209ec01f045e13540df804f00a2285c2d285c32b5d01c61d2801f0e9e170c022801f037e013c028829e80df04f40a58f5880db013c010801d008a007c117805500a60144b12829d2042405c2f385192035007600f81bf009e01449e5801d008a007c11784d50996170c0678a03096227ca035c22f00a6013c1d18265092a0b32034c22f09aa007a022c5bd0b7e16b400f81bf003a013c02889f30b4a56ba00fc01d008a01a442e8045003a01ac00f89f280d701ac2aa8068803f01a4022801f045e211c25a8a1324be4902035c06b00da1db403480452ff2265a036c01d132501ae00e804500d21dbc03597f913e501ae3b7801d008a1724034801f045e211c25a804f00a204ac726806b1426447c9fc87c5251101ae00e80450b9201440958f4700a63c9c106806b137e0e8c4a4406ba48223dc8ef88f924ae014400e80450b9201540958f5107d2014c793820d040e3d1c0278e4d00d208bc036806b00de01c42dd85af0a96155c4818dfd02ce0e8ca5f89b708e23e3a0b3c01d008a1724117894108e2201a034c045003e211c00e805300a227dc5128a0b0b72267403489c50b9204ac7938f47041a0e8c4a64069933a00744fb8045141616e400f8847144a0c2492096dd11f10116022899d003a01144fb85bf003e211c512844500d205c44e2924111ee44740b2866300a6013c18691b5129a094c38091ec80d3007402289f70b7e007c4238a250ff213b4034899d26260c14181897306da44340c396110b3d01a6022899d045e007c4238045144a00744fb85bf248223e4b6e830311ee13b43fc86010eda0c24bf989c512e64ca4bce836d1875011622280450b661db400e822f096a015402780510ff201a442484b30d6616447eb81b11d7e1ee2034c045045e007c42384b5099a01a491c8ac680d316cc3b6822f096a1bc42a688a4808b007400f884713fe1dac2228045115e17645014045803a007c117884713fe12d42d68495248223dc47e911d243a1f1402286350bb6439434e81b12de2246a022c01d00a6013c0b281711376463c48d8993236e2514171977c803f0074514822f096a007c2d680451242281a022c01f003a1db42d68a290c5601b4117930d096a013c02880211eb2067499285dc803f0074514862b00da08bc98685b721a10076028801d009e007c0df93ca803f0154028801d0a8201b403886a3102e007c02290e11339011600f90fb1415007e02a8051003a15042a5822f096a01ac029804f00e216dc00f84e90876479c25986e9008a1dac45240458b6e08bc25a8e0f158d007e2db805500a200742a0854b045e12d402991e70fae175488d822f096a059a00ec22f096a014c2d6801d036206fc00f80450a96171c2a787d700d2176c44d90e702cf49041e289e6808b014c00e81bf00aa01444b486bd008a007c0d885ad045e12d43eb80690bb6226c873897a80d3277caff8a24808b1ccc2a7401f803e00740df804f004201bc0368071045e01ac27497cd297e014479583ab040a035402983a91c0e06c42d684b500aa01144b8846908e2061c6f8806921462b0c1d28a2910823f3c14d832d05bd01a6027805112e2) (ReplayFast.packedGroup 6 0x13420594211dca00dc0a1861f2bb6019c22688630be1187e0868fad015205442fd856702aa420411397630336399c7bd820525ea08dc82345f1abca56c483783bb2dad054608680a902a217dc26a834e82a317aca10958302a114ce06f80d901a640bc7128e91099625aa0a8c18f021b04340a3c18720fd04360df810d02a202a49e8814709c23dea0a3d07b1dca051c2899077082e42042e692c9110a1f9494296f720fe0c6c0c4975f1452389440c877901ba45841d6954d089a006c98f83190c3e4bf20a8d07f021a061c97d802d280e5d7a0a0c49320e5043e0be907e821b06fc0a88d89021e144c29885330a4e41cc02684e11ef617c42158d2325f600b40158025021a040c00e86591dca41bc2048665208e051483583ab040a1f34ac68fed047a15fc83f900f22ae06240fe8e2504de05023e6c7e310b6273a332cd8902a2043c97d810d0be210ac4f8857e8be3043c298907320ee102c02685270a66144c0a88d8923225084016810d1dca00dc83583ab040a038c32c906f139e218c1d490470be205140334659884e5aec8ab857e821f53140549081021e16662cc8bf4815324f405445f1a08e08b411b823b04660ef4807902f21063fb44c3906e8437047498e906e815302a410d89931c49118e24b9076815302a4712821b843605360c4907e8153196483d80a920e614e42f895a9006a411c83d814d2ebe267c25183bd2b723a443e5844d2c5d02a62318f7b011a00d432c904720f6053410d804d081a19944f486370f9a1f643f488512a9a02a4137844d28423b94baf958d2dee41fc7f6831b0bca4fdc18c94f3161a420c305900f0c5e1982332c65928420ef4baf46598436154e1d4906a8a5b0eb4817446389c2086e10d8f2f1f5a118c49e927d1ef606644c84463843652ec2969073094614b4839855320f617c47d6821b132e1864ad484628aa714b4839959d1ef63eb40cc84a31d2114b649e821b2b5241ec2068fad009a086c4cb94bb08c73b9401b8fad20f6052cbaf92a1077b411c119855284373eb44cb852d0a7214ec83d9073009a1034a108ee5006e196482389af1c4a086c1de902f20fe118c4d6975e8aa725ec7f644639b121134baf846908ea118c83b87df1d220ae449b421ba0f610340268fad0296172c93e907f0436154c234975e843749f424b821a8aa7411c77280370aa603dc841979704761f34428975f2e6a4a5c30587030cc926be32c94210a5a3eb429d89af24fa125c83f8e91030606647bd49afa0fe5d7c23b89ad8cfe17145144659935e362449d89ad284214b483d853920e610340268fad0296144c4cb907f2ebe11dc2e281c9259228a444487930eb2420c18c86591fd926be4d694210a5a49f4979975f005a578a4d6d42125ea06322f8c417091e41da10dce911f5a411c10281991142086c7bd85f1201e0a74085958b20f63a4411b8fad02924d64839840d120517c6085958b20f63eb4102808b014a00d411b80df07d64d6483989e90be21f642e5927d2bd2029c226826f003646cca588adc9353069484049a7869e17da4b5d3f51b120a1e143828d12d50c7624b9080854b060c83f400b822e4b44823831d1e7a012401b8fad02923614450819f20d642041088497040a41dc06f823713424e342899361201e269c14d8c3121064fa42178249230e0d94152880f27c220dc25b800b27fe38924d3c0992aae03348a785e1032926861a59361201d25ee8238d89045a08dc11d900f205e25ec841499f809a18644cec4a320e5264e06e80d11325266677281d7208e4b44a0f8dda932f03840698993a0ee264624b8e90931f05f47bd4987930e09140818105297a0ac41578f2a930f1a8c1e6975e930b0da4b3f833e91734a1445c497f8e0646ca2f8c04d081a0ef21f0c42b0be2493a15ec46d084a03c415e83e12a1125eea0d802d148525ceaf5857692df072c31c495f81e201424aec0911395094e126825292b710aca094957827600dc024840d20d9254ea108185191d22fe45f8953034e069472249539ca606a477f46798ef207241b686790f39000e070800290130124119832724ba1a5440487e900164f0a4a6cdff1bda0674704494980de0d3c04349478f361e741248573037a04f41dc4115822a00c24a2c4df0e4d246e1cd915c8d7b171446e94b48d7716f49b844db8b7a136a32ac5bd0b6e3102325c26b02da0e4a300c5e50d750b1e33184d90192466451182c6820304043008aed2cc62b62300c9470c022bc42e2860115e206fc32a8af30a260404b8c8aeb111e191c3258af48cab180435e8af08c0304043b186012ff22bba300c65511ee487431a8aeb064243945798a5505f2180232ad80b304e1472080caf90202251457b836f08a20704576802915d613b426a8ecd1236243432a8af2820304044a3caf7128b600456c410195f22bc456c85b721c223dc90e88f924ae1ea419086350a7e1b5c5798aeb15da040452a465f8cf215b42b78797009e3fac32f49418dfa5b3a499d421031924c65b8817292570a3ca12817b0b3d04260848113031924a62e485391565249e3b3842d2d2514062e585009247042409042a781d60a9a48dc0290bf924360e087270bfa0bfc17e806e920f0be41d883b50312233244dd0a1113628ba482c4d300a124068de88f128d923762e2803b880600ea469c4170836))) (q (ReplayFast.packedGroup 6 0xba40ae80f3075a0eac06e904b028a0c940a681ab02e6008c7a5810f22da0d0c3f5866b107a426c11d83668357412c6cc867d0eb2040c08c842705a2043c4498628829b0eb41d5904b01ba003c17482e3023a05740df81b11dba168c7f882c1256e16dcb2f883711fa1f943fb89d322da06aa08ec00f036e05dc174815d01e60eb41d5821b029a109c16886a5209642348439089028a0d74026909702fa06247c3811d1c4d086e0df83ab0d462c34849400f875a0eac8258003001e05740df83ad0756086c1138325168a1dbcb2f85b711ee48741189015021e083436893d084630b3c10091bb0d2e1ea210dc15d064a05141d5823129023bf47f8802b04664bec7a5821b22d908c61928145202a043c11684e11f0e274c10dc7eb107a1a841b3400f82ba0eb41d5821b0006003c113c64d0046043a007c10107561a841ce8325044e3fc411992b7106e1f94401800f2ac1089ea40901506960d347a597f109c24f448828ace84370eb41d5904a83cf3c7c13c8dfe82bb0eac7734151a9020b8ca79410f821e3d2a0a6d04b21261e0484d414387220c5c97d41418eaa1d2486184388047508401192fa821f0d2c80a410da0b6435c86741038cfa1e82072c0bd051e42448d88425027902a624c82a680cf10bc64a400380063cf403380dd1f5a265c05440dd80ce000c79e80dd1d2203440d181431c49037608780031e7a3dec0d29081029a019c71280dd08c5019e0338e9100063cf445081a3021e3dea033c06701ca41ec08190810b9a41dc086840d02810436072907b00ce040c84085cd20ee03ac83f85cf1f5a000c28b8f3d021a3b9409d803700925d7c234940702a256e41dd87c12b8e41ca0a8c42502b9040e072907b03ce019c07284a320e6125c83b927d20fe05f407380e520f6000c79e8519021a3b9409d803700923dec0c48e250206089c04284290436420c066802704621f0442d821d02a20fca118c2310779089e081806701ca41ec0868ee500063cf40ae8037011a09741dd829282bb089c1de815d00a1097601b96432ba1086e14d80031e7a0434772813b006e01242149083186240bc15a906a82070394086975e80cf039483d806720e60434772907f00063cf40818fad032e3dec450906b0422081410d8957000a2c32081d07f131e019c83980e520f60434772907f2ebe000c79e81030bca2c344ab85530779040e00189a91e79019e072907b021a019c83f975f2b7211342349077082e097443580e520f6000c79e810d1dca04ec01b87f12522590c9c681030ac9097608680e52ebe41ec83f95b908d241dc2268fad0b521302118c2390a59040e1ae9047075a081411582390462403c841896f1fd9019e072907b00063cf428c90730a260434baf85510206019c00a410381ca41ec0018f3d0a3241cc086975f141a56e2072c00b01ca3eb408185cb00063cf40868ee5027600dc02488a1032e3dec8358211040a086c95080e51f5a000c79e831d20ee067c84088a10816267210dc22b0462403c9b08fec81cb06fc005c25d20ee000c79e810d04363eb44508197033e3dec840906b042208141f682a500f6453c072819507ba13140018f3d1f5a067c840906b032e002c7bd43dd847208dc1ee9082801714a48398fad00063cf40868ee5027600dc6c486490fd21fcc34a800b1dc6252a262c0e504224efa152c0031e7a3eb483588a1032e3dec1088205033e4204070810d1dca04ec01b812709460afc839900f081608ac32487e90d2a0c6c152829b040a000c79e810d1dca04ec01b80491b1230c4412908304de006c124859d03fd0fb60018f3d04363eb483588a1032e3dec1088205033e420412e907701c2043477280fd027600dc02485752566144c294812720e60a6c15f907f081630c4807908304fe0f7648f9046843741fc12e907700063cf40868ee5027600dc024817d03123dec71281a5034603748408e9120d6574c1d583a920e60814823840b046e266431b821b1fda1fcc28989a1271909761ee825d1ef50f76087831d9f5a000c79e88a1033e0c7212ec0031e7a06940d189912101051e0128120821b051c08641e7882e118a0a1c17b1ef5043683f8fad00063cf40c081971ef502a60cf9080801b211c3bc8d590a9228fc27b81e7040d000e006810d1f5a02a484080030ba2173c83b907f20f605544ad40038006050c83d410381c214cc83b4003821a02a42a587bd021a3eb40a5854b001a02a4840837b145256a4baf907f00ce41cc206851504ba220c444885b10c20fcc1f683bb280e000c83b4067a3361f44a0094f51f0500360868fad015242046c48067028641ec2e7800d20e614f429b83dd06f65d7c80c801502060724199879c87bb003483985370a7a02a4840810d1f5a050c83d85cf00ce144c6c483dd089a130483b846d08d206440ca810b14520ccc40c44c1829603841bd907c87bb0034adc9072801b04347d6814320f6052c05490810b9e019c289840d2592220c442885b250a273c1f6906f077600342609077084a0f747d6844d08da568471244c18a26050c83d840d021a3eb40a58067015242042e792c91106216c1f983ed0776273c837888910c2000e0708003098a1304328844d2d9a420a0a8c62f201d050e0868fad01524204ac1819b1ef5019e289810d1f5a02a42e5815120ee17ec070853120e6) (q (ReplayFast.packedGroup 6 0x52041d484af0c7d0dde730815906ed12be3bd84af02c24ed43108640895f1ef4231807e893724c483c447d89c250840ca446b88c60654a1096d900f6049cad7446382e216aa218c1592db110a64058211212d107e36e8427085e11f2202c15b00d610bc17e86a505fe0b4430743fb869e17f21f9d34507410fb62df80ce87c707041de84e709ca013a1e0c1c106de0dd41b983c10b5e56ec1de43dd9f5e37bc79f43cf8ede449c8aa43c186ea16bc48643bd800a17f21ddc0e301b638a21d5c3ab08662fd426a85ad037e0ec21d5cbf50b5a000c0df8029076217dc26b83ab077a2f441cd84db10e226f4ba683ba877b4e140dc83bbad4e0a521d5cbf50b5a000c0df83b109ae132c01486ed0756308c1cf803f2b52136c5e8935305290ec601485f8875716f42df8aa486c71df4434435d91f223dc453921d0c6a130a1a9c5eb0bde0d3a029c58d00a50d0e8d98982863b1334b9a42f1a91a5cd439342db8736000a158c5ff060e13b43e9891a83ff1be4473414d879600c208ed0bb0a39041e01695b281ff0c2412c86f3041a20bc6ba8773116a068c3e340e189f60f2a02ec5ff09da3ae4421402d85fa003c17f874b005a03fc070810700ba160a088c0fd1b85041e088800f05fe0bf401680ff0e96041c08e84790b5603746469602823b0534088800f05fe0bf401680ff05f20bbc08e806b11a23a5475387a1103a3ac416884270b5601cc497822303fe0a9c0ea82f105610136026804b202d0ac601680dd072a580a153c7411d2d0476083811101c2003c17f82fd005a03fc17c82ef010616ac08e960302e251240c685dd043a4fd4785858f25961014559411d805a0372083c2fd005a0be417781072c4e26c408e4107829a044400782ff05fa00b407f80e1030216ac06e96030bba56a43a581070e32089c7eb41079362207409081070729053608882fd005a053408f818101ba04744689603103a4dd20a6c2fd005a0be40a642a5874e181a150c43b1061089e2538226852700bc4a0423d847a224a12ec40d11a5090e36483c080774edc8f38243080600ec37e84b3057e08743bd91a700f655f206ec0dd076108d606a94a48463540c781422781d20d4a10dc7552559058e3b489748267206c7444111801e0bfc17e802d01fe03840888163057604cc0c782ef1b6e01743df41ab82d20e92099c2ff05f2056cb568133271d058e016800f05fe0bf408880ff01c21d2c17c81c9029a056c89e806b11a204741688133125e3a545488ea728fe59140c883cf156505362d186771d31052e74a859e82671b7417e806b023a109cb5f95068223003c01682ff05fa03fc070807e81ff01bc00286830f4100b617e82ff001e03fc016806f000a021a016c2ff009e1a0407f881d1d4e0dd41d3802d29de443c1c987410e921d5408887ef1d6204be0b68030805b03fc17f804f06ea0e9c07082f9001e00b40a5812f29b202fc9fa80250266323a097c681103a1d2c4bc402d809e1a0440e8ea706ea0db43a5812112ca00b40158025020a0b6c4bc807f0b560f8c0298431094608a4097414b85fe013c34080ff103a0dd4070874b05de003c4bc8143031a4f0414a40ff85fe134c02740e18e960bf417c82ff001e0dbc2358779108e03fc02783750d021fbcb0080e10e361c543eb841f16de45244b49019028755440c640e18ef20bfc17e884701fe0dd43f7874105de013c1fd91650d020e9c7e882f908d6386c1b78513001e207488782290efe28848308fa720c63f9c80590690296038401c823500965c52097ca211d163e9c0cc8f7882370fdc2a240ff801e0ecc17f82fd108e1e84331960d05de5fbc38c871d0e2619ec3bc8fd105f211ac70d874b01fe04bc47381430d8212ba07fc2fd05fe211cb0682ef0f425fbc331867b0ef23f4417c846b1c361d2c07f88d52c06046c1c5814396f2075402a411b85fe0bf442387a10cc6584407f88c32c06235438c874b0e260bbc473871d0cf61de41b7839528921b04135892900620f2c8d5867e81ff0bf417f88470f421d2c17786630ef23f44007853902c6287c24d8879074a2de4134826b023600c206ec00f076501660a6839f073629da00cca7f073e2ce2007c0590756003cc029102801f016407f83ab29de037400783ad2c9a050c5319671030a05ec00c40ff875a03fc0ab89c28287412c1918ff080b3016406e800f037e0eb41d5814303560bbc17180bb04360e741af8a7e84370d7c5c041ab86360374326904b1e96405409f822d06c220dc3f2916d02ba3b9a0a1c3ab028605760c390968287003c06e8059037e0eb41d582cf02860b8c8258ee7064a05361508b308287412c7a58ee70c060c9407e916d16722cc456594450fd616dc12c822d107a58dc1b140ff83920eb41d594ef26a6082c6de830f22620cfc97088af165d01661d6802300b2138406e800f075a0eac80c80199f0e412c773801901fe0c94a2294f3045a405202cc4e101ba003c1d683ab04de412c84b8f87030e06247738e2713a60c94bd687e90fb60162079cef7064a416a00ccee720963fc400c8f86801f003ca10817901e60eb41d592bd1e560ac4abe8f68823b028435287a0801f05741d683ab001e270ca77810f01ba412ca9a8f4b257a0aa477e82b102a20e4c74e8ff102f6389cb3880d11011043e2708142801f047400781b702ee) (ReplayFast.packedGroup 6 0x1bb41a081cd038600fc5c1434182822ebc2d293f3224a2e445ce86d508fd07ce0a096f3175d07360a09303175d05060a08b83039a2e9c0b89105173a16cc3b689511772262c573939a839b05045c185b1039a2e44446921b0f6a1bd457188e926a9073621d85b102822e0c87d89f915c628f490c8c63017505060e68141172107362aa8ba70b4e16dcbe68b9d0eda1ee447b921d2f62070cb9c89510175050631a88e521ce16dc2aa898113f214245d3839d15c62ee43d284451382070a083c5c508062374bc28541289e1bfa060c1cd020e014c1de81f300a6073406090a1061e0e5408383bd0f4e28a424e8141242d091e042807d235a07e6028868728c90736060961b020e0c3c02990a1072a1c9cb1f81c90f4e07341a095bb121214bc61441cd82b6594c0ad81810af624242fc40c1839a047c12381cd061e0cfc17f810726a6014c0e480c1072a049c20281f8848f0bfc08381cd00a60c3c40b8b95074e20749ab842f03f306042fe81f3930628a20e6c30f03920d041a28b9506d6030645781cc80a707240f9837106ee0c3c0609209048e0d041a2836b06d222041e3807f02e2458c1ca94490d8207e40298363115e30aa1e3c00f0752226c6de4247818213642698247063b047c0284247861e26140c383c4818307cc1bb830f0182136426684d3048e003c13489c3067e05e40ab839500a20924517426986d60da402842478b5601fa0f9c4d9061e07cc1ca8269048e2612134c3d3120907ce1e9830f03921b04135825f04d2081c0f980f7068e22bc02881f911c20cfc1a28031074e04149ab41f387a61abc35b831d078e0c3c1e986af0d6e09a418e826b00fa0da419f89bd03e600c218ec42d0e41091e0bc89d5048e0d020f9c05103e60c7443c43d386d6118a1b8c3d306e2118e08f89c287a70db41e983770cc61e821e9c0f5020d0dde215830f06ee0d040b08345048e0f1e26c805086ef0c3c0ad83c706ee19b4187815b078e0f4c517845f849e51921e9c30f072a05e44c243c7868e1a921bbc377061e1e2c51783c707290dde0ad81c9071e0c3c1bb89b304be1fd21bbc3d306ee0f1c9ba4377861e056c21581c904d60e2c0b3837707c2256c26f858b03210f4e9ab83c782f2041a1bbc15b0afe17642bb4347849644b219cc6630e4d08ae11c822b20450cde47588f9220d0c9e439887721ce23ac883421f9be60c9c70841418df2117a089ca4b1fc20ca4822403b805e097c01d811302f60e4c1ca83a90cf5044e01781bf031228a4076c5b721a900ee017803b02be03b412f81b9037e05ec8c88395268205042ba403b805e097c01d817b072901e67ad901d0696416201dc02f00760ea40bd9102807706fc3a0802f061e1d2412f817b24320e4caab87370f36025414c858704924772017c25f2a3601e401d81fb037a087c01785ed0b5500be12f951b28f20a3c1a38377005e505419c8085128e16aa017c25f0f4e0e543ab8113066e15a42b884ff128e00bc6d543778f2a0ee210fc1fb0076087c15d43478f1e0ee210fc25f051e51e410f803b02be07ec1a397bd29860ddc0dd8c2086ef037401d807906ee06ec12f97bd2a36501415385f507290dde0fd803b037e0aea0dec1710bb903162f6816e8077097ca3c828f018a0ce40de825f28f20a3c0628339072a00ecbde951b07a605c4138c9112525031601d807904be5ef4a8d8377018a0f4c0fd827108d50dde147825f2892458c1ca92df04925c0a062c07904be546ca3c828f0cf60e540bc817d13860c64bb8403b80f200ec3d0828f28f2097c062821f867206f61d4910e818b01e401d87a100f2097cbde9479051e0ce4062825f072a4bd43de821f00fd031612f9479051e0ce41ca97bd2a360d3c231403ba8f20a3c124842d04be5ef4344951b26721e9c0fd9415221e0e5401d81bd1e7500ee3de91b3007603141dc403b866e00ec03f43378b2616aa165c18100fd07ee03c95b300f2584c0bc9162829b08dc1168ffe80f3097c03c8749221e4ca41ca814d2f7a546c99c94c3077253840df85f520ea12ca0f4c437086504be77c8f5f20ba375c810407984be5ef4a3c828f298604bc1a3863f0d0a01e4165942103d243647b081a51f2907a6165814d1dd104be16581e9051d01e612f97bd298651e414787a70c8e01e431f863d068e072c0e4916310d2044c1e3812e80f30b2c12f97bd28f20a3c03c849b03d3458c0f48869023e06040bc816d040e5ccc42e407984be5ef414794792a360534165831b068e0ee406e8179074651242f181fb010a061c0df8c511e760cdc03c8c168597097cbde9479051e530c0a689c3068e18fc34282cb03720ddc97d80031ec2081482f90231bae3bea1bbc1b9051e51e4a61825f2f7a05344e183470c7e0b2c0d8951b093606fc97d800318a2037410283a30bc60cdc60b87090c6a03cc477817d0f8a26cc2ee89f50bbe1d54a5c8bf4866f02ec926936d28bd0b2e1dc814d84be546ca3c828f0f4e0b2c19c910f072a0ea41bb814d02e205b40ca84af29ae07a419b8207005216aa257c1710981053614794792986097ca8d97bd05960ce48878395095e4bd43be814d18ae5cb42a0414d851e51e4a61933904be546cbde82cb0672443c1ca8377095e1df43a3873907521e9c0b881b902da065426094d70a5e07a40a644c18f7a16aa257c3392652))))) (q (q (q (ReplayFast.packedGroup 6 0x1be40ed8bc903820bbc1d88bc709aa5a4c39382051512191c21f85bf0b7a139a21fc6cf2cd2438413987508763076c5e486cf0b6e4eea0e0c043179e076c5e4876f02020e948ff88fb11f2494c453966d0a3a03741ab87850c8e4edc06794bb2e11010e5e6843f23fe0404b2f90e123e22f1c2d6851d09aa010c0e083b0887f076c3198bc883b7076c5e79801179a1be4195c02d2b59076e19581db0ede1b6c27886470cce1474515810123e223e44538783087e2c32278c6db23d22f1c2788a8909ef1b5c3b797c289e3076c9b784f10a3a199c195d8011799076e3bf8b3f06b60cac5e686ed0f0e076c3d5432b86562a2427b891d178d0cae27b8bc7167e1dfc885839f11d620a4453832b2c72474c0eb86470a9613e45e686db2bea189c60a87390e7e56e439d44f98efe076e0ed8c1489ef2cfc1ad85cb0ede2d8c44b44e789ce2f12278d65b26de3d0c08044e7a26e033a21fc2ef037e488c44083b8805f060c27e8029087e0d3c2b58567027a00ba046c1bf0119068e7c98f5f03463aaa046c575030e02340ab80dd06da1e3c3ca89230f4a4c245fa90d4811b061c0bc808d00d213965fa85c921a9052e00786e9054e2fb2046c179030e0ea40468575249e1114217814a811b0e9414d8179030a0ea40078bf50b920814001905d1f2638c413b808d153d12a619c857c88a70a3c957801b1541112e078842b009d0bd6b16828f11220bd4b3c842d12bd007e0d4801e888306fc1de4403837e063a1cbc81705f2308a1b1c15b0d490d76217816100a10a7614e8ea8864f1e4c2ae43139cfe3a4c384831306c50ab6007892a84db036c952406d80da304430683970892112c133c3170061098e3d28922845f17045e942178832106c13641d584722a4a0d3ccf10b360f94a10818d031e555caaa9383076a4fd4156893482533e4486a81a71d51034604580d122ee029a089c17302262cc40949663168104a60b9811312ce258c59887632eae2d0c89b8a29161a597c2db980112420d745eb411382e61d8c35081132eae2d0c89b8b390b6e4e6c49086d50dae12d459991f514c9044e0b986a1166a196c5a184ed0aa21d8c2df87b911f223dc43b9257114e487428f915925c65ec431a81290476299459994452f660f34286410782263b22019c03303aa08ba019c21714fe041c2658a7900662a1489b86b114f9041e0198a8511c6041c117c22f14f5041e08381d591ee4874133410784c6085c53f810715061dac0ea426380662a1410b8a7f04c629ec89b8a7d00862a0c3b5826711ca439c2de922484cf00cc9a88a8484c700cc54288e3045f00cc95c8a8480871af48f384030b8a010a019c03314fa08bc10b81bf14fd08be10b8a7f09aa143c1de85f90b8a29ec4338a87005a0b62019c21714fe44dc53d876d0b7e1ee447c92570066170c26a83e7076214440e08a86842f085c53d822f14fa098c2d38a790daa47dcc058a8284c708bc53e8217224a29ea117c5b10aaa29dc11788e50642070cbab929d26a21ea43b087630ed629e454286c5150e2a0c3ac84530c8508be2aa8a770b624834873923713f2059490c8a52842f254454285b30eda243c489854d13b20c9c99285d524860f343dc939b06ba2b9c4978a8683ab5d9c52940cb8df6198c175872081234edc1124021830e05e42cf400d8ada013c0068021065e1d5439f856d009e15bc028877902ce3a5403394548043008400685250a4615b42b4856f009e081c74a80dd0cc602440b683a4812312acb1884e901661102010c00d0eaa1cfc2b6804f0ef25384117832e801b1d542b6856f009e014400680cb0122008410340cb8eaa1394010c263042e0752006c7552652149c292852309ea1d342b6800f0042032c272802722fa0032010c5250a4613d42b4817d0b56099c01041d583aa092474a402188761d3410382630e020084254400d801a064a065c56d0ade039c02885270e7e1d543a6852f0a4613e427a80cb040e00341318217032660341d196a889cb1d54291873f0e9a14bc27c873289b7012409f93c6898b171c9f844c3a12642642e78fb4889f13b475c4415836e1a6c23f43998eee0a4a197c3a501b907760ee88a284af095440a844f050107760ee86d304ae0e641838845108622a440a8829222e3d945e593a5065e105411b8de089831bb4462870a875716fc2de83aa89674fd4257c6f92d2110fe2f284ae83df16b431240e58b4a0f143d2843f269207bcb6a949914760392257c5e1069d11f61448ed087bf11f41ef449b9e663e7c0cf904888ff10b407a805088e7191c32b936f028111460d68a950d422a12173d557055a0b9c228446b82b604f2230c83706cd0ae6144824528163b4423c89610e3611b4b2b42878122092c23582b9050e3c2a15cc47308c202f415c830088d7133423c4463a84204c4085818e88a325e49fa4009801250221e9c0130f810f1e97d86b486ef04ec6184371802a47248a98b0086c73e147bf87091ee50d06b1a8c0c808f011c02741cd9fca3fd43c08ffa82830d8c5dc81cd02822eba0f9c5690f7907360f98bbb06de2e743b685bf08a22e440e68ba709e2442490041f3839a1d8c51a41cd86e207cc1a081cc86e316f42df8ba7226e2e720e6c1cd038605948c78b8286c705045d78363174e16f42588b910996196c87e8b9d0ed617149c38bb686c7) (q (ReplayFast.packedGroup 6 0x9bc3fd87e1100200d4a108f15018e270c0a8964d262a4024013802b13963a2403081a120b9018609b8d7326b214d429d90510eae018430d905e818f0e94365829b018e3a221a2d5752842546219ad54d014e3ddc04582c584223a22161c24508f90a669788ec4808301043808300852f1b0435b86af08da0742120c3811cd908f623780a884735a2c066421b834e58cc1da41d58a624cd20a6c003209e417c7108ac11fc905162328f0a82773e947e293ef1f99049e9168540811b16dc160400b800e013406e4007ab3e019c0df804d000e06244a782991d2a56042724007837e002c00782052b3e1dfc033808d009a0f849278407085e109c776800720a6417c7bb8e2104721c2400b4007840a0eec11b8115064a05141b3883710761f9431b80072ac104561028ebd1de2005c6f94067837e15d43bf8067267606fc0af817b03760234007804d1c0e081400581d5024a036c13b8115298621240938ebb1e6e54d4192940d08c1049ea619339040a002c09280351c0e01240a68d731dbe402409d8e571d12049c14d8b0924ea5cec526940520be30c4829414d84ee036c301837f1daa395c1a58e3906ca049c41d829b0e5d049670b8df31bfe375c7104115811a06ec09281bf0016045499d817d029907560df800b001e02340dd8125267605f40bd8115051e006c0a6c14d00b204ac7ae414d95160e6c5344067a67605f40df815f02f604540dd808d001e019cacf8125129e0f8492782d10952109cab7823d051e002c957845300b21e7c0674115837606fc1d1815d029a07540139449019a05f408a90d483ab253c10e414d837e0e8c0dd814d024e033404d8395009a15d4258924e829b06fc0ae93d1011a003c0268115029a04bc0054115a7a202340df804d0b920a5c0b883c5088a15d4927818928923ac46f384b1022905368128ed71e5a40b47ff814d064a4f9a0aec5ad037a2fd2092c04d02be21fc74c40e38b6e5f1a026c1bf02be013407a842b00a2013c9a0404d81c601342ba40e78b922fd4a15404d81ce057c007820501c6023428183a906ae1dfc1b981bb00a20b4420384271dda0574092804d2aae0eec1d8909b1d1a3b9c8b49089027618bc0ea4125840a0d5c788812482bb01441fc932e81cf038c2ba829b02be003c10280e3011a140c1d4835702ba0b0c073837300a2109c776812482bb038c14d815f001e0814046850307520d5c12081bb00a20b4411e84271d8e04961d8908d21363b9c024837681c7086c0e4815d0a060ea4005800f040a1c9c6cc908d21363a3408c80e3083208e405d8f4b0092003c1028125058a287471342c582f6555c795421b837606141b9934082bb06ec0ae815f030a02141b9857e830b211ca6b415d8536140c0af800f0e4e0ea41b6836926a608140ae80e700a20b442138b0b0a1608ac1628185066a4afc1a285050eaa0c4421c8a470436006c0448451103e38ca19ad4032d5106162138187030a0cd4ab792af2756006c81b450b884e3df49d1916712aa061c147801b255e55bc81b415d86d2057c007850307520b0c0dd82d1161605749d14503849e06ec1ae405380a6030400790a126ea36f40bc83a9138513fe747809487c71e5c1f144fd989200146b144fb839200b4b0d95b302be25cc39b42cb82f20b2a27cc7a1077219d433984f1836e06ec02844db86da0372258c67b085e0a9a257c2af233a51241d241a59eba43540d28f9088c7458c2238e610a05115e5338033063e29421ebc67d07ae4cca227d35116a90fbe0c68471031d0e0675285d31d450df6350805886e317fc227436b8dfa0fba1a3c5b711e5095e1c088f707363a1c9229120805f095c167834726a22394873836b06e206e41be81bf078e00bc1dc880b2eb6049a1bec1bf024618041e38f0686d74c0c1be8014868f095c167870d22c607ec01d955702fe270c8b192f52795095e12b827db00200ca12bc25705a66004574425784de1c0c1028f35001e09f41d287a704ae555c10880e9019a09ac1ca87410e920c3c491818c84af1c0c137820504fa000c1d3800f1e6a095c7eb934d0545095e1378257040a09f400183a5074e05b40b8818110560a8e1cf817284fb003c13e425784de095c278820504fb09f406e4281845a136a13ec703115603a4bad8d990a162b140e4893a84af13c41d28003040a09bc3818f3508c62ac41cf8173061e0d1c733880a83b3095437782d30d9a442cb3288ed0f5e09f440a91a911761cac3b581d905020a8c86d870f04ae57a445c95c285eb1bb401f42db86d62f6c1ff836b17b60bd416d817287ff0e74001436b86d60bd436b83ff184e05c42ee82970b5a21a43b0939a87ff3f1cbab436b86d62e8c7e383ff155a0254be880ce87ff0dac0b9888b22150dae22b801506d61a9c9a987c302e6309c7e384af07fe06b2257d4e909620e7c52e4457802a0dac58886f526065fac613436ba6060eaa17ac2f506d510560eb861286d706b4c008ba285eb0dac17a8aac86d72ab417c84ae85eb0bd422b8c3485eb0be49b781f5082a317c1b582f488af12d419088ed10ca115c26680ce88af0f44309845703ae4922278c00f0409097697a97a325e5085e859821704ba4302273cb9f1e0d10fe4d98395032609ac05f43b1a09652ec7a541db8eae18ec98a8628838302dcc0a404396fa60040218bcf179a) (ReplayFast.packedGroup 6 0x47f2044c00f00e23e5c00182791c120184119895d0c3202247e4409da8421d4a044c18303163dac2118ec480e30184001809d064601040cd80b3011201c41bc814902ca05c40608a63074229ac3b7880d27f256aa060c041013a066c0598089018201c61088061074e003c1679603074a0ba4157807081830274001827b04f202240608061064602cc0cd823300820e8c0b881d502a22cdc43787632f6907560d5821100c20524001800f02e60d9c01688371e6a1f940988299129a45b40c18f5c82a302240b88a0902a10226257808882a31da41d18003013a09ec030832301662b3c8e69766818302740079421018202240c084288183508403080030646003c1578efd095e0e940e2821102fe0de44a6827907422fa40a840b3874e0cfc18781d5074a0e9c19e819b013a0184001800f056a02cc0bb942102fe101c06041d5874e5eba060c619046600e40a487cb00022532038c6190466000c1918039029201c46168db1233e16dc426837d01820e82038c61902ca01c43db95e1127a042c80d9359081a405a038c00300b21dbc1918149069207540da965f0b6e23dc88e81df1b720e14539869700e1077e001832303be2d2413d8071897a01c20eac23306461ff43ff88031072217c1b3947106fa42b2044c19b00c2000c04e8041001e022417783a3056a186405992e71fae50840c6818f03aa101c0bb8155069e0b04a1882c51a850756119832300720524616919f13ca16dc060c27b277502ce15a83a7001e025c19e4089874e0e9422381e7001e02240c68097a8423f5a044c08900c2000c04e832303ce0e94a2487a704660524020800f1e16161419680b31cb63f5ca108217031e3af47c585a908ee025c7c480fb13ba550a059c1e7001e3f5c1d2806100060274191808900823c2c19694490b0a079c3d3819b0466003ca108217031e16a404b8317072a02cc162886f16c24b9c1a697568167075449e9630812f003c09891911e6a00b449487748113018404e83a506f2066c0078089018202cc07780968167003c030809d03360e941bc8089018209ac1ca87490e8200940f38fd70f4e0184001809d064601040078217026246447348f8d077a2c340b9409780c20274007819b074a0de404480c10166025c13583950e8200940f386190f4e01047eb8217026246440418f3516f257d4b278ec1185a0b160cc82408183000c0c682c5284209e406041e7874a0de40cd80610006027400780e912ba033404482c504f238040c681972842079a0cdc0d9066a08444ae88cb1c02125c0cd8e308687502c11f82a912c23b4219ac00f246a010486580d3194a074c10b8fd7030610a210bc3a3281650840f2838b07d6258479a41e5801e0fbc0c7847906a62ac4a1841d3a81632941d29603056e0aac5648ab9004a024c7eb8e5b284204c40cd818f256a3aaa060cdff032e3802000c803250a0c8c13c8001014d02760308003074e003c0e98fd50096030417782b5013a39d40ce82171e3e020c0a781551d9607947fa8037064a042c79781a127de3fe47fd853b26b257c4198c2e5104103060e98fd500c24e5402083a5066a0bfc1a18e750662003c060802d00c2010400194211d960c940b981e52b063fd427e8b0c83cb079473a43438e06012c69b821112ba2d1c0668f6d1c223fcc0128197006a3c7c44391911fe90cd679a82171cea03a410880cd1eda00940cb81311e3d085e0ce8f1f07d607960cc8f6c83a701041578efd00560794a2482111cea074c79a81310661074e1578efd03ca51241088e7503a600ac11f8223005a34dc0ce81a11e3e3fe409b92cf0a764d643ab8ad10ebd079615783a4818f2a5c0b9409d81a6085c4ae8e748083018400183a7001e09bc17982e305f24e5c1bc825f0082186402d809d0292034c0ef81e51dfa12bc01583351d960c941f992ed01fa213c40688ad1e3e1f6c3fe91910262031c0da8ff50106060c2e585d31215079600181e5064a3b2c19ad4210663067478f41e59faa4e54069814904be0de41378003074222b4426884f101a20e43ed87fd06c2031c0cc81b506963db42e58f1f07d6560c0c1834283bf000c01c832304660e844268839100a36c41b3815103ca4f74203877f0cba0714305868f29ba408a04ec0031cea0c8c1d0884d100a05449ee81c529ba39ea02dc0031f2e0c8c1d0884d100a05449ee81c529ba3e6a020d39704be0e9c3d3837905f20bdc17182f304de0184001800f042203344ae8395095e01040128089013a4e548e181df00b6085c19183a1031a2134a108839100a0d849ee954501b2385a10bcf9701b238420efd39503be0b147cb8f6d1c223f5401a804b02921d243a0819703363c7c7fc87cb092e5b7c8c8813118ba14e4b708216858b0c8c1d0884d109e20143ed93dd014e385a0efd285101a029c1d083231c210546191823303bd031e73a929b1c2101861d380611c42003c7d2895d1d1206647bb83a700c238840c1905a80c30e9c6b9800f1f4a01840638151127a3b3c82d84971d1206647bb848b092a0b141c583eb12c24ad436142c5801e0e9c76781511f4a416c6b984971d1206647bb8591092a031c3b8871b256a0faa0a8cfa520ba0cc40d082c480c30e9c0078061018f3cdc7d291cb032e08447bb4061874e000c0078fa501b20d140da87fd250a0cd413c8fe5048a))) (q (ReplayFast.packedGroup 6 0xa5411386191c9e022c05387d90fba4a1442587fd036a172c02581cb1e5208b46d88407027a0e941bc92ed1d76056c05a849500e1012e0018061001e0004020828b19ca0bdc1718295044e3f5c1448dff04de3c6406c8e4f0116029c3ec87e700b601640258031088628ea02dc0fb020a558475d404b801e01849bf8f19000201041448dff01b209bc1458ce505ee0b8c14a82271c9e022c05392850ffa06d43ee884b0fb2186401a8003009636c4203813d074a0de49768ebb02b6125405a4059801e01849bf8f19000201041448dff01b209bc1458ce505ee0b8c14a82271c9e022c05392850ffa06d42e587d91fae186401a82f9074e009c04f804b1b62101c09e83a502ea128424a8e030b920acc2a78330809708ec1168f6105663ca2020c001048a01640208ce501120184020805f1e5208b4025800f1e32016c6ff80d9006a4dfc72780630f964a8494295e9089a172c7eb93cb242e3d72031c059074a003c7eb93cb00823c6402d8dff01b20164030937f000209141d3838b01864a143fe81b501664f8c03184bd05fe0302059c0f70165030e0078fd707160104727805b1bfe016400083a72bd202cc00793cb01ee0bfc9f184b7018322547ae40b3a7963394122830100c63d5c2458960811303a418080cd03fe009c9bd405f80020164a40404180b20004a408061008208b400795e100c2010411680590476408c0008245001e03a4180885301110106020800f00c200040598add00be0d2c0cb95e104223dc202fc00f00c24dfc00080b3238e0c6c1b0883d165e009c1d38edd0082012402c805b048a06740608301019a101402f9235129a3a9438d8035090a4f8a060c00f01d212ec7eb40b38082016400780610002091400180b31e6a2ac473380c1022206747eb84bb053103061a594812bc102ce02c800f00c2000417f86db00be0d2ca4080899a9607fcaf0405f8082012402c805b001e01849bf80030222017c91a808910de06744a68299006a1014ac48ea50482106cb13938a8113000c1cf803280bf0bfc108819719fa07fa020c05900b6003c030937f000209141d38d1d0072017c07483010082022436d81fe811303a400791c715ba2cbc18d8f9b004e0714a218360808308b40208add1f35017e007800100c2017c11694811f35017e0078e09006a48d402f8fc11cda022c024800100c2000c0888ec501123f34059840b08223ef47dc83bf283502ce01a87cb2b124a1418d95b51ce63ee2044c00f1f823824736808b246a00d40008061074e191c20c92bb234256243ec8631063657a4ada84052c9a11347dc8ab12545017e0248001048a018400183a7001e03dcb1383011f9a08ec0888ec5080a3f14318841b2341016602d800f00c24dfc0008003074e0a6c17682ef07460adc15582af056a017c04480b3007238247cd8e6d00b208b418d83611c0a20d2059d23526fe06746f681331cf600d402c822d06364f2c1b08281106a1f543b2848f042a0fa47504089a46a18649bf8f191c9e37fc6728f29006a08b49e5890300e2172c2f381b51eb21ffc40089e92aee3d4c7a6830b077e588a038c40719ca123c2748f5308ba10247a6405f801e016c15a82af05da0a6c030937f000209141d3805f1c9e37fc7948f57045a240c031c407082e106420880511eb24e2c7a6815b0c3a303a02fc00f00b60ad491a8619055e0e8c17782ed053601849bf8001048a000c1d3805f007238247cd8e6d00b200d4728822d063645b4ac48ec5080e0c7202fc619033a37b40998e7b1d4600d405d8059045a0c6cac484bd10dd016e4ae805b0306003c214405b801e3f5a02bd6270571010611d822d1f9a3e6c33386ea80734c04aa2400180c2000c1d3800f008201c468e8f97064608cc044805f00c60004704805b1d8a00e40598f1901fa5114aa2823f055e3bf4154822306863b4401386f71f8205142088fb88073003c03883a700c2022402f80630002382402b80031f2e0c8c01c8d1d1f8a04ec20b8413081a3f047dc8fbd052e0efca20830a816701840078071074e016c020808900be018c0008e0901de101c68e81552b0605dc02881e5049a3f0420c8fcc80b7003c03883a700c2022402f80630002382402d817f12ba40647eb405b801e01c41d380610112017c03180011c1203bc203833f0622537402d95450166047c126805080b7003c03883a700c2022402f8063000238240778057080e000c7cb8323007256a40a78051049a3f3409d840f0a623ef2000cf970466000c1918279000220dc1b083670d42016a044c00f00e20e9c044833f067a0c44a6e80c128425512060c00f00e20e9c044833f062253747cd804b0eaa0cf4b7680611f2e08cc001832300720104019811f04f2382407780b3049a028451b825300a23f04523842f1cda3f1406b9118816701c40078003074e010419f830f067a3e5c019831129ba3e6ca3f806104660c8c7e688c701660d84a10937e8167071c41a88370faa200c109820f122a1bcc01f8b8881130184001800f00e23e5c1918041074e0b3c0448a6300b61dbc1bc837d018e00b453986c923a2191c3d083a7001e0e9417682e9055e211c99a954481130224001839d001e01c47cb82791c1209ec03083231a3a01041d3895d1cda035c7e080b30746085c1a1954501862b2a059c2cf00b2580c85686ed237e) (q (ReplayFast.packedGroup 6 0x451cbd993af2ece3104396858080b328a402b8b6d06da01245f58bb30af21dbc1848abd21fe47e417193492cb6310427582d718261054629405780922fac2e08bb28093015c609863511ca439c1bc8049188210dc8708bb280af0cb4620804991322eca010c36d2c220084a1d40418ada1ca201bce190002480a01ac0c909ae23d2016c3750496000400782ed234a05dc043806f0e821d242168798805700d4000800f005600b401b84cd007308a45144035806e00d4913402b808200dc17f8001001e037401584df0b5217f4b5e8556805700dc016800f145215d442e85a70b92127426e802a806f00dc016803914520be417782ff0002003c02494d92c66015c90b8143080a422a02bc2ef009258cc01b802d007228a417c800f00ae358c2028fbe80af17cc2d540498002003c0d38037005a00e451480490b56015a024c037005a00e45148001001e08a42e38574806f00dc269806a806f00dc000800f076600b401c8a2905fe020c1cb85ab0f4a016201cc2fd007200dc02440398002037417e82ff088200d40b082d11d4e00e43008c2880730be40078d6300721012024c0490b5d016623c80590286130a02cc2fd100d00e617c800f0071015e00782f91ac6260c2028039a7ea00e2025d5570321012600080dd05f2003c0ac84fc8083148405540398b2e064201bc001001e18441d9403585fa0bfc000835d01b900ae1778001001e086c17e82ff01ba0a0c152402793860e92012c3550a39004e15180c6802315a42e289a680130f140b888950bb900060048001074e004410889cb004e009404d86cb284204dc3d389c3072a593414581cf12ee39f2008c00100124c040308003074e003c30c802b0026010400883a5006a0464ac1828527a50046007800300c2002400093010c3200ac0208013074e0044a1083a5138600dca2492b1031900de0018061001e0024a108ec5064a0e9c01b86190002042c01c935900b2015c91a813a807300241f5807b074a3cbc000930123ce00e414482c31c2a536201cc00300c2003c00494211d8a0c941d389c3006e18640008245246a0f7c01c813b238e1c8c1184011801e000c030800900024c0430c802b0082004c1d3814901a606640d08011006e045c192804b00924fbc11692e70f6e408c02cc0090216000498083a7001e0e941f58f2f1dc64b3c9ac89c30716020c29d875700ae26d430d83df238e1c8c24386fd2389012e08b8001001209141d38f8d21a2042c1d283eb26b2270c03d805700960f7a02bc3a502da0b0c4d2900080970e943009217012a269418040118012012c00894211de5012e030800900024c0411694211da9004601581a10332034c0308149001e000c004800126021864020801300223af477c810b074a0fac79793590a263bbc206804b1c9206d2025c38b02723bdc2458961092a3cd495a88c8808334746a5814901a606640d0822d19fa3754ace8dc70092330c0c08dce802700ac30c800100124c040308003074e003c1719421006a131c0098d1d1a96330c6e380d3045a012201ac15523224d340204013800209141d382e30012508478a860b05de0a6c015930100c2003c01a8ec51daa3bcc0cc81a1045a3af477c83eb1e5e14e429d80830a263bbcaf8840d05ca1a3477d862f0f02004c45b8660806b003c004942100c2131c01582ef05c60adc1558035000209141d38f1507460a6c30c9301006e012c7e2901b033206841168f8d21a20fac79785390a76020c28990b52be20b9434690d3081e0f4a025c003064a00dca1084c70c324fbc01c8049045a4b9c3db90231e5e14ec30b861b1501012619280490abe15641044049806e12449504039806e04ec30e97b8806b508406980d7246a3f0455c8917004a358c0988353236500ae0008009048a018400183a7001e39b4652803500560e8ca108f151c720c940248ea5007248d40e990ca8093055408c934d0eb2044a015c061000200240078e6d006a32941228003074e0124a1083a51e2a38e44e183252c9a00e401591911d49012691a805721950106015964c807300dc30c93ef1d5a1874a7c403580c2003c73681490c3200240008245000609bc17182f7051248d46f694811cf608b401a8ea1258e3a94a108e39064a4974a06855f08c100d6030800105c6520473d822d051237b4007923505f209bc73681490006004471c8325281a20dc30c925d06ce103c204877f1d5a503c74f4011a8420026000824500c2000c1d3800f008209bc17182f705120a2c02582950022067401c8227001248d44a6938b290208ec01a804926fe5784099811105320164750805b1d4a106c62a405b82b60b4202cc035284e20443ec9264807332941088d0a8013012c008819d001e010417b82e3052a0004145828904de01849bf8003074e089c91a894d29025784099822d02220a6402d805f1d4a3a8411680350092103428c827f1b620022008c00f00820bdc171829500960004145828904de01849bf824500060e9c68e80391c12089c01a92351cda022c05387d910aa1f9c3f8916d1d8a01647e6805b1f8a018c096801100be3ef420689e907e208b431686eb1f35018e68e92ff00bf12843d8405b885e11aa02cc04904764aeca1a8fc106c63f12025c00f1e32000402082891bfe036401a8ce5050a0a2c17c82f705c609bc030937f0006) (ReplayFast.packedGroup 6 0x9cc13b8b7f143206a46fa40a987520414088804f01fa03fc51493cb092602a49779654815328a41d480010b561e940548295025a0adc3af855d031a0be494685b7295508fe77880e483cb0794072823f2bcd08f6a61828f24e254720a1c143015103de21680eb047a048201ac4450e021eb42dc8035009e06fc19d843d2b9a5d3407b42f1a18a47f215ac2f10569053e0a7936e85e30bc49c042f989ea5fd4a5b40e392121722066c03107ea12ac30480cc8013038c00440d781ae0022178c4fb00110bbe1f1800880a7014c004402b80560022175c70311550b9e381861485cb1c0c22741c1838200220a5c14b0011032e065800885b334a400442d78e06269a163c89b00110b161e08008813b027400442c38672002215cc91d00110ade178800883ff07fc00442b58cf20022159c70306a50abe49380088557197c004409b81360022154c90700110a8e1638008852f1c0c4a4429587b20022145c50f001106be0d7800880d701ac00442899102002202cc70300b102b60568008850f2294004428596ea0022141d09f00110a06850800884ff0cac004427b8e064d8a13cc7670011099e252800884c746140044261ac7e002212ccc5f0011094e59d8008849f6054004424d96460022123c8cd00110916a44800884871fb400442418fae002211fd679001108ee17580088467586c0044231ad220022116c7031e7508a63819404844f1c0c94b42238e06483a10dc70324d5085e3818f34842b1c0c5bd42138dd20022108c70321dd022e0458008841f1c0cb4e4209aed200220f7c703138d07a6517800883cf198c004407380e600220f2d7450011077e5c2800883b7312400441d5a8fa00220e9c62b0011027e04f8008839f30fc00441b5938200220d6d693001106764bc800883371c0ca844199aa0e00220bbc70328b505d638189aa82c73c74004415b85f600220acc92f0011055641f800882a31d2c004414f8cce00220a4c67100110516337800882871c5c004413b8df6002209cc6f9001104de36f800882671b74004412d8db60022095c6810011048638184e88233138c004411789be0022088c4d900110416269800881ff133400440fd89aa002207dc4dd001103de38186e681df1c9400440e58e4e0022071c2e7096503862ca8a590e8a2a6a06cd6d92ff6048206bc02b2ea1034e1fe8544818f031c2de80d30b7a60047908ade81a716dcbc68b12818f0eac98180e2818706fc0d340c1862a099a05dc7a70726323c35789e2816b127c251816902da1e9c3aa8315071a00c40ca8143127e11d41e540b386f20df2055c15904c5029e0778286813f00ac4f6401186de004204ec42b083d026e0158944811700ac5174089849e0d72041c44901c101ae01582d880c3076c7ed405b827e202202ccbab1e5d015e2de889f13f101260df80890881002600480490b6e1a7c2aa8a050176597c3b7830927ae23dc8fc86910daa4874276914502ca015c5b28b5d28c6113a02bc049017600242db8a0527ae1a448a281650ede0c248fc84ed0daa1a840d685790aaa015c02c86692cb64dbc1308ac7160a191c07f4059a6ce2ad4a318aaa80af1b3c619824328c6311a004c0bb0092172c02b80090caa0162020c7790eb203743ce95cd0002010202cc0490ede4f5cbfc86d70daa1b3c55a8c0b09fe311a004c00900af01242db965f0ede23e4bfc939b24ae2f8c36a853f00865f345ec4049809202ec030806a8093016402480bb00d6015c02d8433010610d42a581bf07f6022626b84d1010f013c02f4083806e2d92038c24708fe1afa02cc04900d602ec095805700b206fc014805f29763ce202cc0bb0d76016c035805917c604ac2768057086601241cf8ab5037e06e40149385026e2c6466c86f5079d01ae05d805700b63094024843309de21b40d686bb006e2d72031c17900bd016e004805a80c3598c0d6405b80ae016c5ec84ed03d2012405d876f277223e492b934b035a00dc5a4937d12fa147492c8bee80b701240df80bb0d4206b401b805b108646f447888ff00c213b492386991d71018602b80492622018a02dc04901761a840d68037037e169402b934f00b620b40308b5d07365bd40d9406186121dbc095835106ae017a02dc04901761a840d68037037e16943b78057243a016c031809d00c1018e5ae80cf07361eca02dc0bb0ede016c02b948b00c22c3c9a48aaa80c30c24276812b19c2233a02dc04900b601842d285bf0b865c440b2830d0175018602d82590dea012403085ad0b4a5c440b291450175018602d805700c2209c555406180b61bd402b804904ae1eec5ae88f7243a18d407280ce80b7015c02d800917b1016e02485c300925bcc25f88f7243a0a6c02485a5260618d45e69311099605eca70942d29f9015e05d8899009206fc89b805b0f4e015c0e4939326a60c3c0d68b191f5623dc90e8635181616a42e289590a5e484a02bc05b009244dc05d8057035a2d94182876f23f21cc40b18ab5012a302c36a831f277607bc58c405780ae012202fc3b90002037202dc049226e06fc00886b880b30e6c8a84057837e0042024c04917d628a402b8b6d00b22c8402d8f4106061d545d9876f063e527c87f8c1302ca2e84620405b80922fac4138abd0dea09640eb81f518a617fc36783210c2643c447688e518260f3445e920d21ce)))) (q (q (ReplayFast.packedGroup 6 0x423c1d1801b2412492c35b81bf00d2163c0008205008213e401c404185a609f201cc647037606242d3870704224a3c52f402d8036003403481872c25006e0df800d0b92176400283a9037e172400694490002006c2d58189029601048ba8359040a007e383827c803700140df85c90ef200341d187a70036057c4a187911246064caab800d12e1006e0df800d000a0ea41d1867b072a052c3d386af0d6e2ddc2e487790cf658448ab94490c46153c10a801b284225c200dc193087e006c236977080371b0435797e10d7d00360df800507460ea40bc8027003606ac0b6803102f606dca7084e107160e2400087a70732089400687a11d2a019c2b689730e52455c43c83fd0ca6094418c82a110b207f2006c01b000a0e8c0d5816d00620e641128055075205e4013817b02e213841c5838900021e9c11e800d0b921de41038919003d003600d800507460ea40bc8027211e05ec0dd817d09c20e2400087a7005a02cc003800d123100b65bf80790065006e0bc802d000a0e8c1d4802702ca00040b8817d02f60a3c083801b14d6294402b8a6c805b00141d183a9038a5384270877f0002072c0be817b040a00b401c8e1f1d0a401472b9044805b37ec0168f38807308dc09f80391da60dfc8064039853a203a016ce4b1cae3c92002c005300a012a002c0050769007e10380d2800b00e4002804b005653bc00f93531b7a082cb19826b005a2304ba5808c803f01bc036802b0096018c01c8005009605c400f85c90ef2192ca77820700de3bf42a78169006200ac17982f701ba01640c280d2803f01bc036802b0096007cac1802d0106456a037c06d000a53bc01c932905d21d5418b864b018209943808055059a05d431c914b02ee0f2a036d4ef0056012c04a81ef01d258ccb26874f0d5a012c04c932901820c5c3aa829b29de00e43bf800500da1894797815d1e8e404c7f781c7101e024c24d406d809605c43808005094617241e5807d016900e6002804b00da003c06e92f5054a092c1ea9633092e4d4ca6b803880db012cc0283b4800b5d4406b81bf000a011c17982f700de028414b400580960014b1980d7037e018e0168ac4800b0014ba8404b80c6012c30080c28097018c0368f2b243206fc025406d80c650842014063a6ae304488187a72432192c1c8839301820c5c35b807b036e492c08788bf00c601b42e4887907fa21ec15e80d880c7440c03d800f03124d5c1c883930d5e30443a0864b0182018c1df96951bca09d401981871be24864925810f1cfe1f3c45f81b703761d241498879091e43ac0058e93015a38fc39e8cdf082e0e0c388882505c21e2411a8e1280c701ec90c864b24960e4c36086b7095a0e4c35b86c12432192c03d924b07221d5406083cb014e06ec1138062814f11a4256407b87261b0435b86af07220c5c3aa864b0182486488187a7034e029c05d818d2aae323c098935900f60f2c23b8a4081770e4c35b9219284202ec1da40a78322063caab895280c7037401580eb076900b697a83eb042e0eba002c00f00be00140b7802c800b003c02f80cd05d24d4c13287a729ae00142fe8063014e0652066d21905da4d4c0c08817005a4a9a03ec2650f4e119403e4093809e2384066407d8126099405f8f0b27ea01f4a778ca882ef1c0413287a704c60b2425682a1043502d6a77921902d205b4994874926a602d4018820728425ab4069417580625c1c11041498e1208120a2c21f1c41050e72380e4814300048ad805f0e821d241ba80a10f3100d60df844505aa169401a85c32ef6017a095d633003d00d60df85c3025603f416b85730256132c07e84d723c61cfc3a3838f037e134498185c3009e00d41d283b6825706fc7864127b0020814169803282430a8c095823a823b05240a280508217010c18391da81ef00ac07240eb875a0b1a00fc01f053d036606c81928167150c05940df874608e2017c3a3005d02ce2d696110b31007e00f8e4503423c3a056c31304cd02561719632811b2fd42e4829e81073cbca7791970c960c5c1fe803080c75d4406e800f04ba2b12023c25f06f209bc0dc80470636458c6de96fb061e05b49a980011346118ca408003040a0e84426884f0fce208c03183a91cc2020caab95e105320b7434a8e4e8107097c6de83a9000245d423196fb1d1e07ecb91860104e1018e031882a808f020c023825f04a602542d58a290b6e011c04687a704be070409b81ff049e00ac0dc8139049a02b40e9844302f605fc9f58245016656bcac18cb8816700ac142408d826e1d3a041c2b9008f011c041854722060594c0085951759020e1d18001005e0812023d3512eca239200ed421031e042cb4f4013811a0ea400982b31cbd004e1d4801327960db4046800107523c1c1ba96d90ff20dcc2498499091a03acbca858904f605dc023869d05360e8c15f8e3700fe101c79181831be20814001822b003a2094137827701460b0200ec0db01be3822009c08d07523c1c51493cb09ce124c24c8099057e02ccb288013084a10ac26492a7024e02a47ef877d0f4a164c041801c802703ac001800104d20484b9d80128167496c21681751fbe19143a180f6815316ac7ef408d822204141348111020a013c1d480a90e8606a40a18003027209e424980fd09ce004e1d182bf2ca2004c059808d023906a61d493ca81ff) (q (ReplayFast.packedGroup 6 0x56f4a384043805e01060b8870d0bb900ee376802f0db216b42db8c4d0b7e033c01d9801171900ee0b8803505be133c5144039805604e4118815b055e09e4027821304b100be01780430072170401d91fd11ee4874172403b805e010c01c85c100822d4435081730ede00ec0b18073019e0f9c2d990e111f2495c8a6403b805e010c01c85c100762d3c22287a516a61bc48a18a6704a606d4b738acd041a0e9480a4041805e010c01c85c1007600d45a7403b805e00e43b7810b21fd00e60178043166600e434f8b8e8073080c01a8b8c805f00bc01c8b8f00760d7c003403b805e00e45c780430076146c81b403b805e2e5c3b18039171e00ec3648473102500ee0178b970ec600ec46c88d7243a439cbb38adb03aa0c840a0403b805e2e5c3b18039171e24e409b802f00722e3c021803b04b627242aa8340807700bc9b78141172e1d8c22c8ada807300bc021803900565c6c0018289073a110414080e5006607040444039806e010c01c83ff206d00e6364802f006e2e5c3b18989131a0c6c23987ab098247442b081e2805f1dbc01788e3239100be0178037008600acb8d828908820a040728089038215e481b402f80861a843b785793002001c5148aa30b6e4e6c19b86cf2382306cb2d814f26de2c1c99e8c1e800f00acad984db056a084c0039306805b091c02f40278266120a011c05f04664bba00fc3a30009006e5108002802f001400083a30752005c00d82050006007c27094e102f605e407f80231d5641747188f5f1df23fe406a805a804706fc00f8171000a000400d800d008e007c0bd801707465384001820509c203fc1d4844702f244fc0be8106803f00340238017000a0ea400d85dd037e007c0118189074600e2011c001040a1c1c4fa85b72eb9006e0df801b02f2007e0c39421002e069200dc017037a00141d183a9004e005c00680470002006c0be9449211e06244fa804b024e031a00dc005000208141d183a9004e520400b800d008e000c01d84e102f604bc092827701e644fa00bc00d008e00141d4800107461e9c00b838b09c253840bd817d02f2009c00d8285033a04b400f9481291e3ff41028003024a09dc0688ea8803f011c020401b800a0e8c1d4801702f206fc0b885c9036e06ec0be800d008e05eca7084e10716059400087a700060814017801b0e0e007c0428023096a1254245822d0d861b84a3081c28047172400f82050e0e4d0407081432ee210ec241946b05cd007e102870700a20fdc011896d283a038200dc2050b92520470387630036007c028802388fe10ac086401f892a122c361848f03ae0214124822d089a1b841508eed1c5e036c13b80af03861f6432b947b205627a485e401b840a006c12492e51c66545c11f8e571bae3a2200dc05107ee25b4a0e873501c1005e00283a900020e8c00b94811c0e06dc0dd81bf28920034023801b003e00b4025802303ee021411681428097014c16c812d03f900b600181bf075200040c38189004e07dc0fe8085005a04b416c402d840a08b45548e33022a2654abc401f800a0e8c0068047002e06ec0db81bf00360ea4000820528920554017802303ee02142bf8a29003e0432011c00503760ea418780231386037c0c38970803751248478489061e01c49ba4017801a00141d48447036e06fc1d194490036188c0009653145200b402581870312081475b80031586005c2ad8172802f051400b8f7706463db2025c447008e0554020c2050006416c7fb82730646115a016c00d000a06fc514801b0c8e16b400082050c9e00ba00fc1870312156c561401b80364f4400580050752111c006804700020e8c0168041040a000c01781cd04e600cc00f835b06524eb476f924b02ae051a020c0e501ea06dc0828050805b006c00294490b5a0ea400083a304a20804112802d03d203941ca8749091e077a016c00b000a0ea4223800d008e00041028003005e073413980330ed2007c1ad8a49252a0cda00fd66314d1006e00283a9289200041d1801b0122094200dc02d036e06ec00f805100360e543aa831725f6046a00dc00d000a0ea40db81bb00a2101c00083a3289208747fe802d037e28a400f80470f4e1abc35b826b070e07a40b3801b16ee081c3af841d084a39e410283db0a8a2aa4852802f017e508404785631a9a38cc383826c805b003400283a9088e06fc51481bb003e5124023800107461ce43a4853b0ef60e5406f82250d5e07a4128820f000608149d6802f039a09cc19180330386294443e8a70803f00141d49449001a00041d185e902be108449e852b003e0944bc18224803f057c00283a9088e5124006804700020e8c3d38729043a08cc213842b0006545c10292e500360e543a0862912463bc46eb93ad2aae053200dc6af070e059c313875e801b001400694490752006c153839504be3a543d0800727aa1e9c3bc915703fa00042b683a30e5209449db96e68037003400283a9037606dc00d830f2c26117c03285d903f259bc00581028037007c006801b037606dc00283a9037e0e8c01d94210082002c016867b01bd01063d3877910821e44491403b832600e6aab8128805b02049e881a2803f003400d80050752052c000803b28920e8c0c38189004e0814847801e8037003400d9105000a00341d4814b000a0034a24802d0752002c33d839504be) (ReplayFast.packedGroup 6 0x3400a8bdd003e1e9c016804704be06e400b8005000200c409b8021050a0f1c0b54031801a60045d2402d805e003400a8bdd003e2c4c37a8ba5004a2abc12a807716c260040314021804a182c003802c802b00340108379007a00c400a85c100ca2d8201ec4ef26e60086006982d17490036012800d007a00fc0108b9b0eda0ac2010c025007e00840068061269d0086010800d06f200fc18d82c110ea00ca01fca29004200f40068025007e001c020803305e22a9a020ca29007e001c17a800c807f008401e800d004a2ce45ad8a6d00ba4d3a010c03f007a002c01086e5005e28a41b680250082191c20a8fc28083223c01240218042010c2d3800d06f200f401f8605001600940208a2906da182c02581d7257e0cf47e183a5059652341ee404ba1e20092010c03d007e002c514836d137a16ec0104043807a002c01f8a2906da26f42dd802100fd00fe012803f00830f341e897b3005d00fe01e80250c1600fc2d397b323ea02f42648043078601fc97482ac807f00bc012803d001a000c31a839b11d62d6c1b88b38807b00f401f8a29300200e201eca2900822ce4003980b0079010601286cf001a2404006839b2f1206ca01fc00d06f6009401f804113362ce401981dd290901060068379007e0b0443a403f801a28a40e4800701f20c0cbfe827c801b28a4012860b007e007c0b8832d0bba00bc1e880410056001c15b800d00be171c00d94bb048624b407295570f261e34055818c807f00945c0876f007e012c02991fd11f225f4be684ed17a5014e025802b02a9012e025802f007e00944dc805180722a3a025d801170100fe5c08065168900960128a288063378c5ee402580a2019c01f86e3004a097c0dc800d000a0004148947903d602dc058803107ae021a012c04b004a141c01e40258096009459c8b45061247f447c8b5b167200fc32d8b610f4a1114276913926ba0dac5b54025804a08bc5cd4025807e1b8c32d805309da0092029c25b13922fd412b8bdc804b1db401f804b06d653a41cd8053004a2e0201fc03f3002012a01fc04b0efe00cc00c8b39007e007c0ec8ae0807f012c376803f1701019e0288b690282600403380390385019e0338c3d0af2442c5f388e5003e439c6fb8b1c80cf00e40e1857922162f9c472801f02e217748738b1d0b5a482a028c05102820196c00800680a3019400386ed00da01441b689bd00d2236c76d800b189a100429485252f7e019a036c1ed06223d02034c03d000d019e5578ba522862f72032c36d000e07243d3830f007a236c76d852f001501461b681f526de07c419e867d023e014409e845480c7001c5144061a28e246a02dd8110c69015e082811104d101560aa802e80a75b0c080403db0025b945d840298036017a005c01b0016017a00dc01b2b7603dc0148161009a10ac4ad85770bce364a014c161009a00a4215895b0aee179cacc8e5e8053006cadd80f68037006c01e8575009a00a201ec1610036256c02695bb0f1e1e5401e87a702a6001400091712a2e4ea40cf838902e250ac2f080e2807b006c062836d06e61e543c781610036256c02695bb2ab6109c02980550b4e02f4372803d2b22042424094e70792018202ac0530f2a1e3c00d804d0b561e940a9805500020b8c02b85910255015e000836d01561e940c683e5051a163c0e884a7191d01563c78795003616ac3d2815302c2256c02695bb00aa015ca154055809a058400d895b0f1e1e542d587a502a656eca8b819f22e1014e3ca878f02c2006c4ad804d2b76014c2d587a502a601548b895170432015e90b93a880ab006c02985ab0d9200bc0b08373229e0b444ad95bb059e0bac81e8003144212e4a3485ad0f45014eaad842702c2453c1b687950f1e006c4ad804d2b76169c83286c700a65644491818d02ca000c41991d50e3d014e2d3846701ce05841b982d1245e0baa00dc6ed00aa0dcc02b8161009a56ec029914f2ab6006c168842708565afc4e697050b5a238c9e4405386da013402980b90575015602b816106ae152cb2486210af6109c02a807511ae439cbf485ad2b95015602a857505b6016c32d803517c9016e16d805702c215ecab784272e5656ec9bc80bd07fe070c178803280ab5cac02b81612c9215ec213875b061e2e5402a405782c2015c2bd84272c9200bc02695bb255e016c302806327ea555c1718e4680c74e2c9f182a50291016e0b096ab00af01341b6805708960aea02bc0550002425a02ad5bb1c8d014e2b8804e803756ec2ba914f2ab61e3c215956f013a02f4463801b00060b041e280e680370bac00f801a808755bc92782ba807703f4072402f807600bc0218039008d010e01d802f002e010c029805500ae0a2c02f82c52eb601662188c2280af00bc029804302e22e3c54e8b51180a1dbc1cf83050b7a1a4a02ac053005e010c0b88165003e16dc02a889f15fa2a6cb308b4e80a700bc01d8052808700ec0178053007600bc00b80430516007c02b8aff14ae13dc56d4057807600bc00b80430516015c5c7803310ae2cca02bc02f002e00ec021828b23fe23e447b9257243a01642d5853f00ae177202cca9d22162d4202bc5c7019d0156017801f275e438456d404b827209fa021c02f002e06440c793f5012d00ee01d802f003e005c02186d90b5a16dc2de83ed180e30140f98047181a))) (q (q (ReplayFast.packedGroup 5 0xdcc006800704860444423801a800f0014008800700120dd4005813b0056000400c80e5050616ac2e38120801300141ba802b01920024027400d800a00441ba8373005606ec2788009820a0b0a003c00500220dcc1ba8007005600240dd8213001a0ea427882c3041210941208159005e1b5484b817d031216ac15485a1299e16b413a93d70065002600280110012000400c800f000e00ac0918431032a04e40f2400f800a0dd400381510f1a079c193962080130014008837306ea054401580090266169c1208287050a03943cb800e80130014004801106ea05442d580150f2e1e4c50a84c4802b001400485ab09ea00ac3bc801101ca082400a9217092e0784002802b01ca022c0a883a5072a0c5c3a083330f32112c0c64015800a13d40158024801300140158009002a0392012c5a102e2237a00ac0050022006c1214009800a00ac00883750036005409a800702a21e340f38327004a485c0888fd700120632012c0050002044424e4015800a0552008c011002a017c002817d02960cba00ac005002200ac02f81b70376084c0be800b05861e8461c83e0802300440768000802300142d6802b0002004407287a1096a152c00a82ab0ade017c0d88017074a002c01785d73032227200ac0050056004407287a107c200a2008c0050426017a007c00500021274b2a82410b55001e0028037000d002e002813b0266005407d8198800b0d7c0028001037e0044002800b00910016471800523fa1424a7f85bd006a2eb2002c70d004243540128021000a00042d58031005a003c23494ab030e5084783400f893a06dc0dd800f030e50ac4fa86b3295500c60108005007a00e48c68030807b4acca6d817d00be0584a99955d116500e64998f06806306dc0079653285500b60be849d00be4bd400983d4804b008400085a7005e12e4864897f004a44140c0955d295656e45de40258002002c1a385b505b500862db8000800b00042db80210002009401784b9219203c411490d1033642ac0528fcb2caa001498740258002008402f8025093a11c4b2a4025817a02e46ea8001011200944e6942b08f61d74111402582c213242bf40218312435200cc5cb0056001c1ba82c301ca57140dd8982802b04cc09d823b01960464077400d9d2a0134b0040058362062c71880a30ba213cc71440018002001401585bd001a249402a400d800a0034514801f0002001c015803902aa0064017876f0d763632006c001004a00145148007002a17fc5a28b811c461dbc22d88eb22160142002c705000300345d298010002003400a8bdd003e2c4c37a8ba50ede009436781cf155e018c99f8b608003) (ReplayFast.packedGroup 3 0x6bc323888f0385002600281b1035a12d42ed87c90f51001e002802b0006005c0dd81b70362055401786d5000204e400383ff0b6e016c25a80e5035e047428e88b127762fc2001c00500be002c0888057001200ac1da8155000e000c006800f0b8e441497a8012801f16ac0548497003a202a006c01f2f1a011c2d580590245000e002805f0016001c02b84b50056055401780030c6a239447790e70f8a003400f815d0d51003600081130736140401085d480170014004805f005605540178139000e00044c180ef093a06b4355812d242e1d7c15b8d43127601147eb819727ea46ba004c0050056008c003c0050022)) (q (ReplayFast.packedGroup 2 0x2c0008009000a026c2d4811703b609840038088801b00240058001000a5c6c14483bd013e01aa005c1bf00010026002802a800700140008003005600ea003c0050172009a001c001000a03f418d8441037e571402f4001800a00ac000813902aa00bc36a8003036206dc0dd80070b6e002402d84b501ca) (ReplayFast.packedGroup 1 0x5805f000a0004004803b000600340028001000e00bc1ab864705de05cc86e868a800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41823 : (runProg 6 (evenMask 217) (s41823,get4 s41823 0) p41823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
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
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h42 h46 h62 h63 h64 h78 h91 h94 h96 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s41823 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3472,Z7576,(R u1 Z4 1)⟩,⟨Z917,Z4606,Z917,Z917⟩,⟨Z1805,Z5676,Z1805,Z1805⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6778 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z171 68),Z3719,(R (R (R Z7767 u64 64) u94 94) u128 128),(R u68 Z171 68)⟩,⟨Z1100,(R Z5096 u91 91),Z1100,Z1100⟩,⟨Z1973,Z6018,Z1973,Z1973⟩,⟨Z2709,(R (R Z6981 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨(R u1 Z398 1),(R Z3914 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1231,Z5252,Z1231,Z1231⟩,⟨(R u42 Z2138 42),Z6298,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7180,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u78 Z685 78),Z4302,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5424 u91 91),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2310,(R Z6558 u94 94),Z2310,Z2310⟩,⟨Z3072,(R Z7365 u31 31),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3547,(R (R Z7631 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R Z967 u91 91),Z4652,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1853 68),Z5702,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2606,(R (R Z6838 u64 64) u128 128),Z2606,Z2606⟩⟩,⟨⟨(R u65 Z219 65),Z3763,Z7803,(R u65 Z219 65)⟩,⟨(R Z1151 u31 31),Z5134,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u103 Z2020 103),Z6094,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u53 Z2732 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z490 u106 106),Z4159,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1294,Z5294,Z1294,Z1294⟩,⟨Z2215,Z6354,Z2215,Z2215⟩,⟨(R Z2907 u128 128),Z7215,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4348 u91 91),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5477 u91 91),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2347,(R (R Z6626 u64 64) u128 128),Z2347,Z2347⟩,⟨(R Z3103 u128 128),Z7439,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3591,(R (R Z7686 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1004 68),Z4684,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1907 117),Z5819,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2662,Z6906,Z2662,Z2662⟩⟩,⟨⟨Z281,Z3806,Z7835,Z281⟩,⟨Z1175,Z5178,Z1175,Z1175⟩,⟨(R Z2052 u39 39),(R (R Z6166 u64 64) u128 128),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2751 117),Z7071,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4208,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1337 u94 94),Z5331,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2237,Z6426,Z2237,Z2237⟩,⟨(R u121 Z2934 121),(R Z7259 u31 31),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u96 Z803 96),Z4393,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u65 Z1692 65),(R Z5503 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2428,Z6678,Z2428,Z2428⟩,⟨Z3325,(R (R Z7478 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3647,(R (R Z7735 u31 31) u94 94),(R u4 Z155 4)⟩,⟨(R u117 Z1059 117),Z5070,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1954,Z5863,Z1954,Z1954⟩,⟨Z2690,(R Z6936 u94 94),Z2690,Z2690⟩⟩,⟨⟨(R u4 Z352 4),Z3866,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1208 u32 32),(R Z5215 u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2071,(R (R Z6229 u64 64) u128 128),Z2071,Z2071⟩,⟨(R u117 Z2785 117),(R Z7129 u94 94),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4256 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1415 u32 32),Z5390,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u42 Z2258 42),(R Z6498 u31 31),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z2999,(R (R Z7292 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z888,Z4490,Z888,Z888⟩,⟨(R Z1762 u106 106),Z5561,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2481,Z6718,Z2481,Z2481⟩,⟨Z3382,(R Z7518 u46 46),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3495,(R (R Z7587 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z928,Z4622,Z928,Z928⟩,⟨(R u4 Z1822 4),Z5682,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6792 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z175,Z3729,(R (R (R Z7781 u31 31) u64 64) u128 128),Z175⟩,⟨Z1114,Z5103,Z1114,Z1114⟩,⟨(R u103 Z2004 103),Z6034,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2715,(R (R Z6991 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨(R u65 Z422 65),Z4122,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),Z5277,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R Z6314 u31 31),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨Z2878,Z7189,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z693 78),(R Z4321 u91 91),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1485,(R Z5428 u91 91),Z1485,Z1485⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R (R Z6568 u64 64) u94 94) u128 128),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R (R Z3078 u58 58) u64 64),(R (R Z7376 u64 64) u128 128),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3566,(R (R Z7642 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u4 Z973 4),Z4661,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1860 68),Z5796,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2610,(R (R Z6873 u64 64) u128 128),Z2610,Z2610⟩⟩,⟨⟨(R Z250 u14 14),Z3780,(R (R (R Z7814 u46 46) u64 64) u128 128),(R Z250 u14 14)⟩,⟨Z1156,Z5159,Z1156,Z1156⟩,⟨(R u103 Z2024 103),Z6110,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2738 117),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u15 Z506 15),Z4166,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1305,Z5300,Z1305,Z1305⟩,⟨Z2220,Z6372,Z2220,Z2220⟩,⟨(R Z2911 u128 128),(R (R Z7226 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4354 u91 91),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u96 Z1638 96),(R Z5483 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u78 Z2389 78),(R Z6638 u46 46),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R Z7449 u46 46) u94 94),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3596,(R Z7702 u31 31),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1012 68),Z4709,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1914 117),Z5825,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2667,Z6910,Z2667,Z2667⟩⟩,⟨⟨(R u103 Z317 103),Z3829,(R (R Z7841 u64 64) u128 128),(R u103 Z317 103)⟩,⟨Z1179,Z5187,Z1179,Z1179⟩,⟨(R u103 Z2057 103),Z6178,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z7091 u46 46),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u4 Z563 4),Z4224,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1343,Z5336,Z1343,Z1343⟩,⟨Z2241,(R (R Z6446 u64 64) u128 128),Z2241,Z2241⟩,⟨(R u121 Z2938 121),(R Z7263 u31 31),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z817 1),Z4400,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),Z5526,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z6690 u46 46),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3341,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3690,(R (R Z7739 u31 31) u94 94),(R u68 Z159 68)⟩,⟨(R u117 Z1067 117),Z5079,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1961,Z5966,Z1961,Z1961⟩,⟨Z2694,(R Z6942 u46 46),Z2694,Z2694⟩⟩,⟨⟨(R u68 Z366 68),Z3875,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1213 96),(R Z5219 u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2082,Z6242,Z2082,Z2082⟩,⟨Z2806,Z7145,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z631 78),Z4266,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 Z1431 96),Z5397,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2274,Z6514,Z2274,Z2274⟩,⟨(R u57 Z3003 57),Z7304,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z895,Z4498,Z895,Z895⟩,⟨Z1773,Z5567,Z1773,Z1773⟩,⟨Z2487,Z6725,Z2487,Z2487⟩,⟨Z3417,(R (R Z7527 u46 46) u94 94),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3505,(R Z7597 u31 31),(R u1 Z16 1)⟩,⟨Z940,Z4630,Z940,Z940⟩,⟨(R u4 Z1831 4),Z5688,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2582 u58 58),(R (R Z6805 u64 64) u128 128),(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R u65 Z202 65),Z3737,(R Z7789 u31 31),(R u65 Z202 65)⟩,⟨(R Z1124 u94 94),Z5109,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u103 Z2009 103),Z6050,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 Z2721 53),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4130 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),Z5282,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),Z6326,(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨Z2891,Z7194,Z2891,Z2891⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4334 u91 91),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R Z1496 u94 94),(R Z5448 u91 91),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2325,(R Z6590 u31 31),Z2325,Z2325⟩,⟨Z3092,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3577,(R (R (R Z7659 u31 31) u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u4 Z982 4),Z4674,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1865,Z5802,Z1865,Z1865⟩,⟨Z2634,(R (R Z6882 u64 64) u128 128),Z2634,Z2634⟩⟩,⟨⟨(R u78 Z262 78),Z3787,(R (R Z7822 u64 64) u128 128),(R u78 Z262 78)⟩,⟨Z1161,Z5166,Z1161,Z1161⟩,⟨(R u103 Z2028 103),Z6126,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2742 117),Z7040,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4174,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1316,(R Z5313 u91 91),Z1316,Z1316⟩,⟨Z2224,Z6390,Z2224,Z2224⟩,⟨(R u57 Z2926 57),(R (R Z7237 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z758,(R Z4358 u91 91),Z758,Z758⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5489 u91 91),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u63 Z2404 63),(R (R Z6652 u64 64) u128 128),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R (R Z7457 u31 31) u46 46),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3603,(R (R Z7717 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1018,Z5057,Z1018,Z1018⟩,⟨Z1931,Z5838,Z1931,Z1931⟩,⟨Z2673,Z6917,Z2673,Z2673⟩⟩,⟨⟨(R u4 Z335 4),Z3837,(R (R Z7847 u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1185,Z5201,Z1185,Z1185⟩,⟨(R u103 Z2061 103),(R Z6194 u94 94),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2759 53),Z7099,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z577 68),Z4234,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1364 u31 31),Z5356,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u42 Z2245 42),Z6470,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u121 Z2942 121),Z7275,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4408,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u42 Z1729 42),Z5551,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2463,Z6702,Z2463,Z2463⟩,⟨Z3355,(R Z7491 u94 94),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3696,(R (R Z7750 u46 46) u94 94),(R u68 Z163 68)⟩,⟨Z1082,Z5083,Z1082,Z1082⟩,⟨Z1965,Z5982,Z1965,Z1965⟩,⟨Z2699,Z6947,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z373 68),Z3879,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1218,Z5228,Z1218,Z1218⟩,⟨(R u57 Z2095 57),(R Z6260 u31 31),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 (R u53 Z2817 53) 63),(R (R Z7162 u64 64) u128 128),(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨(R u78 Z635 78),Z4286,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1436,Z5403,Z1436,Z1436⟩,⟨Z2285,(R (R Z6530 u64 64) u128 128),Z2285,Z2285⟩,⟨(R u57 Z3013 57),(R (R Z7331 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z903,Z4590,Z903,Z903⟩,⟨Z1789,Z5574,Z1789,Z1789⟩,⟨Z2498,Z6740,Z2498,Z2498⟩,⟨Z3425,(R (R (R Z7538 u31 31) u64 64) u128 128),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3539,(R (R Z7622 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z950,Z4638,Z950,Z950⟩,⟨(R u4 Z1837 4),Z5694,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2600,Z6821,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z212 65),Z3756,(R (R (R Z7795 u31 31) u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R Z1128 u94 94),Z5129,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u103 Z2013 103),Z6074,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2726 53),(R Z7006 u31 31),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z461 u14 14),Z4142,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1282 u91 91),Z5288,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2198,Z6342,Z2198,Z2198⟩,⟨Z2898,(R (R Z7201 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u15 Z707 15),(R Z4342 u91 91),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1505,(R Z5473 u91 91),Z1505,Z1505⟩,⟨Z2342,(R (R (R Z6600 u31 31) u64 64) u128 128),Z2342,Z2342⟩,⟨(R Z3099 u128 128),Z7420,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3583,(R (R Z7677 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z989 4),Z4679,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1891 53),Z5808,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2649,(R (R Z6900 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨(R u78 Z269 78),Z3794,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u78 Z269 78)⟩,⟨Z1165,Z5172,Z1165,Z1165⟩,⟨Z2044,Z6146,Z2044,Z2044⟩,⟨(R u117 Z2747 117),Z7050,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z546,Z4192,Z546,Z546⟩,⟨Z1330,(R Z5320 u91 91),Z1330,Z1330⟩,⟨Z2233,Z6402,Z2233,Z2233⟩,⟨(R u121 Z2930 121),(R (R Z7253 u46 46) u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z797 78),Z4386,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5495 u91 91),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u63 Z2413 63),Z6666,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z7467 u64 64) u128 128),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3641,(R Z7727 u46 46),(R u4 Z150 4)⟩,⟨(R u53 Z1038 53),Z5065,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1949 u46 46),Z5844,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2678,Z6929,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z345 4),Z3859,(R (R Z7852 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1195,(R Z5208 u91 91),Z1195,Z1195⟩,⟨(R u103 Z2066 103),(R Z6217 u46 46),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u53 Z2763 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4242,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1397,Z5382,Z1397,Z1397⟩,⟨(R u42 Z2253 42),Z6486,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u121 Z2974 121),(R (R Z7286 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z875,Z4482,Z875,Z875⟩,⟨Z1744,Z5555,Z1744,Z1744⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6710 u64 64) u128 128),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3375,Z7509,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3712,(R (R Z7759 u46 46) u94 94),(R u68 Z167 68)⟩,⟨Z1093,(R Z5090 u91 91),Z1093,Z1093⟩,⟨Z1969,Z6002,Z1969,Z1969⟩,⟨Z2704,Z6964,Z2704,Z2704⟩⟩,⟨⟨Z384,Z3883,Z384,Z384⟩,⟨(R u96 Z1223 96),Z5232,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2125 121),Z6286,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z7171 u64 64) u128 128),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u78 Z679 78),Z4292,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1447,Z5409,Z1447,Z1447⟩,⟨(R Z2291 u106 106),(R Z6538 u94 94),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z3028 121),(R (R Z7353 u31 31) u94 94),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z913,Z4599,Z913,Z913⟩,⟨(R u103 Z1797 103),Z5672,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2504 u128 128),(R Z6755 u31 31),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3467,(R (R Z7565 u64 64) u128 128),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3489,(R (R Z7577 u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z922,Z4608,Z922,Z922⟩,⟨(R u103 Z1808 103),Z5677,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6781,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z172 68),Z3725,(R (R (R Z7768 u64 64) u94 94) u128 128),(R u68 Z172 68)⟩,⟨Z1101,(R Z5097 u91 91),Z1101,Z1101⟩,⟨Z1974,Z6022,Z1974,Z1974⟩,⟨Z2710,(R Z6983 u31 31),Z2710,Z2710⟩⟩,⟨⟨(R u65 Z415 65),(R Z3915 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,Z5253,Z1235,Z1235⟩,⟨(R u42 Z2140 42),Z6302,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z2859,(R Z7184 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z687 78),Z4303,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1472 u61 61),(R Z5425 u91 91),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6562 u94 94),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R Z3073 u58 58) u64 64),(R Z7367 u31 31),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3548,(R (R Z7632 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R Z968 u91 91),Z4654,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1854 68),Z5789,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2607,(R Z6845 u94 94),Z2607,Z2607⟩⟩,⟨⟨Z225,Z3775,Z7806,Z225⟩,⟨(R Z1153 u31 31),Z5135,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u103 Z2021 103),(R (R Z6098 u64 64) u128 128),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2735 53),(R (R Z7026 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z493,Z4160,Z493,Z493⟩,⟨Z1299,Z5295,Z1299,Z1299⟩,⟨Z2216,Z6358,Z2216,Z2216⟩,⟨Z2908,Z7220,Z2908,Z2908⟩⟩,⟨⟨(R u15 Z716 15),(R Z4350 u91 91),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 Z1581 96),(R Z5478 u91 91),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2376,(R (R Z6628 u64 64) u128 128),Z2376,Z2376⟩,⟨(R Z3104 u128 128),Z7441,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3593,(R (R Z7687 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1006 68),Z4694,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5820,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2663,(R Z6907 u94 94),Z2663,Z2663⟩⟩,⟨⟨(R u15 Z289 15),Z3823,(R (R Z7836 u64 64) u128 128),(R u15 Z289 15)⟩,⟨Z1176,Z5179,Z1176,Z1176⟩,⟨(R Z2053 u39 39),(R (R Z6168 u64 64) u128 128),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2752 117),Z7077,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4218,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1338,Z5332,Z1338,Z1338⟩,⟨Z2238,Z6430,Z2238,Z2238⟩,⟨(R u121 Z2935 121),(R Z7260 u31 31),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u96 Z804 96),Z4394,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u65 Z1694 65),Z5523,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u103 Z2429 103),Z6682,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3331,(R Z7479 u46 46),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3651,(R (R Z7736 u31 31) u94 94),(R u4 Z156 4)⟩,⟨(R u117 Z1062 117),(R Z5073 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1955,Z5954,Z1955,Z1955⟩,⟨Z2691,(R Z6937 u31 31),Z2691,Z2691⟩⟩,⟨⟨(R u4 Z353 4),Z3868,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1210 96),(R Z5216 u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2072,(R (R Z6230 u64 64) u128 128),Z2072,Z2072⟩,⟨(R u117 Z2786 117),(R (R Z7133 u46 46) u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z595,Z4257,Z595,Z595⟩,⟨(R Z1417 u32 32),Z5392,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2261,Z6501,Z2261,Z2261⟩,⟨(R u63 (R u57 Z3000 57) 63),(R Z7298 u31 31),(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨Z889,Z4491,Z889,Z889⟩,⟨(R Z1763 u106 106),Z5562,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2482,Z6719,Z2482,Z2482⟩,⟨Z3412,Z7520,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3496,(R (R Z7588 u31 31) u94 94),(R u1 Z13 1)⟩,⟨Z930,Z4624,Z930,Z930⟩,⟨(R u4 Z1825 4),Z5683,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2560,Z6793,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z176 1),Z3732,(R (R Z7783 u31 31) u46 46),(R u1 Z176 1)⟩,⟨Z1115,Z5106,Z1115,Z1115⟩,⟨(R u103 Z2005 103),Z6038,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2716,(R (R Z6992 u31 31) u94 94),Z2716,Z2716⟩⟩,⟨⟨(R u65 Z424 65),Z4126,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1250 57),Z5278,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),(R Z6316 u31 31),(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨(R Z2880 u64 64),Z7191,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4322 u91 91),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1487,(R Z5445 u91 91),Z1487,Z1487⟩,⟨(R Z2321 u61 61),(R Z6578 u31 31),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3086,(R (R Z7387 u64 64) u128 128),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,(R (R Z7648 u46 46) u94 94),(R u65 Z31 65)⟩,⟨(R u4 Z976 4),Z4662,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1862 68),Z5797,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2611,(R (R Z6877 u64 64) u128 128),Z2611,Z2611⟩⟩,⟨⟨Z251,Z3782,(R (R Z7816 u64 64) u128 128),Z251⟩,⟨Z1157,Z5161,Z1157,Z1157⟩,⟨(R u103 Z2025 103),Z6114,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2739 117),(R (R Z7035 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u15 Z512 15),Z4168,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1310 u58 58),Z5303,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2221,Z6378,Z2221,Z2221⟩,⟨(R u57 Z2920 57),(R Z7229 u31 31),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R u15 Z728 15) u31 31),(R Z4355 u91 91),(R (R u15 Z728 15) u31 31),(R (R u15 Z728 15) u31 31)⟩,⟨(R u96 Z1640 96),(R Z5484 u91 91),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2395 u106 106) u126 126),Z6642,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R Z7450 u94 94),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3599,(R (R (R Z7704 u31 31) u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1013 68),Z4710,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1917 117),Z5828,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2668,(R Z6913 u46 46),Z2668,Z2668⟩⟩,⟨⟨(R u103 Z323 103),Z3830,(R (R Z7842 u64 64) u128 128),(R u103 Z323 103)⟩,⟨Z1180,(R Z5193 u91 91),Z1180,Z1180⟩,⟨(R u103 Z2058 103),Z6182,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u53 Z2756 53),(R (R Z7094 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z564 4),Z4226,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1349,Z5337,Z1349,Z1349⟩,⟨Z2242,(R (R Z6448 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u121 Z2939 121),(R (R (R Z7264 u31 31) u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4402,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,Z5527,Z1706,Z1706⟩,⟨Z2454,(R Z6694 u46 46),Z2454,Z2454⟩,⟨Z3351,(R (R Z7487 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3691,(R (R (R (R Z7740 u31 31) u64 64) u94 94) u128 128),(R u68 Z160 68)⟩,⟨(R u117 Z1069 117),Z5080,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1962,Z5970,Z1962,Z1962⟩,⟨Z2695,Z6943,Z2695,Z2695⟩⟩,⟨⟨(R u68 Z367 68),Z3876,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1215,Z5223,Z1215,Z1215⟩,⟨Z2083,Z6246,Z2083,Z2083⟩,⟨(R u53 Z2807 53),Z7150,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z632 78),Z4268,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 Z1432 96),Z5398,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2275,(R Z6518 u46 46),Z2275,Z2275⟩,⟨(R u63 (R u57 Z3010 57) 63),(R (R Z7306 u64 64) u128 128),(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨Z897,Z4500,Z897,Z897⟩,⟨Z1779,Z5568,Z1779,Z1779⟩,⟨Z2491,Z6728,Z2491,Z2491⟩,⟨Z3418,(R Z7528 u94 94),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3527,(R Z7602 u31 31),(R u1 Z17 1)⟩,⟨Z941,Z4632,Z941,Z941⟩,⟨(R u4 Z1833 4),Z5689,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2585 u58 58),(R Z6809 u31 31),(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u65 Z206 65),Z3738,(R (R (R Z7790 u31 31) u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1125,Z5110,Z1125,Z1125⟩,⟨(R u103 Z2010 103),Z6054,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2722 53),(R Z7003 u31 31),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4131 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),Z5285,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,Z6330,Z2189,Z2189⟩,⟨Z2892,Z7197,Z2892,Z2892⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4336 u91 91),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R Z1497 u94 94),(R Z5449 u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2328,(R Z6592 u31 31),Z2328,Z2328⟩,⟨Z3093,(R (R Z7396 u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨Z35,Z3579,(R (R Z7666 u64 64) u128 128),Z35⟩,⟨(R u4 Z984 4),Z4676,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1871,Z5803,Z1871,Z1871⟩,⟨Z2635,(R (R Z6883 u64 64) u128 128),Z2635,Z2635⟩⟩,⟨⟨(R u78 Z263 78),Z3789,Z7825,(R u78 Z263 78)⟩,⟨Z1162,Z5167,Z1162,Z1162⟩,⟨(R u103 Z2029 103),(R Z6130 u94 94),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2743 117),Z7042,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z543 u91 91),Z4176,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1317,(R Z5315 u91 91),Z1317,Z1317⟩,⟨Z2225,Z6394,Z2225,Z2225⟩,⟨(R u57 Z2927 57),(R Z7239 u31 31),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4359 u91 91),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5490 u91 91),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u63 Z2407 63),Z6654,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),(R Z7458 u31 31),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3613,(R (R Z7722 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,(R Z5058 u91 91),Z1023,Z1023⟩,⟨Z1937,Z5839,Z1937,Z1937⟩,⟨Z2674,(R Z6923 u31 31),Z2674,Z2674⟩⟩,⟨⟨(R u4 Z339 4),Z3840,(R (R Z7848 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1186,Z5203,Z1186,Z1186⟩,⟨(R u103 Z2062 103),Z6206,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2760 53),(R Z7103 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4238,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1366 u31 31),Z5358,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u42 Z2246 42),Z6474,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u121 Z2943 121),(R (R Z7277 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4410,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1735,Z5552,Z1735,Z1735⟩,⟨Z2472,(R (R Z6706 u64 64) u128 128),Z2472,Z2472⟩,⟨Z3357,(R Z7492 u31 31),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3707,(R (R (R Z7753 u64 64) u94 94) u128 128),(R u68 Z164 68)⟩,⟨Z1087,Z5084,Z1087,Z1087⟩,⟨Z1966,Z5986,Z1966,Z1966⟩,⟨Z2700,(R Z6949 u94 94),Z2700,Z2700⟩⟩,⟨⟨(R u68 Z377 68),Z3880,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1219 96),Z5229,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u57 Z2097 57),Z6270,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u53 Z2819 53),(R (R Z7166 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z644,Z4288,Z644,Z644⟩,⟨(R u96 Z1438 96),Z5404,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2287,(R (R Z6532 u64 64) u128 128),Z2287,Z2287⟩,⟨(R u57 Z3014 57),(R Z7334 u31 31),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z905,Z4592,Z905,Z905⟩,⟨(R Z1790 u39 39),Z5577,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R Z2501 u128 128),(R (R Z6747 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3427,(R (R Z7556 u64 64) u128 128),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3540,(R (R Z7626 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z956,Z4640,Z956,Z956⟩,⟨(R u4 Z1838 4),Z5695,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2601,Z6826,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z213 65),Z3758,(R (R (R Z7796 u31 31) u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1129,Z5130,Z1129,Z1129⟩,⟨(R u103 Z2014 103),Z6078,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2728 53),(R Z7007 u31 31),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z467 78),Z4156,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1288,Z5289,Z1288,Z1288⟩,⟨Z2207,(R (R Z6346 u64 64) u128 128),Z2207,Z2207⟩,⟨Z2901,Z7202,Z2901,Z2901⟩⟩,⟨⟨(R u15 Z709 15),(R Z4343 u91 91),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u62 Z1507 62),(R Z5474 u91 91),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2344,Z6606,Z2344,Z2344⟩,⟨(R Z3100 u128 128),(R (R Z7422 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3585,(R (R Z7681 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z990 4),Z4680,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5811,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2659,Z6901,Z2659,Z2659⟩⟩,⟨⟨Z270,Z3799,(R (R Z7831 u64 64) u128 128),Z270⟩,⟨Z1167,Z5173,Z1167,Z1167⟩,⟨Z2045,Z6150,Z2045,Z2045⟩,⟨(R u117 Z2748 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4194 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1334,(R Z5323 u91 91),Z1334,Z1334⟩,⟨Z2234,Z6406,Z2234,Z2234⟩,⟨(R u121 Z2931 121),(R Z7254 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4388,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1659,(R Z5496 u91 91),Z1659,Z1659⟩,⟨(R u15 Z2414 15),(R (R Z6670 u64 64) u128 128),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z7471,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3642,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u4 Z152 4)⟩,⟨(R u117 Z1053 117),Z5066,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1950 u46 46),Z5847,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2679,(R (R Z6931 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R u4 Z346 4),Z3860,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1198,(R Z5210 u91 91),Z1198,Z1198⟩,⟨Z2067,(R Z6218 u46 46),Z2067,Z2067⟩,⟨(R u117 Z2780 117),Z7123,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4243,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1398,Z5383,Z1398,Z1398⟩,⟨(R u42 Z2254 42),(R (R Z6490 u64 64) u128 128),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u121 Z2976 121),(R Z7287 u46 46),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z877,Z4484,Z877,Z877⟩,⟨Z1750,Z5556,Z1750,Z1750⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6712 u64 64) u128 128),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3376,Z7510,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3713,(R (R (R Z7762 u64 64) u94 94) u128 128),(R u68 Z168 68)⟩,⟨Z1094,(R Z5093 u91 91),Z1094,Z1094⟩,⟨Z1970,Z6006,Z1970,Z1970⟩,⟨Z2705,(R (R Z6970 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨Z387,Z3884,Z387,Z387⟩,⟨Z1224,Z5249,Z1224,Z1224⟩,⟨(R u121 Z2126 121),(R (R Z6290 u64 64) u128 128),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2836 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z680 78),Z4294,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1453,Z5412,Z1453,Z1453⟩,⟨(R Z2292 u106 106),(R Z6546 u94 94),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3039 121),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z914,Z4600,Z914,Z914⟩,⟨Z1799,Z5673,Z1799,Z1799⟩,⟨(R Z2505 u128 128),(R Z6760 u46 46),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3469,(R (R Z7566 u64 64) u128 128),Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3491,(R Z7584 u46 46),(R u1 Z8 1)⟩,⟨Z924,Z4610,Z924,Z924⟩,⟨Z1815,Z5680,Z1815,Z1815⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6787,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z173 68),Z3726,(R Z7771 u31 31),(R u68 Z173 68)⟩,⟨Z1103,(R Z5098 u91 91),Z1103,Z1103⟩,⟨Z1975,(R (R Z6026 u64 64) u128 128),Z1975,Z1975⟩,⟨Z2713,(R Z6988 u46 46),Z2713,Z2713⟩⟩,⟨⟨(R u65 Z418 65),Z3926,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),Z5254,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u42 Z2145 42),Z6306,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2865,Z7185,Z2865,Z2865⟩⟩,⟨⟨(R u78 Z689 78),Z4304,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5426 u91 91),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R (R Z6565 u64 64) u94 94) u128 128),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R Z3074 u58 58) u64 64),(R Z7368 u31 31),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3550,Z7640,(R u65 Z28 65)⟩,⟨(R Z969 u91 91),Z4656,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1857 68),Z5792,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2608,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2608,Z2608⟩⟩,⟨⟨Z228,Z3776,Z7810,Z228⟩,⟨(R Z1154 u31 31),Z5157,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u103 Z2022 103),(R (R Z6100 u64 64) u128 128),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z7030 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u15 Z499 15),Z4162,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1300,Z5298,Z1300,Z1300⟩,⟨Z2217,(R Z6362 u94 94),Z2217,Z2217⟩,⟨(R Z2909 u128 128),(R Z7223 u46 46),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4352 u91 91),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),(R Z5481 u91 91),(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨(R u78 Z2378 78),Z6630,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7443 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨Z88,Z3594,(R (R Z7693 u46 46) u94 94),Z88⟩,⟨(R u68 Z1008 68),Z4696,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5823,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2665,(R Z6908 u31 31),Z2665,Z2665⟩⟩,⟨⟨(R u15 Z295 15),Z3826,(R Z7837 u46 46),(R u15 Z295 15)⟩,⟨Z1177,Z5180,Z1177,Z1177⟩,⟨(R Z2055 u39 39),Z6170,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2753,(R (R Z7081 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z560 4),Z4220,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1339 u94 94),Z5333,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2239,(R Z6434 u46 46),Z2239,Z2239⟩,⟨(R u121 Z2936 121),(R (R Z7261 u31 31) u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z811,Z4396,Z811,Z811⟩,⟨(R u65 Z1698 65),Z5524,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u103 Z2432 103),(R (R Z6686 u64 64) u128 128),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3337,(R (R Z7482 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3675,(R (R (R Z7737 u31 31) u46 46) u94 94),(R u4 Z157 4)⟩,⟨(R u117 Z1064 117),Z5074,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1957,Z5958,Z1957,Z1957⟩,⟨Z2692,Z6938,Z2692,Z2692⟩⟩,⟨⟨(R u68 Z361 68),Z3873,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1211,(R Z5217 u91 91),Z1211,Z1211⟩,⟨Z2073,(R (R Z6232 u64 64) u128 128),Z2073,Z2073⟩,⟨(R u117 Z2789 117),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z599,Z4258,Z599,Z599⟩,⟨(R Z1419 u32 32),Z5393,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2267,Z6506,Z2267,Z2267⟩,⟨(R u57 Z3001 57),Z7299,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z890,Z4494,Z890,Z890⟩,⟨(R Z1764 u106 106),Z5563,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2484,(R Z6721 u94 94),Z2484,Z2484⟩,⟨Z3413,(R (R Z7521 u64 64) u128 128),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3498,(R (R Z7593 u46 46) u94 94),(R u1 Z14 1)⟩,⟨Z935,Z4626,Z935,Z935⟩,⟨(R u4 Z1827 4),Z5684,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2576,Z6800,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z180 1),Z3733,(R (R (R Z7786 u31 31) u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1118,Z5107,Z1118,Z1118⟩,⟨(R u103 Z2007 103),Z6042,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2717,(R (R Z6997 u46 46) u94 94),Z2717,Z2717⟩⟩,⟨⟨(R u65 Z427 65),Z4128,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1251 57),Z5279,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R u42 Z2160 42) u58 58),Z6318,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R Z2881 u64 64),(R Z7192 u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4323 u91 91),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1490,(R Z5446 u91 91),Z1490,Z1490⟩,⟨Z2322,(R Z6581 u31 31),Z2322,Z2322⟩,⟨Z3087,(R (R Z7391 u64 64) u128 128),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3574,(R Z7649 u94 94),(R u65 Z32 65)⟩,⟨(R u4 Z978 4),Z4663,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1863 68),Z5798,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2613,(R Z6878 u46 46),Z2613,Z2613⟩⟩,⟨⟨(R Z253 u14 14),Z3784,Z7818,(R Z253 u14 14)⟩,⟨Z1158,Z5162,Z1158,Z1158⟩,⟨(R u103 Z2026 103),Z6118,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2740 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z517,Z4170,Z517,Z517⟩,⟨(R Z1311 u58 58),Z5304,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2222,Z6382,Z2222,Z2222⟩,⟨(R u57 Z2921 57),Z7235,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R u15 Z730 15) u31 31),(R Z4356 u91 91),(R (R u15 Z730 15) u31 31),(R (R u15 Z730 15) u31 31)⟩,⟨(R u96 Z1649 96),(R Z5485 u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2401,Z6646,Z2401,Z2401⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R (R Z7452 u64 64) u94 94) u128 128),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3601,(R Z7708 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1015 68),Z4711,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1924,Z5829,Z1924,Z1924⟩,⟨Z2671,Z6914,Z2671,Z2671⟩⟩,⟨⟨(R Z328 u79 79),Z3833,(R Z7843 u46 46),(R Z328 u79 79)⟩,⟨Z1181,Z5196,Z1181,Z1181⟩,⟨(R u103 Z2059 103),Z6186,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2757 53),Z7096,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z566 4),Z4228,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1350,Z5354,Z1350,Z1350⟩,⟨(R u42 Z2243 42),(R Z6454 u94 94),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u121 Z2940 121),(R (R Z7271 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4404,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,Z5528,Z1712,Z1712⟩,⟨Z2459,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2459,Z2459⟩,⟨Z3352,(R (R Z7488 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3692,(R (R Z7744 u46 46) u94 94),(R u68 Z161 68)⟩,⟨Z1070,Z5081,Z1070,Z1070⟩,⟨Z1963,Z5974,Z1963,Z1963⟩,⟨Z2697,(R (R Z6945 u64 64) u128 128),Z2697,Z2697⟩⟩,⟨⟨(R u68 Z371 68),Z3877,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1216 96),Z5226,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z6254 u94 94),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u63 (R u53 Z2808 53) 63),(R (R Z7151 u64 64) u128 128),(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨(R u78 Z633 78),Z4278,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 Z1433 96),Z5399,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2276,Z6522,Z2276,Z2276⟩,⟨(R u63 (R u57 Z3011 57) 63),(R (R Z7319 u64 64) u128 128),(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨Z899,Z4502,Z899,Z899⟩,⟨(R Z1787 u39 39),Z5569,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2493,(R (R Z6730 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3422,(R (R (R Z7530 u64 64) u94 94) u128 128),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3531,(R (R (R Z7604 u31 31) u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z942,Z4634,Z942,Z942⟩,⟨(R u4 Z1834 4),Z5690,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2598,Z6810,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z207 65),Z3739,(R (R Z7791 u31 31) u46 46),(R u65 Z207 65)⟩,⟨(R Z1126 u94 94),Z5111,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u103 Z2011 103),Z6058,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2724 53),(R Z7004 u31 31),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z436,Z4134,Z436,Z436⟩,⟨(R u121 Z1279 121),Z5286,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2194,(R Z6334 u46 46),Z2194,Z2194⟩,⟨Z2895,(R Z7198 u46 46),Z2895,Z2895⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4338 u91 91),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R Z1498 u94 94),(R Z5450 u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2334,(R (R (R Z6597 u31 31) u64 64) u128 128),Z2334,Z2334⟩,⟨Z3094,(R (R Z7397 u64 64) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3581,(R (R Z7672 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),Z4677,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1879 53),Z5804,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2639,Z6888,Z2639,Z2639⟩⟩,⟨⟨Z264,Z3792,(R (R Z7826 u64 64) u128 128),Z264⟩,⟨Z1163,Z5168,Z1163,Z1163⟩,⟨Z2030,(R Z6134 u31 31),Z2030,Z2030⟩,⟨(R u117 Z2744 117),(R Z7044 u31 31),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4178,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1328,(R Z5318 u91 91),Z1328,Z1328⟩,⟨Z2228,(R (R Z6398 u64 64) u128 128),Z2228,Z2228⟩,⟨(R u57 Z2928 57),Z7245,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4374,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5491 u91 91),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u15 Z2408 15),(R Z6658 u46 46),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z7460 u31 31) u64 64) u128 128),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3620,(R Z7723 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),Z5059,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1945 u46 46),Z5840,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2675,Z6924,Z2675,Z2675⟩⟩,⟨⟨(R u4 Z340 4),Z3854,(R (R (R Z7850 u46 46) u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1189,Z5204,Z1189,Z1189⟩,⟨(R u103 Z2064 103),Z6210,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u62 (R u53 Z2761 53) 62),(R (R Z7106 u64 64) u128 128),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u68 Z581 68),Z4240,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1367 u31 31),Z5359,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2248,(R Z6478 u46 46),Z2248,Z2248⟩,⟨(R u121 Z2944 121),(R Z7279 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z859,Z4478,Z859,Z859⟩,⟨Z1739,Z5553,Z1739,Z1739⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z6708 u64 64) u128 128),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3359,(R (R Z7500 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3708,(R (R Z7755 u46 46) u94 94),(R u68 Z165 68)⟩,⟨Z1088,Z5085,Z1088,Z1088⟩,⟨Z1967,(R Z5990 u94 94),Z1967,Z1967⟩,⟨Z2701,(R (R Z6958 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨(R u68 Z378 68),Z3881,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1221,Z5230,Z1221,Z1221⟩,⟨(R u121 Z2121 121),Z6274,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u63 (R u53 Z2821 53) 63),(R Z7167 u46 46),(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨Z645,Z4290,Z645,Z645⟩,⟨(R u96 Z1439 96),Z5405,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2289 u106 106),(R (R Z6533 u31 31) u94 94),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3015 57),(R (R Z7342 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z908,Z4594,Z908,Z908⟩,⟨(R u103 Z1792 103),Z5578,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2502,Z6750,Z2502,Z2502⟩,⟨Z3428,(R (R Z7560 u64 64) u128 128),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3543,(R Z7627 u46 46),(R u65 Z24 65)⟩,⟨(R Z964 u91 91),Z4650,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1848 68),Z5698,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2602,(R (R Z6828 u64 64) u128 128),Z2602,Z2602⟩⟩,⟨⟨(R u65 Z214 65),Z3759,(R Z7799 u46 46),(R u65 Z214 65)⟩,⟨Z1135,Z5131,Z1135,Z1135⟩,⟨(R u103 Z2016 103),Z6082,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2729 53),(R (R (R Z7008 u31 31) u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z472 78),Z4157,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1291,Z5292,Z1291,Z1291⟩,⟨Z2210,(R (R Z6348 u64 64) u128 128),Z2210,Z2210⟩,⟨Z2904,(R Z7205 u94 94),Z2904,Z2904⟩⟩,⟨⟨(R u15 Z710 15),(R Z4344 u91 91),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u62 Z1509 62),(R Z5475 u91 91),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2345,(R Z6614 u46 46),Z2345,Z2345⟩,⟨(R Z3101 u128 128),(R (R Z7433 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3586,(R Z7682 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),Z4682,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1903 117),Z5817,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2660,Z6902,Z2660,Z2660⟩⟩,⟨⟨(R u78 Z274 78),Z3800,(R (R Z7832 u64 64) u128 128),(R u78 Z274 78)⟩,⟨Z1169,Z5174,Z1169,Z1169⟩,⟨Z2047,(R Z6154 u46 46),Z2047,Z2047⟩,⟨(R u117 Z2749 117),(R (R Z7067 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4198,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1335 u94 94),(R Z5324 u91 91),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2235,(R Z6410 u94 94),Z2235,Z2235⟩,⟨(R u121 Z2932 121),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z799 78),Z4390,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u1 Z1663 1),(R Z5499 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6672 u64 64) u128 128),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 (R (R Z3237 u31 31) u61 61) 63),(R (R Z7473 u64 64) u128 128),(R u63 (R (R Z3237 u31 31) u61 61) 63),(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3644,(R (R Z7731 u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u117 Z1056 117),Z5067,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1951,Z5853,Z1951,Z1951⟩,⟨Z2680,Z6934,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z347 4),Z3861,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1203 u32 32),(R Z5213 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2068,Z6222,Z2068,Z2068⟩,⟨(R u117 Z2782 117),(R Z7124 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4244,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1403,Z5386,Z1403,Z1403⟩,⟨(R u42 Z2255 42),(R (R Z6492 u64 64) u128 128),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u121 Z2981 121),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z882,Z4486,Z882,Z882⟩,⟨(R Z1760 u106 106),Z5559,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2479 u64 64),Z6716,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3378,(R (R Z7511 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3716,(R (R Z7763 u46 46) u94 94),(R u68 Z169 68)⟩,⟨Z1098,(R Z5094 u91 91),Z1098,Z1098⟩,⟨Z1971,Z6010,Z1971,Z1971⟩,⟨Z2706,(R Z6972 u94 94),Z2706,Z2706⟩⟩,⟨⟨(R u1 Z389 1),Z3885,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1226 96),Z5250,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 Z2128 121),(R (R Z6292 u64 64) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7173,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u78 Z682 78),Z4296,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5419 u91 91),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2293,(R Z6550 u94 94),Z2293,Z2293⟩,⟨(R (R Z3050 u91 91) u127 127),(R Z7362 u31 31),(R (R Z3050 u91 91) u127 127),(R (R Z3050 u91 91) u127 127)⟩⟩,⟨⟨Z915,Z4602,Z915,Z915⟩,⟨(R u103 Z1802 103),Z5674,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R Z2506 u128 128),Z6761,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3470,Z7567,Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3493,Z7586,(R u1 Z9 1)⟩,⟨Z926,Z4612,Z926,Z926⟩,⟨Z1818,Z5681,Z1818,Z1818⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6790,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z174 68),Z3727,(R (R (R Z7775 u31 31) u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1105,(R Z5099 u91 91),Z1105,Z1105⟩,⟨Z1976,(R (R Z6028 u64 64) u128 128),Z1976,Z1976⟩,⟨Z2714,Z6989,Z2714,Z2714⟩⟩,⟨⟨(R u65 Z421 65),Z3942,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),Z5255,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u42 Z2151 42),(R Z6310 u94 94),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2869,(R (R Z7187 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u78 Z691 78),(R Z4314 u91 91),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1484,(R Z5427 u91 91),Z1484,Z1484⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R (R Z6566 u64 64) u94 94) u128 128),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R Z3075 u58 58) u64 64),(R (R (R Z7369 u31 31) u64 64) u128 128),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3563,Z7641,(R u65 Z29 65)⟩,⟨Z970,Z4660,Z970,Z970⟩,⟨(R u68 Z1859 68),Z5793,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2609,(R (R (R Z6855 u31 31) u64 64) u128 128),Z2609,Z2609⟩⟩,⟨⟨(R Z249 u14 14),Z3778,(R Z7812 u46 46),(R Z249 u14 14)⟩,⟨(R Z1155 u31 31),Z5158,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u103 Z2023 103),Z6102,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2737 117),(R Z7031 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u15 Z500 15),Z4164,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1302,Z5299,Z1302,Z1302⟩,⟨Z2219,Z6370,Z2219,Z2219⟩,⟨(R Z2910 u128 128),Z7224,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4353 u91 91),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u96 Z1637 96),(R Z5482 u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u78 Z2383 78),Z6634,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7444 u31 31) u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3595,(R (R (R Z7696 u64 64) u94 94) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1010 68),Z4698,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5824,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2666,Z6909,Z2666,Z2666⟩⟩,⟨⟨(R Z304 u39 39),Z3827,(R (R (R Z7839 u46 46) u64 64) u128 128),(R Z304 u39 39)⟩,⟨Z1178,Z5183,Z1178,Z1178⟩,⟨Z2056,Z6174,Z2056,Z2056⟩,⟨(R u53 Z2754 53),Z7087,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4222,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1340 u94 94),Z5334,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2240,Z6442,Z2240,Z2240⟩,⟨(R u121 Z2937 121),(R Z7262 u31 31),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4398,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),Z5525,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u103 Z2438 103),(R (R Z6688 u64 64) u128 128),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3339,(R Z7483 u46 46),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3677,(R (R Z7738 u31 31) u94 94),(R u4 Z158 4)⟩,⟨(R u117 Z1065 117),Z5076,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1959,Z5962,Z1959,Z1959⟩,⟨Z2693,Z6940,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z365 68),Z3874,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1212,(R Z5218 u91 91),Z1212,Z1212⟩,⟨Z2076,Z6234,Z2076,Z2076⟩,⟨(R Z2805 u126 126),(R (R (R Z7144 u31 31) u64 64) u128 128),(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨(R u15 Z615 15),Z4259,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1420 u32 32),Z5394,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2273,Z6510,Z2273,Z2273⟩,⟨(R u57 Z3002 57),(R Z7303 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z892,Z4496,Z892,Z892⟩,⟨Z1765,Z5566,Z1765,Z1765⟩,⟨Z2485,(R Z6722 u31 31),Z2485,Z2485⟩,⟨Z3415,(R (R Z7522 u31 31) u94 94),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3503,(R (R (R Z7596 u64 64) u94 94) u128 128),(R u1 Z15 1)⟩,⟨Z938,Z4628,Z938,Z938⟩,⟨(R u4 Z1828 4),Z5687,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2581 u58 58),Z6803,(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R u1 Z186 1),Z3735,(R (R Z7787 u31 31) u46 46),(R u1 Z186 1)⟩,⟨(R Z1123 u94 94),Z5108,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u103 Z2008 103),Z6046,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2718,(R Z6998 u94 94),Z2718,Z2718⟩⟩,⟨⟨(R u65 Z428 65),(R Z4129 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),Z5281,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),Z6322,(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨(R Z2883 u64 64),(R Z7193 u31 31),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4324 u91 91),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R Z1495 u94 94),(R Z5447 u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2323,(R Z6582 u31 31),Z2323,Z2323⟩,⟨Z3088,(R Z7392 u46 46),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3575,(R (R (R Z7651 u64 64) u94 94) u128 128),(R u65 Z33 65)⟩,⟨(R u4 Z980 4),Z4664,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1864 68),Z5799,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2623,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2623,Z2623⟩⟩,⟨⟨(R Z254 u14 14),Z3786,Z7821,(R Z254 u14 14)⟩,⟨Z1160,Z5165,Z1160,Z1160⟩,⟨(R u103 Z2027 103),Z6122,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2741 117),Z7038,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z523,Z4172,Z523,Z523⟩,⟨(R Z1313 u58 58),Z5307,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2223,(R Z6386 u46 46),Z2223,Z2223⟩,⟨(R u57 Z2922 57),Z7236,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R u15 Z731 15) u31 31),(R Z4357 u91 91),(R (R u15 Z731 15) u31 31),(R (R u15 Z731 15) u31 31)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5488 u91 91),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2402,(R (R Z6650 u64 64) u128 128),Z2402,Z2402⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z7453 u31 31),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3602,(R (R Z7711 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1016 68),Z4712,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1928,Z5832,Z1928,Z1928⟩,⟨Z2672,(R (R Z6916 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨Z334,Z3835,(R (R (R Z7845 u46 46) u64 64) u128 128),Z334⟩,⟨Z1182,Z5200,Z1182,Z1182⟩,⟨(R u103 Z2060 103),Z6190,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z7098 u31 31),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u68 Z574 68),Z4230,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1363 u31 31),Z5355,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u42 Z2244 42),Z6462,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u121 Z2941 121),(R Z7274 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4406,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u42 Z1726 42),Z5529,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2461,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2461,Z2461⟩,⟨Z3353,Z7490,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3694,(R (R (R Z7747 u64 64) u94 94) u128 128),(R u68 Z162 68)⟩,⟨Z1076,Z5082,Z1076,Z1076⟩,⟨Z1964,Z5978,Z1964,Z1964⟩,⟨Z2698,Z6946,Z2698,Z2698⟩⟩,⟨⟨(R u68 Z372 68),Z3878,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1217 96),Z5227,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6258 u31 31),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u53 Z2810 53),(R (R Z7157 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z634 78),Z4282,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1435,Z5400,Z1435,Z1435⟩,⟨Z2278,Z6526,Z2278,Z2278⟩,⟨(R u63 (R u57 Z3012 57) 63),(R Z7322 u94 94),(R u63 (R u57 Z3012 57) 63),(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨Z901,Z4504,Z901,Z901⟩,⟨(R Z1788 u39 39),Z5573,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2495,Z6734,Z2495,Z2495⟩,⟨Z3424,(R Z7536 u31 31),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3534,(R (R Z7617 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z944,Z4636,Z944,Z944⟩,⟨(R u4 Z1836 4),Z5693,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2599,(R (R Z6817 u64 64) u128 128),Z2599,Z2599⟩⟩,⟨⟨(R u65 Z208 65),Z3741,(R (R (R (R Z7793 u31 31) u46 46) u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R Z1127 u94 94),Z5112,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u103 Z2012 103),(R Z6062 u94 94),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2725 53),(R (R Z7005 u31 31) u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z440,Z4135,Z440,Z440⟩,⟨(R u121 Z1280 121),Z5287,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,Z6338,Z2196,Z2196⟩,⟨Z2897,Z7199,Z2897,Z2897⟩⟩,⟨⟨(R u15 Z706 15),(R Z4340 u91 91),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1499,(R Z5451 u91 91),Z1499,Z1499⟩,⟨Z2336,(R (R (R Z6598 u31 31) u64 64) u128 128),Z2336,Z2336⟩,⟨Z3098,(R (R Z7410 u64 64) u128 128),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3582,(R Z7674 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z987 4),Z4678,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1888 53),Z5807,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2646,Z6898,Z2646,Z2646⟩⟩,⟨⟨(R u78 Z268 78),Z3793,(R Z7827 u46 46),(R u78 Z268 78)⟩,⟨Z1164,Z5169,Z1164,Z1164⟩,⟨Z2042,Z6140,Z2042,Z2042⟩,⟨(R u117 Z2745 117),Z7048,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4190,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1329,(R Z5319 u91 91),Z1329,Z1329⟩,⟨Z2230,(R (R Z6400 u64 64) u128 128),Z2230,Z2230⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R Z7247 u64 64) u128 128),(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4376,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5494 u91 91),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6662,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7465,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3637,(R (R Z7726 u64 64) u128 128),(R u4 Z147 4)⟩,⟨(R u53 Z1032 53),Z5061,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1946 u46 46),Z5843,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2677,(R Z6928 u46 46),Z2677,Z2677⟩⟩,⟨⟨(R u4 Z341 4),Z3858,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1192,Z5205,Z1192,Z1192⟩,⟨(R u103 Z2065 103),Z6214,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z7115,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u68 Z583 68),Z4241,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1394,Z5360,Z1394,Z1394⟩,⟨Z2249,Z6482,Z2249,Z2249⟩,⟨(R u121 Z2945 121),(R (R Z7282 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z864,Z4480,Z864,Z864⟩,⟨Z1741,Z5554,Z1741,Z1741⟩,⟨(R Z2476 u46 46),(R (R Z6709 u64 64) u128 128),(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3373,Z7501,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3710,(R (R (R Z7758 u64 64) u94 94) u128 128),(R u68 Z166 68)⟩,⟨Z1090,(R Z5088 u91 91),Z1090,Z1090⟩,⟨Z1968,Z6000,Z1968,Z1968⟩,⟨Z2703,(R Z6962 u31 31),Z2703,Z2703⟩⟩,⟨⟨(R u68 Z379 68),Z3882,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1222 96),Z5231,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2123 121),(R Z6278 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2833 117),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z651 u79 79),Z4291,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1444 u91 91),Z5408,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R Z2290 u106 106),(R (R Z6534 u31 31) u94 94),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3027 121),(R (R Z7352 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z911,Z4596,Z911,Z911⟩,⟨(R u103 Z1796 103),Z5581,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2503 u128 128),Z6751,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3465,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3546,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z966,Z4651,Z966,Z966⟩,⟨(R u68 Z1851 68),Z5699,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2605,(R Z6835 u46 46),Z2605,Z2605⟩⟩,⟨⟨(R u65 Z218 65),Z3762,(R (R Z7802 u64 64) u128 128),(R u65 Z218 65)⟩,⟨(R Z1150 u31 31),Z5132,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u103 Z2018 103),(R Z6086 u46 46),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2731 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z478 78),Z4158,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1293,Z5293,Z1293,Z1293⟩,⟨Z2212,Z6350,Z2212,Z2212⟩,⟨(R Z2906 u128 128),(R (R Z7214 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4346 u91 91),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u62 Z1518 62),(R Z5476 u91 91),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2346,Z6622,Z2346,Z2346⟩,⟨Z3102,(R Z7435 u31 31),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3589,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1002 68),Z4683,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1905 117),Z5818,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2661,Z6904,Z2661,Z2661⟩⟩,⟨⟨Z277,Z3801,(R Z7833 u46 46),Z277⟩,⟨Z1172,Z5175,Z1172,Z1172⟩,⟨Z2050,Z6162,Z2050,Z2050⟩,⟨(R u117 Z2750 117),Z7069,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4206,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1336 u94 94),Z5328,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2236,Z6422,Z2236,Z2236⟩,⟨(R u121 Z2933 121),(R Z7257 u31 31),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4392,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u65 Z1689 65),(R Z5500 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6674 u46 46),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3317,(R Z7475 u46 46),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3645,(R (R Z7732 u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R u117 Z1058 117),Z5068,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1952,Z5857,Z1952,Z1952⟩,⟨Z2689,Z6935,Z2689,Z2689⟩⟩,⟨⟨(R u4 Z351 4),Z3862,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1207 u32 32),(R Z5214 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2070,Z6226,Z2070,Z2070⟩,⟨(R u117 Z2783 117),(R (R Z7127 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4254 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1410,Z5387,Z1410,Z1410⟩,⟨(R u42 Z2256 42),(R Z6494 u94 94),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R (R Z2998 u106 106) u126 126),(R (R Z7291 u64 64) u128 128),(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨Z885,Z4488,Z885,Z885⟩,⟨Z1761,Z5560,Z1761,Z1761⟩,⟨(R (R Z2480 u46 46) u64 64),Z6717,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3380,(R Z7512 u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3718,(R (R (R (R Z7765 u46 46) u64 64) u94 94) u128 128),(R u68 Z170 68)⟩,⟨Z1099,(R Z5095 u91 91),Z1099,Z1099⟩,⟨Z1972,(R Z6014 u46 46),Z1972,Z1972⟩,⟨Z2707,(R Z6973 u31 31),Z2707,Z2707⟩⟩,⟨⟨(R u1 Z392 1),Z3886,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1228 96),Z5251,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2131 u106 106),Z6294,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 Z2845 117),(R Z7179 u31 31),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z683 78),Z4298,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5423 u91 91),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R Z2294 u106 106),(R (R Z6554 u46 46) u94 94),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3052,(R Z7364 u31 31),Z3052,Z3052⟩⟩,⟨⟨Z916,Z4604,Z916,Z916⟩,⟨(R u103 Z1803 103),Z5675,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6763 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3471,Z7575,Z3471,Z3471⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41823 ok41823)
