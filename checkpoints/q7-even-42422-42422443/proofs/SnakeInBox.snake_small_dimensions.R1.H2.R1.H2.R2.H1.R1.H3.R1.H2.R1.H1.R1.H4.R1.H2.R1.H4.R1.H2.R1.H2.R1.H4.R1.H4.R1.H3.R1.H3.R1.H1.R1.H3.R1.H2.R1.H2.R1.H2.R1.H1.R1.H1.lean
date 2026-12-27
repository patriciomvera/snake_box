import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s36800 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178773) (lf 118760409858116) (lf 90117)) (node (lf 11342766245) (lf 1008923973335646294) (lf 11342766245) (lf 11342766245)) (node (lf 13624729795) (lf 9372062984415078187066) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961617) (lf 7305658328797149446158) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1006739467) (lf 3490127) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 138550545711156) (lf 1433647) (lf 1433647)) (node (lf 13893198019) (lf 9150593984532266614870) (lf 13893198019) (lf 13893198019)) (node (lf 1117020816129425608) (lf 127553281785876) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10403094675) (lf 3473791) (lf 10403094675) (lf 10403094675)) (node (lf 29140480991253) (lf 17046683760) (lf 29140480991253) (lf 29140480991253)) (node (lf 62127843418129) (lf 1044959918186889238) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129454063665) (lf 990876586725834778) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6375858203) (lf 810743599364210734) (lf 6375858203) (lf 6375858203)) (node (lf 103916399583387) (lf 1035923579323858990) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287332425) (lf 15235481688) (lf 53332287332425) (lf 53332287332425)) (node (lf 13872496543863466164312) (lf 6936804530807277813808) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1335431) (lf 3227943) (lf 14496284760) (lf 1335431)) (node (lf 3959808043) (lf 1035953267681312868) (lf 3959808043) (lf 3959808043)) (node (lf 1630279) (lf 9298167931624653324364) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 104463134605326) (lf 1876069) (lf 1876069))) (node (node (lf 9887652990688889487364) (lf 3514795) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015240155279) (lf 123158993305676) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939107644646129676) (lf 9150621011627589025888) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 109412288176133264657432618) (lf 720658410059857942) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 98966046916740) (lf 13825515598) (lf 98966046916740) (lf 98966046916740)) (node (lf 134702591025317) (lf 9298122878036193493036) (lf 134702591025317) (lf 134702591025317)) (node (lf 1008921229187940496) (lf 1022418281489170468) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023669) (lf 7010609512704666730528) (lf 2023669) (lf 2023669))) (node (node (lf 15033704600) (lf 98964972666932) (lf 15033704600) (lf 15033704600)) (node (lf 8389107757) (lf 927840486801653812) (lf 8389107757) (lf 8389107757)) (node (lf 1117015867454570696) (lf 7231916387398939181068) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1040507) (lf 7969930285327948841008) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1613957) (lf 3391797) (lf 1613957) (lf 1613957)) (node (lf 33538124898341) (lf 11543412780) (lf 33538124898341) (lf 33538124898341)) (node (lf 8486466154191170060422) (lf 8486466157483194499150) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074083391570215076) (lf 7969669061156398088212) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 783705509597364358) (lf 3285391) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 62125695688749) (lf 14362001492) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707800064226900869260) (lf 9298276032309361573990) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194605) (lf 7674728322658879438870) (lf 7584194605) (lf 7584194605))) (node (node (lf 3825475609) (lf 15436144742) (lf 3825475609) (lf 3825475609)) (node (lf 12819259543) (lf 8264979110216524578862) (lf 12819259543) (lf 12819259543)) (node (lf 102762974726248130400632900) (lf 1022431476434206768) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566565) (lf 114359947362336) (lf 8389566565) (lf 8389566565))) (node (node (lf 95119098552483) (lf 1135009369605242938) (lf 95119098552483) (lf 95119098552483)) (node (lf 8523341871) (lf 9298194940028278063156) (lf 8523341871) (lf 8523341871)) (node (lf 68725987057741) (lf 666610816484802574) (lf 68725987057741) (lf 68725987057741)) (node (lf 2089087) (lf 12348801080) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1187975) (lf 3547567) (lf 1187975) (lf 1187975)) (node (lf 103915728511141) (lf 125356003328046) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564270279) (lf 1135020364117442638) (lf 14564270279) (lf 14564270279)) (node (lf 66527500755045) (lf 7674638249566820237332) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9731956877) (lf 3449251) (lf 9731956877) (lf 9731956877)) (node (lf 97318323159184) (lf 126458870415456) (lf 97318323159184) (lf 97318323159184)) (node (lf 114912858267791) (lf 1044959917650018318) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523751535) (lf 8117288053041151606810) (lf 8523751535) (lf 8523751535))) (node (node (lf 102264984453258) (lf 918828890909671468) (lf 102264984453258) (lf 102264984453258)) (node (lf 12416622761) (lf 1008901980485746734) (lf 12416622761) (lf 12416622761)) (node (lf 119311441649815) (lf 1022435875957178438) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 8117450188125295378468) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745435815) (lf 113258624057422) (lf 11745435815) (lf 11745435815)) (node (lf 4228259873) (lf 1144016568389894202) (lf 4228259873) (lf 4228259873)) (node (lf 8523604047) (lf 8117261024846317568014) (lf 8523604047) (lf 8523604047)) (node (lf 3383707) (lf 127555966140476) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 155659) (lf 3293461) (lf 127556503011396) (lf 155659)) (node (lf 11879653541) (lf 1135024762768031830) (lf 11879653541) (lf 11879653541)) (node (lf 55531042054213) (lf 8486430127586663841868) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709823844560) (lf 7231916388498450808846) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 5033385995) (lf 3424597) (lf 5033385995) (lf 5033385995)) (node (lf 34637904994319) (lf 12482936890) (lf 34637904994319) (lf 34637904994319)) (node (lf 1663115) (lf 9150621006130030886998) (lf 1663115) (lf 1663115)) (node (lf 1117020816129196200) (lf 7305604289999667413014) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 12013723795) (lf 126452763508743) (lf 12013723795) (lf 12013723795)) (node (lf 33538661720085) (lf 6641611587432091074604) (lf 33538661720085) (lf 33538661720085)) (node (lf 101553901350691461298454544) (lf 1022413882771505178) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488510795824) (lf 127553684439066) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 6375858191) (lf 927837189676056622) (lf 6375858191) (lf 6375858191)) (node (lf 855787295844221082) (lf 1144009971320356910) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66526426865689) (lf 15571116136) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905775456473) (lf 7010609521500759752752) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1335443) (lf 3440941) (lf 1335443) (lf 1335443)) (node (lf 11611234467) (lf 1135032459349426276) (lf 11611234467) (lf 11611234467)) (node (lf 98530627489893313900199942) (lf 9150611993433217990732) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076771388835266596) (lf 108861181181966) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 112711552835723) (lf 3457381) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015105904783) (lf 136353133035596) (lf 105015105904783) (lf 105015105904783)) (node (lf 112713566560397) (lf 1144037459111051360) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941675) (lf 747680007824130070) (lf 1941675) (lf 1941675))) (node (node (lf 118207768879251) (lf 688135) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424759972) (lf 1008900882047959084) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134467) (lf 1022431475628900388) (lf 14430134467) (lf 14430134467)) (node (lf 2023651) (lf 7674701306558673305632) (lf 2023651) (lf 2023651))) (node (node (lf 2617548835) (lf 1026919677798285319) (lf 2617548835) (lf 2617548835)) (node (lf 139100906021037) (lf 1116991671688134708) (lf 139100906021037) (lf 139100906021037)) (node (lf 9150593986187843141784) (lf 101164465455116) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 14020088513050675347516) (lf 118759067680816) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 319495) (lf 3277113) (lf 319495) (lf 319495)) (node (lf 33538393350157) (lf 126455380754476) (lf 33538393350157) (lf 33538393350157)) (node (lf 4899528773) (lf 9371909873022863589454) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798886) (lf 84672327663636) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 927837190347636870) (lf 3457393) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 3288702993) (lf 917588) (lf 3288702993) (lf 3288702993)) (node (lf 1695823) (lf 1022398488668962828) (lf 1695823) (lf 1695823)) (node (lf 8389501005) (lf 936831192174034966) (lf 8389501005) (lf 8389501005))) (node (node (lf 10805780631) (lf 16643981317) (lf 10805780631) (lf 10805780631)) (node (lf 16577257623) (lf 7600977388355065577518) (lf 16577257623) (lf 16577257623)) (node (lf 102762974726248130400518164) (lf 1044959920468590648) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852564533) (lf 120957017227296) (lf 7852564533) (lf 7852564533))) (node (node (lf 99517413531813) (lf 1008918475643289676) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341883) (lf 8265060181606887161914) (lf 8523341883) (lf 8523341883)) (node (lf 16980353229) (lf 6936651389728249266190) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902398014) (lf 104466221613116) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1187973) (lf 3162439) (lf 1187973) (lf 1187973)) (node (lf 130304812916909) (lf 138550143057966) (lf 130304812916909) (lf 130304812916909)) (node (lf 15638012101) (lf 117655261069396) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642341) (lf 103364025614356) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10805715085) (lf 3219847) (lf 10805715085) (lf 10805715085)) (node (lf 3959840787) (lf 139653010145376) (lf 3959840787) (lf 3959840787)) (node (lf 1071971074416656582) (lf 1022425976996937748) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7449927759) (lf 91269800181786) (lf 7449927759) (lf 7449927759))) (node (node (lf 6375612443) (lf 963864887183458348) (lf 6375612443) (lf 6375612443)) (node (lf 16711622809) (lf 8265105211006091182126) (lf 16711622809) (lf 16711622809)) (node (lf 1108004270019068102) (lf 1022435876628267088) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17114800375) (lf 11006623780) (lf 17114800375) (lf 17114800375))) (node (node (lf 8486285992611741450374) (lf 1144027563506122759) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 3825606689) (lf 9150548933142830039098) (lf 3825606689) (lf 3825606689)) (node (lf 53332690051105) (lf 6789122473134578204686) (lf 53332690051105) (lf 53332690051105)) (node (lf 3260681) (lf 891817186132803646) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548899) (lf 3359007) (lf 127556637229126) (lf 548899)) (node (lf 15637815465) (lf 1026943869269082208) (lf 15637815465) (lf 15637815465)) (node (lf 97926681115943860034904068) (lf 9371873843126332932172) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123709555343520) (lf 6936804512115580141582) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 13624254603) (lf 3211609) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122169870) (lf 126456320278586) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132727140421) (lf 1135024762163953750) (lf 51132727140421) (lf 51132727140421)) (node (lf 1007725) (lf 8559982887014198624278) (lf 1007725) (lf 1007725))) (node (node (lf 1220629) (lf 11678048302) (lf 1220629) (lf 1220629)) (node (lf 103916265447603) (lf 8264925065921484406828) (lf 103916265447603) (lf 103916265447603)) (node (lf 123709085573265) (lf 1044959918455324698) (lf 123709085573265) (lf 123709085573265)) (node (lf 958547) (lf 91270202834976) (lf 958547) (lf 958547))) (node (node (lf 1318945) (lf 963865986695086126) (lf 1318945) (lf 1318945)) (node (lf 4094124085) (lf 8264979113515059462196) (lf 4094124085) (lf 4094124085)) (node (lf 103972048137830297449857048) (lf 81373255860236) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 136904835801273) (lf 8560145030894435418160) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1089541) (lf 3408175) (lf 1089541) (lf 1089541)) (node (lf 12550791339) (lf 1144040757645852679) (lf 12550791339) (lf 12550791339)) (node (lf 118211393167559) (lf 1117004865827897420) (lf 118211393167559) (lf 118211393167559)) (node (lf 134705812644005) (lf 118756785979406) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 7527046280383705464964) (lf 3424615) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7010555477762724118670) (lf 117661569302606) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724033677) (lf 9371981942711529554020) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859787) (lf 101165136543766) (lf 1859787) (lf 1859787))) (node (node (lf 1253401) (lf 14362001415) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424645268) (lf 1035922479812231212) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972369477) (lf 1022418281623388198) (lf 48933972369477) (lf 48933972369477)) (node (lf 1859763) (lf 8560172043696106668064) (lf 1859763) (lf 1859763))) (node (node (lf 11208532131) (lf 1135006071204577332) (lf 11208532131) (lf 11208532131)) (node (lf 138551150198964) (lf 8412724202890844700724) (lf 138551150198964) (lf 138551150198964)) (node (lf 14765670602) (lf 118756651761676) (lf 14765670602) (lf 14765670602)) (node (lf 14020088509751603462204) (lf 7969840217733447778360) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1368199) (lf 3473723) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651596) (lf 139649520484396) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436416069) (lf 9298167932724164952142) (lf 5436416069) (lf 5436416069)) (node (lf 128108608413863) (lf 87970862596116) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3288473615) (lf 3359091) (lf 3288473615) (lf 3288473615)) (node (lf 91882494582086001678942224) (lf 123159664394326) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232104501263) (lf 1022431474018287628) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906676941) (lf 120956346138646) (lf 15906676941) (lf 15906676941))) (node (node (lf 12416393365) (lf 16912523388) (lf 12416393365) (lf 12416393365)) (node (lf 1107986675349635222) (lf 9150503890549486485550) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 48934106488855) (lf 1022431477239513148) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114357) (lf 6789194542823244169252) (lf 16712114357) (lf 16712114357))) (node (node (lf 8412490009117514285188) (lf 112157702848519) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200551866543) (lf 8265069188806141919290) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825498701911) (lf 7674521152677973508110) (lf 69825498701911) (lf 69825498701911)) (node (lf 140204243271870) (lf 891816086621175868) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1253521) (lf 3195211) (lf 1253521) (lf 1253521)) (node (lf 130303739076749) (lf 113261777895476) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 1135033558256894036) (lf 1663051) (lf 1663051)) (node (lf 66527500738601) (lf 107762072190996) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14027071633) (lf 3441021) (lf 14027071633) (lf 14027071633)) (node (lf 12148170899) (lf 138553766936676) (lf 12148170899) (lf 12148170899)) (node (lf 1071971074416623758) (lf 15234924564) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7449731119) (lf 103364428267546) (lf 7449731119) (lf 7449731119))) (node (node (lf 4228128783) (lf 1035922481221517356) (lf 4228128783) (lf 4228128783)) (node (lf 1531963) (lf 9371909855430677545006) (lf 1531963) (lf 1531963)) (node (lf 1108004270018969750) (lf 1044959922079203408) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17114783975) (lf 101166210285606) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825541159) (lf 125353251864660) (lf 3825541159) (lf 3825541159)) (node (lf 1441185969377509408) (lf 8486511182484352008250) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 53332555800657) (lf 7674566188674247294990) (lf 53332555800657) (lf 53332555800657)) (node (lf 3195149) (lf 118760007204926) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 13959413840) (lf 1335429)) (node (lf 3020251171) (lf 123154362925152) (lf 3020251171) (lf 3020251171)) (node (lf 8412634141899923931268) (lf 8265105227498765598796) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876195) (lf 846754801579950094) (lf 1876195) (lf 1876195))) (node (node (lf 11476885643) (lf 3375457) (lf 11476885643) (lf 11476885643)) (node (lf 97318524510351) (lf 139650460008506) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114947140) (lf 1026943867859796064) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909387) (lf 7231844335302459260950) (lf 909387) (lf 909387))) (node (node (lf 83418980840614172431630340) (lf 12080701492) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447589) (lf 7600977387255553949740) (lf 103916265447589) (lf 103916265447589)) (node (lf 8265082710607389065360) (lf 1022435873407041568) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974899) (lf 792721501656055840) (lf 974899) (lf 974899))) (node (node (lf 6509830169) (lf 1116988374025961518) (lf 6509830169) (lf 6509830169)) (node (lf 68723570860085) (lf 8265060178308352278580) (lf 68723570860085) (lf 68723570860085)) (node (lf 136903762043081) (lf 87970325725196) (lf 136903762043081) (lf 136903762043081)) (node (lf 9187586568371679461560) (lf 8117450194722365145136) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 565253) (lf 3211569) (lf 565253) (lf 565253)) (node (lf 6862972516324592599178) (lf 98967589650476) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 127008023044291) (lf 963883575726997582) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074085041039229124) (lf 127552879132686) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 5301985295) (lf 3359083) (lf 5301985295) (lf 5301985295)) (node (lf 8781505959783715618958) (lf 13825343566) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121509793800333) (lf 9372063007504822370404) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 103364159832086) (lf 1941613) (lf 1941613))) (node (node (lf 5972893719) (lf 15301640199) (lf 5972893719) (lf 5972893719)) (node (lf 12819308695) (lf 810743597954924590) (lf 12819308695) (lf 12819308695)) (node (lf 51133264076869) (lf 1044959919260631078) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389599349) (lf 108862389141536) (lf 8389599349) (lf 8389599349))) (node (node (lf 55528894308389) (lf 963872583764852794) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228341807) (lf 8486529193584326639668) (lf 4228341807) (lf 4228341807)) (node (lf 14094516378) (lf 5534689832924518449166) (lf 14094516378) (lf 14094516378)) (node (lf 139104597409980) (lf 107764488110136) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 598033) (lf 3408193) (lf 598033) (lf 598033)) (node (lf 97318390292621) (lf 113261375242286) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047094345) (lf 9150621001731984375886) (lf 7047094345) (lf 7047094345)) (node (lf 9076843046387410583718) (lf 90169885884436) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5435957261) (lf 3252619) (lf 5435957261) (lf 5435957261)) (node (lf 97318457409704) (lf 136353804124246) (lf 97318457409704) (lf 97318457409704)) (node (lf 100949364644900102929432590) (lf 1022398488803180558) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906480301) (lf 6493974574551758274586) (lf 15906480301) (lf 15906480301))) (node (node (lf 14564139161) (lf 17046683655) (lf 14564139161) (lf 14564139161)) (node (lf 8120639541) (lf 9150512897748741242926) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038389123694614) (lf 1044959920871243838) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1135043461982748852) (lf 101166076067876) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 56628003282983) (lf 963883578881130574) (lf 56628003282983) (lf 56628003282983)) (node (lf 4228358193) (lf 9371873833230728282170) (lf 4228358193) (lf 4228358193)) (node (lf 8523620447) (lf 82472901722126) (lf 8523620447) (lf 8523620447)) (node (lf 3162371) (lf 972880879913992252) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1646745) (lf 3490125) (lf 1646745) (lf 1646745)) (node (lf 8707655931444491223180) (lf 125356405981236) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893214411) (lf 1135043453861691476) (lf 13893214411) (lf 13893214411)) (node (lf 128108608659625) (lf 8560262109091584475156) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1543675923) (lf 3359103) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 138553901154406) (lf 12550824099) (lf 12550824099)) (node (lf 62127843434573) (lf 1022425977131155478) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114718415) (lf 891797394923503642) (lf 17114718415) (lf 17114718415))) (node (node (lf 4228079639) (lf 1116987274514333740) (lf 4228079639) (lf 4228079639)) (node (lf 94905178115550791936065562) (lf 9371954891426951331886) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 48934106603593) (lf 1022438076188426328) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023655) (lf 7969930279830390702118) (lf 2023655) (lf 2023655))) (node (node (lf 7046766629) (lf 136347495596039) (lf 7046766629) (lf 7046766629)) (node (lf 5033730115) (lf 1026922977138868282) (lf 5033730115) (lf 5033730115)) (node (lf 12986944728738600517712) (lf 87970459942926) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326221) (lf 108864805060676) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 90119) (lf 3195157) (lf 8560280149878373056580) (lf 90119)) (node (lf 11879653543) (lf 1035945570965700694) (lf 11879653543) (lf 11879653543)) (node (lf 14161600707) (lf 7896134317226884448332) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961569) (lf 91268994875406) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1812045835) (lf 3211601) (lf 1812045835) (lf 1812045835)) (node (lf 26941189349415) (lf 139650057355316) (lf 26941189349415) (lf 26941189349415)) (node (lf 1695947) (lf 9298167937122211463254) (lf 1695947) (lf 1695947)) (node (lf 1117020816129425576) (lf 6493947550754970746902) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 12013707411) (lf 3506559) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286629) (lf 138555109113976) (lf 33538930286629) (lf 33538930286629)) (node (lf 62128917192777) (lf 15234940950) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992464) (lf 120956614574106) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 4228046863) (lf 837765197128482862) (lf 4228046863) (lf 4228046863)) (node (lf 105015911276699) (lf 9150620984139798331438) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769429) (lf 1044959922884509788) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872496543863466164280) (lf 7231952435987167510576) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1204363) (lf 3309863) (lf 14764720220) (lf 1204363)) (node (lf 3154468875) (lf 125353251962980) (lf 3154468875) (lf 3154468875)) (node (lf 47834057990211) (lf 9371954907919625748556) (lf 47834057990211) (lf 47834057990211)) (node (lf 57731139018789) (lf 7674728318260832927758) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9887797105876965343236) (lf 3375461) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131404458762415) (lf 125358016593996) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827939109294114897932) (lf 9371981940512506298464) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958125) (lf 8560009908611962896406) (lf 1958125) (lf 1958125))) (node (node (lf 98966248267908) (lf 13825064967) (lf 98966248267908) (lf 98966248267908)) (node (lf 134702591025301) (lf 9371909854331165917228) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728595) (lf 1022420480512458788) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 8117414157129253093408) (lf 2007267) (lf 2007267))) (node (node (lf 15033704592) (lf 98961684070407) (lf 15033704592) (lf 15033704592)) (node (lf 68723570810925) (lf 9298086853637220974644) (lf 68723570810925) (lf 68723570810925)) (node (lf 1008925627905540248) (lf 7674638245168773726220) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1007675) (lf 8117504237917893689392) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1105927) (lf 3424565) (lf 1105927) (lf 1105927)) (node (lf 33538124898317) (lf 117659287601196) (lf 33538124898317) (lf 33538124898317)) (node (lf 8486466157489772093574) (lf 963883577471844430) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1892455) (lf 675621314274443284) (lf 1892455) (lf 1892455))) (node (node (lf 927820697673220230) (lf 3375473) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3288719401) (lf 15033172052) (lf 3288719401) (lf 3288719401)) (node (lf 8707854109071898132620) (lf 9372063008604333998182) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389501029) (lf 882787996645490710) (lf 8389501029) (lf 8389501029))) (node (node (lf 5972959257) (lf 917509) (lf 5972959257) (lf 5972959257)) (node (lf 12013854871) (lf 837765195719196718) (lf 12013854871) (lf 12013854871)) (node (lf 102762974726248130400632852) (lf 1044959919931719728) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566549) (lf 972865486751203360) (lf 8389566549) (lf 8389566549))) (node (node (lf 99517413499043) (lf 927853682350473292) (lf 99517413499043) (lf 99517413499043)) (node (lf 1040447) (lf 1135006070466281524) (lf 1040447) (lf 1040447)) (node (lf 68725718556749) (lf 81373390077966) (lf 68725718556749) (lf 68725718556749)) (node (lf 69826975096895) (lf 127555697705016) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 1253511) (lf 3195205) (lf 1253511) (lf 1253511)) (node (lf 97318390243469) (lf 126455514972206) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012103) (lf 1144027563506401358) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642343) (lf 8560081965106489327636) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10805715087) (lf 3473785) (lf 10805715087) (lf 10805715087)) (node (lf 1466419) (lf 15033303136) (lf 1466419) (lf 1466419)) (node (lf 131405666967695) (lf 15234875406) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584211023) (lf 8560009910810986151962) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214813719) (lf 918828887084204039) (lf 2214813719) (lf 2214813719)) (node (lf 12416622745) (lf 95665028497454) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415255) (lf 124807858077766) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800679) (lf 107763145932836) (lf 8523800679) (lf 8523800679))) (node (node (lf 11745419427) (lf 1117005966212005966) (lf 11745419427) (lf 11745419427)) (node (lf 4094107697) (lf 8265105217603160948794) (lf 4094107697) (lf 4094107697)) (node (lf 1843297) (lf 693632414249074702) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 7674728344649111994430) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 286731) (lf 3326229) (lf 114362497499206) (lf 286731)) (node (lf 12416524453) (lf 1144031962022789206) (lf 12416524453) (lf 12416524453)) (node (lf 55531042086981) (lf 927853680941187148) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013430876934635680) (lf 7674638246268285353998) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 9597722763) (lf 3490133) (lf 9597722763) (lf 9597722763)) (node (lf 34637770711055) (lf 117660227125306) (lf 34637770711055) (lf 34637770711055)) (node (lf 1679437) (lf 9298194958719975735382) (lf 1679437) (lf 1679437)) (node (lf 1117020815994978472) (lf 7674539171474529533974) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 14161207443) (lf 139646903238663) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 7527055302971760164908) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 101553901350691461164236816) (lf 1022425977399590938) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488242360368) (lf 90170691190816) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10551960982613844508686) (lf 927837185984806919) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 846779546229620890) (lf 9298276001523035996206) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 103971162662587912732344344) (lf 5903624713299868942348) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136905775325369) (lf 103365904662576) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1597587) (lf 3457325) (lf 1597587) (lf 1597587)) (node (lf 12550774955) (lf 126452763590758) (lf 12550774955) (lf 12550774955)) (node (lf 98531217785703672605851654) (lf 9150621000632472748108) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307766132933) (lf 7969930266636251168782) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 112711552868493) (lf 3506533) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015105872015) (lf 138552156323916) (lf 105015105872015) (lf 105015105872015)) (node (lf 121509793849485) (lf 9298276029010826690656) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958115) (lf 792716004097916950) (lf 1958115) (lf 1958115))) (node (node (lf 14429659287) (lf 1106004) (lf 14429659287) (lf 14429659287)) (node (lf 9002857885867424759956) (lf 9298167914032467279916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 1044959919126413348) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 855771896439357472) (lf 2023635) (lf 2023635))) (node (node (lf 2885984291) (lf 98964972896308) (lf 2885984291) (lf 2885984291)) (node (lf 139100905971885) (lf 1144013269855010868) (lf 139100905971885) (lf 139100905971885)) (node (lf 1117015867454455960) (lf 103363488743436) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 14020088513050675216444) (lf 120958090969136) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 581639) (lf 3359035) (lf 581639) (lf 581639)) (node (lf 33538124849165) (lf 11543642156) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436416071) (lf 8412724217184495861838) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563297027211302) (lf 6789122476433113088020) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1187857) (lf 3482023) (lf 1187857) (lf 1187857)) (node (lf 7583703085) (lf 16643981396) (lf 7583703085) (lf 7583703085)) (node (lf 52232238784583) (lf 1022407284762116108) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389500973) (lf 114359276273686) (lf 8389500973) (lf 8389500973))) (node (node (lf 12416393367) (lf 16644087928) (lf 12416393367) (lf 12416393367)) (node (lf 855785096216887446) (lf 918829987132964910) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1761367) (lf 12348842040) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 1044923081460269088) (lf 7852433461) (lf 7852433461))) (node (node (lf 125905692598437) (lf 1026932874152804428) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341871) (lf 918836586081779770) (lf 8523341871) (lf 8523341871)) (node (lf 139103322218701) (lf 7010438366023221690382) (lf 139103322218701) (lf 139103322218701)) (node (lf 14093884496544365527102) (lf 8117450201319434911804) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1253509) (lf 3211591) (lf 1253509) (lf 1253509)) (node (lf 130304007577741) (lf 139649654702126) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564335817) (lf 1135024762163740756) (lf 14564335817) (lf 14564335817)) (node (lf 62129454227529) (lf 7305766418486741418004) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11879456909) (lf 3375485) (lf 11879456909) (lf 11879456909)) (node (lf 1482931) (lf 126459138850916) (lf 1482931) (lf 1482931)) (node (lf 936862535504150670) (lf 1022431474555158548) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7449927727) (lf 792718203121172506) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214780943) (lf 1008900883457245228) (lf 2214780943) (lf 2214780943)) (node (lf 136901614280873) (lf 8412679163596036030510) (lf 136901614280873) (lf 136901614280873)) (node (lf 972895731106496662) (lf 990906273875329104) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16712130791) (lf 127554355527716) (lf 16712130791) (lf 16712130791))) (node (node (lf 1384489) (lf 1144027564110495822) (lf 1384489) (lf 1384489)) (node (lf 1441185969646010416) (lf 9298122885732774887482) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 53332690018385) (lf 6936696425724523053070) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293449) (lf 108864402407486) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490079) (lf 8117540284307098763344) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 1026943869403299936) (lf 15637881001) (lf 15637881001)) (node (lf 125907840311491) (lf 112157702914124) (lf 125907840311491) (lf 125907840311491)) (node (lf 1013430876934635680) (lf 828740403070435342) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 10403045515) (lf 3227993) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122137102) (lf 12483166266) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535388872717) (lf 1144031961552912470) (lf 44535388872717) (lf 44535388872717)) (node (lf 893003) (lf 84672461881366) (lf 893003) (lf 893003))) (node (node (lf 46732801122323) (lf 12080021509) (lf 46732801122323) (lf 46732801122323)) (node (lf 101716973740197) (lf 8264952087519248678956) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085556937) (lf 15234973722) (lf 123709085556937) (lf 123709085556937)) (node (lf 958515) (lf 7674638256163890004000) (lf 958515) (lf 958515))) (node (node (lf 270361) (lf 1026916381478387758) (lf 270361) (lf 270361)) (node (lf 4094124077) (lf 8412553066105004310580) (lf 4094124077) (lf 4094124077)) (node (lf 123709622509769) (lf 675616916227932172) (lf 123709622509769) (lf 123709622509769)) (node (lf 1121531563521933528) (lf 104465416306736) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 106501) (lf 3457327) (lf 106501) (lf 106501)) (node (lf 11745452171) (lf 138547391594608) (lf 11745452171) (lf 11745452171)) (node (lf 127007486189767) (lf 1135019264605814860) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108474179749) (lf 990869989656068110) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 918828891447050372) (lf 3457383) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959783715651750) (lf 123159127523406) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306960662733) (lf 1135032458745348196) (lf 130306960662733) (lf 130306960662733)) (node (lf 1859755) (lf 7305757412386998288406) (lf 1859755) (lf 1859755))) (node (node (lf 1677910037) (lf 15033475168) (lf 1677910037) (lf 1677910037)) (node (lf 12819308723) (lf 9150620983040286703660) (lf 12819308723) (lf 12819308723)) (node (lf 48933972369429) (lf 1022420480646676518) (lf 48933972369429) (lf 48933972369429)) (node (lf 1728691) (lf 107762877497376) (lf 1728691) (lf 1728691))) (node (node (lf 12013838499) (lf 918836587491065914) (lf 12013838499) (lf 12013838499)) (node (lf 138551150198956) (lf 1008905280094470196) (lf 138551150198956) (lf 138551150198956)) (node (lf 14765670554) (lf 120955675049996) (lf 14765670554) (lf 14765670554)) (node (lf 139104664395965) (lf 103366441533496) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1630343) (lf 3522875) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307602444) (lf 98967723868206) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5973286981) (lf 9371954909019137376334) (lf 5973286981) (lf 5973286981)) (node (lf 131407143297191) (lf 6493992585651732906004) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5435957263) (lf 3391859) (lf 5435957263) (lf 5435957263)) (node (lf 97318524526761) (lf 125358687682646) (lf 97318524526761) (lf 97318524526761)) (node (lf 100949364644900102929465414) (lf 1022435872064864268) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676909) (lf 1044917583902130198) (lf 15906676909) (lf 15906676909))) (node (node (lf 14563877013) (lf 16912449543) (lf 14563877013) (lf 14563877013)) (node (lf 1107989974287171734) (lf 9298077843139431333934) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 52232641372183) (lf 1044959920737026108) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980549861) (lf 6936768495413189017636) (lf 16980549861) (lf 16980549861))) (node (node (lf 8412526037914533249156) (lf 1117004866700378188) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325167) (lf 8412643141396086767674) (lf 17114325167) (lf 17114325167)) (node (lf 6510338135) (lf 7969669057857863204878) (lf 6510338135) (lf 6510338135)) (node (lf 17114775742) (lf 108864268189756) (lf 17114775742) (lf 17114775742)))) (node (node (node (lf 1384593) (lf 3375437) (lf 1384593) (lf 1384593)) (node (lf 130304812884109) (lf 12080283700) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302231115) (lf 136347495825492) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642313) (lf 891794096388620308) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14027202705) (lf 3473789) (lf 14027202705) (lf 14027202705)) (node (lf 1532083) (lf 139653278580836) (lf 1532083) (lf 1532083)) (node (lf 1071970524325265550) (lf 1022405086409916438) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17114718439) (lf 855768597904474138) (lf 17114718439) (lf 17114718439))) (node (node (lf 6375612431) (lf 1035922479140667399) (lf 6375612431) (lf 6375612431)) (node (lf 94905178124558541550665770) (lf 8412724199592309817390) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1108003719927611542) (lf 13959454800) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114783959) (lf 103365233573926) (lf 17114783959) (lf 17114783959))) (node (node (lf 7046766631) (lf 126452763508820) (lf 7046766631) (lf 7046766631)) (node (lf 1441184869865881632) (lf 1008908578629353530) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 53332555800609) (lf 7969714093854136991758) (lf 53332555800609) (lf 53332555800609)) (node (lf 3244301) (lf 120959030493246) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 127557308317776) (lf 1597573)) (node (lf 3959791659) (lf 1135030260326170720) (lf 3959791659) (lf 3959791659)) (node (lf 1026930679425286276) (lf 9298122895628379537484) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892579) (lf 103363622961166) (lf 1892579) (lf 1892579))) (node (node (lf 13624369291) (lf 3408225) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155303) (lf 113263388508236) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344237589254090412032012) (lf 9298185957018279116896) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 909355) (lf 7674566193072293806102) (lf 909355) (lf 909355))) (node (node (lf 810731505810817156) (lf 12483338298) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447573) (lf 8265060173910305767468) (lf 103916265447573) (lf 103916265447573)) (node (lf 941365585509941392) (lf 1044959918857977888) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 811059) (lf 96767761055776) (lf 811059) (lf 811059))) (node (node (lf 6509830161) (lf 1135002772535476270) (lf 6509830161) (lf 6509830161)) (node (lf 68723570860077) (lf 918833287546896436) (lf 68723570860077) (lf 68723570860077)) (node (lf 136903762043033) (lf 6493992581253686394892) (lf 136903762043033) (lf 136903762043033)) (node (lf 1121531562716496056) (lf 882802290296651824) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1155205) (lf 3244337) (lf 1155205) (lf 1155205)) (node (lf 1417261) (lf 102266124582956) (lf 1417261) (lf 1417261)) (node (lf 127008023109831) (lf 113257214541902) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003074085041039229092) (lf 5682272796012252938260) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 81605370723237347941498886) (lf 3391851) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959233624260750) (lf 136353267253326) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629901) (lf 1117019159479058534) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194661) (lf 7674701301061115166742) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214797333) (lf 15301927012) (lf 2214797333) (lf 2214797333)) (node (lf 16577454265) (lf 9297969756748374245422) (lf 16577454265) (lf 16577454265)) (node (lf 51133264076821) (lf 15235072038) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121131109) (lf 7969930276531855818784) (lf 8121131109) (lf 8121131109))) (node (node (lf 55528894341157) (lf 1026922978548154426) (lf 55528894341157) (lf 55528894341157)) (node (lf 516155) (lf 1026919678603984948) (lf 516155) (lf 516155)) (node (lf 1810525) (lf 5682263785514463297550) (lf 1810525) (lf 1810525)) (node (lf 139104597278908) (lf 114361557975096) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 598041) (lf 3440961) (lf 598041) (lf 598041)) (node (lf 103915460059301) (lf 11677630510) (lf 103915460059301) (lf 103915460059301)) (node (lf 7047159881) (lf 9298194954321929224270) (lf 7047159881) (lf 7047159881)) (node (lf 9076870067985174806694) (lf 91269397528596) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288604689) (lf 3375481) (lf 3288604689) (lf 3288604689)) (node (lf 797232803100295312) (lf 138552827412566) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 100949364644899552838074382) (lf 1022401787338113038) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135037413527748780) (lf 7010483408616565243930) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1269787) (lf 783720902088310828) (lf 1269787) (lf 1269787)) (node (lf 8120639529) (lf 9298086850338686091310) (lf 8120639529) (lf 8120639529)) (node (lf 119311441748167) (lf 15235268670) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 103365099356196) (lf 2023543) (lf 2023543))) (node (node (lf 10846892702916925472774) (lf 963883579015348302) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 4228358177) (lf 963872580610719802) (lf 4228358177) (lf 4228358177)) (node (lf 69825364418639) (lf 6493947546356924235790) (lf 69825364418639) (lf 69825364418639)) (node (lf 3416479) (lf 118759872987196) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646761) (lf 3359055) (lf 1646761) (lf 1646761)) (node (lf 8707709976289488486540) (lf 126455917625396) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980291) (lf 8412724221582542372950) (lf 13758980291) (lf 13758980291)) (node (lf 136904835915977) (lf 8560280123490093989908) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1812111379) (lf 3383707) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 139653412798566) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192783) (lf 1022431474689376278) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718383) (lf 936833391197290522) (lf 17114718383) (lf 17114718383))) (node (node (lf 6375563287) (lf 1135001673023848492) (lf 6375563287) (lf 6375563287)) (node (lf 105016045559987) (lf 8486529190285791756334) (lf 105016045559987) (lf 105016045559987)) (node (lf 66526426882133) (lf 124809066037336) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023639) (lf 114360350015526) (lf 2023639) (lf 2023639))) (node (node (lf 3825606697) (lf 138547391594580) (lf 3825606697) (lf 3825606697)) (node (lf 13356277955) (lf 1135009369001164858) (lf 13356277955) (lf 13356277955)) (node (lf 12986944728738600517664) (lf 6493992582353198022670) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162383) (lf 936856480941473860) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 155655) (lf 3227925) (lf 120959433146436) (lf 155655)) (node (lf 12416524455) (lf 1117010364258517078) (lf 12416524455) (lf 12416524455)) (node (lf 1613893) (lf 8265069198701746569292) (lf 1613893) (lf 1613893)) (node (lf 123709890896033) (lf 6789194530728616263694) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 2885787659) (lf 3244369) (lf 2885787659) (lf 2885787659)) (node (lf 34637904994343) (lf 112162668904506) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893197963) (lf 9371954913417183887446) (lf 13893197963) (lf 13893197963)) (node (lf 1049465172316979368) (lf 7010456384819777716246) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14161191059) (lf 3539327) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286613) (lf 139654620758136) (lf 33538930286613) (lf 33538930286613)) (node (lf 62128917192721) (lf 1022407285701640218) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312605488510992432) (lf 1044919782925385754) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 6375530511) (lf 918829990421299246) (lf 6375530511) (lf 6375530511)) (node (lf 105015911211163) (lf 9298194936729743179822) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287332377) (lf 15235514460) (lf 53332287332377) (lf 53332287332377)) (node (lf 13872496543863466033208) (lf 828759094768107568) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1335435) (lf 3375405) (lf 127558113624156) (lf 1335435)) (node (lf 3959775243) (lf 125351842578439) (lf 3959775243) (lf 3959775243)) (node (lf 56630151012419) (lf 8486529206778466173004) (lf 56630151012419) (lf 56630151012419)) (node (lf 107598678076773038304280644) (lf 107761669537806) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 81000834017446539126980612) (lf 3391845) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403519221903) (lf 126457528238156) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082885) (lf 1117015860944175200) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941731) (lf 87970996813846) (lf 1941731) (lf 1941731))) (node (node (lf 1237015) (lf 688133) (lf 1237015) (lf 1237015)) (node (lf 134702322458773) (lf 8412724198492798189612) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839167571) (lf 1022421580024102948) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 846764697184600096) (lf 2007251) (lf 2007251))) (node (node (lf 123156108083344) (lf 1008905281503756340) (lf 123156108083344) (lf 123156108083344)) (node (lf 103916399665325) (lf 1026919677798547508) (lf 103916399665325) (lf 103916399665325)) (node (lf 1117015867454570648) (lf 8117360102938608271372) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2072701) (lf 114361021104176) (lf 2072701) (lf 2072701)))) (node (node (node (lf 122887) (lf 3473717) (lf 122887) (lf 122887)) (node (lf 33538393350181) (lf 123156845821996) (lf 33538393350181) (lf 33538393350181)) (node (lf 8486466157489704943750) (lf 9150548944137946316878) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273252903) (lf 82473304375316) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7600842263877932630150) (lf 3408241) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3288719377) (lf 15301640276) (lf 3288719377) (lf 3288719377)) (node (lf 8707854107422429315212) (lf 1135043453861691504) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693645) (lf 107762206408726) (lf 7315693645) (lf 7315693645))) (node (node (lf 5973155865) (lf 1089648) (lf 5973155865) (lf 5973155865)) (node (lf 12819161239) (lf 9297996778346138517550) (lf 12819161239) (lf 12819161239)) (node (lf 102762974708232082422267924) (lf 15235153968) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8389566517) (lf 118757993938976) (lf 8389566517) (lf 8389566517))) (node (node (lf 125905692565667) (lf 112159112200268) (lf 125905692565667) (lf 125905692565667)) (node (lf 4228341807) (lf 7600977394952135344186) (lf 4228341807) (lf 4228341807)) (node (lf 15101305037) (lf 5682272792713718054926) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544902529118) (lf 8117423179721670639676) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1384583) (lf 3227973) (lf 1384583) (lf 1384583)) (node (lf 130304007577765) (lf 11677859886) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027399365) (lf 9298276019115222040654) (lf 14027399365) (lf 14027399365)) (node (lf 62129454243913) (lf 96766955749396) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11879456911) (lf 3506553) (lf 11879456911) (lf 11879456911)) (node (lf 3959857203) (lf 136354475212896) (lf 3959857203) (lf 3959857203)) (node (lf 113813078204559) (lf 1022401787740766228) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584210991) (lf 87971265249306) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214813711) (lf 927836090164428844) (lf 2214813711) (lf 2214813711)) (node (lf 16711622837) (lf 1135002771931168814) (lf 16711622837) (lf 16711622837)) (node (lf 118211661586583) (lf 1044959921408114758) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800663) (lf 114360215797796) (lf 8523800663) (lf 8523800663))) (node (node (lf 15503515811) (lf 1135020364721520718) (lf 15503515811) (lf 15503515811)) (node (lf 4094107681) (lf 8412679170193105797178) (lf 4094107681) (lf 4094107681)) (node (lf 53332690051161) (lf 84671925010446) (lf 53332690051161) (lf 53332690051161)) (node (lf 3211529) (lf 882809986878046270) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548875) (lf 3162391) (lf 118760544075846) (lf 548875)) (node (lf 15637749925) (lf 1144031961552699399) (lf 15637749925) (lf 15637749925)) (node (lf 97926090784102505085681668) (lf 9150512914241415659596) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709823844512) (lf 8560081961807954444302) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 10403029131) (lf 3424599) (lf 10403029131) (lf 10403029131)) (node (lf 91276186993368266130636814) (lf 123157785346106) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535388921869) (lf 9371981935014948159574) (lf 44535388921869) (lf 44535388921869)) (node (lf 909421) (lf 8117261029244364079126) (lf 909421) (lf 909421))) (node (node (lf 12013756563) (lf 11543814188) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025198314593337364) (lf 7600842279266732589100) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085573325) (lf 1022431474957811738) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312604388730732592) (lf 7674593220167616217120) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10551960982613844475918) (lf 927837189810274350) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 855786745484361882) (lf 7527109350565335220276) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 103972048106303450790821912) (lf 6051198665889813790732) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 136905641238745) (lf 7969849220534656024624) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1597603) (lf 3522861) (lf 1597603) (lf 1597603)) (node (lf 11611234443) (lf 1117019160351539302) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821732469624815622) (lf 9298194953222417596492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307766132901) (lf 114358739402766) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 774698310208405636) (lf 3539301) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403384938639) (lf 139651667968076) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510062301381) (lf 9372081019704308629600) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958091) (lf 96767089967126) (lf 1958091) (lf 1958091))) (node (node (lf 14429642899) (lf 14362001413) (lf 14429642899) (lf 14429642899)) (node (lf 9002839869819446395028) (lf 9371954890327439704108) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728707) (lf 15235055652) (lf 1728707) (lf 1728707)) (node (lf 2023603) (lf 104464342564896) (lf 2023603) (lf 2023603))) (node (node (lf 3422855203) (lf 1116991671687872519) (lf 3422855203) (lf 3422855203)) (node (lf 103916332548268) (lf 8265105214304626065460) (lf 103916332548268) (lf 103916332548268)) (node (lf 14832787611) (lf 107761535320076) (lf 14832787611) (lf 14832787611)) (node (lf 14020088513050138345532) (lf 11811930160) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1171591) (lf 3391803) (lf 1171591) (lf 1171591)) (node (lf 90671650296583557193433100) (lf 136350985551916) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5973286983) (lf 1008919573745631310) (lf 5973286983) (lf 5973286983)) (node (lf 131407277777095) (lf 7969714097152671875092) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1140973581) (lf 3506545) (lf 1140973581) (lf 1140973581)) (node (lf 7583703081) (lf 16912449620) (lf 7583703081) (lf 7583703081)) (node (lf 44535523106831) (lf 1022418279878557708) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315497005) (lf 972859989193064470) (lf 7315497005) (lf 7315497005))) (node (node (lf 14563877015) (lf 16643981319) (lf 14563877015) (lf 14563877015)) (node (lf 1107989974287270054) (lf 8265060175009817395246) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 52232775721031) (lf 15235219512) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980582645) (lf 10738188320) (lf 16980582645) (lf 16980582645))) (node (node (lf 125906229502117) (lf 1035940073407561804) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819325103) (lf 9150503897146556252218) (lf 12819325103) (lf 12819325103)) (node (lf 138553499295948) (lf 7231799294908138962958) (lf 138553499295948) (lf 138553499295948)) (node (lf 115457101795695841518534718) (lf 107764756545596) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1384581) (lf 3227975) (lf 1384581) (lf 1384581)) (node (lf 103915460010125) (lf 102266661453876) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638077641) (lf 123152819290196) (lf 15638077641) (lf 15638077641)) (node (lf 62129454227497) (lf 104463537258516) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14026940557) (lf 3391869) (lf 14026940557) (lf 14026940557)) (node (lf 12550840499) (lf 15301738596) (lf 12550840499) (lf 12550840499)) (node (lf 8781587041621250719886) (lf 1022435872601735188) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523735119) (lf 96767358402586) (lf 8523735119) (lf 8523735119))) (node (node (lf 4228128791) (lf 1026915281966759980) (lf 4228128791) (lf 4228128791)) (node (lf 136901614280857) (lf 8486466139891008454702) (lf 136901614280857) (lf 136901614280857)) (node (lf 1108004270019068054) (lf 1022438075651555408) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16712130775) (lf 8560081975002093977638) (lf 16712130775) (lf 16712130775))) (node (node (lf 2751782949) (lf 117656670355540) (lf 2751782949) (lf 2751782949)) (node (lf 1441185969646010400) (lf 9371909862027747311674) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 53332690018337) (lf 7010483402019495477262) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326217) (lf 114361960628286) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 118761215164496) (lf 1138821)) (node (lf 1400875) (lf 1035951068658057312) (lf 1400875) (lf 1400875)) (node (lf 125907840344261) (lf 1117004865827668044) (lf 125907840344261) (lf 125907840344261)) (node (lf 827491) (lf 101164599672846) (lf 827491) (lf 827491))) (node (node (lf 11476787339) (lf 3277145) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943849737030778894) (lf 136351925076026) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132727140365) (lf 9298276023513268551766) (lf 51132727140365) (lf 51132727140365)) (node (lf 892971) (lf 6789122477532624715798) (lf 892971) (lf 892971))) (node (node (lf 10182836929063844724740) (lf 12080685108) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973740181) (lf 810742498443296812) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085556881) (lf 1022408385615937568) (lf 123709085556881) (lf 123709085556881)) (node (lf 974947) (lf 7969786161343779700768) (lf 974947) (lf 974947))) (node (node (lf 270353) (lf 1035923580733145134) (lf 270353) (lf 270353)) (node (lf 8389107771) (lf 9371783757939645825076) (lf 8389107771) (lf 8389107771)) (node (lf 136904298930391) (lf 82472767504396) (lf 136904298930391) (lf 136904298930391)) (node (lf 1121531563521933496) (lf 7305793455477668479024) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 172037) (lf 3506479) (lf 172037) (lf 172037)) (node (lf 12550758563) (lf 1135043454465704056) (lf 12550758563) (lf 12550758563)) (node (lf 118211393151171) (lf 1144026463994773580) (lf 118211393151171) (lf 118211393151171)) (node (lf 130307497435301) (lf 1044913185855619086) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 918828891648401540) (lf 3260777) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781442908838841073806) (lf 125358150811726) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510062301325) (lf 1144039658134306916) (lf 121510062301325) (lf 121510062301325)) (node (lf 1663147) (lf 7969840199041750106134) (lf 1663147) (lf 1663147))) (node (node (lf 2214797335) (lf 15033491552) (lf 2214797335) (lf 2214797335)) (node (lf 12416606359) (lf 9298194935630231552044) (lf 12416606359) (lf 12416606359)) (node (lf 51132995625029) (lf 1022421580158320678) (lf 51132995625029) (lf 51132995625029)) (node (lf 1108019663920054450) (lf 891800693458386976) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 8338730055520019054755) (lf 927843786745823290) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 138551150149804) (lf 9298167918430513791028) (lf 138551150149804) (lf 138551150149804)) (node (lf 14765605018) (lf 9396011020) (lf 14765605018) (lf 14765605018)) (node (lf 139104127525053) (lf 855785090578890808) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 139271) (lf 3350935) (lf 139271) (lf 139271)) (node (lf 97318390292645) (lf 102266258800686) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047028805) (lf 1026933972255146062) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394310) (lf 7231862348601457147924) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2214731789) (lf 3424627) (lf 2214731789) (lf 2214731789)) (node (lf 97318524526737) (lf 126458199326806) (lf 97318524526737) (lf 97318524526737)) (node (lf 100949364581849158054887438) (lf 1044959917515800588) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16980484301) (lf 10067099670) (lf 16980484301) (lf 16980484301))) (node (node (lf 12416458905) (lf 16912539772) (lf 12416458905) (lf 12416458905)) (node (lf 1107989973884518550) (lf 7896134300734210031662) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 103367511432038939215151174) (lf 12617277500) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549813) (lf 8560081973902582349860) (lf 16980549813) (lf 16980549813))) (node (node (lf 8412526040113757855876) (lf 1135019265209892940) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139650796044462) (lf 927843785336537146) (lf 139650796044462) (lf 139650796044462)) (node (lf 69825498701903) (lf 8117243010447808053262) (lf 69825498701903) (lf 69825498701903)) (node (lf 17114710206) (lf 114361826410556) (lf 17114710206) (lf 17114710206)))) (node (node (node (lf 1646737) (lf 3440973) (lf 1646737) (lf 1646737)) (node (lf 6936768500368374268044) (lf 117659824472116) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302214667) (lf 138546787516500) (lf 5302214667) (lf 5302214667)) (node (lf 108807751456828358694338600) (lf 108861583835156) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7674638256168252850316) (lf 3506557) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1466531) (lf 15435956326) (lf 1466531) (lf 1466531)) (node (lf 1712209) (lf 1022407285433204758) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 104463939911706) (lf 16040911055) (lf 16040911055))) (node (node (lf 6375858209) (lf 94566926385196) (lf 6375858209) (lf 6375858209)) (node (lf 94905178124558541550665754) (lf 1008901981559586862) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777753) (lf 15235416144) (lf 1777753) (lf 1777753)) (node (lf 2089207) (lf 104464745218086) (lf 2089207) (lf 2089207))) (node (node (lf 3288670245) (lf 8926396500) (lf 3288670245) (lf 3288670245)) (node (lf 1597507) (lf 9298167921729048674362) (lf 1597507) (lf 1597507)) (node (lf 53332555735073) (lf 8117288046444081840142) (lf 53332555735073) (lf 53332555735073)) (node (lf 3260685) (lf 12751454270) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 8560280160873489334360) (lf 1138823)) (node (lf 3020251147) (lf 1144037459110920199) (lf 3020251147) (lf 3020251147)) (node (lf 1026932878448541828) (lf 8412724216084984234060) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859779) (lf 7674701296663068655630) (lf 1859779) (lf 1859779))) (node (node (lf 7453250302387237781643) (lf 3473761) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 13690896460) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827885064449117683724) (lf 9371972933313251541088) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 811051) (lf 7969714098252183502870) (lf 811051) (lf 811051))) (node (node (lf 83572884127876) (lf 13691297868) (lf 83572884127876) (lf 83572884127876)) (node (lf 134702859493557) (lf 8265069181109560524844) (lf 134702859493557) (lf 134702859493557)) (node (lf 1008921229322190992) (lf 15235022880) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 679987) (lf 828750298675085344) (lf 679987) (lf 679987))) (node (node (lf 10805772432) (lf 837768495663366196) (lf 10805772432) (lf 10805772432)) (node (lf 4094074925) (lf 9298077846437966217268) (lf 4094074925) (lf 4094074925)) (node (lf 136904298930377) (lf 90169349013516) (lf 136904298930377) (lf 136904298930377)) (node (lf 1121530463204868280) (lf 107763951239216) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1220741) (lf 3309873) (lf 1220741) (lf 1220741)) (node (lf 26941055131685) (lf 112161729380396) (lf 26941055131685) (lf 26941055131685)) (node (lf 7896134315035445444742) (lf 1135020364117213262) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8707908163813707907236) (lf 5903633724897170210836) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 113811198713999) (lf 3457387) (lf 113811198713999) (lf 113811198713999)) (node (lf 1450033) (lf 138552290541646) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132676) (lf 1135033558256975974) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389533805) (lf 855766398881218582) (lf 8389533805) (lf 8389533805))) (node (node (lf 3825410069) (lf 15436128358) (lf 3825410069) (lf 3825410069)) (node (lf 12416508055) (lf 7527109347266800336942) (lf 12416508055) (lf 12416508055)) (node (lf 48933972254741) (lf 1022418282294476848) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121131093) (lf 8117504229121800667168) (lf 8121131093) (lf 8121131093))) (node (node (lf 88253503491431971867082756) (lf 102263507779642) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341883) (lf 9298185932829023305780) (lf 8523341883) (lf 8523341883)) (node (lf 53332555767885) (lf 5903624714399380570126) (lf 53332555767885) (lf 53332555767885)) (node (lf 139104060407996) (lf 118759604551736) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 598057) (lf 3473729) (lf 598057) (lf 598057)) (node (lf 95119232770189) (lf 117659421818926) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490512069) (lf 9371981930616901648462) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 6789194534027151147028) (lf 1908841) (lf 1908841))) (node (node (lf 5436088337) (lf 3408249) (lf 5436088337) (lf 5436088337)) (node (lf 97318457409680) (lf 139652339056726) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912858300559) (lf 1022408384407977998) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 7231844337501482516506) (lf 1957999) (lf 1957999))) (node (node (lf 12550627475) (lf 810742499852582956) (lf 12550627475) (lf 12550627475)) (node (lf 8120639513) (lf 9371873826633658515502) (lf 8120639513) (lf 8120639513)) (node (lf 119311441748119) (lf 15235317828) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523817079) (lf 104464611000356) (lf 8523817079) (lf 8523817079))) (node (node (lf 88859811084653856798556166) (lf 1008919575289135182) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228325425) (lf 102262098264122) (lf 4228325425) (lf 4228325425)) (node (lf 6376054863) (lf 7010456380421731205134) (lf 6376054863) (lf 6376054863)) (node (lf 3514795) (lf 120958896275516) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7379454317793767374980) (lf 3408207) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709974640019669132) (lf 12080513076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679563) (lf 8486511197877514797142) (lf 1679563) (lf 1679563)) (node (lf 136904835899593) (lf 120956211920916) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3422740499) (lf 3408255) (lf 3422740499) (lf 3422740499)) (node (lf 1482805) (lf 16643981424) (lf 1482805) (lf 1482805)) (node (lf 62127843434513) (lf 1022435872735952918) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040714415) (lf 114359544709146) (lf 16040714415) (lf 16040714415))) (node (node (lf 4228079631) (lf 1144008872278605868) (lf 4228079631) (lf 4228079631)) (node (lf 105016045559963) (lf 1026916380069101614) (lf 105016045559963) (lf 105016045559963)) (node (lf 48934106603545) (lf 1044959922616074328) (lf 48934106603545) (lf 48934106603545)) (node (lf 2039929) (lf 11140841510) (lf 2039929) (lf 2039929))) (node (node (lf 7046832169) (lf 138547525812308) (lf 7046832169) (lf 7046832169)) (node (lf 13624713411) (lf 1144016568390123578) (lf 13624713411) (lf 13624713411)) (node (lf 12986944728738600452128) (lf 6936714440123032567822) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211535) (lf 114362363281476) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 548871) (lf 3277077) (lf 13154107460) (lf 548871)) (node (lf 15637749927) (lf 1135024762163740677) (lf 15637749927) (lf 15637749927)) (node (lf 55531042021443) (lf 8412643151291691417676) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709622460577) (lf 7010555459613533536270) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 5033271307) (lf 3342673) (lf 5033271307) (lf 5033271307)) (node (lf 26941189316623) (lf 113262180548666) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663171) (lf 1035945569556414550) (lf 1663171) (lf 1663171)) (node (lf 9150634525732254580904) (lf 7231817313704694988822) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10403111059) (lf 95666437472263) (lf 10403111059) (lf 10403111059)) (node (lf 31339638464533) (lf 139654889193596) (lf 31339638464533) (lf 31339638464533)) (node (lf 101553310987325458780586000) (lf 1022408385213284378) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 111225344864161882050265136) (lf 10335535130) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 6375858199) (lf 927837185984806917) (lf 6375858199) (lf 6375858199)) (node (lf 855787295844221098) (lf 1135002771931398190) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 66526426865737) (lf 1859678) (lf 66526426865737) (lf 66526426865737)) (node (lf 13872496542763149099064) (lf 101166881374256) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1597579) (lf 3391789) (lf 15570108510) (lf 1597579)) (node (lf 11745468587) (lf 1117018059967332359) (lf 11745468587) (lf 11745468587)) (node (lf 56630687948871) (lf 1026932872743518284) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076773038304280612) (lf 891790797853736974) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9887797121270329483268) (lf 3424613) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 96218744414351) (lf 13691125836) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082829) (lf 1135030259722092640) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941707) (lf 738672808569372694) (lf 1941707) (lf 1941707))) (node (node (lf 10256777027746147745798) (lf 1089620) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 6936804533563976614036) (lf 8486511174787770613804) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761491) (lf 1022424878559035428) (lf 1761491) (lf 1761491)) (node (lf 2007219) (lf 103364830920736) (lf 2007219) (lf 2007219))) (node (node (lf 123156108083344) (lf 1026919680013271092) (lf 123156108083344) (lf 123156108083344)) (node (lf 139100906021045) (lf 98963563380788) (lf 139100906021045) (lf 139100906021045)) (node (lf 1117012018962432152) (lf 96766418878476) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 14020088513050675347548) (lf 8117540266714912718896) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 188423) (lf 3522869) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 125355869110316) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 9298122896727891165262) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798918) (lf 5903651739295679725588) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 927837190414786694) (lf 3441009) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 7583703087) (lf 15435874388) (lf 7583703087) (lf 7583703087)) (node (lf 8707854109071898083468) (lf 1144052852273938544) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315693613) (lf 891795195900248086) (lf 7315693613) (lf 7315693613))) (node (node (lf 10268893333) (lf 917511) (lf 10268893333) (lf 10268893333)) (node (lf 16577454231) (lf 9371783754641110941742) (lf 16577454231) (lf 16577454231)) (node (lf 102762974726246480931749908) (lf 1022435875017654328) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852564565) (lf 990879885260718112) (lf 7852564565) (lf 7852564565))) (node (node (lf 125906229436579) (lf 963882479369502796) (lf 125906229436579) (lf 125906229436579)) (node (lf 69823216705583) (lf 7896125300132025040954) (lf 69823216705583) (lf 69823216705583)) (node (lf 16980386013) (lf 6789077437138304417806) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544902529086) (lf 855787289602146364) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1646727) (lf 3342661) (lf 1646727) (lf 1646727)) (node (lf 103915728511117) (lf 136351119769646) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564270277) (lf 9372062995410194464846) (lf 14564270277) (lf 14564270277)) (node (lf 66527500754985) (lf 101165002326036) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14026940559) (lf 3187075) (lf 14026940559) (lf 14026940559)) (node (lf 3959840803) (lf 138553498501216) (lf 3959840803) (lf 3959840803)) (node (lf 131405532684431) (lf 1022413882368851988) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523735143) (lf 90170288537626) (lf 8523735143) (lf 8523735143))) (node (node (lf 4228128795) (lf 94566926155820) (lf 4228128795) (lf 4228128795)) (node (lf 16711622825) (lf 1144009971320127534) (lf 16711622825) (lf 16711622825)) (node (lf 135804116066455) (lf 15235334214) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798679) (lf 120957285662756) (lf 7986798679) (lf 7986798679))) (node (node (lf 15503581351) (lf 1144027563976278094) (lf 15503581351) (lf 15503581351)) (node (lf 4094042145) (lf 963872582355566650) (lf 4094042145) (lf 4094042145)) (node (lf 53332690051153) (lf 6493974567954688507918) (lf 53332690051153) (lf 53332690051153)) (node (lf 3227913) (lf 107764890763326) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548883) (lf 3227927) (lf 13288325190) (lf 548883)) (node (lf 12416589993) (lf 1144031962157006934) (lf 12416589993) (lf 12416589993)) (node (lf 97926681079912863791333380) (lf 9298086866831360507980) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709823778976) (lf 96766553096206) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 11476770955) (lf 3473751) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 125356808634426) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51132458688525) (lf 1117010363386036310) (lf 51132458688525) (lf 51132458688525)) (node (lf 893027) (lf 693636812295585814) (lf 893027) (lf 893027))) (node (node (lf 14161240211) (lf 11678031918) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025198314593222676) (lf 783720898799976492) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123709085573321) (lf 1022435873004388378) (lf 123709085573321) (lf 123709085573321)) (node (lf 974965) (lf 7969741125347505913888) (lf 974965) (lf 974965))) (node (node (lf 10551960982613441822734) (lf 95666437783598) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 1548349) (lf 7600896326860307644468) (lf 1548349) (lf 1548349)) (node (lf 103972048137830297584074776) (lf 7231790286609372577804) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136905641107641) (lf 8117423173124600873008) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 1135033558861054054) (lf 11745452195) (lf 11745452195)) (node (lf 98531217821735768226848774) (lf 9371981929517390020684) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 134705812644037) (lf 972855591146553358) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 918813498284261508) (lf 3359079) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131404458745999) (lf 13825114190) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306155323589) (lf 9298194966416557129828) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958059) (lf 828744801116946454) (lf 1958059) (lf 1958059))) (node (node (lf 963853893275631750) (lf 14362386518) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002857884217955877012) (lf 1026915280557473836) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728659) (lf 1022413883576811558) (lf 1728659) (lf 1728659)) (node (lf 1859795) (lf 7305793446681575456800) (lf 1859795) (lf 1859795))) (node (node (lf 2886000675) (lf 1135006071070359604) (lf 2886000675) (lf 2886000675)) (node (lf 1135011022429913260) (lf 9298122882434240004148) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 14832722075) (lf 114358605185036) (lf 14832722075) (lf 14832722075)) (node (lf 114852565098911132447113276) (lf 127555160834096) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1237127) (lf 3440955) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 138550008840236) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047028807) (lf 9150593980134220103758) (lf 7047028807) (lf 7047028807)) (node (lf 131407277777063) (lf 720657310548230164) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 2214731791) (lf 3539313) (lf 2214731791) (lf 2214731791)) (node (lf 7583703057) (lf 17046683732) (lf 7583703057) (lf 7583703057)) (node (lf 52232238784527) (lf 1022420478901846028) (lf 52232238784527) (lf 52232238784527)) (node (lf 16980484325) (lf 118757322850326) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805780629) (lf 16912449541) (lf 10805780629) (lf 10805780629)) (node (lf 1107989974287270038) (lf 8412634127599762243630) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 52232775720983) (lf 1022424880169648188) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712114405) (lf 127554087092256) (lf 16712114405) (lf 16712114405))) (node (node (lf 6641602578041397330052) (lf 112159112429644) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325179) (lf 9298077849736501100602) (lf 17114325179) (lf 17114325179)) (node (lf 53332690001999) (lf 7305586271203111387150) (lf 53332690001999) (lf 53332690001999)) (node (lf 17114775790) (lf 7969885255928744820796) (lf 17114775790) (lf 17114775790)))) (node (node (node (lf 1646725) (lf 3342663) (lf 1646725) (lf 1646725)) (node (lf 130304812884133) (lf 112162266251316) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638143177) (lf 126451354222676) (lf 15638143177) (lf 15638143177)) (node (lf 66527500738633) (lf 8560172037099036901396) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11879587985) (lf 3416479) (lf 11879587985) (lf 11879587985)) (node (lf 12148170915) (lf 136354743648356) (lf 12148170915) (lf 12148170915)) (node (lf 1071971074416656526) (lf 1044959918052671508) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8523735087) (lf 101165404979226) (lf 8523735087) (lf 8523735087))) (node (node (lf 6375612439) (lf 1026915279751708679) (lf 6375612439) (lf 6375612439)) (node (lf 1116994424494424216) (lf 9298122879135705120814) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 9076770979996205891734) (lf 124808529166416) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2040055) (lf 96768163708966) (lf 2040055) (lf 2040055))) (node (node (lf 3288670247) (lf 123154228576340) (lf 3288670247) (lf 3288670247)) (node (lf 1441185969645944864) (lf 8412724206189379584058) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 53332689952801) (lf 7231844330904412749838) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178765) (lf 972881979425620030) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 120960238452816) (lf 1204357)) (node (lf 3154485291) (lf 123154228707424) (lf 3154485291) (lf 3154485291)) (node (lf 918844288368394372) (lf 1135019264605585484) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 843875) (lf 7231970431693979353102) (lf 843875) (lf 843875))) (node (node (lf 13624270987) (lf 3318163) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155307) (lf 138550948364346) (lf 105015240155307) (lf 105015240155307)) (node (lf 51132458639373) (lf 8486529217773582450784) (lf 51132458639373) (lf 51132458639373)) (node (lf 909411) (lf 6936696430122569564182) (lf 909411) (lf 909411))) (node (node (lf 10182981044251920580612) (lf 12080021511) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103915996995749) (lf 8264979109117012951084) (lf 103915996995749) (lf 103915996995749)) (node (lf 1008921229322191048) (lf 1022425977802244128) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 974931) (lf 8117360113933724549152) (lf 974931) (lf 974931))) (node (node (lf 794657) (lf 95666438012974) (lf 794657) (lf 794657)) (node (lf 33539064504365) (lf 7600977391653600460852) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709622509721) (lf 84671790792716) (lf 123709622509721) (lf 123709622509721)) (node (lf 1121531563521802424) (lf 7674728336952530599984) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 303109) (lf 3522863) (lf 303109) (lf 303109)) (node (lf 12550758539) (lf 95669054717996) (lf 12550758539) (lf 12550758539)) (node (lf 127007486173379) (lf 9298276018015710412876) (lf 127007486173379) (lf 127007486173379)) (node (lf 134705543946405) (lf 9530228750) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1171471) (lf 3309929) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651726) (lf 126457662455886) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323533) (lf 9298276031209849946212) (lf 130306155323533) (lf 130306155323533)) (node (lf 1071986468854513834) (lf 846759199626461206) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 3825410071) (lf 15301910628) (lf 3825410071) (lf 3825410071)) (node (lf 12819308711) (lf 8264952088618760306734) (lf 12819308711) (lf 12819308711)) (node (lf 46734814781461) (lf 1022425978204897318) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 8560181050895361425440) (lf 2007157) (lf 2007157))) (node (node (lf 1351717) (lf 102263507550266) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 9371954894725486215220) (lf 1564735) (lf 1564735)) (node (lf 120960373571738) (lf 127552744914956) (lf 120960373571738) (lf 120960373571738)) (node (lf 139104597410012) (lf 104465953177656) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 335879) (lf 3375425) (lf 335879) (lf 335879)) (node (lf 103915728511147) (lf 112161863598126) (lf 103915728511147) (lf 103915728511147)) (node (lf 5973352521) (lf 1035941171509903438) (lf 5973352521) (lf 5973352521)) (node (lf 9076870068535266394278) (lf 8117306064141126238228) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288473613) (lf 3539315) (lf 3288473613) (lf 3288473613)) (node (lf 797232803100295312) (lf 14362214486) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 100949364644900102929465358) (lf 15234859020) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484269) (lf 127553416003606) (lf 16980484269) (lf 16980484269))) (node (node (lf 14563942553) (lf 17046741118) (lf 14563942553) (lf 14563942553)) (node (lf 1515577) (lf 8265069182209072152622) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 15235252284) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443547829) (lf 96768029491236) (lf 16443547829) (lf 16443547829))) (node (node (lf 1368103) (lf 113258623828046) (lf 1368103) (lf 1368103)) (node (lf 4228358201) (lf 9298086856935755857978) (lf 4228358201) (lf 4228358201)) (node (lf 6510338127) (lf 675618015739559950) (lf 6510338127) (lf 6510338127)) (node (lf 140204243271870) (lf 8117540273311982485564) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1384601) (lf 3457357) (lf 1384601) (lf 1384601)) (node (lf 8707709976289488486564) (lf 123157382692916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12175202411205714526218) (lf 139646433362004) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 136904835916005) (lf 114359142055956) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1204243) (lf 3539325) (lf 1204243) (lf 1204243)) (node (lf 1466515) (lf 136354877866086) (lf 1466515) (lf 1466515)) (node (lf 53331750412365) (lf 1022408384944848918) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040911023) (lf 107762474844186) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812127759) (lf 94565516541959) (lf 1812127759) (lf 1812127759)) (node (lf 94905178124558541550600218) (lf 9298167915131978907694) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332287348821) (lf 13959651408) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781975) (lf 108862791794726) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825541157) (lf 136348368306260) (lf 3825541157) (lf 3825541157)) (node (lf 4765294659) (lf 9371954898024021098554) (lf 4765294659) (lf 4765294659)) (node (lf 53332287299617) (lf 8560009904213916385294) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293453) (lf 127556100358206) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 120960775323736) (lf 1204359)) (node (lf 3154468899) (lf 1035953267547095140) (lf 3154468899) (lf 3154468899)) (node (lf 1026932878649892996) (lf 8486511192379956658252) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859747) (lf 855762000834707470) (lf 1859747) (lf 1859747))) (node (node (lf 1155085) (lf 3490145) (lf 1155085) (lf 1155085)) (node (lf 131403519221927) (lf 117661435084876) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947084) (lf 1035951067114553440) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 614443) (lf 8117288050842128351254) (lf 614443) (lf 614443))) (node (node (lf 810731505810817156) (lf 13691314252) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973625493) (lf 8265105209906579554348) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008921229322158224) (lf 1022408385884373028) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 111830139851395718072385586) (lf 101165807632416) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 123156108083344) (lf 918833288956182580) (lf 123156108083344) (lf 123156108083344)) (node (lf 8389107765) (lf 8265069185507607035956) (lf 8389107765) (lf 8389107765)) (node (lf 136904298930329) (lf 6789194529629104635916) (lf 136904298930329) (lf 136904298930329)) (node (lf 1024123) (lf 108863462883376) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1351813) (lf 3375413) (lf 1351813) (lf 1351813)) (node (lf 26941055131661) (lf 113261241024556) (lf 26941055131661) (lf 26941055131661)) (node (lf 8486430125394151096454) (lf 8265105228598277226574) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003056068993060733092) (lf 6789077440436839301140) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 113811198697611) (lf 3506539) (lf 113811198697611) (lf 113811198697611)) (node (lf 3288719405) (lf 139651802185806) (lf 3288719405) (lf 3288719405)) (node (lf 8117504253868195217548) (lf 1144040757645934694) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194637) (lf 104463671476246) (lf 7584194637) (lf 7584194637))) (node (node (lf 5972893717) (lf 15435874311) (lf 5972893717) (lf 5972893717)) (node (lf 16577405079) (lf 7896044228741662457902) (lf 16577405079) (lf 16577405079)) (node (lf 51132995510293) (lf 1022420481317765168) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131061) (lf 936836689732173856) (lf 8121131061) (lf 8121131061))) (node (node (lf 88255274378863047984037892) (lf 1116994971095728186) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 516143) (lf 1035926877858742324) (lf 516143) (lf 516143)) (node (lf 68725987057749) (lf 6936642382528994508814) (lf 68725987057749) (lf 68725987057749)) (node (lf 1139544861982818492) (lf 120958627840056) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 79791760605869320014184452) (lf 3522881) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915460059277) (lf 123156980039726) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027399367) (lf 1117005965339525198) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243941) (lf 7010555462912068419604) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5436219409) (lf 3424633) (lf 5436219409) (lf 5436219409)) (node (lf 97318457376912) (lf 125359358771296) (lf 97318457376912) (lf 97318457376912)) (node (lf 131405666967751) (lf 1022431474152505358) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211047) (lf 7674566195271317061658) (lf 7584211047) (lf 7584211047))) (node (node (lf 12550627467) (lf 837764097616855084) (lf 12550627467) (lf 12550627467)) (node (lf 11511308765289616048152) (lf 963865983540953134) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135804250415303) (lf 1022431477910601798) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147495) (lf 7969876235535350530084) (lf 8121147495) (lf 8121147495))) (node (node (lf 10847144904496058220550) (lf 1026933973664432206) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 4228325409) (lf 1135009369000935482) (lf 4228325409) (lf 4228325409)) (node (lf 8523604055) (lf 7231817309306648477710) (lf 8523604055) (lf 8523604055)) (node (lf 3547567) (lf 12617236540) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1138699) (lf 3457359) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488437388) (lf 136351522422836) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980235) (lf 1008923971792142422) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899561) (lf 9932881940) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10134659219) (lf 3441023) (lf 10134659219) (lf 10134659219)) (node (lf 31339638579237) (lf 16912449648) (lf 31339638579237) (lf 31339638579237)) (node (lf 62128917192781) (lf 124804636852246) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144045712428351662) (lf 118757591285786) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 6375563279) (lf 1144008871808172039) (lf 6375563279) (lf 6375563279)) (node (lf 103916399648923) (lf 9150611976940543574062) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526963769431) (lf 14496325720) (lf 66526963769431) (lf 66526963769431)) (node (lf 66527500640313) (lf 127554489745446) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7046897705) (lf 139646903238740) (lf 7046897705) (lf 7046897705)) (node (lf 14161584323) (lf 9298276008120105762874) (lf 14161584323) (lf 14161584323)) (node (lf 12986944728738332016672) (lf 90169483231246) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244303) (lf 8560262135479863541828) (lf 3244303) (lf 3244303)))))))
set_option maxRecDepth 524288 in
private def p36800 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2036473880ca347167c03e519182aa4642469c8ef11a61c7a8d0c591022e467e448880391d2200a2c8c4530b21467602f80a123371fc43f25199888213ca8cbc04f00a20d5246ac8e111aa1c7a420c8ef1081224e46c88928ff7239c3fd51958ece155444786468fe323a43f8519382ae4646077807ca31f0edc1a6518d88d61e4a8c5c0f100f92e4e1cf83951725284e0ac879494232844509807ca313017c0df9187902e1f923f4c05f0fd222528c2c05f0a1646068c087e6a307224c8c0c8d91109206646c8818a2ff039c03e517da0720faa8bdc15900f945e609b81450aad45de1aa834d020e052c09751758e5616c28b9d1570b6e1adc297852d045a08a4017517181e2069403c851ea2df1b2c1d087aca2431bec890516d8ee245ae37987d0a1eb065c2fe488d91c2223245cc6a10e0643d445c50df91422202429c86110a522ce46588b291f31a8486f8850909723e442587c78f421f1c38c8372a2d3421447551678e0a0af4159516581e614848b1c07b05c1458688386b6a2bf1b04877515d91de226a43dc8eb11f621ea872c61721c9456e3b186e70f89456607280c2a2af1ac439785b6a2ab109c32351538742454615f83eea29f11e425e503388d201f245dc2f307150bee45d838b20660be417d9116a05f1fa402f48bb8d6a08d411b902e90fb22ec477887c8fab0f443ea514d8ca21a1a8a5c6e10f8922f645e86a0a293171c3dd91478e4a16c28a2c7730f9d450e3cf87650f91444e39982f905f6444c2dc51418a5a00ba3edc7db11d944fe27c8708a27b215c1f7508382be1224841913a8f971e843e5513b846e057c1c551398876068a89bc6ed0f9544d60d08f4ca2671e7c36583a1057e1eb444fc3ef0fbb23b447788588b4b1f7444f45a18b4201e42d242dd8ef615ca16cc2dd00e60b62898c3cf205144be1e787d68ae31b24895456b8ae21cac2b5512d890a1204017512b8f421e9c894c8372249449e21d87770cb613cc27482ab01ce0302892c7a10ec61b9c3e3464b8c2e192a891c61b0dea10ec3bb865a97531d0c5d447b18d921d0c3d8512187a21f4288fc3d30fa1447610382010c75446e30d861f03d11f863f088b90d41446635088eb11f622e288bc4892225445604d815d2227121c017447f88fe11ec017511187521b5c13b510f8dae1ef2886c2cb0e09442e32f8648a21322c447f51078c3a187c017510585e60e32881c7650bb61f12880c8f310ef232c43b50ff8b9643f636a87bca1f71c1487cc8ed11de231287bd037118543d647d88c2a17b1b6485e50f38dc243c63d087c6a1df0b2c38450ed8c321d4c367863aa1d708c415b50e98c321b4c85e4837a1a623e23efc7df106d43863d090e09163238445850e7842e0b041475045a08a1a82872c4270c95223e45988cb111d438e07582dea1c3085c1e082bf0f9a433c14750df919622f286ec5250aa9436e29385b08f8b1e843e250d982b20dba86bc5270ae5435611082c7051d434e47d88eaa1a31e843e690cf052520ce4658832a19f20cc4658900a19b0324063802300e204ba3f4c8c10fd1432e17b873502160d3a864c3fb087d0a7e028864f053e07a2198c03f040206c40e94327864e1c9c19840ad8076099c05641058a4e16ca081c10502061cd2863c2ed070d43163bd812ea1870bac1a750c1807a1d4409141a38ef2068a329c61b0ca61ada79bc1b103a11006029840108f210f2798c203040209da797cf2f1e6e11247984f2f889e115479750bf88ba117c25e50bd84561ada859c2272165000600680010a7e103285dc051040a01f208dc101023542e6005800103ee06f285bc2270db211f435b50b582aa0672859c6f7056942c6029846300f942be7a787011e8142b613382e0a15709b485050a982020c7c08d50a7a14202bc36c8276a14b0df40b050a381d20672850c03b0159205e4748816a13f05540d2509d801a000c000805f08521f8c434c8e710d1426e289807ca1331b3c3a987b8a12f11b403e509591d61f8442588d106e61a7438f50938d1e1a5438f837321232354470884ea11f03fc090508d80e2168a45fc8790d421f7445f508b8a4a15dc2aa50898dfa13ca843c527209216e4243843ea10b23ec425451da0d617e228bc51700ea1472841c7330b7140b681685b8a10313dc2fe507f8f420f1c37782210f9641741bb50518c2a1d243639050a0fb0bb4197507b8aee17e283cc6190c7141de3bd8734a0eb11f42db50738daa11f43df87250b6d41c648283ef10bf1f7c42f506f88ce1e4a836c2f30e6941ae81b8898a0d31eb434a8372a0cf149c832c4830b61418e24185b8a0c31d1436583a30f51417e1798386a0b31e8482f484d8f4241643f088eb209a21343ed88fd20bf1f243e5870f0d1a1ea2826c3750e26413282ec8fd20b723bc42650598f42212c47c83750e321f2282bc2e506e54156179905384620e1a828c1bb0c51413e27b85f8a09b0ddc34a87a8a09711a434450498906411e29385b8a08b23bc45d50438e721b243d450418afe1d8481fc73f06b21e1281ec3fb08ba1d3c20d503b857e1bbc1e083eb0f8e40e642b903791f623e281ac7dd120540ce2db8733071540c62de8540a05f16dc816c52d0a5e00ba0d1c61b0dee079c32d41a1834201c40d1502b88021112814c7750fad1a0e038807705c11a06340807b0d05) (ReplayFast.packedGroup 6 0x45dc8135031881615dc2928747206148ee3a8832aa473065c2fd52378ea641e28dfc76d00ee166c3cd91bf0f2d48d636a87b6a467024c8ac52318126030a917c6a70f6d48b60838160a457143423c84e8a4531bec913c7690f9d489632e85750f35488e37d9144a4431bec814521f8c4a48762a0888b1155486e2e092198d921e9a90bc6d50b921eda90ac4830b8e16c2909c0e7018d484636a87b8a41f1be48a2520d81e2067a83dc5bf20f547fe2e285b0a3ef37e40b68dd8a3df1d343ca51e784221a128f2c73d0b061e028dfc74f0d0946be2058624a357084434451a78ed2465e37c87cea32b03940635191842e22da275c6ad09d545de7e0877f204145be1fd8440a2ab004c3f151278af61e02873c74923c9438637a9126a1a300cc8df50cd8f3e46aa834c79f20d142b6026920ca15318648fb479d803a1e72853c6172329424e8cb9176a10f1bbc86850578076429a348c691212541363cf904ca0771e8481d46398c3218e281ac76722a923ee37790e091df014c84348e98c2e40d2473c12923dd238639591e691bf1e8c82b48d98c2e46ba46bc051234d2346107919091971e7c8b748c98dca439a460c04f219922f60a890a8916b023485248af81d642b21bbc7a306ed189630a8624822b00d408a46478c2e191a0dfc037037d06f601b81bc881f00e4207440d80721032052c0330149028601980a0814700cc05140a78066029a093c047024d046601a81188177011405d41dd809207720efc04903bd076e02481da882300e42084117806a045a215c04b085510b6025842c8853012c214442f809610ba3e4c7a10f91192630b8648904f23bc41348a591de22923f6c8fb0fd9228647d88ae902323ec40847f591821fd2436c8c11169219646c886490432364410480f91b2203a402c8d91009218646c886c908f2184423482d90c220b2445c8a1111521e645088789027228440948b7919622f2453c8cb1191225e47088de90872384421488991c22222433c8e1114d215642a8866910f2154443486f90aa21ba438c897116d20f644b883c9047225c411481b912e206a23bc8e908ed218e47488628027239c009481d91ce207238fc8d70e3d1fb6468871e88ef21c423b405f8fda017a3f5c7eb00bd1f963f2805e8fc71f8c02f510b8dbe185c88551378f4244da1b9c7a306e50dd63d1837486f31e8c1bc47a78f3e1e9a3d7c79f0f5d1eb63cf87aca0871e7c82147cd8f421f32313c6150c4d18a630a8628a3f701348fd5159809a45623eac6fb0fa9431602790c4853f080c14f40ad81d602b288ec6192239432602990c8a22308ac88851038dda440a79bc2011e6d046e01e811aa157023485541e980a207a2220c053088111160298444887f014c21f443d80a610f2221c053088540ae029902a83a300fc0e850738b9241ca059c03b016502be01d80ae836b187c0da4121807a048208ec03d0239031602680c481930134064465b8c36196a847c03d211d04be027812e818f013406340c1809a0302061c04d018502c601d80b0816b00ec05a411f807a047a091c03d024518ee30c863a8c7f186431f46598c36196232bc61b0cad195630d8654839f00fc0e741d5807e07520e9c03f03a510660208418882f010420b441d8082107220dc0410835107e020841ea0c31e7c830463d8c3218f2320c6190c81446e02691fea07b014488d487d808240f2350c87d0d41091612482451b391f660cb8f1a80271f64009520d81820254905c0970d6d482602f811510061f927bdcf7f0e023dea903ce3902ca3c22902cfaf1f521dfc7c34403888218742018734a40714a4295802ea34304fc01c91a0a4033c9c7d983e91f1540d6373864891031e8437684d70f9a40d444051ff81ce13748fd51fd8e461ca43c951fb812e030a8fcc6c70376093a8fbc61f0d66074c13c51f588e613dc26b506f9f820fa47a64f759c420a1c7ba4e9986d23a6231cc74f20de18e276ec12b1db946663b6856d0e4a1e5a3cec027090a46623cdc79b0e421e728f9c157034d47be29591eea34716748d151f1829a052c3cb51ef8b3615ba76ec59b0ad53a661b3807c9bdf37bc74c81771db93a7e7708e9f02ee37d28f6c19715cd47ae81b88a2a2bb0f1c8f548eda2ba23b28f5c6ef10971e7c42551e99366170c4db51e78e4a15743cb51e58c2a228c41f8627061619741ab8794a3c71d0436187a98f3e1ea2415c8cb105547867ad8e69060e3eca8efc1971a3947762138d62a3b702e414951d9a0720fb23d5c79f0f55415e1109056a1a7095c35b484b8f52434c425487f919621fa8ebc3c1077a260a8eac3c32251474e47b91d190be0faa894c79f22521ea28d0c53d2341473e0eb82b2a39706ec8e551cd85ca0c2a454c30b108b22a44658844a3971d2430a86c7057e085c1ce8627049e20a645388e1105147163a891c4a39320cc4285091a1221c7a8e3c0b913c9471601e803f05d64712417c8fb105d47161b2832ca387188c6c451c183da34e28cdd19b00bd46fe02f919b014d46f6034806d05ad46ee3578278a373421442b51b78eda16543c951b585e60d328d9c1971e9946c646588a8a35f1b9c32347e791b21f9c02f51ad8a1246068c0805ea30f017c8c381bca3571d043618615065a0cac0db838f0c4e1ea48d4c8a711c223c28d3c29b03d146968c991910f2d)) (q (ReplayFast.packedGroup 6 0x67c16582cf058e1dcc90785e30a2e122c0cb8f4d2796147c07380ed1bf2366404080a50fde1fec2eb80baa797117c23593c98a4e15a28b8c65f081d07663c88688833f488c90785e3033e4ee47d691711f5211ac28f80f10fb1067e91185e3032e4f040ec8505033d0766911819727824f242f181d909fe067a9e4c5e309f6067e0cf8f4083b3488c9e081970ee61f4c2f1819f1e9a3d042f1819f05b208ec2a585030bd63d149e482df00e203ac0728d991bf200cc0228081014a1fcc3f788610ff602ec0c28ea50ac23ce419c8345085e3c7c78881d9278a1f9a9e4c07703d6083c108820904063c7c7a78f0b1e2200dc0d48049278a1f943f18817103a4f1e0df865f03bd4f1609e81371ca23a949e1c0ff0239067e077819f05bd4f060cb85e303423c6a9dfc0e923e54ef635e90faa777113c3f351718bc617b48b88f1aa77303cc28f807b05bd455635e8745073e1ea2111c4590e020a3c149821f0446034c8aa537d85d64df29dbc7750fa54ed63bc86f703ce195a9d9c8a710b912de36b87550f7d0d4e25384b70d6d0d2e1a9872d06954ec609f80f90aa2049a9d7c885275b203c09353ab821a1cd29d4c6f50ef2195a9d3c0f9022d4e961758734901306cc0e947f78c661a2a02ec05b00b201740de881b10121fdc9d1c115001202829d0c561025d4e7e2a585a2a73b040408e539b867e0cd439a5399a64a045a9cbc63308354e562568416a72703ec08b5391811a02ba9c7c1df103a20529c6c2f7005d02ee04080baa717022c07080c28f8f40dc84287c6a7131cc43948350a70f1e8c38a88b710a224043e347158e2a1c6c9c2d0f1270741741b953818412074a87dd0fb0f4d4dfe10581d0a6fb1dbc1a6537b8e8616fc3d55033808240ca9bcc08b21414dde293856ca6eb225c3c15373962e0e845fa5091a122237a998d33107d54dc68d48624a6df1e0c9b6c71906e54dae06880cf1e25379e06e80d31bcd4da601a8039006e39529b3c7790cb54d9622b8d70a6c7022c15080c0a6c31b2c3a187a89e2f3c5c7d385f71f454d7e901856ca6bb1d8c892910911b14d6e1108290a6b3022c060516f88ba45ba9abc89711fd4d560d481bca6a7098c0e8535187220e7451d534f81ca0b5a9a6d06b0bf94d2e1cf87aaa6931b2c3d6534784564d0498c534585e641da9a1c15302454d06393838aa63f0bcc98f533f878644da99ec3e31e3d4cee07480b4a673038c06353378dea079432d53358dea1ada999c755074e0bb43dc86a907154cc64138858a65f16942fd532d86ae0fb2995c7390f554c2617983cf261244c2994c5770bf54c9e36292e4a64b1fd4403532385ca0e441ba532180e20b7a98fc3cd04620e32639d02f18e54c763ae87c898e722542c64c6998e631a42c18c8e98e715fc2bb8c72a6371d343c953198dae0ea43dc52ef8ede4bba98bc6c90f594c56083812ea6270efc8995311877e4c3e10b92cea4770d9491d530d920623d43e587c90d1a1c3c3d34bd597aa13dc5e5530b8df244c2984c6af071941361ca904ca60f1b5c3dc52ef8ea24bba982c75d25bd4c0e176811106ae0caa980c6f50eee10ec32a52ff88de1a2a97ec1bb0e92189a97bc3cb25ed4bee38c87cca5f30e6446f52f78dde1f2a91dc2eb24754bd63a187aaa23f1dd437d911ea5e71d343cb52f185ea07a2977c3650f2d4bb6113827aa5d71d5c39a52e9844e1ada973c1bb06154b962058628974307341974b9b973613dc5d052e3832e2b8a970c37f0e6948f63ab923ca5bf1e9c41b87c8a5bb143423c92998dea4a6296dc75720f14b663b487d2a5af1dac32d4ba78e8a1d0c5d352d58af6155a969c1cd0c7546463789190a5a3197432b52cf81721bc414852cd8e721d0c63952cb8fda23aa8fac0b90de247d2964c73924354b1e35a827a833f01dc0cf51618e421c9c3e886af070d0e160af815d070a4582962c1570b5601d40d252c380e21482766c2ed065538be766816b1c5d09be13786b6a4c7149493152ad8bb21bb489b84f7255a47d2960c8030fc94afe0e692bd8da6190295dc6d108354ae61c9821b06ed4ade37e86b6a56b14942a052b38eca15dc958c7c920d617ea957c22b070d4ab60b885fca5570bb439a52a98e8615dc3d592a791da17ea952c3c30f914a8e36187410f4d4a8604a80c8a53f08ac863529d8ad21804274529b82aa01f28ffc47d23fd4a6621d84e8a52f1bd43928721087619543c68568a52b226c2fd529387fe105a948c771251f1bcc3e7528d8d960e843d4528b90c2221244dc89b11321f6c81b87a725131a343e2528783423cb2942c65d08421952941c5750f014a0641b87a8a4ff06cc0e7488b911623d293ec0e7056d49ee36d86b6a4f30fec21e52778f5249d68b48374a4e7172c91a52718de61dc4937c65b0caa081c345526d82c63afa218c0790a4e412421885930ad215ac935c107218949a629e8e7ea4cf1d0c90d5265881a215402f52638af61552930c6cf0ea61eda92fc46108c61e4a92ec73b0c49496e81a878124b3228446d500d88de403231cc67d0c71495e4599034a4ab0d5c19452378d9e48da929c093018149463a691ef08de1e5a927c7db11b949360ac85aaa497084c34252498e7619843c1524784261a22922c1cd0d09490e3f5882303b5490604980c8a47f19848d7c6c5235d48f60e68328a2ef) (q (ReplayFast.packedGroup 6 0x16fc2e18a5f14ae5114a0981c3005e14b48ff5445a83a1d443ab8a6714c215ec3c0866914c9510e2938a5b0b7e170c52f9441a3fe295aa1fd41d074a4a3451b543d861e29a2a0cd4190f01508e3f980a090730b443f88838a80b50143c04f618f024964323484185e2040c197430f90820c3c2e387bd0dae299451b82d905963e2a187c5c7061e21043aa8a530f7a1b5c1ce8a3690830c3c3a68a67071e1d4c530875514a6296c4208a55075228dc3638f6114c92106a11941d10822992a1dd0f10d360dca420c2e50f460d6430a86690d761e0c47188dd2362210446986250a6e0c32299c843112e235418685330f0950de3c19433912e231a8e6c2cb049d44361ac91cc904f1b04886448f836e06ec31d8a60861f299418785c70f750c3e9398a570d7e0c3c1c794310dae1b3c3da8a3714c23d8452a87a30436299c53086690c2a28dc35f82d9286e0b2c3408fab28661c144628827208a123c12854238ebe508c5314f6194ce19a4a0e83a71ec2294c46381bb10ce189aa1cc77f0a81508e3ae9422a86f28dc16c82cb1f5d50d69ab90f0a8671b84a11d29114d53d8616587050dba1b848988a6a861f171c18748aba526105c1fd8568908f189424c887911550c3e93987b70f761ae436b86cf071e28dc532830f05b20b2c52d8a5714c2102c3b7836524a2107c7ce430f94b6295c530840b14ca28dca0e8a53037618a445688470ede0c3c2ce841f05b20b2c7ce430f8f260c3c7afc469083d0c3e3c9879706ae084c18781d51ec214ec7af541da83a508aa0fc76f23dd5076a0f8a690d9e507452f87372863171c3db542f8dc20ef49c3542d884e440c2ed890110fe134a853c427214d5076a0e8a6b03362992997c197265d50ae8dc83eaa8531dd49d2542590f22332a0ed41d284729843a38a5aa83b508ca0e8a52a847507c53486cf284a508c51b83ab2131509e37086bf09fe1c0aa12d41f14d21c3c39b87b9074e29541de90f10dc22992a11c8fd20b6507c53487130e6e1ee41c783a714aa0ef4a10c21b06e5507e3a18a5aa83b1d2c52d541b8cba0af438254198b06296aa0bc6e10eba19a49f990f0a29f14348a75415920223fc8d888970c4e1e0c92ac1b724a94ff69fe8900a8270bb483e832902a20472a08c1cd0da609da452c8a51189503e9ba88fea81b19a4a05c627281350143c154078cd21892a02c8a511b9500e0ab920ca80340dc87853ff8cbe18929fec8a70e094fd635e93f4a7f71dbc1b290c2a7f31d141cc87a8a7ef43dc3e253f5a7e2296a969c6d325a54fce87b8702a7e316fc9f7c7430f4d4fb628b852101ce13ca9f5c78d0f121cd2094c029004604a49af53e982064f529f3c441087a100499a53e58216042439a53e38116038485080af271603049f0c4790dfa26329efc6f705654f76071819ca74305349d0411981f204629edc6a30d5a130296bc68525ae1a2a263c4c70d4e12fa9ecc4bb09561ada9ebc2f9046a0e2a405c44907ee045c405840ca7ab053c08e53d38da618ea9e8c00301454f3e01980d90fc54f3631584af08314f2e3f293c79006045a9e2c15501c640ca9e0c46d0a412d563f88863014a104411d862103a920f63ab864089e314f41fb840c89d713ac27848198096011c76347f98fd620f4168419b930e066c8d9466b8bee40820eed11f05bd06fe0248037035219940ee881d102a1f8c33581be833f103442a87f88337067c0cd82c7223e1dd48cb85d716a9066e4c3819f0bc6066c24584ff223e4f0440c8f411f4a17b480a92430b4520662f185172642469c40c53c180ea01ec16f8f1b1f4a17b42358fa8a64303cc29048198bc63c6c7d285ed0a423ea4282c0710b51066e4c3819f0bc6066c40c85ef0bda17a488f8505264201d403d846b05be3e92990c5a300ee01c416f8fab1f4a46fe25a85208a0b3ea480a8d810a093c46076851e9033178c78d80eb10323d042f58f45223e0b7c644c07b00ee168a40ccd1d223e141607582d905be4ee412c807b0df20d4c290419b930e067c94885e31032032c0cd85051e3636647a080cd1bf246fc16f93b900f601dc1088203041e469c27085a91e9e3c4478f8f3919123d1240cc987033e4f0440c81971bf205fc0c28ee51d4a041c88f812f248701dc9904819930e178c07291bf05b20b7c10788191b52366466b83e50bde36ac6d7826904ae4ee426e86f90d6d206607291bf05be080c104821103d60b6411d8987014e1fcc9218f4f1e163c4440c882103524f1a921c0e5237e0b7c03b807b033e178c2f785ed161a4ee42d19014a37f1bec150902896ab174c5aa518985be083c108879a991315343bf864519113dee35186ad09852c363ba9196931b1b64974480b90aa202a0cfc19f130f178c0d0450390ae0fb20cfc19f05960b3c16682c72446483c94893cb131a140c0cc93cd040a084c1058f7b130e40644c5c701204d261e02485ef20363d940d48a630ccb00dc332865f2311140e03b82cf059a0b1c7a090af09f6140c1098207041a261c4c58f1f1e223c2c0d493c5248526369e5819f058e488c9079291161a065c7a08f4d215e13ec2f58989131a3d1423781d900fa46fc3444b0da796067c16582c7228a1ab435786a32446483c948819716194f361f48fbb0bde41ba586c075057a3d0485784fb09fe1a145868b49015613043198278a797) (ReplayFast.packedGroup 6 0x14f41928dc2934705342b0856788c2169a2b2c0491c060cf470a8343009638a48478dc30ace38c40a6856108c2169c43e874f0f1a389419885651c71159e8478dc30092380c19e8e150686012c71489a30a7a389422e85669347012470189a3060e37fc19886310e9e38e43bf89f88acf423c6e18343009638a443e83fb0c6e18bc2b38e38944f0c1c6ff49ad840e45324d4c77f0c46289a31bc3fb0835159e1a180491c060cf470a877f13f226b429e83071c4a37fc31b841a8acb37fc183862313510d2624184ee8687159c6fc81490092380c0258e2919c60d141a48343067a432c2b2812e8acf01247018345067a38841ef8e148acb15942b38734a90f06c40e7548585f208d41c354838c82083483c548189fe13ec5a4547f8db209f2a03c73b280d51f607580f3098151ee0719252a8f31ad411a91410b6151de23e85c50b69444e3999112a8eb1ad411a8237205951ce07791f2908f102c4235471878644aa99fc5e1267d51be2f087c4a8db1d3498c546b87864c728b5c6c30cc2505281ac3e50f093fa63b7834e9d8f4a043e24e27a6f6296a247c61720690e16532848f14d60f3c1c2852714ba14bc296872b0e66123c53587d722d61abc37c8a63088a0e3452c8427248217747f48e27030605c47638f3528d3052409754678fb64552a32d28d21f2209aa2bc7a7249e1e02a25c7730fa523963238781084215d42b441bf83f206fa1c2c8e50eb6123c535838514ba1d9ca2553f58b9a068428b84ff1e7b065c79e50fb8e9a485a2ffc1970bfd4386a19870291cb438452f838514ba123c53588e514ce43ec9fa8a58a1f71da487d48e5a1c2297c1c28a5d091e29aca0e857f28ae296437c84830b6216ec2e9929114c61b7c331878111c6239445985a50c8e17e4a2ec42109ea13a2a2bd0e114be0e1452e84c927eb13ec2e793f4a4b71b8c30b866324b543862478a6b079e123c535945721c24b6453354578dba1b7c3eb877114c543861c28a5d091e29ac8708a59289f1be481450e1a0520c3c53486bd283a1ab437985b114c616ec30b866321c21e9a92bc8a111d5438692b88f2870b0e142478a6b0ee6244436e86df0dc61f5c5318a590c36120c824815f21c10e162478a6b0ee60e14a24c5b9225f1ab43e7438585e6123c5358773121e24440ae815f220e1cd41c2830f23fe29a452b912f28922964239944f0b621a9c35a86ad0fae0df4a2b945ca8c723cc4538702a8bb1af4a0e87a711e621dc453849f0e12027c15e82cb04f628daa27c48f14d60c3c534944914b211cc35e8773283a16ec3d38a5b11e621dc45384990e06102c530874f14ce198ca25d44b14c5512635e941d20ce513c2dd945ca25f123c53591ff14ae1dcc27c8a5921f71be48974385891e29ac3b982f302be2444487815d220e1cd4a0e8a5f289213ec27f8a5914ae1be42419067289e42f42e487d7070a16ec51b8a690d720b2c87d5449891e29ac3b9944928c3465c52c545d8e0643e43d3544994be13242eb93f5a7ea50fe28b81a1032e3cfa9fad41d08fa16c42dd85c914d21af43d388f50b4a43d2889c5b90912444a247c6e1091e297c1878a690d7a4fd4a1f848314b65184a2e8733289151863ad87630eba1d945318a6714ba10ec2ca93c8a8bb296c241830f14d25074a30838f0f5223ac81b87c528c651262dc944902be517452e54638a4e177c52e546194b60c3c534941d121e244489d945d14ba5124296852f005e0f0c8789281073e0e845298a3728bf070ca09545d921e2444293904902ba441c9a25449861e29a4a0e94490f4e23ac81b85df0f89514e21d87770ad150fe2478a5f061e29a435e8a5928a60c3c534941d0a4e2974a1f9102a8a7123c52f830f14d21af49fa8a590bc2507452d945311fa1f6ca2487a6a8a7456c8818a6328a62972a2dc76f20d95166369827aa8af512452d54538c364d129fad3f528a61d8c3ae876514c6299c52e929728ab178452c545394b6123c52f830f14d21b84a0e86bd0e4a51243d388eb206e51461e190f0a89f19749808a630cc6197c533874f14c14fd62478a5f061e29a435e86e1283a4fd43e2943f91fa1f6c3d3943f0f5151363348780a89316ec1878a690b86295c23e85b0a87f23f41cf943f14a54fd62478a5f061e29a43b1875d0eca298c5338a5d0ea2294c94b83c322aa296441b9136891f1b842ec848f0ec61d945318a5d289229a49fa88eb206e50661e187ca891f1b842ec87c511fa1f6c9fa8a692832299c3a689030b4a2404453882b091e513452b84ff0d7e1c241658a370dae1efc2dd90f4a89b1b842ec87c5120220ac45388fd0fb64fd4534941914ce1d34908848f871e0ea41d38a3714a60b2c36088270e12197427a84fb09fe296452b86d508f2123c129809f0b92130aa0cc6e10bb21f1447e87db27ea29a4482885f11fe225c48088a7283a50641c783a9074e28dc52982cb0d820d641f987090bee1e12a0cd09914c219a43ae830f14be5074a0c54498a4e186c9a28777289229aca25c3cf22d551261878a5f0e9a299c52d85830eaa294ca0e875d06b24a963c288db206e4a92934d00724d24082a23c1e9069951162ec915aa83f0d5ca0f540b8d8e0d640dd940aa887197c36f8826a87f1f6ca1f941d251a28dca218a5d0eca0bb489d8911121e16ec17d815d2886297447f889714b6)))) (q (q (ReplayFast.packedGroup 6 0x4cc9d35525aa42132ca925569a05e22542c7556789d645bca9f84010dea13baab2c4172a7e0ff4274487190e219d2ab1c43d2a2611029d5c10f2755558624a955f81020334051555d8da218eaaadc25d0d6d54d61fb9534aab306a40ed519f8046030a3c5c353015d16363c5878f0205045e08b919f0b19555e3c78332a337020c06c919b2a75555627080c2aaa7180c0ab85aa84ff11bcaa6427584ea1aa413f555180564e5aaa7c4c9018555360ab9504aa4f0564a93554b88d2106aaa4c4630881551e0e7834303a5551625c80aeaa8703a405752eb85d64baaaa0c02b07ea04bc2a58428aa7f0fec22e8416aa7b119c2d1553b81b2124c05155398106028aa9bc7730fad5496442888310c21fc4a929535889610a2a99c21300f954c69f2812eaa5f0d041a38734aa5b022c07080aeaa5703fc097433386760ccc39a5529841a42c2a93c21306dd549600680a2a0af023482b5523820253b29ddc04b2775007e00b801f00f9007600a801d00f90c86081811c86270c841898734aa43112c2658506a7471fc49d1551f892e028aa8ec07100ea16aaa8dc46b01e21462860c3fd0831047e08f90c10205546602583f724c90c8e18981d2862b047c18a83230e69545e28891a2aa2b0fec8b7843d2a271bd432b55118a1a16829c9c13b2725023e04780910d6d4eb607c93acaa1f18cc20c539788d24e5aa43c201290d4f2e01a93caaa1b00d409f84572795542e13482d8aa13053498a550781c24282a82c03b01d201f226ec4dd09c61ada3ebc6f90fad4d66275847909d23dec37e9358aa070e441dc88deaa031ce43d454ff877a086c3e344b7875612daa7ec3ff08390a9627284e70d6d0a6614c82a50d6d53ee07d853f1015094e07d830702290936126869504a51fde23487f68c6318c419854f9835201243f287eb102e208c0de82bf03b553de024844f0c8a1fac41181dea9eb01d4039841b005a074aa79c0fb29e304fc29d94ef822e467c2c554ed82a60472846c0752119425e0799096a72b11949ca54eb8646525aa74c27704fa03ac05754e78aa23402798cf3111ae0d3aa72c0d5014d538e1b29496a9c30e44542431f8242047418f81530f31537e0499106a9bb065c92fd25f15bd535e35994d6a9b72a345708ae915a22acc1de842726b953660678cdea9af09f49c0827aa9ab0d9490f54d3860a04f408a51c18cbe30aa68fcd1f238234aaa68c143027633b2a67c0e126b1533601f803b04f94e0630c861f2701532e0a985aaa993047419553c3828e4f0a0d3c0e9034d004636b872300221ee2a63c6190c3a52f268fc1f903e6347a693c039006e349a8c3c1a9230d53160a8939ca987186430e841ca983035406e8cd0a97f1f9c3f287f32747200c9d154bd89721072a5dc0e505420b7aa5cc01d00c202baa5bc31f243d52d66b885f71af934e604580c49a5f34bc6a181ef1a7134be0fe81f31a5d35bea5a8d690bda35baa5ac5f70bde35eaa59c0fb23410de645b885106f152c6039807106dd52b603c807b06dd505e35d94169af3186430d8d788023004439194318dae50c2a51c1490339526e0a781229af3526c42a8d78977f2eec3308bbea6d30404090525188ca52ba90fc6190c3e524a41fd085107d45361838a789273012c0238cf8802300443be861b0c321a046c489391af3186430d89dd95ea198457649398c32186c42ac6630cd22baa332c6650bee17d46bc46659ada17cc6b4440f8d8a102c90f41999aba14f46c04011a94627741d587290c32187c39186d70476494403a807300d2032c8a6949d03a61e4c9a194ad295e4da468e81991a5a36246ae86190c36115431181f915da2bac49c805f0cca21546ba8011081d52be30c861d083552b6034807301da03cc85452518dae0eac4ee92512945527630c861b2496479ca46440f89fe103a928d25123bd21c643887eaa4a352749284919922a246403e54ab921e244403e54a99b0235d42fb8d1ca94f12b4a52c4650831528e30c861b0d02526c6c454a1840e0d32a4fc6d70f6d5276034806b034d526e30c861b29332bbc57e865f15ed525e0a88122a9132a4432f8a8e93bb2b944ee9488a92b4b4c3cc54919a920fa46a1548f8c321874a45c4670835497e570865f15c52776a4889dd24bd46fe07691bea4bf0ef46ad52518e521c8ca4591f30f2d30fe19882b2942b07a41a849dd8e521aac35889dd291e494419c8c3f219646342748a14a31b1ca4391846d2319432e394872324bd30fe394872f0b3215b250acd871403177c2f08c3e93bb1ca435586b10e5e186c027804d00a628542b984f31402432c4ee548f8dae1f041d483ab0e52186430d83d5292a47bca478684a92b186430f833706ce074ca4a82d512663a62a4ac6ab0d6609e415a803b01c23a62a49c20b03a5523e39187290f2e523c8f7549187522a32a47c073042247cca46cd1d1a9a0fa46a24d639ac635ec2a88cfea917453484f548995d21aac39487cea5a7186430d91dd80f201dc342514d80e603bc07490a8a197176c8ee49f981e6147a4d6c7530f7d26a6370875d21e11fa63ab92d2864b011c1928dd88acb1fa42c543438da641e2192c0491c06012c7148343067a38542b287510eae268c71889a908c6117471c83251c4926a63ab87510092380c0258e290c6e38944d68e39064b1dfc4d489f91bfe) (q (ReplayFast.packedGroup 6 0x38661f28e139c263adc0b98dc89c2705bc0b58e189bd3371c78e8e95030a37a26e3ce131d5e05cc6e34dbd9c7a393c0c28dbcacab08ac17683a507154a7e1d2929ea27f1b8c89f56538cc61c12a3ac50d09dd444ea3a9113071559466628cb39966198465e564f8cd23302b26c72b0b71592e9219628a81b1aeca065649811e02baa74d4e9011a09f2b23c6bb0cd2501cb22c8a50e090ff61fe86b6ac8703ac05a56418d461ab425e563f87fa1072b1ec6e50e0958ee3b58656a0ab0f3482a55c58d82085c464824f03ae06dcae2563980be221c2834f8f80ea3e3603c819c9cbf3e3c72f853b1f1958de3b0857b0f0921c622c88709ea70e747a95635840a07a2b19c6bb0cbe510c45292fcac6313d4263562f83ae0acc15886fd246158b60a6812eac571a0cb14c0ef03394f7e0f393de9963198c6585483aa7e41e42319482ac4f03cc17056258e660dfc2db5141871a1cd49d5815f2281456615991590575520ea41868920f1447688e81e8ac47417c3579028a4b31d7c36f86630c9249643c156218d820942a50c4952a4918ee88e863b20961902923c63b0c8211a482592472941587ea198780ac3b0394170525b8e7a496ab0dd47522260e32b0cc6412906073ab0bc2f3263e149c0af852d2126078c01751438786177c8a15615811a02caa64c6690d7646c441588a7280e0944249870ca6ff0bb4a64810120fa4dfc19554c985da504c0e8807704165322affc2eb038657fab09c1e72bba0d541a6802b2c23052c097560f83ce1de49da834d0cba0d5c3c1560d8cba1c12b05c231218d582616393fcac0f385419c8dd8ac0b490406480950715580e7938ef102ca386ab00c6692ad957fe11781e3036957f68f188eb210a40dc3a086c324ee0ddc38c869b21e157ee36187410c4d57e623e85b4a22f1ccc17891170b7157de9ad828d0dd6077aab6c6e52ad957d6244802eabe714b424385b0abe311f485e55ef838606d284dc515213557b635d86692362229ca0384910e0557ae9fe875d07c657a213bc22b04ed57a633495e7a81e26a263cc73b0e8231e21bcc2210dd61e8c1bc53fd8dc21aec4d4866927f920fe1c881bb284220fc88655e5873a0afcaf1c21723f157861ce8a40a2cf1bdc9da81e70cba459aae3c8eb0d36571aaefc22b20bd57760d193b508c610f20c5c6ef0bc202e40c587ccabb7149c8ff55d98d461c843e851498f7a1a9c8a45437a86e1c12aebc025045253a2aead3571351574e1d18217058241848fc882d11ed4a0694090f0aba34fe48b492f8a8430b941cb9420a75b04cc9d6552581b2549208bc13f022d54662249518a9ef07cca7b431582a20c52a3cc23728f1502e3a4940aab93117c28f52a98b7e4aa2959c5d12565100e0298402ab230e44ae452b58e864ad2ac6c6bd2b2155b635e958ca9ff0e4ca7f542d8eba55b2094c06b02511c56376942c8d2f1a5c38a50a98d4a42a28c5c04f2315094e09e8252a5d71864975551588ba5452abac4872ae94f1610993c489e3113427841d984260762924c75f249147d62eb91f4ab77119c2d3559d81d656ea9e6c46d279954ae231959c8c6b119431a432384160c8a0a3c1472a551fde10687f6aa37181ca8d535583da4d52a03c6bb280d535e35294d6a6fb0d949be448f8dd2123a9a3c3a9268d4cde3bc93368177033405d535384124d4a9b5c0d326d5379e06f8de691d31d8c47448e78eda239a46cc76311b1235e10188d6917b00f445e48af841e22ba52ac38514a956c607095b0aa0f022ca8355cf829e4e72192c045064918de22e86369a73038469c52bf8eae4afa93cc45d24f1432622e90c89e6f00fc79b55cd87220b1cae44e1382d605bc70951d3873e0b1c8e99154ab970f3c82f559b85e2566a886c73f221912a64c684a904f153be09f94eeab930ee4a159502ab8f42141b955c5865a4f0c1a855c390664b3aae0c68d0d2a4e12adfc0b90de20f2c2f087cd120220cc43f82950d3e136aadec46f0b5545ee107917aab77082413182e0ab73084434554eb82a253aaaaec4172aba106aadbc45701be1f8aadac0ed016956ce23585a6a9d753ac19055b181164e2c37e80c0ab5f1bf492955ad80f601d416f55ab808e04e43f352db839e4b6c0e8520b8e9e18ea156c233055a482aad4c6a709dd569e37e84ec800f00e443287e7000e1032ad2c0eb2141568e0729252aa1f03b425a939080b70834319805b04764e8e0e8802d272d016e3f8820d0c66016c02c84472746029c17e848b03a600b4a8755a187fa105a84bc76d0ae5026e10890968133026c04c86b6ab3f03c4290559d8c9a137c21f559b85de00ba31ac4af0c6a1062accd02d02ba00ba8c5c1492315565e1cf835923c6493c924559581ca42b295ac5c32569564e2398498ab230b2c946958fa1f21c22ac6c2c70e09562e3a69272ab131c943958796ab0f15ac3b688e10ad1561622f843eab071bec3e787290d6d14160a7819c857301d428242b185721abc15855818dca0a42abfc7250f7d26b636789acaafb24143e54e078172381aabdc149025e55de29785b0897f12fc26186d10c6d062eabb818aa7ff1aec9ff557981c648c2abbc813120555d6013802b0a5a05842db55738e4e0d3aab8c0e921430234850525b8ece15ec92d556f8d7a4fe2ab6c7391d8d55ae56185c315413d4e0dd8f52a74f) (ReplayFast.packedGroup 6 0x2d5ababce1b02e63c9abaad755176a0e745955755873e0e8458957539fb65d467e6853d1cd15d3e36583a125015d3623385aaae97118c2b557498e4a15caba3c56d0ad614a421f5745825656f2923c39507262caa6bfc6ed25012fc6923847d0efa2b8c5f885c90daa436c2d0911f242e49843de8725071e16dc0ad8d7f15a22a342bd92af2e46496616c8fa89aff1df42d0873d0f4649641dd85250af61d84b9a8d7f109e225c46a912705ca19a45d8573b82be05748834b3996722c5ab58c3bf168149665d6971116d131f604c96a097e31dd439e877d223e465c5f885a12e765ac489883cf26120bcc3799093248206840eb8c7d0af638c47f881711e8931f65d68c7d06b24962b58cb9117ea5ac45a0573bae760e5435e950111e623c447588f71066225c842885f07764be4b6a8b3697e3447c29390db28962fc42dc85bb076e5cec1ca815b0f5645a4b9a574387ce42ba923d247276e0f3c5464bf1a23e451486d944b25221b742dd83cf17e22fd45a095c38cc60b1c9de53b98af63f6a923d73915c61df488f8775232e5d0c36c81a1277216ecba385a1248e0edc568857b1e8a47b41ca86bd2a02297cae18ab2a48f447cba187750e7a1df48b687d1248e5d12ba3c775223e1cf4293914525224bacba2c6dd14be0b1c573925f27794ee63be847d21b616845719739223e5d0c3ba919706e255d49dc8ad10af63ea41638a5ea7731b649dc84bd098602ac16f807b04221fa420d574386e20eccb8d97232e830b647c555c58df642da968c83310565c8c175877514be4b4452283b906ae5712b9fc35923a55cf62bd8b68ae772ed4653971116ed570e47982c70442570ab9cc755242d5cde1c88a76ae6b5a7c9918b36ae6715ec5685731873e29dab97cfdf1c36061475c56f9adf20e32b96c3810d6d234e38d88d2ae570eec1b952f986b24be4b1b8b68ad972c7cb658b1296732d045c882bf16715ca61dd8376ae3f0494b8f572788ca107ab92c5f51f415c8e16582c716215c861d495deae3f0d5c861536f865253ac19752d18eea1cf4968911f14bd4b4652282cb2e364dbc33192d115c15c761ac8a76a55f0bcc1e783a9255d5c6e1c98a44ab230afcac852d18de60b2c1dc83eb25a22172454c35911515a16ade846f2d094ba636b801125d158f6163963cae33119c20f48bf917e564ab8bc40b0a81587e36f86630ebe587ab8ac3b9118a230c467905b105e217cb6a570f858e5c3a90ec5bd0b061cf4b488669243a46c438b971391c61e02b88c3592b995c3e3728708ae1b010401f864091530e74454570b88d222aa90ec73d08164874b4857098cba4c02926d4ad249959ce2929672a5ab149496a5707a2b2078c88a570588fa130ab81c5c315595036365928d057e085ca0688f2ad171e0429c8624a87346bc2059438907b073441e968b17415c0615e827aa6ff1c8c30c937eacc7130cb3184c4adff445cb7ec6b10e695bee22d9568adf308ac1da511785de445ab7bc6f50ca95bd6acd8734ade71494b3c471b8d3a1c6c1b956f18cba5bb23f7c0130fdd5bbe2ca876d26ed5bb63b7875106ca1e62b0cc74f2c315bae22c87e6add31bf427756e78ed61952b72c13d0a855b8e393872d0f3153de27a958c843f1a7c10f94f709b55b863c08531280d5b7e32e93b4adbb056c99156db82b64ae2b6cc05100a6196ab6bc6b504f15b5616386e52d3e4d6c0b283eeaca71b7cb2956d380f607a2b65c3592c6d2ce61ac96ca962b2ce415f8b14ada32a9caed8ad6ad9f1d5c95556cd877e4b3ab65c3bf07d55b260d881e897a71b7c331875f0c912e3e5c787e917a55b1e8d89690ad8b0f3c94f56c3abb62a2ab60c6d30c795afe2e18a84ad7b056c0c756bb81f60452b5cd3e114a95ade01a80390a8d5ad6331875f0f055ace368863cad630d64b57c3bf23a55ab6331956cac470f3cb1156ab89f22e3aae5c22b2b955aa63718704acf3185cb3c56a782060482b52c4830b695a8e27c9592ad434eac0b056458e8e1afcb2291aead1311f4b44569f877208841bb536f84420ee41f5885b10b2225c82d936ead3b185c37488b6ad37149c39a50b383ce42ca893c73d224d587eb0f8826ad33075c32c56978ef21962b1bc73d2c6d5a563719680ad271bf424186b6ad23102ca03510d87224432b47c1e706995a363bc81e706a15a2e20281110a8d5a2628696878dfa13a2893c761224d5a1603b868aa81b20ac12848a98d8206ec334940d0c4e1c6445456838d7619a4381568189f21c0ab3fc6e30cd21aec20584f92cfb501cb3dc8a50e0550ae1c9942b28414b463728833114e23249688826acf31d9c46a56779066229c147870525a3075c968524785d61d5c0e69246aceb075c1ab834cabdf0bbcaf756738af6150a299c73d0a6559c623384169bef3d2c6fb81851d4557be11495eeacdf1a9c35a827ca8eb11e4a3a566d87fe5982254c22707fa1b641138619257e073425443fd8c321b4c95f83fd2cc159ae16583eeacd300fc01d8274891b123438456678726293ab32c02700560582b2fd2bf0fd24bac1ff965ea5ab1d8496a56638a26106ab30d2bf0fd2597e2348416acbb143423c84c2acb71b944134ba18eae2e82b2cc40b2c8d595e1d290549e4b52c485a42d7841e0b5a74bce9d030a37ca6f5cdeb1d2e06147924f1d87ce384a727d25b15f1))) (q (ReplayFast.packedGroup 6 0x2c4438f8b1b148a415439e839d15a229dc52f85250af61d843aa962315d21eec37783c10b7643c447f8889112e150c981963696372c9453b839d14891c7e52282e716362ba41e182e705e62c4458d871f15d21d7482a8b2b0d9a216c3aa8a5f15a2177c10b903b0f9240dc4124b2b8efa16845f893b918311c7e1738b1b15d20f0c1738b11164a149c3bd976b1636415442d871e964b0bcc5c8861f0d664dfc1c5471f97e22de45bb8c9d0e3e2eda58dd055079e2eb459c4b1196224cc45924b1185ce41545f8873d16362cac58885c3243223ac81b8b41165a1d7492a4b41ac460b9a592c2e720aa2fc439e877d164a1d745a085a11fb615ec6418b6907821bbcba74b4196822ec62e69066968341541e182f32c0a5d6470d974f2eb52c965f882e716822c94bb94b41a0aa0f3c5a08bad877e297a5a0c1a10b9a3f147908b29aad647b2592c2e715d22c4e1e7944a85cf2a34b8d82e70a662ca45f8877d17622c4c5d68b1b0a4e1dec5c892eb0c3a2d045924bb185ce14cc1de8b290efa355c84c8bb1172216847ed857b18fe5d9c63d4b918a4e1dec5c84bb197665d9c5d84bef807e00f41974bb58dda11cc9c34b918eaa4e92594d24716522fc45e48bf50b8657da594c2e7248e2fc439e83bd0a662fbc3ae924716521f047e48b9107a92ca658d8b2b16521b24bae4b918eba2e443668bb497df1df43ae873d0b424ee4bb74bb58eba149c3bd8c510dc20b2c9fe974f17de4bac5da4c51994e5d3c89486ed15ea44e46264bef99365d3c89486ed17c7325c89c8c4a97233084946974f11d61bbc37386ed206e2d3460f8c05034610ec8a18c1885cf0b9c58bc3bb15190b9e1738b1715d12dde293877b18461d5417592eb0e6a327430e8b41881610746a74b17962e5c6c5464b378dca591a58bcbf1223e2a843be8b39166e2c5c2d08be2962f2c5c5a082bf0a4e0b645f98d3f0dca2dccb2c8b9117de0d643a983331f012cde3be8b3716ee2eb62d093b9163d2dde588852705b22ca4b889723162634fc5b94b37966e2ddc15f974096ef1df42d093b916d12cde29382d9166e0afc69f8b732b2229da59bc2d916ea5c8c69f8b73166e0d64a154b738eaa50a259cd73105b23e2238dd08528410b9ea0682e707765ac2173d40d05ce491c39e877d18a22dcc5bb879f0b861b2490c88f311e223ac47b8897210a217c59c97350e36168497c96cb175a2cdc2bd913302d23f6238dc5270e365cd40ad90490b7211c464c8b132a062c4264cc21b284222dc59b86f1173d2dde5fa8b2b16ee56445da4c51a81a491c1ea8fc896e70bac923877d18a232642d08b7317c74ee45f14b738efa16845f88b73163e15ec2e68fd696e71df42d0873d16e64ee4bb64b7384361e8c47988f111d623dc44b908510be1c6c95c837302b61c745b9963707d60afc5b44b73911220ac36683572322327c39287570b722dcc23884831c2d327e39e8329065606dc088824f0a860afcb9e4c998eea491c29392eb0efa0b649488f8b0d025c8c7f08c990cc2327a8c8c35708161cf4433888925ca46bc0db877f064e04442a44e17a322312a628d24717e21df42dd85c318a216849dc8c8298a32ddc3ba852720ce436c9758c510912326cb1f80b90192102c70b57738efa16849dc8c84a81b0b9c923940d0b862fc4afbc5cd1fb9503688f8cac85cf491c5f8873d1792308c6108b1b04364a3447988eb11ee20cc842885f223e2d341dc940d057e5a7c8a9837301060fac06a82e706b6028c3f98165104257da92ac3c11f7940ee15f903b24aa093a998d33114894c4615f9310907b1b4c41e4815935247acb4842e985d20b9c009881503795d9e16593fcab230d64ac8575f8af6407ab98d72316524dce15f8b749cfb39f480f853d2009491e9239372ae3b5cc4573533187422b9a34bc7a10d2d216e3ae8a7706b2216a469c7a320b6234a7dec6ef21e12fc6bb38bf126622b443ae83c30bbe5c743e44bf1ae722fc41e1933097e32fc43be97670b425d7cbb98fbd03422b442bd8f4523da450cb8ec8ff112e5c74b1b4fbd8efa16846428cad176e15ec1ac839f1fe23ef47ed94b1213e0ce41be97759e8a3b3c0b18efeaee75d7c3be97670b424cc40d08ad10af63d148f691430af61cf447f88fd112e1f6cb1b928d07ca29141d28fdaaee32804810575f97e21df4bb385a126625d7c1ea97331fe15d7ebaf89a915c55d7ebb886fd034223fc44b9773216e1864397975eaee71d743be85a10e7a0eccbb7857b2c6e3d141f28fdaaee31df42d08a012e664082bb7cc7f19062c7c370974eaedb320c9468b1eaeb31bbcbac57678a4e11f4bb385c90b615dae30c875320d95d9e998976707861d7439e8ae714ee2b8c1cf97698dc21af49405767a662149c3bd92eb07861cf43ae8ae715c62b7c37086bd2bd64a02bafc47d078616e40ad8a8d2ebe2b9aafec3952bf95d9633494070a721e029a5ca5f2eca2b9c9a58a76aec7297cbb197658dde5004475576395ce4a8c56f5761ae6e2a32bafc3952bfa2b7a998cbf115d1216e1c28a45073a40ea38fc359073a579415f93308a670ef43ae87a10a651a76427869c8d2f1a5c38f88d510a61a7647f943a8a670d64172839110b614cc34bc69d0d2d216e1c88359077a213c42d88ff26460fb40b4931caebb1b84940575b98a202e45bb57598dda) (q (ReplayFast.packedGroup 6 0x1d048b554158e765052a7cc03729f15e4620592b4af1f2dbc5c2842716b55de63629778a25f171c8ba87b7228e1c8489751758d461a9c8ba87ceaf1b1ab42d8578b8fa640a439086a30f715e2623e86d50b92451abc3c4f509855e162de8a9e8d1f1a3c9fc57838eaa48d2bc0c65d2edd5dc603c9770a4e71d549394bbb8cc619845dd5765aeca4a8abbfc6cf2e195df62e48c20aef3102cbbc451980e21462bb2c6612ec95dee293848320ce514c3009298917f11cc45f577989ee564abbbc8a72edd5dce35d94338cd25134a19976eaee301c428d50e18dbe198c870576f8dc613ec381576d8dbe1c0abb5c66915e51a8630a82210de21b148fa84730d415d9692791e4a46f101432e9236a1c343848f25763893213d4308575d84420dca89fc6bf227d5a0e37184fb2d0549d61ca92750f555d6e1ca8b06aeb3294463d8a82ac9b1ddcb26574f872229ca185c39106155d061c88a80ae7b0fec20c573589f61c22b99c4ff0d7e1c22b98c6e10e055c8e30d86f7216d5c6e2ea90809137226c2fc541b935223fc44b94170be25132a08c7e928365042b7bc6ad09895b863aa87baa89b1ceca2656cb912e1a72603c4fb09fe301a5cbc4ff172d45262e39148a50f47b494356b186e20ec2b3ec663091d413e2ea904eace70dc41d6564d887615ca917c5b30b6a1c94917561f8dda176c3e642b5844e0ad2132c26502b21832132c60d2b66183a12ac25504ca1adab02c7050e0656dc3c05591a4825642afbc5c3154d4c3e160930e88271b4423f8413005d57d637a84e8a8b308aca2c55918172178470f4413882612f242dc85b2289550e2e685b0a8df5704940543b8c9a15caa15c111064d504e110938ca81b1bf4974540b880a564a8a3d1470f6d501e9208e36a80b1cf4bb253b9890659348cb538d86e645a43d752d18e7a102c96853858cd259f29bfc5df25bd4dce39e9672a6971af43d3530385da0cbc0809412a597185496592a2a5f3010401d84c4a5d711f42e4914724214a162398703250a134a972c5270b72041423e85cc9e43088479052d18cd25014a03523f8e7a48fa92cc6630c8d46463ae914aa2bb186c3408d88a23b3cdc1a8503b8ef25bda7f9c08d2a853f5e88e83509f8b0f1c377822127093efe29393449f1302640b042ff8cd21aec3ae873d120223fc7c091b1112e189c17f87829f0319a430a875d0f421cf448088ff2362225cb7088d49e431bc423987e09c2f1abc13d4d7f8e662dcc24385b89a7f57ccafa85b0993f40dc842943a9937078c8ac4c998dda51ba64bc66111d1192e373864a99070e6c10d86cb22b931fe3348c96984311f486d4bf18ec215ec292888d112e15549429126973f0e6c9b04b9985ca4b2c9fc4b79878a57421bcc61706f12ca607180c28e3f080c16d42e796f21c7c59482e707521b5c1158bf10e7a0bcc82a838b29d206dc5cf8ad10ec242645cc4b9f96f21c7c59482e7075208ac5f886d705e60e2ca7481b720aa1cf4293877b2ed62e7c5cccb9915412e7e5bc875d15d12e665748a5f15be49548f59326964b2e7c5cc471f96f22ca45928bf10e7a173438f8ae90eba30841e1934a98430f341e18ff296f30b9c59492af16f22c4c594cb2915192dde2e1921896532ca45928a770a662ba25b9c2f527192ca688f8b2514ee2b8cb888a5e964b0b9c63d8b2486c70bacb30923d174200ac1b1811c964b2dcc1738bf1164a0e9494f9055076e068457485cd0eba2ca438f8f4907ca3efcbb1833b2cbd2ca62e681a11fba2ca47934b258efa2fc42e68be3164a16845bb4be3976a2a32592cbf10b9a419c63f8b730e7a30845f8871f0b9a2c94aba8ff3083a0f54802840b17c530866118c1d18422f24602875d0d860ef46bf4c7f97e2173417395752cc121361de884c97c71cf464d8c9d0b861b243ae92df225617845f14b7385ce2dcc63dc7550dae0eac3dc4b7396e62de65f88b7896e70b9c5f8852716e61734628d0db0d5a45125b9c01116e52ed61ca8ae697673f6c7f0877f1f652eb6073925296831ad42438489299a00ba588d44b228a0df442dc6ad208d0b9e5228bb50efa2eb42d082e716220eb41da8ae915a2216c5a0857b0462186436796932ee12e7e5d984f9173d2ed61738b11075a2eb439e8ad115c615ecb0f8ae10de644c25d6ca4505ce2c441da83ad16261dec293976b15d22d063ae885b14ee2b7ca0586610cba2d025c8c7730e692da63b990db020a1ac424496a096232fc41738b11074e2da45bcc77d0b4217345bbcae715a255acbaf4b6997e2173439e8b1320ce2ba43ae8ae7148a2accab586cb0786178496f4825a9fe20925a0d3b515c12c4658882e707662fc45a087b516d22a34522877d0b421f041e181a115a22de42bd8d811fe23d14bb883d52d260aa40b28e3096d3149c3bd8b9125d6187420e8d5d16d22a825a0cb4116ed2de695c8853120a2b442ef931c96ef1df42d0957505ce0ecc5f88ad10af62a84930841d20022da62058ade96830b9c5a083b2962f1a943db4b11962e2c445748a4505ce0ecc3aa815b151a4ae442882e7071e2b8c88f92d096832e4435890da96232ba4522877d05ce0ecc5a085a12e66447c588925896832e443589046967315ec2ef902096571b345da4b2587760f0c5fb4317862e1cd258dc46509d12c4616593728e3f55ac57342e785ce) (ReplayFast.packedGroup 6 0x1c942118421009616ec48188131202229c41988ff0c2a1e8429288d520ea056c4a483a1149a5c8c53383cb0172062c0c7813501fa1aecab6970f0cba19b4b4c82228af31d4457b45558ea25fbc88188fd0fb62cbc95188ff111a24048d887370d761d9429285550a72189432f8af7165e1aecbf79103120246c439b88fd0fb64a8c47f888d0eca14942aa85390c4a197431485790afa1564023887f10661d449da82fd14ce00dc37095bf079602e4987918709fa1362bf9c7510eaa2c0abf7c6e1165e1d5c3a887550e4a1c84a0c890111fa46c43ed97f120ca47fc2dd92a3186e102c8d7865d0cbe5fbc66057f18ea22aeabf7c6f50caa18dc80357ed878621d2bf5c6f509061d5c3a887250e4210ec94c945308d649babe1c65d0cbe4c0466057158dea1d5c3a887250e42514c21d859324dd4c4e37087ca90eb1d4439288752e2a5f0c98991ff189d4c4e98997e78e42465abe1d71526261d4439091970336317ab8ac75115fa2cbcb8a87512fce5f0c56557e78ea221d439291ff15c95f0e36185d70b7e13ec0cb97c2af7f197c247507b89f64fc4476907aae2b1d543a88cc510ea4c4c39291ff033632aa43ac7550ea22c0c43a9100a6c35efc90c51018ea22b2a62cd5ad185703cc28d4b59a2025a8a599c7550e4a5f8243ac75110ea22fe2e18aa890eb4c4c39091972fca2cbc3ab87510e6e1c943e792910d461abc35686dd0df61a042dc924116b221d46158b510cbe4d8243ac6c30f3e185420584f92d4622fc43a887710ce23cc99391af0f5e06dc32f838f048253a45994b598e424a4459787512e2a31645ac88670cbe231cab657e58ea22bf2bf0c5cd20c95c568cb92912e2a316432f91aeae2b465c60654078b8646bc8d487aea6271d4458252958cbe5db281ac19726252cbe3ab8b2f0ea22bba5fcc3952d3e45a4a804b2f8eae2b14bf09407165e0b9c5fc93f10d1a4dec2ec875d0b061cdc94a87c511fe225c81a4bf98e6e501c3ae97e1165e0b9c2c188f1112e1e1447590370bb21d7494a83df0f912cbe5fc88eb206e2cbca03875d0eae49545304bf98eae5f845bb8bf8ad1f1c948ff4bf98e4a2fe2a24c3cd20aa0c745a74b2f8e4a1d5c5979407289247fcbf08b770eae2a8aa24d3b50cba1d7439b872711e223ac44b90372c1e449c1db90f10dda2ad489c8ad2a80f5fb49488b2ea267118c106868aa0a71af49f8504d88fa16e25a7c7270e425a3a597cb4f2fc21d5c392904d05ce2cbc3ae925511fa1f6c5bb8bf8965f1d5c5978af2a09b2cbcbf54c55809601243254bf9a3fe2a8a5c7d24f16ed2cbebf08b4f0eae1c845c782e70b7e41340cd905305022fe48cb8c55077e065c05c9133280e595459750538336465c2eb8c54a09b5f843928721077208841ca937b11d642141bb815b28912e3e3ab97e1169e2bac392904d0b862e3c1ca90530cc6570eb8a956c971f1c848cb87570ea20bf439283bf05021a0482982c70cc63ebc7fb82d9232a0f3c5c79361817238e2829d1ff184d4136bf08737209a1d5c576504d8dd6570a5b5d2411c712d3e5a7875714c12d3e88f97ed2fca0b9c5a78b6b2fc21d5c39283cd076e2a3c575912511fa416c3ed8b77209a2a8c0ad8b9f8b8a41d25b5cb4f2fc25f9417387570e4e0f0c5cf8a8f253e414c1c7936111d640dc5b55361a6c2291a5cfd7e10eae2dac47e87db173e2ddc39197e71546291caed93e115a62bb492d8ab496d744945754b4f8eae5f941738b7b0e4a1d5cbf0872123fe2d3c5bb88f311665fbc2ba857b16d615a421088d90cc62df2bf7c72523fe2d3c2e187372fc62df2bf2d7e52fd75f9cbf597ed8eae2bcabf5d7e10b061d7c2df97e98bb24ac2bf2d7e52fcf1d5c57557e58b065f842df87570e6e5f8c88f8b7ca54f4a9c9bd532fa65e23d2bf1c75f0d7a198ca2b52578d7a2f4c92b87a6a6734ce47a25287879a0f0c943571f8e6e1c8444688970aae5c7c3c257dfafbe4952bf0c7550eae2bc2befd05d2d3d501648088ff2362225ca0257dd8d7619a4bee540f8eba503c8c84b5d8dc61b945ae57dd8e0a591c4638539112e5132bedc8f3114e55b265bc6630cbe32dabecc07900ee1a143cd57d7914640dcb0f57d58b8e4982a02c75d28094ac60cb83c325615f4e28b8f40a52b16fc3a185830eba4a52be8c6f909d148b6049922caf9f1b842ef87650f895f3627497cb88c21102994c5d3265142060cb85d721015f26163913eaf8f174c95457c5812605829f9c6e127e6452abe1c7410f4e23b42fe51d98786476498e57c1a64a4e9abdfd0f92e1d5ef62f09136aa6711b4a9957bb9c6e05ac76a57b986b21cfc3c157b7859644fabdac5d12f671d948a557b18ede1e62bd7c4fb0d7a17e447687a6af5b1d743e257ab858e0fbabd4c40b20115e9e2939214af4b0f0c54c518783da461aad2c2672b495e8e07282deaf431d343db579f8f1e157439a579d9f52399429e8f9caf373ccc7a2853d1ca1046e0a7811aaf330f847db4b23abb62c8abb1c5750a7a5d8a95bc231256d5e5eafd91a925455e564538850af2743b4a438656a2bb18648ae5667872a599ab04c3c12c1104a60318128ac3f1d94b0f56cf8c325b3a993c747264d192e3b1864a96ef1d0c5bb51af8e8e46ba63cc74718f14bf636392fca78b01349e241d988de0762191c1b30645088e3728222a2d7))))) (q (q (q (ReplayFast.packedGroup 6 0x1d5457f8587a80a46420c5cc37031603f459786c30eba1cdc330915b084a240447f83b72362225cb4592de83170f0c07e8c3703162cbc361875d0e6e4b7c3e4940515e910968ad8ca111fd062e07e8b2f0d86063c61b875d0e6e062ca2493b50cba0d7496f87c9120223fc8d888972d150d763e097a4831703f45978c370e6e0d740c583850d861d74b0483c12bee4b7a0c5c0fd031e204c61b82e70eba2cbc39295db0b8a2e7c832815b084a062c47f925514a9062e59780fd186e15ec62786c3031e1d7439b8721112e32045f89637076e1b7476383e514aa062c55c442594aa582456b435d81fa2cbc361818f102630dc173875d0f821cdc1ea835d07864b7c3e485c311fe2cf464095db167d0d763e083d501fa2cbc361818f102630dc173875d0e6e1c941e0925525be23fc2dd85c319024194b618bc7178a564408242259796576c5f3418f81fa1d745978c8f179a03f43ae8c370e4a1d5440982e7192a22343e08371031e0f5411281a30842498c4338b2f276a19748d781e7112e0ef417e8737263a1e0c3c088fd06b60d742c3905b084a306cb918b9f2db62c82212c65d2ef6576c6078c330d764ff4a0b84fd0c4e53e47be42258f820dc40c783d5120603f461b881305ce323c64a88970e6e1d7459786610f0215d44588c97249207c43738647224e219c91f8c55077a1f2447e905b08422cbc07e86610eaa0bf439b8725194a306c5038b9f2d12056c623972925720dd42128695044a0ba43134ca58e4a1c842b4418f8eaa03f44098c3705ce323c64a8867077a1d745978757031e32046508c8b2bb63f1c616831d081646bc7da8fe50efe107c2338fee9943225c45880fd165e1c9c3908c972cea49220c7c0fd0eba1d541de8ca10f9a23f482d8725102630dc1738c8f192a225c5978ca51902063c34a86c506ee056c5cf8aaa831f03f43928755165e204c61b82e7191e0ef43ab8cab02b6418c0c74cab86e241fc5b795db16a63bcc2059665083a3f920c7c15b157a18545cf8a69155608840c74ca581fa1d7439b87272c1d328607e8c95112e1b9c07e875d0eaa1cdc3938ca12c1e2be2650c6ef14d132561de88ff2639323e07e8b2f0eaa1cdc1ca83bd2bd62bfa640c0fd0af61494b8f4c5f83ae424a5e6d1e311d640dc5e64c378eaa2b345f488fd0fb60f0c59780fd23c61cdcaf58ac8902703f43ae8b2f186e204c1e1941b1591204e40985e30eaa317c943875501fa30dc62f8b65165e3196b048c7498bf03f43ae8b2f0e6e1b0c1e192de986f03f43ae8583186e4ac2627c75d23224d5ca264c378b7e03f43ae8b2f0eaa0f0ca0d8afe90272cbc5f48813186e23f43ed91e3072a2a2261bc81318631d54566481397d223f43ed88ff165e1f0c40980fd165e225c3ae91e50cc219743aa8903276a29a2481c75515f1204e390875501fa2fa447f8b2f11fa1f6c3e1875d112e160ca2691e50cba19845fd83c90e6e1e141ab89031026240443f88330e4e1bbc1108c31017247d414a81d7189e195c61692b106a211f461b4c4f86ae03f43ae87270e421ab49588351186f16ec09296bd0b6930c659780fd17d223fc44b875d23ca19842c1944d11fa1f6c3e1875518622bd437a8c60986303f45978be911fe225c3ae91e50cc223f43ed87c30eaa2be4390875501fa2fa447f8b2f11fa1f6c3e1875d112e160ca2691e50cba2fc456d930118c12fa6a3580fc979b0ef43e44b518bb22cce1de857c917f176497b48a18eca2b6243ac8370f951f0e36193f08cdb22fc56546298876593494c9337025a44b22bec7cb0f921a6c9b6457992024bda0c7c7a10dda11cc45b885112024bec1b940fda20203f443a87510e4a15f40c791ff0af21764627457990ea03f42ef866d10ea18a43708b2f0af203f4392818f08fa16c42dd92a311e6229c45991b123fe122c2be86c30ea21cdc64097eb1942197c9de86250e06236406f953525165482336c8750bb203f2314c0fd0e4a063c8ff88750ea21764652418f8afa03f443a87510eaa063c2f185d10c52323c5d88c5e8c5315e40c787510eaa178c2df857d16664fd4606418f8afa1d443aa8725031e5f84627418f8afa5fc443a8629165e15e436187510e6e1c94832977b0b76063c8958af6831f2cbc2bc872520ca16ec95188f3236218a4bbd84830cda152c07e88750ea20edc3e188a10dfa2d445ac865f235e0f240c74b5987922a425a8c7570eaa1c8c118929f24f5228659786e10ea21cdc45083cb1705228695188f3116646c432f910b277a46bc1428b508cdb15f459785790d8621d43a8873718be30c4bbd85c328e232ea314c75115b203f42ef88748afb21d42f080fc8af303f443a87510eaa33142bc8cab0afa1784632457d8ea21d5439291ff186e2cbc2be8901236246bcbe186288afb47fc61b857d0c53177c64a457d89061b8435d97c32ef646bcb228cc11146219c3b191251142231c88588d90e060a1421084f52d0e2e2a2bcc5d910e903f63aa80fd0ea22c0a2aac681204d03f607e8b2f2fca1aec3a8855527e22b922aac8752fca1b8447590372fda1f2a07ec8752fca5fcc59797ef044603f43a88ad90847576c55442238d76170c2058b5916ed063e5f495db179903f6bf78751220623f43ed8b7715521cdc59786bb0dc21d9476397ef220623f43ed92a30aaa109c2bc87210ea2) (ReplayFast.packedGroup 6 0x5f72002cb35031603f447888f5112e169489381ed185e00146498cbf04a232a421285bf2472175cbf58c62800b03f40028719185e07b45978b350e6e23c444b912700261b8c37281ad2d1e32541c7831d03be06f40d541df8dc61a6c59786c303161cdc5ae8c5d28922d3c5ec83b7271906f60c597eb15f506ae0c587550e4631246468b7127c251241d9401381fa23cc4538b35165e1b0c009976f05ce46c40f687370c4a10144788897224e2cbc3618b350e0613d40c58c8f03561b6459141ab966a209a009c0fd000a1c5c61781ed166a23c444b9127111223cc45391b111d6062c59782fd0e6e06b40de8013146228344f481ab2e2a1092009c6c30e0a1c0c06f95fb03ea18942048037179a1f9c44285070b06004c3c341bd8b125b943c341ad831603f439285bb0b7e0b9caed9065189106ae0c587570ea21c840258a31141a27a421d93010dea403493740138d861c1438180df2bf607d43128407081200dc5e6879f0c2a1fac3f2881b104e06f485c81ab08ee1f82002cc2f03da2cbc3618b350e6e23cc8d88625080e1024afd803701fa23c444b9127114e23ac5e6879f0316185417e968b0f021e0c8f284250b1214c450392cb035a0b240ef93bd0e06037c00280130a0e08f44428a0d0fcd004e3c08589084a449c3cf80132bb62832002d5fb035a281c01b80050fd6206c41381bc847b141c40b888525ba28c43f340138e06037c01b96050fd6004c40d8475037a08f43f048178a0e27a48c042c981fa23c444b8737166a1e0421281ed224e09420efc8f3236220ac47b885f165e1b0c59a87370c4a102461780fd11e2225c3c187810b121e7cb45853125961a6c0ef83570a7a10940f6912704a21b940c587272bb632345b8968d03ce051c72d4251831632920efcb2f166a57ec0d680fd140e0d5c01b86c305fa1c9c390804903ae077c40f881d102e1f8c9aa83a10592094406a918f07dd30be0f68b2f166a03f44788897224e062c65082e7185e1b7c6524c2f8e6e2cbc07e88f1112e2cd447991b10d861d7cb4586250f02162465082e703da102489388a7179a062c6178703194b576c6494c2f81fa1d7c59a88f31166191c210864911e2225c39b87810aea2cbc8d89249140e57ec0c582fd0e4a1c8461780df277a15a46494c2f809200dc3f394f9110a4ef428541ed965e1b0c59a873711e646c431284092bf623c444b88a711662f340c580fd05fa30d434c8c2f0ebe1b7c88587810e0a1c0c0f6858901be53e2650c75f0b7e5d9264bc7570c6e5c64652440fa35e46c447185830b7a479438b840e91cb1d7c4724c95884a0b9c36193f10b7e23cc47891b11112225cafd91e50f0e06dc38b83572856150a647c47d0b8a12f2637c5d724712f365e691ae9807062c5674b9f9f3a188c7ab4b3581fa2cbc334892383162c02481c76124c51a660c58549155919c699787c28a931c8494744a18b76419454d418b8786128407e8903165e1b0c0c58725166a176417391ff0e6e152433890650b7644ac55246718a92128407e818b0e4a2cd42ec82e723fe17842ef8c03173e30222a4c4a101fa062c3928b350bb20b9c8ff85e11536128407e818b0e4a2cd42ec82e723fe177c3a88c6f153d128607e8903165e1b0c59a818b0bb217842ef875d0ea21cdc392840b0b862ddc5e788f311e223ac8d888771112225c81b91af264e48fc3378671006e152449183c321e21a64250849901b246b449f8c6f126132069da8a9092471cdc07e875d166a240c597840b0b862ddc4788889112e152447991b1264e46bc338866f11d640dc43b8bcf0d86062c2ec85e1190200dc250849901b2248c8d645498b121e1409e854899031a64a2849038e4a1d543a8818b0bc22cbc07e8b3519020f0c48185df157a2be46378ada9903062c39280fd166a176417391ff0bc2177c3a88755181e306c6378c2d07862e7a638c3dd0f0530de3ae8c369207240c8924c6faef64c04b26974528a52e7e07e8b2f0cc21d7439b87250e422e7a635c57b111531961ca83bd2501222e2058b7711164ad261bd5d5289930ce3308f6097d31b0c3ae86e10cd22f9c95191e32fba0f64af54be78dc21d7447988f111d6229c44b90370e0a1e0c1ee89a8979f5a445e6d1a916ed2cfe3349680966b2cfc59a8ac297970df48244b3f8bb2062a59acbcb167e2cbc59a80fd0eba1c9483285bb254623ac81b925514b52cfe59f8bcb831617845574b3f966a0f0c597872520c62cfc0ad95fc973f4d74892842111fe15a444b9282967f03f459a83c3165e1c9483285bb254623ac81b89a90d861cdc8958bdd289231ba59ed3b5158d2cd659a80fd03162cbc3aa87250e42177c2f083c318d630f483284832ef61bf4638866126ba108494e4b3581fa2cbc3aa8c6516c92c8645383e30e09281e33881f72bf5240e8f5923e902716f455544258b060b9a0c7d1b1235d062e481818b031e03f44098c3705ce2cbc3aa8737164210945f49449140d2c865fd91910cd2313c7c0940f120223fc2bd871d236222245f594392bb62f3a212c7570ea21a040c5818f01fa2cbc3aa842517f619a4813442597d2281c0c580fd165e1d541e68425253e32f41e197671669281e3aa8b2f01fa30dc40982e70316281cb048afe940f23fc44b890123622e1c3349691224e2d4caed8b6e9207062c07e8c37165e)) (q (ReplayFast.packedGroup 6 0x1ce43319463243131367168c4789a2402a61dc7392fc530c680c900f099a38da16ec52705b930be3b985271861306e03380630b451c56239871498271bb4bd64be78d86456c32f977712012e9e3a692349743481c7a74b2188c211ac27443d78e721af4370875d17422c841eb83d9286d2c865d087390d7a1b843ae89a92bce2c844804ba18d7a1ce45f3950081fb0b1c07e970e943300fca944a1797422a4c5d38c131602149c60d8c2f209205740af85d9142e28646538c6d220e0b9c57e8c338e9a516a617cc1b0bb2178462641c58da60714aeb4c1b8bc22bfc293921515712e9e5498ba11602306c61783c30a4e1dec61882f3174e0014955881b0c3a187c0ae815f128a00ba618c04f00a615ca2b8c9f50e8615c25d3c5e1174e5dec55c4ba7abb617845d385bb2bee419c61d4ba78a965b445d386c922562bd22b8c9cf0ae228aa617cb010bb22b8a616d2971f7d306e5d08c139602177c56b4c0f8bbe17846214c0b8b8a14342634c098e864752601c6d9229d2fe63bd82f50e692e865498b71879e4eda5b7d107000a1cd4296945f005d2dae2a685511da92d8e35a86a925f12d4e11b9104969f1b5c3df4b4b8b7a5de234dd4b1213d0a4e0a59314851b0a4c34d828c96931bbc34c4b3f8dae0ea411593410f7d2cd63ba87ce965f059470f4b2388f25ba2518c2b901692836892910911d1281e38790f093d3210c34e49238cbe063e0c789009097117c22047cd8eca177c3e645558ece155240fc0050d621224b7a481badfa16e240bc0050a4e1dccb7f90468fc314943b286968fbb1d8c3e647878e561f3a3abc1e526cd128e30a86c32232478a24dc4a30d26126a3aad5032f2a58f23a8cb7723524c9a38ec21b07360ef434cc84b0d321c4c9c14699a1e21c3c425467184360e4cb95465b8d7a1ea22ffc2f9046a0e320dec6ef22a606f442b870f2801162616c8f1a8aab1ba48724549874a59541768ba1298a48f2298c8a728211286046802e88ef0f242f087cc88eb1c7438b8711072a0c761de82c9ab8251bcae387a8844b5d6c54c41df800a00fc01e832c835700149b741a98cb644cc32b40fda7660fba009d1692eb900160ef80050e42465c00981a90a920012009c0fd03561c948ff82e7002615ec59785d308ea00143aa8721232e2af20d4c0fd0356004c2bd8761165e1d5439b822525a2222c0d4422581fa06ac009857b0eaa1cdc3928c09181e302c25097e283bf2cbc07e81ab002615ec0ef8737044a0b9c44581ed000a1c948ff8549154908962bd85cf08e9077e39b8b2f01fa06ac009857b03da132400287550e4a1c8411282e7059259fc8ff81de859315ec94781a8844b2cbc07e81ab002615ec3b087552ee62bfa0efc7550d3230b20d4ccbd03da3182009c1ab000a03f4597801305ce11dc1e981df035208945e78725288108960d4800508ee0f4c53241a9835203f40ef81ab00260b9c597800508ee0f3c39082c90f9e4a4435686c3208e056c5fc8225152219845e642c995ae06a616486f101fa077c0d58b2f0d8611dc1db82fd0e6e19a4b1e82c728ca231c46193bd2c8e5f744338897105e14e43af86270f0e07dc8ed81a9271e4d52164c0fd0356004c1738477000a0f4c0ef82c90e42465c55842c9800a1c848cb8ab90e4200140d587cf0dba1ab48cb80fd165e1cdc3928669179e0c7416382c927790c768ff8b4883bf077c002847707a603f40d5801305ce1d543908531063a4a3c645431d800a03f45978755252232f4334831c8a63465c9478c5a83bf03f40d5801305ce2cbc3308643000a11dc1e987550e4a077c18e91ff183659fc648431d800a1c848cb87570ea21d5439287cf0d021ab418e91ff16a602e45b59046863b06ac597848b0816325c80441df800a1c848cb81ab165e1d5c3a887550e4a311c8ff8c970d025ea4607401383be0c7407e81ab000a2cbc0098ca122da14c2009c1ab000a03f459787550e4232443eb8013188d14c60d5800501fa2cbc3908c870fae004c62044758b7e19c218ed44b0009077e002872103be0c748cb8b2f01fa06ac65080052522066c62b431d965e03f40ef81ab0f8623d42d285bf0b0631ba0efc00507a6077c26480fd0356160c2f180050eae1d443aa831d0b422dbc0cb80b9267238c49628df88027175c2c18012863b175c8a286f30639004e3348012863b066c659825083bf00143aa8721232e066c63041ab88ea077c18e81ab034230ec0cb85d71e9911de00287210fa511d60d58ac28813229cb0042c98b76436a0efd7e7000906ae0ef8a8901fa00146188395165e1b0ca8088eb0592447c20486150e4a47fc60981ab16c50b2647988a701fa30c42048b2f0d8600143929601035a47fc1644409800a1c8418e919718750c7607e8b2f18621b0c18e83952a0223cc453960114b6447c002431d83be2a22164d11f169509469488554847b18540d588c3035907b63b084270dd230ca0efcac901fa1c843a8800522422cbc3348757079e5b1416c916122da0c743408fc31f5e0f747fb41bda51a1f748a94005800a300a0d6c6e3167d06ae3d18f2083171a8c27440058eaa062c0028b0680271aecbb784fb119a16942ff4005965e0014951818b2e061c945978005254616ec07e86c327e20b9c83291e312460e3c0c595db072a2afc3718a9920aa2b7452a8761058e) (q (ReplayFast.packedGroup 6 0xd5c6ae91050082186430e94af083a019c25c94c102021f9402f87f1110e141c6af8cd12a723434051955f213a337c2a88f8119f5040601a80370066040466449399a6e0cf449c4cc38196346ca60808b2a8901fe6ae86190c6e13b46ae80ad220a35c406e94b50286441c30c861d1aca012c3328cd500661f9402f87f1110e52bc20e80750916028caaf850700fe553c67046659aba531c05646499aba02b430c861d0c92330c33294bd19a9332e07d93ca8c931ca435987310c321a9430d861f03d619240fe81ff03f207cc69e8d211a6207447f7918727863cc2324cd4903f607dc6a18d2b0c92461a661c4ed1a8e35740569105220e199427680d51aba186430e94af083a18dc03a807b0916359402590d1292208ec170489599d64e7468646658e521c8c3cc8d78894348d46ae40ad9aba4944056432f842640ca102c6ab0d66186c30f820503d242ec19b80f324f9040666594b7199902b66ae86190c3a1a9405686b11f8d02b62768d5d0e62186430f8723112a128406e80db1a3635b46b48d4101164d4c0568d291aa20404675832f0a760c2453941018d621cbc08085b6894313b46ae88950cca186430d8cc3220e35eca61848b295e18dc0338d191afa360c6b88d6519de14ec56384a119c6109c8f585071a2222144029392894314eca7794f301ee12846884d1999863462904cac1158e109c5574d7ba4124e749048123198635ec91f8d109af7330c6bd923fadda35e26bdcd5d0082187c30e923f009e03fc6bd802f0116338291fcca309d948269048d5ca307115c28391830b1548e62a885649a6f012c0248d369a8f050c0a08d469af705942764d1b81ba5362671cd7d29ce3592661ccc31ab915be245841c89db13b468e8d5d19c648249ee44ed9aba186430d861d09da132486494af2a96523c232856f1a3347f46bc4cf98d764e122b7cd71099a3592276c56f1aba494430c861d1aba552c05b86ab0d6248d42768d650c32186c67c47f58fea02822b7c0b71aba1aac35886190c3610842b78cc324a213b46b88cf9956e48e455a4cf38c32186c8f3456f884202dc35586b109ea13b467c8d5d291e108430c861d0ade552c68d456f9a321084394872f19e615bc2a88ab09a37186c55b8619156a1ca43918d1b1a2a198455d833d0f3133e66ae86b108421aac05b84f509da35eca4787290e5e15a49038cf89af7357421086b10d5602dc27a84ed0e521cbc39186190c3a552ca478aaf0ad22ac46bd857b0f262aea6bdcd0f02fe35ea2a3c5250a8d48e632f8ab899f333e45584d6381d2358a806cd89201a35d291ac6190c6d482603c94ae9ac7055c0ce48958c321874232889499f3358c904854d0a9e33e2904cd610aa633f2903c149262947ae02781070941040602681008943187c30e803b094140f6101829d2079476e04180d7014146b61509252a35303a485a518f81c642d28c3c7310e463fbc1959380a30303e4904517f84ce0b62598c6e10dce2cc28b0c6610cbe2bf25f3c5d517cd454e38290f90cb53ed639486190c361c8c7da8794a23301dc0ce4d1781c61412080c03d0c3e18740498101005d345668a8d16a20f441c22d84591ad1441e9b28d7ca20b186430e94a69a2b34543228d1a9a7734ec6c450b9959e2c1c2df8ae8a13f1544ab44d3b9a7619146b34d5b841e589a6a7cd891aba188c6964d278e8e349a689ccf12966344a324d3c30c91333e6678d4f09263542693c6c3280d06660cc8cf099730554b144cb18ebe565a656c20703d1328e68081631a2132760a49628976f21a42144b2d8c0e500a50ec7290e461e5a44ac4b1083122460cb8ae88c931ca4398861b0c3e0d3c46b93888b231d9c324450188de4b5a278cb010c32186c65c8a1d0bc632c434092d324961e443be836529aa111c236846308d2349c8838d2d1b0235d46b38d5d0096048c678813f0a7a16445d58891112a06e4431902f0a0213c250eccb90c32186c658868124961e4483b846d217232e430d861919621a04a6a924b08d2349c231844706ca1df483b87910cba2c0464e8a1d19462edc35d86df1b0234b46b3963303722cb40088cad22aa23cc4538705059e356c84f8d1c9ab7050c1f095691ab6154419c8d02996332e45808d89196247f45809105220f18645795105996253546968623291e357285cd09f295132e639486190c361c8c65c868125a641dc3cb846f217244060d2949ca1cb34b46a2824719ad42e630d86190d021ca4391879708de41fc301949ca0ff1ac439785b0a0ef186430d904780ea01cc3424cc38c321874aa54cb996021ca4391879522ba32c630d8cb10cd2197c6614cb18c32186c6588cb8a01b1c046a24fef8c32187c130820903a135366ab8d4d07ca34727f2c60303413f1e261841c9f6b1e5c23791e69f03041ca6f4f7d88de1a127b0d51d1e4311ac28f4f0b8b2a4c6a16bcafb160a198c58041d98d120764236861081df03bc16b4e5b88d645fa662cf691f5a091c6da4cc1a6ea23c2325d15b2212192a65fcf0b1b32091c78d4cbb85ce2b92659c6cb2a0132ae7a490170bde408a653cf49203e17dc80b4ca59f4a3d941238dae87135be41c44ca18d4656a264bc3b520a932563a391af0f5e2752646c6d30cee482a645c5f50be64052643c2bf0596265a637c4250f0931761ca87ac98b72dcc83b4c578d92) (ReplayFast.packedGroup 6 0x156029804f0bba0b74507404387ee017c437939f08510096024804510323aa46eb8025008601546c9808b014a1b4479b80571d4e3b4c0588eab048e25dc4b782ad0c463b242578ec28163039438f40a5808a375c40c80a51d92039c2a340a5814a3b4c1568946814b029404580551b26010c01280451bae012475482070c5618b47618ea70926258c123934f1d55029604580551b26012475488191e6e015c7538ed3055a28944e886230cca5cf4761408b80aa364c01280491d52206436c86d300ae3b4c045845f0cca3b2415689d08117009436986d9008a375c40c973d1d86022c76480e709d9022e40c80491d52009436980571da61b6402a8d93055a124c4e84055808600940228dd700923aa440c8d3909c23b2402a86d904e21b4c75380571da60ab42738a2480af081c23186510d09015602295071bad010e0228dd70086364c07080548087010c11d83d9008a375c0248ea905563af414e8eab048e3a9ca43831907ba3aba02ac043047601149bc8dd680870f6401280451bae010c6c980e1011609cc32980b08087012475481e103ce447c0228dd705563af414e8eab05022064001805500ae010c1f083dd1d423abc07181550c9601f4858845f0cca3b4c76480a5055a20e2325c0490096242c32589088ccb117c22e8ec909263b0a1ecc0491d5201146eb82ab1d7a0a7475583d91d6d194e0248ea903ce447c012804b0db225fc325897289cf188c76182a588ba5cf2012c0451bae00940718ea101ca3aac0248ea9054a0cdc1f48eae854b01146eb802501c63a840728eab07c23af2012c0451bae0124754881919fe0a9401284e721590ab633287011d5500960628027004a025404b86532da610fa152c0451bae0124754881919fe0a9c15682a5018519960248ea9008a375c14e82032f45151e22f84ed89c2146a250c3c307762d1a207d343000a0c821aeccbb15850cf6549840f151a151c54c84a1152a1d7437086651522198c19e87c511fe225c8f28a88867b128454a86651522198c2a38a990dc2103c54684ed15160d74543873720ce16ec19e8a970d7a5f8c3d385eb28c519962a38a99081e2a342ec84ed15160d7454393010cba151c54c84a1152a0014536873706b2503a250c4ed15160d7454384a1252e2a42250c737000a29b42a38a9906ba2a1c544874f151e1d3454b8a9309421b842078a8d0f8623cc45991b10b7e1b0c39187632256197c88592fd277a28ec14296b889db103c54684ed0aee2a22276c54715321d942078a8d0ba20d74543873715265ed447f88fd112e1f6c3328a95189e1e04547866315221bd42764665881e2a343a6874f152e2a243e18a8e89db103c546854715321d942e887210ea62a5c5448bf111e223fc94493f086bb103c54685471532175439b835d0cca2a543a68a97151213b4549466586ba103c5468547153217540028a6d0eba304c47f8897207d0d762078a8d0a8e2a642ea8665152a1d343a78a9715122a3c3e188eb206e0d7489b4665881e109454445478a8e2a4a324c197255115be9808a908a8f103c0cd8a8c89db16fcbd744a18f422a14b5f840b0ea22f3490c865d0cbe23c4548888926022a2c3b285250a8e0c04965440f89da2a54250840f15262a5454b800514da0e7c3ae87370e4e0f5c8aa86e10d7a198c47892811522225c1db83c12c1e2952207c4ed152a12843ae800514da0d6439b87250ea62a3c2b7840f0f0515be46d9037242a142e99f8a8689db001453687210e9a1d3c1d88a9715122a3c1cf8a9322aa23cc459850b1532465c94884ed150e2a44bdf8a8a8a172a4c0028a6d0e9a2a5c8aa88eb206e142c8a18a8a8a170014536874d152e0e7c3a78a8f0d861cdc8ea933f15224a5c54344ed800a1c9439085950ad215b47ed887d211e5d42250c00514da0d6454c87370e422a4c2508a8f0ea62a5c8aa88f1112e5ad49478a9089430014310877d153244bc3ac433d8b8e1d3454a8a890ea62a3c39b8a8d067a103e3348a9287b71b14423433d881e172454241f9a09a17320f9c46d19e506fe1fb8428815b113c81740679aba523c6ae86190c3a552c03380ad03e6192427681bf00ce02b40fc8649067a0cdc27683db1a4a05b467a43dba9aa35e20dfc1bf1a5e33dc0b18d0702d605b466e81011a6906fe19e8d2f067a347c7f78d3307b60ce469a40ad80ce07ac32484ed0d661864352861f015a487c0e883191aa6199413d83db1ab20ce46808ca302d63384080c0e5235902b62768d1f066e0cf46ac816d1a01019e32484ed00ce02b40a8939d1a1e058c9e18cfc815b019c2508d610c9224e42768d5d015a44146b480dd1afa441c30c861d29a233b401a93bb0fca1fcc401841d091612e46648cd280cf019c6ae80ad220a35bc276407f8fca1fc4a9c40679aba186430e856f1aba02b488284ed198602b46ae9105220e192403f84a100ce24e4276814306ae3334668810119ae1f9402f87f1110e54e40df8ce9298a342a0dfd10519aa52dc0a894af112a4e7403a807b0a1613346828cdb0e023424170903d05be08ec6838281037d33562648ceb19ca142c266870119b248cc6734cd1a98e3572666c0ad1aba44148838649094224e427681430c32187401a87e50fe2200c66494bd19ad33263248d5d0e521c8c0518009022a0bf4a5787932959019e49c84ed0286)))) (q (q (ReplayFast.packedGroup 6 0x25ec5988763073e25e22b8c301085200fc02085710db6230c81b8937055a1d3c31f8677145e1d8c4b946db8ae21b6c49b48e99f3a124c6d346db860210a401f8041055a1d3c31f8a330cba26822b8c301007e010483088f31166229c36d874f0c821b442b846dba0c223ac81b88f3114e10a4035806900da01bc51189a10cba25da2b8c7a50476249c1808429007e010436d85710e9e18fc2e1865d1342273a2b8c6a90d461e9411d8301085201a401f804100da0b8436d874f0c7e19dc32e89a10ae228ac1db91cf11d12686370882692f300747634887807e010444349638cba197c4b14847807600fc381870509fe0af442389d492e701b4035806900de007421487c50dc228ca4b3c301238a26bc1c790550722270238fc76f276a068c0f3879127420d42362c71f0f95161e3a0921a86030c0411d84290b0e25e439c875d00d601a401e804100da01bc94688f111d6225c81b801d2322456c98e8a0b0cba1e0c3c083dd0d8a15d4170979c8603161c4bc84290602259c1eb865d0cc6192a4b3c30112e9192e9da89708603259c2c3897900da01bc4b983010db21b4c4e78a230d162f343308a0a860325cc2148587044e259c4bc87390eba1e84035806900da01bca66838f0602288c34591e311d640dc00e93b522b628aa180c06b007a00fc020806d0c7a4afc32e836f13560d6473387831a963ee47ac83010c9525ce11384290b0e25e4035806900da01bc37086bd12e653341c789a092e7259c214858712f21ce4036806f0da61a2c5f484290b0e25e44b983d692cf25e42c38429007e01044b389f507ae197433496c113e1268600e942c92f32bf4214858713ee1d0c4d08979251a23ac81b806b00d201b403786e128ca19749da801d22b628b24d0c58713ee1d0c01d803f044e2bf435e89a116ee1ea44e9838f28fd26862c38afd0d7a10a4370822700d601a4036806f11e623ac4539037003a456c9898a2d0e3f0edc8b345878b0e27ec4f98587134227ec38f865312c227ac4fd471f93f60ab42c389a1141e289448d84290a661c7c4f84a25855a10a401d803f134e25744cf82270db209e432989ab057a287c4ce4a0f93f60ab44d0808b074e0eac4af8a0f12d927ee4d08587085200ec01f8041146a27544bd822728fe1b6413c8a33057a27ec4d792bf074a28a44e08a1f877a4ff24fdca3500d601a4036806f05fa0d641b7801d1f81268621489a1146a27ec11d8a1f138214cc3f689ae943f10a44d08a3513f601ac034804100da01bc50f89af05da00741e681df06ae2d1c51283c31fcd2d1e01e83c31cd928963ae873d0a7a4a9250fc9a104760bf464b49a18b0e27fc4a5806d00d6268417e836f037600fc1ac8f58934326844f9c9d313d71b5401d804113e526864d0808b133e27ac82a899c93d710a43ae806b00d201b403783bd003a1f2447e905b2572056c83949a18e7610a43ae806b00d201b403789a1133e0e9c4d983bd003a0bac3e481df11fe0d5c44b8783249227aa4d0c06b00d201b40378a25134224641d3842900d601a4036806f003a287c62789bc92df40dc4b749a193420e9c4db4a25847659cc507c2eb03be0d5c21483bd141d287e9398424941f01b4035806900de007439d84290eba1f24af488ff112e1e0c924865d14174ed451549ff855a24da4f9c47d0b9213124f7c08b133d27ae32e89e7a76a27322c3c58712a1276e11386d704f127664de865312e9161e2c389268e3f1cec214875d00da01ac034806f003a1b141de87c911fe225c3c192490cba1c7a2c3c9db13b2252c036806b00d201bc00e82ad126e10a42c3894493b701ac03785c70b56252c21282ad008224dc205900093b301b4035806900de007481149d7a0c21ea41cd899c93a336dc8048493203525fe827906b182525f698f82f32272079c3bc909292e7198c4b94977803a456c4b9d3b5143d25be2ea8c1292c74ed45174939857a211a497c6b90d861af4b868a22921705fc0bb8ea0921337e475281771dc922561ca974090331af440c48878e9e4af2423c6d904f120e63b993769033173c83d4803884e43723f6c3b301151f0e4dd82ad13811c7e9da89f28d8b0d5c1ac89a105d6077a332c65d0c7e27c2329c3a900ad192e46d85370fd918ae21f8572895f00fc02086d1095d151e4be85d112d512beb86863d0e9e1a2202acb8f224d007602a807d003a12ba276c4ed0bc2177450544ed93ce177c4ec44af88521784490401f8ef60014175969a803b015403e911f003e00744ab401f80aa01f488f801f12ad0f6601d80411815007e2ef892e803b015403e84af0a4e48544a8805500fa0f6400f801d095e576c89c904902c2247482a838f0e861b248ea893c89cf102c82844af885217644994429a23e255a1ecc05500fa447c4ff805500fa0f642ec89ee87b3015403e911f07b227fc2f089d687b3447c02a807d07b2007400f89ff0bbe27b4aed85272272271490a89f302c227ec82a86c9071e10a44fb873923a910a6aed89c50d9247144d0874523a90f664ff85df0bc227b482489d685bb1af489542ad8ea65dfa058c3c905ca0e64a37408b800a0bac5f74057844e1b5ca664055a23e0134029808b00aa015c4f54055a23e022c02a40a580a2013435a86ad0575022e04580a50bbe17844ed40a580a6013c16e408b80a6013402bc4832111) (q (ReplayFast.packedGroup 6 0x563c9a546658162258436d439b87321a5a058c39b09da249c4a286e1003a01044c1895b0cca264c44392bf133226043ae80b08ccb00744c784ed124e25143328981238a2fa44cc4665803a260c4a2956f11d64214172839909da0e6c4ad86d900d200ec01f806d07860dcc10a86648737251435e86e1003a24e44c1839b0436475c34c493d803a00fc020870523f21974b598992927313b449389450d7a1b8401f804119060b044b0899d13ae574c47989bb114e1b44b06863c924f1cdc3a1874100ae27c2423c01d00d200ec01f806d0db208ac332c2df04f113b649c83c1124e211c276866512ce32ea423c4ed127a251435e86e113a61d744d4928111fa0e3c42389ee92cf24f44a286bd16ee170c475912b206e26a498990f3145a1d9450285e12ef6278a49ec7390e8627da276c665128a471427689c9133e211c47e931321e644943b289cd138e1784bbd89c2908f519c4a244ed89da23f43ed8b77124d13b649c89450f824c4c87991250e1e1d9442389ed1406170c35e801d00d2005406084ed0dea0d2427a9360908f178449e88470c3630b44904939908e251435e801d130a263c3a18b770b8623ac81b83c3225626a498990f3132a26643b2861b132217846168988908f007449c8985131e260c5bb88eb206e211c4c091d705ca0e644a2801d131e2ddc4759085206e170c3a186bd284244ac4d487e112b626544cc8991110e264c1118bcd2e12262249cc9450d7a24e44b1c3950d2d24e649c91e9078225144db8b7711d640dc47988a70e861af489590f315221d944dc82c72ada44fc32e9301136925864a286bd0dc200748e2808b071e1a5c4db89bf0e86475c3ae92808d2f0f1c34b4939928a1af44d983c70d2e57441c789ee908f00744a291c523ae26a44cc4665928a1b8442386bd007e010448088fd114e1f6c82989c509fe486c2c387030e6e1992423c9450d7a1b8400e97b5117e26144c789910b8613fc5bb88f311ea21fc45385a50e06197400e85d9255a456c4c4930113291b1635e803d007e1c0c7408f6b118a0c243ed865a8d3b0074487469784422d2233ad14b0ca720dc9a545719446273c3a780568853315433a4301a10a40dc5a842e19202229cb98418f92f60ab44b6401d8602471400e4057807e01043688640803b269c48682e1031e15c44a285bb0d2e0d5c02b842900da01ac034806f003a192c4b3890111fa46c445387db0d39015e21486e100da01ac034806f003a089c01d803f0dae194c02b8279071e0af4362917d0f951b161de891a8d2f10a4036806b00d201bc00e8697118640dc32546978d7610a437083010ede01b4035806900de00741138927007600fc34b896313565cc442382bd143609e436c89d5235e13e445189e5206e25cc8ad8765145e5dec504469d8d76089c4938429007600fc4b189ab1272325234bc227060210a401d803f0dae09e48f782bd0cba26aa170c18f0b7615c495182e111d640dc493842900d601a4036806f003a456c34b8a2b276a19745e69723139d1a5e214806d00d601a4037801d0c970f0c98942e18ae2269c0c785bb254623ac81b842900d601a4036806f05c225d400e915b262625c41de897912bd063e2b889a7031e1a74362869712ea197c32546978ae2063c4d3803b0082270434b89609383063c2b88927008226be20585c32009258634e86c5139e197c4f3469d8d8a1b0c4938747085201ac034806d00de2f3434e839f0f5223cc47588a7206e25844d786d9003a4ed48ad89cc92c300ec02089608d8b1b0c49387470c4210a401d80410cba2f3434e839f0f5223cc47588a7206e1b144b0c961098e13d4b9889748d8b1974214806b00d201b403782270d0a26bc36c89cf0dc2007436249af844e10a401d803f008209e415e89ab0a6a273a4d5c6e10e091a7601d804112ba267c34bc6d90a6b11f4262418f934e0c0434b85350ae2249c214806b00d201b4037818f14661b8400e93b50cba1a7448094188d3b1aec01d80412362229c8d787032c6227520c7c3010a6e1a7432e8535134e249c2b88747060210a4035806900da01bc17089750d7600744bc89ab12be25ac1de958b2626063c4b049ab924e10a4035806900da01bc00e897912be0ef41c882e526261f844808969114e44e4bb789648d3b4ed429ac9a70ae21884180806d00de1a1429a89710a6e28ba29ac9a7060214d434bc95d135e14de36b97a08a6b26ac29a8391123514d64d584290ec6249c2b88747007a276451989c10d76197c1de82e50d2e1a7443386250a6e14d473d49d988521b9c4d38571124e01ac034803b007e0104036806f003a456c48091b1114e251435d865f235e1c0c38284f5057a131c4ed8960935708c421486e70ec615c4493806b00d200ec020806d00de00741e6915b120246c445988a7135628cc35d865f22161c1438191af03ae0af427a89d527b60aca4d5c42900da01ac034806f003a456c48088b3079a4c7c11883710ec6269c2b8865313b20b84b17910a934f1b6c2b88977837625dc4a2497984620f349ef4977847601a401f806d05960b847ab46db80d601a4036806f123115c64938301085200fc0208571134e0ab43a7863f110e26bc4d5865d12ba1d0c37094648ae315c449b89270e960c04214806b00d200fc020806d00de0ab43a7863f0c8219dc44386b912e2) (ReplayFast.packedGroup 6 0x4afca8089bb081223ca018c2c70772006c1ca822100320014497803123c61ea438987432eba214445389f513e21b9416d40178476005400c80170fd900c600c88eb11ee421442f837307d60b8c1ab81de802b00c44ab8775079e1f5c00a801d00d2030402b8019000a00f401f907d074a46f4035806d00de52ac49083bf1c0d015e00c8005007a00fc83e83a5003a321c02b89748037005c4a84019802e00740348015007e01b436d80fd018a1f0c16f80190cba006c4cd8a3313ca27541ec8687058e28a44bd81bb017237ea00dc0190cba1f0c0c7803f0082006c1cd89cb0c7e18f439086a30f9d0e6e3e1801b139e00744c282c7003201a403682df0745006e00c865d003a01a403682df007e01041ec8687003625d44ad896d058e2e7a00dc0190cba0f6400e806900da0b7c01f80410036151c4c9401b803219741ec86db00360b0410b80fd22aa23ccae988332d9a277a00dc687003219741ec801d00d201b416f86db002e00fc5118c87076a3d4a00cc01d00d201b416f87c30db601ac00d8019139e1a1c4ba91cb190e15c41b786a08033006c00c801d00d201b416f87c30db6005c035806f058e00ec4ea868712f6472c51484af0cee0dbc1cd8a348d0f0074034806d05be005c423868680775f6c8aa4019807600641db801d00d201b416f801501fa031436d8017007a00fc1638e0d1cc63d5418391d3238d00ee00c83b7003a01a403682df0f861b6c00b803b007e28cc4e783d914461b0c8e58975108e1b6413c89bd16c60b942dd87d8803700743e180fd0db6005c4cd8997131226143a286e328ca256c42383b1110d00660c7801500d2007407e80c50db6005c00d806f22da10fc00c899b132e26243a286e31c721b14266901080331fbc00c806d003a063c8b681e911d201a416f801501fa03143e882c71c1a3e441458f6c8fa30074034806d05be1f0c0c786db007600fc4e78a2315fa472c3b489750fa21b648dd47ef803201b400e818f22da07a4474801500d203f406289070fde38e2483c6db002e00744cd89951962264a474c03f008218fcaec863c8fdf3fdc1458f7e8fb31d141cc94128f870074034803b008201b43ec87c305be23a23e1c0fd0f86278400e82c713111f6607e87c313c200744c482c700d2007403682df01fa01a4037848b0a363e923e1c01d0f86265c27c806900de03f4245851b031e006c948843f0fb2311c80c47d9803a005403480fd018a38b23e1c94500d201bc07e848b0a3613e400e806900da0b7c1638fa48e930b04af1469d8e8a4d2a07ec0fd031d0e8e01f8041173d069635e8b7881fb25141d180170d3a28cc00e899b00d201b416f86f90db601ac01e803b002a00fc02080c1077e06948d3947506de28d44ea83590d7e3e147a88e5d1f06367c7028309092605cc07e41a5802e0074034806d05be01ac0d28a1a8d3b469c36d801d00d201b416f806b06de1a74350c39b15f91a76036806b06de1b6c00e806905be1a741cd89988d3b1b6c8aa88eb210a540cb5786f90db60d6489889be834b06943ec4687876259a2156d421037642148734017803a01a403682df003a0ab46438017007600fc332cf8b1b4e092c7ab42ad802e00ec01f82751219005e00b82ad074e246a02bc01d190e0b1c4ad401793d60ab41d3818f002e00540b093b900ad0ab60c786650d3a1dd43a482ad13d6465c02b42ad80de0ab4036868700d60dbc3d287c3137e267454883590d411d563db86d7075908f635d823c8e93063c3799145031e1dd433282ad003601bc8cb843d24e11a863308fc28d3b01b4035866506de063c00e80190eea44c417983cf0de6511a332c665031e0f3c96c818e8ccb063c3b490fb232e246c02bc7a300ae0ab400e890f126e24cc49086a1123913b63a492e6880f0014a14418f8062255a02bc031225e255a018c057055a24dc34e8945058e0074034806d05be00fc02087ef04420f0437780312cd20e3c3e388c30d76101a018c69d0fde251416384ed003a01a403682df006200fc02091c50cca063c4ae86bb173e1d523f7c4ed238a0074034806d05be015c01f87ef2222246a3f7c90d0ccb015c156891512ee24da2a3cc87173d13b64a2869d129658244ff8056880f2e7cb1e43a3858e1a721cdc3591f0d0b6e01f80412e1a18fc35c960c843b12547cb411385ca3f12058c74d0f71015e4a88031803a251437084ed124e02c4423839b131e015c4c0801d12b6418447988a7105646c41d1890700d201b416d86bd007a00ec018803f05965194ac6893d0cba087410c83d9132606ec8288d9b1ca6101ca9d81130fdd015e423801d12b600148e280571332264c3349464873702c4179894509da249c1cd808b03be0e3c1ab865b11ee0f0416391d087b300fc02096b287370e6c4a286652ba61af437082c109da249c2a385bb269623cc453870909ea0f64035806900760104036806f08fa171426086d1117e2842332c9450dc20e6c16084ed124e151c1ec85c5117e26922a3c03b008253dc26343d98d7a00ec020890111fa229c3ed8709269613d42dd84c68737251427680b1108e25741cd946711f90e6e4a284ed0162211c3e0839b12d25ecc881854707b225921cdc4ed0162211caed88bf12d502c64a286bd016219941cd891a910f1b6435e803b007e010413a966f057a131426085bb09ea))) (q (ReplayFast.packedGroup 6 0x492a5bac0b9110119ae335901896af2dd427c8b56989313fc27b8ab897ab2b8c55084f915652f263a38626908b1dac34244ed89da2114828424b8496188c5234bc580822f545f9404180822f2427d8bc4988f3bb477e8c2d8e023c225fcc76d17f1302e2f785ed20292fe6ba5879297df175c2e98c48940317645004be98552446c35b4bd18bb24c4a5d4d3fb27864df479b8b6e973f0bbc0e84b8f8a4e2e425c6c00506ca1e525bcced506723f021bbc221078e0dda1b9c2e507220dca476c487103d1eb62fe88ed0f592dce3a6921096df0bac1b2832c96db1cf463748678e76219c44b86270f0606dc1ab832896c74584b3d93fe891b1b8410d82cb077a0e4ca7f8825270e230c2464b5d8e960b943f04b518dee08c41e681e7263e259c8ac809305752d2603c92c2968f0834109832c96831afc27f976c8d9b1b348774b31817a0b5415a46538ca65ed258cc3bd21e241749914b0b8ef61de48b7478b87fe106a12ec20f041609d2047c0ed04ba023c3c5497f8baa25fa483c399120d28d62938628946743dc0d64a2fabda2402516d537025d067ea9d8493033d28ae58580b91631211e118931f079a02944234a298c321d3c39a4a25a63e2db2511c6d32415286e1758328942308241944a0f8ed619dc505c74f0f29282657b8abb15b244e453347dd8dce1f72412c21b0dc20b2c4129620940b18dc3e84a0384420e5437282c70d7a59dc42888f32eba27fe389865a93f704441ab832a93ef0804b6448df87de46e446f49f58ef21bd4b6c912308764c040f282070c52267c242929909e611b4073807d215a4f0476e86d10d1518a69809123040e079421d87790dea5b6431485692c9a04b40a6899113aa13ca4f9c6bd0f5a27c647988eb11ee20cc842885f12b927be0198037007200d472b8d8d097239524f6c7690f2d27ae0198037059609324f3c08d02c12796232851a93c70e541de90f111fa416c3ed87ab0e2641a24f0c4f912ed277e2ba92ee93b71dbc1b282eb039a0d449e1832c93b3123c884910293af1db49e4487ba59221ec8fa4205873e0e545c64015802a08124eac0151cb5205e00a881693a700545b7481f802a207a4e7c01518b5273600a961a8c5300543144413802a104a4e5c0152225272600a8b72938f005469f49c5802a35fa4e1c0152c2d270600a909a937f00548a049bd802a445a4ddc015231526e600a959a936f0054acc49b5802a45ea4d9c0152a2d269e00a94788137005404d49a5802a4d7a4cfc0152405267600a90a89337005474c4999802a468a4cbc0152349265600a919291a300544684993802a45ca17dc01505f5264600a912c931f005488a447f802a11fa4c4c0152059261600a90ba93070054858402f802a00ba03ec01500f9112609c9238843b112410e8fa309263e6210ec497043911266d28da309223682021c4490085260613d822d04560582123cdab048e3d6a4bec37d076121d643a865a83d31bec37981e892f747dc0c181711d4925de364936092eb1db4bcf42e9806e0ba23ecc2e50fb1128e3cf84a2835b1aec0d641ed8e7607b24b9c61f17f111de3768476902716fc40949718e72495a493c73b124d005e099801692db03eca69496b81ce55520dfc449037d015e242805692d30e846594967879a25f24b2c6e116b925860028ecc92bf00149554329800a0ca2195c00506551d660028758804b011c01243158e461c94390831482a305440a9879a92bb0f14b6a495b800a45aa4abc00528290ba617282e892a31d7c870494b8ef2584a4a2c00521990c2e172830a927b001498149398d4e2d02454c73f115124de36091cc92671cecaf5492f8eba579a493c75d2bd1248601c951890830014420491d8d7e5a8a051c01508de08448c9401781f20452001c493000e1fcc0518003001a005a48dc91b1e5a3d340c48df89237246c7fa81711c6d246e0ba81731c41245679383df1f65243e83696a0921b0b9493a49078fb6416c17293f90d2a0dca474c3a913590c763b2831c91af0d541a6810b2c2122d69779333074e548c91d4887874e4152423c01502be1ab4241970690430054b9d915690171d343df47ff82ca37523f7c17103063a6a3f6c53f01f204cc40547eb80a6013c29390968fa3143491584eb2b623dea3e1d053106e5ed236dc3410e690cb6002832c8d8b437c46646a188a614e400342498492476a343c0152a6501fe019807e8c7b2bc45838aff2c1229a22b8c39f074228e22a3c03301b21faa257c033019a1f8a207d5b5015e09ac0474409820e22d21ecc07500e61a221d1c0150e561e4cac4821325350e6e1a592f1069d0b8e2ec8197269a4c4a16dc7390e8a2ea2160c0350066362a119c153081d07d61b2800505e648ec19683a51e6d077e00a973b2d35063e35d87610afe50ca07ec7610afe5132062c6e3114e21fc27c9284813b024c3ce408b960e1704574406f8d82085c160824e80db01b479683dd1e3d01b61f4979880d71b6411680a904f101a6aed939080af08cc05f809c808313fc27c8bd0807f0df40838354807b005403e917b04221e52018c01501e6026c8bd8794803b10f4ab184410c9a13ba00dc34f11ae0d4200cc1f5099e0a1c05d87ff1042556200bc039092611449324015803a243c4a280310032022c1c791c5003600144978017002a01044af89bd137e) (q (ReplayFast.packedGroup 6 0x58c68287ff0e023b5a6f7c20b24fd37366e68ee51d4a05e47964db79b4e36dc3808dae9b9b373477a816d1d2537360b3926c983f447c0634c19983239920eecd6f00f607722d4cb490b51306674087011ced0c6e002831b0f29301680b8fab0e02409210ec517058e08746028c19183e109c7cf4d379bde34dc0b281631b99124629f8491153937ee7d58e650a7e3e726f8c2672c85379e6d28c4702ca38b20cfcc4702ca383a0b5c909033e37940b58e929bbf11ac2904dd58df64ba26e8c2c72b01373e0cb956a9b8f01244048da71f3a3e1c77681f119c5067e0b2819e9b77039401e4d8f86ca363a686c3b507665b3c4af82ed0c3636ea605ccfd1f491ffe6058eec824b343409287ff1d3d36ee8068b470d0936ce98483b09b4b42bc78d4da3839a2dba6d0c65f1491367e77c816f1d11366e0e38a149b2757ccb384d8f96de0bac88e40f599060aac07a4d8da3f616e26c5d3b510a9360e1da9622897b1a9435884bc898b1a9435884c4973f2e7c1954d7f8ae2293c1ce8a80973f2e7c1934d7d86fa0eca6bdc2eb065535c67518f4b02f63b8a6a0c6f9164235025cbc047172d285688f8a149ad3119cad0407b80f635a26b7c07500e2169a6b6c46f0d1235a603b85a69a1b04947464d019a7a34046864d65ab5a490c2d34d6188ce0ffcaae41e9836207a2686cd0d02de058c7754cd38a7e334a6afcf210981357613490d29ab305346ac4c4b8d461abc355831704f1096e39a825b00d626e24cec3b1133a42f213ec6a50d6609f260ecc071896301c27c8c1c9ab304bc3ba93e49aa7101ca584d518d4e4b1a612c6a31c2d1fee3348663184904de3fd81369a972f5462484fb1535215642a949884df1184221425b84b609ba6a4c6d909852c2616582c7161109c6138955a97771a9cb6b4bb9977619a45dc4c0d981a2b9246fc2c711bd351e3f9955e840b08141ca96aa996f1af4a318d44995f32dcb278cae999704ec6654d458e8a196a6a1c04b009201147004d2584c20b62404c035007200cc6c744afaa8e20242574cfb82da05ac70e4b97809633ea09bcd251c7a04dc7254b25964a13ec5cb4c9581ca325416980c1018e009c04b8d4188825f4269fc99109d1001e24b80069a7b34f40b181691da534f6748816f1e0934ce0bd8e9a9a031c04680448189d611842404d199a3237c2680cd011a6534de6ef816b1d0d34d674781731b891fbe6e887ef1d75120637c84ef09d612042204d339df605bc7454c7f81b631fa068c0d118fd343674181691d551fee09d8d0c81a3037c0684007800e1fec01c87e70fe6125ca8f800d24c91fee3f993d0895f187c39a4203895e1fec05d405180a2080c03e4d319c32371a697cf1b1c1e05ac7564c0b9e36058c756497b92f63884796816b1d7d19ae605866a9a571aa4117822725b534a606c80dd1b311c363868ae49a4b04f409d81331d2934866a28734992b013464a4d1f9c4a386c71c824b1bfd346e68d901b089e402a68dc45908964042688cd111be12d5e4858b56971b1dbc5c64d199d36061479f4d118fde3ca2687ce2d02d63b2a686c141026a38fa63fd36b1bce382a386c66318fd17de2fb97251f4d17de2fb85f31f451c2e104820f06591a36386868d0e15342e35e873922a534260bd8fac9a0f478c3a0937099ff0af467f92009a0b3bf47a08d0182c63b2a67fc3e7267933f67dd83e91e8133ce09d8cf296af36ec723816b1c752d36a408b57169903460688df099f701146e7412781f2049a224c047089133de76b816b1c7133d60b9816b1c8533ce09f81331d3933be09a81431c8102b602580ac9993039c6644ced8da633ae3a7907899d311842b0814d0b51339e0ab953c99cb1244a7d4ce388a2466a670c6a50d62130266fcf7103de3e1a66ec1ff2dd5303657e84ff09f6303224dc09f0935336e9a88a6d072628e266cc79506a2411c0d886408db7157436d490b9212242c0cfc16302d2375a007c19714ed00268d0853d0012003c0cf40a1af82028266ac53f092e2a72669cec11c4606147fd4cd1a25e0682332c66519a236cc2488dac99a3124c24a90048ccb3ff46d78497202d091e61884cf099638a2001c451000509163328245048d333619683ac8dd31ba48534cc988ca1482661d2150b8e55fa472c66311c92c3e1658b0e945b165430844998d7e229c43b8499246e1c0a4eac0050c361de49d24861875243fa343c15501e21a1a3f8c2270c321b4c35b4317800a0c5a23fc04d13a910ae1fb886110ca45c421540018922114406c8507110a220c43287f10002547a1aac02301810aee01a94be853f12e49c8425583620a7c02884690c663cdc12a847f21810ace9f29468822f154407c81168297055c2d1403fa0aa4c7c179823107a61dd437d834d06aa0acc15d803f02960394516923097331e7c5cc431d85ca0e443a2831c91bf0ee41c888de9977121c24489c88aaf45e41f681350286155a485c165121508e60148023047120a60dd91f910524c9a659c5772f6a174428e45438b76150a658c5c7245d328e2de9016824b049474f816302d6378264bcdf11e1a0a1c78948f984421afc47c4c9581ca01f2643c5d9060222642fd4c8380a2081c03e4c6f8aba0d425fcc76b0f2d2c6e1528b1b083d0e5e5fc9198855b0e5c1564c5b8a22143c03e4bf98eda15ac5fc87930876) (ReplayFast.packedGroup 6 0x4f8c3ce4921969a11ac01087d50eaa0774948826f2716146c697848b1ada12c42538cd919a6246c0fe80db124231341be8a2a989b3c746694b4d8faa1d544de49e7aa2226f210ec4b504391e763ce80ae924304945ab890b121234dc09d8d9f0a7e24823ead1a700421da49c592270d564b643aa87d518622d3472b878d2756279c1c185ad27d530c625a81b2969b469c010938b0eaa05aa515c08d2aee05823eac0211cba489c35685b10a5e2dc44f347559ac6008222ad29118fe513a123c247189a30c201ec7692452167401e80510e4e0d42136c3b3076209b419642b9848e58e406e80d31bf1099606980df1c1d077615c80ed0c1d00860108a2b03ba05343ba87cf232e169c233845483bb00840ee875500424a446b682650b4235bc30087d5161a48c468247d58042168430083e9a52235b472b4265804228ac9488d6d0eaa2d3430785150a1a09941f492132236030c3ea92210552560c01386d519c633fa1f4cd2f1bd20fa46694ce387660ec436c87e92cc5336667b8df699a73a947a681851bf132567078fad03123e4a63fc48105420b64ad692431929307e2358c2a945700840ee8a2a98373804910919496e72fa48564b619a7a35c2515cb0d145516a623585a894570084515846b1ade146a515cb0d145600846b78c1e969b00842d04a2b8eaa0084948848104de28ac0a695092b764edc19c8809068a350c6b68da5183204ec6718de694574a440108d6d0eaa395a4dec60f0b411d5601085a382ae35bc0ce43ff81ae03647d2421d88d618042d440e581ce146a032c75507610086010923b0ed2489c3558021234e019422a836516de0c5c1ff80e484130534a984065804248a40328d2516dd081635e86bf1555019601092270d5e1a8c3b4929116e201942ce8205225e0eca102c00504f20c640e481cd0d0a1e52032c021244e1aac3518065040a5e842d68406840b019484691f319122dc401092270d5e1a8c94883b30b9a087413c846f248901966448c1b0042001491386ab0ed24a4472e85cd18f626f46ac83651b1e366c19640218042469c913806508aa119c357922924860b642d1820528fe082416f85150b8a3dea509c6bd2b1e196a072d48b272e282a010d2270d5e1a8c102827b00ca2dcc96c91a708aa119c07286ab1456284c28a8d8319b648043c8878f0666266c1b38d610042073a515c065244e3dec2e292270d5e1a8c102827b00ca2dcc8d3845508ce03942d181590336394a102d1a7244e019422a9229040a28ac9098f7a945748a48d380c70b8a423222ac6ad0d4631fc26086011425081622a91a7244e0194072820502d5284e8468f2088ab1da40a6812f0056042c0848e54840b4b641be97890761039635686a301ca42346738d5e81cb180c3038f7a80cb0394032845524525424ad692430b464b6408091a70366489c50986ab14562dc42d6912f2aae37a470c8deb1b7a34641828205150128ae897897c88ab019491491a708aa284e0ab962888ab56b49218c2b0c1e168a0d9c6010a2d01960d980e52a12469c9148065225e490428b8b4d1a1d0196509806503664b6407292270d561abc351879112fa09ec2d693eb07061152509d2270d465e8403287910366039435792d912fa09ec6c1845599b64802227c455089e3fe210ed5092522469c13792290ed2423428b8a1324a63694602819b1c8e087473b8cd316c1019607292270d561a8c96c876900ca1d34bd085ad1c1501960d992d901ca489c355897d1456173430085ad2aae0192515d2270d5e1a8c96c80e512fa09ec0d99509234e1da4515859d0c1e146c0738d8319b6384a515c5171426347a0d9ca2b08de052c301876901ca489c355878d2756334496c95090d464a443c6879102ae06744be89812be6411cb3896190c8206cc66c4a2ba34e546c6db80e52af233440ab92d9244e1abc3519229034206744be860300e609ec6c98ceb03aa28aa072d2270d5a039439285b89b8f05a40b28e349b6704ec0a08e669b5338b40bf901899c7371c1f482cd19c636a2072d2270d5a1abc8d392d91d02167c72e86030c0203942dc852f0e6604bc1c58db31c0205aa6d9d2270d461abc13d8cdb24021e4468240e59d02397430192270d5648a43b48db3007a03946ac816a9d073a4c0b78f069b6736cc9148e81061e397430192270d56356416387fe807b167c2ce803c9d03469c84692270d5648a472e85cd19a23564063816a9cc747249ad4e5da44e1ab42da4e139c263c9a72dcd991e9212547a04e579b4a33dc69787011a1d01966d2920107ce019272aca292915386670c8de8875f0dfc1d74d1f9a3e199454e881315412d365a682c71a5d394ebaa9200875f0c441d74e4b9a96343a723cb4d0bea0872687cd0f1e81347e6a59016945719941228a2b1a3d390e3808ffc9c830cf41d888952c0511ee26386d524c2130c23d841a9c77599c51d83a1152d389683a84c72e0a14b423392ba87bf3c6c1ef8f8699c73ee46718eee9b8f371c7b7499d933a0ed2711c6d904f5387676b8ead0e023b2a70bc7011fed31fe35196f681a331fc068426384c65b02706c74d260d284e233841f0b461d3c5094e0b86661e52032cda51f0e0f947c5403d807a019416f4e078e9a1eea702caab09f22af2700c2a1232933fe67f92011e360f947c34dff81d600f2682cda5188e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x402c06881fd07ed0b060538563008633a40a6974d27b619548a284552a3a47cc6d2835d0bb217bc16b901a814f010c22a8e1d2a3a47cc0b78da4808706842cd876d0b320ebc60d855d0ac21024216831b1b4a46fc24584ad00863cbc6cc8f4f1e9a3ce47998df909a210ac6a340439b4a11fc0f587ed09923cbc1608d991ca23d3c78d8f391e66035c21580430fe604f478f80a7041632fa216c5cd0e9a4e6c8f743f780961f9402f886310de0fda021c04b008510261d78c1b0eda10244ba91ef0b9910262cc83af081246fc60d85610eda0c6c2a5848b096612b45b98b971012113c7d6817302ea383c2168f929013409c0b981751c7210b47fb444f889e07f406d804b10124eec3f187e50fe621a443183f71b5a0b2ca724b73a01e05cc0ba8e291fd610b63f680e709c62dca1fbc3f722e210b25cbc55d1b661e3c9cd4409983615841d7876d0a962e5c4ba91ef0b9a122c22a8c2127c6102448d4c219b6e308c6148fa518423e7a614c70119f9308e80d9011184317bca924c1b875e1db41048c1b1842369260dc2090eda0ebc60d8c21984230141c0c4b30fda138c04984dd12d60e042b9872518f930863b685170b9a149c3a687b50ae64eac97084df1f11306e70e816f08a90c6e18d9342981748c4602c21d19a52e7e55f85d91565087610e97ba896305bc70e43af875e12c40a68b9f258a56f46028da508aa17a41ae475588f6131a258c4b1173e06841d78153273a56f468244b1973e0ebc61084b10ea9300e9d3880190022034093475583421d54ade81591816419c6a54755834230146d28dcf23d912c66108b9f03420ebc930951d2e325a143aa8c0509624e446824bef803e25f25cfc3af20ce3d825cbcda5188e05a422a42d58ee61b6a15cc2b905aa1c0469942e387860b8a5abc7392779000e06c800290eb1b8443a48d78e66235a5a6c6c31a0d2c5e2ec8bee891b1afc24641bd878206f208cc1330231049e099812694571e44a9349ef827633ba4ebc59513ad205e39582328cff1db47854201985e205a0e5c67f039507a610081e8921b1d1448649e78dca59da4e1c53b2ec500c6235803083b3084c0ec49bd879a270a4adc75f12b501fe06a807e92131b7c62b45b798a613e461145359f263bb40c08fac898b2a2454685bf152d0ebe83385350f22131480689090f1e1db4293969b12ea06841d7938b1cad0ebe3c883af06221e3c80685b725c201924c5ce171fd90ebe23e8e251a920eba4bac33512e9242629a878f0eda2424bd086a72d36589418880648a6b1db429a952322ae08ca40fd06f1f5914d63b685351ac60414af98c212c2a52e4a9682732f42149c2d8881f12fa246a490c16902e6378229ad0670a6a13140d08d4b181516de2db8d691a3d14d6262876d0b32149cb8286d50db23432262c59913162484262800507620ed4115874f0b32419c28f85170db209e4a7a8534898b1664262898ba0ce3c42262d0670a2e1314490876d0b32147c030898b2d3611f4b12498b87660194293847d2aea312c12d4921974e419c28b44a1877e1282485c3bb2f4924263918b16898b523c26246378e9e19fc3ca4529a91618dc29485728ff74a4ca9f8572896b1c84ba443df9cfe12d47e0406d80da0f7c7c947ed81ce3c823eac6b10d5613ba3cec79523de00141d84755a012390c7ce46279ce239d473f8e450aa606fa25dd6a523f616d225ac3071ed1115680c898b1f59062e22a8bbb031511ee930846708f65c62258cc1919aa36da255d67b0c4d00f63fd803c890343cc87b89aa88ab2eec13c86af09d1103e30e861b0d621aacbe643e9aa5a300ca8342d59e963c643808f3e85733b6477187011dbd0aa616a82d300f90a5e25e82328397072c511426fa7ee1c22135cda1148d098e5cf81d4841308247728ea502f63d32104ce8302c605a476a4021961a00820eecd99092e3cca0cfd155249e40fa01ed1c118510086010819f2a46051c01e8c1b02d500f601e802102a656cc9488d6d033e548c0a38d04833f00f40108d6f02a6067209bc665024b091c54d40e588d6039201ed22700421aac3b4823280432c3488f819f1aca4a440108125007a1d540cf8d6d2a12447c69c8c31026d067e010803d0eaa542488f8d390ed2489c3558209000a1d345b88e40826f36946238de7033e1c046e34125807a5424075c14d025e038608585b2816b36a477e403d80420384092803d097612ac14b9291096a533c240826f091616ec07587552b3a0b7c4f781eb0422083c09b8c890bc62e5c6878d1b057102be23791aa807b0084070803d01d602d4057826b04b20244ac18d64807b0384010803d244e1a8c010812501c237c405885cc824b1d540ee82a913ce077494882a91ada122c01080e10eaa09bc60d83e90962049466c80eb252242841318854824b04945ab890b121234dc6cf87ed1a690fa63aa81dd13790aa60ee802101c203ac3aa82a9232e1be41f48729081e183a1f4c5a908a90a5e91082972b050aa660f89bc843b05cc0b78dd883bb00840708755234e0774ad2938b245203ac16f820f1a62334a0eed1a7271605aa01ec59f245203ac16f820f007903863aa80210faa077410e929107d24e2cad880e1299e465ca2782a90e524f649c88d6d1a0907763ea8b4d1242544449091970e521be45a6846b00421f543aa81dd2522) (ReplayFast.packedGroup 6 0x15dcbc24519abc229ca204c7bd0dae415416c8381203e3d141f3840889ef0b941c888d2896b16f42c1897e88ff0bec3de86d70f76001466d838088c30e741f742fb873611fc17d815f02ba2b9c25a8f2711224b8c56886e10d7a1d941e18461250112d6b8e9331000a0bb494f854915d22b8c4e983b715be1cac499945b15c912ce3a1865a88ff0e6c23f8be31e4e224497186bd0dc22a34568831d0bbe29dca1692ef15c911fe5fa91ed176a3c9a23dc6bd0dc21c72216c28519510e061c08fdc878b0f14653439b873610b2230c74315850db6365871c853f0db414f444f8e4a1cac3c9443980f2146221ac229005d10b67a4901f0bda408a1e2cc8b1e8a17c47a0439b87360f12215c1c30355105e2138fd088133c6c2f98fa8878b3d342f99020873717942f48f4487033f6c2f98f2681670e545464091aa0e02ccada809109dd0b066248aa6851330d427b8c6284d31d741de82e52d9640fa133c0e70a3d014601e8ae300a206848ef405180a200f4571425790a655f20f2c04d00a613aa057c1e5005d029e0cb83c31e5501ae71981651e010146028806b0e9a3efa035c05106e200f41c7857504cd0146028876d0b3201ac907874d014d01ae02883b10a4e101a028c0510e9a00f42ba82891601014603582bd007a0e3c0288c7717ba0f0c12b4051871e00f403582bd00a215d40574051998e2fec0288257832e0c0489e40af8b7e095c9bd80af060223aa035c06b162209a2035c76d04d201ac3a6920f0b32029e293885b2522029cb32862a80d709a43b68527185e01ac16088ed07610c5e1e993fa8583149caa1406b88fa149c2dc83b10766001418b806b05810dae0cb83c30bb20daa1bdc5d923650dae2df85fb0b4a4c32150c3b92eb90a7e1b5807c84d309a43a68fbf04d21d3412b803d0aea2b8c144c01f032e0e3c03285bb190e2a4a134c03d071e15d4204837104cf285c5648ae3032e2bfc2df92a684af00f458040af97e6065c05741f3877a0f045a140af97ba2fcc9bd88f50b4a17642fd405187922fea020cbfd078a2e2201ec041007a0a7a021cd7922b900f6028804100ce10140218fef007a3ed44578ce0807b186430d8d75015e00f48ae40af9aea019c20287290c32186c39185990b360a8c8f387d51a9e3072028c04300823fbc0f98067080a353c14f81f30c32186c39182890542014c69d8a2080830104907804120ce010413480430f6a0e04215841704ae5a4a020c26900a2010ca398041015e10ac133875506f502be1348041008651cc02880af1be20dee23d839a815f2e9c134404180860dec20b922306f609a4021842b075649349a1826107521ed43d98051057a10b405790ed2e3201047fe8e771f763d9480d86232299010660682850082287c60e40af88de56f405795b9029a1ddc3fd8640882f490cad685aa86f7010c134876d06f6166c2cc87b3054651cc2938e0b12350dee3b6859904d21ed43d98043085a5a6c1c092232522512c42d8d2523ce0dec3209665082d0e063b682690f665a6c3f580430b3616641519473003e246c1bd8381075910b613487b3242d0a8e0268dba84d309a4151804328e6014482495a52b461bf421a84e91aba156c216443588f235a42e6839b8cca026c5504269854610e4021805109d611842b0855b0abe10ec21a842d04d2099c1308bb108f22c8c26092430a525d3443e955d03961e441cd443985462fbc82443f7886a00ba01ec70d09fe00f2151c52725ca0a8ca25840712f90a8e9728043246651cc02882a307ee158472542a380864b9491994730546246a216c043076a0ecc215876d12bd0a8e1be83d51afa0a8c85b442b8d0654748b185aa850b0a142db84fb1821102600f83b087ef1734123809b15650ebe0b38ff4813732ac04d8f410bd2406204dc5e70bea3d32028c04308d627e404d8051264211e41d7804d09c2138c25a82a10b56357434143afa80625ea150c76d0b3600c204dcb2d008611ac4fc8051180a0a84271950b2b2901461d7804308d6053402780f300a2026c4da85ab0ac646d43ce43af8ac2010c235932113f211e41d7920f17960f521d7c2a121110e0615483d485ab05fc6f6428988d61ca4391859b002a1e52021c0430512403430c861b165a3624a6e8d1c853f186430d885522b90a26021846f25a641dc880428589fe16da12dcf75050a0a24701404383420e0416a8043075e096c237951d2b7a5a149c8829f2156428403b814d0da2190412f86890e421c94a1d93d884b70ebc1c082d5008611bcade8077029a1a243bb825b0b9a1ecc3da8527058215cc326809884b70ebc02182d508de56f403b8689029a018cb42951d29961724368877721ae149c23e8a350c9a10e4ae484c1133a3434317825a8703010c16a95bd029a082218dc0e71bbd0b56021878d0f221db416a82c10126301436d806c85ab010c3c6876d0412013c2ae969b0b7212244e242c1a75605841bf969a81a311fc60240a785aa1f4a021c3af014e11ac021951d0b5605340ac80771ec2554ca658c0508d6148425684b308f241241c092530e5a13749f092b71a563332053c0432a3a47cc1d7804301a2029c22a85631b4a05d42e6835d0f6617bc36d8fec81a3029c9e18c1905824efc6d2813b006a010c0a6974d19d2122c2a585ab088e0d746d284550bde4f8c7d2901b1ffa)) (q (ReplayFast.packedGroup 6 0x1ca4358872f0b9a0a8c2ce86011bfe16e461794d719b6045a1f3c0151a3a1c8c394872f0e62355c1f38d208547019c30c891e802b005483f419995922bb42058aa680a316540284015802a3ed4a46801580121ca430d861d0e4605643c884af05461804235801500a25f2c0cc8031128224d40cb8d148333543c3c881990d661a9413c8067080a186436d42a3895e00243c8819900ce101435886190d4a186c30f861d0546014449597cb081e2bac5768d3b201a58d481e95a52b4e13046038d74881f019c8e18d2c854700243c886ab0332056403384050e52186430d861d0e4616542ce87cf2f96103c2788d87181e403415182471a9e2ad2495c7910332019c20286191a9e2b7a257c6b10e5e16e2004c0091439082e5788395151d0026a7180088333019c20287290e5e1864391820b063212ba004c92b29520024033840503322b0a004c7290e461e5c004892b8e52186430d87230f264634925491f927624ac205891e80131ca439180090f2d045e13e8067080a1ac435284c10c32333c6918aa314de06ec51e40099852178c00491fd0c32186c61f91eb022e492a61fc77d0bc6019c6898d808013019c6c084530efa019c6c08d7519e2002466b4117a196111c3be8067080a36040cc8d6719e2045c6814a258f961bbc3e4876522b62892618d17d0f9130be358861f0c3a057c4db4c29a5de525a611d2ef07613086a628796983b055483b819c8db7353c8728a468bef00a408e41718db6337a0b3c5f702e2059c6f24c1ba96201b260ccc2504ea354487481d285cf2bf463482e69827186c2419334982300f40104bc58ef60d425cdc75d286a1e124f7c37d075923be3b6859525e502c63b6874d016201443cb43f7a11e4da49a1812300f20fda145c4df0dfd096e12d8f931ede0a2c70747998ca232b21fbc5270ad615b43bb88ee827327bc09c42738d621e6212fc25f04e61ada0f2c1e507ee13aa4d2c56b00a626921f4c4c72c820fa4a3a47218e421c942b6471d9cf6407429e9002850b2f141de8284827333cc38e81391c791dfe3bf96fa93eb186c4fa442da92e048c9a194952d4d00460088b9a850b0a142164b7b8cc619a45bd4b1588ae1592094c12302424d0c0944b0996122c52606c5a11e892e6e11586d7184a354435b45519fb2154475b4b258bc62c945cd4bbf977e2bf2281c75d06b20b941de8c9f0a052ec681c8bb097fb0f045d890391f79200e3b3880297eb13ec6594bf3a6d20484297907486f311cc35f837884af0f1c12b975c97df1d7439c86748aa715342a98eb489571aec2554be3a72203b46b7861097bb00b42204bcba52628a25dacc5b1a7d02be3bc903b2a2610dc0574bb1878245425d5c6f72dcd2e9606c96389733124c8034b978d820b2c4d096530cba320227bc765077a587c27b88fc90131d344044b89a85e1c2404f84712f0d2dcebca970e96c708841e39386853f001414f4b43867233fa597d54909d52c8e6579650963710cc33d903a96230b1c35f89e6944308841dc8dd0943f58fc58d4a038e721e02500c88b244a349a14fc29f0f2d27e6370876513c527163b3852513891fc629287670fe1255e9498956938b1e8c172874b212126d660988372655267632e8b8c93171d747de497f8cba33aa221d0bf088525d67e88fcf0a9e3aca4b6c76f25de08cc91d4957ab4216e248ac1e726f923b60e68c8c91a70ee450148af95be1d04632489b8e5a1e5a052c489090e029401748919fb63ae42a78fde90c75bc4b1e48218e8e0f6a40dc76b0dee031635f80c489ef149427b480980ca381a3fdc6631a150b9e1738c6c8fe31d145cc41f983f216ca27bc74b09ed1fb6b4e88508fd70ea45a7432d87620ecc17781c306590be648a8fc8846b1724afc41b5846a0be40da4203808a080a3f2c2f31fd11f562dc8cbb10351efe392872b0f291e764c58f928f331a9c356847d2c911d5691491888e3b27bc6798e4c8db707c40fd8f6e8423589c6ad82110f3119ae33586da8d971b2c32a81791bad1c363f88227187d19ae335862a8db719ac7a243af875e3d32124c2491f591b2e0be8654849336d473f8fdf1f8225b499282488cab387c77981771d79193627495af09d519063b7855a88d311a4641462f827204fc0a28e3e8c5b18b40b38b2e8c5b3bcc0b88de28c573d342f58f408c4704fc08a45f79dca37e40be8f2c8be73fd40b68ed48be333d46e045ef940232142ee8c528bd319a44ab45e78f361e5c3a78f5e8b6f15dc56c45738ae62b2a2d5c5830ae715fc560455f8abe15cc2fa85f11be60a1c78742c19a960b022cdc7212ae5157e2fb8f170abe3c4a0e3c62d038e3f5a2ccc6fd0fe115ce64b85f70be63de41438e2a8abf17c478a42e194fa2bfc1cc8a9285130b8498940ed81da4e42142c285051107ce3a18baa810f079c1a5404183e60102042c087010a22da2adc005274914a636f8b628a3f1d0c3a08745174911fe3ae858311350e0639c930485f70e0417d87230d4a1efc4108be31aad0e0617d8d851b0217cc68e42fb87020bec887835d135a202c3a686b90daa2ba45688ae315be2b0c5508a450eca1b84165840b0bbe0f0c3e284811202197492f91b10ed641443cc836514ed10262468a4487030bec87e847f05f65b843de86d70812065c28f85190701147e2bb851f14ea290c1ce8f228a3f) (q (ReplayFast.packedGroup 6 0x11cc2f08acd25de04845558aff040a4c4c8108e7f120221dc4e144d5959a2c1c27a850f0a222bfc10283c309aa2c0c59c89a915b6240451a88a7170a2be226ac2050dc22aac56684f50ede266c3cb879b0e9e19745788703114a46ba1fbd25318090da6b3289bc869b0f2c5ba42af991a30120f9d213055e2fa202ac5c500a901b62f089b480ab015430884f50b7627dc0f9872311e623ac43f9037003e0fdc3bd93c90842117ca9f834d0a3630ac073836909aa0dc4a58891f103e01b43ae8a17076e43ca26ac61909aa2bf455c8a930eba11da26ac3e5076e246a1f2c7cb1352178455d4369955a2c045678abf0dc65e6c934847302e613521a6c5bb0c2201540f985270ef615b409593c92a7e007c1fb84f50906514c83184e109be316c643950f06d223bcbcd92692ea615c40b9825d07ca38520f9c0550a4e184427a85bb13ae5bbc22f953f2786007c1a6851b1856039c0f986370762242c5a187b88c6f27dc35587370f4e23ac48d9037076e0f34bde8385157225dc54d434d80aa5bbc308812b003e275c22f876d0a4e1444a29906318b6266c281879b0c6e320c8f3834d12fa33fa0f9c9f7155a2c045678abf03e6088c37188f315e6229c3a787030cba46da1b4c3b1076a2e4c874875886231db400287970622314a02ac5c513ee18442dd80550c3e0da4391862d11d640dc1e190f286d30da430fcad715920f0c3b28a0086d34bbc27a86e10c3623cc47588a7206e5cc432e879b07860d9c1b48c5b0c3d28063a1937e80ab13d45568b01159e1d0c50a897711e629ac43b8a01190e5b7c02a4a0195ba2b3c55689f725de1dbc5418121073e28041b3836918b62afc2ee84732042270c73f4a018a0656245008a2915e5325e4538b62991b039c9184c8b92361acc6024c87955a2c04582890915f50026004972c84bf002412f496d801225b2215c0090855156e004855a986700246194c8580123e2263fc0092a6131f6004964898db00246a94271801209c2634c00918f92fa60048be8856700241594b8f80122e3a12ac00904a9023e004808e98c7002495b4c5780124e6a5c8c0091721243e004890e902f002440b401f8012007a119c0090465273e00489ce98a70024b4d41ab801206aa626c0092d4d026600480989897002485b4c49801257124dfc009137d311600493e098830024b494c3f801257c2617c00929d5257e004895e89bb002426e429980120a6208fc009023d30a600493aa86430024190431380120c4a199c00906651636004858c983b00249f248418012210260ac00927c5303e00493e8980f00249f3498d80122632203c009080d2ef600493ea972700249a2435380120d4a5c5c0092159040e00481028d6f002435b473580121cd25c2c6632e612d8e35e973096c30f044d24b2f94e6152456249a596a20e12450cb8b170e2e14bc788a08e4304b44d2469d8cba1c820f9d34b0d3a07ca50ec7c522b61d9456a49f995922b044fc8a88942b27dc9f747238f4e1c8c96649f78d7a1b2455349f3873e29ba4e9d31f07091c2e385961c8c83002432049bd804e00b424389889283041c93593c9025d24ee2419686925700245818a97003e14cc540491fa67e2aea477ca9d15960f0c364875d0e7244ac4778a35158d24662ef933f156123be54e8aaf193220dc90c48d795160e6453a4667a6564bd498b8c1486b71d7c1ad86670f0522863af889a8be317c46de4123a2420e12090d3c3024604849b48071004614bc83180c302d5226e36f9258909b213474b817302de374a426ce2f1e85209616b80548f7339b47e48fe71fe214f4278473189065ba215ccb6102d652ec3ff8d0105711cbeb588a168e5343e4b4a4723a6961d0c39c8aca8c5b1d7445042d585b65da443a875d0eca1784622416782ce18b439182d51db51c8e0b481731bb918b63168f2a8db70b1c5644055960a2c1c56e8aad00aa2b3a33bc65d21e244943b28ad50cee1b6a390c1d714191b6e54f8ac115b61b2e5e68ad2831713a40c586f513ed1b1e3a19768897b328425e46b3801254ba358c0091f7d1aae004945a8d4b17842ef8ab08c3f1f2c87887650bc22ac230ec0090b5a4b8230dd34b0d3a1d0c53946198dc21bb455c45038e4e226a278d74f15111306bde91250f9a310225ecc13165d12be1c8850287d314341f444498dde2d8a12bc6ef04ad110e8158442881f056c36540a78bb2029a033c72b00cd02c647780b087cf0e544264269872209a2021c6e500850e8e1c98824872f1cac46b42ad8d8e0ab214dc2ed13a503d614d80f486131dd450a42a38e420e5a13ec39513e5092e39283a2822f113422440678a5e26f2021c3b921a900560a490a28013010c83f80151fca002200ad1fd0e521c8c3cb8c1d0013002400a8d4c80131acc00a87310012045ca91838b296e1a9439187b90f22019c20286191aae353c105411786ca0054352800907ce083c0ac8067080a1ac49c08117049651f425e846b06122462125c3e727020054004879104fa590c125427d87ce00549c082a304f9092e03386191aae362466b824b1a590c266ab8cf1061234b208bc11707ce00543528067080a1ac415184c129ae356a151c3e700124e0400a820f0f22438c82a86a50e461ee403384050c32355c6788d2d1a9e2e4c1848bbc822f0f9c9c080150d4a1c8c00487b902b2) (ReplayFast.packedGroup 6 0x182a1c0c393061d0d565e89039061d0cb682d87db13fe0a82187c1972cd50c0630a866911710bde17c8a5f14aa0bdc5348395060223ac713430194aa0bdc5348395061229ac1de82f914be40dc84291251666298c2e885d514ba28d452c42f794aa0c2453583bd05f2297c17b8005003e29743b285d10f92241442f830114ae172490884b7071e28dc0cb966b14c90c061848a6b05f2297c17b801f14ba1d9452a83bd0ba21f2447f888905d6507418083ab096e296c2dd8525206220f45304301861229ac52a8301146d0bde1848a6b070a29545298a5b0a66299c3a682f7146e0eb49088a570603123453242f7861229ac52a8a5b0a66299c3a6941d05f2297c1de839105ca1f8452e85270ef61cd417b86d7061e16ec2e48a570602056c1ba8853120a0cb489287cb14c617544fa8a58865b0e1436e8c8486030c2453582f914be29548248a5906022264840430f861229ac52a8a5b0a66299c3a6941d077a0e4417287e114ba149c3bd873505ee25cc48889c68613299417c819b14bd0be617c8a6b0eea518417c8a6b05c20c243ba8a67287a507452a839514ca196c47988b311e229742ee967d14c61bcc5f88a5a861350f452a839514ca0b8417c8a6b00420c3c52e8385234e29642ee8c231fbd0be652a83bb287a0e541708a5d283a1d94bb48a6485c3178c00f8a5f14a62954a1e8395283a296c29395db14ae1b242e187b111d640dc84282e114d614cc1de91290afa299c531859528a65152170d43d2bb6295c2e18a550ee61f4c42d83b702b6243216ec35917350b563168add0ec22c120fac3a1251a0b2c44f41c7838e45845c086691705071e5bf8b7b16f903d61168434817f01cc92940418e72515a013c041007601543ba87cf0d5a4a44300911f1ade009c602807b829a04bca84852f0b71010602a803b1ade010403d8f4d034a5424b168f0706aa059471b407b80aa00ec0208f4d0c0240642e285bb05ba0da403d9671200e02fca848be31daa36d40b6849313ee0e0455440bf9e9a35bc783820902ca268cb168e371276467a03dc07b0aea1e9411283691fbe199c1d983b111e2598444492ff01ea4ed442a90268083015401d8601008235bc0d2814d13465424b1681c70b4e07d44e6852f06aa11bc1b889cb076e0d1c1a28ba10cb2285c1c7895f05aa0b5a020c7a50076010402a86010aea16ec2ef80bf06e22d4450b8ad918762b5205fcd6f06d202fc10489a312761a92020c5c500aa18040208b51104901066b7822506d2010405fd509180a48c405f893b1392159cbe581592d1901066b78209029a268cb1680411276008c29783b10186156c1a3816685bb4c7c1e695090be50ae66b781a483eb0f546e6816706aa58b20e3cd6f134658b41aa84ea818f0ebc7834097869213ac37a97ca804f031c0608027012e35020d2c3f7041103d663b8c93186a5e4465a40419e4e05a40b78ef1262a3ae201dc0f50ede01542cf859d0b2a18043d285bb0b8a01045b8803b0f221e3c1b283670d5631fc2d692930a5a27344e583b7066e0e3c1da956319da196415c8371142e147c4759037144a2c0201dcb710ede08cc2ba85bb034a071c0fa838515ba2b3c5568a83111600ec579865d141507d62dd85750ede08cc0d281c70f4a1b841c2861b078223c44758889206e19dc87887950e2e1c3c3b2874f15822b4cb8b8a9e838f2dc416e8b00834b0bcc3b78005171a07d45b78c7f141e071a020c76f00aa167c2e280f50b2a16ec020878f06ca31fc18485bb07aa06945808a6b04fa2a620d2c2e10e0d01063b7859f046617142ca85750f4a16ec02081a505f20c2696c8021076e29944fb8a930fb229f217cc7a507620f5411282f8834b1dbc00282eb171a18dc4b68c7f168e0f541969291061101063e083d50c6e010417081a51fea177c30c42e18f821282020c7a507621f041ea804105c23f2207ac055223e1dbc2cf859d0b2a18042dd85c50466150426080f50f220d949da8acf0f4a0ec41128b010d7a2a6456e8a8315f635543f840f5a23e1e9407a8acf0f4a0ec4112874316021af43d788eb210a2a64541890b1e4e3f7c0b493228a830f34033931f0d564c543c787e489831dbc119911f0b760da42a08791276a5f2c49d89f90b761d0c16e934b11d640dc370890b098115063d285bb01ea27e42dd874305ba4d2c47590370f4a0ec4be78a8b153e123467f82a914850b764fb861e81eb1dbc00282eb171a18dc4b68c7f04da03d20d2c6e10f4a1d0c9a588f111d6222481b82dd21e21c5c3b285410e4619dc52e81a5171a29d2391cbc71522102c5078be48e0f3fd4796816f1d7d147e28f87af0d921b0c61346378ede001463f93fa81eb03d41a841f585e61dbc002836503ea31fc1a8461997b609f45af461189f22474a1287068adf1bd494c945308761d5c29589908aa71974331856e885b0b1c58740558b8e0152157d17d135104863b7842c80ab0484308805504122c343ba87cf0d5a171442d85b92ee21c9463f4121824217143088055055e5994948810702c2154cac297711281154e948850f0df2483c04e42af8c22015458682ae8aa325d42a9855089bf03cc3aa44d598c20b1c5ad412196e2015602a861109ea2c1c2e28acd1556135455e85e108e60f0c0908b030eba2ce47fa888115b602e449583cd14d104861e18aab157a)))) (q (q (ReplayFast.packedGroup 6 0x1ccc392929118a245d438687d90f9e0d5c03d835103d218ec591868104a238e40c28ed680f7314403d957b0c191f3e2da86670b621cac3e99241076e31441f687cf032201ec30647d990ba2164459905b2d3e22823e7c21d07d91ee62bb90128e1b225438647b18ba63d0a3ccc6ef0f991c3654b8705873e0e5453646c5af921b14371847309f2135a2bcc5e10dda02e42bc465186661e5a30dd11f1675158e2ec8f4c882f177420b43a38dc21b04165821b29fe0e4c1d188c31711124e2498ba48a6b344467d87ee89ef447c18444e59e3e3bbc0b48fc0862307ec0ff870485c75034453970f05ed0ab627f82e280371394546801b14ee0b94b9b831107761e8c56882ad075a1b5c56185250e9613dc42785352cf2177c570929115d113de17283730542085452f8c41223e2acc27b8ae88a6b139454683bb06ba1dbc428885310662414571931315d2447c184919704420b1cb668ab2855b0d7484c8adf09ca2a3400d8a7705ca0eec3a6876f1c1a0ab4522401b862231ec1ae836505d62914002876f25de18fc119835116de3cdc0d88a0f00362b8c165800c89cb0c441ae874d242e2a84a368a45034224d426088b518661dbc52f8a770c7e085c15f8ac3073a20a456f92610b5a0b643ff440985b20032188c40906221024293835d0eda1d342728ae9034217845599049185205840498c8a88130d743a686b086230d743a69217154213945748a8d062238342048ae286232a3457483c300a20c4453b85352646056c8248bd50a2e406229ac853120a4c4c57144e586ba119e3a6861b171d10461ab95cc881b002464243418df25e4a009c0130f5101fe37083bd00fe209a19fd13913e90cd61e98914862b0f8c006426588ae4f3a09dd51d00a24232006c13b001a3c6a07fc153028e03fc84790c50aba156a0a0c4630f3219445ee41358eda1e5c43e9586823309d46128d510e19003600681a0807303fc9ea400d828200347d4813f00723992006c1190a6a05040068ead068209940a3813484cb05040068ead0ac6157439a8005211e04d6732813d06723e1a08cc141023200347568265026a3c6cae78e65027e04f47d48f870aba0ce48329579192904d609a814084cb003475692070629050618a833f1f52181c7d28fad001a3ab40a085611f3e132c225804b0aba04647d585e3081a3bb4ae78e65006a4194abc8265192a0ce41a28171066a58e2206c15b001a3ab419f8fa9028215847cf855d0b26158c2a58fad0c0e3e9408c8fab0bc614d40bf83411c1e1cd40718005211e39946728f9d2942369c9c595b126b255921ffc0f121690cfe2ba831502321824078800d29463ab219ac48b092a1f62056c1ff0159046608c8fa90c060c5208cc00d1d5a013c2ba80550232152c0a0c00d1d5a481c7768fad28d2008c08581410187038c83180c282330034756804f0aea01543028fa502920cd4ae7920724d604646d383ff27ba399409f803508ae3eb42ba800d1d5a178c1928e0f099e325419c834502e255a458a9639240a5e74245970a866b0034756804f0aea01547768fad001a3ab40a4817f27ba383a0a0c17f1c1d04667f995db240d00e60a0800d862a00346848eec801b0034ae78e64801b00e47d583351f4a00347078119026603e43f0400d866a51ecabc893b182a55e4272800d1f3a117419a8039097e54fa08cc00d1f3a0cd4ae78e6500723eac29d8fa908ce1ee460a947b2af21bf4ab28479097e1f4201cc00d1f3a0cd42f186031f5a3ea401c81851c1d00e67d695cf1cca3e940718c1528f655e46d386fd09920ffc01c848b1f1a559201cc4570a9e03e409993af0a0d003620295cf001a5e743018dfa801b573c7328133066a3e9419f85e30fe2003460a8da707fe00047d586031f5a1ec47d4400d866a3e94ae78e6502661fc419f84510072011c2f182650a0e58e4442888303d6201443281190822103417e81b9001a3d5c5aa87ce8fe31324abc8e0f099e3eb23f0c7e10f9f369c3e790a28fc34e64ab0433f8916124c3ec43358bc603c430386051f5a3ea47d583351f3a114c19f47d99fe6369a19acfad0c0e3ea43028fab0bc61f641fd87e11cca05ec19a8eed08b63ebc9e6952b013206144b58e0e8fc33eb4ae7817b1dd91f660788fad0bc6181c7d486051f563e7c226833f866a141473243358a9e14ec07c94ee862b04ec78d4141a7863ab209dc13b1d5a05bc7d6413b9f5a05cc0b481751c1e3bb47c981070672024c0c890a519fd04d60a18141026a04ec7d48f871d5a399407f8147067e0cd418a855d0e691f3e0a48ead0f73383c0c28fac8f63153c8c147af8b4219aa3abcdb51b3217b46d84571873a15c45404755932e018cb144727877e5eaa001c53d00051c8e37e86f7219119de2ad82eb18dd199e37c878720c919662ca80208caf0154306463fa3e231fa30fc39513e2196a1a1ca290e9e18fc1a196e3062637ba30dc7330e4e4514a2586a3066602c230cc4f3199213a2305c3b91cc60a822bcc4d710fe15e22b3c233065501fe246807e8a831db4629451f8e82196a259c3950965021e37b81e70cae4d9c043821308c623440aa898301c60ac2057d03b00a602ba03fc6e10d820e4c10d83a305964ae449b83eb0e120fbc0fb8459028201fa260c067186510d62e3880887ef1ce43ae9768875f17a44d4438580aa) (q (ReplayFast.packedGroup 6 0x31ca174c60500a902268f188eb210a5a7c478889711e646c43a083b90d86004c11086eb0cc20d6c2518b4d2bf602241fc82e883b7076c411854689cf086c172840b09ce20a427688a307ba1c6a249d31f114111e623c8c6288a31144249432189f61d8c2ea93f2863f0e7c43a431182be1f6216ec3d509423cb2128c35d04a215ca0c5c9a9224a2bda038cc7b031601c41d486d72e420edc82a8357155a295c1638cc30036065c5e8903907e1062e03883570dae29bc54295cd121a0bda058c6fd166101c616e876f0e9a062c2f186d7016201c453740b185ba2ab436b946d01622a14a708a9f077a2d7454e42dd955a062c2f186e118f6120ca068a9d155229bc52b873d084a0b720c5c8f9003501c61d582eb1af6286c00f965f08564f0c0818321063e1fc41a8831100e22d248ee92430c9e050463e818a921b089c62048f98b8e1b5c3db84858e4a4852116c22d090a1ada477cbb914fd071e16381c686230c44a0648d9858e2d9a468c0c511390d8645388770d7e127c384809f057a4bb20f0c1e1056907261b081c9143522e63ae931d26ae2db245ac77b0ab50b761e082dc885b05249064409885a10221a0ca732e222a2416392af1482146436088a9158a22d430d965b2ca62abc32e8341158d22d61ac88cf10be065c1f948a58cba198c59e48a18596102241fc3bf13cd19be4938ac48617064c8bc83f084d333447a040638dc2018a0dcc73b0eba0ef41c882e506b212bc134883f0226327c185814310ae236c0dc83eb2f72036c33787f8913f1084a41953f12fe23622fac6bd072a0ee413e82c7065a216446283ef0bea5c3a196c39506590e061dd838086170b941de839113d20c2a3d6c5d70f59226e32e888ba76a0bda3fdc85507b50be64458acf0b2a2b2c44d8a8925222b1c88f8ac905f20b1cb888a730ff62b3463d84088ff71b7c1ca87fa9137222c5898ace9117165456585750eba0f0c445889f1136236c81b90f1224a2b1c3768207155d226e3ae903f140629cc44d8acc913f2b2c2ba8a8904d22282445c3c30b2a2b2c3ae85750cba227c87888a5120223fc47e8905159a20ac453889720b6217c81f8a7311362a245648929186e01fc4458ac491372b24432889a914b165456587390cba227c2ba82dd1143007c539489f8dce1bb45639301155d226e61b8ac491171fa452042078876081a354c6af0d52039c5c54883ac5a5424297906291030ea482a4865874e426242eca0507d1214e00282eb18a50de6163800c809b01341bc4657809a195a043c04d010d130602684c0870b01341c240f5809a03d21b4c04d06d115be026856e804f01340134055809a015201dc04d00751f5602687d4909f01344de429f809a0a7a343c04d0d0d0bee02682fa85530134154483d809a316a197c04d065d092e026824a83bf01340ef4825809a5532051c04d014500c602680308537013414d4821809a273a40fc04d1399104e0268412903b01344e547ff809a27223f8c04d12711fbe02689c680cf013403347ed809a27023f0c04d137d1f6602689b68fa70134a8247cf809a26ca13fc04d04fd1f1602689a68f0f01344cf474b809a266237dc04d1329185e02688d088e301344c94311809a2642141c04d131d06be0268988805f0134017407d809a01f20a2c7390d7a1e9c478889711e6229c45986170dbe198c4b88c3b0ebe594cb5a86fb06221c0c0a284712b6e22dc40e8283035e076a37dc6df0cc6226ca2e87028dbb1d0c4bb46c585e60d420c1c1831d1d09be370826e88ff1d0c2df847e8ccf40845b5900e8a3b14743e246298cc6503a2afc5bb0abd0f263ae97e880c753fc46189a080c30f24bde404f8da25c12026c06100c60674026804f1809186e37197348c331da497945978a4e1db4514452b8da233aa19fcf2d1dea05a47fa4207a602448c10387770dea5b6499b8629067e14ac2cb8bb48b6f02e436245b3857e292a2a8c2c705ed137e8b78618882f59b495f42e188f20b821bcc00513721cd2114c6d904521ada1bac65f10410b8636c86b684a310942db407b8d7e13fc5b9950280a701ec2e2870d00a6451442d944b0dba056c1db8a97241e488c94887a304a20b941ba885105c22aac57c8abd15fe088423986bf2d3909463d18bc1173a2e8c5e18b3b04a2185c23988f880a72b6c1d8870d06f24a449dc805315f2105c55e405380a626f42224379a52201ec1d8870d02b616b42a883790c3616cc4d8805509be599458684448c3727f402a84df2cca3e3c22045b3960625541ac857b00aa3ec463690b486f34a4403d85c50e1a469c96c9229076e16cc54b87a306f22e8c5e08b3b173a094423982210d7e1fb21bcc2e506ea213c57c82e50f46186c61e8c1706f22d9230dc74b2de516ce5fd8bc3197a31d45c38617138915460108afe8a4716d42d986ad0f0d137e90383b10aa101ee94886672be631442228b350d5a1bec2da924100f62fec5ef8bd715222fac5a28021058e091c92d860d001a2ffc078918880f71c3459a86ad0b6a056c2d8872b0fa60edc128908510ae213c3d186670df6490429192912be63144222807b09be0b9430d802118ea32f43a596791921186e306958903224cb226fd29117862e8c5e08b3b175e00841238427058e137c7cf4251a6465a7c30d407b966a1ab42da86670df616c4395924102b6) (ReplayFast.packedGroup 6 0x222c1e186e106aa29d43e689010d820b2c10b84a3107e1bd4538406f80ba0d54316806315b2177c32e806f10aa222c25188fb1576075c9d441db8e920bda037c05d07861b841aa862d21e22404453894d105623f482d807f152a018c36082cb15b2177c13784591166252432e862121da1b3c43281b714fe0e741f783eb00de093c1268193032a07fc17b8215043221c40ed8c410aaa2aea1aac0630cba017416586e107860d54321865f224a240447e8905105622cc453905b10be31548af807f09ea108c23d848110aa2a543a986b089030b2c02e80630cba0f0c1aa865f224a241442f86e11202229c8af84f5084611ec3b68481032e0fc41ab91ee88f72c0c578874f08f60d5c1f88191145a47b2211c3c306aa4494482885f11fa1f6c03184230cba017436082cb0742475446583eb0e6e16ec1ab847b20ce2aea1aac3c30846018c32e805d05961b842a38567260216dc27683a106aa2b842e583ef07d606441ab8a2d08f613d439b958c8b971b8442c88570fb640dc503928c86ab0f0c1aa45b780c619742b3930100ba108c2a383c305961b843a6848117a2240448288a710be5ccc1878aa5071e48422b3c423156e018c32e888b04760a04450454795764c0457b44ed957a4c0457c442388460bdc251d33f219e4c42211c42300c619749da86c105960f0c99f890111fa241445387db10be186c240848d08f61cdc3a7928d15e2197c57c448d84760d5c1b2857107d5108e031865d276a01743608af708462c0c1d08c091595108e031865d276a017457b87630d820b2c2f0842304de13ec00d442380c619749da805d15ee1d8c36082cb0bc209bc27c8422890319fc00d447b8eda1e52031c6c1059626ac4619037267e0f0c25186c1059626ac4619037118a1f6c0318481262644943878765251a176415d841108f62a1c5a88ab688f744e4bd38af88823044c558896715a90aee00d8ae6855f062c31691231575017602e877d0476197415d82af071e42646c588a0855f08ec450865d0efa362c15d86630cba1d7436082cb0dc243b40db82af082243c4480882b114e093c10d8b96855f0aec32e8663059621949da8a7b06b20f0c15742bb857608ec45086630cba38ec20883f7086b4ed457c4411a76a2d6215dc23b086a10442b882ba886b08ec1e688a0882308ec450960b071e0aee11d88a10cc619749da8af907860fda02ec75d0d820b2c1e184808017011c0fb83070576005c02e880700161fd2200cad70822079c23d8ad9086a13b4200447b8822079c545854705ee2b740108adb0bea0b1c2e58ad08823079c56e8ad7223e104417b4479832e068423e97d2886b079c2a343a38a5e00ba0f3cad702270e8c1fc8ad114ea2a2c0f382f7086a2b6c1c885b715620b941e3822102265d743ad87630c5a214456a958b0dea2c4454f44358746079c17b8a8b0d7a235c34b41e7874629d454583f915a211e456c81e7086a2b6a0f3c391077a0b9423c8ad90dc21af41b687452252159c43a927714862b5481b815b276a079c33d89192d4a418c058803b0c06092a23cc479151611ec2468a750e7e0ef41ac892e891b0e8c23cc77d08f2123452145f9877a086c1c98b2a86f706841bd45b795ae16dc56885f90c9f0fe456e45f995ae0a04208c401050210442fc45b78b6e44bc56e45b795ae1324140864f0d4a0b1c00685b705b2218454f464f8c9e2b6c05c86f115160b1c5108831106a1f7c82d90df119e540c53a83a315ba44bc56884fb0bae186c34984d68c9f02e45458567105e2882208cc7b082229d22fccad905ee1f0427685f918f629d22fcc7c109da5c449578a8a88230084a36861908222a2a2e5c00d0ae7490c8c4962900aa03cc309456791d612cc56044ed95b62b742b38a8b09da151e88f8adc89db151c3ed88c505ee5ab42768ad48acf2b6c2a387db118a23c444b87390d7a08acb6283cf261629d455883590dc65ad456a91672d5e0bda2a3c6bd22aa540453a83952d8a2a2a276c6f30ee20bdcb8888d314ea31ec56d44a384762282246cad90dc218b42468adb08f6018c4138a8b118e221c44b97b914e9123616586c112d223cc453965315aa5b7c1eb447995b2220456d847915ba0f5c23dc65d0cc64ed456a44798e720f4494f8a7522aa0d6447888972d6a45b456a4463a8da10064508a42875f00141d182ed253e0e94b2a83b7075e2404879875b18520a6e89d829a875f0ebc1d1854915a61aec1d282ed114e0d943b790550ace218c17b43af8746152456986bb253e0edc1d282ed0f822b6416a83ae87470e8c56d86bd15160ef423d839512c6290c17b8401153e0fdc56c86bd15821d0c8948ad5276a23b432e86ca88030e8c56d86bd1516258c17b847b14860e541de8ac10e8644a4b918ad487472a2c1d183f915a10e8e63d8a43091a2a7c36a85cb07450fe63e0846306b624044538479153e1afc27f970f05ee0fe42004479af12118e56d86bd0bb20f0c98988fd0fb64fc4560440195ba1b842ec8a1d120a217c48088a715aa178c2008a430dae089cbc48a9f188213fca1f4401a2be0e04a2184ff09f62a2c5698a9f15621b3c23c43f995ba1bdc1ad8901114e1b849da81a30cba118ca138a9f080226344138a4286b7176432541438b822fbc27f86bf0dc2226446188eb0bf217f4384870324ce116c0a180db03fa))) (q (ReplayFast.packedGroup 6 0x41e4202824f07522a1c3f48a7111fa416c1b9869f093216ecbd0424f8dae202c97685bb0935062e16a8abf03160b540898abd157e31ec1278a7085ab044c55e80af05aa0c3c1e79721147e1b3446388b1114200fc5a881d717a62ada187c113157a02bc35f8a87223e0bdcb879711118a230c4678a7120b620bc42f895d072631ec51f42d58dc21b9427b8abe82271afc0898abb05aa2afc18786e509ed0c3e0898abb069219a41878ab4869302bc0898abb0e72563451f86bf05aa2afc38188c50fb6410c1c783952b962a1a187c0af02262aec39c958d147e1afc32e86630fd22adc538915505ff23cc17cc8a704990b5639c86e10eba0f5c0318071051a31943348a3f120229c45438ab5074a08ac29841138226170c557411382262afc05782f916c6197416a42f98542230a16ac06300e20a3451f88fd14e21fa43ed92a31569077e0d08f3c8227044c62885bb24460bdc05786dd155d044e3b480af09162ac401081132522489c35181df0c12183407889e50a3618e455a89af155d077e01d8605203240542a7854d1d96402ca34802b0889044e0108ab10f4a02bc2458517156617042e687b9155d02be05784f911e60b542458d4b09ea044c55f802103be4a4455b8385114e447c17b82c72ada5ab4006865d157656b430b879a85ab13e4089848b05aa122c6a584f902262afc0ef85750b2a0be455d85c318764a4455b42d59a962afc27a8839070a052488f9629055f0de417b42a1a06e01c2057c1df09f202ba146c07f22a9044e27c811303bf13e42458d4b09ea2af40ef8abb051e0a3455f428f99a219641c2428d891613e455e81df15761d346a58063286228fa0efc4f903be2af2127c75d00c601c451f88ff1086225cbdc865d0cd22ad43a993d3036e443498c8a86840f447c45041df89f2122c6a5912f157e081c0ef8a70840f13e42458aaf1a9644bc55f85c700c601c42998a3f05fe2a1c4748ab483bf31ec0c5c05d147d044e03f80af96ee2aba03fc8eb0fb640dc03f4071815e0bdc03883c30dc24494878876508022d4456a4071815e0bdc03f87db0dc201c48aa83c321e21c3c32d838f072a415400f8a6c80e30f0c99f9125015e0bdc0388abd22722be2038c9a9224a152c0578a090ef601fc82d874d003e149c35880710faa2a1cb6e8a70815f01fc82d8063078249544d48719022602bc0c5832d2a060a841c781df267e28fc7068aba83bf007c540418b8316044c057850a8317044c05783c100fe1f6c37083e5267e149c00f8c3314e2455455e4113a4aa1d941e089a900fe1f6c031840115b2290c1d7946d14ea455456d40afa4aa1c3c1e0912500fe1f6c0388a3520ce1ac40c585bb0e9a4d2c57c407f82261324057864b05e601fc462883100c61b841e18bd10bbe26a489290f10eb6077c17b82c72e1e1a3434a86bb0cba0a3c0eb9513055e2b542cb8aea83bf177c26482f305022d4498f83cd0dfa41542088a0915c2292461f81df00a2165c83389d7154a21f45638aeb05d2102c7f1411380fe23143708113049a0f0c10341138d7a1afc99f824e815f01fc46286e1015e044c28583bd224a4cfc5e88527156e2acc8ff824d0d7e2a6a127ca9b2f122af2126c7032e1e226a0edcae50baa2aea089c0af00e3086489281130dc243c438c870f224a018c3e08a3520ce120c8248a490b76056c00f927514f62be4bc485c700e25034570807b05ed044e51a8a90815f1b843e0811280ff1b843e0807f015e044e2008765121643c2057c4f50226086405781da84331f0448541db8226018c37087c1224a43c45488a490e1e1c6483390490b76056c93a8af92f12171c03884ff15c1044e08981db040f449499f8ab683b70ef454384fb09f22a340cad5db1509044e99f84f5150e0ef44d48abb003e29c40318a3f17a22accb778a2d025606440ce962911be038c85982f680ff13d442c80630dc20f0c99f8bd11352449487887cd0eb601fc0898a3f15762adc5598a2d003e2d44aed946d032229c417b8e05073e1c9a089c6e1078643c43ad912513522f4427a80af15ee2b84bd38527003e0bcc51695db15f228a45638a7b03222a941cf8aeb07de1c045e640af840e15ba03fc8c51062018c5218ab108222b6456a822b09061bd458d8c1305ee0d2427486b9058e58f405b84370cba0a340eb956280df31549da893e80c70d5437087c10786018c42b85cb206e4cfc89290f10f9a104416a811308c62b6a031c3c306aa018c32e805d059601bc03f811315b20fe456d8ad107420fbc0c8803b032a1c3c3b1887515aa1a94b52815f02ba02ba0cac35504322b0203fc3c30dc21f34031805d00fe0f0c37087cd11fa1f6c48088b310561b0416587650bbe09bc22c83a122aa478c1f783eb13d6064c0ca81ff06be21244368429205d01fe47e905b1202229c419882b00de0f0c1aa80630cba0174165823b12a62c0c03f848d152e093412797b12dda1d3c1da8a810ae22bc482a81da849f08eca848492849b0bcc3b783510fca075c1e688c905ed08661d086c680df018c32e806f171a08643d283c306aa08ecbea82bb032e0fe4187838f135a16ec9598518843301bc1e180630cba0b2c10c941f07d5086611d88a1072601bc1ce821905d60e3c031865d0476093482a9488849b1dac37b963b1e6e06aa10cc0630cba29e432f8a7b0ed6) (q (ReplayFast.packedGroup 6 0x2b7c6768a44811f02bc089803d011e1b8c245809f159a2b14af987392b1a2904b308a73073e284c65b82c7114a0c22072cacd0e721b8c35f890924320bfc563409f822600f404f80af01ca2424628929100425d7c56a40e598a22b6c010975e813f170c62892911c9e2b6a047c48b011e19a439d84730dc61afcb3f81ad095657b456688c7036e238c479879f1162410c180838f042a0904520809f15821d84b3e8783158e0c0c3b88a7310ce210439982ef0fdd027e86d885b0d4e53a2047c6690e7611cc1ed8acd254643e40d6403d822602bc3d2803d00f6023c89782bb013e063c90e8ac10ee61e9415d801f223e0d0417b409f8f4a44bc15d86bf013e2b144a885bd15d61dc437985d711a2420204fc7a5225e0aec23986e3013d023e03d912f00f6039401e87a5022611cc37180af0576023c577809f935a16ec24c889d2101023e37186bf0c42023c45387032e1e197442a93b50611023e3d282bb113a2b2c2de908080f700f407287a502261b8c05786bf00f62c1404782bb03b62b2c2de809f15de2d2c439887710f240dc44e88cd0f965c6c1f0861a813f1e9415d8acb0b7a2fd456c84730dc61d4c24c89010d62018454a408f9596171c4d68aef0c2a2c143d084730dc61afc205808f093a027c0318071149a240436b88a7116e1c2410a9700811f0a84439407b807a039408980af00f6171c047823d135a081c135806300e228cc121426b88e61afc19e806300e2240443b88a7093e06b489f809f148e0af4008408f847a1d7437186bf091616ec4d6820704d6001419e806300e2240447f88a72bda225c381913f2f9229e45238855057a0bdc81f86d725da2cfc13b86f70aea023c7f9838484d716ec10389ad0dc6018c0388a2f0485081e4d68207169e018c1de9417148d081e0028206847b4264135407b807a42643d282bb022601ec56284b515e501ee90e9683159e25bc461403d81ca1e9408980af091600f43d9807b0a2e0aec147823d19462b2a147c7a5057630440d083c480f744bc01e8113015e01ec11ec753047a09ae579967f159d08f63a9800500c601c41038901067a229c1d481ad148d081e1de9417158a14cc53c407b807a1d4c39b80e502261b8c05786bf15de2b2c582840b00e214a448082f915ed00f603d85c7007a01ec2dd80e50f4a0aec0cd82ad160900f603d85c700f616ec07287a5015e122c28b82bb040e08f401e9015084a0ab4567426980c6290211ec7a5057616ac2d09014840f1e940cd82ba80f71e9408986e3015e122c0378517057601ec1038c11047a09a43f58b69080215fc0d081971e7509a61038c1104d2404c2128a4084d31e9415d85bd148108f6371820718221e9415d82cb047608f2103c2070f6e498436b8af314a233e41658405051d081e03180711202405caf6826880f7039403d8207160901ee037848b0a2e0394057826b0f4a0aec0728113015e0a9452684b714fe01ec18484791ba90a96bdb88cf10be0e02135cc110f4a0aec54a87eb149a0b2c11ec2d5078901be072806f040e44bc582420780c6527c526406f871e044c23986e3015e1afc103823d00e2112448088ff05ee22cc4538843227e1c0c16682cf0cba198c339806f04d631ec15293b514f50a963ae873f06b20b9425785331632332c186426b80e224044538063049a2922134c7b724c21b5c523423d88e61b8c35f87b724c21b5c1348a51148e08f427b42698f46228410d8301223e2bca103c113015e09a43db86d704d62a641038a3a84d71edc3519261074e09ac152912f15e50a964549131150509ae3db86d70d4644c452842698dc61afc03180711202229cbe4913f0e060bdc15e865d0cc609a451d8979149109a63f58c8084872a3c3f58a4681cb090c3a680e50f6d093e5d592088487171c3d282bb0226175c3d282bb048616ec08980af055a1e9415d85bb049e21dc134424f8b761afcac9826b049e2bca135c5bb08e61e9415d86e3093209a644e90f4849f102c56742438f4a02bc2458cd10316090a072c6a3244e0392121c5170576065c13440e581ca1ed436786d70d461e9408984730dc602bc35f848b0366171c15d8d771ae63f5412782cb2f6e00344629643208a090c6d7424f94a2175413541b38a2e06cc17440e58d4e122c15280e52a3603c428d846d089e16c2072c24f054a122c897874d0f761b3c36b86a3022611cc05786bf061e01442ce80e5183e5c9c1a48a5104d6176c52143498226018c1658af3159e102c7cd8e0909a257cc21e8f94861f1834127426b8dc62944038890110fe229c2699731084209aa152c24f054a334432c8612854b093c36786d70d4602bc35f848b0c1e4cec18782cb14a201c43328901054a229cb98826b8cba5b9c135430f8dae02bc127860f05ab58ac7d2428f89161994b218fa4849f06843d282bb0916145c04d418b8cb20152089c113157a062c55d824f157e122c16a8281058e003462c82d9051e31eca368ab314e201ec54342d583162aec1278abf24520c22127c0af0d7e1b840388901114e093c1268ab6849f02bc35f86e102262af40c58abb00e2240445387030cba1c2415e970f05ee21dc0318a3f0dae1d3494a8ab520f2101412783a9150e0ef40898abd03162aec0318a3f015e01c448088770d7e229cb8782f70dc21c2415e87030cba1d3436b9295156a) (ReplayFast.packedGroup 6 0x34e0d0860301a6481c070946881a706843038fd50c06178c0a48fdf0a96164c2b08fd30896132c0698617001a037c0d380e90fa626141098f731fc21c043228509251610ba069cfdf0342178c30186071faa152c2b08fd3034e034c7e4814900d2060477840d39f6615847e981a10b26152c3018fdd0c0e3f542f181491fbe03fc734813d034e01a43e980d31de1069e7ee94a11b55034e0f5807301fe39a401a8fdf09963394a508fcd1b56069c06f80d31f164d8c70d41a78896012c3f1963910d2122caa0967080d303a403481a683c705249ee401380263f720d6cfb303ee06b47ad401380aa004a06ece690bc61814a788fdc81b705ec7ef40cf81ba036c0678fd51f16386ca9695070db2129c12c84dd053234e20d6cfb303e207ec0ff8f731f163f84aa88254806f39a401b81b71f66478419381f704a6245c960414b89921334abc8e1a82870bc41944123889a114c7e983fb1f99044e585951481cb083431993a2818b11ac303814a81670a74ad140af826600d4023844d213d027e32a803f807e05fc0bd8dca807f37740c28e848037023c00d877310a6004a00dc09f007e006c1d98ae3071e023c0108013151a0aec1ae96ed0cba02bcae182f6815f0f4c18b83350c6e051c6d191dc813f006c01f809f248e29140478a8d15c60eec7e483d31141027e0098005011e027c01f8369015e2a8437c801b05762b0cb30956b0b9a287c56f840b01663f2a057c4830df21b641708229045a03d41ae81af0ed230a204fcae3007a2acc5508ae30dc6023c01f8a8d057602cc62482f70c3e02e416387130c15023e5748013003e023c3b28ad0811f2b8c57486e1007e2a3415d86bd115e023c17b8ae905762b8c370803f151a004c00f836d148a089c36992bf0fd2310493c865d0346536a047cae315d200fc54682bb0d7a258a009c03f151a023c17b8a7705ca0aec3a2976115c61af41dc8012811f023c522803f00365d8453b8a8d15c60aec04f8d4511d642141dd932302b63124550803d0b9a5a9204fc2bb14ee2b8c1468ae8811f00fc5468a7705ca0aec83088eb210a19c201fc08f007e2b8c4508a44807f023c5228ae3007e018c574403f811e006c01f81e30eea0f3482a823105e60ed400287e0811f023c574877502460aec571808f15d25b1453b915511e6229cab6865d058e0f3cae5916d001a497c1308a2306b9023e57182bb0d7a0a340388a77120223f4b2b929f0a92229c3ed82f7076e2b7cb1e851f126619745c68ae4807b00f4047806102261b8c05786bf013e2c1c58180711202229c38197c905ee19743318434813f044c057809f018a0394038890111fa229c3ed81ad16c62ddc32e8ac50fd20a3453940e580e223f43ed8b7700ba2902062c09f00c201fc565409f811e2b3c030808f02261b8c05786bf16ee081c47982f905ad018601e811308e602bc072823d0bc2027c5668925125215e417b80c522b601845638b51151103162a584730dc6240481b887f0286134c561842113ad027e089823d01ca00f424580c5013e088c3a7823f15f2018c0388a4f12021b4c459889f13ad08fe11e807f80fe2dda111c6bf047e170c3a1822328e22baa11fcaf115f2248c038409f818a044c11e85e1007a11cc057848b013e08fc57882bb15f2204c1ba423f8b861d0c1118aeb0ec619d204fc48b007a173428b823d0f421df408984730dc602bc35f86210482170c5bb82071ad623cc47588f50cba21dc43f88a7116e40dc2d29593093e1c2411f92ad080a027a120c48b007a0314089823d0bc203943b686e3015e1afc15d8af910260c843b1915b0cba1474480857510ee149cac984050685031611e80e50eda044c05785e108e615e417b86f7018a2404038423d807a023c057823d02250396089808f03b600f423980af047a15e417b824101ca2b6a120c0af022600f4047823d08e61b8c038890111fa21fc45387db09a62d8c5bb84210cba093a11ec6e30d7e2c1c567874304462ddc10385c32b1a2bcc479865d14a221dca058cec83b717842ee8adc831706cc80c40e588e6440c38a857912022be440d82f6811f00f408980af011e16ec94880e50316076c57b8af90e7a077e4bb84f683b7062c0578113007a023c2dd80e503b62c0c331873d0dc61afcb4a925b118e2b6c45888970ee6149c47241db815e00f404785bb2522062c089847301ca076c0ef86e30e86242411e865d16ee25dcac688f30612293491083d10da61fa41d88360847b02bc089803d011e16ec07282078d7e1ca45bb41df95de2bc44848aea83b7188463c87fa8317122c01e808f0b9a48a417b92270d46062c30286590ed202bc08985bb01ca4a4423981db15f20b1c0ef837515e1077e37186bf0e9e18e43c98797181e197430b8e610c2214f47d041db807a023c91482f7015e044c2dd80e50e862782072cacd01ca2b2c91482f712ee09f420487450e822cbc544408f807a02bc24581db159a023c28b82bb1026077a047c08f007a076c1038b0283b7044c057848b03b6170c5bb88f310ee247420290170a463144bb88021273a39f20edc1db011e2b2c103c659244e1ab4304860d0b6203c485a958883b7023c08980af0916145c0ed8ac30b82077a0edc79f08e61b8c35f82230b862ddc6b588f310ee229c45b891d093e1c0c384823f080a19740ef809f95ca))))) (q (q (q (ReplayFast.packedGroup 6 0x45e40898545002e201c05684fd07c609ba089c53f1cfd03fe0078a8314fa29c401e8a6f01f2576c53a85db0eca1af43768a730e863b1c382800f1506576c53a85db14e61d0c88188fd0fb64d2c2e28bf311fe223448088b301fe29ec24797bf084e1554401865d14f2075c29d852b022639ca07fc00f15060f0c2929103120a217c47f888d1202229c43f88330bb61d9435e86ed12262d4417b824d058e02e4ab684fd259e0c2c10f908681f329f435e8a71001e2a0c00d85d501ce03e453c8be714f629cc9f888eb206e2d8498940f994e613ec0078a830baa11fc40c8a7f14ea1d3c35840e78f4a0ec43828000801f003c53940e1912a0002007ca7d001e29fc0708a75161a29c42ee80210af64082007c00f14fa2c3401e8a6f01c2008407391ff0c1a18247c7805c81cf29f4586803d14de003c5d38a8114e2038453a801b103229ca007ca7d161a00f453780e114ea00842e2801b0342003c7a2857714e5038653e80e10336006a070ca7d241e00f4aed8a6e81bb17d417b40db8efa303206cc2c7166d026e555803d15fd0246234832f06a101be03b8079108a054202ec0f1165a092a018d783096e034c04d8031147a018c88f8aac8063036402e809b2dc2001403784b701a60e3c1d382fd24c200c4048807100c624045268a472d8e2902048caf32eb22a645828069159e086c165964529921b7c4718afb224e068c21d84008063017404d96e1000a01bc3db86a3074e5e0c25b82fd24c2036cbac82cb2aea4194006841d01221cac34186650062084206dc07100c624045238a41236226748d740d9896e035688f80d281375b841d380050f6e2a4c25b8a4b24c22bb4bc18aa70d4e1a8c8ba90db160210042fc8ab91592287c20585df200d017604d84b701aa01741e980d281ab0bac25b92610ede2e349778233168e3df45b781d100521c7c069c2d9019e003202ec4b72f065b8402e808f03420e9c930801f2aea065c7a480d3078a28c472d40d3ab6a52940ee405d95522a9c51e805d1559026e0699261096e2ea4bc181a1003e026a069d261096e2ea41ae40cf85ee15442d9409b873616a404d4049809601247bb407382aa01ca029d12f00a5000e09f800281871dec33b40af85060c42043c779010d020630082e880e7055cbec4069aed62c1202cc4e317d21aa426e4039901a099201bc76d00a21e5a009c46f1905002e03991188003002c00080391e4d000600080372e5d000660a800b1b56016406c8fd500023f6c04080371d7239a407c889101ba0682005c013006e384c4c3800a8027002c2f180011fb63f7c2f58fd50026111c22680ff04cd004e0008fdb00163f7c2f58fd501ce17947ee85ed1e4e00dc44885e31d7202047348133006a011c034975308ca12b49ca801304ce54fc1fa87e309922edc7e9406980023f6c0058fdf0bd63f5488d85e51fba17b479380371122178c03484c909c2138c7e9856b015e10bc0df86431f9a12b426f40af806e3ae40408e6901f204cc9e3886a80d300dc75c957902f63bc2009c46503d606b40aa807c801700047ed80371d72020473480131fa6002c40793b0801700047ed80131fa60204734800b00d214ec7ee80371d7222140618f2702c63bc4709816d1f92040400680d3015e015421240c380023f6c0408e69001601a429d8fdd01863f54302801a8187030c77884f500023f6c0098fd3089a052c2838509007a13ac49d947a802700047ed80811cd2002c034853b1fba5d4c01b8eb901f254fc24584ad09723f546d58457019e188c17e80131fbe05ec77880d50fe62214aaf85071c361324abc40d5806e3ae404093ad1cd1004e040800100d23f6c734853b0025033e040800b1cd200dc4008eb880d300dc75c8081180639a2005c001006e2242000c069019e178c01b8eb9010239a40998035008e055c30386031faa3f7c7ee972f02f6061c0718ef11f9251ec60a957902020aac6d584c9001a3dcc06c8495000207bcb1c8fcd089611647e98fe1278a28647d98f5b048a002a069c1ef03f63dcc19b8fb2819f068479380cd832e006a061c03701b63ae2040c0371d72020406d8ef08103573c034c0371d723c9c0b78fde807303540678daa806f00dc7938fdf2eae05d40b48fc91de204045a1403780723f7c0348ef1006e36ac60a80e0806f034c061854b1fb603347ea84571fbe17ac73480691de203eca779753027e00d406c80812a72122ca9f8fd3009606047e483391f6604d401b81ad0efe3d6c3fb8fe081031fcc0698fdb019a3f5422b80c30a963f7c2f58e69027e224c2c780691de22014b5d81811f920ce41ac8fb280d3034c0668fdb1cd204fc01a8fd508ae3f7c2f580c30a96052493580691b56036409183251c3602040c487f31f92224c3f383390b1606b4ba94123a8f641549164081819a3f5406c80d31fb604fc01a84571fbe17ac061854b064a386c04081892abe54ec7e4848b1f9a0ce40d695692e162eca066c0cd085903fe2708fd2819b030c2a580d31fb605243028fdd01fe3bc4ae7926b1cd201a401a813f0a7636ac0668a9d092e3f3423288aa819b18147ee85e309161fb4286851303d655e41928e1b2abe03343f986a10aca3f3422d844d0246106c7f08fd30cf210fa07fc6050186056c08240c3a40e3bc47ef80c301c305fc70d40c3a8d2042c01192070185) (ReplayFast.packedGroup 6 0x1a4484a950083071b0c576409f881e027c0c18de284371b6c17b421185b2033c69740ed86a603b2107c55d1169081e5258c45157107fe00f840083fb007c2d041f78582006a0d3c0210cad04ce09981a683e3205c61041ef85da24f41c541eb80aa436a0eec237005d07561078a10838f415406941c18cde2b220dfc391001d06b61d98e3b000103be1e181ad076e06fc17b83b915324a7c0778a51057e00320dfc90b035a0d9458283b703220d5c44396572c162c1c528838f0e724a3447b885f07e60b2c58041ad876e242c0d483c31e4a05541b381ad037e070482a8b01007a2ab4ac583b50db2323a0e0c1550dfa58a485a80e321d506fe41e87ed03632c0401e8aac835b08c485a80f102aa58a485a80e3056e1bf43918247157d06a61df82f681c30ec407041a7808e00d48c0418f8562096c17b418b83fa07bc7bf400788a6001a0b7d40924b905a603386aa821f576c24185c50da251dc8ff914f0fa2143426195f3011a043c20a8c070826559c11794ce826f36441838d9c824b05246ca817b1b6904660bf817b1bb100fe01f8187031206046e240e9a522411a068cbcb083d00b6115802d117502fe0548412805b08ac0088ff32bbe068407491a929460e0c01683510e5602fa016d057036200b205fd1ff034100b613981a923fd00768bb845515f9004601681370456388c008881d02ba007405f962d0b2a173205fc02d103a00747f285ad002208ac711813706e200040068c05017e0e0c5de80d102320c6c22a84b1215d0346040803b2e862bfa00ec27528b230946a880110456388c09b802d103a16c4af987250e5653f40b481a90a4e18fc2cf859d036207043a580d1165a038c33284ef003a0492068c0d10c1d0186301803a805b05bc6a88c25034e063c115945904ea0c8c1c3838b216a038c2778f8f034222f419c81372b9609ec35c8e2300220dc430485bb06ca0cc4a4982b5005a1dbcb7785ad08320074355818b0e6e003426a87a711d640dc0d68a1700e201820d6d2690cce30e20d3c16f070a19ac00d418f99fe06840b781372b9608ac13a8e2300223544612945906e21e6c28195890cba08341c58f8f0d0a1dac4af85e72106063c277905528f5063e13a83310c12526c0db8c2516520ad40c585bb001a1354bcb8ab4831718240c59269142e1784030c0611559062e54e800d031e062c5cc8db4831f285c2f088d882df04dc0c7879b07fe063c09b879b026e572c1158e2328b209d41918387067205bc306851705460bea0b7c22b1c4600440b7418f826e572c1158e2300223544612945904ea08342368685031e06b428b93ed0876069a0d6c137045635447118657031f11b4acf8687010256242d84137826e0c54000416f80aa173209bc13702de2584115818f0e5a0e1c1a38eb119fe3f0428280e3030a38520b7c27528b20cc4115818f2b96388c0088c2502de083434091330d1614043bb8f8f035905be0068001031e04dca2c837102de0f8c7e090550ef2071c50b418f826e09d4a2c818f037e0cc484786c4837f09d46a896550386257c0d4d0830fb216b4af9418f826e0044612945904ea258419881a90d02075459181bf031d07560b78000837f0e7c00041bb90aa277457e41ad8cae069e2e682fa826f08aca2c827506460e1c6128137067608ac1918387066e06a209bc22b28b209d4191838b070e097419d81a702aa41541b7947b062604dc0d090b501e216b430441378456388c6a88c2528b22cb427781a11f1e180caf98419087e04da0d3d459045609d4191838707160ce419d8d51184a415460281a524822eb403a94b109d2001400f8402831f23bc5df416f801a0f8c7e1416d9b7a33d46dc816f0be105a60db881d02ba420c2e695f30b6200bc392872b03863134293816915822b6c5698751153d05a600d85cd2be610742e990231b6a39fc66a900682c716bc20641198342285c0668f4c817f4a7ca428119017e30620a8c665098e29bc5518a3d0376526c005962903aa32947b18f67092239620a5d703160d04d601180290ef61c82091c641001d044e32083ac81f32af4581818f15fd005e038883718b9003e53e8113003603e407f8739001e2a0c3ae80170246419c51a85bb14f619d49a58c3b0cc623cc2f58c968247044c00d80ff001e2a0c53a87c314e5044e07f8123022629f2091ca73001e2a0c07f85c514de2ddc475903700e229f207fca81015a171c00b92150e4a29f4b52815b0906003c541806300e228e447e87eb169e503482d8a6d071e0ddc17b40ad81f2003c54180ad14e6006c2c185bb079102b653e800f1506006c00b906714ea174407c857f189e02b207cc00f150629fc07c80ff150229f40318537147103fe07c87a514fa03fc089c00f1506005c8338a752f9e23f43ed848314e62ddc537850d07d21f4422e9567182a12fa07cc0f91502003c5418a7d02261714539807f14dd044e07c8a7d01ff006c5398a810d7a005c0078a8327e21f0c4758a75206e28d4a228a7a81f3005c241800f150617242e38a6f003629f403880630d7e13fc48082e31471005e00b8a6f007a29f200bc0172f122a02056d26114f1005e0078a8314e21bb44898a7d007a1af453780f92bb6171453a87650bb6440c47f88fd1112223444b87db01fe29fc39c942d269629cc5f98525224e15ec96a89032c6e)) (q (ReplayFast.packedGroup 6 0x1cc2da8235036619aa039c52700620d742d085ad073501be293803106ba16843958725103e18740d0839a806f00c401b83b7276e1284004881f2482068448d403780560edc88f8037001200c440f837f049e06841ae85c90f66145c11187ae806f00ac00480310482096c4ea801f03420da41ae8445162e0f0c0cb8f3507762f64548842717d900ae1db800900621d3496c802b09421dbc028806f0b6216e40d0890f0b92024c28b82850a6a18fc62b803680df12841db80090e66149c1cb894b03ae0f0c03783bb17b101be01883bb17c22a445fb8bed084e1d9c2aa8b17111e422a028c6b50d5a12242438c9b0ffe0294297873480571d341db881f06fe150401881a107520024619872b0982490431f82108013120c053816900de1ed400483a718c60ea416c8b09001900262418169161a01bc00480730b5a014401584a1281a044a028c169006201bc09d800900a201ccb3285ad0f6617243b7890f012607f2015c48302d22c3403787b3001201cc2d6802b006206841148031011d01ce0b4806f20c6002482487b30e5618fc018805f83420822024c14d00e500ae32086ab023a0eb2004c03102d2002482485a106ba01bc3d981a10b92418c335872b169231fc104400982d200c403787b30f6a06842e484830b5a002409d85a1009202640b1802b1041012601886fd1bbe193467481a4801305a4018835d03422c342e4866b1692002437a86fd0516138c4a08c04801300c40b481a100de0d74335950f0eae120c2e480ad0f6a029c35b8163001200ac07b8107272a04841d5823922ca003408680490a4202f448d404981ae04e401984c9088e11b422f84f3054e01240c5902f00be201c43781150c4d04360b4806f0f6a120c00481630d6e0eac11c810d0f6606bc083802b06760164b46801f109613ca090c03106ba01bc0d08b0d0906098c1d68229023b50341ea40ad80620684a918121273901be018816903421724056806f06ba0474a91939d006204865a4866a823b01bc01890490b4202b49e181a104a25dd2037c0ad0e9a04841b281430e9a02b40a9811d213201bc3cb41538a5e19020a1c0ad006253b4a9181530b1a050c63d9099209232240e841fd9bbe025a056c22f014e00c43d280ff015a07f2117c0a70f4a095c018835d04ce0944117881d0802174c810422f806208bc3d280a701fe35ec133825106ba0684149884d175a138444384010ba6199a133c7a5014e007c07f422f815a08ba12bd23b01fd08be018822f06b902b60538031247602b2114cff11fea17b479641b98b42066c1738f4482d306e4053c16903822bf48d380a682ab00c4067c0cd2269029e0b481c115fa1d3401881a100362c040aa80cf15ae41242a08383014d033e018801b16020f0c2ec81c115fa1d3406687650f92241442f86ab098208a4067846114950556018801b0bb205a417e848315260e44172825705ee50340aa41698062099c134874d019a068417e848304d6034c0b4815484d75034a3682dc84d300c406681a104ce070457285631609099e01891a703360d72132c35d04a21ec456c42638482096e1e183bb172909060e0824083bb17fc0ee838c84830f0c1dd8c00846f17042df8a9c84531fac2d69346842f0904b1641c18efa00c41ae81c1033600c410b84251591085e10b82fd00621df434d819700621df417e924d1e8907060cc81c105fa00c40d083591e3e00c40d0877d00622b3c92684251e89085e0cb803103420d6478f41c186b217641e18217006222e4a3588ff112e1d7439f8785045216ac3588753038108a617e84f0842f17648ec8199806203320b7cac9007a2a72018d12f006105561d68cdb000101ee20587470dc21d7433488152cb20f740b740738ede31fa018c21700e65f54bc4807b04c6171c018822902aa054483391490c1a27bca8483c30e0d05560aa8aed154e292c0cc905107860e7427388a3115a2a4c50b9037105a1f74af289a515e908a6b52810502a22bb4525819915ae2ae482883c32fad01ce0398cb082a300f412d407380f65f54bc485c71f1e00c4a4d841f02aa4cec03981570c0e05420aac269159101ce0058f8f2c565f54039868b046e034c9da81ba80e700c43a697a11c0e08a435189ef00e64f7487582f7019e0f2c72f407382aa2fe403942638b8e06e6018800e80f7171c018800f2faa171cbc486d70f6e1c94832807b0f7a0ea4bd082630372094a131d7d50b8e5e2436b87b70e4a419403d85c70dae1edc3de83a92f422bf40dcc533067901ee36b87bd07525e843db8031153a29cc562892512522b2c19e807b0371085e10b97891559085e58097d515e6171c018800f007a120c56784852292451c1c780650dae29441658829042e093c17b425b955a018c51e425985b20aba12ac105048309041114253807a2aa20b2c3930eba43c447e905b2572240441982bf26b605945fe424f80ce211c2d8424d834203347a442478ede0ce431f88e10d6506be0148023185206ba122c76f0ca102a6017847d0b8a1b64054966284873e3c005868884831ccc17a810d0fdd014e00f8b1300a508de38e82371ffe14fc73c42378a7608da11fc0e32af2363211ec23d0be63d3211ec18702ea3a9211bc5391cdd07460e885f704c508be0d0866a845b16b4320422980622022111c77b18a5087e1ca87390f46) (q (ReplayFast.packedGroup 6 0x440c54c88f3116659f454886f30ee223c42ee8bf11511016654980310036010401e819480832a5458680410802055454c8a930aa60f5a020ca93161a2a643708a950eba055435e87390062006cbe785df1d8e0e3c03d81bf001e0bac2f4810f151d00c654980411532043402c8041153200c454a854b0afe174c01090208063010454c8769021a06cc2f1833d02aa120c3eb81af06d20edc06681f5147603d40188a8509fe17040ef41b383920552086c155036604340e4c743151106ce0aa86bd152504365498a870bae010454c810d152a1da419e8155151216fc82997af11e615d445397810f2504365438041153205540868a8510f613da086ca870bae04342f180db880215fc06681a101b5043623e81550e72178c86d85bb15121094bd78a928083055454487430bc607f402084010ca62a4a020c041152a0cf40aa854105d6039a020c1550bc61d7454481fd084a2a4c35e87c303ce01042008553150d03ce0df800f071e06cc20393b7021a0f4c0e482f7072a2a1c05c82c7001a592c16f94bb01e60e146fc80210aba08720d9c1b3072a1d7408681bf001e0bac35e8005071e2a1c10283d70bd219743f4820a840b440c111840080f708140df800f071e095c04d814302a604341b1812d00f62c340d9425784ae00f41ca8a8484af0e540df800f000a0e3c1758a8515122ddcb5f8bcf11e623c44758a8f114e222444b903704c210042a98257172213dc20b965b147509869b989fb2c6d095e54c875d0dc243c444b87390aa631c49de41bf85fa06fa0f3c75d04ae2a22047c135028e198c0aa83bd141a075c03888ff112e01cc17b80e105d61d7c05881530e7a479489396b50f02023c0f383570aea2f14a5186568443241c47e83990afa45a482c414b82962b3a0eac221078e1bbc3e340d981fe086c0004069826a0e7c007838f05d607540d983a114a2152411590c700d20f3417b4069960201a415e8af3160a04d414080d90dca56b487182df080a2d5cadc80f30b7627442638aac84bf2c1456e825f11e2225c893819f00d22c0212fcb05026a25a48f18a51033e2bca12ecb05026a097454c8b5105ee0efc00f800f2e7e2c0212ec00106e2007c090419f960a04d4567819f001e15243f48a990cba449c46e87db09662c020cfcb05159e15ec3b08135033e2c0212dc65f168243e42c342578e8617542df867484230844128c121000109067838ed502ee38da11cc769046508d674981851bc908be11892a080a3014400d41bf837e0e7c0aa422984c203fa0acc46f02b201f2112c7970d0e1e4a0d5c25f04e206aa07cc2ed053501361d1804c8013002407c421b801235fa0a5c0090295038600480e08137002404d421180121c32102c0090409082e004820a83f300240fc41fd801213120fbc00904d907ce0048d7c83d300241c441d1801225f20e0c0090c79022e004808a8373002485c41b3801208920d6c00925c9069600491ec833300244a7418b80120eca0bac009160505a60048a4e82c7002456d415580122a5a0a9c0091599051e0048af882870024555413b80122bfa09cc00912a504d60048b06825b0024578412b80121d62094c0d72339048600483b0823b00242e640c7867e031c0ba81811dc9045635281db157d044e19c81471af504360048e3a802b2c4c0049223021a451435786a32522483c3b9885b003e25f47c7964b00e65d1c00a827a821b180c628410785ca1e7c47f88fd11aa1f6c34740ff80120ed207bc2f3079a0d3a069c74507820c7a053c0090ef6007caed85270252029c83384312092020407b8ff30c0604d42b688ab0256078cb1487311942003406982f704362604163872f24d103de053906701024124241801f078628b41c280cf182a03dc383812d274224ec32695a3183503de004897d0202000467f8d7f04ba4362067c4eb0ac23012053c0a72bb602b654d803d1571029e26485e1014e1dec2938569003e04a4aed953f24d205ba053c0090dda178426495db0786026c2ca8575003e576c16d87cb11fe23f444b87db014e48644f987aa814f19b4007875d207d029600f800e8133002455e408d811a0df40084073801206b2037cc1d2c5901669078400809741c43e440498096011c2ac403780b207ca018c6f905c100ae177842a80130294004802b006205542eb85d908ce2afa018c031019e029400485d70bb200dc633819b15f900de052802b006203340d0806f00120704bbe8517164a3d02015c02b006203340d0806f0f4a03fc0e085a104c900ae0528031019a0684004803700564bac04c402b8012029401b802b0062068406680a7009208d491787b500e602b40b54073806203340d081f300e502b63a68246806f00c401b85d30bae066c62140a780624b6401b8f2a80931d3490b80a50062068400485170cd6012409d8c0a814b00c400d406f803e02940028775080e0bac29780a725b20d940379227048e0d440f48b6e814f029401881a1019a06e41ae40a5806203340d08009003e00dcb9c80310133145c039c1f71e7d01be3b494ed185e1862028c5d7173d00de58b85ee805700c40d08037001200ac9758051050a145c0cc8f4080a300ac1db978a806f00ac1db90552e42034a015c02b076e002401b87250e5601bc03986ad00a240a425040738062068401580370a4e00c41ae85a10012) (ReplayFast.packedGroup 6 0x5c0ba803b0802177c98e88ff0086051c3bc805705ee1bdc5f8815280af1d741de86ef24aa059447f88fd02d2225c82d950300ad01f617b81652a0605a402bc00f00fa1fa2021c135077a05d40968043028e449433088ff112e015a021c175026a0ef42ef931d11fe225c021807d8cba015e893815280874ed40e0403b8076006c0098041814e04d201dc017042201cc0098175026a1d7409d807111fe225c02c840101fa04b43f4865d23ca054a00bc0170036004c018819b027500c601580e1002e006c009813500e600ac1de81ff0eca17443e489011066229c5c6813b0cba509c0a180310132311401d82f6806313ec2e8828913b21aec0a388ed0259005e01580e1002e10042ca92ee802f004c00b813b006204d403888ff111224044538833236201cc01580e10dc21b6409d92ef171a16742cf865d02a6149401d82f7044e0aa4020812d039607343a580ab04f101062ba876f0d761d1c5e486250e0606dc20284f516de04442a182968077010cb1e81d70d76276c0964031802604ec01586590061005e0098017026a469c04d40178026050c015815301c204ec0398071120246c43b78b8d2cbe197400b4031a5de038200bd1af0259004e00b80131602004c07380170082132401d8031003601cc015803d155a2b3c3a184b311e2223430f82f72bb65c8c20081db15f6277c401401380761da4018801b276e039c002807306ca0bac9778b8d048e0d442cf82390026368c0744017808200ac1de8017001e17841104017802e001402086ed00560ef401d807315921d0c3b782eb00ae01dc632876518a6100202bc8ed0fd2276c34e8af4802f0104376802b077a132401d8073072a1af400b80710d3216ec48088fd042a22cc45387db23c612cc32d870f02de2b1436c81cb11da4afc3f481cd0cfa2b1c864865d141a191cb548b6303ae482415e84f52bde09e405580bf11ce01f2020c02b0082015c55c807111fa1f6c2598aae80af00ac02083bd0062006c1ca8057001e0a341728745063a0b2420087632ef62bd202bc03b0ede0104039802b072a00141758c5308021d9402b82f70d2e01fcbef89f70b76056cafc40578ab614b424182eb0dfa57fc0d5804d00ae177c0ad83e680ff0e5437781d513c623ac38787aa80ef1af40c14041807600c400d807300560e5403b91a700822c0413e82f70dfa1dbc01580e1171a4bbc1b282eb0cba16742cf82a9095208cc4a28af280ef2ae455f865925de0942020c5bb0ede00ac8d390652d4a0384000814b0e4a1ccc0f883650db207dcb2e403b80560e54044803b00ee0ef41fb8ab900560e5404480770eba0ef423a821f05ca003c1fb87390062006c03986ed08ee4a0447f86c9112e5b440208ac880ef00ac1ca80010242007c03b802b072a01fc039403b807601cc01583950116447c0008121003e01fa045c08900e600ec0158395077a11d41fb875d043e0b9400786fd044e312c620801f154e1b4c564840118d62bb2044c02b00ee2c1457e807111fa1f6c2598aca80ef447c01dc031003600ec948808900e600ac1ca80010242022c3f492bf000a412c1ec80770eea0bac63f8090811707343f4800525221b4c9db80150cae076431d80c2811300ec17b8073047600ac94881bb01120cb4462956c81130e5457a8afd128e02245764059803e084201dc02b05ee01cc11d839500762564582800102420164579808915f6097403fc25f159d01660cf81fe807701cc01582f707720e5434b81d511b600ec475932b0b76262c39c84750eba041c00797df02b6041420080410d7a2b22020c6c30d7a449c32e87e915d900ee015839505ee1a5c35e8afc806300c401580dd0076178c0668041034201cc624811d1e91010601d8073189208da01dc6bd00e600ac1ca80e70bea0bdc113803b00820ef41fb801700e2170447e8aa90fb6478c55186d311da1fa46208aa50cba0c8405640418bc62ab4045803d262e120c2cc88f115e6222412d8afb146a10048188ace807701cc2f1819703420b7462280511e9900c62f1802b072a0eec0cb8031159216fc9bd88eb11ea42142d293290802149c0d6815b2646048a018cafd0bc600ac1ca80010242007c06d402b808200ac54c87690062006c052815500fe0164543833d152600f43718021150a1e4c1c285150a26197427a829f001e0e7c65b402b80821dbc54980b100b22a1c052840102aa176c3b286ed0062006c020807f00760cf435e803d051a018c542800f14760bac54487431d8e0e3caba923d065600ac08180a8816305540208a93051a0d9400740a582aa00c400d8041067a01fc01d825480ff0104018801b02aa0294030800b1f1e01fc54c92ef15260a3400740a580b22a1c020833d02aa002c7c7807f1532242c37685e10f963fd403988fd07aa1f6c3b78247152645543aa803d001e2a1417592ef06ca2e3459688252d1a3df47bd84a880ff010419e876924521d5417b837915250166020833d234e2a6403f8401014a01640398f8f0432177c7fa824507aa092cac48337016101660528031003601641c240a580fe0164018801b0082055403090652be65a9404b852f2f8901fe02091a715320554549807b851a029202cc031003601048d38a99152605542868a8500fe2a22020c041150e00c400d815515262a5439c80f30cb623ac81b80590802)))) (q (q (ReplayFast.packedGroup 6 0x460098001090601b41e682f300a602b4792964b005a074404790632d4a1cac04082b306a200440a095f5048502b632b88830571004622a8c4702f63872000c01300022dc403683cd076e014c00782f70036193c0088069960a5cfc09a401197a223fc44b828d208205d2000d049034201b4029822b00fa301400d908f0002149c07680cf0cd500060368b71034201f4602833906fa0004029801100d20384007801b060a176473f407d86fa305406a406d8456417c1c782f3071a2dc4029800f00da046c17b8b510026211c03380b10b6216ec03e8b05026a2bec16b873f06b2044c995407d8f42177c2f085d9003647fc056807d0dfa2b640b18931125a051456a411b8502494cad1947b183501b65b880530456417c179806d071902c60078b51002602c4582813515f60b5c39f83591a8a044e3af8cc0816302c40ba81470e7e0d6431440b18dc21af4058406d871e0bcc48d8f251f1e002c0d08113077e0bdc009824f0b7618142e28731007a02b404d825300da2ab2089c91b0236003c7fa8e211cda3edc0c283071d7e3d7464e92071376063c09186310445014e1d28053011b023465c9629029e2582046c3a500264154157405380a60e941159655218e0404602833927862582029c22b074a431cb2a808d0022415402994cf0226301209dce1d003a061c091c79d002503b6076950f2f1904866168012822b3fd40be8e368223018c0b4410f89e62eb4274410d850215cc1bc4107859658ac006407da0aa1dec29384830d6201f42cc812a820b0fc418283ee820713ec3d640fd85e607a207cc4fb0bae135a07ac6070449014e1d2805281570e9407c407f85a6078203bc0430cb5004e564801300fe285a009c0130bc606840cb813b0b7e1d0c02187ab11ea16942fe84f50c5617ea024c5d30155004e0098ad70092030c009800906e2285c580813b0e86010c1e1914311fe23f444687db251a2ddc3d587a901ea2a9c2dd86b900ee3114b9182070a922bd42218bf31006109c29d83cd1cd5012617b804900ff0dc4004404980262b5c0618b0107961e6447e87db02762ddc024801b01162a9a024ca17157202e40618b0107961e6447e87db02762ddc292874315721d941e5879911fe2234024890510be240443f88330dde04ec4a180430aae3b1c34a8693259e01fc1a640f5808a04ea045c5c5021e2172009c01301162c02009c13b16e2004a073c0e71c2503ce2ca81ea81d30c1c6fe40e79bd20c140b640e587f618d2070cf1f1f8213940b981011c29037e2a58c5f0b210376015881c81ab0404008401d8f36007205fc0e316a60302058c745285a3b1c3b18b5115ed028e93480e507bd005600a93b6812308340da4065801201940588cb90059019606181a1016201941d280ef0c0e028c05f859d0c2e16543018357231e03540e8809101b75a9408a40d586e23fd43ce8a1680cb068405f878f0c060d9403240bf82ae002c05f40a381620684301860708de028c3c88213145609fc0ac8319177635241ec868b0ef2597a061d3b7079e002205fc36f1f1e007c2d340b1816206842ca801f1e4902c62d1836501b102ae02186488153415462280fe814b08f438340919c6e3c1c0bb8b78811f001439281d10b7101165208043008a1d0c32d8a4a8117029c00d404581aa2944475903722860f0cbde9125008a022c0538a428117023c58f4045878623dc42f88f50b4a23ac408903711e222243a18043032e16fc1b5835b117e176404583ed07de16142c087c901be07ec38b82d12d6e20ec02287f8811f2c7451a8b268117065c2df85d90bf901fe16182c500fe136a022d5ab008a0632044ced1204605ec781407f8896461203ec18b12be03fa035c0ff00af010c0004053845622d40f781c30f0d010e004839f071e003c021965502ba03e43958641073e002400780430a9201ac577805700a6450c48088a7071e59540ae80f90e5641544ea82f715d65ab4576406b871e00241cf800f0086015c02991430d8659540ae80f90a922404453872b00d641544ea82f7037658f2035c38f00120e7c007804305d6015c02991432caa057407c8afd12b61de457a4057871e59540ae80f90eea015c034800d16020b1cb2b82f680af0e3cb2a815d01f21cac320405380860e7c007801f075e2b5a021c009071e071a01dc03b1dc237d40bf8f4680772484035402bacaa0e3c00d80430bb200ec98f82f7005616fc06681bd148100ee00d85d9034a05a401d89d280870bb40028053008604d2029c38f263e006c0d0965505ee014c2df80cd14820afc2c440538036595481a8a511482033410097c71485010e3ba87350a5e14b41e781dc8057006c01581a502d200ee5d892f6805722fc47e87db26f64d2452040178d7a1aec096400980560024009803b0132014c2009291028e109c20083690bba11148074009842207fc00d80130076005c02180090259010e0158013002e05d401d809900e615fc2e78043028e1dc4379854b000a1b4c95f813b0136008427d8c69202a12b4252847080871d840f6812d0fd2197424786e911661c44b89403b961a00ae009801702ea00ac09a83bd0076100402185df263a23fc47e889720b6015c373807d00260a0409d80570c8600ac0098135077a005c0ba803b0802177c98e89011166023cb3e809880af00ac0098135077a) (q (ReplayFast.packedGroup 6 0xf34108966500e600a4220400b810200dc3019207216a002c043834b0d1202cc09d403780aa54240524035805600ce00f80068057000c0158033171900ae01a8037002616b4015859f090603cc10893152a461dbc355878f0b3603dc0e88211001e096403e80e6806f00dc015860e806f00cc01a80810f9e41941b387be806700d42ce859f006e084401d8081006657cc057403b890600ac07980350f1a1e242cf8037042231fc30785ad177a0e0c0524037806a548c0158037045a183a01bc03501021f3c8328733168d00d601586568067144441e8c83012100ae015803b042100ae8d3802b0082000c01985ad0056481c32080368067000c019815d090657cc83290672af61f14392872b01ea1e4c01c8034806716543018032805700ac2ca8061006757cc0194035897a03dca3d402b802600ec00191a700163e3c01a8357231e00ac00782f701de474a01ac2f30ede120c3cd958914521a1451a89670dea481c01a810e8077000c00f92070006573c00296ef234e120c3b7864127f648ec07a81af0a5a0df40f997c500665bb41ea8227097900de01b8002807301943044037ab9e1dbcb7791a7042204d40b181531f1e022c17985df01a2004c088802d00ca49a2016c2110ede1f9407b81d1005900d63b7835101ee0502019c0c502ae4f7404b402b8e62020402e9064805357fc3bc802701260132013c2270dee5c8caee81a3276a10cc03f83fd0d1500960048063051a003c1d280448047041c02240198d7a040a003c03b0421000e0138019000e05ec0c0802303c63afc00c800702f6009c005802b006602040118c1503c6345c071819d024a463c3018f8f297600347678e451d963ac40fd8003007e3b12011c019000e05ec0bf8dd9004a009c01580330c06002c00c8007030205ec0bf93c328d2008c014810902164bbc3b78a29001e38846e1960703a6289a012c027005600540124023804e05240ce80cb2c524f0c01580330c06020400c8007030205ec0bf8023064a388405a8e311b86003417e833908ae00d409f96bb1c2a201c0fd902e8067009c0058f8f0032001c0bd817f005600e40198119137618242ca820f004500ce003852301b5008e108800b1e4a000407f821b1b924f5c70893c3039e36fc074800e803b01140b440078056009c00e80c3000e0024a3b884f004a51a41a3931f0052008c085804d20c601440094025a8ee412405381b0803b009c00c800900de0452003c00700323b540bc8ff4800f0904013800b2976007400c8027182a038c0ce8125010600cc023918f1a2e18bc00594bb0aea00ac2f186091f82003473f8ed5011200dc0fd80d70a7602840038117198a401c072900e803b00640138c1501c606740928083008e463c68b862f004a15d40158081001a007473f8ed501f63f040fd80d7006615d480c8e7f08ae543409481330476028a023c047004e002c7c7802b20422cb43a585950df6038c02987890f1a0acc120405388aa004a023d021004e055c0ce80e31f1e002c37d8065104a006408a824100da4f0c034800101fe092200cc0191e0d00fea3b89568073023c0134019804e3e3c005803902921f4cb1489bb03c64f0c01585e31bca0c9477e8e49001a014c6cb8189099e00d477a8339068a3bbc7748171027a0a1c00c84510176080c7738ef700b61ff201cc235004e00ac02f8603010200fc0058c1501c6345c8c794bb033a04c477f800d1d26365c7778efd1c92153c023812703f600e2047c0e30975017e02f80c3003e036a02fc21100be4c7c04781851d25023e01380132c960bdc1638dda80bf0844179931f004e038c8c780c1033a02540ab838b01fe0004ac4805e807f00fc07e8210807f009c01f918f21861cac02f406fa63e02fa02fd063047d014e77e81210019009e01580270cad00be1e68008804f00ac017816702d601a41088053005e05ac075802f02ce05ac03482110056171402f80271106026a034c14d00d101b60a6821100d30014107834718fd017e017816b0056083c029c5950077000406c402f80120824015802f00a61654000803a80a7014c01580810c19014e017802b145a000410483850077083c179856101fe014c1c5402f841200ec01782110056183c02a962d263e042c83188c0807700ac040911b0b6900be017802b0b6a446c307402f841200ac02a800500de0d1c063402b805e16e4297852700be04bc00485b90e561c9440e802b01fe47c4000402f834208240348009109e1224017848308fa207c98f8345019206d403680dd103e06841a2931f103a08a408e81ad007658b400d855f05ed01b623e8439241a05ac0d6812f00d3042c0fc40538d5e1ad411782310d5213a201fc03f013d014601e809b05ee2ab4069800e8023026c1468aac8003004c0088b71000201b41e68965076e014c00782f7003601440478069187e2f4437f8901106621fc04c80b901f213ec34f869309b20a54144842103ae1974b4b4099851a0262058d64b055d0046000806d079a014c0588010819f542432b40b1876e17140474011800201b41e683b700a60044a3b808f801e0bdc04d973f04a50046af9800100da0f341be924102ba02bc008802d0cae085c602402dac9600b2008c72523fe0714095400180da0bcc00084830116004486d822320920204047812b00fa05740af81c503c9) (ReplayFast.packedGroup 4 0x340c895092b4625ea00cc01100122dc4003800b00322b3c3a180770ede07a484981d700d623cc4598b5115f61b7c3b380df2216155432e8af3157e33b43698639188a034200cc01100122dc40058adc802b00440048b710036193c005801b00122dc40248ace8003044400080088023004400a8135000a006c002837a802b2dc402c40118d7a001400d80c300b201ec56781b927e2010c47b885f003e033412687270032047417b80a9157d002e0128056800b004c002800b00620052002c00b0422001400a8011276e008401489ec8017000c0ae8b71004e3e3c0089207002a002c01991ff0b8a1c9439580f5005600e4ab880ab005900ce01e815101362ab41468025011a003a014c003004e42d419980f10b5a00e200ac009000200548ff806704b100560008b7100160542008c027003e576c00a800b001e00f40084027804e00a42ca8656805300cc013c027034e004a013c013004e002c00192410052415400440298016009c9c58003191a48c403a8029005747fc2e2804f0f16131a014c03d013600945564027980a033c001400b801600d40158013016202b2005c6fd006a120c00580790a1e2c8439893dd0709002e37e802b0006002caf99065049e14bc10897c502c202740138072801700ac009800301021cc449d80bd0016))) (q (ReplayFast.packedGroup 3 0x24044538163000e003c1e682f72e1e00043b782c7001a490c08f964b00c60f0c3b285df0dc21e840cc81390c2a00141c78d2522fe012c61881371a52064c0428cdd28450016001801100122dc409a800100e2001c007876f079a0bdc163800d2486047cb2582f3120a217c088822b07860e2c080931502da041400280cc800f00245b88003026a01c448088a7000204442a48017005e0bdc4ce963c8007002402b800706fa000a003c00905e600440048007253e096400e802304620b2c1c6800d0d064e7498a870b12f5001e008800916e2002c567874300ee23dc42f8043002a001c0f4801905ee06a416397ab021a) (q (ReplayFast.packedGroup 2 0xc0b181350bbe0f0c7fa801100122dc4001813500e2240445388330786000437083cd0ede0bdc163800d2c960014b1e8695002e0a443a780b70c7e3012002c0110012000c5b88135079a0bdc163800d2c9600043b78111000e005c002812c800f1d3c0e5863f2f463012002c01100122dc4001813500e2) (ReplayFast.packedGroup 0 0x4c008800916e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36800 : (runProg 6 (evenMask 217) (s36800,get4 s36800 0) p36800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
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
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h32 h64 h78 h79 h91 h96 h106 h109 h111 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s36800 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3412,(R (R Z7811 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R u68 Z999 68),Z4596,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u65 Z1698 65),Z5585,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2491,Z6964,Z2491,Z2491⟩⟩,⟨⟨(R u1 Z176 1),Z3686,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1129,(R (R Z4797 u14 14) u78 78),Z1129,Z1129⟩,⟨(R u117 Z1909 117),Z5799,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2713 u120 120),(R (R Z7172 u64 64) u128 128),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u65 Z418 65),Z3884,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1296,(R (R (R Z4900 u14 14) u78 78) u120 120),Z1296,Z1296⟩,⟨Z2046,Z6226,Z2046,Z2046⟩,⟨Z2878,(R Z7392 u111 111),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z721 15),Z4190,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1481,(R Z5303 u120 120),Z1481,Z1481⟩,⟨Z2253,(R (R Z6686 u64 64) u128 128),Z2253,Z2253⟩,⟨(R Z3073 u64 64),Z7633,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3501,(R (R (R Z7847 u64 64) u111 111) u128 128),(R u65 Z26 65)⟩,⟨(R u53 Z1038 53),Z4676,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1765,Z5691,Z1765,Z1765⟩,⟨Z2560,(R (R Z7008 u64 64) u128 128),Z2560,Z2560⟩⟩,⟨⟨(R Z249 u14 14),Z3763,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1163,(R (R Z4842 u14 14) u78 78),Z1163,Z1163⟩,⟨Z1949,Z5844,Z1949,Z1949⟩,⟨(R u53 Z2736 53),(R Z7199 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4006 u14 14) u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1329,Z5163,Z1329,Z1329⟩,⟨(R Z2082 u120 120),Z6358,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2930 121),Z7444,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z4274 u106 106),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1515 32),(R Z5369 u120 120),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2289 u106 106),Z6821,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7673,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3564,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1081,(R (R (R Z4758 u14 14) u78 78) u106 106),Z1081,Z1081⟩,⟨Z1815,Z5720,Z1815,Z1815⟩,⟨Z2611,Z7048,Z2611,Z2611⟩⟩,⟨⟨(R Z328 u79 79),Z3823,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1186,(R (R (R Z4859 u14 14) u78 78) u106 106),Z1186,Z1186⟩,⟨Z1973,Z5866,Z1973,Z1973⟩,⟨(R u53 Z2757 53),Z7266,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4032 u14 14) u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1379 91),Z5228,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2157,Z6470,Z2157,Z2157⟩,⟨(R u57 Z2951 57),(R (R Z7478 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z891,Z4414,Z891,Z891⟩,⟨(R u32 Z1562 32),Z5410,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2362,(R Z6898 u111 111),Z2362,Z2362⟩,⟨Z3211,(R (R (R Z7731 u64 64) u111 111) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3620,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1113,(R (R Z4778 u14 14) u78 78),Z1113,Z1113⟩,⟨(R u68 Z1853 68),(R Z5748 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2668,Z7112,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z361 68),Z3861,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z4884 u14 14) u78 78),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2010,Z6094,Z2010,Z2010⟩,⟨(R u53 Z2808 53),Z7303,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4142,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u91 Z1422 91),(R Z5270 u106 106),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2224,Z6634,Z2224,Z2224⟩,⟨(R u57 Z3002 57),Z7542,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u91 Z948 91),(R Z4538 u120 120),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u32 Z1614 32),(R Z5550 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u15 Z2421 15),Z6928,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3341,(R (R Z7768 u64 64) u128 128),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3418,(R (R Z7817 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u68 Z1008 68),Z4614,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1726,Z5658,Z1726,Z1726⟩,⟨(R (R Z2501 u111 111) u128 128),Z6974,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩⟩,⟨⟨(R u1 Z193 1),Z3710,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1137,(R (R (R Z4816 u14 14) u78 78) u106 106),Z1137,Z1137⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5808,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R Z2717 u120 120),Z7181,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u65 Z427 65),Z3955,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1305,Z5057,Z1305,Z1305⟩,⟨Z2055,Z6246,Z2055,Z2055⟩,⟨(R Z2883 u64 64),(R (R Z7397 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u15 Z725 15),Z4210,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R Z1496 u125 125),(R Z5309 u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2258,(R (R Z6710 u64 64) u128 128),Z2258,Z2258⟩,⟨Z3086,Z7643,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3530,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1056 117),Z4686,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1787,Z5695,Z1787,Z1787⟩,⟨Z2585,(R (R Z7021 u64 64) u128 128),Z2585,Z2585⟩⟩,⟨⟨Z264,Z3780,Z264,Z264⟩,⟨Z1169,(R (R Z4846 u14 14) u78 78),Z1169,Z1169⟩,⟨Z1957,(R Z5849 u120 120),Z1957,Z1957⟩,⟨(R u117 Z2741 117),(R Z7224 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z523,(R (R (R Z4011 u14 14) u78 78) u106 106),Z523,Z523⟩,⟨Z1336,(R Z5174 u120 120),Z1336,Z1336⟩,⟨(R u121 Z2123 121),Z6378,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2936 121),Z7455,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4291,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1535,(R Z5379 u106 106),Z1535,Z1535⟩,⟨Z2293,(R (R Z6838 u64 64) u128 128),Z2293,Z2293⟩,⟨(R Z3180 u64 64),(R (R Z7681 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3585,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1090,(R (R Z4763 u14 14) u78 78),Z1090,Z1090⟩,⟨(R u4 Z1822 4),Z5724,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2635,(R (R Z7067 u64 64) u128 128),Z2635,Z2635⟩⟩,⟨⟨(R Z333 u79 79),Z3829,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u32 Z1196 32),(R (R (R (R Z4864 u14 14) u78 78) u106 106) u120 120),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1977,Z5958,Z1977,Z1977⟩,⟨(R u53 Z2761 53),(R Z7280 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4037 u14 14) u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1387 91),Z5247,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2162,Z6526,Z2162,Z2162⟩,⟨(R u57 Z2955 57),(R (R Z7485 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z901,Z4486,Z901,Z901⟩,⟨(R u15 Z1569 15),Z5525,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u109 Z2382 109),Z6907,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R Z3234 u64 64),(R (R Z7740 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3642,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1117,(R (R Z4782 u14 14) u78 78),Z1117,Z1117⟩,⟨(R u68 Z1860 68),(R (R Z5757 u106 106) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2677,(R (R Z7136 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u68 Z371 68),Z3868,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1254 57),(R (R Z4888 u14 14) u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2024 u111 111),Z6142,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u53 Z2818 53),(R (R Z7331 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u15 Z709 15),Z4154,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u91 Z1430 91),Z5278,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2236 u111 111),Z6654,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z3026 121),(R (R (R Z7565 u64 64) u111 111) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z966,Z4551,Z966,Z966⟩,⟨(R u32 Z1623 32),Z5556,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2458,Z6935,Z2458,Z2458⟩,⟨Z3355,(R Z7779 u111 111),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3460,(R (R Z7832 u64 64) u128 128),(R u1 Z17 1)⟩,⟨(R u68 Z1015 68),Z4650,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1738,Z5662,Z1738,Z1738⟩,⟨(R (R Z2505 u111 111) u128 128),Z6982,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z208 65),Z3726,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1153,(R (R Z4821 u14 14) u78 78),Z1153,Z1153⟩,⟨Z1935,(R Z5812 u120 120),Z1935,Z1935⟩,⟨(R u53 Z2723 53),Z7186,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z440,(R (R Z3984 u14 14) u78 78),Z440,Z440⟩,⟨Z1315,Z5066,Z1315,Z1315⟩,⟨Z2065,Z6286,Z2065,Z2065⟩,⟨(R u57 Z2917 57),(R (R Z7422 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z758,Z4218,Z758,Z758⟩,⟨(R u32 Z1501 32),Z5333,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2268,(R (R Z6747 u64 64) u128 128),Z2268,Z2268⟩,⟨Z3098,Z7658,Z3098,Z3098⟩⟩⟩,⟨⟨⟨Z35,Z3538,Z35,Z35⟩,⟨(R u117 Z1064 117),Z4707,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1796,(R Z5702 u120 120),Z1796,Z1796⟩,⟨Z2601,(R (R Z7030 u64 64) u128 128),Z2601,Z2601⟩⟩,⟨⟨Z277,Z3787,Z277,Z277⟩,⟨Z1176,(R (R Z4850 u14 14) u78 78),Z1176,Z1176⟩,⟨Z1963,Z5856,Z1963,Z1963⟩,⟨(R u117 Z2747 117),(R (R Z7247 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z546,(R (R Z4015 u14 14) u78 78),Z546,Z546⟩,⟨Z1340,(R Z5183 u120 120),Z1340,Z1340⟩,⟨Z2138,Z6406,Z2138,Z2138⟩,⟨(R u121 Z2943 121),Z7466,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4308,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5397,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R Z6877 u64 64) u128 128),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨(R Z3184 u64 64),Z7692,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3594,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1100,(R (R Z4767 u14 14) u78 78),Z1100,Z1100⟩,⟨(R u4 Z1831 4),Z5736,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2649,(R (R Z7081 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨(R u4 Z340 4),Z3833,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1205,(R (R Z4869 u14 14) u78 78),Z1205,Z1205⟩,⟨Z1995,Z6006,Z1995,Z1995⟩,⟨(R u117 Z2785 117),(R (R Z7289 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4042 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1391 91),Z5255,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2198,Z6546,Z2198,Z2198⟩,⟨(R u121 Z2976 121),Z7501,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z913,(R Z4499 u120 120),Z913,Z913⟩,⟨Z1594,Z5535,Z1594,Z1594⟩,⟨Z2407,Z6911,Z2407,Z2407⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7751 u111 111),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3663,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1121,(R (R Z4788 u14 14) u78 78),Z1121,Z1121⟩,⟨Z1871,(R Z5781 u106 106),Z1871,Z1871⟩,⟨Z2681,(R (R Z7151 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u68 Z378 68),Z3876,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1271 121),(R (R Z4892 u14 14) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2028 u111 111),(R (R Z6166 u64 64) u128 128),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2822 53),(R (R Z7361 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u15 Z713 15),Z4170,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1447,Z5284,Z1447,Z1447⟩,⟨(R Z2240 u111 111),Z6666,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z3036 121),(R (R Z7587 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z978 4),(R Z4566 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5567,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2465,Z6940,Z2465,Z2465⟩,⟨Z3373,(R (R Z7790 u64 64) u128 128),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,(R (R (R Z7841 u64 64) u111 111) u128 128),(R u65 Z22 65)⟩,⟨(R u53 Z1030 53),(R Z4660 u120 120),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1761,Z5673,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6998 u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z218 65),Z3758,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1158,(R (R Z4825 u14 14) u78 78),Z1158,Z1158⟩,⟨Z1945,(R Z5839 u120 120),Z1945,Z1945⟩,⟨(R u53 Z2728 53),Z7194,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z464,(R (R Z3988 u14 14) u78 78),Z464,Z464⟩,⟨Z1325,Z5127,Z1325,Z1325⟩,⟨Z2078,Z6330,Z2078,Z2078⟩,⟨(R u57 Z2922 57),(R Z7431 u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u32 Z777 32),Z4242,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1507,Z5356,Z1507,Z1507⟩,⟨Z2276,(R (R Z6792 u64 64) u128 128),Z2276,Z2276⟩,⟨Z3102,Z7663,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3546,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1070,(R (R Z4752 u14 14) u78 78),Z1070,Z1070⟩,⟨Z1805,(R Z5708 u106 106),Z1805,Z1805⟩,⟨Z2607,(R (R Z7036 u64 64) u128 128),Z2607,Z2607⟩⟩,⟨⟨(R u15 Z301 15),Z3801,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1180,(R (R (R Z4855 u14 14) u78 78) u120 120),Z1180,Z1180⟩,⟨Z1968,Z5861,Z1968,Z1968⟩,⟨Z2753,(R (R Z7256 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4027 u14 14) u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1373 91),(R Z5204 u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2147,Z6442,Z2147,Z2147⟩,⟨(R u57 Z2947 57),(R (R Z7473 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z879,Z4386,Z879,Z879⟩,⟨(R u32 Z1555 32),Z5403,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),Z6884,(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z7711 u64 64) u128 128),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3615,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1105,(R (R Z4773 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u4 Z1837 4),Z5744,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2663,(R (R Z7094 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R u4 Z347 4),Z3854,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z4873 u14 14) u78 78),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2002,Z6030,Z2002,Z2002⟩,⟨(R u117 Z2789 117),Z7295,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4047 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1407 32),Z5265,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2215,Z6594,Z2215,Z2215⟩,⟨(R Z2998 u106 106),(R (R Z7521 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z924,Z4518,Z924,Z924⟩,⟨(R u32 Z1608 32),Z5541,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u15 Z2411 15),(R (R Z6916 u64 64) u128 128),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3317,(R Z7760 u111 111),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3677,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1125,(R (R Z4793 u14 14) u78 78),Z1125,Z1125⟩,⟨(R u117 Z1900 117),(R Z5786 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2696,Z7165,Z2696,Z2696⟩⟩,⟨⟨(R u1 Z389 1),Z3880,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R (R Z4896 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2033,Z6206,Z2033,Z2033⟩,⟨(R u117 Z2846 117),(R Z7380 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u15 Z717 15),Z4178,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1472,Z5297,Z1472,Z1472⟩,⟨Z2244,Z6674,Z2244,Z2244⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7618,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u4 Z986 4),(R Z4579 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u1 Z1666 1),(R Z5573 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2475 u64 64),(R (R Z6945 u64 64) u128 128),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3380,(R (R Z7802 u64 64) u128 128),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3413,Z7813,(R u1 Z8 1)⟩,⟨(R u68 Z1002 68),Z4602,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u65 Z1700 65),Z5654,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2493,(R (R Z6970 u64 64) u128 128),Z2493,Z2493⟩⟩,⟨⟨(R u1 Z180 1),Z3690,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1130,(R (R Z4798 u14 14) u78 78),Z1130,Z1130⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5800,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R Z2714 u120 120),Z7176,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u65 Z421 65),Z3885,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1299,(R (R Z4901 u14 14) u78 78),Z1299,Z1299⟩,⟨Z2047,(R (R Z6230 u64 64) u128 128),Z2047,Z2047⟩,⟨(R Z2880 u64 64),(R (R Z7394 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u15 Z722 15),Z4198,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1485,Z5304,Z1485,Z1485⟩,⟨Z2254,Z6694,Z2254,Z2254⟩,⟨(R Z3074 u64 64),Z7635,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3505,(R (R (R Z7850 u64 64) u111 111) u128 128),(R u65 Z28 65)⟩,⟨(R u53 Z1039 53),(R Z4678 u120 120),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1776,Z5692,Z1776,Z1776⟩,⟨Z2576,Z7010,Z2576,Z2576⟩⟩,⟨⟨(R Z250 u14 14),Z3775,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1164,(R (R Z4843 u14 14) u78 78),Z1164,Z1164⟩,⟨Z1950,Z5846,Z1950,Z1950⟩,⟨(R u117 Z2737 117),Z7200,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4007 u14 14) u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1330,Z5164,Z1330,Z1330⟩,⟨Z2083,Z6362,Z2083,Z2083⟩,⟨(R u121 Z2932 121),Z7449,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z4275 u106 106),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1518,Z5371,Z1518,Z1518⟩,⟨(R Z2290 u106 106),Z6823,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7674,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨Z88,Z3566,Z88,Z88⟩,⟨Z1084,(R (R Z4759 u14 14) u78 78),Z1084,Z1084⟩,⟨Z1816,(R Z5721 u120 120),Z1816,Z1816⟩,⟨Z2613,(R Z7050 u111 111),Z2613,Z2613⟩⟩,⟨⟨(R Z329 u79 79),Z3826,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u32 Z1187 32),(R (R (R Z4861 u14 14) u78 78) u106 106),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1974,Z5867,Z1974,Z1974⟩,⟨(R u53 Z2758 53),(R Z7269 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4033 u14 14) u78 78) u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1381 91),(R Z5231 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2159,Z6486,Z2159,Z2159⟩,⟨(R u57 Z2952 57),(R Z7480 u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z895,Z4470,Z895,Z895⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z5413 u120 120),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2365,(R (R Z6900 u64 64) u128 128),Z2365,Z2365⟩,⟨Z3230,(R (R Z7732 u64 64) u128 128),Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3633,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1114,(R (R Z4779 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u68 Z1854 68),(R Z5749 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2671,Z7116,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z365 68),Z3862,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1235,(R (R (R Z4885 u14 14) u78 78) u120 120),Z1235,Z1235⟩,⟨Z2013,(R (R Z6098 u64 64) u128 128),Z2013,Z2013⟩,⟨(R u53 Z2809 53),Z7305,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u15 Z706 15),Z4143,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u91 Z1423 91),(R (R Z5273 u106 106) u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2225,(R Z6642 u111 111),Z2225,Z2225⟩,⟨(R u57 Z3010 57),(R (R Z7545 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u91 Z954 91),Z4542,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u32 Z1617 32),Z5552,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2454,(R Z6929 u111 111),Z2454,Z2454⟩,⟨Z3351,Z7770,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3420,(R (R Z7822 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u68 Z1010 68),Z4618,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1729,(R Z5659 u120 120),Z1729,Z1729⟩,⟨(R Z2502 u111 111),Z6976,(R Z2502 u111 111),(R Z2502 u111 111)⟩⟩,⟨⟨(R u65 Z202 65),Z3713,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1146,(R (R Z4817 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1924,Z5809,Z1924,Z1924⟩,⟨(R Z2718 u120 120),Z7182,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u65 Z428 65),Z3971,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1310,Z5061,Z1310,Z1310⟩,⟨Z2056,Z6266,Z2056,Z2056⟩,⟨(R Z2884 u64 64),(R (R Z7410 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u15 Z729 15),Z4211,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1498 u125 125),Z5310,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2264,Z6733,Z2264,Z2264⟩,⟨Z3088,(R (R Z7651 u64 64) u128 128),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1058 117),(R Z4694 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1788,Z5699,Z1788,Z1788⟩,⟨Z2598,Z7022,Z2598,Z2598⟩⟩,⟨⟨Z270,Z3782,Z270,Z270⟩,⟨Z1172,(R (R Z4847 u14 14) u78 78),Z1172,Z1172⟩,⟨Z1959,Z5850,Z1959,Z1959⟩,⟨(R u117 Z2742 117),(R Z7235 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u91 Z529 91),(R (R (R Z4012 u14 14) u78 78) u106 106),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1337,Z5176,Z1337,Z1337⟩,⟨(R u121 Z2125 121),Z6394,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2937 121),(R Z7458 u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4298 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1544,(R Z5381 u106 106),Z1544,Z1544⟩,⟨(R Z2294 u106 106),(R (R Z6847 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3181 u64 64),(R (R Z7684 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3589,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1093,(R (R (R Z4764 u14 14) u78 78) u120 120),Z1093,Z1093⟩,⟨(R u4 Z1825 4),Z5732,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2639,Z7071,Z2639,Z2639⟩⟩,⟨⟨Z334,Z3830,Z334,Z334⟩,⟨(R u32 Z1197 32),(R (R (R Z4865 u14 14) u78 78) u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1982,Z5974,Z1982,Z1982⟩,⟨(R u53 Z2762 53),(R (R Z7282 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4038 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1388 91),(R Z5248 u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2189,(R (R Z6529 u64 64) u128 128),Z2189,Z2189⟩,⟨(R u57 Z2956 57),(R Z7486 u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z903,Z4490,Z903,Z903⟩,⟨(R u15 Z1573 15),(R Z5528 u120 120),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2388,Z6908,Z2388,Z2388⟩,⟨(R Z3235 u64 64),Z7744,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3644,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1118,(R (R Z4783 u14 14) u78 78),Z1118,Z1118⟩,⟨(R u68 Z1862 68),(R Z5759 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2678,Z7138,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z372 68),Z3873,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4889 u14 14) u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2025 u111 111),Z6146,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2819 53),(R Z7340 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u15 Z710 15),Z4162,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1435,Z5279,Z1435,Z1435⟩,⟨(R Z2237 u111 111),Z6657,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z3027 121),(R (R Z7566 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z970,Z4552,Z970,Z970⟩,⟨(R (R u32 Z1628 32) u64 64),Z5557,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2459,Z6936,Z2459,Z2459⟩,⟨Z3357,(R (R Z7781 u64 64) u128 128),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3465,Z7833,(R u1 Z18 1)⟩,⟨(R u68 Z1016 68),Z4652,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1744,(R (R Z5668 u106 106) u120 120),Z1744,Z1744⟩,⟨(R Z2506 u128 128),(R Z6989 u111 111),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u65 Z212 65),Z3727,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1154,(R (R (R Z4822 u14 14) u78 78) u120 120),Z1154,Z1154⟩,⟨Z1937,(R Z5813 u120 120),Z1937,Z1937⟩,⟨(R u53 Z2724 53),(R (R Z7187 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z450,(R (R Z3985 u14 14) u78 78),Z450,Z450⟩,⟨Z1316,Z5081,Z1316,Z1316⟩,⟨Z2067,(R (R Z6290 u64 64) u128 128),Z2067,Z2067⟩,⟨(R u57 Z2918 57),Z7428,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4230,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u32 Z1502 32),Z5334,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2273,(R Z6761 u111 111),Z2273,Z2273⟩,⟨(R Z3099 u128 128),(R (R Z7659 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3540,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4714 u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1797,(R Z5703 u120 120),Z1797,Z1797⟩,⟨Z2602,(R Z7031 u111 111),Z2602,Z2602⟩⟩,⟨⟨(R Z279 u78 78),Z3789,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1177,(R (R Z4852 u14 14) u78 78),Z1177,Z1177⟩,⟨Z1964,(R Z5858 u120 120),Z1964,Z1964⟩,⟨(R u117 Z2748 117),Z7250,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4022 u14 14) u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1368 91),Z5184,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2140,Z6410,Z2140,Z2140⟩,⟨(R u121 Z2944 121),(R (R Z7467 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4374,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5399 u120 120),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R Z6880 u64 64) u128 128),(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨Z3203,(R (R Z7696 u64 64) u128 128),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3596,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1102,(R (R Z4768 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u4 Z1833 4),Z5737,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2658,Z7083,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z341 4),Z3835,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1209,(R (R Z4870 u14 14) u78 78),Z1209,Z1209⟩,⟨Z1998,Z6010,Z1998,Z1998⟩,⟨(R u117 Z2786 117),(R Z7290 u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4043 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1392 91),Z5256,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2207,Z6562,Z2207,Z2207⟩,⟨(R u121 Z2977 121),Z7502,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z914,Z4502,Z914,Z914⟩,⟨(R u91 Z1597 91),Z5536,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u15 Z2408 15),Z6912,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R Z7753 u64 64) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3671,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1122,(R (R (R Z4789 u14 14) u78 78) u106 106),Z1122,Z1122⟩,⟨(R u53 Z1874 53),(R (R Z5783 u106 106) u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2683,(R Z7155 u111 111),Z2683,Z2683⟩⟩,⟨⟨(R u68 Z379 68),Z3877,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4893 u14 14) u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2029 u111 111),Z6174,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2843 117),(R Z7367 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z714 15),Z4171,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1469,Z5292,Z1469,Z1469⟩,⟨(R Z2241 u111 111),(R (R Z6669 u64 64) u128 128),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z3037 121),(R (R Z7596 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z980 4),(R Z4570 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5568 u120 120),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2467,Z6941,Z2467,Z2467⟩,⟨Z3375,(R (R Z7793 u64 64) u128 128),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R (R Z7842 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u53 Z1032 53),Z4666,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1762 u106 106),Z5678,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7000 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z219 65),Z3759,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1160,(R (R Z4838 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1946,Z5841,Z1946,Z1946⟩,⟨(R u53 Z2729 53),Z7196,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z3994 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1326,Z5131,Z1326,Z1326⟩,⟨(R Z2079 u120 120),Z6342,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2927 57),(R (R Z7433 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u32 Z778 32),Z4246,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1509,(R Z5359 u120 120),Z1509,Z1509⟩,⟨Z2278,Z6794,Z2278,Z2278⟩,⟨(R Z3103 u128 128),(R Z7664 u111 111),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3547,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1076,(R (R Z4754 u14 14) u78 78),Z1076,Z1076⟩,⟨Z1808,(R (R Z5713 u106 106) u120 120),Z1808,Z1808⟩,⟨Z2608,Z7037,Z2608,Z2608⟩⟩,⟨⟨Z304,Z3803,Z304,Z304⟩,⟨Z1181,(R (R Z4856 u14 14) u78 78),Z1181,Z1181⟩,⟨Z1970,(R Z5863 u120 120),Z1970,Z1970⟩,⟨(R u53 Z2754 53),Z7259,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4028 u14 14) u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1374 91),Z5206,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2149,(R (R Z6446 u64 64) u128 128),Z2149,Z2149⟩,⟨(R u57 Z2948 57),Z7474,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z882,Z4398,Z882,Z882⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z5404 u120 120),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2348,Z6885,Z2348,Z2348⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R Z7722 u64 64) u128 128),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3616,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1107,(R (R (R Z4774 u14 14) u78 78) u106 106),Z1107,Z1107⟩,⟨(R u4 Z1838 4),Z5745,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2665,(R (R Z7106 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u4 Z351 4),Z3858,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1231 u120 120),(R (R Z4874 u14 14) u78 78),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2003,Z6038,Z2003,Z2003⟩,⟨(R Z2805 u120 120),Z7298,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z599,Z4122,Z599,Z599⟩,⟨(R u32 Z1412 32),Z5266,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2217,(R (R Z6598 u64 64) u128 128),Z2217,Z2217⟩,⟨Z2999,(R (R Z7530 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z938 u27 27),Z4520,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u32 Z1609 32),(R Z5542 u106 106),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2418,Z6920,Z2418,Z2418⟩,⟨Z3331,(R (R Z7762 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3680,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1126,(R (R Z4794 u14 14) u78 78),Z1126,Z1126⟩,⟨(R u117 Z1903 117),Z5796,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2700,Z7168,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z392 1),Z3881,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R (R Z4897 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2038,Z6210,Z2038,Z2038⟩,⟨(R u117 Z2847 117),(R Z7385 u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u15 Z718 15),Z4182,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1474,Z5298,Z1474,Z1474⟩,⟨Z2245,(R Z6678 u111 111),Z2245,Z2245⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7622 u64 64) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u4 Z987 4),(R Z4582 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u65 Z1689 65),(R Z5582 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2477 u64 64),Z6947,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3382,(R Z7805 u111 111),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3415,(R (R Z7814 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u68 Z1004 68),Z4610,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1712,Z5656,Z1712,Z1712⟩,⟨Z2495,Z6971,Z2495,Z2495⟩⟩,⟨⟨(R u1 Z181 1),Z3691,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1134,(R (R Z4814 u14 14) u78 78),Z1134,Z1134⟩,⟨(R u117 Z1913 117),Z5801,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2715 u120 120),Z7179,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u65 Z422 65),Z3886,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1300,(R (R Z4902 u14 14) u78 78),Z1300,Z1300⟩,⟨Z2050,Z6238,Z2050,Z2050⟩,⟨(R Z2881 u64 64),(R Z7395 u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u15 Z723 15),Z4206,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1487,Z5305,Z1487,Z1487⟩,⟨Z2255,(R (R Z6698 u64 64) u128 128),Z2255,Z2255⟩,⟨(R Z3075 u64 64),(R Z7640 u111 111),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3527,(R (R Z7851 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u53 Z1043 53),(R Z4679 u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1777,Z5693,Z1777,Z1777⟩,⟨Z2581,(R (R Z7015 u64 64) u128 128),Z2581,Z2581⟩⟩,⟨⟨Z251,Z3776,Z251,Z251⟩,⟨Z1165,(R (R Z4844 u14 14) u78 78),Z1165,Z1165⟩,⟨Z1951,(R Z5847 u120 120),Z1951,Z1951⟩,⟨(R u117 Z2738 117),(R (R Z7201 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z493,(R (R (R Z4009 u14 14) u78 78) u106 106),Z493,Z493⟩,⟨Z1334,Z5172,Z1334,Z1334⟩,⟨(R u57 Z2086 57),Z6366,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2933 121),(R Z7450 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4286,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1531,(R Z5376 u106 106),Z1531,Z1531⟩,⟨(R Z2291 u106 106),Z6825,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3158,(R (R Z7677 u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3568,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1087,(R (R Z4761 u14 14) u78 78),Z1087,Z1087⟩,⟨Z1817,Z5722,Z1817,Z1817⟩,⟨Z2623,(R (R Z7052 u64 64) u128 128),Z2623,Z2623⟩⟩,⟨⟨Z330,Z3827,Z330,Z330⟩,⟨(R u32 Z1190 32),(R (R (R Z4862 u14 14) u78 78) u106 106),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1975,(R Z5869 u120 120),Z1975,Z1975⟩,⟨(R u53 Z2759 53),(R (R Z7271 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4034 u14 14) u78 78) u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1384 91),Z5233,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2160,(R (R Z6490 u64 64) u128 128),Z2160,Z2160⟩,⟨(R u57 Z2953 57),(R (R Z7482 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z897,(R Z4474 u106 106),Z897,Z897⟩,⟨(R u15 Z1567 15),Z5521,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u109 Z2376 109),Z6901,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨(R Z3232 u64 64),Z7737,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3635,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1115,(R (R (R Z4780 u14 14) u78 78) u120 120),Z1115,Z1115⟩,⟨(R u68 Z1857 68),Z5750,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2672,(R (R Z7117 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨(R u68 Z366 68),Z3863,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1242 57),(R (R Z4886 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2016,Z6106,Z2016,Z2016⟩,⟨(R u53 Z2810 53),(R (R Z7306 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u15 Z707 15),Z4146,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u91 Z1424 91),(R Z5275 u106 106),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2230,Z6646,Z2230,Z2230⟩,⟨(R u57 Z3011 57),(R (R Z7556 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u91 Z958 91),Z4546,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u32 Z1618 32),Z5553,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2455,(R (R Z6931 u64 64) u128 128),Z2455,Z2455⟩,⟨Z3352,(R Z7773 u111 111),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3422,(R (R Z7826 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u68 Z1012 68),Z4619,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1734,Z5660,Z1734,Z1734⟩,⟨(R (R Z2503 u111 111) u128 128),Z6980,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z206 65),Z3719,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1150,(R (R Z4819 u14 14) u78 78),Z1150,Z1150⟩,⟨Z1928,Z5810,Z1928,Z1928⟩,⟨(R u53 Z2721 53),Z7184,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z3978 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1311,Z5062,Z1311,Z1311⟩,⟨Z2058,Z6270,Z2058,Z2058⟩,⟨(R Z2885 u64 64),Z7417,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u15 Z730 15),Z4212,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1499 u125 125),Z5328,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2266,Z6734,Z2266,Z2266⟩,⟨Z3092,Z7655,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3534,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1059 117),Z4698,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1789,Z5700,Z1789,Z1789⟩,⟨Z2599,(R (R Z7026 u64 64) u128 128),Z2599,Z2599⟩⟩,⟨⟨(R Z275 u78 78),Z3783,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1174,(R (R Z4848 u14 14) u78 78),Z1174,Z1174⟩,⟨Z1961,Z5852,Z1961,Z1961⟩,⟨(R u117 Z2744 117),(R (R Z7237 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4013 u14 14) u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1338,Z5177,Z1338,Z1338⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z6398 u64 64) u128 128),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2938 121),(R (R Z7460 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z819 1),Z4303,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5383,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u109 Z2328 109),(R (R Z6862 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3182 u64 64),(R (R (R Z7686 u64 64) u111 111) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3591,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1097,(R (R Z4765 u14 14) u78 78),Z1097,Z1097⟩,⟨(R u4 Z1827 4),(R Z5734 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2645,Z7077,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z335 4),Z3831,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1200 32),(R (R (R Z4866 u14 14) u78 78) u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1984,Z5986,Z1984,Z1984⟩,⟨(R u53 Z2763 53),(R Z7284 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4039 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1389 91),Z5251,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2194,(R (R Z6530 u64 64) u128 128),Z2194,Z2194⟩,⟨(R u121 Z2973 121),(R (R (R Z7487 u64 64) u111 111) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z908,Z4494,Z908,Z908⟩,⟨(R u91 Z1590 91),Z5529,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6909,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3237,(R (R Z7747 u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3645,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1119,(R (R Z4785 u14 14) u78 78),Z1119,Z1119⟩,⟨(R u68 Z1863 68),(R (R Z5770 u106 106) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2679,(R (R Z7144 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R u68 Z373 68),Z3874,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1268 121),(R (R (R Z4890 u14 14) u78 78) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2026,Z6150,Z2026,Z2026⟩,⟨(R u53 Z2820 53),(R (R Z7342 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u15 Z711 15),Z4166,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1436,Z5280,Z1436,Z1436⟩,⟨(R Z2238 u111 111),Z6658,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z3028 121),Z7576,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z973 4),(R Z4554 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5558,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2461,Z6937,Z2461,Z2461⟩,⟨Z3359,(R (R Z7786 u64 64) u128 128),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,(R (R Z7836 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1023,Z4656,Z1023,Z1023⟩,⟨Z1750,(R Z5669 u106 106),Z1750,Z1750⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6991 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z213 65),Z3729,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1155,(R (R Z4823 u14 14) u78 78),Z1155,Z1155⟩,⟨Z1939,Z5814,Z1939,Z1939⟩,⟨(R u53 Z2725 53),Z7191,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z3986 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1317,(R Z5084 u120 120),Z1317,Z1317⟩,⟨Z2071,Z6298,Z2071,Z2071⟩,⟨(R u57 Z2920 57),Z7429,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4234,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u32 Z1504 32),Z5339,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2274,(R (R Z6763 u64 64) u128 128),Z2274,Z2274⟩,⟨(R Z3100 u128 128),Z7660,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3542,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1067 117),Z4722,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1802,(R Z5704 u120 120),Z1802,Z1802⟩,⟨Z2605,(R Z7034 u111 111),Z2605,Z2605⟩⟩,⟨⟨(R Z280 u78 78),Z3797,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1178,(R (R Z4853 u14 14) u78 78),Z1178,Z1178⟩,⟨Z1965,(R Z5859 u120 120),Z1965,Z1965⟩,⟨(R u117 Z2751 117),Z7252,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4024 u14 14) u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1370 91),Z5185,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2141,Z6414,Z2141,Z2141⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z7471 u111 111),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z859,Z4378,Z859,Z859⟩,⟨(R (R Z1552 u78 78) u96 96),Z5401,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R Z6882 u64 64) u111 111) u128 128),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨Z3204,(R Z7702 u111 111),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3613,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1103,(R (R Z4770 u14 14) u78 78),Z1103,Z1103⟩,⟨(R u4 Z1834 4),(R Z5739 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2660,Z7087,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z345 4),Z3837,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1211,(R (R Z4871 u14 14) u78 78),Z1211,Z1211⟩,⟨Z2000,Z6022,Z2000,Z2000⟩,⟨(R u117 Z2787 117),(R (R (R Z7291 u64 64) u111 111) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4044 u14 14) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1393 91),Z5259,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2210,(R (R Z6565 u64 64) u128 128),Z2210,Z2210⟩,⟨(R u121 Z2979 121),Z7510,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z916,Z4506,Z916,Z916⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5538 u120 120),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2409,Z6913,Z2409,Z2409⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R Z7758 u64 64) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3674,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1123,(R (R Z4790 u14 14) u78 78),Z1123,Z1123⟩,⟨(R u53 Z1887 53),(R (R Z5784 u106 106) u120 120),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2690,(R (R Z7157 u64 64) u128 128),Z2690,Z2690⟩⟩,⟨⟨Z384,Z3878,Z384,Z384⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z4894 u14 14) u78 78) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2030,Z6178,Z2030,Z2030⟩,⟨(R u117 Z2844 117),(R (R Z7369 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4174 u120 120),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1470,(R Z5294 u120 120),Z1470,Z1470⟩,⟨Z2242,(R (R Z6670 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7604 u64 64) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4574 u106 106) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1659,Z5570,Z1659,Z1659⟩,⟨Z2469,Z6942,Z2469,Z2469⟩,⟨Z3376,(R (R (R Z7795 u64 64) u111 111) u128 128),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,Z7844,(R u65 Z24 65)⟩,⟨(R u53 Z1033 53),Z4671,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z1763 u106 106),Z5687,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7003,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z225,Z3761,Z225,Z225⟩,⟨Z1161,(R (R (R Z4839 u14 14) u78 78) u106 106),Z1161,Z1161⟩,⟨Z1947,Z5842,Z1947,Z1947⟩,⟨(R u53 Z2732 53),Z7197,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4002 u14 14) u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1327,Z5141,Z1327,Z1327⟩,⟨(R Z2080 u120 120),(R (R Z6346 u64 64) u128 128),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2928 57),(R Z7441 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4258,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1511 32),Z5361,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2285,(R (R Z6805 u64 64) u128 128),Z2285,Z2285⟩,⟨(R Z3104 u128 128),(R (R Z7666 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3550,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1077,(R (R Z4756 u14 14) u78 78),Z1077,Z1077⟩,⟨Z1813,(R Z5715 u106 106),Z1813,Z1813⟩,⟨Z2609,Z7038,Z2609,Z2609⟩⟩,⟨⟨Z317,Z3806,Z317,Z317⟩,⟨Z1182,(R (R Z4857 u14 14) u78 78),Z1182,Z1182⟩,⟨Z1971,(R Z5864 u120 120),Z1971,Z1971⟩,⟨(R u53 Z2755 53),(R Z7262 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4030 u14 14) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1375 91),Z5223,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2151,Z6450,Z2151,Z2151⟩,⟨(R u57 Z2949 57),Z7475,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z885,(R Z4406 u120 120),Z885,Z885⟩,⟨(R u32 Z1557 32),Z5406,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2359,Z6886,Z2359,Z2359⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z7726 u64 64) u128 128),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3617,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1108,(R (R Z4775 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u68 Z1848 68),Z5746,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2666,Z7107,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z352 4),Z3859,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z4875 u14 14) u78 78),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2007,Z6050,Z2007,Z2007⟩,⟨Z2806,Z7299,Z2806,Z2806⟩⟩,⟨⟨(R u109 Z644 109),Z4126,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u32 Z1413 32),Z5267,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2219,(R (R Z6626 u64 64) u128 128),Z2219,Z2219⟩,⟨(R u57 Z3000 57),(R (R Z7538 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z940,Z4528,Z940,Z940⟩,⟨(R u32 Z1611 32),(R (R Z5547 u106 106) u120 120),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u15 Z2419 15),Z6923,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3337,(R (R Z7765 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3682,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1127,(R (R (R Z4795 u14 14) u78 78) u120 120),Z1127,Z1127⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5797,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2706,(R (R Z7169 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨(R u1 Z401 1),Z3882,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1288,(R (R (R Z4898 u14 14) u78 78) u120 120),Z1288,Z1288⟩,⟨Z2040,Z6214,Z2040,Z2040⟩,⟨(R u117 Z2848 117),(R (R Z7387 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u15 Z719 15),Z4186,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1476,(R Z5299 u120 120),Z1476,Z1476⟩,⟨Z2246,Z6682,Z2246,Z2246⟩,⟨Z3052,(R (R (R Z7631 u64 64) u111 111) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z989 4),(R Z4584 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u65 Z1692 65),(R Z5583 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2478 u64 64),Z6949,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3384,(R (R Z7807 u64 64) u128 128),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3417,(R (R (R Z7816 u64 64) u111 111) u128 128),(R u1 Z11 1)⟩,⟨(R u68 Z1006 68),Z4613,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1720,Z5657,Z1720,Z1720⟩,⟨Z2498,Z6973,Z2498,Z2498⟩⟩,⟨⟨(R u1 Z182 1),Z3696,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1135,(R (R Z4815 u14 14) u78 78),Z1135,Z1135⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5807 u120 120),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2716,Z7180,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z424 65),Z3907,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1302,(R (R Z4903 u14 14) u78 78),Z1302,Z1302⟩,⟨Z2052,Z6242,Z2052,Z2052⟩,⟨Z2882,(R (R (R Z7396 u64 64) u111 111) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u15 Z724 15),Z4209,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R Z1495 u125 125),(R Z5308 u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2256,(R (R (R Z6706 u64 64) u111 111) u128 128),Z2256,Z2256⟩,⟨(R Z3078 u64 64),(R (R Z7642 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3528,(R (R (R Z7852 u64 64) u111 111) u128 128),(R u65 Z30 65)⟩,⟨(R u117 Z1053 117),Z4683,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1782,(R Z5694 u120 120),Z1782,Z1782⟩,⟨Z2582,(R Z7019 u111 111),Z2582,Z2582⟩⟩,⟨⟨(R Z254 u14 14),Z3778,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1167,(R (R (R Z4845 u14 14) u78 78) u120 120),Z1167,Z1167⟩,⟨Z1954,(R Z5848 u120 120),Z1954,Z1954⟩,⟨(R u117 Z2740 117),(R Z7212 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z517 u27 27),(R (R (R Z4010 u14 14) u78 78) u106 106),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1335,Z5173,Z1335,Z1335⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6370,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2934 121),(R (R Z7452 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4290,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1533,(R (R Z5378 u106 106) u120 120),Z1533,Z1533⟩,⟨(R Z2292 u106 106),(R (R Z6828 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3179 u64 64),Z7678,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3570,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1088,(R (R Z4762 u14 14) u78 78),Z1088,Z1088⟩,⟨Z1818,Z5723,Z1818,Z1818⟩,⟨Z2634,Z7053,Z2634,Z2634⟩⟩,⟨⟨(R Z332 u79 79),Z3828,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u32 Z1191 32),(R (R (R Z4863 u14 14) u78 78) u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1976,(R Z5871 u120 120),Z1976,Z1976⟩,⟨(R u53 Z2760 53),(R Z7275 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4035 u14 14) u78 78) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1386 91),Z5234,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2161,Z6514,Z2161,Z2161⟩,⟨(R u57 Z2954 57),(R Z7483 u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z899,Z4478,Z899,Z899⟩,⟨Z1568,Z5523,Z1568,Z1568⟩,⟨(R u109 Z2377 109),Z6906,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨(R Z3233 u64 64),(R Z7738 u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3641,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1116,(R (R Z4781 u14 14) u78 78),Z1116,Z1116⟩,⟨(R u68 Z1859 68),Z5751,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2675,(R (R Z7127 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u68 Z367 68),Z3866,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1253 57),(R (R Z4887 u14 14) u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2022,Z6122,Z2022,Z2022⟩,⟨(R u53 Z2817 53),(R (R Z7319 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4150 u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u91 Z1429 91),(R Z5276 u106 106),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2235,(R (R Z6650 u64 64) u128 128),Z2235,Z2235⟩,⟨(R u57 Z3013 57),(R (R Z7563 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u91 Z961 91),Z4550,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u32 Z1620 32),(R Z5555 u120 120),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2456,Z6934,Z2456,Z2456⟩,⟨Z3353,(R (R Z7775 u64 64) u128 128),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3425,(R (R (R Z7831 u64 64) u111 111) u128 128),(R u1 Z16 1)⟩,⟨(R u68 Z1013 68),Z4620,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1735,Z5661,Z1735,Z1735⟩,⟨(R (R Z2504 u111 111) u128 128),(R (R Z6981 u64 64) u128 128),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z207 65),Z3721,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1151,(R (R Z4820 u14 14) u78 78),Z1151,Z1151⟩,⟨Z1933,(R Z5811 u120 120),Z1933,Z1933⟩,⟨(R u53 Z2722 53),(R Z7185 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z3982 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1314,(R Z5063 u106 106),Z1314,Z1314⟩,⟨Z2061,Z6274,Z2061,Z2061⟩,⟨(R u57 Z2914 57),Z7418,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4214 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1500,Z5329,Z1500,Z1500⟩,⟨Z2267,Z6740,Z2267,Z2267⟩,⟨Z3094,Z7656,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1062 117),Z4702,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1790,Z5701,Z1790,Z1790⟩,⟨Z2600,(R Z7028 u111 111),Z2600,Z2600⟩⟩,⟨⟨(R Z276 u78 78),Z3784,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1175,(R (R (R Z4849 u14 14) u78 78) u106 106),Z1175,Z1175⟩,⟨Z1962,Z5855,Z1962,Z1962⟩,⟨(R u117 Z2745 117),(R Z7245 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4014 u14 14) u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1339,(R Z5179 u120 120),Z1339,Z1339⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6402,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2942 121),Z7461,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4306,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1548 u96 96),Z5388,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u109 Z2330 109),(R (R Z6873 u64 64) u128 128),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3183,(R (R Z7687 u64 64) u128 128),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3593,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1098,(R (R Z4766 u14 14) u78 78),Z1098,Z1098⟩,⟨(R u4 Z1828 4),Z5735,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2646,(R Z7079 u111 111),Z2646,Z2646⟩⟩,⟨⟨(R u4 Z339 4),Z3832,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1202 32),(R (R (R Z4867 u14 14) u78 78) u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1986,Z5990,Z1986,Z1986⟩,⟨(R u117 Z2784 117),(R (R Z7286 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4041 u14 14) u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1390 91),Z5252,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2196,Z6538,Z2196,Z2196⟩,⟨(R u121 Z2974 121),(R (R Z7488 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z911,(R Z4498 u120 120),Z911,Z911⟩,⟨(R u91 Z1592 91),Z5530,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2406,Z6910,Z2406,Z2406⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z7749,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3651,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1120,(R (R Z4787 u14 14) u78 78),Z1120,Z1120⟩,⟨(R u68 Z1864 68),(R (R Z5779 u106 106) u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2680,Z7150,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z377 68),Z3875,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1270 121),(R (R Z4891 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2027 u111 111),Z6162,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2821 53),(R (R Z7352 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u15 Z712 15),Z4167,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R Z1446 u96 96),Z5283,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2239,(R Z6662 u111 111),Z2239,Z2239⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7577 u64 64) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u4 Z976 4),(R Z4562 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5566,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2463,Z6938,Z2463,Z2463⟩,⟨Z3372,(R Z7788 u111 111),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R (R Z7839 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u53 Z1027 53),(R Z4658 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1760 u106 106),(R Z5670 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6993,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z214 65),Z3756,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1157,(R (R Z4824 u14 14) u78 78),Z1157,Z1157⟩,⟨Z1942,Z5838,Z1942,Z1942⟩,⟨(R u53 Z2726 53),Z7192,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z3987 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1319,Z5108,Z1319,Z1319⟩,⟨(R Z2077 u120 120),Z6322,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2921 57),Z7430,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4238 u120 120),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1505,Z5352,Z1505,Z1505⟩,⟨Z2275,(R (R Z6778 u64 64) u128 128),Z2275,Z2275⟩,⟨(R Z3101 u128 128),Z7661,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3543,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z4751 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1803,Z5705,Z1803,Z1803⟩,⟨Z2606,(R (R (R Z7035 u64 64) u111 111) u128 128),Z2606,Z2606⟩⟩,⟨⟨Z281,Z3799,Z281,Z281⟩,⟨Z1179,(R (R Z4854 u14 14) u78 78),Z1179,Z1179⟩,⟨Z1966,Z5860,Z1966,Z1966⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z7254 u111 111),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4026 u14 14) u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1372 91),Z5201,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2145,Z6422,Z2145,Z2145⟩,⟨Z2946,Z7472,Z2946,Z2946⟩⟩,⟨⟨Z864,(R Z4382 u106 106),Z864,Z864⟩,⟨Z1553,Z5402,Z1553,Z1553⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z6883 u64 64) u128 128),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z7704 u64 64) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3614,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1104,(R (R Z4772 u14 14) u78 78),Z1104,Z1104⟩,⟨(R u4 Z1836 4),(R Z5743 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2661,Z7091,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z346 4),Z3841,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1229 u96 96),(R (R (R Z4872 u14 14) u78 78) u120 120),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2001,(R (R Z6026 u64 64) u128 128),Z2001,Z2001⟩,⟨(R u117 Z2788 117),(R (R Z7292 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4046 u14 14) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1394,Z5261,Z1394,Z1394⟩,⟨Z2212,(R (R Z6566 u64 64) u128 128),Z2212,Z2212⟩,⟨(R u121 Z2981 121),(R (R Z7511 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z917,(R Z4514 u106 106),Z917,Z917⟩,⟨(R u32 Z1607 32),Z5540,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u15 Z2410 15),(R Z6914 u111 111),(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R (R Z3263 u111 111) u125 125),Z7759,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3675,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1124,(R (R Z4792 u14 14) u78 78),Z1124,Z1124⟩,⟨(R Z1893 u45 45),(R (R Z5785 u106 106) u120 120),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2694,(R (R Z7162 u64 64) u128 128),Z2694,Z2694⟩⟩,⟨⟨Z387,Z3879,Z387,Z387⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4895 u14 14) u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2032,Z6182,Z2032,Z2032⟩,⟨(R u117 Z2845 117),(R (R Z7376 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4175 u120 120),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1471,Z5296,Z1471,Z1471⟩,⟨Z2243,(R (R Z6671 u64 64) u128 128),Z2243,Z2243⟩,⟨(R u121 Z3039 121),(R (R Z7617 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z984 4),(R Z4578 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u1 Z1663 1),Z5571,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2472,Z6944,Z2472,Z2472⟩,⟨Z3378,(R (R Z7796 u64 64) u128 128),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,(R (R Z7845 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u53 Z1036 53),Z4674,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1764 u106 106),Z5688,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7006 u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z228,Z3762,Z228,Z228⟩,⟨Z1162,(R (R Z4840 u14 14) u78 78),Z1162,Z1162⟩,⟨Z1948,(R Z5843 u120 120),Z1948,Z1948⟩,⟨(R u53 Z2735 53),Z7198,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4004 u14 14) u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1328,Z5158,Z1328,Z1328⟩,⟨(R Z2081 u120 120),Z6350,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2929 57),(R (R Z7443 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4266,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u32 Z1513 32),Z5366,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2287,Z6818,Z2287,Z2287⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7672 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3563,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1079,(R (R Z4757 u14 14) u78 78),Z1079,Z1079⟩,⟨Z1814,Z5718,Z1814,Z1814⟩,⟨Z2610,Z7042,Z2610,Z2610⟩⟩,⟨⟨Z323,Z3808,Z323,Z323⟩,⟨(R u32 Z1184 32),(R (R Z4858 u14 14) u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1972,(R Z5865 u120 120),Z1972,Z1972⟩,⟨(R u53 Z2756 53),(R (R Z7264 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4031 u14 14) u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1377 91),Z5226,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2154,Z6454,Z2154,Z2154⟩,⟨(R u57 Z2950 57),(R Z7476 u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z887,Z4410,Z887,Z887⟩,⟨(R u32 (R u15 Z1561 15) 32),(R Z5408 u120 120),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨Z2360,Z6891,Z2360,Z2360⟩,⟨(R Z3209 u125 125),(R (R Z7729 u64 64) u128 128),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3619,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1110,(R (R Z4777 u14 14) u78 78),Z1110,Z1110⟩,⟨(R u68 Z1851 68),(R Z5747 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2667,Z7109,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z353 4),Z3860,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z4883 u14 14) u78 78),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2009,Z6078,Z2009,Z2009⟩,⟨(R u53 Z2807 53),Z7301,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u109 Z645 109),Z4134,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R Z1418 u27 27),(R Z5268 u106 106),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2223,Z6630,Z2223,Z2223⟩,⟨(R u57 Z3001 57),Z7541,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z941 u27 27),Z4530,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u32 Z1612 32),(R Z5549 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u15 Z2420 15),Z6924,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3339,(R (R (R Z7767 u64 64) u111 111) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z175,Z3684,Z175,Z175⟩,⟨Z1128,(R (R Z4796 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u117 Z1907 117),(R Z5798 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2707,(R (R (R Z7171 u64 64) u111 111) u128 128),Z2707,Z2707⟩⟩,⟨⟨(R u65 Z415 65),Z3883,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1290,(R (R (R Z4899 u14 14) u78 78) u120 120),Z1290,Z1290⟩,⟨Z2044,(R Z6222 u111 111),Z2044,Z2044⟩,⟨(R Z2857 u120 120),(R (R Z7391 u64 64) u128 128),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u15 Z720 15),Z4187,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1479,Z5300,Z1479,Z1479⟩,⟨Z2248,(R (R Z6685 u64 64) u128 128),Z2248,Z2248⟩,⟨Z3072,(R (R Z7632 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z990 4),(R Z4586 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u65 Z1694 65),Z5584,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2479 u64 64),(R (R Z6958 u64 64) u128 128),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3385,Z7810,Z3385,Z3385⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36800 ok36800)
