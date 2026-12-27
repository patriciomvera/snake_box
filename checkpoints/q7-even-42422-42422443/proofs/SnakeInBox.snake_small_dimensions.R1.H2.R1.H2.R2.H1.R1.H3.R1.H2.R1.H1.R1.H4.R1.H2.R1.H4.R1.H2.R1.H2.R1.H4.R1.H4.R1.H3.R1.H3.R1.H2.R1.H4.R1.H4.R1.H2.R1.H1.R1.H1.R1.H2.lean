import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s22573 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131950321827952) (lf 90117) (lf 90117)) (node (lf 26941055082509) (lf 138003608715290) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610110881943) (lf 999903580947726358) (lf 122610110881943) (lf 122610110881943)) (lf 3227907)) (node (node (lf 1384593) (lf 1080966177230815290) (lf 1384593) (lf 1384593)) (node (lf 12148170915) (lf 124809065988156) (lf 12148170915) (lf 12148170915)) (node (lf 57731273498697) (lf 1153025968949411872) (lf 57731273498697) (lf 57731273498697)) (lf 3457357)) (node (node (lf 151734215417860) (lf 9372062984415078187066) (lf 151734215417860) (lf 151734215417860)) (node (lf 1564735) (lf 1153025967607234572) (lf 1564735) (lf 1564735)) (node (lf 16175194287) (lf 140749836877880) (lf 16175194287) (lf 16175194287)) (lf 3539327)) (node (node (lf 1335331) (lf 1144046255204171888) (lf 1335331) (lf 1335331)) (node (lf 14564270277) (lf 999881590580625428) (lf 14564270277) (lf 14564270277)) (lf 17114800375) (lf 102262903357447))) (node (node (node (lf 1335431) (lf 98967590043692) (lf 1335431) (lf 1335431)) (node (lf 34637904994343) (lf 1044959918857977888) (lf 34637904994343) (lf 34637904994343)) (node (lf 53332287348809) (lf 1153009475872096282) (lf 53332287348809) (lf 53332287348809)) (lf 3162383)) (node (node (lf 13624369291) (lf 1144031965176905814) (lf 13624369291) (lf 13624369291)) (node (lf 1098977826827436180) (lf 1044959921273897028) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1117024664621465768) (lf 1153049058693939232) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3359067)) (node (node (lf 5972893719) (lf 136347764326476) (lf 5972893719) (lf 5972893719)) (node (lf 12819308705) (lf 8559964868217642598414) (lf 12819308705) (lf 12819308705)) (node (lf 141303419363505) (lf 140750642249788) (lf 141303419363505) (lf 141303419363505)) (lf 1080958477495304236)) (node (node (lf 1368103) (lf 1022399588314824718) (lf 1368103) (lf 1368103)) (node (lf 16040648847) (lf 1153018271562596372) (lf 16040648847) (lf 16040648847)) (lf 141303956299993) (lf 136348502523980))) (node (node (node (lf 1613957) (lf 8855473077860397006892) (lf 1613957) (lf 1613957)) (node (lf 105015105872015) (lf 1022418281623388198) (lf 105015105872015) (lf 105015105872015)) (node (lf 12765696388194831515674) (lf 122056126103578) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3227941)) (node (node (lf 1140973581) (lf 1080990366486626406) (lf 1140973581) (lf 1140973581)) (node (lf 855785096216887446) (lf 127558584352872) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1941675) (lf 8560081975002093977638) (lf 1941675) (lf 1941675)) (lf 3391851)) (node (node (lf 1269787) (lf 8322285658) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 999895883829346318) (lf 13624713411) (lf 13624713411)) (node (lf 679987) (lf 1153049060707205182) (lf 679987) (lf 679987)) (lf 1144009971924451374)) (node (node (lf 3288670245) (lf 1022413882368851988) (lf 3288670245) (lf 3288670245)) (node (lf 101553901350691461164236816) (lf 6493974572352735019030) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 9445854497302006923448) (lf 1144031962157006934))) (node (node (node (lf 204817) (lf 95663954804782) (lf 204817) (lf 204817)) (node (lf 11216124826914660876304) (lf 1022435874480783408) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1892455) (lf 8560081971703559094304) (lf 1892455) (lf 1892455)) (lf 3359035)) (node (node (lf 1204243) (lf 9150548933142830039098) (lf 1204243) (lf 1204243)) (node (lf 2039993) (lf 720652910220017676) (lf 2039993) (lf 2039993)) (node (lf 7315693645) (lf 96762392444976) (lf 7315693645) (lf 7315693645)) (lf 3506553)) (node (node (lf 2214813719) (lf 139646433460320) (lf 2214813719) (lf 2214813719)) (node (lf 15503909063) (lf 1153025967741452302) (lf 15503909063) (lf 15503909063)) (lf 1728691) (lf 136351522545784)) (node (node (lf 3154485291) (lf 1022418280549646358) (lf 3154485291) (lf 3154485291)) (node (lf 16443449541) (lf 792716001816215574) (lf 16443449541) (lf 16443449541)) (lf 1720444884832141374) (lf 126450683084805)))) (node (node (node (node (lf 286727) (lf 1144046255808168048) (lf 286727) (lf 286727)) (node (lf 97318390243469) (lf 1022407286104293408) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609976631495) (lf 1153029266813255702) (lf 122609976631495) (lf 122609976631495)) (lf 3383707)) (node (node (lf 1646761) (lf 117659824472140) (lf 1646761) (lf 1646761)) (node (lf 1466515) (lf 17181728828) (lf 1466515) (lf 1466515)) (node (lf 66528037642341) (lf 1153029267484344352) (lf 66528037642341) (lf 66528037642341)) (lf 3260753)) (node (node (lf 12147957909) (lf 117656066375756) (lf 12147957909) (lf 12147957909)) (node (lf 8523341871) (lf 5534689832924518449166) (lf 8523341871) (lf 8523341871)) (node (lf 2089199) (lf 140749837041720) (lf 2089199) (lf 2089199)) (lf 98967589584903)) (node (node (lf 12013838499) (lf 1022407284762116108) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 6789122476433113088020) (lf 1663051) (lf 1663051)) (lf 17114783975) (lf 117656670355532))) (node (node (node (lf 1597579) (lf 98967590240300) (lf 1597579) (lf 1597579)) (node (lf 61026049777679) (lf 1022413883442593828) (lf 61026049777679) (lf 61026049777679)) (node (lf 12691792317210438467608) (lf 999895884634652698) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3277077)) (node (node (lf 9887797105876965343236) (lf 131953475846234) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12819308711) (lf 1044959921408114758) (lf 12819308711) (lf 12819308711)) (node (lf 1117024664621220008) (lf 999895885305741348) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3490139)) (node (node (lf 3825475609) (lf 117656066408534) (lf 3825475609) (lf 3825475609)) (node (lf 17248542881) (lf 7969687072256372719630) (lf 17248542881) (lf 17248542881)) (node (lf 1153054011731837160) (lf 122060286918716) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 94566321848327)) (node (node (lf 11745435815) (lf 1022424877082640398) (lf 11745435815) (lf 11745435815)) (node (lf 130855441318030) (lf 855765298430066708) (lf 130855441318030) (lf 130855441318030)) (lf 141303956283609) (lf 117656670388310))) (node (node (node (lf 319495) (lf 1144008871808827436) (lf 319495) (lf 319495)) (node (lf 8781505959783715618958) (lf 1022425978204897318) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53332287299617) (lf 140752387784730) (lf 53332287299617) (lf 53332287299617)) (lf 3211559)) (node (node (lf 2214731789) (lf 1117024661063794800) (lf 2214731789) (lf 2214731789)) (node (lf 1107989974287171734) (lf 5903597691702104670220) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1958059) (lf 140748628918310) (lf 1958059) (lf 1958059)) (lf 3375473)) (node (node (lf 102264984453258) (lf 1080990361923141722) (lf 102264984453258) (lf 102264984453258)) (node (lf 1613893) (lf 999900281875922958) (lf 1613893) (lf 1613893)) (node (lf 2007267) (lf 140750642348100) (lf 2007267) (lf 2007267)) (lf 117659824857174)) (node (node (lf 7046832169) (lf 1022424877485293588) (lf 7046832169) (lf 7046832169)) (node (lf 1728707) (lf 7231844335302459260950) (lf 1728707) (lf 1728707)) (lf 1007707) (lf 9060515930))) (node (node (node (lf 598041) (lf 1035923580129165358) (lf 598041) (lf 598041)) (node (lf 11879702673) (lf 140754334122032) (lf 11879702673) (lf 11879702673)) (node (lf 131407277777063) (lf 999900283083882528) (lf 131407277777063) (lf 131407277777063)) (lf 3309885)) (node (node (lf 10134659219) (lf 1116994970223067194) (lf 10134659219) (lf 10134659219)) (node (lf 34638710399003) (lf 1153009474932572172) (lf 34638710399003) (lf 34638710399003)) (node (lf 16175177901) (lf 140749300006960) (lf 16175177901) (lf 16175177901)) (lf 3391869)) (node (node (lf 4228128791) (lf 1144040757645852772) (lf 4228128791) (lf 4228128791)) (node (lf 5436416071) (lf 140747018469390) (lf 5436416071) (lf 5436416071)) (lf 8121131109) (lf 139650057412734)) (node (node (lf 3959775243) (lf 1022435872735952918) (lf 3959775243) (lf 3959775243)) (node (lf 1613973) (lf 7010591492808599076886) (lf 1613973) (lf 1613973)) (lf 141304358953151) (lf 126452897726564)))) (node (node (node (node (lf 548875) (lf 139646903238780) (lf 548875) (lf 548875)) (node (lf 792728653582860428) (lf 124805307662368) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122609976533143) (lf 1153040261929697302) (lf 122609976533143) (lf 122609976533143)) (lf 3260681)) (node (node (lf 9597722763) (lf 136351522422860) (lf 9597722763) (lf 9597722763)) (node (lf 99517816152213) (lf 1022435875420307518) (lf 99517816152213) (lf 99517816152213)) (node (lf 66528037642281) (lf 1153030366995988512) (lf 66528037642281) (lf 66528037642281)) (lf 3424599)) (node (node (lf 10256777027746147745798) (lf 6711672908) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1564847) (lf 5682272792713718054926) (lf 1564847) (lf 1564847)) (node (lf 62129856716849) (lf 140752388030520) (lf 62129856716849) (lf 62129856716849)) (lf 94563100622855)) (node (node (lf 10773096719422698307588) (lf 124803965485068) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 42336231399437) (lf 7969714097152671875092) (lf 42336231399437) (lf 42336231399437)) (lf 2023655) (lf 8926298188))) (node (node (node (lf 7158066364012550996100) (lf 837764097012875308) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943849737030778894) (lf 1022424878559035428) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16711885015) (lf 855768595756974106) (lf 16711885015) (lf 16711885015)) (lf 3211543)) (node (node (lf 774698310208405636) (lf 12080414816) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16577405079) (lf 127558583386192) (lf 16577405079) (lf 16577405079)) (node (lf 909387) (lf 8560118002699601379364) (lf 909387) (lf 909387)) (lf 3408225)) (node (node (lf 10805780631) (lf 1035945570361720918) (lf 10805780631) (lf 10805780631)) (node (lf 17248428193) (lf 720654011073822734) (lf 17248428193) (lf 17248428193)) (node (lf 1153054011731804336) (lf 1153029269497610302) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 837765197262700590)) (node (node (lf 15503515811) (lf 1044959917650018318) (lf 15503515811) (lf 15503515811)) (node (lf 53331750395977) (lf 1044957169273602068) (lf 53331750395977) (lf 53331750395977)) (lf 141303956185305) (lf 1035945570965700694))) (node (node (node (lf 1368199) (lf 1116991675312308270) (lf 1368199) (lf 1368199)) (node (lf 26941189365777) (lf 140752723427366) (lf 26941189365777) (lf 26941189365777)) (node (lf 827491) (lf 7231862355198526914592) (lf 827491) (lf 827491)) (lf 3244337)) (node (node (lf 5436088337) (lf 1144050656874578040) (lf 5436088337) (lf 5436088337)) (node (lf 171531867463720) (lf 666609714691473420) (lf 171531867463720) (lf 171531867463720)) (node (lf 2056363) (lf 1153049059096592422) (lf 2056363) (lf 2056363)) (lf 3391859)) (node (node (lf 10403094669) (lf 136347764326490) (lf 10403094669) (lf 10403094669)) (node (lf 56630687883331) (lf 972855590743670798) (lf 56630687883331) (lf 56630687883331)) (node (lf 2023651) (lf 140753059430504) (lf 2023651) (lf 2023651)) (lf 12080381959)) (node (node (lf 12416524455) (lf 1044959918052671508) (lf 12416524455) (lf 12416524455)) (node (lf 1777875) (lf 8560009908611962896406) (lf 1777875) (lf 1777875)) (lf 1711436586065756268) (lf 136348368306266))) (node (node (node (lf 1253511) (lf 1116988373421981742) (lf 1253511) (lf 1253511)) (node (lf 16174686381) (lf 1022435875017654328) (lf 16174686381) (lf 16174686381)) (node (lf 135805189808295) (lf 891800691847692320) (lf 135805189808295) (lf 135805189808295)) (lf 3227973)) (node (node (lf 10403111059) (lf 1080966172667314234) (lf 10403111059) (lf 10403111059)) (node (lf 94905178115550791936065562) (lf 792710504258076684) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8523751535) (lf 1153030368069730352) (lf 8523751535) (lf 8523751535)) (lf 3506557)) (node (node (lf 4228079631) (lf 139646433460324) (lf 4228079631) (lf 4228079631)) (node (lf 5973286981) (lf 140752387686414) (lf 5973286981) (lf 5973286981)) (lf 2007221) (lf 963872580610506759)) (node (node (lf 11745452195) (lf 140754333909014) (lf 11745452195) (lf 11745452195)) (node (lf 1761367) (lf 855766396733718550) (lf 1761367) (lf 1761367)) (lf 9445881521099734106334) (lf 8926494820)))) (node (node (node (node (lf 1138821) (lf 98967589847084) (lf 1138821) (lf 1138821)) (node (lf 1062944631225090188) (lf 124805307826208) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076798002144061571222) (lf 720660606801412122) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3244301)) (node (node (lf 10403045515) (lf 117659824554070) (lf 10403045515) (lf 10403045515)) (node (lf 828761849185206420) (lf 1022425980218163268) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 136904835915945) (lf 140748226428960) (lf 136904835915945) (lf 136904835915945)) (lf 3227993)) (node (node (lf 1253401) (lf 136347495727180) (lf 1253401) (lf 1253401)) (node (lf 17114325179) (lf 7010438366023221690382) (lf 17114325179) (lf 17114325179)) (node (lf 13577312605488510992432) (lf 972881979022753852) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 94566926254124)) (node (node (lf 774711505958748292) (lf 124809469067276) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13624729743) (lf 1153011674492731412) (lf 13624729743) (lf 13624729743)) (lf 13872496543863466164312) (lf 126452897726540))) (node (node (node (lf 565253) (lf 1080958476085837868) (lf 565253) (lf 565253)) (node (lf 131403519221927) (lf 1044959919126413348) (lf 131403519221927) (lf 131403519221927)) (node (lf 1117012018962432152) (lf 140747823611930) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3244321)) (node (node (lf 11745239183) (lf 126455917625444) (lf 11745239183) (lf 11745239183)) (node (lf 12819161239) (lf 124809469689944) (lf 12819161239) (lf 12819161239)) (node (lf 1958125) (lf 140748494864420) (lf 1958125) (lf 1958125)) (lf 3424613)) (node (node (lf 14563877013) (lf 9372062999808240975958) (lf 14563877013) (lf 14563877013)) (node (lf 140750240481440) (lf 8560027918612425900046) (lf 140750240481440) (lf 140750240481440)) (node (lf 958515) (lf 999917877283455038) (lf 958515) (lf 958515)) (lf 1080959577006932014)) (node (node (lf 2751782949) (lf 1022401787740766228) (lf 2751782949) (lf 2751782949)) (node (lf 62128917192777) (lf 7010456384819777716246) (lf 62128917192777) (lf 62128917192777)) (lf 9445854497302812360920) (lf 1080981567373705302))) (node (node (node (lf 204807) (lf 95663954690094) (lf 204807) (lf 204807)) (node (lf 11215841098488869093392) (lf 138000520937520) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1859747) (lf 1153012774809681952) (lf 1859747) (lf 1859747)) (lf 3211577)) (node (node (lf 11879456911) (lf 1144016568389828666) (lf 11879456911) (lf 11879456911)) (node (lf 1515701) (lf 1153003977374351372) (lf 1515701) (lf 1515701)) (node (lf 8389533805) (lf 1153022671488221232) (lf 8389533805) (lf 8389533805)) (lf 3408249)) (node (node (lf 1319061) (lf 131948912345184) (lf 1319061) (lf 1319061)) (node (lf 127008023060679) (lf 855761999895183374) (lf 127008023060679) (lf 127008023060679)) (lf 2056403) (lf 126455917625351)) (node (node (lf 15637749925) (lf 1022405086409916438) (lf 15637749925) (lf 15637749925)) (node (lf 14161584277) (lf 1153011674626949142) (lf 14161584277) (lf 14161584277)) (lf 14020088513050675347516) (lf 139646433181703))) (node (node (node (lf 1253509) (lf 102266661716026) (lf 1253509) (lf 1253509)) (node (lf 8855234388183685070992) (lf 124807320944700) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076870067985174806694) (lf 140748226265120) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227975)) (node (node (lf 14161240211) (lf 9150666026733141884986) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998013082) (lf 1153022669072302092) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8523735087) (lf 140752387964976) (lf 8523735087) (lf 8523735087)) (lf 3408255)) (node (node (lf 6509830161) (lf 1117019159747559526) (lf 6509830161) (lf 6509830161)) (node (lf 7047159881) (lf 675621311992741908) (lf 7047159881) (lf 7047159881)) (lf 8121147479) (lf 1080966172666970119)) (node (node (lf 12550758539) (lf 124804905009178) (lf 12550758539) (lf 12550758539)) (node (lf 12618104419557713788950) (lf 1044917583901851670) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 17249067257) (lf 1117019160485757030))))) (node (node (node (node (node (lf 155653) (lf 131949717749767) (lf 155653) (lf 155653)) (node (lf 33538393350157) (lf 1044959918455324698) (lf 33538393350157) (lf 33538393350157)) (node (lf 135804250415303) (lf 8560145016600784257046) (lf 135804250415303) (lf 135804250415303)) (lf 3293443)) (node (node (lf 1646737) (lf 1116994974249844794) (lf 1646737) (lf 1646737)) (node (lf 12148170899) (lf 15235530812) (lf 12148170899) (lf 12148170899)) (node (lf 66528037642343) (lf 7305793446681575456800) (lf 66528037642343) (lf 66528037642343)) (lf 3490125)) (node (node (lf 12147925139) (lf 1144016568390221882) (lf 12147925139) (lf 12147925139)) (node (lf 4228341807) (lf 140746884251660) (lf 4228341807) (lf 4228341807)) (node (lf 17114718439) (lf 999903583229427768) (lf 17114718439) (lf 17114718439)) (lf 12080701445)) (node (node (lf 2617548835) (lf 1144050653250683000) (lf 2617548835) (lf 2617548835)) (node (lf 15638012101) (lf 1153003977911222292) (lf 15638012101) (lf 15638012101)) (lf 16712130791) (lf 1144016568389681157))) (node (node (node (lf 1597575) (lf 1035926881885274156) (lf 1597575) (lf 1597575)) (node (lf 26941189316623) (lf 140752723378208) (lf 26941189316623) (lf 26941189316623)) (node (lf 66526963769431) (lf 1153011674895384602) (lf 66526963769431) (lf 66526963769431)) (lf 3178773)) (node (node (lf 7453250302387237781643) (lf 12080382042) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1098979476296204436) (lf 140752723673156) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1080992019110232232) (lf 1153012775078117412) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3391835)) (node (node (lf 2214797333) (lf 1144050653250650188) (lf 2214797333) (lf 2214797333)) (node (lf 17248542905) (lf 1153003977508569102) (lf 17248542905) (lf 17248542905)) (node (lf 132507057856689) (lf 140750776483900) (lf 132507057856689) (lf 132507057856689)) (lf 1080958476085460999)) (node (node (lf 10846892702916925472774) (lf 1022401787338113038) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 16040845455) (lf 1153022669609173012) (lf 16040845455) (lf 16040845455)) (lf 136905775456473) (lf 8926494796))) (node (node (node (lf 1105927) (lf 9150620983040286703660) (lf 1105927) (lf 1105927)) (node (lf 7010555477762724118670) (lf 124805710315558) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12765696388194831515674) (lf 140747823775770) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3260709)) (node (node (lf 2214731791) (lf 1117019163505655910) (lf 2214731791) (lf 2214731791)) (node (lf 1107989974287270054) (lf 17181728990) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1958115) (lf 1153018272770555942) (lf 1958115) (lf 1958115)) (lf 3457387)) (node (node (lf 6107389979) (lf 126450683117658) (lf 6107389979) (lf 6107389979)) (node (lf 13624729795) (lf 1153018271159943182) (lf 13624729795) (lf 13624729795)) (node (lf 111830139851395718072385586) (lf 8560181070686570725444) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 102266662068282)) (node (node (lf 3825541157) (lf 1022418280415428628) (lf 3825541157) (lf 3825541157)) (node (lf 1728595) (lf 6789122477532624715798) (lf 1728595) (lf 1728595)) (lf 9445854496202495295672) (lf 8926265434))) (node (node (node (lf 335889) (lf 95665833852974) (lf 335889) (lf 335889)) (node (lf 11879702701) (lf 124809469362224) (lf 11879702701) (lf 11879702701)) (node (lf 57731273252903) (lf 1153018272367902752) (lf 57731273252903) (lf 57731273252903)) (lf 3391803)) (node (node (lf 1543675923) (lf 963872583160873018) (lf 1543675923) (lf 1543675923)) (node (lf 16711622837) (lf 7231844329804901122060) (lf 16711622837) (lf 16711622837)) (node (lf 8389501005) (lf 972874282441343024) (lf 8389501005) (lf 8389501005)) (lf 3187075)) (node (node (lf 2214813711) (lf 1080990361923141732) (lf 2214813711) (lf 2214813711)) (node (lf 8486466154191170060422) (lf 1153029266276384782) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9224480056518695862450) (lf 12080685180)) (node (node (lf 3959791659) (lf 1022424877619511318) (lf 3959791659) (lf 3959791659)) (node (lf 14564237461) (lf 999895884366217238) (lf 14564237461) (lf 14564237461)) (lf 1720444884832075838) (lf 126452763508832)))) (node (node (node (node (lf 548871) (lf 136348368339064) (lf 548871) (lf 548871)) (node (lf 130304007577765) (lf 1022408385615937568) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609976631447) (lf 999907978994302998) (lf 122609976631447) (lf 122609976631447)) (lf 3178761)) (node (node (lf 7379454317793767374980) (lf 12080332876) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550824099) (lf 17181925436) (lf 12550824099) (lf 12550824099)) (node (lf 62129454227529) (lf 891800692518862880) (lf 62129454227529) (lf 62129454227529)) (lf 3342673)) (node (node (lf 1482901) (lf 1144031961552699468) (lf 1482901) (lf 1482901)) (node (lf 1564859) (lf 7010429358823966933006) (lf 1564859) (lf 1564859)) (node (lf 17114718383) (lf 999917876880801848) (lf 17114718383) (lf 17114718383)) (lf 837764097616855084)) (node (node (lf 11476983971) (lf 1022408384273760268) (lf 11476983971) (lf 11476983971)) (node (lf 6107537483) (lf 720657308266528788) (lf 6107537483) (lf 6107537483)) (lf 17114783959) (lf 9060433996))) (node (node (node (lf 1335443) (lf 1144013272942362668) (lf 1335443) (lf 1335443)) (node (lf 91277957943850287122169894) (lf 1022418281489170468) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12691900403601495359512) (lf 1153018271965249562) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3293461)) (node (node (lf 9887797121270329483268) (lf 136351522422874) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12819308695) (lf 140752723689542) (lf 12819308695) (lf 12819308695)) (node (lf 909421) (lf 8560081973902582349860) (lf 909421) (lf 909421)) (lf 3539291)) (node (node (lf 5972959257) (lf 1144031961552732246) (lf 5972959257) (lf 5972959257)) (node (lf 12416589985) (lf 999883789201260558) (lf 12416589985) (lf 12416589985)) (node (lf 9445818464107210014896) (lf 140751984590908) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 94567060701228)) (node (node (lf 127005338443943) (lf 1022425976594284558) (lf 127005338443943) (lf 127005338443943)) (node (lf 130856783528078) (lf 1153025968144105492) (lf 130856783528078) (lf 130856783528078)) (lf 136905641238745) (lf 117656670437462))) (node (node (node (lf 581639) (lf 837768498414829614) (lf 581639) (lf 581639)) (node (lf 8781505959233624260750) (lf 124805710479398) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 193520556769360) (lf 1153049058291286042) (lf 193520556769360) (lf 193520556769360)) (lf 3309863)) (node (node (lf 3288473613) (lf 131953475944560) (lf 3288473613) (lf 3288473613)) (node (lf 1107989973884518550) (lf 639588118269378572) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1859787) (lf 1153025969352065062) (lf 1859787) (lf 1859787)) (lf 3408241)) (node (node (lf 10805797013) (lf 126452159529050) (lf 10805797013) (lf 10805797013)) (node (lf 11953832472922519257092) (lf 1153022669206519822) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 2007251) (lf 1044943972181082182) (lf 2007251) (lf 2007251)) (lf 117659824873558)) (node (node (lf 7046897705) (lf 1022425976996937748) (lf 7046897705) (lf 7046897705)) (node (lf 1728659) (lf 720658409120333846) (lf 1728659) (lf 1728659)) (lf 1007675) (lf 126452763508826))) (node (node (node (lf 598057) (lf 9371981913024715604014) (lf 598057) (lf 598057)) (node (lf 16174686383) (lf 1022424879901212728) (lf 16174686383) (lf 16174686383)) (node (lf 135805324288199) (lf 8560118000500578123808) (lf 135805324288199) (lf 135805324288199)) (lf 3350935)) (node (node (lf 10403094675) (lf 102262903619642) (lf 10403094675) (lf 10403094675)) (node (lf 33539064487979) (lf 999889286625263628) (lf 33539064487979) (lf 33539064487979)) (node (lf 16108069036) (lf 999903582692556848) (lf 16108069036) (lf 16108069036)) (lf 3416479)) (node (node (lf 4228128783) (lf 1117024657037197412) (lf 4228128783) (lf 4228128783)) (node (lf 5973286983) (lf 999917874062229518) (lf 5973286983) (lf 5973286983)) (lf 8389566565) (lf 102263641702458)) (node (node (lf 11745468587) (lf 124809469149206) (lf 11745468587) (lf 11745468587)) (node (lf 2007189) (lf 7969822184643240591382) (lf 2007189) (lf 2007189)) (lf 141304358887647) (lf 131948912345095)))) (node (node (node (node (lf 286739) (lf 139647037456508) (lf 286739) (lf 286739)) (node (lf 1062946280693907620) (lf 1022421579755667488) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 135804653068439) (lf 1044957169407819798) (lf 135804653068439) (lf 135804653068439)) (lf 3293449)) (node (node (lf 10403029131) (lf 12080611404) (lf 10403029131) (lf 10403029131)) (node (lf 101716973625493) (lf 138003609010238) (lf 101716973625493) (lf 101716973625493)) (node (lf 136905372803303) (lf 972865486348484640) (lf 136905372803303) (lf 136905372803303)) (lf 3490135)) (node (node (lf 14429659287) (lf 8322285644) (lf 14429659287) (lf 14429659287)) (node (lf 2089151) (lf 5903633721598635327502) (lf 2089151) (lf 2089151)) (node (lf 62129722499121) (lf 882809985133166652) (lf 62129722499121) (lf 62129722499121)) (lf 94567060308012)) (node (node (lf 10773348921001831055364) (lf 1022424876948422668) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535388872717) (lf 999887088138846228) (lf 44535388872717) (lf 44535388872717)) (lf 2023639) (lf 6711508999))) (node (node (node (lf 106501) (lf 1080958476085723180) (lf 106501) (lf 106501)) (node (lf 97318524510351) (lf 124805576261668) (lf 97318524510351) (lf 97318524510351)) (node (lf 14564384921) (lf 84667764539418) (lf 14564384921) (lf 14564384921)) (lf 3227927)) (node (node (lf 1171471) (lf 136351522422880) (lf 1171471) (lf 1171471)) (node (lf 12819259559) (lf 17180680272) (lf 12819259559) (lf 12819259559)) (node (lf 909355) (lf 140748494700580) (lf 909355) (lf 909355)) (lf 3473761)) (node (node (lf 12416393367) (lf 1080981566635507798) (lf 12416393367) (lf 12416393367)) (node (lf 104465954111648) (lf 7969714093854136991758) (lf 104465954111648) (lf 104465954111648)) (node (lf 1153054011597586608) (lf 1153030369009254462) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 95666437718062)) (node (node (lf 15503581351) (lf 140752723230734) (lf 15503581351) (lf 15503581351)) (node (lf 62127843418185) (lf 140752387735572) (lf 62127843418185) (lf 62127843418185)) (lf 141303956185273) (lf 1035945571099918422))) (node (node (node (lf 1630343) (lf 98967724458030) (lf 1630343) (lf 1630343)) (node (lf 62125695688749) (lf 140754334040102) (lf 62125695688749) (lf 62125695688749)) (node (lf 843875) (lf 8560027928508030550048) (lf 843875) (lf 843875)) (lf 3260721)) (node (node (lf 5436219409) (lf 139650057355388) (lf 5436219409) (lf 5436219409)) (node (lf 1405189058262794264) (lf 5903633720499123699724) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1663147) (lf 828759092486406192) (lf 1663147) (lf 1663147)) (lf 3424627)) (node (node (lf 1269909) (lf 1144050653250650202) (lf 1269909) (lf 1269909)) (node (lf 12027664485213765386246) (lf 122055320633358) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 2023635) (lf 12080685156)) (node (node (lf 15637749927) (lf 140752723279892) (lf 15637749927) (lf 15637749927)) (node (lf 14564352197) (lf 1153009475603660822) (lf 14564352197) (lf 14564352197)) (lf 14020088513050675347516) (lf 136348502523994))) (node (node (node (lf 1384583) (lf 1144009971320455214) (lf 1384583) (lf 1384583)) (node (lf 132503030833297) (lf 1044959920468590648) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076870068535266394310) (lf 87966299422752) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3260741)) (node (node (lf 12013723795) (lf 1116994970223149114) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124557991190806554) (lf 792710505600253964) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7584210991) (lf 122057602498608) (lf 7584210991) (lf 7584210991)) (lf 3539325)) (node (node (lf 4228046863) (lf 9150666050922397696102) (lf 4228046863) (lf 4228046863)) (node (lf 7047028805) (lf 1153049057485979662) (lf 7047028805) (lf 7047028805)) (lf 2023543) (lf 102263507599418)) (node (node (lf 12550791339) (lf 1022405086678351898) (lf 12550791339) (lf 12550791339)) (node (lf 48934106587207) (lf 82468741283862) (lf 48934106587207) (lf 48934106587207)) (lf 9445881521099734106302) (lf 139647037456484)))) (node (node (node (node (lf 1204357) (lf 963869287847215148) (lf 1204357) (lf 1204357)) (node (lf 1062946280693858444) (lf 1022435873407041568) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9076770979996205891734) (lf 7010483408616565243930) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260685)) (node (node (lf 11476787339) (lf 117659824586838) (lf 11476787339) (lf 11476787339)) (node (lf 1098979476296319140) (lf 124807723745348) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 136905372803273) (lf 1153040262600785952) (lf 136905372803273) (lf 136905372803273)) (lf 3277145)) (node (node (lf 1677910037) (lf 1117019159478976588) (lf 1677910037) (lf 1677910037)) (node (lf 140200551866543) (lf 7305586271203111387150) (lf 140200551866543) (lf 140200551866543)) (node (lf 13577312605488510795824) (lf 122058541875260) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 94566926286892)) (node (node (lf 810740302977712260) (lf 1044959917515800588) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14966939791) (lf 1153012774004375572) (lf 14966939791) (lf 14966939791)) (lf 13872496543863466164280) (lf 131948912148487))) (node (node (node (lf 1155205) (lf 1144008871808548908) (lf 1155205) (lf 1155205)) (node (lf 105015240155279) (lf 140752723410980) (lf 105015240155279) (lf 105015240155279)) (node (lf 1558312547387064394) (lf 7969849208440028119066) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3277089)) (node (node (lf 11745222795) (lf 131953475846244) (lf 11745222795) (lf 11745222795)) (node (lf 16577454247) (lf 1044959922616074328) (lf 16577454247) (lf 16577454247)) (node (lf 1941731) (lf 140752387866660) (lf 1941731) (lf 1941731)) (lf 3457381)) (node (node (lf 14563942553) (lf 1144031961553010774) (lf 14563942553) (lf 14563942553)) (node (lf 140749837828256) (lf 1153011674090078222) (lf 140749837828256) (lf 140749837828256)) (node (lf 974931) (lf 1153040264614051902) (lf 974931) (lf 974931)) (lf 1080959575597105159)) (node (node (lf 3288670247) (lf 1022405086275698708) (lf 3288670247) (lf 3288670247)) (node (lf 62128917192721) (lf 999883789738131478) (lf 62128917192721) (lf 62128917192721)) (lf 9445854497302812360888) (lf 1117010364258517078))) (node (node (node (lf 335879) (lf 95665833738286) (lf 335879) (lf 335879)) (node (lf 91882494582086001678942224) (lf 1022424879364341808) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 57731139018789) (lf 792721499374354464) (lf 57731139018789) (lf 57731139018789)) (lf 3227961)) (node (node (lf 10805715085) (lf 963872580879171642) (lf 10805715085) (lf 10805715085)) (node (lf 16711622837) (lf 1153006176397639692) (lf 16711622837) (lf 16711622837)) (node (lf 7584194637) (lf 855780690384879664) (lf 7584194637) (lf 7584194637)) (lf 3424633)) (node (node (lf 1319053) (lf 1080990361923141728) (lf 1319053) (lf 1319053)) (node (lf 14430036163) (lf 7969849201842958352398) (lf 14430036163) (lf 14430036163)) (lf 2056371) (lf 131953476018288)) (node (node (lf 12416589993) (lf 1022407285433204758) (lf 12416589993) (lf 12416589993)) (node (lf 1777861) (lf 7305658333195195957270) (lf 1777861) (lf 1777861)) (lf 2089087) (lf 139647037456474))) (node (node (node (lf 1384581) (lf 102266661765178) (lf 1384581) (lf 1384581)) (node (lf 1466419) (lf 124807723647036) (lf 1466419) (lf 1466419)) (node (lf 1908841) (lf 855771895499833376) (lf 1908841) (lf 1908841)) (lf 3260743)) (node (node (lf 7748434236364146507923) (lf 1080966173472718906) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126002723126591642) (lf 855760899175579660) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16175194343) (lf 1153049059767681072) (lf 16175194343) (lf 16175194343)) (lf 3441023)) (node (node (lf 1297089471455625232) (lf 9372063008604333998182) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13490512069) (lf 7010438369321756573716) (lf 13490512069) (lf 13490512069)) (lf 8523800679) (lf 1080966174210916410)) (node (node (lf 1417261) (lf 1022424877887946778) (lf 1417261) (lf 1417261)) (node (lf 12618104419557713690646) (lf 140747555176470) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 17249067249) (lf 126452763689062))))) (node (node (node (node (node (lf 90119) (lf 131950456045680) (lf 90119) (lf 90119)) (node (lf 33538124849165) (lf 140752723329050) (lf 33538124849165) (lf 33538124849165)) (node (lf 119311441649815) (lf 1153025968278323222) (lf 119311441649815) (lf 119311441649815)) (lf 3416479)) (node (node (lf 1384601) (lf 102266661994554) (lf 1384601) (lf 1384601)) (node (lf 1532083) (lf 16846143548) (lf 1532083) (lf 1532083)) (node (lf 62129454243913) (lf 882793493264105504) (lf 62129454243913) (lf 62129454243913)) (lf 3211601)) (node (node (lf 1220755) (lf 1080981565829988428) (lf 1220755) (lf 1220755)) (node (lf 69823216705583) (lf 1153040261258608652) (lf 69823216705583) (lf 69823216705583)) (node (lf 1958119) (lf 1153025970560024632) (lf 1958119) (lf 1958119)) (lf 139646903238663)) (node (node (lf 11208532131) (lf 1022398488668962828) (lf 11208532131) (lf 11208532131)) (node (lf 15638143177) (lf 1153006176934510612) (lf 15638143177) (lf 15638143177)) (lf 16712130775) (lf 1144016568389681159))) (node (node (node (lf 1204363) (lf 1080962878159061036) (lf 1204363) (lf 1204363)) (node (lf 25841409253391) (lf 140754333990944) (lf 25841409253391) (lf 25841409253391)) (node (lf 66526963769417) (lf 1153012774407028762) (lf 66526963769417) (lf 66526963769417)) (lf 3195157)) (node (node (lf 1155085) (lf 12080414810) (lf 1155085) (lf 1155085)) (node (lf 12416606375) (lf 124807857963078) (lf 12416606375) (lf 12416606375)) (node (lf 1117020816129196200) (lf 6789194542823244169252) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3440987)) (node (node (lf 3825410069) (lf 139646433460300) (lf 3825410069) (lf 3825410069)) (node (lf 12819243169) (lf 5903651735997144842254) (lf 12819243169) (lf 12819243169)) (node (lf 141303419347121) (lf 14898823228) (lf 141303419347121) (lf 141303419347121)) (lf 1116987274514333740)) (node (node (lf 10847144904496058220550) (lf 1022405085873045518) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130856783528134) (lf 855765297222090772) (lf 130856783528134) (lf 130856783528134)) (lf 136905775325369) (lf 9060712524))) (node (node (node (lf 122887) (lf 1080958476891324460) (lf 122887) (lf 122887)) (node (lf 8781505959783715651750) (lf 1022421580158320678) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 17114587351) (lf 1153040262198132762) (lf 17114587351) (lf 17114587351)) (lf 3309861)) (node (node (lf 3288473615) (lf 126455917805670) (lf 3288473615) (lf 3288473615)) (node (lf 1107989974287270038) (lf 17181925598) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 2056431) (lf 8560118003799113007142) (lf 2056431) (lf 2056431)) (lf 3506539)) (node (node (lf 12550627475) (lf 8322318426) (lf 12550627475) (lf 12550627475)) (node (lf 14161600707) (lf 828740400788733966) (lf 14161600707) (lf 14161600707)) (node (lf 2023669) (lf 1153030369411907652) (lf 2023669) (lf 2023669)) (lf 12080685132)) (node (node (lf 7046766629) (lf 124804502355988) (lf 7046766629) (lf 7046766629)) (node (lf 6107619411) (lf 720658407778156566) (lf 6107619411) (lf 6107619411)) (lf 1024123) (lf 9060483162))) (node (node (node (lf 598033) (lf 95665833902126) (lf 598033) (lf 598033)) (node (lf 132503030849709) (lf 1044959919931719728) (lf 132503030849709) (lf 132503030849709)) (node (lf 108203214782563847118798918) (lf 828750297735561248) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506491)) (node (node (lf 1812111379) (lf 102261024571450) (lf 1812111379) (lf 1812111379)) (node (lf 16711622825) (lf 720652911562194956) (lf 16711622825) (lf 16711622825)) (node (lf 8389500973) (lf 122057602334768) (lf 8389500973) (lf 8389500973)) (lf 3219847)) (node (node (lf 4228128795) (lf 1117019159478976612) (lf 4228128795) (lf 4228128795)) (node (lf 1646665) (lf 1153030365788028942) (lf 1646665) (lf 1646665)) (lf 2007157) (lf 12080611335)) (node (node (lf 3959808043) (lf 1022425977131155478) (lf 3959808043) (lf 3959808043)) (node (lf 16443449493) (lf 1153018271696814102) (lf 16443449493) (lf 16443449493)) (lf 14093884496544902529086) (lf 8926494816)))) (node (node (node (node (lf 155659) (lf 136348502556792) (lf 155659) (lf 155659)) (node (lf 130304007577741) (lf 1022413883174158368) (lf 130304007577741) (lf 130304007577741)) (node (lf 118211661586583) (lf 122055857668118) (lf 118211661586583) (lf 118211661586583)) (lf 3211529)) (node (node (lf 1006739467) (lf 12080382028) (lf 1006739467) (lf 1006739467)) (node (lf 12550824083) (lf 1022424880303865918) (lf 12550824083) (lf 12550824083)) (node (lf 62129454227497) (lf 7969885240535582031904) (lf 62129454227497) (lf 62129454227497)) (lf 3359063)) (node (node (lf 1237015) (lf 6711623756) (lf 1237015) (lf 1237015)) (node (lf 12819325103) (lf 999880490666328078) (lf 12819325103) (lf 12819325103)) (node (lf 1958063) (lf 1153040264211398712) (lf 1958063) (lf 1958063)) (lf 837764092583575559)) (node (node (lf 8338730055520019054755) (lf 1022413881831981068) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663171) (lf 7231844334202947633172) (lf 1663171) (lf 1663171)) (lf 2089207) (lf 8926265420))) (node (node (node (lf 1597587) (lf 837764093791649836) (lf 1597587) (lf 1597587)) (node (lf 91277957880799342247591950) (lf 124805576097828) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12691900407449987383320) (lf 828746997858500634) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3326229)) (node (node (lf 11610988683) (lf 12080611418) (lf 11610988683) (lf 11610988683)) (node (lf 12416508055) (lf 124809065988176) (lf 12416508055) (lf 12416508055)) (node (lf 893003) (lf 1153018272636338212) (lf 893003) (lf 893003)) (lf 3318163)) (node (node (lf 5973155865) (lf 1035945568885276758) (lf 5973155865) (lf 5973155865)) (node (lf 17248493745) (lf 1153006176531857422) (lf 17248493745) (lf 17248493745)) (node (lf 1085498367919587504) (lf 17181687868) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 1144008871808172039)) (node (node (lf 11745419427) (lf 124804099866638) (lf 11745419427) (lf 11745419427)) (node (lf 130856783495310) (lf 122055723450388) (lf 130856783495310) (lf 130856783495310)) (lf 136905641238713) (lf 117656804655190))) (node (node (node (lf 1171591) (lf 98967724064814) (lf 1171591) (lf 1171591)) (node (lf 1450033) (lf 1022435873809694758) (lf 1450033) (lf 1450033)) (node (lf 193520556769312) (lf 6125057710773940551712) (lf 193520556769312) (lf 193520556769312)) (lf 3457327)) (node (node (lf 5435957261) (lf 1144046258828066928) (lf 5435957261) (lf 5435957261)) (node (lf 1515577) (lf 1152999579327774732) (lf 1515577) (lf 1515577)) (node (lf 1859755) (lf 1153040263003439142) (lf 1859755) (lf 1859755)) (lf 3457393)) (node (node (lf 10805797005) (lf 1117024657037197402) (lf 10805797005) (lf 10805797005)) (node (lf 109964384813188) (lf 855761998687207438) (lf 109964384813188) (lf 109964384813188)) (node (lf 2007219) (lf 17181687888) (lf 2007219) (lf 2007219)) (lf 12080685146)) (node (node (lf 11342766245) (lf 124804502519828) (lf 11342766245) (lf 11342766245)) (node (lf 14430134467) (lf 7969714098252183502870) (lf 14430134467) (lf 14430134467)) (lf 2089211) (lf 131950321729626))) (node (node (node (lf 79791760605869320014184452) (lf 1080959576402952238) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879686313) (lf 1022425979412856888) (lf 11879686313) (lf 11879686313)) (node (lf 128108608413863) (lf 1153022670414479392) (lf 128108608413863) (lf 128108608413863)) (lf 3547567)) (node (node (lf 12013707411) (lf 1080966172667281466) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665754) (lf 1153011673955860492) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1957999) (lf 1153025970023153712) (lf 1957999) (lf 1957999)) (lf 3441021)) (node (node (lf 1812127759) (lf 136347764326500) (lf 1812127759) (lf 1812127759)) (node (lf 7047028807) (lf 1153040261392826382) (lf 7047028807) (lf 7047028807)) (lf 2040053) (lf 963872580610506757)) (node (node (lf 11611234467) (lf 138003608682518) (lf 11611234467) (lf 11611234467)) (node (lf 16443285653) (lf 999900282412793878) (lf 16443285653) (lf 16443285653)) (lf 141304358756543) (lf 136348368306276)))) (node (node (node (node (lf 548883) (lf 810743601981407276) (lf 548883) (lf 548883)) (node (lf 8707655931444491223180) (lf 1022424878290599968) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 135804116066455) (lf 140752387751958) (lf 135804116066455) (lf 135804116066455)) (lf 3326217)) (node (node (lf 11476770955) (lf 139650057355340) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025317) (lf 1044959920871243838) (lf 134702591025317) (lf 134702591025317)) (node (lf 132506789404873) (lf 122056528756768) (lf 132506789404873) (lf 132506789404873)) (lf 3178841)) (node (node (lf 14429642899) (lf 126450683117644) (lf 14429642899) (lf 14429642899)) (node (lf 17114325167) (lf 6051207674188580175886) (lf 17114325167) (lf 17114325167)) (node (lf 62129454063665) (lf 891817184522125372) (lf 62129454063665) (lf 62129454063665)) (lf 963864887183458348)) (node (node (lf 99517413531813) (lf 124803965648908) (lf 99517413531813) (lf 99517413531813)) (node (lf 12249124497688531386380) (lf 8560009907512451268628) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2039929) (lf 9060515916))) (node (node (node (lf 172037) (lf 94566322110508) (lf 172037) (lf 172037)) (node (lf 105015240155303) (lf 1022435873675477028) (lf 105015240155303) (lf 105015240155303)) (node (lf 16711885001) (lf 972862187813437466) (lf 16711885001) (lf 16711885001)) (lf 3277079)) (node (node (lf 3154255887) (lf 12080611424) (lf 3154255887) (lf 3154255887)) (node (lf 12819259543) (lf 17181728848) (lf 12819259543) (lf 12819259543)) (node (lf 614443) (lf 999903581887250468) (lf 614443) (lf 614443)) (lf 3490145)) (node (node (lf 14563877015) (lf 9372026971011221946454) (lf 14563877015) (lf 14563877015)) (node (lf 140750240546992) (lf 999887087736193038) (lf 140750240546992) (lf 140750240546992)) (node (lf 974965) (lf 122058542022718) (lf 974965) (lf 974965)) (lf 95666437881902)) (node (node (lf 8486285992611741450374) (lf 140754333843470) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62128917192781) (lf 5903651740395191353366) (lf 62128917192781) (lf 62128917192781)) (lf 141303956054201) (lf 1080981567239487574))) (node (node (node (lf 57349) (lf 1144013273076580398) (lf 57349) (lf 57349)) (node (lf 62125695688721) (lf 1022418282294476848) (lf 62125695688721) (lf 62125695688721)) (node (lf 1892579) (lf 1153011675298037792) (lf 1892579) (lf 1892579)) (lf 3309873)) (node (node (lf 9731956877) (lf 1080966172667117626) (lf 9731956877) (lf 9731956877)) (node (lf 1405189058262794264) (lf 7010438364923710062604) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 9224444023323630321834) (lf 999900284157624368) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3252619)) (node (node (lf 1269901) (lf 139646433460314) (lf 1269901) (lf 1269901)) (node (lf 98531217821732469624815622) (lf 1044913185855340558) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2023603) (lf 12080414727)) (node (node (lf 11879653541) (lf 140754333892628) (lf 11879653541) (lf 11879653541)) (node (lf 14564352149) (lf 999889287296352278) (lf 14564352149) (lf 14564352149)) (lf 1711436586065756220) (lf 9060712538))) (node (node (node (lf 1646727) (lf 102266661601338) (lf 1646727) (lf 1646727)) (node (lf 16174686377) (lf 140752723574840) (lf 16174686377) (lf 16174686377)) (node (lf 9076870068535266394278) (lf 972865486348320800) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342661)) (node (node (lf 14161207443) (lf 1144016568390025274) (lf 14161207443) (lf 14161207443)) (node (lf 1126004372998078634) (lf 999895883695128588) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8523735143) (lf 140749300170800) (lf 8523735143) (lf 8523735143)) (lf 3359103)) (node (node (lf 1318945) (lf 1080990362728530022) (lf 1318945) (lf 1318945)) (node (lf 5973352521) (lf 5903633724897170210836) (lf 5973352521) (lf 5973352521)) (lf 8523817079) (lf 102261024309253)) (node (node (lf 11745452171) (lf 1022408385213284378) (lf 11745452171) (lf 11745452171)) (node (lf 48934106488855) (lf 972859988790181910) (lf 48934106488855) (lf 48934106488855)) (lf 9445881521099197104318) (lf 1080990363332509798)))) (node (node (node (node (lf 1138823) (lf 98967589961772) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 124809469231136) (lf 1433647) (lf 1433647)) (node (lf 9076798001593970114710) (lf 7969714100451206758426) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293453)) (node (node (lf 13624270987) (lf 1117010367412633686) (lf 13624270987) (lf 13624270987)) (node (lf 1098979476296319124) (lf 1022435875822960708) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136905372803241) (lf 1044957170078908448) (lf 136905372803241) (lf 136905372803241)) (lf 3293529)) (node (node (lf 2214797335) (lf 131949717749836) (lf 2214797335) (lf 2214797335)) (node (lf 17114325167) (lf 675618014800035854) (lf 17114325167) (lf 17114325167)) (node (lf 13577312604388730732592) (lf 1044939574134423612) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 1035922481221517356)) (node (node (lf 810742502000967812) (lf 140752723214348) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 16040845511) (lf 792714902304587796) (lf 16040845511) (lf 16040845511)) (lf 13872496543863466033208) (lf 131950455947340))) (node (node (node (lf 1220741) (lf 1080958476085887020) (lf 1220741) (lf 1220741)) (node (lf 131403519221903) (lf 140754334023716) (lf 131403519221903) (lf 131403519221903)) (node (lf 1558312547387064346) (lf 999903581216161818) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3178789)) (node (node (lf 783705509597364358) (lf 136351522422884) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16577454231) (lf 140752723837016) (lf 16577454231) (lf 16577454231)) (node (lf 2056429) (lf 6789194543922755797030) (lf 2056429) (lf 2056429)) (lf 3359079)) (node (node (lf 14564139161) (lf 126450683084890) (lf 14564139161) (lf 14564139161)) (node (lf 4765294659) (lf 1153012773601722382) (lf 4765294659) (lf 4765294659)) (node (lf 974899) (lf 1044957172092174398) (lf 974899) (lf 974899)) (lf 1116988374160179246)) (node (node (lf 3825541159) (lf 1022407285298987028) (lf 3825541159) (lf 3825541159)) (node (lf 12396716465226405969936) (lf 8559982887014198624278) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 9445854497302812229816) (lf 1117010364392734806))) (node (node (node (lf 598023) (lf 963865984212058158) (lf 598023) (lf 598023)) (node (lf 11216124826914795126800) (lf 1022425978875985968) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 107598678076773038304280644) (lf 792721500716531744) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277113)) (node (node (lf 11879456909) (lf 963872581281824826) (lf 11879456909) (lf 11879456909)) (node (lf 1515689) (lf 6051252709085342334988) (lf 1515689) (lf 1515689)) (node (lf 7584194605) (lf 882802288551755824) (lf 7584194605) (lf 7584194605)) (lf 3449251)) (node (node (lf 1220749) (lf 126452159529056) (lf 1220749) (lf 1220749)) (node (lf 15503777987) (lf 999903580410855438) (lf 15503777987) (lf 15503777987)) (lf 1859795) (lf 136351522529400)) (node (node (lf 15637815465) (lf 1022408384944848918) (lf 15637815465) (lf 15637815465)) (node (lf 2007257) (lf 999890386807996438) (lf 2007257) (lf 2007257)) (lf 1720444884832141422) (lf 6711672837))) (node (node (node (lf 1646725) (lf 102266661797946) (lf 1646725) (lf 1646725)) (node (lf 1482931) (lf 124807857881148) (lf 1482931) (lf 1482931)) (node (lf 62129454243941) (lf 7969849211738563002400) (lf 62129454243941) (lf 62129454243941)) (lf 3342663)) (node (node (lf 1220629) (lf 9372026955618059157562) (lf 1220629) (lf 1220629)) (node (lf 68723570860077) (lf 140746884087820) (lf 68723570860077) (lf 68723570860077)) (node (lf 17114734831) (lf 855785088431390776) (lf 17114734831) (lf 17114734831)) (lf 3473791)) (node (node (lf 1319065) (lf 1144040757646032998) (lf 1319065) (lf 1319065)) (node (lf 14564270279) (lf 675621313334919188) (lf 14564270279) (lf 14564270279)) (lf 8523800663) (lf 1116994971095728186)) (node (node (lf 33538124898341) (lf 124804905173018) (lf 33538124898341) (lf 33538124898341)) (node (lf 119311441748119) (lf 7231979443291280621590) (lf 119311441748119) (lf 119311441748119)) (lf 17249018097) (lf 1144040758250029158))))) (node (node (node (node (node (lf 155655) (lf 1144046255204073479) (lf 155655) (lf 155655)) (node (lf 97318390292645) (lf 140754333941786) (lf 97318390292645) (lf 97318390292645)) (node (lf 135804250415255) (lf 999906879482658838) (lf 135804250415255) (lf 135804250415255)) (lf 3514795)) (node (node (lf 1646745) (lf 1144016572014116922) (lf 1646745) (lf 1646745)) (node (lf 1466531) (lf 127558583386172) (lf 1466531) (lf 1466531)) (node (lf 62129454243881) (lf 8560172043696106668064) (lf 62129454243881) (lf 62129454243881)) (lf 3244369)) (node (node (lf 1253525) (lf 1117010363385823308) (lf 1253525) (lf 1253525)) (node (lf 8523341883) (lf 140752387670028) (lf 8523341883) (lf 8523341883)) (node (lf 16040911023) (lf 122058139369528) (lf 16040911023) (lf 16040911023)) (lf 98967590314028)) (node (node (lf 11476967587) (lf 1022405085738827788) (lf 11476967587) (lf 11476967587)) (node (lf 1044953874296258756) (lf 6493974571253223391252) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 2040055) (lf 1144016568994218042))) (node (node (node (lf 1335435) (lf 1116991675178090540) (lf 1335435) (lf 1335435)) (node (lf 34637770711055) (lf 1022408385884373028) (lf 34637770711055) (lf 34637770711055)) (node (lf 66526963769369) (lf 792718200839471130) (lf 66526963769369) (lf 66526963769369)) (lf 3227925)) (node (node (lf 9887652990688889487364) (lf 126455917625434) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12416606359) (lf 1022435875957178438) (lf 12416606359) (lf 12416606359)) (node (lf 9150666052579047833768) (lf 792723698397610020) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3473755)) (node (node (lf 5972893717) (lf 1080981565830021206) (lf 5972893717) (lf 5972893717)) (node (lf 17248542897) (lf 7010456380421731205134) (lf 17248542897) (lf 17248542897)) (node (lf 141303419314353) (lf 17180524604) (lf 141303419314353) (lf 141303419314353)) (lf 1116987273641295879)) (node (node (lf 10847144907794660253702) (lf 1022408384407977998) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 122059348295822) (lf 140747420958740) (lf 122059348295822) (lf 122059348295822)) (lf 141303956283625) (lf 139647037456460))) (node (node (node (lf 188423) (lf 9372062976718496792620) (lf 188423) (lf 188423)) (node (lf 8781505959783715651726) (lf 1022424878693253158) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 17047478486) (lf 1044957169676255258) (lf 17047478486) (lf 17047478486)) (lf 3162407)) (node (node (lf 5435957263) (lf 1144040761269928038) (lf 5435957263) (lf 5435957263)) (node (lf 1107986675349635222) (lf 140753059471464) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1958091) (lf 1153022670817132582) (lf 1958091) (lf 1958091)) (lf 3285391)) (node (node (lf 12550627467) (lf 139646433263706) (lf 12550627467) (lf 12550627467)) (node (lf 8338874188302428700867) (lf 7010591488410552565774) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2056437) (lf 1044942872669454404) (lf 2056437) (lf 2056437)) (lf 12080701516)) (node (node (lf 3825606697) (lf 1022421578950361108) (lf 3825606697) (lf 3825606697)) (node (lf 1761491) (lf 7010483406417541988374) (lf 1761491) (lf 1761491)) (lf 1040507) (lf 8926298202))) (node (node (node (lf 335897) (lf 8855473078959908634670) (lf 335897) (lf 335897)) (node (lf 11879702697) (lf 140752723509296) (lf 11879702697) (lf 11879702697)) (node (lf 108203214782563847118798886) (lf 7969822190140798730272) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522875)) (node (node (lf 1812127763) (lf 1080966172667232314) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 8560009903114404757516) (lf 1531963) (lf 1531963)) (node (lf 7315497005) (lf 1044931877553012784) (lf 7315497005) (lf 7315497005)) (lf 3375485)) (node (node (lf 2214780943) (lf 126452159529060) (lf 2214780943) (lf 2214780943)) (node (lf 4899528773) (lf 122055320797198) (lf 4899528773) (lf 4899528773)) (lf 8389599349) (lf 12080701564)) (node (node (lf 3959775267) (lf 124804636737558) (lf 3959775267) (lf 3959775267)) (node (lf 2007237) (lf 828744798835245078) (lf 2007237) (lf 2007237)) (lf 141304358953183) (lf 126452763508836)))) (node (node (node (node (lf 286731) (lf 1144050653854679160) (lf 286731) (lf 286731)) (node (lf 130303739076749) (lf 1022418281220735008) (lf 130303739076749) (lf 130303739076749)) (node (lf 135804653068487) (lf 140747555340310) (lf 135804653068487) (lf 135804653068487)) (lf 3227913)) (node (node (lf 1812045835) (lf 131953475846220) (lf 1812045835) (lf 1812045835)) (node (lf 101716973740197) (lf 124807321092158) (lf 101716973740197) (lf 101716973740197)) (node (lf 66528037642313) (lf 8560181050895361425440) (lf 66528037642313) (lf 66528037642313)) (lf 3408215)) (node (node (lf 5838659603) (lf 8322236492) (lf 5838659603) (lf 5838659603)) (node (lf 17114325179) (lf 1153002877996924942) (lf 17114325179) (lf 17114325179)) (node (lf 1974385) (lf 1044957171689521208) (lf 1974385) (lf 1974385)) (lf 94566926090284)) (node (node (lf 1351717) (lf 1022418279878557708) (lf 1351717) (lf 1351717)) (node (lf 1663115) (lf 720657309608706068) (lf 1663115) (lf 1663115)) (lf 16577781975) (lf 9060483148))) (node (node (node (lf 1597603) (lf 9150422824656682041388) (lf 1597603) (lf 1597603)) (node (lf 91277957943850287122169870) (lf 1022421580024102948) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14564384969) (lf 1153022670011826202) (lf 14564384969) (lf 14564384969)) (lf 3162391)) (node (node (lf 11611021453) (lf 139650057355354) (lf 11611021453) (lf 11611021453)) (node (lf 16577405095) (lf 15235530832) (lf 16577405095) (lf 16577405095)) (node (lf 892971) (lf 828752495416639524) (lf 892971) (lf 892971)) (lf 3375457)) (node (node (lf 10268893333) (lf 117656066457686) (lf 10268893333) (lf 10268893333)) (node (lf 17248493729) (lf 7010483402019495477262) (lf 17248493729) (lf 17248493729)) (node (lf 1153054011731837104) (lf 140753058463804) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 98967724531758)) (node (node (lf 127005338427555) (lf 138003608616974) (lf 127005338427555) (lf 127005338427555)) (node (lf 1071978770662473870) (lf 999917874464882708) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 136905641107641) (lf 117656670470230))) (node (node (node (lf 1237127) (lf 98967724228654) (lf 1237127) (lf 1237127)) (node (lf 26941189365801) (lf 1044959919260631078) (lf 26941189365801) (lf 26941189365801)) (node (lf 193520556703776) (lf 6789140497428692369440) (lf 193520556703776) (lf 193520556703776)) (lf 3211569)) (node (node (lf 3288604689) (lf 136351522455672) (lf 3288604689) (lf 3288604689)) (node (lf 171527639466008) (lf 5903624713299868942348) (lf 171527639466008) (lf 171527639466008)) (node (lf 2056395) (lf 140752387883046) (lf 2056395) (lf 2056395)) (lf 3482023)) (node (node (lf 1319067) (lf 131949717749850) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 78070694772750) (lf 1630279) (lf 1630279)) (node (lf 2056439) (lf 140752388292696) (lf 2056439) (lf 2056439)) (lf 12080685152)) (node (node (lf 11879653543) (lf 1022435872601735188) (lf 11879653543) (lf 11879653543)) (node (lf 14430134419) (lf 999887088273063958) (lf 14430134419) (lf 14430134419)) (lf 2056379) (lf 131950455947354))) (node (node (node (lf 1187975) (lf 9372026949020989390894) (lf 1187975) (lf 1187975)) (node (lf 11879686289) (lf 124806918438968) (lf 11879686289) (lf 11879686289)) (node (lf 131407143297191) (lf 855771894291857440) (lf 131407143297191) (lf 131407143297191)) (lf 3195205)) (node (node (lf 14161191059) (lf 102262903668794) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550600218) (lf 1153012773467504652) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7584211047) (lf 1153029268558086192) (lf 7584211047) (lf 7584211047)) (lf 3473789)) (node (node (lf 4228079639) (lf 1144050653250650212) (lf 4228079639) (lf 4228079639)) (node (lf 5436416069) (lf 1044957168870948878) (lf 5436416069) (lf 5436416069)) (lf 16712114357) (lf 963872583764852794)) (node (node (lf 12550774955) (lf 1044959918186889238) (lf 12550774955) (lf 12550774955)) (node (lf 1098997070428668052) (lf 1153022669743390742) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 140204310257855) (lf 136347495727111)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837768498280611884) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062946280693907596) (lf 1022425977802244128) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9076798002144061571270) (lf 1153049058022850582) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195149)) (node (node (lf 13624254603) (lf 117659824504918) (lf 13624254603) (lf 13624254603)) (node (lf 134702322458773) (lf 140750239850558) (lf 134702322458773) (lf 134702322458773)) (node (lf 132506789404841) (lf 1044923081460154400) (lf 132506789404841) (lf 132506789404841)) (lf 3211609)) (node (node (lf 963853893275631750) (lf 131948912345164) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12819325103) (lf 6789077437138304417806) (lf 12819325103) (lf 12819325103)) (node (lf 13577312605488510992464) (lf 104458973855804) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 94564040146951)) (node (node (lf 6641602578041397330052) (lf 1022435872064864268) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14966939847) (lf 1153009475469443092) (lf 14966939847) (lf 14966939847)) (lf 66527500640313) (lf 126452763508812))) (node (node (node (lf 303109) (lf 1035922479141044268) (lf 303109) (lf 303109)) (node (lf 97318524477583) (lf 124809469263908) (lf 97318524477583) (lf 97318524477583)) (node (lf 16711884953) (lf 1044919782925107226) (lf 16711884953) (lf 16711884953)) (lf 3211553)) (node (node (lf 9961448974183116652550) (lf 139650057355360) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12013854871) (lf 17181925456) (lf 12013854871) (lf 12013854871)) (node (lf 109412288176133264657432618) (lf 1153025969217847332) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3514795)) (node (node (lf 12416393365) (lf 1117010363654537302) (lf 12416393365) (lf 12416393365)) (node (lf 140750240546976) (lf 1153009475066789902) (lf 140750240546976) (lf 140750240546976)) (node (lf 958547) (lf 140750239694910) (lf 958547) (lf 958547)) (lf 95666437914670)) (node (node (lf 1384489) (lf 1022399588717477908) (lf 1384489) (lf 1384489)) (node (lf 62127843418129) (lf 693636810013884438) (lf 62127843418129) (lf 62127843418129)) (lf 136904835801273) (lf 1080981565829988359))) (node (node (node (lf 139271) (lf 8855274920576303972398) (lf 139271) (lf 139271)) (node (lf 62125695672337) (lf 124806381404208) (lf 62125695672337) (lf 62125695672337)) (node (lf 1859779) (lf 8560036935707285307424) (lf 1859779) (lf 1859779)) (lf 3178809)) (node (node (lf 10805715087) (lf 102262903504954) (lf 10805715087) (lf 10805715087)) (node (lf 1405189058262794264) (lf 999881590043754508) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1941613) (lf 8560118009296671146032) (lf 1941613) (lf 1941613)) (lf 3375481)) (node (node (lf 10805747853) (lf 126450683117664) (lf 10805747853) (lf 10805747853)) (node (lf 14430052551) (lf 140747018305550) (lf 14430052551) (lf 14430052551)) (lf 2056419) (lf 126455917879398)) (node (node (lf 12416524453) (lf 1022401787874983958) (lf 12416524453) (lf 12416524453)) (node (lf 1728661) (lf 8560027923010472411158) (lf 1728661) (lf 1728661)) (lf 1711436586065690684) (lf 139646433181701))) (node (node (node (lf 1187973) (lf 963872586918969402) (lf 1187973) (lf 1187973)) (node (lf 16174686353) (lf 140754334187576) (lf 16174686353) (lf 16174686353)) (node (lf 9076843046387410583718) (lf 122056528592928) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3162439)) (node (node (lf 12013756563) (lf 8855473085556978401338) (lf 12013756563) (lf 12013756563)) (node (lf 1126004372998078618) (lf 1153018271025725452) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7449927727) (lf 1153040263674527792) (lf 7449927727) (lf 7449927727)) (lf 3383707)) (node (node (lf 6509830169) (lf 9372026979807314968678) (lf 6509830169) (lf 6509830169)) (node (lf 7047094345) (lf 6789077440436839301140) (lf 7047094345) (lf 7047094345)) (lf 8121147495) (lf 102263507648570)) (node (node (lf 12550758563) (lf 1022418280818081818) (lf 12550758563) (lf 12550758563)) (node (lf 12618104419557713788998) (lf 122055857504278) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 9408965512754617893054) (lf 1117019160351539302)))) (node (node (node (node (lf 1204359) (lf 98967590010924) (lf 1204359) (lf 1204359)) (node (lf 34637904994347) (lf 138003608764448) (lf 34637904994347) (lf 34637904994347)) (node (lf 1777753) (lf 999887088541499418) (lf 1777753) (lf 1777753)) (lf 3326221)) (node (node (lf 11476885643) (lf 117659824783446) (lf 11476885643) (lf 11476885643)) (node (lf 9002839869819446395028) (lf 124809469526084) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117024664621465800) (lf 140752387833888) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3342681)) (node (node (lf 3825410071) (lf 1144046255204073548) (lf 3825410071) (lf 3825410071)) (node (lf 12819308721) (lf 999881590177972238) (lf 12819308721) (lf 12819308721)) (node (lf 132507192074417) (lf 140750239547452) (lf 132507192074417) (lf 132507192074417)) (lf 1035922479140667399)) (node (node (lf 810742502202318980) (lf 140754333827084) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14966907023) (lf 999895884231999508) (lf 14966907023) (lf 14966907023)) (lf 13872496543862660726840) (lf 136348368306252))) (node (node (node (lf 1351813) (lf 1080958476085919788) (lf 1351813) (lf 1351813)) (node (lf 96218744414351) (lf 1022413883576811558) (lf 96218744414351) (lf 96218744414351)) (node (lf 1558312547386998810) (lf 1153025968546758682) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3195173)) (node (node (lf 1187857) (lf 139650057355364) (lf 1187857) (lf 1187857)) (node (lf 16577257623) (lf 140754334449752) (lf 16577257623) (lf 16577257623)) (node (lf 1941707) (lf 792724797909237798) (lf 1941707) (lf 1941707)) (lf 3424615)) (node (node (lf 7969822190145161576596) (lf 131948912312410) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 13356277955) (lf 792711603769704462) (lf 13356277955) (lf 13356277955)) (node (lf 811091) (lf 140752388079678) (lf 811091) (lf 811091)) (lf 95666572329006)) (node (node (lf 7046766631) (lf 1022408384810631188) (lf 7046766631) (lf 7046766631)) (node (lf 12396716473473078722576) (lf 1153006177068728342) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 9187586568371679461560) (lf 117656804884566))) (node (node (node (lf 335877) (lf 963865986091106350) (lf 335877) (lf 335877)) (node (lf 11216124826914795094032) (lf 124806381568048) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 107598678076773038304280612) (lf 999895885037305888) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309881)) (node (node (lf 11879587985) (lf 8855401027962940342330) (lf 11879587985) (lf 11879587985)) (node (lf 1515673) (lf 6493974566855176880140) (lf 1515673) (lf 1515673)) (node (lf 8389501029) (lf 891809487940714544) (lf 8389501029) (lf 8389501029)) (lf 3473785)) (node (node (lf 87971266199692) (lf 131949717749856) (lf 87971266199692) (lf 87971266199692)) (node (lf 127008023044291) (lf 8560145012202737745934) (lf 127008023044291) (lf 127008023044291)) (lf 1859763) (lf 136351522422791)) (node (node (lf 15637881001) (lf 1022413882503069718) (lf 15637881001) (lf 15637881001)) (node (lf 1777813) (lf 1153012774138593302) (lf 1777813) (lf 1777813)) (lf 14093884496544902529086) (lf 8926298208))) (node (node (node (lf 1253521) (lf 1035930180957028410) (lf 1253521) (lf 1253521)) (node (lf 12550840499) (lf 15234367548) (lf 12550840499) (lf 12550840499)) (node (lf 66527500755045) (lf 999903581618815008) (lf 66527500755045) (lf 66527500755045)) (lf 3375437)) (node (node (lf 1243006692703223812) (lf 1116994970491748410) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 173731159187500) (lf 999903580276637708) (lf 173731159187500) (lf 173731159187500)) (node (lf 1974511) (lf 122058139205688) (lf 1974511) (lf 1974511)) (lf 3506559)) (node (node (lf 1319057) (lf 1117024657305698416) (lf 1319057) (lf 1319057)) (node (lf 15638012103) (lf 7969669061156398088212) (lf 15638012103) (lf 15638012103)) (lf 7986798679) (lf 102262903357445)) (node (node (lf 33538393350181) (lf 1022435873004388378) (lf 33538393350181) (lf 33538393350181)) (node (lf 122610110881991) (lf 855766397941694486) (lf 122610110881991) (lf 122610110881991)) (lf 141304291852528) (lf 131949717749765))))))
set_option maxRecDepth 524288 in
private def p22573 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1404135852a9c030b842c385ba9bff0a141614dfd8862105a35dc6cf0d75119627a84648c1f1b54307806c8d0f0efc343806c8d731ae436e86ec9bf704cc04546d1846a06d2317c6e30c5d150e37586d10a851846308806c8c4b1a5c30bc6e50c49103e30b840f04c137e66f9860c8d331a6436a8df78c7205ea369c6dd0da6150a6fac6d50d31188637186209be71b9430b4df18276037c0454def809a014c1d4470785fa1c1a3e4c4370b791f1e3e487c70115184630880ff0d8e18a26c4c06d1b121a6a343c60f0daa1a1a139c2730115190636a86409ae304f40454d1384ee09d404546a183c60bf417746678a02091a221c2ef0cce110a336c2cb058603c409981168ccf199c33686aa89db113c68986a0897b35c44418da311a213b426084bd09720c3c17ac2f50be51a4636e86909ae335c44674de18cda199a6b8c8910b96378437386f70d4222ac1c58d709aaf098c122466186c20e922f1c263048d13b627688d11b46220c45585e3119213a441388cf05fa078c6f086e70dee19841838d568bc713b446884f11b46220c2e38def060e178a6f7c89109da234445584d71b52233a6f6c36108e537ae2be85dc89db13b44554de99aca1b9a6f3c519049a09126f2c3c5087913b62768883119e378437386f70d4222446f1c38b1bb937862e584d71b2e17426efc3c5087537762e58d71828610fa276c4c109da17b425e8d709bb71bac3584dd98af613d42ee4d9b8dea366a6ebc50d09a9368e6ea885103e6173c6b88da31bab22ac4678d6b02820c2427c85c70dea178a6e9c383011537466c4806c9b9f18e432dc6d50cb51a7634e865f8d5a197a6e6c3c507f1372e23684a485eb155417a4dc989e217726e3c5010a5d1b0e36184b69b8b140412246058c0a1ba26d3c5c90716138c6d34dc38b9e07cc18682f89b8307cc26a46098b921bd46cd86a10bba182429a86e70ba136ce37b86a09b37172421f843d096236ca6cac5c70bc532d61b08c9289db13b465a830b1a7d17d627e85f49ad70c2c35a4cb5860235aa276c30b09da1ad62e7828505ed13b6467814111561bd435a85c5196a13b42f18d948deb171437a86f90c12181437386a31b8132d635a8dc302aa2bfc68d85cf0eba0a1425082f50bfe07bc0fb8827040608146758cb504ea065a35acdc31ad5181e30386b49ad7173c6b58851061223441428d9b0941370e1808141119e171418788d1061a214427c85e30dea1be430486050dce1a8c4558dc1887e10f425685370ba136fe166824d06650f261e483cb006136f61c7838d006136ee2e385d10c9a177e2e3857b09ea177a6dcc4550a0a0d842c784789b6f115422c81b48d53181c3544db58dd61a8a57dcafb0d451afe35f86fa9b6714ec2ee4db188ae116401846818d9e1a026d7c5191b5b1ba437586ca9b5735543644da98716171c6d3c6f90c0a1a8c37a86090dce174429b843a9b4b171c2ef4da3861a2142326c64d0de936861428d9a8d7f1b7435f4d9f83c2094c1154d9d8992131417a46c18d8212da6cdc4c9098a0c2c17a4d9984e2084a6cbc56b1179365628488d08bbb171c2ee467f88760e5435086f70cfd364e350864d8dee1b9a2f2c6cf0c9908c62e381e5060a08c42f28d918c9a1b3c37e4d8f8b0e363617085be9b170b54036865d1b131b1c30844698512158c07a82c484730144234823903690a8e01f81cd030a066a14cc2990a9a0a8a076c0ef01da158a02fc06300be023c0534d8784fe0bd26c2c593022d354e13e82c4992716446a94c8d8aaa158420b4c8b991632341b48c9299170dac1ba8c8a9b0700f409b808a9b03115423784d4992f06140cc4c8f8ae20a720f6c05103d607b40da4c87839e07341094c85990a321c1b78c969907320c6478367190d320e1b68373190532161bb83731909315e2e781ef09a931366268c570372314a626c1bf038a31326bfc05103a2022a6bec1c7059d0006007800103860642207c6e50c9d102620784090ac535ee029837f011535e6191831f18c518fe372863e9aef0c841958cda9aeb0c841978cca8cef1b8c33b4d738b9a16046b645d98b8a198433286090c0e1b9c354843d087e14dc25685d89adb142c18a85f29acb1bdc3304d6191ee112a689c6f70d5d2bee30286f892ef344c57d83931a2d25ce2e78d608cc7171c33186650c0a181c37c86a90bba12c421f496385c60a72433c97710ce25d24a4c14305e523de6aa86ae90cf171c43388f7129218243738d650ad6258a4a4c3070b8e198437a85e10bc614f425982f302862522433c5c71ada35d44b986e70c121bd42f184f9062e219a4b9cd730b8e25cc0a08d770a6a14dc2f086f90c0a2524351843c92e7173c17d81ef12e621026bbc5c70282174425584ad0bc61be430289490d4610fa6bac5c71ad207cc0f78867108213e42f186f50c121b9c4b98d7384fe23026b8c28505e935b62e78d6c9adf1bac3314d6d86020c24433828503e60bd26b5c1f31ad30a146b3c5cf05e935962e884df12c5358e2e386a10d46182430286e70df2174425585dc9ac307bc17c4d5f8286079421e854105e535762e384f903c2177c6adc4b70df21b0637586c09ab3159c27185d29aaf17240a182ee9aab1bdc37a497389ca17442b28567118225cc171810b0539354e22a8507036611e2250c58d0bed127e24f80890941) (q (ReplayFast.packedGroup 6 0x17e440187ff11f6257c4bf81431d8221b42228933078a108c2bc843d0d4a1aac6d986910cea378435783f71b9a11341a7810d021e05a4649897506a23ac40a182ed0da207a40f181e705fe195400b4ec1828616342228933078a108c2bc843d0d4a1aac34886751bc2373475e810d1d6314e413d859d059a0b126b6c58d1ad9241614381b491f3376c75a85f911f2050c48286a90de23ac475fc2d904fa3ab2758ceb10ba2138c4474ebd8606079436848f991f2111446f8e3511a93aee18181e50d5637843684eb985c2388a75bc1eb042d3ad62c68e9386263a4a727c14305e1376e72783190b1a173440082851bb6359c26681f703f20f242b1857111953ace2c68e929c9f367414283190bf225ac41f86e71b66393c482496b8ace15ac4b5483f8ba2359c0f7883e9b3b0c64142858d1b393ac62b388c89d5f15b417085bc907f137c272883e920b11144824ead8216323a755c5d10c9a1782330c5050cc13aa604880309d07142c7414ea789ca1742752c43b087a0e2c0a188d49d47160c23c4ea184c60ce2171c56f05c616f274fcd631b3509fe2e785850ade0b8c13f8e2b053a054c17d4e9d8dea178274dc57102160fba74cc1f905f13a5e23d8474920b10fc21e838b078a241274ac14305e612d46ee4e938a1217ca748c5671c6d258e2b789629b3b36742f94e8f8a1607cc17a4d939b2610fa746c1f71acd3a2e28485f69d1309fc14e4e878a120eaa742c3270bed3a0e18a85f69d03185c3054e7f83de359a73ec6a90dfe178273dc5750ace39c273cc4df0ad617426c3c1ef1b0d39de0fb8e7583f20f22739c30d1c7539c66b1843b095a12c42e88e6f8c9a1772736c165089939ae35886af0c0a3554734c5d109561772733cd550876399625885dc9cc719342e94e6182c20fe272fc5030b120df41c284729cbb140c2c4847908e6074c2544e5b8de2174272cc0f11b09395e6da843a9cab0d2c335806c9ca702741d44e51993632441fa8bd29c9f050417b45438a861be2726c0990179392e2b684350b79392630286d89c8f077c2514e458ad211fc2cd4e438c96183271ece3d087d39066508c9b0b2e31b271fc60d0c96097a71ecd930ba538ee0f98d669c730444317860284d309a4133808a9c6f138c2e84e358ace38ce2718e0b1c5f364c2e84e1787fe10e2705c3c51c130e2c21d4de5966e05a45914ddf8b1611142f84da983aa067a6cfc1dd094535e6137826d0115357e1c5843e9293183432582608def108c2cc43a7898e0e9a375c33f06c517c628485f08dcb089434f46e3809638ba36ec0331c15110e2e584428cff172433f46db8606357a04ec04d013919b66ed866c85eb173417a46d589b236a2118c4f904611b462e5894888cb114c23246cf89d2385a366c0510da11b1e1428e088d8b171c6f246a18b961a82361c5c91bbd1af62798d9e8d6f0c846bc42ef8b960bba22ec45108b9064e01b8192832300dc0c8434b80720d2a053c033014d02a601980a8815700cc0554111808e044205bc045016d069602481a4834701240d14101806a04020d3c049034d03fe01a80fe86ab012c1aa435380960d4a2f0c5c70bc1119e22984668d5b1bdc35e468d8dee1a32339c6c70ce5190e36386428c371b1c30d46538d8e194a344c6c70d1119ee363867a8c031b5430046718daa19c2319c6d50c65189e36a86268cf31b5433c46938d6e1a4a341c6b70d051a7e36786c28d171b3c36646758dba1b6a335c66b0ce919f6335869e8cdf19ac34546698cd619f232ac6ad0cd1192e35686548c8f1ab432546458d5a191230ac6e50cdd184e3718646896f1b1425b406d8c2a01b2306c61300d9182e306806c8c07182c03640178c06005a300c601002d1a8e183814305da15042e382ef096a14f42598da50df21bac351844085e7172c17942ed8b960bb2178c5cb05e117462e285d08baf17142eb4d598b8a356221fc5c9087d10ee2e4843a887b172421e44418b92110222fc45108bd381e2e68e068beb17342fa4d85809e361211cc1cf0471361e2e78d86992f073464b4d6d8b9a35b20dac05103690d8e02983628be717342f945f18b9a17c22fbc5cd0bed12862e684a0833300fc0cc418d88b206321a3c457068d11e622a8478822f013c08b40bd809a02f2058c03b016111de22a847688eb115423a447388aa11ca0cbc03f032d067e01f819e833700fc0cd419d807e06721a6c04106990bde2e782f685f3173c17c42fb8b9e0bea70ec03f1c3938562748e149b6f01446db4d738bf235ca576c20303fe2bb2718c56d0b7538be1b48686813b02f404d809d09a930966128c5902c62cf2625cb7302c6312a716c36308ae0d142b14e2b899a07e40fb85631c530f341e780309c4f31e469384491a55389626684cb014636c2702c455036638126f6c58509fe11542498dec8f9315b43e44e238b0a15b421885bc9c4313e427a88688b870f1c1f745c18b8215142e14e1f826a04cc2de4e1d80e600840cd4ddb809e014416546e99bb61ba270dc1251b1538662b584df0ba717142e945d58b8a1752702c4930b063812115c24d0455385e138821a9c2300f401f8e109c2b00ec01f826503d60852709c03d007e1d8c708c2e30531383e264852e9c1b06e45274df99bf201b2705c06d1bf202aa704c2e106160b0a703c4fd0be5381627d84749c07) (ReplayFast.packedGroup 6 0x11647a3c1d903353d161e2843c9e87115422b83ff06c5096e111825a9e832af455a84491445362601e8d889e7f115403a807309453c5e72182589dbf0a8c1224e2d83ae066a6e5c1cf0369362607580931b611fbe22a875f810e0214251469d89e215d46d2441586fe372a084c04702122c8a206cd8908510b5616a869d08550d1625c84c1048d0426025804916ca2cf4206846d08de11c43af81090b723c5c2dd41098212012459e82ad1696012c5b2840d08da2dcc20a834516d910560248b3d02120a8c59d89b3136a012c5b2840d08e211b45b982b708291d7e0258b6500922cf4206846d16e611c408489b51366153415682a316962cec3af8b6d082b0f4c20a8b62881b04240248b3d00962d9402789b513660afc15b82ad16961fbc202840d1c462db4716875f16e51fbe0248b3d00962d943758b630fde15b41518b3b1c5a10545b94e2d83a63b7a3f7c04b16ca1bac5a58049167a26d4716837d06fe392c5b682a316e62d8c3f78b3a9dbf0dfc252475f8ada0d162cb875e8213012459e804b16ca26d44d9857102120adc20641098ae2012459e804b16ca26d44d981091e7e04cc09a834516962db4236859716e5042600380591e7e042476f8b0f1dab3b5434b4f3f8ae2012459e89b513660ae415f82ad08d2045a76fc05900ba04c409a8b3716da3cf42164dcb83a6372a3f7c59708b61fba20ac45b0ea9103620684150ac50d160438363068a0afc76f4f3d88922da279dcd851dbd3ce60c281969d8b0f147624f37850a16441624e8d85163a32797c5811e5d169e2c185a70ac53cd606b8e4c9e670f1422045338afa0f1473845318a6612e42984f318262045a797c30f0be717e42f94f2d8af2108c724c5d11c921662356c6ad0dcd3cae377868b0a2d37de3078df69003161c2e788009e53032c12c80a71be6193a793c1d9033d3c961c1834c9e4709f42b14f2189e2136c1da85169e1b16442b14e758ac23c3473a82fa8dab13c436a85dc9e3f0a0c081829c9e3b042c14c4f1b9b5617722d1c0f301ea16ac2d185629e33089c0d14f178b6e169415684749e2b03d407985629e27031c05486190cf20d4a0d7c1f1035e3c4628382449e1f3c1c3014ee3826a3b8a786c28b03ee0bea785c0ff059e3c2632f862a9deb0d9c19e80ff1dea0d2a783c61303463c1610e80bc880711ac20183629e070324019804701c61842780c44900ce018c77fc17b0c6e3bf630b81008d3301ac03380630d3210a277dc5b7070a12921d6c33d06950e9e1d383ac9817012c0238c0a9a9f140c2fb425b8c1a192c12d466b8892353a30fc34b0cd6187a77cc08508713bde03f84389deb19ac3164ef3827610e26a8c5151aa136be26c8dae9de30db43074eef8b22141c0d984749ddb12fc26982128593070c01b8047023e3742160c2c90aaa0b02775c1df070a16dc2544ee9887215b42c1856287a70f4c1f085629d8f03547634ee781ee158a14bc0e301fd03b60ec802b01da0a5c0cd464580d2019403581910c8a18ac30e8ee581fe00340534ed980d2019400780131db13b8e20281169dc30ac415385629dbf0adc2b14edd8c823b6e30c80a69db3029c75880fe9daf039407f4ed58c2e03fa31ec1a50c2618f205bc08d016d3b4e2af8551058d3b460ea819a9b5f36bc2e84ecf83ae0662766c58705853b2e0c181a51d9311842524dd38082374a343c375089203443434ec7812202c2762c57908460fda761c6b908b93b061ba8ab09b772a9c526846315751afe25585d088cb15ec2ef86bf08c91bae1bd86ea965f060c0c848f78412066217fc56b1b7509fe47b844e821b14140d88478802f0bfc00b810d04fe17fa4a6c0ff0c2e18c217fc0171ad6053c17f88a8927f05b45974927850a0b121fdc1c51ba1043600b893f129e0c3c142858d1cfe20e427284451b3a249c2f585f9129a159c21185790ba21bb437886910cea181c2ce8599089a0b3423d817505860b140868ea507f60bcc199834f03ee073c23981b484ff1f343e7844704fe22a2758c61b0c513abe2ba85e09d57050417d4e8f86363a3a171c58705c53a961428e729bb715f42f0497f89c6175a48fc0f1022d23e629d84b10875235637f86f11b2a1784255883f8a6a1742400c2850ac51aae1a88d9a8cc715d475543518d561aa46f086ff11f10bce142830b1acd079e282858f06c211ca00bc01703ce0d442238ea50a76150440088fb1302050c1838ddd0cc612d417948019002366c0a188d51b4e20fa400c8fd1bc6247a1a8c28506160d444bf880510020c2c14285cf088e164c6b382f709a607dc0fc8e2b028a38a4018835b07ce0d1a087c30b021d25fe142830b05ee05040a78d9b05fe23324bac3090bc1079e00b86ab0d52378437f81e7088e20fc0a188f912d73afc46648f9860e36542f084b30a7a0bca41fc8fd1bb2219c1b08c9310ae1956184865490070b643ffc27d191d195627c8d9483cf0a1418581e706a317fc223858705c20b14208840b06a20b842c386c706160a142e78da11ace38ec19984cd03ee073c2b181b50b4f169c2394351829e0bda17fc30b05b20cda0f4c5871d5d079e18582850d521bfc22381e7130207a44bf82e105ee053c19b41e98aea37642f0897506120d84649886c83cf1aa4378830b050a3ae44b5883e821f0b8419b40179d6a17b447c8ddb0b1a))) (q (ReplayFast.packedGroup 6 0x22c05f842b0c220d9c66f8405087110ae0788c27011e006c1c2801f026a022c0348123024a316c669867b01ae3f3c6708b3f07e2101466f833d1e2510265ce8a5714b2102408d8127024a2f846718cd30b463c3478a440995e218d40708b9d0c620a4c012801f003600ac0168a5714b218441b28fd306d6337c1e4842b14ae29642aa846b06c610246724fd3973a2bc47ee8ce31fa633827eec63101c20a4c308836501fe18a430d802d14ae2964054808f184e03e407b85631fba338c2018cdf06d233827eec0e1052632fe7d58ce08c63011c65f8be084370e1431842118422130410d4f71819a3f2a786c4071f9d32fe016804b0092337c65f811506fe11b41b14ed580961842764c13b18b6336e672839f1fb1329e05f86108cf701fc7b88af10726338231ac0cd19c117be33b8352875b164425242938526334c0e58ce70386329c0de8cbf075a2f8452b8a590bde03ac0768c27057605bc66d463182763dc22f7c2930bde0a0c64745ef80560a4c66981c3194e06dc0cd45ad805606d41448f0c88570a242b143cb8bde338a157ced508550a4e012801f003600ac0168a5714b20a241498ca70372071465f8ce7055e0f2c2368fdb1c52158c2d6841487970b8466f8293194e06e465f82af038a339c14483ad17c201ac03381b701c2009400f801b0056295c52c83cb070a3f3c1f88e290222158c31a83e10cf6337419e8ec906a90f2e66f8293194e06e465f82af05120eb45f0806701c2009400f801b0056295c52c8ce307ea044431886350c2e19ec1e48563079633741f68fde879701ac19e835285270eb45f0806701c200b41e58591055e161c2c98cbf037e339c7e78ce31fb6337c1fa81110c62185c7ee82931fbf03fc5ce4fdd836e00ac0cd4fdb86fe0d8a7e7c13d0ce70e1421c43cb94b2295c1e5802b036e3f6a1d6c1b714ae29641d68cd3055a0ac433943ad875a06f40e18cbf0546329a7e4c57105453c062d78f14875b03a41d680f3191d0eb61d681b714ae296415685910ce732fc7ee81b9194d15be7e78c5a875b0eb467381bf039632fc1568cd2875b03a45ce806b00ce018c0db80e114ae29647808f150ade127c252850f06fe0e141c18cdf19c2338c66e80ff0c521a2433983ad07262bc40ad8c5b08920efa780c0e9173a03c461380f3036e007c00d8545053a04cc780808b1f9205fc62d4f0180d6019c070837f070a0e0c66f8ce119c6337407f86290ce60eb41c98af102b63c0462d4fdd81ea00ac7edc28f03353f6659f8fd782ce058c5f080f1184d3f56066839301513f4604780a89f83162c2228e8a9f7b0da41a945ef8bde3f046138fbd17c205bc7e84fd387260f6c66e4fd199b60ca46744fcf865e33a27dec5ef02763f0c2f78fbd1f97056c5784fbd9f82309c5ce80e50bde0f6c1ee8cdd0276295c52c81171e2a3ef4158837d19a6338466f81251deb0e4c77a4fc1829e17be2f783df173917be62d8ce51f820f6c1ee8cdd088e17bc6138fcb19c117be6728a5714b205840b28be119b617bc09a8fcd9e2a045a7e5c1551f5e2bc45f0839302ce038c77a8b3f073e337a7e4c16102ca2f841558cda9f8f0ad415e85629f83295c52c8fc09f8b18dc0bd4fc381d2045a7e0c123025204745ce8cd317c20f541f28ee09f7f00440544ef180963bc214ac019003a022a147c295051e158a772cdf31dc935f60928d7d1e133c240804fbd8b0e164c7794fbb9e2a3e821a0c34106993ee6147819a9f6f077c2524fb58a0a11d27d9c1231dad3ec604a809709a93ebe2008fa89f5b00d40bd86370c72185c307800701fd3ce60e68f388c2300d43084fab806a049c1ba86109f5304d448f4f718076036c04543998a1a3dc211ec39907421352119c233047a13527d3c02f06ba06d27d2c085010e11b42534fa3870612a27d0c1350802045a7cfc0491f3b183432f82ce9f3701241b684630c1a191c0d24625824e03fc31284289f33102c07a81169f2f06d401380bc832706e40c181929f2b0f1c218856d07dd3e4e4df846313953e461fa89ee990f321c36682c49f1f14547a64a91932a11244cb4a8f952211245474f8d813236c27c5c9ff089227f27c3c4cd1f0d0b6e16d895a9f13013c0288ed2935b030c4d64f8784323b4410b4f858a2a28627c1c46310cd3e064dd8f7f824e286a055c393019a02aa7bec15502b627ca7bdc12501fd246e23e891a9ef311547b1c8b9117a120c45d4e0d9ec62a841b78ab0944f289c7068a389eef149c24f4f758256048c4e74f69899a3da42ae855f0a9201441518db1053a0ab407d4f7381aa3dc604880bc9ed300fc01d82189b1313342af84590a92085c1098d891ed13dbe6e885970cba0b5a7b6c0c91ed7023c0534ed188b23b427b4c29d03353d4e7a988c29ecf29fc2248a80944f07140df8a269ecb00e401b8a309ec70ddc1b98a9a9dfb3bf43054f61819203444ca4f5f8c1e182c30c8ee58c2e3b927aec4c309960e927adc29312b53d6655884491575096e28a825a947f28fc53281bb149d28fe0e481bf147d3d0e1be8f429eaf287455ccaaf08922ae27aac9cf089227324dbc9cb07ea26da4d8c22313613d4e23e88c892b71164716495992b2255c244895a92b311fc24189589ea329bc5358393131d3d3e22d8a1493cb012c02389e49e9b033c4a44f4b958e2af42cb8a749e93) (q (ReplayFast.packedGroup 6 0x3c427fec3b508951c06211844a8d470de430744438d4637843808442883b0d8420e44d5873613527fdc207041613521acc4950b1e13ec1ac84729b7f13bc6df4ddf8bf6377a7fcc48908bd178e28585e29fef13642e84ff580fe09e27f9c35b068d3fc62ba8dc895f71b1457d8dea9fdf13c46f54fed88aa127c56346858b221a126e3c26b1b8d3fae13582429fd3132410b49578912255a6dfc4831f3636fc28c4fe783d6098c7744fe581ca35da7f1c0df039e09e27f0c549192e0a6a7efc3131f813f762c6831302313e1e1438f869fb300fc01e82a0969313d45a4435182860d4421e4dc18b9a142c6e04fd7863638ea7e9c50308e53f3e06b809c879f04541e780fa9f9716441614fc39d8e057a36dc5930db51a1628284728c2b18543424fb986ee183a7d6c58308e515562a685550b7d11e6028805308f13e8e0c281b488cf13bc241857708cd3e6e24185770b350636143818c9f0f0a2401844778b2211da177c441096a0bba7b8c1b305853a5e0d08e969ed300fc01d82109e27142c18e84a09e2300b40a44f0d81f205225f6c0dd01612d4e5fb816716a519ee634867b17d93c2e0f982f89e0712244bc44758b0611d2780c1d103693bee23e897c9ca7132426684d31ca53bde09a81169dd306cc7884969890625a272bcdeb078a395c37c4ee784e21aee274852e88bf1aec345845f03fe146276cc133022d3b2e0d985911dde0b0c23d82cd0b3506360f881ad03193b2626f856b08bd364e1c58d931cf1379e2838eef036611ec6f34e638a0207ac13284e9048a0a8c10941ef83de35a2221c1431b2a178425984b10a76110a71ec38b1c7936967318da49d6f06e47654e4582463eb216ac12d05a92d262e38b4887ff3d0c1ff42af824e0aba715c1bf1f35169e22a85a69b1312ec6c44d8589763da26bbc1251e151a1e09586868db7173c715467f871619fa2e5c5cb0db510260df84088b5b36dc2d64d71823a3c0a6adc1df1df5309e0ee8c269aa7049476b4d4f824603fa673c5771c89338e0eb8fb899c304bc7e14cdf83b23e8a597c1b9165d337625d8f86821b164408640b7818202da47bc1d511ed1b360e786cc8d8f161c363439981aa0e62084c0450211336e2c48d4e992f00fc64b4b4988a6356c2ef467b82ce2d22141c2830cf5334e1328eb6997f164423c4ca783b635c262dc1d5032d0fb61c184a487b30f641f685628a1b14347264c278a46082c13c4be180a206c40184b9d825a183a338c0390ce2183c005834a967f03647264af18992134c1d746459db2191252cce5d093d027e050809f09a919f619f834c8cf70a04018458b8b16381a31ac147028a36c2318c2330c5b036404e424981063bda121c2490992090a1a2c1eb04c60d1410b461f850a0c2c73f45a9850a0c2c2d445af85b2354a2d5c54d058916a617082c4852f046c14b43cb9b0a3e642b142938822045a08cc5fb1c0d03de1e580f717c203a45ce81190526038416e8f0b19a515be6f98fd0880f37443148ed6879703dc5f080e9173a0464042808914ae2964093812519c6334c2038f150b5e10e42008ce481ef03dc1f8856f079503e607c8ee68adf03dc1fa8cdf19ca0e7c59f856f184e3f5c0a78c5a82f302340bc456f81ee33941fa8cdf073e05b459f4409844e16a20bcc0c1015103de07b8c5b02f2046c08f8b9d19a603ac613816f1aed05e60bc81051739100e19e8fbc82f303844a680e1022103de023829301c200b408e8161184e03e407b80eb173a00d467080d102f238e21f0c18303450466082811884370df4045417986ca0ddc1b48ce719be295c52c836f06ea337467183e10806158a08ccce102f216ac098856f0436339c2048ce306f204645ce829301c2007c00d861101fe012c02280050c52337c59f861b01ae022c1bd8cdd1faa3f2a2d5c56f0436339c2048ce306f204645ce829318b633842248fac8b47012c6fb456f99c203440668fcb18b505e610d8ce70812338c1bc8119173a0a4c0708be1008e18440bc83f519ca168c66f417981fe18b433e8379055e10a42cb81790ade334a2d1c39f19c2031c59f44098812316c2d18cdb19bd168e67081190436339c5ce82930812316c068836d0096168a2d4c463034d16962d485a11e29102608c821b19ce2e74670840917c2011c7b883770526168e070861088d7023c7ea43ff86fa04ec1ff846a881304ec0168a5714b203d4079840919be0df4202846b9dd20d8a204c21b19ce33841bb813b02322e7414980e1003e006c025840919ba0e04653808a8813012c0788c2706ee00d4149815b15e2023c0668df91fa904665ce811900d2046c093812517c2338c66980f1184e1024578808f08d633742d18cdf067a10ac67045a394ae29641be8405080e3c0421c446b81e6295c52c838107a6101e2d28407087110ae1c9861f1fa910265ce81230855086e5ce801f081211ac091812718b6086c671446b88122e7400f801b08d6338c1c2821b18b6168c04580d51fb1168e09e80e119a60a4c785446b973a18c420480e1052633847d580d10857056c62d4409973a18c457884090856338c07082930c6a32fa215c6310526038400f801b070a16ac1f08cdd08562f8408d846b011610e405f861106ce337c1ff8ce488d7046c149813b1d92316c66f83671e0510ae1c286310526038400f801b026a) (ReplayFast.packedGroup 6 0x84c2a4855f053620aa408c6a10ca213342af84bb0a920ca4185829b042620ac2a4855f053620424b7c4c3097614ba4b5ca55145608044c749698386071c514490388aa116413a826b03691a8632881950abe152414d86a104e220ac2af8551032a1a8413582751b6e0b0c19384cd05e61524328855f0536234c408c88705fa2a22350c4cd05e61524328855f053612ec1098333060220ac46988bf110e1a840a188ae8ca31fbc0ca850f0aa2130c2af84bb08b22044768819b033a0a8c7a481b703f60b0c539852b14ca0ca451089690252194432d82ce9023065422c8903032a130c25d88110a5925a60e380cf04c109ce22c803f03aa09cc0cc484988aa115c20283628fdf11ec0ca84c3097614b43f7847b10920652481c1d504e20662424c5510986157c25d827504d636dc16183270a511fbe22a87ef05b2415a3f7c47b032a152482646358c6a0bea366c5510abe115422c82c50d9a3b4a36fcf4f14110b567b38a10832b11544b582d5032a3bec4b841958dbe15442af84550a92065424f87ef109207746cf83850b7a0c9c161905d1fc1212636f88119f12157c74b84cd097611642a4829b1e3e40e46d880ad042d1fbe16a88d2832b1b7c16a85510abe115422c854911a60a7414d87ef032a204413181b505860c9c700906c90230b5426682f31206204454386df1f1215442af84bb08aa116453282171b12280c1748a95062206d443982c7136203a40488db08fdf152436f855f05360b544b5855108b221247f08199058607541888a6504a621ca36fc2d50d730b6446942d592d60b5417082d912d2115424f895b059a136426684bb117e231c468856b09de3fb47cd832d0dbe2a1c1098ff910550b5616a845d0d721fbc53989d1024a25bc51c81c31afb3c24167496f9da235f453247ef92d60b5422e8455200d1ae635c855f0aa24164161831108aa127c837896f0fde115c75c8fdb022e3b2601280bd10d7130c26583a88d73115424f82d50aba115c2a485b11e4a0fba22ec55f0a920a7216ac2d51d7e22fa16acf8912d615442af8455020e41ac24f896f20de165483885b120d233841f8907305860c44194886b0d7211ec26c85190a2e034c2b58ec908ba07041b782d514e2286c52681291f3d41ce01e81051b62074c6db815302ba02ec7125071a0de115424f8eb919c141ae835906d0a920f7c6c7506b87be41aa435c4f309de21aa803c8bf08fa231a34dd00708b90b560c7841f0a2e146406981c105aa283c224869aa0df15442af82c51da60c44382506d8bfe3fb2835c96b0a9211ec6c78968a0d31b2c833c6051cf141960958df692f728ec533820113391c160e98db68d3728ac5388a0f14de00dc0958375085a1a6c6e8804b00921c145368a4103a635ea4b7c45501060204251496988aa25a4244847d12f525a622a896912dd418e28a8a66a0c315442af823b046e0b0a82fc0e91c493e165108f85141937e650a899313f603240918df89b97372c161505d84c636da82dc5bd070a367a7c6c0f11f1941662a884550a92127c0e985bd070a128a4d8c9b1149d415e46888bf08fe231a82ac3c51cf51276271856709063cac71b449b8936127404545778ace15da809c0532025112e828844aa0a7376443f50519b6a181470485371c6d1626281858908f1312e6258ca0a09f13fc25f85289f5b124c7d6504d8bfa3802825c2330139086e029821aa0931424823c31309414116099891ea08705046b54e99817a393474c504182c62d72464cebf119140fe37385d0a07b1154252503b8a720bc26abc1eb1aad40e60ec8198a06f2fec0b38b56a06b07540cc4eff82463bfa6abc50b1aad1b9611486e4a067024c0184e7d9cfa10fa17fc4df05fd22ce75f88b2a053324c0d9839f04853a5e2b8803f007a0a7a35ec4f309b2174437785e504a61af474b8daea0230c4c2d746018c4e180402c80fe9c9f2d2c5f7816718d919060e082590ca219043078009032118f60c1863d165d37a60a18e4f0a8210f2669c69f20511a8617e86a11bd2386237bc5790ded26062748cd292fb11fc244898112fa13ec8084e679b66399a818c35b0749373e094817b1b9e0b3a817c1e710fd1076777885e821b10741b08661021a04546de4119861e04624a6c0e302362532816c6430cb9095612a83b70a3540ae2788d94a0531bbc73c4f719b6635942e54e498a9a15147b846ad8a5a12fc1d245778aee13642418e4888cf136423386ad0ba1409e06b80bc92db120c23e896ca04b0e94811c37d06c540860d681f104893c360ac83ee9c5f138c29d85351c5e382246acda711aa1784354853b1c11396e374844e9b37027c78646f58dea366c74e8d950d5214d42558e5aa03f03c480ec099029121fe75f887ea0372dc40b38c148be317ec2f8501986ae0e9a80bc5370ba13a261c08041009a03646534407824e101a150c5710541375e2b88e8883e707cc6eb50159d921ae635c8e789bf337e47b64fe781c61842221c30708853f862af8fe099c70c447f341898312338a809c04d074d3c3e0248f0e9f3f00dc7cf501188f611fc239897c872b0e2c1ca500f824618427e9c5891fa53ff63038ffca01b120c23f88ba88971ac4225500b89de145a804c3151f8110762c7841ca00f1ae42e8500589fe0ea2801c53f1c11400627885169fff136c41a4f118052)))) (q (q (ReplayFast.packedGroup 6 0x115402986eb1c4a0eac1f4841101f51a6e2b584df0d35264e098891e91af013c0788a469093132c26183aa84b70df442440fd921e050c46b407780ee272454f89a907e2278c54e825b08222a641b5815302b205744fd8a7b142a264c09580fd1eda18646fa842908922a6a4f1c9a9153e100412d4903920622ca4d4c0771392338412dc9e300ee27240ac825b142925660268ea884b701dc4e4816102ce27ec12d89a8920711544ac440981d23e8212dc04d1b75076e6f98f6a81fb07ec10282031462194452d407783b601dc53580fd038e070c52d8ed31461076e54d807714d604940ed89e301c603fc12d80d30d9a296a12dc0e3008e2a6c03b8a6b024a00d422a84570c4618a43178dd106ca0da454c836307e204420edca9b00ee29ac0928035009e076c2048629120629fc4d480450c1618fc12d8a311aa603fc4fd80e1002606445238993040a29ea523c45908ae00ec819425b9536240c0ed807714fe26a407e855f0a920a7403b80fd1da6296c0228a6b024a00d422c82a31e9206745238aa103f6096a53fc4090c52013c03b8a6b024a29fc518803f1f1a3b5c4fd4a7f881218a453f8a5b1536240c0ed804f00ee29ac09280351aa603fc4fd800700263e34305803b0c7e264c100819094ff01dc5358d5313f6418459f490381a6034452d8f651429102654d86430812034c0638d8714b626a45238649839e16ce11b8db6881300d454d81db00ee29ac0928dd1008a26a40258a99073e2a7a0edc36506ea0da477d8a9c8347023c06580a6817f023405340938476393203bc0bf0c7e00d453f8a470092361c0498a5b037616cc50a81230346087411189a91ee601dc2d98a7f148e024c52d81bb0092102401a899303b637e203bc09314b629fc5238035009202fc31f8d87037616cc50a81230346088c4d4804d043a185c22c84571c9a026403b803101c2353a0d1ca9b0346102471f41a383462a8a2d9c09314b602fc31f8a7f148e361c6f985b302b6264a2d9c1db1ed619220edc45903f608047678a30812702fc31f8a7f148e361c6f981db1352024c4c9808d014e07ec32889031461024e22c88f7146229fc52380bf0c7e185c59781fb17da024c4fd80e501fe048c2d941db817e18fc53f8a471b0e2a3402681db017e37cc22c803f033223dc0fd89931dca3dac08d89fb1f1a278a546c0bf0c7e29fc5238a31151a264c481c90314f52a365468ec69b0f2a6c22c80d3018e033452d89a9132623dc7638a31151b07ec597440986ca102205fc0bf14ff0ab415489e3151a05a40b78a150c93053c4fd45b3865628522abc0e302360442204c45515360dd47068a9d0b6e3eda0d1c4550a1e145455085b3093d02fe52386491e3e0aac05f8409154206fc2ab81a3030628c44adc2d912b5155e5468aa304420cb452d440989862a8c26584550b663edc139c37f074902fe1558a8d0c9215742af855708aa115c05f80670246049c50a8a9d07fe3e8454c802504e6356c55042738812118c4d481a701ae3c1205fc2ab151a192401a845904e602fc5508a7f1f123c640c18a31007e256c0eb81991b0e29ec7a789a9018a03047234f4f809e11547c689fb05d23d3c43f4f199e3206944d48f4f88c60e7c54c40bf817e0aac5468133009e012432481df1ece28c40c18f19034626a410e80bd01220a544c983651e9e182a7b3c1df08b200fc04583651536182c06680d31c8f264c47b8a5a84e706ec0df8a5b1ece2a8205fc133009e115404180bf037206ec0df8a3114b62a841398e46817f02fc041804908aa182c53f8aa11f6e16dc54e837515353c7e5238049006a15442af89e30596046c18f8a5b03762a7c78f83211352059c50a4f1f86422854067860b15360e7c78f4f89809206fc3054f6788aa2a8c2d98f769ecb0cc45514f4f819a2a6a007c00f014d3c7e1b48a9894ff0d9453f836d1df7212454c4ed38abe152414e8ed09d830d943438e0c9b8f077429384a2920708145974705898612ec4818dc70e0a14aa6e3c4bb1b8d380623f847d11912686700816102c62682547ca8f14253a5e2a884550a92416c2dd4e0193b205b44d24dbb807a116422b809901d600c234bc55f08b2152474b829b053a23dc82f442d9b7610b434b861701fe3e4c4e84d999b322a926f7cdef06f20ddc5564def9d822aea6cccab108c6292a53fc37306f22a7253ec203040a28a2521cac71546116c51d46df8dbe288231ac4cd0abe18d23f7c4c3099637ba35cc3850d0f077481e465188b240d21f6ca0d03fe28420cac6510fde077c0ca850f0986133425d845505c20b6425283ed12b60dfc1c28f651b320bcc35c8e01145a29fc5408a7d00963b4c6e3852f0e0a0cac5218a1103721a1a769c32f14223d9c45b46b98d7219423f7c6510d7219443f784cd1da60b6454382f31c013b4e3288195099a12ec16c827112b6084a75cc8d31c0338044154d99899a12ec6cc4e0185fa221a1f6c45503be0fb26c4c99114f60e4c53f49d7930e28341008a089363085c0cc49a393ae268c0b389f292df074c0da4811839e36da350c3690c2119460ca86a112de2044328855f0a920a6c469496f8aa2157c48183250585204635086511f121fbc0ca85510aba13342af84550a9205f40bf8811058625bc2fe829b05e626c444382fd150e074c2528dd3070a3c324d8c4bb099a) (q (ReplayFast.packedGroup 6 0x6dc0e4863902ea0ab4270832d1e8118e626684bb08b226c451444e188aa11640da82a9016613842b7ca2f02d2276a270c45903320b6c4c0890280cf019c51f89dd02c227d40b38169134e024c522406780ce018c0db8459055a26fc4c58a27033207ec2b7418f94fe000c0338063036e0a7405984591eb22744270819903f6063c4cd856f9dca3f12049c0d90125063e059829d000601dc7ac84e108b2115c47b834d147e0dec34c82ad031d13860598a2705520ab4216ca9502d227ba1f9cabb038a28d2001c07707d2000c1f98aa7085a02cc55680d115763dd44e780351de218e2216c00300ee37bc0598455157210b44cb84e10dd610441f489e91ae23d52270c29d059a10b433f8003132e37bc2d18aa7016601dc55680d108ae0d341f480871eea3d540368d71135219a430889e91f16005448f83f11f7910b6059807700062ab4068829d1bde115c1f48f751eaa0d341bd85a3135205547c54003853a02cc0ba80031e82112421680cf065a297a216c0b30006112414e8def07e6168c095842d006a182c03686170cd213844d48f8b0ade05544ca456f954a353c6b8801513ce0d541568d98885b02cc001807707d23d52157c56f0c15000e14e80771bde0fcc2d180b302560b3422b834d07d2021c34b80030cfe10341f88e45136e247c4dc81650556271a001c0771bde0fcc34b8457069a01d41f4829d055e02cc095804108aa055431a8e451372271434d80030eea1f743f082e908fe10b415489c68d37168c832469781660a7e06880cf053e3d8452f8f7304c63b1a31cc63902f602ca33fc035006e00cc4eb89848b47230415689e489c30fc4059812b00ee2a9402583f513ce04cc48f89fd13520fa44e643f394d601da157c07708ae296c059812b00ee3d64157899b156203446f78aa9009600cc3058617053a0fa420689d107e2063c6a7813301c2045a157caa9009602cc03b8ab101a23d640958def07d2274401a82ae853b01dc6f780b308ae1a6c34b85a3053a2aec558899b1eb203441f489d1069a00d41bd8aa900960abe206860b031e185c46b8fb314050a7603b86970b4602cc34d8def08ae0fa414e8a7114de263c4e1844901a200d41a6837b14da012c206860b07ea185c4f08fb311ae27da14ec07707d21a5c2d185510a9216fc059869b1bde115c1a6837b14820a7455689cf132e03440aa861101ca27fa14ec55f0a92165c45984491eaa265455281551f160a740728891117a22ac15784e107e619fa520c07708ae15241a6837b0aa216fc059804b154e2a942248a989353039430846978aa213342af84bb08aa11640db89a90392072c0e281bf14aa28ac520819b03323b4c02886490d2e321a4d4c1b708b229cc0e381bd038629945278a3900a219240cd8ed30d9a1a5e0a986968b4726a405980c900ee37bc2d183e91c8a27422d1c077151a26a405980c900661a6c6f78a6b0b4629b2546c9a90aa215242df8077151a2a641f489ce951b26a405985510a9216fc34d80771bde29ac5468a998b2e22ca546ca8d154d26a6059869b00ee37bc22a8ab91eb229fc7aa89a914e2072c5468aa70dd610446b889e8951b072c05980c90066012c77e49a9816601dc7ac8a7f1eaa2ae406480330d3637bc020844914de072c4d48a8d154a012c30586170986132c14b89e7009e3e341d44a8d816601dc22a86eb082235c44f349a9816601dc55c80c9014a3e2c5468aa5073e26a2546c0e51da929fe1f4807694f707240e081c714723d6c5394a4983be374a4ebc9891eb6263a4d9c04b06d637da4d6c12b023a27a2460c04b0092292234dc12b0b6704a4538429f81a226b20c7cabb1f222aa2059c0b3136601dc1ed829f0aa2130c25d84590a92056c0ac8a7b01120cc4197845d0a5a16fc0cd840714ca266c5438a390406063a203c4551ef22a34700848911810a7e4fd807683af11546e340b380ee02cc0eb89a4831f13342af84bb0a92063c14f821510521a6c41041d788ae3c941f48a2114320ddc4dd8407130e03342d981d7024a049c5078e891435075e0eb8a090c92282c0c180491442071401b860b0c2e275c76b89f293af192450580d901323c3a2d9ca19080e261c06689bb14420ddc0eb8a09038a00dc02680410986133425d8f850a5a275c10a87230b663e3452389d88b671c8c4c389bb13e63dac30c860f07b63dfa203c9bb08ae101c0938a1b07020d32203c04d08ae116402080910062286451081d71412071420380d3141a28243248a0b0306038404880d513763c1c31180fe880f28840eb8a09038a28641bb8407009a115c22c8041012200c407086111375101e22b804b14b6285a0ebca2103ae283c2a8854907b6286c2df8597080e0fa47694407898612ec7c2852d1191075e5108a1906ee116422b81d71eb606644dd803507b6286c09385b311ee0d34506837b1efa034c0e48a170096101a2d9c03503f60ddc26684bb130e085c0668ee51f1216cc50549b38166288c03b83db00ee27ec4d98a7f15852a3622a8f531ef129fe1cf814f02b2056c5558ab5157a2b1c4ce8a0513a6012c06680e51f56072c0e48a750656299a53dc457069902ce03b80b30986132c1d48a6b88ae296e1bd834c948f046c7f34a318662267250ac36b173927ee22b8f2493c70bf42e949c9958e418c55a49a98082130c265855d0abe) (ReplayFast.packedGroup 6 0x1c1c385401980321bbc373868b1aaa376422f84b509e23fbc8158715060207ac6f344b580f23814671872088bf006438e87b11c2a3fbc3fa425980f2010401e8f951c22006422f82591bb21d5a12cc0791c221be4302875309ca01e4708856b1d4a096222fc4e500f2384400c8e051dde11ec25a86fd0df218143ad875309e215ac22f8e18896b1d6c7f787488947011c523446f8ad638da182c5fd0b7109662e982fd0e8501f63a984890eb501ee1c58e5680f300f4020807b00fa0c14237856904b21e34251847b0952129470a870f0f4601e475386ed0cea1d1437b8571096901e603c807d196a10e2251c259060a006477787971bb2128c3d144b58b861e2212cc46f060a12d423f847b04b23bbc3e544c7808e38e225ac4c704b200642378575060a12d46ec85e1060200643e58471060e1dca25ac5690df6128c33a86f70f520f1c25a44c784b21f0a251d0670df10966182846f04b215a400c87e51c6e415437387ab1aaa32d46ec87e284b3096418084e884b309641c5830508de15a400c8575007a010403d807d09d2131c23d84a5094616642cd841f059a13b472483ee89db00642ba85611d95128e00c846f0aea00f402086d90dae1b846da8e670c0e10fc1e184a307de107c73644c7803209642768e090d521bfc6ec84c689db00642378575060a0f0c77784ed096a37643fd44b58df619d425a44ed88de0c1423f87fa89d30064182846f04b215d42f086fb0df219d46da8e09078612d423d847f098f3bbc3fd44b58ad200f40208599083e0fbc251c5710ec511c66e18285196a06cc2c8866c84b30064182846f0ad215d42ed807b00fa38cc6d386d51bb211c42518e1509520962251c71d196a1c52238c3050032364c0a0846f0ad2369c719838b08e2370c25182fd0885128e00c8dd9196a21fa238c01908de15d418285691ac637746e1876e88df0c1400c879f101615ac73c86e71aaa1f447198dd90f7632d43fb43058fda0c143ef43a1876a3caa182c3a100f601f43c88305094a1fc42b38e910dda19d437b8cb50f5d0e8623d83058fda1e443f88e910dce355400c8dd91dde1f9a12cc7b503ce219a00cc01900ae1da2107c203195101762768e0a803713642eb4019807a00ec00d8019008201740af8149063638ec2a6856107de01e403e8d73201210e202ec05d041b015c3b1405d9ae6016c0a78dc300ba1ddc38c82fd041901766b9805b029e370c107805d0de2181c3738d651b6605d4226842304b20c141188ebf0e0d0c16804876e84b340243d442319bba12d46f4420f8efa202c39287d10f3e050c0f184e505fa176481d8e3c80bb159c02e420d91661f0c3bb87e50f1a050c2b384e31c79062e0b68bce81ab15841f740b9983624fc5e3405d9d223a9c387405b84c63da202bc57104fa3f6202ac051009a134c263824a8017302c05c8c0d00922f7402d800b00ae325c5ea805515ae0e4c38887930402116c5f185231825015e606805b00aa2b5c0248bdd1816325c02c8bd5182608343f5879b08b6015c33e8c0680b7015456b800b00922f7460584e900b2304c02d8057181a08343cd405b981619f46038c0d181601245ee800b09d20164609805515ae08341c9879a80b3074c1bf846d094501560228b1f00aa3dca02bc37b181a0e4c603405580922f740228b1f046e2f8c10e800500b62fdc06a80551e522b5a02ac04917ba011458f823717c6035410e800b00aa015c02c805d1d8e083c3208bd481ab01245ee81fb03fe325c5ea40b9980e0dec33e400b808a2c7c00580b9008a2c7c60589ed13d608f40228b1f001603640248bdd01aa30340408c0b0992062c0da846d182614b4106873b06160c4c3bc880706c208c42be87b681ab002c040804917ba302c12c818b01aa11c40da4259808a2c7c60589ed13d608f206ac045163e002c06c8be31802303406a8ad7010201245ee8c0b13d61324269818b094206d42368c130a5a083439d8807060a16bc3bc8c570e463ce41008bd48017011458f8c0b13da27ac12c83a10139001e02a800b0012001c00280570c023b6a106c20d0a2a2f8a12cc045163e01245ee8c0b13da27ac11f823c841b143c0228b1f00922f7460589ed13d603640e7823704f2083411e81ed00922f740228b1f01b208dc4f589ed18160834237809c841b143c0248bdd008a2c7c11b81cf01b209e41068ad7008a2c7c0fd800500ae016c76e8c0b001227b44f581fb0cfe08f410382588cff07ec105825983222f52111c22304b119a628a83771c7d18e60e7832505810f561ea83e50ac5138614480fa87e70fcc14f863902ae286406389a5020a138231cc3f302aa0fcc14f855d0abe03ec2708639134a031c50c463982b60fca2b7c003069215742a483ee89c300ec22c845712b10fce1f980cd156a033414f8a1901960cc452f43f3932a034c4c6829f1462261a03bc1b70392071431c400380ee0f6c00143459d623f4214ec3691ba1063e1b68dd0816708ec05e40678c2e3f12001c07713f6115422c829d000606dc0338abb07e607240df819914c2293447b864905520d140da406780060a7403b80b308b2115c0c781c9038a019c1a6837b09c20aa4156856f11ee297c4ef8a5d08920fd434c44e188b228fc47b8a2680cf000c0c781bf14fe0a7405984e11496112403344e18166000c0c781c5053a))) (q (ReplayFast.packedGroup 6 0x152c1e18553078e0f441fb847305c60c1470486a70d521a2c37f841d1bb20c04249847f126d124e2a985611bd63fbc27c886710da06cc33f447f9266136c1da900108f6363a182c92912a2253c2be84db076a372437e868b200211ec6c642e387ee0f0c1e883050d5238244a8847f05c622b223fc3c307ee0c143548e090bfa2542182c3d1078e154c2a586ff060a15f4732847e860b1bfc6ec8937060a24c223fcdd907a2154c2a5847f12a2252c182c493060911fe2be85e1060217746ec85610786152c36186a50d2211fc2fe853d1c4238ec1a8887e88ff15f42f083010bba13e42b083c310e238ec1a888fe88e722cc4978941122615f41c587430d4a1aa434886ff1cae3764278895d12be0fe62fe853c87ef1a341e18561078e19a42ba855309621bec37c86ff0d2219d46da86070e86108c22683f907ee11cc0b086c488e715a437b847f12890fde2ba8743084611341fb834f0ce2252c282847308f616642b4c569128919c633886c48e8725047048912896315d425889411bd6178427c830110ca38ec1a888ee896315d42ee85e109f20c0425888631c760c1c47544b18aea177425885e10846399c21d86af0d4a1134348816907f119a649489091c121aa437f841d0cd20c0427c885f1c760d44471468d878e1d0c34686bf9d7e225a346c68d0ace1be43028e791c6e2432346c5670aea0f0c3a4868d0bba1b9c35f47499d7e228a346c68d0ace15d421183f91cd617840b4844c8e870f0c73d46d181c63dea334c5750bb916e67e08116896710742f08d950d5223e2255c1c90cd10bb62a082ec883b1bfc6ed86ff1d5e107437885df0bc2365429a84ab09f217443a7441d8dfe40ac37884b30b7217846ca8535095613e42e88749083a32d449945b98dfe376a29ec5830b5e124c1a785b9083e0fda259c6ff1b2a1bfc37884ab096620fc2f044b38dfe178437f8e2109663abc332853d0da21d0c3a6441d89f2124c6f6841c8e9f1d144bc474d8bbe21fc81588ff1c0a23ea3a4c85f1bda21b23a2c937196a21c23a1cea51c411cee0e68fa28cc33ec4058410d8b22141423c8db90362043438e838f0cc104362c8850508f2043239cc50909411c86400872105e51cde0bf817d09350a3614687108e6b037413c47338b6e0cea321cb2f0c8618a414b401980323e3231ac0190c69126e00c849a8437006410d410d80320432397c0191f0d1b6e00c86da8e4b00645f0428380320a0a390c0191ced1c7600c8e2884d30064134471b8032389238cc0191af11c5600c8d128e2300646de43c980320f22387c0191b611c2e00c8d7e8e0f00646bd4031803200c2045c01901151bae57e820119651b8600c8e770ac239d46b3814106023a72281c50b0a0606d236ccde502e605ac5e9429d80960a722f1c04b1429134626885e28723012c1c841f38b9e07ca31ec4e513c511c60dc863c88cf159c23340a3871e028a059c0d901650c5e18b8470800f081400343e183720f8236bc58d20211b3e1e68ff28d3b0c546ab40a9862a02a21e7c289079d0a6e2b8829a8017011c005469b8ae23d1a338c57d1cc1178e2608e52815307ac2f1405780320e140ee8df080230e4c33886190152001400880568d2f3e6479d429d81a20a7233fc2cb058603d476c467d9d7e1d9a336c59308351936029804f0b0a10c41e3841a897f12e425f83a88c8305ac0b98bca844706ec72182228c0305ac0b48b1e89ab0e8c26a45f382663e6477041a38406068a1c8c36d07210abe01982ae8bb7049416745d386de00e406881290c15170e01980c10c05160606480d116051466759844689db161c2df44e9878e16146fe44a78106020425344b585822414162444186de0ddc6a143fb876a382c6d986af0e010e4601b83fa814707d405d80a2843f19946f086a90de6110425685d6841b00640458ca703ba16ea03ec019009e37ea02bc03907260dbc72a401980ae0062020c509062600f62c085f2803300f400c83130ed100f600c876900821d3c3b185f909d21d7401e875b09b23f043a4807d1e59010602080191d261da2020c0190b1a1da201fc58d063237fa01ec0191fba1da201dccad15ee08146744019841a12d400c803d008200ec01f86e71aaa1ccc7f787891f2a13b43cf403f807639e43c8403b8ba600ec3778e9108de1fb201dc4b50a1e00ec28c83b50bb6174c2ff8b03008235241c8803f19722acc27885c309b2171c00c868b0d3e145c28d845b0fda1cdc10f869c8ba7146425a84f10b863fbc01e80411f2a38443a445c3876a136400c86fd0df21a2c302851b08de09347b4873704a61c6a28cc4b509e200f4020851911663e543d5807b0f85146600c8735096a15d42b38ff70a321b9a25ac4b50ba623242b3857500321ce427c85c31cde38da2e9c019096a1ce427c85c3007a01047ca87b500f61f3225ac05700321cbc2e98057096a170c30086410df2181471b464189f219046f587148c8300f40208f9509da1c92300c057096a1d4c0f084f90b86138c2e384510c021a7c3778e368c030e2c3a645d3807600fc36745c380ae1d122d7c4fb1f5914666aa897489db15d44ba44e98ace1d7225ac56b0ea5117e6e482598c9a3fda03ccb93175a11245d7405b89e2146200cc0191c2601e200cc0791c221d4c12c8079008200f47ca8e1109be006470c8ea500b6) (q (ReplayFast.packedGroup 6 0xf241ee856292073bb42f583a8891f122c19680951dda02b42fc88b70bda04f42f383db0f5e01d41be82cb0ac20d1c39740958a1e17e445b85ed09160cb42f585cd091e07442758095088a092204acec70162198404a8757848e36da247c8b70bd6179c2f685f90b9a143c2758445049219842af82ca891705543ab444186d21102242c48b091e12144b248d79ee602e23abc8b70bda0ccc45b87571ee617b411b82c08eaf22dc2f680b98eae02e245bc8b706461ce225ac58d096922de45b88d691f303ec38748b7916e0c9c1318cdb1ee614241d583a71f820d0c81148b7916e235e1898332916f3b1c5f680971d0d229e0b78c188f2331040b08c0c8b87170c3fc4641963a19045ff4753808e1e4205cc0b90ea62c940b98bb48ef31de45c748a582c205a461e47df82461f7a44dc1c90382071c3b38cb0816f011404680330c1e02dc30c8253014d1f9e3b387e690e3027c018476785461d9a3f3c1c3039632aa3bccb870a2a2e522e1c7790a2a1f9a18ec31d058102de05b85c28ff332142518bca8f23012c0248bda802300441dbc86d18d607146274011990a004403083b710e1004664287790fea1fe43c884a3002122567838656802300445e4487195ba31440668010876f03341dd83b715ce2b8c22d891090db070c0e58c5290c701440e7808a90bf070c0e58bd702ce2ce242dcb4702d22c5a41fc39f19e120d65a18c2b02da2f92410cc6302c22f9236cc6d916c232040b38c04903b03340608b68901700d477e480783961e323e8c7d111652006013802b02911fee2848d9a8fbb03443ee47f9824a048c08d8bc28ba7059c0b585d317d112365348a670ac5121e248848d090e259205fcb03017e2da23fbc0ab014e02345b146c5809a1b12310c295016102de31080b68feb2e3c6428b8916ea2b3c5ca8b8d023e1fd23abc7530eae05ac0b48b108feb072c00847f18fe203240688af28fe32b7c0668c5c8fdb1fb43fa87f08fcb1f9459847f5819a031c56447f195ca030459847ed819203440618aca8fd7308459b816d17a51f9e62e8c6117820ddc25147e58c8231ea3f1c16716811f865b48167181d1f7e094811d16ed17a62e681170bd2163423447dd81862da23cbc797172d1f46241895687232c54590839116351f365a18c6302ce2f923e5ce190ad63b0a3e1c1c70f751ede62187b719311e6e091879a8f77049478482d68f6f058460745e98b9a045c2f48f148f6b0fd431247b1975205a45be4671840219c23d7c44508711eae60b816716e51ea60b38c128f47059c5c0479b824e046c5e647898f361e24584479f823a04ac5bf479b82ce05ac5bd47979706059c587418f8096063a3c8cad315c60dcc251478d86f23dba2d2c5a5022d1e260b48b0a800b37cc00280a68efb04946be4779972a128c5e8477786fa10143bac13508711dce2e6844688570dbc215476f811e10ae19e842a8ed3131426783a48ecf1d9c3b481c9037633123b4c767197a06fc66b4767837a072c0e38cc08ec7331c0dd8cd88ba7011456a8bfd18062ffc04681cb1faa37cc2e9475d826a086a3adc1cb1f711b6e14286da8b1f335468385151a1d0c362c7841a83e70c3473981f3051b3a3414647579772306c0b38b268ea71d4c0b8816502de2c4a3a9c0b902c6058458c418b8e9e062c0b08b1e8e9f307c0c58b348e9b049430847498386071c656403b80761bae57686ea8e8f2c3c5c2816d17051b2e1a380308d8317241da838b0a361b2c6da90030d81065e0c381968e87131426783a88def009405e46f5806a3d7a1a0c18504720e0c64b83411ff51ba678a8f308317058c0c546e1810a3fd236ac44918851b1606c808a8d87111c01ec50900791a466368d0d08923422347c04f00a20b020e9c05103a6022a107c20f03fe081457a420f841e2baa335c66b1a991a36102867188b6124a334c083011209e22cfc3b511f915a65dd8167165514f6184884a8a670c0c42a427f876a09fa28ec41d0d523822258c30702861bd2249cebf10410a06140819888ff113c37485d688f3053c63143f989b60ed428e43d7981e0e4c56c40fd897e14ba03dc07b01fa0c1675f88ae81fb03f4182807b0786382c35486f11d7e39e445f43c39d7e22521a7cebf116d03f618280fd00f60f5c2a98561124a25544b08e0b0d4a1a4433a88d312c6260c6478ec508460b341a783c30b3d0fde26d83b520150f0e4be8970860b01ec1e388a1078e01ec495890b12760f5c1e183050dce36cc7044305878e15847488963127103f603d83c707ae158418280fd125622bc2bc896312a50c1649d88d30af2258c4c140fd8ac20f5c1e3807b1c5e2254485857912c6248a03dc3c701fa3afc03d857d111238bc44b407b81fa3afc1fb83c70786152c182807b112e22942b58e7904b21bb437388a90d2235546ec83f9114d11ce40e82fd10f101ee1e183c701fa3afc738856b08e601ec44d447387861d1c370835110e901ee1e180fd1ce215ac2a583c707ee3afc182807b0daa414427a868f11760fe445c43059156365c182425984b23fba182ce710a6638bc48342e388f21fe207ec3d107ee0b8c49080fd0bfa07a207ec3c70a960f0c1e883f705c624242be891d121e13c472b84ad15f6399c3648921060a216c6c7847b00b6094c07e861f10690c16487891d09e22bec75280fc85c7) (ReplayFast.packedGroup 6 0x5ac594492f9a7e05a460a47a38f462c32494cb5d1802059c63f49278666149419b49118666244419c45a98b0e16a240fc8b510f60bf440f49239ff61fc2490c2090fe1246e090891a923b072c778491b825a2f0a48cc129023a2faa48acc1f02de2f3a2adc54f0ab60b12489c8010335244617085fe921f0c1c418486f860e22022d5c5450b55215e42b886e8ae315c47914807825a201a486c11f1799242e7a38210916f139445b490985be0b74045453d860e14f2483c3691f39198e2b38662920b2cd40b98bce90af0c1c42b420184022062438c8011e2203c44384903870a14b247ec3850a6123e6001837306ce2aa2356c1a9058106c60d880308b8f13fc35645438b8e15ec2a18dd8916f137c24948578612215a437c8fd060621ba106c04d04190a5621784330529226e0b28d3e91332cfc42f474f8e9e22640b78171164522665968173177d1d3e5b08c0502da30fa2b4c1651a6d062e0c585690e9d21b650f8a0102c626ba435ca0702c227c2421c843143d217e80d8c9e90431cbc16241ed83da208233fc5610cfd216e5a98c76831705040c547cb89be1f2a2edc1c30bb518e616e863887a30f4442442338b1a08ca3cfc1230f3d006602680188d9f0e3436742238092088a157c0c9055d12ae06984aa893b13bc24e484395260594500476798b22f7c0b38b3c8ba7174c69b44878ece121a1a2c0cd06891f866a68d5119f102c605887e080b736ac02d44b9897213041224821993a317c28a8c948ff71cbc7e540cf8ff603440678cf28ff7317c0698c948ff303440618b668feb2e7c5d8851517591fc60ea87e68fdb00d470d47eb9e36146a3f3c281033d1f8e64f8c4902c230523f0c91b12311f7e0a884a88fa3031c0698b428f63070c0de8ca28f5f317c3f18be28f57048c0948ba2891f123c62f4791a06e31e23c4c7ab19411dde5f2816919d91d5e06180c915991d4e3f08c988e17046c0928bee8bd317a467d46cb9342268a2f5c11d02522fba2f4ccc308c633c22e9c5151a81170e0088eb48a072da4621816d181d13761cd904a89531fac2548b2d02ce2efa254c16302c22c8a106c0d9041912864108c2a856f134c1d24299806a37da140c281191d092e15b824a85030a0414c448b8abe157447c42838506323a0f6c48b03da123e5f181611851121e3f3889b194a071466b448581123be2220cc83141e1d344dd442d83ba1b121e8cf4310d5086625d84cd04310e4625d84cd042d091e25c8fe88163122424189148023004419780b083e3090c123805109a607c40fa828a816302c400883291f8102c62fc80b0850f1c441d440b1802202c4779807501120df41c08e5f06520e441e881050b1a0b1425a8287085a3a0a1e8c39100220ca47798e5f07020df4044807501620f440a785090b1a138425082c5096a0a1c216c39b01760a2a1c8c01106520cc40588ef31cbe0df404485090752134c12384b4854b228c71a889884670c6449340b18bf2004409d80b108020a947d080f31f32173401683ff1fa6179c2048ebf06620f747d7850f1f7622dc2038390816300442fc83291f823bcc79880890b1a128401580f30a060b0a008c5cd002208cc2da82ad0eee10b47d785e7080209247d08ce1004a057c1ee80b11f761a74764442d846600442e682ab0942130c1ee83d11dc10a2e01883c9068d08ce11985ed05160cca1c8c9d114063f94539428b8466004409a85f9031a17ac2f385ed0b9a16e407982c307ba0a2c7dd42a58b6219ca145c4cb0c920ea2119c31300220f7409a8e8b1f8215442f4418983861df207cc4d909ba3ffa057c96d1e06259a04ac1231351004675f8011012a16341898188812b0c4c008848f06663afc0ea819b004e00ac7468148802317e4008813d065a41240c685e70bda02542e6850f05160e441ef83dd07a20f6c775815f1fa60a94026813d031a143c7758233015e038407c81d113ca10b424387d10a2a05dc30887b0854b17e48248011027a179c2f5809507be057c1e883dd065a17b43d780890a1e084427585cd054a0b2c2af82850ff50a961528563099a1d5a1c8c5f900220cb482485e7012a173428783df07ba0f441ed8eeb0fe2170c152856285171e44385401187be0042119c4850882352c1b38d46820305a40b38b58815f026480e839b1d1a1b2a008d0490bce17b404a85f90a1e12a475f815f07ba0f441ed85cd05160044057839f07221f7c3c481010c56197c2e982cf10b502be3ef83330b9a143c7e980af167e0e6c131823709d61d4c1198ec1144e101c40589d0815f02bc1c8c5d310be216a057c7df0ba61e240578101072218a2008c50f095200443fa8c6510da1fe2145c3f30fda158c07c804d01320e7c80e828b07361b2a057c789008e05a40b380e3015e2d7a254c38509522964042818c8ff717343fd45c3989a170a3d4c7a916dd1de624488428b871c2c64285c30ef122de287849f1136121c66b87e791361f9a3f8c50f08aa127c7c24791819e1fc2385c7f101a6032c572448f812a0f7c0af448b988e058460941ed8a2a1e420e8c0030422263452b8a650d1a28a204acebf116e17b42f3848b012a06260c482a3059506361be8e16815f1f44242878902ee184204ac8b7091604f419685e70b9a025405780ad091e01440e8870b0436397c15281ed042612ec4818f73031a))))) (q (q (q (ReplayFast.packedGroup 6 0xc1a48d8912ca040c3c982ae8b7714a449d43c19d8e21221d2c975191d0bfe0018039144625a414f8df681630064001834908aa36240818a870162245a12ec3f1081901b6036896f02f618ec34483c112c101b6001803900da37dc33783c11431083600c84c309761154297849f13923d2c4644019874a083400c405787a22a0a00cc63500320e942a8854904ba015c17f83310b750bfe195801884bb00640ad8159083e130c266855f0976116410b82ff191e067422b825d0b6214b400c817508aa207c2fc8195089a1ac435786051aaa376443388b9118a15ac7fb425d803205640ad825d05ff133425d82170b6a16dc4ba82fe88af157c6478cdd00060d2452b8a2d1322362410043d180062b044cc868d146d0e962a4801900060d242ae8f0c8207000c516845b150d006608183df00310abe0018a87132227e41b982ae8033040c00c80030692130c265845508ae3e5481185f9088e0e9200cc0190206083602683d08033040c21b80190aa2152410685bb02060e1438a8e96841b083408185b50b6e3d6c0ae83af84320bfa106c019020604f42da80030692154426184cb08aa115c2a48f95086a408c10683af063e1b0a17fc00315122b1c4ce868d1475085622a87650eaa0bfc3ac41cd800600e414f82fb201e25244e0401982060f7c08182150b62000c1a48e0d12e216d401c855f08aa116422b8c8f090e3e548118019033a066c70e81cd03f60e4446080ad00620384220900f05f627044e88f8f139900660018349020608542d885b50abe323c2438e0d097625c42ca84cd04260f44763815f12ce074400c82fb13ca202c4b589d10a2a273216dc1ff0406262210ac5bd0aa215242dd84bb099a0b6c10b897504290b6e08185bd0aa215242dd82db0976133410986499d8e0f422dec73302051236001836706de2a921f6c003007228745318f4d05f7048c09489c284bb16542a8855d0abe152424689d30f8629d210ac4cd09760854001834912b1075e51189d3012a2812081c56f02a60b8412e85490aa216f41f681d706fe040c4bf82fa85d3000c1a4829f1f1625f438682e9040a070c7a8882c85f725ec001837105f628644f9876f142d0bee7c58165064e2a3a022c0450c922302081c3ed099a157c17d82e104ba15242a885bd08b2040c81c829b064e207c50889f902ca29e2081c2e10ade0fb40ae825d0a9215442de85271e7e3374081871b0c92157c1938ecc87db0dc4266855f05f60b842d9825d097611644b8875105aa25fc10b897b20720a6c4b1870d1432283c50483ed141a1c24335470d86e2000c01c8f8b12fa023c10280a70c32183c38b81430e191d46170897106e215bc2d9825d099a157c25d845902ba085c81c829b12c61d4423546df94121b7c1f6849292cf08644b3800292ff05742b7497d946a11245194671800626445168671150d032e14f8a0d0196261a055c0031ed602ac4fe497b9522261a4bac4591d9d25c614f8a1901a62832235c0030072182c6fb8df3143227cc235898692df28240dc8a0a92d328ec0dc8a5092cb28440958a8092c7258c4b481c1145504864d681208b6725942d98a1a808b012c02289aa86e3000c1b78371155925b67ba8f8092d7000c01c860d0cbe0b5c52a896b1291259e5048a11130e1a345104965825a04ac507496392d22952090ca1b024227624b0ca4b037228ca4afc8fd0871257616c8f1c92b3290c4bd84928eeb130c25d87748c6318c4507811f13b118c608e812913c10e6e1cd84ff0c6214ba4a5cd37089234ea481c11f02522f4a3bac4010ee91d8e4a587628eeb240c3ba45018a020b124abc2c11e6e06d2453c95712b2229c5e246d58daa31124acc16902ca2eda4abcc6f17e2058461849518bda0cca48ccb4d17e205b4618490d886604fa2ccc59912322434633436186c20c320c7c1bf031d24ee2038fec8fcf1d5c3f38ae8923710bc1ab8386845f13e4117479f92762c123cdc4c11c1d16161b583711a8907160e581c5195d12662c28431093111b6236896e8b7f15bc1f785471f6116462c88d28894f1e7c3cd895102422dd20e9c1d308da129a2ccc12b1235088e68c8cfd0b2e3472062c0c5044501761da805c8b2334942248c768aef108c2bb454389060fda22fc5750ace117a276c2e1083e13b224cc56d0b7d06c62c886851f6a0d740d8447588a6150a0d5c1ab093211d2177c5670b310bb617682ee92ab1aa4378897e8a033c0416542658a02099435d4269886e10d413449538e220a2a48ad04f2009174e2e98cec914b24544528c7e90431a3c41049518f3e1e6c5c8494f806a3a046a9494b837a071c66147e78eae030459b466b8066071c101866a851f061c34d41d386fe3e940e9419f8fce0a3c0cf4945806a00cc56849419e163a6249fcdd71e220a0a36ac6d5184124ee574844916051b760f58ede8cd7034c36e83b51291192e3358c9e8c3b07643f3425d8a9215442df41a38196068c101861d0c960972207c0cb038e103a498c931127631f244dc89b193d24ee4988c1d02e22cca49ccc4919f22c1c5d98d2d12723442207c203081e068a49ccd531d62068a36ec0d3038e1b7248ac8a51229088611081bb1e2d24ce4998165208124ce61e816b1655229649988a4926f09ac59f48a5914a2eea499c16502c23002498c9311876058c5ad493182ca) (q (ReplayFast.packedGroup 6 0xbf440a4397872e08f2201c48308fa23ca1f9c7c91c961c521f6ce1f05b50f6623988ac84570cdc19d830104550f562848f2e87a7338440141b18d0a014c0d843d19d7e22221e5c3c703890f0635486070d263d1422681611b990ebe196832b0db10e963e880cd1ee62bda1cdcebf1095092e1a0824a8723226c624434b86961f8a1bfc54d05850dce388903100610dc623d8483205d0d2e726885e8007000c7e7419f8006067a1a0c0031f8d0bfe001857085f7000c49142e9800621c216dc0031f990b5600184dc83e7000c0f942d38006366a15bc0030b490abe00186e88543000c1a0429f8006198214dc0030e410a56001869684e7000c2f9425b8006135211ec0031ff5086600183d4813f000c04f42178006370210ac0030c59083e00183d88403000c11e41d780060f2a076c00301d9074600183d2813b000c04e41cd800611a20e2c0030ac506ae1428d671b420ada0cec5351fed05de00184ff0982134c0bb419589821324294417787360ea209bd02d0bb504863d18b9282073bbc43f40cb86be1c92058c5750b3502ae0558933183e05c459a40ab926631fa008c11f002101de2a9867e80db141c0d540579b4e38bc6e4404589b61b0200cc68f0ff500460de82d2800f070c7f240058c2a0d2a001c7ef000605640ae800502163372002c045000618d41ef810b1eae207c541400380220014003800306560cc403640038022001400c8003069215742a486b91e19004602284cd0976001c10b8011033a07441e886708023133425d8007042e01142af845920720a845318a37133201dc100400782b600160038045000a00440558ed30432015a055c045000a0cb4561407780062abc1c9899880db3b4c1d740118032130c26582730d0d001e022800502aa001c00880dd0ade3b1c5f6802504ea0a5477b86ca8023116447b81210abe0a8400c84071581001e0028271008a001400c855109862b0c74285fe800b000c01c84cd097602ac0088217019606741c881d10ce20b6c249800706e601dc058845b0a1e26244de82610246193c0028f4c800f0b6c51c89d11336070400381230c8a1bd2008c0ab00da01142af8103191e121c09b819d054607ec0aa80ad0e1e122c2b780e104b623e446080110a1e0fb2008c8f90ade006400183490bfe00444b881cd088104de0558103098612ec0aa852d099a12ec109855f191e006400183491c1a101c5328a871472075c0ff8708820702ac26184bb0a5a01b402285510032130c19185f70bfd02ae02281030abe116426684bb042e40e4150801908aa127c287800300721544055845712c617c41998195060228745318aaf041e085417d836f1e99040e00c84550206076425283850add040e26684bb042601141e040ab803211547db837f1eb901b6561804581560064261855f097601140ac832b191e0cc419285bb0abe00642a88455093e1c1416140458156157c0bb80451d5a3b42022c0ab0c6a05dc022815302ba01b41d7832707be08644b3855f053604dc54381c5020504de2d9881f12f60ba4547404580da01140af856f1f5e1b32022ced308ba04dc193801900060d2476085510abe05542b78f43008a075c203826b10220b0a106c02517d9075e5108a7314722744501829f05f6070c4a7406d8032130c2af84550d723ddc24f86871e82143c773870506fe15bc328804502ba0a6c40f806c82ef18d4055817703ae057415741d7865a130c25d852903ae0b6476841d7958e006400183490abe115452182a11ec505de00c800306923b04261855d08aa1ae47bb849f0d0e3d04287837f008a3b9c382865105fe05740368e9b103d01b6508829f00d904de00c84c3097616ea090c0190d7215ba055c1d702b202aa058c01908aa124c7008779108102ae0eb83df03ae057431a815302ee006426184bb0a5a02ac2de820c815712ec261852d099a085c00c8f5b026e07440588a7b05b60b542ff85ed06e202ac09080e90b710dc600c845500921c8c394871f08ce1c9a16ac4bb098614b47a089c9107905de26684bb02ba085c22c90390032115424f81530986157c29781770b660a6c4b180ab066617ec1808215032905de261801908aa127c25d852f099a057410b84592072054c7db837f0b460c8c2fd819505aa02ac0908965055a091416c853d103e05dc50942d588b240e416c82d5141a070450442d585aa070452b8a6114be112440f42d5945a25f440f40ab86e2032c00180390c1611ac6f982d512f629f40554391899a12ec109800306921b7a0ebc56f0032130c25d845503ae18d41c887750a5a356c8374391899a12ec0ad821702ea107c00c855f08aa127c0ce82a103a219c440f82db089a1acc3458407104a20641fb8822833b157c22c83a50339075e0eb84bb09860fcc29641d783ae00642de895b0ade075c1f984cd0976084c1c8815f03a202c416d8493028200642ff8011108a20cc6c988388723133425d82130c9215ba0ebc33b07e615bc7a188f90b46100c4ba8391015a05546c28971147e075a201c4bb098614ac19c89c906260064464855f05421154433900d158d0fce2b78f430032000c01c8455070a127c81e8fb70eea06dc24283f30c6227941f8848d0c06202c33b89cd0806272a2dec9510bfd0bfe4b682fe855f3d6c19683ae80db0dc400183491b122594036410392ce) (ReplayFast.packedGroup 6 0x5c3bd829189621f3a0f9c67d202607cc2ca85ff0ace11141488ff70de2181c158878f0f8a38d43d642b18b120ac43cc857707a10ac61da849d0e021eca148c79d0f9e38d43dc41f383e60a64148806f00a613441794291851e0a4214cc051009a3faa148c04d009e02e4197868e851f007c00e814883e70c9c2ca8053009a01cc03a81f3097e13fc252852c851b19343df8e0b0fa909f675f8044848f014c02887fd0a0a3a8a10bcdb9088d07ce029805109f632fa022c8cf003722ac02288d100363ad2022c0450962220a0d3c9551c15011600d804510a2368c74788d0808b006c6ea8d9d11a1006e448801b034e233a00dc8d1119e0114413801b110622ac1878973028222446c988bc834f006c44188ab1b4e069a022c0451192006c44188ab097a1d842fd88cf11a213940f9885109f2410c30440458a1e17fc00d8883097a1d84022821706360a347eb404590a2094c45588b303c213cc02288908037233c455801b0cca378435486f30286377425690170879006e455814300361aac468401b80360bf441388ab097a17ec46484d9048e214475e8f710a7240fa123c5cd015207ac12d8f12803722ac221814311a2091c455850f003617fc3738db31aca3d14176889d06023f02123c5fb1191069e32a8dd910a20c5c4614187857a061a080c7e5020219020ccc94b190102fe1e3866c80430a44107401196ae008459b80bf029a00445a5804f06421d3a05fc021166e056458780bf004601d41a640bf959a008459b8011169602fc101832b00c502fe0278b23159a0a5c314861b017d00860108247009e2c8c08e805316ca014459e80370372066413e8b0f052e069c314427d809e2c8c0a8827c833306645b18051167a013c5918acd040a190c1f48b0e8333014459e81b9006e013c591811d00a62d94084836703322b343ab82050c16190c6f98b0f1eda054c596419983322c3c0a88175009e12a20ccc051167a013c591807100de01cc03a864303f61882010c7dd009e2c8c0858b0f052e18a430d8617006a04740298b6500a22cf40118109031e2dcc1478b3b0532182c7928051167a06ec031802100e6066447b81fb017e2b3214cc05316ca0da45b4428f809e2c8c0858b0f052e18a401a811d00a62d940288b3d0372069e14e8b688023013c5918011051e069c587428f8216004402780530e96164c1e383df083509f60b08b2c8023013c591805316ca0fd45b683f100e201d45b4843900a62d941b4804f00a20b341608b23167a06f408f81090b2a161c00882c70cba09f43818dd1053a1f441928b36848f387459d41bf8cb20b3a0d3c94d0aad06360de84c681cf0dd4096860c810b0fac0af4063810a318c0ac808518c6018c0c6883517ca30ac0b78ced064233640738ba1034e2bdc7b982410ec635da0d3cba1010a318c031818d17ca30ac0b78ced064233640738d77174202146318063031a2f94615816f19da0c8466c86d10c52186c3a481cb00be33ec0fd861c831b021423c4187856a0862091c12b0d45018e67a806302b22e840ba86b719b2053c6158d530c56197c091406382b2053c5d08803066a0ab46158ced02fe06341e7804f12120d946618049006a29a467c81711f4209cc5a18cf7024e061c65681b91dae188c314861300c637420c3ce2d004e061c05e84b904b5063628c8cf882470494166833505320b3a07ac211048e1b72031ccc314d2018c1d287d1043a12e41cf83e1034e096c656828f0bd102160ba8085094203d40aa8af681eb02145f2817509421f3467c81531742038c3bb82b119ea03d41fe8047024633ec0df900e824702140ba84a102a62e84158808517ca33e467a83fd0246038c14b86170c6e05ec2248cf7027a16dc0c683db19e23bd467741bf837e0aa466142b199b205d404284a10f9a0ac45f28cf919ea03d404c83fd009a011c0918153174224fc3688629059237446568763039606147a38cfa856300d40198ba102a22bda07ac369107d021667c82b119ee0afc1588cf7010a104467880f51856054c5d0803507fa0dac02581231bee0ac404283f10d3233da07ac2b1010a1044678840b14d2059467682ab053203d45d083eb068103d667b80f5057f112467a40f599ee048c07a8cf485330ae43b140f581a200d44d9408599ea338407a811702660ac467b812308920dd41f28029010a04245a1816b19da0ae43b18298810b33dc1ba844901a204cc66c8ce1174200d403f8085010e048c53480bd073e33c4649804b08ae0afc14c81cb0e9233ec7e483ed0949115e678804b1926087467b837519861d8c30686e30c8e143c0d3875f0bd10f9607a811700fe013c1f28ced02ca05ac6158b4301321434726902100610f961588cf706ea112407a81170266338409182b919861d8c024829981a20a645d040f5856233dc09180f11856058c0b28b4319da0ff41cf8cf519e20dd402582ab057a33640748ba101ea03840158a6905fe18440db819b0e910ac615883e519f233b466c8faf1f4230ac07080e90572058c5d08cc30ec62d0c02483fd073e33d467883690e990ff60688cf487cb0ac41558cec856305946158faf19f1048e534812b025204740918cf719b22f945d08ce105620a9c1f283fd038902fe40e80bf103a1fda20cc1130b2610cc20c44558892342a220c1071219107e0a084a8880f))) (q (ReplayFast.packedGroup 6 0x25601d8d011a5604b41b58033009602546e88629018a30e401c8ed702b22e9a04ac0c51872023c01d8235012a349a062c14f007100ee01c83211a3e035c5ab803b02e230e201dc0d716ae00e4545827302623e644c98faf0296053420882ad1a562e9c6918cc9024e0dac57e80c1128a1514545832b05ba00ec03180c503f6067a06bc0d70556146206bc039029e30e406b8a8b04e615340988401082234ac691832b0642012c0318d1f05ee05640ad8ba7128a2bf4093808f1f82349c04a80751a5e14c42558515043a215a04ac42b1a4100e601c8e2718f2052454581351f5e30e41488409073e2e9c7d08f991a4600ac012804b052a34040b280071a3e32cc15c834101661a6c3b18d2f06da0252148cfaf052230e214acfaf18720a5463c429196ae058c63c40398072338463c814905210a560b282ab1a3d0a461488ba6846b34040e1823485233bfc63c4235846a32ca01cc039174e100469584111a460dac63c812b07e20a4421486250d2a00542f742918802389a01cc41318f20524545803905220fac1394039951600e40198d2115fa083c0a88c3902ca0ad468f42919a02100469584111a460dac0258c7902560fc41488e2708190a4609780e9151606f40e18cc919663f2414a428f86ea349a11acd01151606f40e381cb199233a41508d2e8443012c084839f1a45066e0668d268293034469340ef81de05241958d0081df3f240ea8a8b01d203ac07785ad046e08d43a74149859a0094016818503aa05240cd403b80920cac19080630076088468f41d9868a3b5a048c091016500861c18f1d004207642c383ac833b1bbc37e819d1b910a3656c8acd02ce2ba2038cee903ea01c20a3c1f9028e0be2051c28d014635cc47f428d8b2a0a34051c28f0146402446e40a39ada17ec14784e305220ed480483151ae623842b38e91093a1bbc37686e710fe1a0433a8db311b60e2c7178395087e02940a080a300e10a46147900911bd0a3e1488d7307e2006c14742919ada17ec71a88e511ce0a2e211828b1d21006e2b3801a851f238471988e8851b23ac47f88ef2012238c1fd8fdd11f50a2e7fe86f0850f11140864283860e40aa13dc44708224012021c04318d109a61e986d6848f0d442a083071d29043e12385a9021e04c436382e10616187c0bf8ea5066a19a44314247821e16a4170830b050a0bdc4c98431016e1702114c135056d01c66498ecb06ba01c2113c45109be334a002c00507e50896002837283e7001414341b9800a09a20c7c00512a50636002890882ef00141744149800a0a0a07ec005051502de00287368117001414d4075800a2922039c005093501c6002872e80df001436d405d800a1c7202ac0050e31014e002871480a300141e4404f800a360a018c00500610136002808a8087115468340239a72112469a401f98222f4c2248c0e803b13c43f5401b9d7e006a00bcd610bb9004608f818c800b001400e80112026005c3bd880905222012008c05d009a013c00f805d009a0044028804f029e05640ad874f0a060c8419280c70ec61d1c031870b00460ecc1dc878e80470134008804f016e2b640b68ada803f1b64254830b051d007602e8eb4800b017407e80050046010c00f801d02920134027874e808713f42fa85cd00a605dc17a402380a6013480284d305e60134029900500aa008c3c383090e61008e0268053200a0154146400580ba03f4002858d1c0d001611285c501fa01740298051009a001480287a70712015427187410046203c2b38e3700222a5c66586e50ddd008e0268053200a01543a087db0f4e138c26983890b8a16bc12381f30fe613dc2b5864d0f8215fc1e28e0b0d4e1a9434f86d303ca09ec6b38786800b03f402e80050046042c5d5402381fa017469b80531a660da40268011018e0144665804f180a0894287807100de010c0398075006a046c14b86290d12063c6e883bd0372235480a87c6800b03f402e8d370a1e008c03a8e1d196e00141a68d30800b014466581b900a634cc1b4804d0022031c0278c05067a089c5d58229000a0ef2114c39302ba2c02113c369018e128a112c0fd00ba0134008805300a2013c80280550e7e0894113817317bd08960268053200a1f542e480550e7e0e243d284ff002201440278c05152e332c11482251dce1cac27384b70d5205b421f428d860e0c0c3a041f388a2114c3f440fd83e60174029804d09fe401407e8389051a0a64189804d009e203c3d387db0ace0c9471b86e71b66107c21f429983e60a3418987a70fb61fcc326856b1c661f02146c313102507ce02e804d00a607cc27f900501fa0e24146880d0aea1f54180804d009e0c9420f8e7c851b0c04026805309fe03f41468eaf0ace1be430282991d4e09c438942998df21814748428d8fa61e846d38dd90bc215cc17141f380a616bc180807100de01340398075200a0e24269864d051a0a6437c8db50c0a07cc6d38e790f8d0a666ec85e10afa1eca146c7a50f321e2c3ca83d10af613d46ec856b09be0f1437c8da508ea2d246da827b05d63ccc755876a83e70a343d2405d8cfa404c026804f03e60a6415882bf0bda17e445987d3088a1ef43d083b500ba05d408042bfa0260a642ff864d088d0a660f9867d0bf617f440787a10fa6369c71788d50bba0c0427c82990e790ac646485f91012) (q (ReplayFast.packedGroup 6 0x346a07ac58f0f761fd2016c291098a1dcc01640c58112037c0568435018a17fc07740c586fa0e140448007088e171a044c0c5086a02242fd82e8818b037c0568ef30bf203ba044c14f01be02b406283dd02b6056406f83811cbe0df404485cd000e02b42c682af0b9a200c2c684b50582138407a8e830a1607c411f84eb04b5037e0a7832902b2001c056815b0626111c49c40738bfa01ca056c321027607bc19780070a6208cc0ac8063015a03f406f82491de6121410d8365029a34dc6a085d3175634cc06981c90946301415684771f0635d20a6c0070a6205340d6c4470fc1053642b814f0d69037e17280de81fb0c841978eb2815b0cbc6b6813b000e0cbc119815903de0c8401c82e104923bcc242821b070209cc75280ad01fa146469f40fd8a620b2c28c87e0815b001c07a81eb029a02b40dd82a3055a06b4776807b09c203f2165c86f1d71037e0bf80de81b7036c75c423382fe10bc0c6406f80de35a20f7c1df02fe0b120e7cf3d16d906d640f8038802f13c479083b508f613b400b41b1874238da098c50f007d04662c68119007f3a9418c82851cfe0f546ce8d6b1b42411c746814502620cb43708669046600fc14981cf1cba06d2098c13107aa0bcc6b5814504660b740d841319ad6051418c813105be16e2098cd6b028a0c6409841b18b1a0a1418c8e8d0a020b2c0fc81b1006104c619981310b7106c67d381b1052a07ba176c47d07ee36b423742eb9d7e21d2174cef3000e23f2171c32900710b566758c3d1a06103c57f407380e6257a164c56d082901ae03587bb084a3bfa163c35f061900b677b82db005a133c81242c5870a04f402642b782e605c45de4267986e05c45aa420197e6345c0b98b4e826731bc2248d168137210c05588a5013603bc09982b71ee5026e39c884301562294162815f025e3384099833301b2099c05e809b02be338409782b107be323410083570a4a10b42aa85fe84cf09ac13386c50bfe0d5c27442c5815622947b98ec703d6098c0dd82bf855a0cca15bcea11d8d04ce09982a70563021414c811a84c3034c3448653077e01ac13042a18b3e236214ec34300610a4609a82908537050c7b886e71fee14dc29c8ebb08790a662c983ca852b0e0c52c42918b0e0b6a02dc2f91282132402d428f8d9e00c2139c2d9046d097e4978c9e843f17542eb85370a7212bc10f82f084ab01ec74d424796ce11245b5424599fe17b467e424381460e6a120c4f304a908ee09c8054818f1fe464a80c7166900360068eda846f0c4407742359aaa0a0a081c47b0806040a110c2fd007107de2738d5c83df134c0fc81f701f901ce039853083c7059c59d41d98dda1bec73441bb84860e64122419f865e00e20cdc13900a60e1413a8277043624540b2813904ea09dc10d85fb088e0e9a0b2c433085e014a011c02318fd055e378814b8af2108c1e0414983c60bf40a185d904620bc435485390de218f2093c4b30df235bc20e86a9048d046e670891f02bd027627f809c816f17f41708587000a0cec05b8e3081c7038c6bb402180421ffa08ac31f075d03961d180e481e70f1c20c40ef866a001c19b40e581b20b52045c56d0115037e21a84370099035e22388a480b7134c1d5400585c217f42c38004800f0cc475a814f064a0cac1988ebf00b618e40ac805f0582156c06f874f046e3e5c05e8505071e0bec08d800680bf3a34752895680b73afc02f814f066200e4077832b064a3ae4072853d060e099c135886f00b600ac0748c5b01ae0454223405b82623cc406f824d1c46016c3838c93093d016e777887f01f23764201805a81cb056461f8d051756001c0728d771e7206f4665405f9d7e098c0a7833101de0cac19281fb00be03cc06d805f9a0a30fc0ac815b17562c046a98fe50c52186c02f411b81b603ce299888681df04c406f832b064a3a346b58ea503de0a144c98e590586073c4318fe306b206d206dc30706120e6a003cbab1a0a32dc0038c3e81af31245d98d11000e32ea06ac54d01a903162a585590ac2154c1e382af058902562a2837e809713cc2778868807334b4062814f018a0254693803917f6012c5d380e3023600d463c879102d22cfc68f8063073e03fc6918629053a06ec0e38cc905523402062c03917f630e4062816118f103367b9815e818b30e404a8d2700722fec0258ba701c6046c023816d02de2d5c68f8f73064a0c8457e839f00c634040668d23038e1a8204ac03917f6012c5d38095018a30e40b6816f16ae347c1928321048234043b1877c818b053c04acd2700721e4401c8bfb00962e9c63c80d1043a038c08d804701fe18a430b81690ca618dc68f817b047609040318cc90376403c1dc825e8097056401c8bfb18f2054c0b08c3880773a9472640399a5a2a2c01c81311f3200ec680809508123e845d3802d01c203cc09283ff1a46012c693836901ae03140ad8afc81af34040de81c70386332467480ef196503160668610812b0254062819b15f903160ad8038812b34ac01c809515fa055c0628c39174e039401d8d01025a035c691804b06d618440e381c319d2248465940d7818a30e4072803901b600ec680812d02620e7c14781090c2206dc0e587071a5d025601d8d011a5604b40628c39007204c404a8d2308220a3c1498ce101c22e9c69381d90726348411082350c21) (ReplayFast.packedGroup 6 0x241048ad9019227c4105826f04c607ec04c890306960394591808d014e186432d8013030a2f7c0de82ce80270c9c04c80070002002410589f104de098c1a580e50952082456c81fb17a60324591808d014e18643138021003e004c018838d0479008607080eb1ef62e0a009c007064e02644818bd3000200241048ad9019207ec10589f104de098c1a580e51646023405386190cb6004a00fc007064e02644818bd3000200241048ad9019207ec10589f104de098c1a580e51646023405386190cb612a4013809f00270b3c0e581bd182e08e45ef400980020c4402c8099064e004c02a8bdf037a01240038bd300122b64064803312062c8c010860b1bee37cc0bc801f07ae0f6c604402180260004193831f181e27c41bb836f182e30240108f2680b3036405e80272069015664b80008027000464b8099002606f419380070ece0c9c04c8013037a0c440e58cd10002075400380d904f2309c02a4013800e0c9c04c890300020b3c32f9035004e0c7c3f88013008e0c4400481d502ce016413c80bd03361f9c1468b6d0066039c3a94059800e03640a984a880ab294c04e876680270c440048007064e026448180010026015406c8007192e40d462c8027030222541674055837a325c62c4013800e0c9c512800101320c7c00981cb037a328462c81851e720aec23682390ffe03b40f94013800e0c9c57487e71932011c04c80e3172e004c1ba836f19360f8c644401380663e72004c007064e02443ef8001063e2482000c099064e001c0048c55000206245cb4001800e0024193809900260194034800115d228940a8809109520ad415e8ce10432327c64d820f08221612000cc55038600e400081be8027015404c8007064e002462a81c3007200dc0098313063e0c441858eb900b20814574809102122cdc060805b1f3a02d442984070735016e5128061024a240c02d8187172d030606e8007144a077439a85230a3e0a7a02cc30b062231540e183011052205440b81e50182316402c8b2f08e211ec31f857b0bbe196437d82cf05a219d409682ee818313e40d0822b0bca1bf432a4059994231540e18c5901ea2cbc238863f08c6196464882cf05a2240c720840519c1015618f8f1c8013026402c81c3064e00e409480130626001c185895d059e3ae432c86170182019406880c90186002402a84a9051a2c8c0a882970f2d015604987b6801304a40e182cf0cae184c180824d057200240fe805503060f840d2822f1b223762060c0990252070c1938039059e196431f86570c26197418880370602001c00080c1057203340848dd106ca037c0aa8c250306064c0d284610902312c0ee8d9f000a3ada06fcacd160e2bbc0b1818303262b6c0d28faf090211941b58b04819b0ad406c809301221bdc042815f160e267c09781d68183026419380c10126024406f40c1800e12a414681510efa1e5a000c63f1be6081400080a680b30c9c02c8327000e28f404c82b9056a1ec40608b3b01260244056c0ad02bd03060b18c230efa054c5cc40ad825e0ac202ccbd902ce058459d80931845004e060809101320c9c131801300b20304049812903f6001c05683df0199037e56c816115b5030602c8099002609bc1368327000e030407e8109025200dc0e182cf0cbe041c02683650c1a1f7c3ab40c180b2026400981fb064e001c086405985720264009812903f60c9c3d8805901be1df45cc405981320c9c3d8801304de09b40fd812f009a0d940048a3d19c20ad41f58298801304a401b82cf0cb218fc0c88b2f00123e7406180c900ab2cf40488aee802707ec04c8327000e289462a81c300260ad415c82bd18b203d410c8b2f193618fc09681be80270264193800717a6047c62a81c3006e2894137826303f60b3c3be86570cb22e5c317863f03222cbc0098c5902220aec159834b00aa12a410c839f1ca101560498327000e2cdc084805501820544574405584e20264193831f000e3e741b280550272326c02d836b00b23242086c12901fa070c16786590c7e06440098d770f2d03f60f18bd881bf0b3c32c86170c7e037a07acc5518b22e5c09b8b2e815b160405681c3059e373c32c879f03b61b5206fc191165e004c7bd8b9a815b2f640b08c2281330c7c193809915f2001c63680911696058c6178327063e02640aa8af881330c7c1938007014a02640568d1101be001c193831f0d21037e7d7815f056a29dc09780e91a2203161f581d6815b2fbc6368e4f02c2024c6174099864e0c7c01c800718da0324056817b0c6e37cc04c81fb06163afc40f40ad94ee04ac3d585eb030e343204ccf6b014e30bc0468093169502260e78b368103022404d873901323a6406c808101063a3419983391ad206ac6d082e109820514018835d094a14b42ff40898136393403f80831ee62cfc0678089015a03146008ceb15fe31fc69a811d04060ccc19c82e1203a1ce406f85ff0872143c011817b04c218ea06fc2890056164c0868500818b02b439c8b3f1ee60ccc16c80db042240740158e2c815b2fdc68d816918ed022680f809a80e7143c2ff403b813203c47468225123e01fc01d406d916e174202dcc6d1936201c650402d82fe04ec062804d036e3bcc2b685950112037c0ac8007015a01cc0a7815b01de1b0c2d085b101ea03f402d885700da00b435640fd85aa)))) (q (q (ReplayFast.packedGroup 6 0x10e27f800a807f143c24f40358a1e13aa019c52d001500ae298800a8053159c022402590ca218442e8e3510b1008e45a88a3111a364c4584021860e049a00fc4db0481006e1e682c6802b0e2c27c8d950df236d421d853f0a7607da009c54d049500460658116801f087c3738db31aca08c2005cebf111e0044005800f0286364c45d400f802a00fc0098313007a23b4464801b1f82003a00dc0110016055c73c88f0802b3afc4668013801600440098d6b0282022c00d88c90aea3a7a009c0131d7e2202009c0110962002a008cebf1151003e49a803f11bd003619d800101dd002e75f88ca800b002c002816500260042005c007000a0594007800100160034138826b002a0cb46b58039103e036c0cc4015800203bc2938521000e249c008800f000a002c0b2827104d609dc00a83e9123500561e3815f1ee62fb414f80970b7e153c13d837b082d0046007800502ca0f1c138827504ee00040038053002201f409780ef124e14840af8bed00520d342df401180a609d413b8011009e003c000826b000e235c0af4011800a001c220400f800a24dc1358277001e004420884ff097e1d0c26882f302ed00460028165126e0044009c357017d0046002800700a6041c08a890c801f001449b901901e6014a005c5fb0b150016000800d000a3f74138826b000e002c0078011167e111c42d80db1251004600380011fba111c04d400f826a004a005c2750002003c02f8fa91ad500167ee800d04e200040058053020e00547468c5b000a09dc0008447002222cc00f818d01dd007e1358001000e02041968527018e007c69c8d3d0b2e340a00fc01f172605ac586401f9dfe0edc3be8c68802309ac00080070102007c1968527008601e4011877d00220eda00fc26b0002001c040827504ee03bc03e8114802b002c0298107001a111c1358001000e020413882df01de249c09f8521002a007c06d8590803f207c0558a8502ed0056011881f1a35002e043800704e2002c009c117041a046a005c0130a4e0cb4138800d1b520d9413582750002001c223808110b6002c02f881e80170204063800b0b32010c00a807902a6229200ac80b076e072c3d440138026111c1358001000e226406b40138026003400080ef010e09dc03d8271000e005403a851f0a460fbc2a3829f0235005600080ef054e06546b3844704e2001c32581b48027054c6708001000e035a008c16b048d003e13a8277065a0b140ca82f2801b09c413a800d065a042c140400d80020b6407740099abe3d141e84001801a002405980910126000415c81d501320c9c00382b5001e00445128a53140e267c55f8129009206f47f280330192275455b8ce108920dd412e4011800e0024006809301220ad4056400f804a036409a875d1f421da4158400d80120ae404c8327063e001c084800d0026004415a8187191e003c0788faf1dc60e9a007c0090002005462d800f00563e841d340158002001c104815e8023026400383270022002415c8109001a004c64f8009057a0ad404c800700020ae41938c59037a00546108fe5172e338409780e90816075c04282ff041236a200ac009057a0ad41858099000e000415c832718b206f464d810906260c7c0aa80210fce054c6508e41172e0de43f64011800e0c9c04c800900020ae4084800d00260c4c09480c3002a00d400f8011100e06f46128ccf19a20c2c15a82bd00432004223869b0816071200fc09900120ae41938ccd037a1df200ac00d02c60c9c00a8b85061600040ea831f0ffe244a00ac00d02c60264003832700120ae40848013002a054c624401580120ad4074812f0189004e5128a530252030c0b181bd140e2b147d78abf0022054c4ea401180d6202a006c007064e000459b89b5001a1f7404c800905722cf40de8129021200440c3800f161e2da45b28035120d00460038b370fba06f4094877d161e0574566803316da2cdc0848b6901120dd46fb400f880a3b8c1e9802b18b5003604c8327000e2cdc0948109001200040ea81fb04de08243f38acd05722cf40de800d16ca1d745b6800f161e01ac37a400f99c210445b8400d81320c9c000800905722cf40de8209159a001c3f3827103f62cdc094800d161e3b9432c81090dea0b5c1b683670b2a2dcc66f8b62801b0c9c0008209159a00cc00387e701322cdc09489b5021200240c382b916da2cf41b581bd011237da004c00103aa02641938007120600240fd826304de082410582070026011c1a5801502ce0044072800d0fce12a414687890066072c00781850e760acc15d80e30f2e03ac00f8b6506da362c2cb821916d9007e6c080a10539003e0e58033008e240c3b380e30f2e003c5b2801f0f1a2db200fc1390435003e019891d1c5618640074011936a024c435400d802600540b38327000e0024137826306960004105820903f6026448180e50fce12a4146801f0ece06f40718797004201545b68b65037a00cc023836b07ea0044307800c803f061415d8fc904720c2c1694015864e001c004826f04c60d2c0098001041608240fd80991206289457480e500661f9c59b808d014e186433c86270c661b445cb801f1942008464d80590222005402a8c9106d6178c1aa81bd08c21cec62c4059944a394402ac39d072d00861c2823a803f011c3ad8c9880270c9c0038bd30002) (q (ReplayFast.packedGroup 6 0x346463780c302663bfa009d049088a04c400480030b8617b42fc827d003214242e68023004e050448f8f1102ee021c25f83630026017c030802505160202013c0232092111409880090006170c2f685f904fa006467083d302be24c4052805f00c235643778681004e009426d8423076a0e5444b4027801217e4824827d0262008c00185ed088a170c498806100be356437686750dde1a2c2b3801907a602a407c80a31b7e009c009892d034e24f2013c423001e225a011c0090b86000c8248445026217b400c8ce1003f407c0af8f731f86000c13182bf0d39006601188a7073e407407080eb094e006400f8bc516f22fcc5fa80d10892019a00fc169171631cc6388c7519160fd414b862502aa188c31483b507762b8433b861b1f7e0d4a00ccbf11a2e346468a8ba502660dd43da40038012007c00c85c3007a09f4004819f00720104001814f009e00c42cb8032800700bc00180bb003e0e7c02085c3007a001c01f808b035e063c028810501aa053c07d4003805e010475f8009007a00e42e1827d0a12067c00385cd1e6a3dcc8138003009e00c401385970066242c01a402f8082007c004803d0072179c222819f005d010675f801f001200f401c85e7088a170c13e8509033e001c0bf817d0262173448f82db1e62159404a80f70546013403a807708f60b2404584d1097e010410985110a26017c030829f12ee06c401240778446099c28a804080eb067c724803f0446099c0818489090602bc0078942809b007c22285cd001200f401c85e702fa0b6c0cf80951e62170c0bf839f0dee39240d4803f009a0f9c1c34041969e345c1008171123e30ca00fc00905c61ce2004cebf00c20024020827c80133f7c03a8077003e165426c800900fe225a004c14300521b9c6d98008803f165426c808900521bbc37386f10d021a2c6d98607029604c42b384d903f61dc43b6805f00120ed4121844b072a023c22784f3003e029c0d886190922048a044c13111b601fe145805e80ef0a9402f407580820114098806100fe01dc03a881e80ff04c41ec881f00be04c403085671c6e1b9c6d986ef0d16150c6f1828710fd01d603a86f10c0e017c1da870080ef206c17e887680eb017c7488060805f111c13e85090ee600bc0a7807900fe01dc16085ab039a01d40f9402f805e009c410407f9a322fd40b98b50804b04c401280610606024a03bc91900ee165c15b8b548047111c2f680b902823afc01184470bda01fa040cebf00be018474886e71b66002444b407f8106040203cc5c3088e00b4040807f00f20c8c044867b00021ebc0e3818b02a61df4090408980fe00b404085c31f5221b4114807280f301e47d480aa810300b404081351f52046c044809a810301fc01685c30102000406c88a51c9a06e4039408180fe170c04085b500e502261888f72810300b4067808118be33cc2478153173e3bfc041c3b500bd020603f85c30102163c2d88072810301fc2e1807300fe00b42ca85b103da1f0c0a987f480ff0204016807f01063ea415583908107022403f813d010200b412f800101050226170807e8107170c33981ac8103170c223407f805a0032007c143001d01f6258905280df018475f88d280c30c4c02f8fdf00c201bc13488ac80df00f413e83fb04d2227a030c2691169017e02f8061124a01bc134889280df018402f8fdf12490186030805f0785018600d82eb00c201bc02d83d109b2050c14d8f450d523afc378884d1ae600a2037c2eb00c201f414d8ebf2012213202fc01b00bd018675f888a80bf3afc175802111150176002804300c100ce1118c3702de2fe2018cc3517ea05bc68c401b9ad6053c08c8033028a0c2c0a38e8d00620a1473985cf0036020403c401b8036111a01dc0ef000a022419c4033829e3a94185861f00be01bc0a380f11d1a00c41f386ce8023173c1808ea5013a187c1428e8d1ad60bcc6d081f90066043c2d486c70b0e0b84078805f012e044c02e80110b4d00ce17981f91ad60c047468285013a3a9408c85cf006600ec03c8145088e00c400dc59300361b3a01dc07f06023a3417981f91ad603c4018833f007501fe1808ea5013a187c6b5805f1d1a03c417981f9051d017e02f904500fd00ee179803300762bc203fc005066500ee1808e8d05e607e46b580f1006200cc2698da10232111c1ad83a880670bcc2608da11ad60c0404e8ea50232173c10a8e4d066601a4041807f00660264078803b055a0a4c65f8fb681330bcc75285cf013a0c0408c8d6b1d1a07e4269828501320e7c0a284470062164c02e83470037074400d409d829e35aa04cc3010101025e6e583328037164c00d850080bf411448f805f0665024e47282eb034e2372027cbe7185a05bc1224049809e0124026408986560222014c0290ba1019e03380fe80f324a4300890480ef2f9c616816d168900662f6803880270c4c7e087390a1216342e68c93205206cc1cf835d065a0c7403b82c3002607d400c4071862201c2005c1971e7201e2002c0050015024628782a0811b0994005408b8a1e0a52044c79b0015021605b800a80fb377c00540799b8a002a03ac50f03a501ae333800a80d3143c488406591fa002a030c6bb0015017e28786e080b73f7400540599dce002a02ace630015014e701800a809f125c0054049892a002a023c5fd0015) (ReplayFast.packedGroup 5 0x1b43738db30dde179400384f300060004026803d003e36bc0f0847b08fa01042c18fb50a0a079c0d086bd00ee08b40b88f44803315ac00f4007802e000c75f80608007002400d8055002e3afc043800700f2000c0338590800f006c02a80171d7e021c004800309b20004034849908f60064126805f0bae36b41fc40038006006c02a80171d7e021c0cf80010ada126421883c708f63c341a487cb092600bc0a480268007006c02a80171d7e021c004819f000e05d426c802d00ce339467f8d290066000c23f4033838e04b40048055002e00042ca800f00a200cc040807f0842095c6c5405580aa098c00c806f02b2200a037c05519c6005c03740559d7e0152037c04100de007a02ac01b002e00fc030829b00a901be00482ed00bd009604780178002002403780250afa3fbc12c86fd0aca1a2c00b805e804b01cc01286be81073afc43c407380de002402f819d0d163c8423d80010ada10c46c7404b8612012a037c0251d7e22b2034c2e10001009600d802500423afc442404f91aa017a026c03d04a60182025c011060e0e6a014cebf0099007675f801b11090006039809900020074014845f04f900a626c80290dce36cc02f8d5f011d007600d8009009605d400e84db00bd012e02f827f012d007600480830036012c126806f09e2007428d85750d9208d447f404b80e6003400d801900d20aa404b80730132006c04886fd0df21a2c6da8d6f00ce02240258517012a024c04785cb009d02561b888fe81270084456400180e6026400d80090282024c000805f09b6026c0148097012a1bfa04dc0730002050400486f1012b181c22781750129026640182d902b2003204bc06f05063fc447f4095801a01a415587b68003000400385691931024e0418008812301cc004805f076a3532001c003012101a6001806880e7000c039408f80060c12045c00304a90226001821680f7000c03d408780063ae2040c0030fb101fe00187d680ef000c450407580062402033c003088d0186001885480b7000c3c2405780061e0a02ac003115d0146001892a809f000c439404d8006234a020c003118d00fe0018886807b000c41540358006211a019c003107500c6001872c805f000c47a40278006251a00fc003117d0066001831100d1002600f80091d7e22d2004c01900123afc4518311004e228c173881f08850066001834e8013006402f8ebf1146213c1c584f903ca0022013c055004b015c02f40238622015200fc01b1d7e21ea00ccebf1161004e72d8e908007000c02d40098b8a089a001c0090072170c00180090262412422285ed003233840098023003e2d32011cce1174a))) (q (ReplayFast.packedGroup 4 0x4c06983b1005611ec0248493202a11bc01b81c10dce1bc46aa8607089a005c01a8031084e252200bc07d1bb220da009c013089e20bc01a86b10d5e0c1c3028d551c6e14d42f0401580020162008c00704420004008800d003605fc0be8175000e001402f84e30012002c1cd80150096198c13e40158002018c127825100ea016c02b8e9100261bb437883b10cea181c015844d009200bc213887f1f3a339a008c007044200040028063003600ac23d803903fe4054139887c801b0004003800500be138c004804300160ce41808011001a01640158e270706022c00d80450cc6021a006c011001a002432580010016001401581df094a01ec0338db9055a0d82008c001001a001419c800b00ca04f421c802b1ab60aa46dc400b8002001401581e9086200b42db800c800f00040428ebf115a002c004805f000e0004014841d0d52378c00d839b002a01744184007800200a420e86a91abe378c28e853b0a6e1a0c002821d00361e043bf88ff00c600e400381a30df619d400882cd046d0046000800500c60874058859d08f6109c02984ab09ae0e52005c0011d7e001401483010022012c077803b05ba023403580630016243c76386ea800f00a46ec85e10caa3abc4bc857d0e89000e01180018002005c0144001804a005c75f801900aa) (q (ReplayFast.packedGroup 2 0x76433a80030042006c002800b0caa01f4038839a80070024010801d0006012c027400b8df218140364009811e002400d8ebf007d0026014801b001e3afc043800300c23dc43738e79003d001e0008007008e09f2001cebf0005001e000800b000a001c004804300be00340ba817d02fe006c0318011002a) (ReplayFast.packedGroup 1 0x38009000600042ba83070bc21be43028ebf115a159c71b805e8007000400d808280030024010801d0002001c2b380090aea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22573 : (runProg 6 (evenMask 217) (s22573,get4 s22573 0) p22573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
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
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h47 h64 h78 h91 h94 h96 h103 h104 h106 h110 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u112 := (R u110 (R u106 (R u78 Z2387 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s22573 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4714 u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1088,(R Z6284 u47 47),Z1088,Z1088⟩,⟨Z2222,(R Z7262 u47 47),Z2222,Z2222⟩,Z3321⟩,⟨⟨(R u68 Z169 68),(R Z5336 u26 26),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1270 121),(R Z6550 u94 94),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2669,(R Z7460 u64 64),Z2669,Z2669⟩,Z3675⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),Z5585,(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨Z1553,(R Z6855 u64 64),Z1553,Z1553⟩,⟨(R u117 Z2836 117),(R (R Z7696 u64 64) u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3886⟩,⟨⟨Z811,(R Z5871 u126 126),Z811,Z811⟩,⟨(R u68 Z1859 68),(R Z7050 u47 47),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z3026 121),(R Z4415 u126 126)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5082 u26 26) u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1134,Z6342,Z1134,Z1134⟩,⟨Z2247,(R Z7306 u64 64),Z2247,Z2247⟩,Z3382⟩,⟨⟨(R u65 Z219 65),(R Z5389 u26 26),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1339 u94 94),Z6622,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2714 u114 114),(R Z7488 u64 64),(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3733⟩,⟨⟨(R u4 Z555 4),(R (R Z5705 u102 102) u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1638 96),Z6915,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2894,(R (R Z7747 u64 64) u94 94),Z2894,Z2894⟩,Z4174⟩,⟨⟨Z917,Z6034,Z917,Z917⟩,⟨(R u103 Z2022 103),(R Z7117 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3084,(R Z4504 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5183,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1172,Z6406,Z1172,Z1172⟩,⟨(R Z2320 u46 46),(R (R Z7385 u47 47) u104 104),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3491⟩,⟨⟨(R u4 Z335 4),(R Z5408 u26 26),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1388 91),(R Z6702 u47 47),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u117 Z2741 117),Z7576,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3803⟩,⟨⟨Z599,(R (R (R Z5821 u109 109) u112 112) u126 126),Z599,Z599⟩,⟨(R u65 Z1692 65),(R Z6979 u47 47),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2928 57),(R Z7796 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4252⟩,⟨⟨(R u4 Z982 4),Z6122,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2056,Z7190,Z2056,Z2056⟩,Z3103,Z4620⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z5285 u109 109) u112 112),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1208 u32 32),Z6474,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2613,Z7432,Z2613,Z2613⟩,Z3589⟩,⟨⟨Z387,Z5556,Z387,Z387⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z6783 u94 94),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u53 Z2759 53),(R (R Z7646 u94 94) u104 104),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3863⟩,⟨⟨(R u15 Z706 15),(R (R Z5852 u112 112) u126 126),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u103 Z1808 103),(R Z7008 u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u121 Z2944 121),(R Z4304 u26 26)⟩,⟨⟨(R u53 Z1027 53),Z6190,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u106 Z2176 106),(R Z7228 u94 94),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R (R Z3234 u47 47) u64 64),(R Z4653 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4720,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1114,Z6294,Z1114,Z1114⟩,⟨Z2226,(R Z7271 u64 64),Z2226,Z2226⟩,Z3341⟩,⟨⟨(R u68 Z173 68),(R (R Z5354 u26 26) u102 102),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z6566 u64 64) u94 94),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2677,(R Z7467 u64 64),Z2677,Z2677⟩,Z3692⟩,⟨⟨(R u106 Z482 106),(R (R Z5678 u102 102) u126 126),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u15 Z1573 15),Z6884,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z7722 u64 64) u104 104),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,(R Z4127 u26 26)⟩,⟨⟨(R u65 Z845 65),Z5974,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z7071,Z1871,Z1871⟩,(R u121 Z3036 121),(R Z4478 u102 102)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5086 u26 26) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1148,Z6354,Z1148,Z1148⟩,⟨(R Z2264 u42 42),(R Z7340 u47 47),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3417⟩,⟨⟨(R Z250 u14 14),(R (R Z5393 u26 26) u109 109),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u91 Z1372 91),Z6646,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2718 u114 114),(R Z7509 u47 47),(R Z2718 u114 114),(R Z2718 u114 114)⟩,Z3739⟩,⟨⟨(R u4 Z563 4),(R (R Z5794 u109 109) u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1642 96),Z6927,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R Z2906 u104 104),(R (R Z7760 u47 47) u94 94),(R Z2906 u104 104),(R Z2906 u104 104)⟩,(R Z4183 u126 126)⟩,⟨⟨(R u91 Z948 91),Z6070,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z7139 u104 104),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,Z3090,(R Z4590 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5192 u126 126),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1180,Z6422,Z1180,Z1180⟩,⟨Z2472,(R (R Z7396 u47 47) u64 64),Z2472,Z2472⟩,Z3500⟩,⟨⟨(R u4 Z345 4),(R Z5412 u26 26),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u91 Z1392 91),Z6716,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u117 Z2745 117),(R (R Z7596 u64 64) u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3826⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z5828 u109 109),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1712,(R Z6989 u47 47),Z1712,Z1712⟩,⟨(R u121 Z2932 121),(R (R Z7807 u64 64) u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4278 u26 26)⟩,⟨⟨(R u4 Z989 4),Z6138,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7194,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u57 (R u53 Z3122 53) 57),(R (R Z4628 u109 109) u114 114)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5305 u126 126),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u96 Z1216 96),(R Z6492 u64 64),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2646,(R Z7441 u47 47),Z2646,Z2646⟩,Z3603⟩,⟨⟨(R u65 Z415 65),(R Z5563 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1450,(R Z6792 u64 64),Z1450,Z1450⟩,⟨(R u117 Z2783 117),(R (R Z7651 u64 64) u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3874⟩,⟨⟨(R u15 Z711 15),(R Z5856 u114 114),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u4 Z1825 4),(R (R Z7026 u64 64) u104 104),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 Z2948 57),(R Z4310 u26 26)⟩,⟨⟨(R u53 Z1043 53),Z6214,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u110 (R u106 Z2180 106) 110),Z7239,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,Z3244,(R Z4676 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4730 u126 126),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1123 u94 94),(R Z6310 u94 94),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2233,(R Z7286 u64 64),Z2233,Z2233⟩,Z3355⟩,⟨⟨(R u65 Z202 65),(R (R Z5360 u26 26) u102 102),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1322,Z6582,Z1322,Z1322⟩,⟨Z2684,(R Z7473 u64 64),Z2684,Z2684⟩,Z3719⟩,⟨⟨(R Z517 u27 27),(R (R (R Z5687 u102 102) u112 112) u114 114),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z6901,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2869,(R (R Z7731 u47 47) u64 64),Z2869,Z2869⟩,(R Z4143 u102 102)⟩,⟨⟨(R Z885 u26 26),(R Z5990 u94 94),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1931,Z7077,Z1931,Z1931⟩,(R u121 (R u91 Z3040 91) 121),(R (R Z4490 u102 102) u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5113 u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1155,Z6370,Z1155,Z1155⟩,⟨(R u106 Z2271 106),(R Z7353 u94 94),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3424⟩,⟨⟨(R Z277 u102 102),(R (R (R Z5397 u26 26) u112 112) u114 114),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u91 Z1377 91),(R Z6666 u104 104),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u53 Z2728 53),Z7520,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3759⟩,⟨⟨(R u68 Z577 68),(R Z5809 u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1652 96),(R Z6940 u104 104),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2910 u104 104),(R Z7775 u64 64),(R Z2910 u104 104),(R Z2910 u104 104)⟩,Z4200⟩,⟨⟨(R u91 Z958 91),Z6094,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2041,(R Z7170 u47 47),Z2041,Z2041⟩,Z3095,Z4602⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5205 u26 26),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1185,(R Z6446 u64 64),Z1185,Z1185⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7403,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3547⟩,⟨⟨(R u4 Z352 4),(R Z5416 u26 26),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R (R Z1416 u26 26) u27 27) u32 32),(R Z6738 u94 94),(R (R (R Z1416 u26 26) u27 27) u32 32),(R (R (R Z1416 u26 26) u27 27) u32 32)⟩,⟨(R u117 Z2750 117),(R Z7632 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3835⟩,⟨⟨(R u78 Z683 78),(R (R Z5835 u109 109) u126 126),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1779,(R Z6996 u94 94),Z1779,Z1779⟩,⟨(R u121 Z2936 121),(R (R Z7852 u47 47) u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4287 u26 26) u112 112)⟩,⟨⟨(R u68 Z1004 68),Z6162,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u110 (R u106 Z2163 106) 110),Z7200,(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,(R (R Z3179 u46 46) u64 64),(R Z4638 u109 109)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5310 u126 126),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u96 Z1223 96),Z6514,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2659,(R Z7446 u94 94),Z2659,Z2659⟩,Z3635⟩,⟨⟨(R u65 Z424 65),(R Z5573 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1472,(R Z6819 u94 94),Z1472,Z1472⟩,⟨(R u53 Z2808 53),(R Z7672 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3878⟩,⟨⟨(R u15 Z719 15),(R (R Z5862 u114 114) u126 126),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1833 4),(R (R Z7035 u47 47) u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u121 (R u106 Z2982 106) 121),Z4387⟩,⟨⟨(R u117 Z1062 117),(R Z6232 u64 64),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2189,(R Z7248 u94 94),Z2189,Z2189⟩,Z3258,(R (R Z4686 u114 114) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5076 u26 26) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1127 u94 94),(R Z6326 u104 104),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2238,(R Z7297 u94 94),Z2238,Z2238⟩,Z3375⟩,⟨⟨(R u65 Z212 65),(R (R Z5383 u26 26) u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1335 u94 94),Z6602,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2701,(R (R Z7478 u64 64) u104 104),Z2701,Z2701⟩,Z3727⟩,⟨⟨Z546,(R (R Z5695 u102 102) u114 114),Z546,Z546⟩,⟨(R u91 Z1592 91),Z6908,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2881 u64 64),(R Z7736 u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4162 u112 112)⟩,⟨⟨(R Z913 u114 114),(R Z6018 u47 47),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u103 Z2016 103),(R Z7094 u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R Z3073 u64 64),(R Z4496 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5168 u109 109),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1162,Z6394,Z1162,Z1162⟩,⟨(R Z2293 u112 112),(R (R Z7361 u64 64) u94 94),(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3471⟩,⟨⟨(R u103 Z317 103),(R (R Z5403 u26 26) u114 114),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u91 Z1384 91),(R Z6678 u47 47),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u117 Z2737 117),(R (R Z7556 u64 64) u104 104),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3778⟩,⟨⟨(R u68 Z587 68),Z5815,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z6957,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u57 Z2918 57),(R Z7788 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4238⟩,⟨⟨(R u4 Z973 4),Z6106,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2047,Z7179,Z2047,Z2047⟩,Z3099,Z4608⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z5251 u102 102) u112 112),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1203 u32 32),(R Z6456 u94 94),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7422 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3582⟩,⟨⟨(R u68 Z366 68),(R Z5531 u102 102),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z6763 u64 64),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u53 Z2755 53),(R Z7642 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3859⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R Z5839 u112 112) u114 114),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1799,(R Z7003 u104 104),Z1799,Z1799⟩,(R u121 Z2940 121),(R Z4295 u26 26)⟩,⟨⟨(R u68 Z1012 68),Z6174,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u106 Z2171 106),(R Z7214 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R Z3183 u46 46),(R Z4647 u109 109)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5332 u26 26) u109 109),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1231,(R Z6534 u94 94),Z1231,Z1231⟩,⟨Z2665,(R (R Z7452 u64 64) u94 94),Z2665,Z2665⟩,Z3645⟩,⟨⟨(R u65 Z431 65),Z5581,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1497 u94 94),(R Z6838 u64 64),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u53 Z2821 53),(R (R Z7686 u47 47) u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3882⟩,⟨⟨(R u15 Z767 15),(R Z5866 u126 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u4 Z1838 4),(R Z7043 u94 94),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z3002 57),Z4407⟩,⟨⟨(R u117 Z1069 117),(R Z6254 u94 94),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2212 u47 47),(R Z7255 u94 94),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u96 Z3297 96),Z4700⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4715 u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1090,Z6286,Z1090,Z1090⟩,⟨Z2223,Z7263,Z2223,Z2223⟩,Z3325⟩,⟨⟨(R u68 Z170 68),(R Z5337 u26 26),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1271 121),(R (R Z6558 u47 47) u94 94),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2671,Z7461,Z2671,Z2671⟩,Z3677⟩,⟨⟨(R u78 Z472 78),(R Z5586 u126 126),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u15 Z1567 15),(R (R Z6873 u64 64) u104 104),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u117 Z2843 117),(R Z7702 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z3910 u26 26)⟩,⟨⟨(R u1 Z814 1),(R Z5872 u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1860 68),(R Z7052 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z3027 121),Z4417⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5083 u26 26),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1135,(R Z6346 u64 64),Z1135,Z1135⟩,⟨Z2248,(R Z7319 u64 64),Z2248,Z2248⟩,Z3412⟩,⟨⟨Z225,(R (R (R Z5390 u26 26) u109 109) u112 112),Z225,Z225⟩,⟨(R Z1340 u94 94),(R Z6626 u64 64),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2715 u114 114),(R Z7500 u64 64),(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3735⟩,⟨⟨(R u4 Z557 4),(R Z5706 u102 102),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1639 96),(R Z6916 u64 64),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2898,(R (R Z7753 u64 64) u94 94),Z2898,Z2898⟩,Z4175⟩,⟨⟨(R Z938 u27 27),Z6038,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u103 Z2023 103),(R Z7127 u64 64),(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z3086,(R (R Z4506 u102 102) u126 126)⟩⟩,⟨⟨⟨Z88,Z5184,Z88,Z88⟩,⟨Z1176,(R Z6410 u94 94),Z1176,Z1176⟩,⟨(R Z2321 u47 47),(R (R Z7387 u64 64) u104 104),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3493⟩,⟨⟨(R u4 Z339 4),(R Z5409 u26 26),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u91 Z1389 91),(R (R Z6706 u47 47) u64 64),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u117 Z2742 117),(R Z7577 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3806⟩,⟨⟨(R u15 Z615 15),(R (R Z5823 u109 109) u114 114),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u65 Z1698 65),(R Z6981 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2929 57),Z7801,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4258 u26 26)⟩,⟨⟨(R u4 Z984 4),Z6126,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2083,Z7191,Z2083,Z2083⟩,Z3104,(R (R Z4622 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5290 u109 109) u126 126),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u96 Z1210 96),(R Z6482 u47 47),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2623,(R Z7433 u64 64),Z2623,Z2623⟩,Z3591⟩,⟨⟨(R u1 Z389 1),(R Z5557 u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1433 96),Z6785,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u53 Z2761 53),(R Z7647 u94 94),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3866⟩,⟨⟨(R u15 Z707 15),(R Z5853 u114 114),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1815,(R Z7015 u64 64),Z1815,Z1815⟩,(R u121 Z2945 121),(R (R Z4306 u26 26) u126 126)⟩,⟨⟨(R u53 Z1032 53),Z6202,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u106 Z2177 106),(R Z7235 u47 47),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R (R Z3235 u47 47) u64 64),(R Z4654 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4722 u126 126),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1115,Z6298,Z1115,Z1115⟩,⟨Z2228,(R Z7275 u47 47),Z2228,Z2228⟩,Z3351⟩,⟨⟨(R u68 Z174 68),(R (R (R Z5355 u26 26) u102 102) u109 109),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1279 121),(R (R Z6568 u64 64) u94 94),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2678,(R Z7468 u104 104),Z2678,Z2678⟩,Z3696⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z5679 u102 102),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z6892,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R u117 Z2847 117),(R Z7724 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z4134⟩,⟨⟨(R u65 Z849 65),Z5978,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1879 53),(R Z7072 u94 94),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z3037 121),(R (R Z4484 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5087 u26 26),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1151,Z6358,Z1151,Z1151⟩,⟨(R Z2266 u42 42),(R Z7342 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3418⟩,⟨⟨(R Z254 u14 14),(R (R Z5394 u26 26) u109 109),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u91 Z1373 91),(R Z6650 u64 64),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u53 Z2721 53),Z7510,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3741⟩,⟨⟨(R u4 Z564 4),(R Z5795 u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1649 96),(R Z6929 u47 47),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2907,(R (R Z7762 u64 64) u94 94),Z2907,Z2907⟩,(R Z4184 u126 126)⟩,⟨⟨Z950,Z6074,Z950,Z950⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z7144 u64 64),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,Z3092,(R Z4594 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5194 u26 26),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1181,(R Z6426 u104 104),Z1181,Z1181⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z7397 u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3505⟩,⟨⟨(R u4 Z346 4),(R (R Z5413 u26 26) u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1393 91),(R Z6725 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u117 Z2747 117),(R Z7604 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3827⟩,⟨⟨(R u78 Z679 78),(R (R Z5830 u109 109) u126 126),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1734 u42 42),(R Z6991 u64 64),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u121 Z2933 121),(R Z7821 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4280 u26 26)⟩,⟨⟨(R u4 Z990 4),Z6142,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7196 u104 104),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u57 (R u53 Z3123 53) 57),(R Z4630 u109 109)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5306,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u96 Z1217 96),Z6502,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2647,Z7442,Z2647,Z2647⟩,Z3613⟩,⟨⟨(R u65 Z418 65),(R (R Z5564 u109 109) u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1452,(R Z6803 u47 47),Z1452,Z1452⟩,⟨(R (R (R Z2805 u102 102) u114 114) u126 126),(R Z7657 u47 47),(R (R (R Z2805 u102 102) u114 114) u126 126),(R (R (R Z2805 u102 102) u114 114) u126 126)⟩,Z3875⟩,⟨⟨(R u15 Z713 15),(R Z5857 u114 114),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u4 Z1827 4),(R Z7028 u47 47),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 Z2951 57),(R Z4376 u102 102)⟩,⟨⟨(R u117 Z1053 117),(R Z6222 u47 47),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u110 (R u106 Z2181 106) 110),Z7243,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,Z3245,(R Z4679 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4732 u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1124 u94 94),Z6314,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2234,(R Z7290 u47 47),Z2234,Z2234⟩,Z3357⟩,⟨⟨(R u65 Z206 65),(R (R (R Z5361 u26 26) u102 102) u126 126),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1328,(R Z6592 u47 47),Z1328,Z1328⟩,⟨Z2697,(R Z7474 u104 104),Z2697,Z2697⟩,Z3722⟩,⟨⟨(R u91 Z529 91),(R (R (R Z5691 u102 102) u112 112) u126 126),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z6902,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2875,(R Z7733 u94 94),Z2875,Z2875⟩,(R Z4144 u102 102)⟩,⟨⟨(R Z888 u26 26),Z5998,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1937,(R Z7079 u47 47),Z1937,Z1937⟩,(R u121 (R u91 Z3041 91) 121),(R (R Z4491 u102 102) u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5134 u102 102),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1158,(R Z6378 u104 104),Z1158,Z1158⟩,⟨(R u106 Z2272 106),(R (R Z7356 u94 94) u104 104),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3425⟩,⟨⟨Z281,(R (R Z5400 u26 26) u112 112),Z281,Z281⟩,⟨(R u91 Z1378 91),(R (R Z6669 u64 64) u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u53 Z2729 53),(R (R Z7530 u64 64) u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3761⟩,⟨⟨(R u68 Z580 68),(R Z5812 u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6941,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R Z2911 u104 104),(R Z7781 u64 64),(R Z2911 u104 104),(R Z2911 u104 104)⟩,(R Z4206 u102 102)⟩,⟨⟨(R u91 Z961 91),(R Z6098 u64 64),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2042,(R (R Z7171 u47 47) u64 64),Z2042,Z2042⟩,Z3096,Z4604⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5206 u26 26) u126 126),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1186,(R Z6448 u64 64),Z1186,Z1186⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7409,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3548⟩,⟨⟨(R u4 Z353 4),(R (R Z5417 u26 26) u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1418 u26 26) u27 27),Z6749,(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨(R u117 Z2751 117),(R Z7633 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3837⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z5836 u109 109),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R Z1787 u39 39),(R (R Z6998 u47 47) u94 94),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u121 Z2937 121),(R (R Z4290 u26 26) u114 114)⟩,⟨⟨(R u68 Z1006 68),(R Z6166 u64 64),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u106 Z2164 106),(R Z7201 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R Z3180 u64 64),(R Z4640 u109 109)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5312 u126 126),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1224,Z6526,Z1224,Z1224⟩,⟨Z2660,(R (R Z7447 u94 94) u104 104),Z2660,Z2660⟩,Z3637⟩,⟨⟨(R u65 Z427 65),(R Z5574 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1473,(R Z6823 u104 104),Z1473,Z1473⟩,⟨(R u53 Z2810 53),(R (R Z7675 u47 47) u104 104),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3879⟩,⟨⟨(R u15 Z722 15),Z5863,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1834 4),(R Z7036 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2999,(R Z4390 u109 109)⟩,⟨⟨(R u117 Z1064 117),Z6234,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2191,(R (R Z7251 u94 94) u104 104),Z2191,Z2191⟩,Z3259,(R Z4692 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5079 u26 26),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1128 u94 94),Z6330,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2239,Z7298,Z2239,Z2239⟩,Z3376⟩,⟨⟨(R u65 Z213 65),(R (R Z5384 u26 26) u114 114),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1336 u94 94),(R Z6606 u104 104),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2709,(R Z7482 u64 64),Z2709,Z2709⟩,Z3729⟩,⟨⟨(R u4 Z548 4),(R Z5699 u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1594,Z6910,Z1594,Z1594⟩,⟨(R Z2883 u64 64),(R (R Z7738 u47 47) u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4166 u114 114)⟩,⟨⟨(R Z914 u114 114),Z6022,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u103 Z2018 103),(R Z7106 u64 64),(R u103 Z2018 103),(R u103 Z2018 103)⟩,(R Z3074 u64 64),(R Z4499 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5171 u109 109),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1163,(R Z6398 u64 64),Z1163,Z1163⟩,⟨(R (R Z2316 u46 46) u47 47),Z7365,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3472⟩,⟨⟨(R u103 Z323 103),(R (R Z5404 u26 26) u114 114),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u91 Z1385 91),Z6682,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u117 Z2738 117),(R (R Z7565 u47 47) u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3780⟩,⟨⟨(R u68 Z590 68),(R Z5816 u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 (R Z1658 u94 94) 96),(R Z6958 u64 64),(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R u57 Z2921 57),(R Z7790 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4239⟩,⟨⟨(R u4 Z976 4),Z6110,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2050,(R Z7185 u47 47),Z2050,Z2050⟩,Z3100,Z4610⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z5256 u102 102) u126 126),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1205,Z6462,Z1205,Z1205⟩,⟨Z2576,(R Z7424 u94 94),Z2576,Z2576⟩,Z3583⟩,⟨⟨(R u68 Z371 68),(R Z5551 u109 109),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1424 91),(R Z6778 u64 64),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u53 Z2756 53),(R Z7643 u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3860⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R Z5843 u112 112),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u103 Z1802 103),Z7004,(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u121 Z2941 121),(R Z4298 u26 26)⟩,⟨⟨(R u68 Z1013 68),Z6178,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u110 (R u106 Z2173 106) 110),Z7220,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,Z3211,(R Z4648 u109 109)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5333 u26 26) u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1235,(R Z6538 u94 94),Z1235,Z1235⟩,⟨Z2666,(R Z7455 u104 104),Z2666,Z2666⟩,Z3647⟩,⟨⟨Z436,(R Z5582 u126 126),Z436,Z436⟩,⟨(R Z1498 u94 94),(R Z6839 u94 94),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u117 Z2833 117),(R Z7687 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3883⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5867,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u68 Z1848 68),Z7044,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z3010 57),Z4408⟩,⟨⟨Z1076,Z6262,Z1076,Z1076⟩,⟨(R Z2214 u47 47),(R (R Z7256 u64 64) u94 94),(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u96 Z3299 96),(R Z4702 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4716 u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1093,(R Z6290 u64 64),Z1093,Z1093⟩,⟨Z2224,(R Z7264 u64 64),Z2224,Z2224⟩,Z3331⟩,⟨⟨(R u68 Z171 68),(R (R Z5338 u26 26) u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z6560 u47 47) u94 94),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2672,(R Z7462 u104 104),Z2672,Z2672⟩,Z3690⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z5676 u102 102),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1568,(R Z6877 u64 64),Z1568,Z1568⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7704 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,Z3971⟩,⟨⟨(R u65 Z840 65),Z5958,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1864 68),(R Z7067 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 Z3028 121),Z4419⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5084 u26 26),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1141,(R Z6348 u64 64),Z1141,Z1141⟩,⟨Z2259,(R Z7331 u64 64),Z2259,Z2259⟩,Z3413⟩,⟨⟨Z228,(R (R (R Z5391 u26 26) u109 109) u114 114),Z228,Z228⟩,⟨(R u91 Z1369 91),(R Z6630 u104 104),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2716 u114 114),Z7501,(R Z2716 u114 114),(R Z2716 u114 114)⟩,Z3737⟩,⟨⟨(R u4 Z560 4),(R (R Z5707 u102 102) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1640 96),Z6917,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2900,(R (R (R Z7756 u47 47) u94 94) u104 104),Z2900,Z2900⟩,Z4178⟩,⟨⟨(R Z941 u27 27),Z6042,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z7128 u94 94),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,Z3088,(R (R Z4508 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5188 u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1177,Z6414,Z1177,Z1177⟩,⟨(R u103 Z2444 103),(R Z7391 u64 64),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3495⟩,⟨⟨(R u4 Z340 4),(R (R Z5410 u26 26) u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1390 91),(R (R Z6708 u47 47) u64 64),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u117 Z2743 117),Z7586,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3808⟩,⟨⟨(R u78 Z631 78),(R (R (R Z5826 u109 109) u114 114) u126 126),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u65 Z1700 65),(R Z6982 u94 94),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2930 121),(R Z7802 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R Z4266 u26 26) u102 102)⟩,⟨⟨(R u4 Z986 4),(R Z6130 u94 94),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u57 Z2095 57),(R Z7192 u94 94),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z4624 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5296 u112 112) u126 126),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1212,Z6486,Z1212,Z1212⟩,⟨Z2634,(R Z7438 u104 104),Z2634,Z2634⟩,Z3595⟩,⟨⟨(R u1 Z392 1),(R (R Z5559 u109 109) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1438 96),(R Z6787 u104 104),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u53 Z2762 53),(R (R Z7649 u47 47) u94 94),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3868⟩,⟨⟨(R u15 Z708 15),(R Z5854 u114 114),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1818,(R Z7021 u64 64),Z1818,Z1818⟩,Z2946,(R (R Z4307 u26 26) u126 126)⟩,⟨⟨(R u53 Z1038 53),Z6206,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u106 Z2178 106),(R Z7237 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R Z3237 u47 47),(R (R Z4666 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4724 u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1118,Z6302,Z1118,Z1118⟩,⟨Z2230,(R (R Z7280 u47 47) u104 104),Z2230,Z2230⟩,Z3352⟩,⟨⟨(R u1 Z176 1),(R (R (R Z5356 u26 26) u102 102) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1280 121),Z6570,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2679,Z7469,Z2679,Z2679⟩,Z3716⟩,⟨⟨Z493,(R (R (R Z5681 u102 102) u109 109) u114 114),Z493,Z493⟩,⟨(R u96 Z1581 96),(R Z6898 u47 47),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7726 u64 64),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,Z4135⟩,⟨⟨Z859,Z5982,Z859,Z859⟩,⟨(R u117 (R u103 Z1909 103) 117),Z7074,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4486 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5103 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1152,(R Z6362 u94 94),Z1152,Z1152⟩,⟨(R Z2268 u42 42),(R Z7343 u94 94),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3420⟩,⟨⟨(R u78 Z262 78),(R (R (R Z5395 u26 26) u109 109) u126 126),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u91 Z1375 91),(R Z6654 u104 104),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u53 Z2724 53),(R Z7511 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3756⟩,⟨⟨(R u4 Z566 4),(R Z5797 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1650 96),(R Z6931 u64 64),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2908 u104 104),(R (R (R Z7767 u47 47) u64 64) u94 94),(R Z2908 u104 104),(R Z2908 u104 104)⟩,Z4187⟩,⟨⟨(R u91 Z954 91),(R Z6078 u104 104),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z7160 u47 47) u104 104),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,Z3093,(R Z4596 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5196 u26 26) u102 102),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1182,Z6430,Z1182,Z1182⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z7398,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3540⟩,⟨⟨(R u4 Z347 4),(R Z5414 u26 26),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1394,(R Z6730 u64 64),Z1394,Z1394⟩,⟨(R u117 Z2748 117),(R Z7626 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3829⟩,⟨⟨(R u78 Z680 78),(R Z5832 u109 109),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z6992 u94 94),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u121 Z2934 121),(R (R (R Z7841 u47 47) u64 64) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R Z4282 u26 26) u109 109)⟩,⟨⟨(R u68 Z999 68),(R Z6146 u104 104),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u121 Z2123 121),Z7197,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 (R u117 Z3142 117) 121),(R Z4634 u109 109)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5308 u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u96 Z1219 96),Z6506,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2649,(R Z7443 u64 64),Z2649,Z2649⟩,Z3620⟩,⟨⟨(R u65 Z421 65),(R Z5568 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1470,(R Z6805 u64 64),Z1470,Z1470⟩,⟨Z2806,(R Z7659 u64 64),Z2806,Z2806⟩,Z3876⟩,⟨⟨(R u15 Z716 15),(R (R Z5860 u114 114) u126 126),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1828 4),(R Z7030 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u121 (R u106 Z2975 106) 121),Z4385⟩,⟨⟨(R u117 Z1056 117),(R Z6224 u47 47),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u106 Z2182 106),(R Z7245 u47 47),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3247,(R Z4682 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5057 u26 26),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1125,Z6318,Z1125,Z1125⟩,⟨Z2235,(R (R Z7291 u47 47) u64 64),Z2235,Z2235⟩,Z3359⟩,⟨⟨(R u65 Z207 65),(R (R Z5362 u26 26) u102 102),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1329,Z6594,Z1329,Z1329⟩,⟨Z2698,(R (R Z7476 u47 47) u104 104),Z2698,Z2698⟩,Z3725⟩,⟨⟨(R u91 Z535 91),(R (R Z5693 u102 102) u114 114),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u96 Z1588 96),Z6903,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2878,(R Z7734 u94 94),Z2878,Z2878⟩,Z4154⟩,⟨⟨Z901,(R Z6006 u104 104),Z901,Z901⟩,⟨(R Z1948 u46 46),Z7080,(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3052,(R (R Z4492 u102 102) u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5136 u102 102) u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1160,Z6382,Z1160,Z1160⟩,⟨(R u106 Z2282 106),(R Z7357 u94 94),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3427⟩,⟨⟨(R u15 Z289 15),(R (R (R Z5401 u26 26) u112 112) u126 126),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u91 Z1379 91),(R (R Z6670 u64 64) u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u53 Z2735 53),(R Z7536 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3762⟩,⟨⟨(R u68 Z581 68),Z5813,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z6943 u47 47),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u57 Z2914 57),(R (R Z7784 u47 47) u104 104),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4226 u112 112)⟩,⟨⟨Z966,(R Z6100 u64 64),Z966,Z966⟩,⟨Z2044,Z7173,Z2044,Z2044⟩,Z3097,Z4606⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z5207 u26 26),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1192,Z6450,Z1192,Z1192⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7410 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3550⟩,⟨⟨(R u68 Z361 68),(R Z5528 u102 102),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1419 u27 27) u32 32),Z6755,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u117 Z2752 117),(R Z7640 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3854⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R Z5837 u109 109) u126 126),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1789,(R Z6999 u94 94),Z1789,Z1789⟩,(R u121 Z2938 121),(R (R Z4291 u26 26) u114 114)⟩,⟨⟨(R u68 Z1008 68),(R Z6168 u64 64),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u106 Z2166 106),(R Z7212 u47 47),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R (R Z3181 u46 46) u64 64),(R (R Z4644 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5328 u26 26) u102 102),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 Z1226 96),(R Z6530 u64 64),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2661,(R Z7448 u94 94),Z2661,Z2661⟩,Z3641⟩,⟨⟨(R u65 Z428 65),(R Z5576 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1495 u94 94),(R Z6826 u47 47),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u53 Z2817 53),(R (R Z7677 u64 64) u104 104),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3880⟩,⟨⟨Z758,(R Z5864 u126 126),Z758,Z758⟩,⟨(R u4 Z1836 4),Z7038,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z3000 57),(R Z4393 u112 112)⟩,⟨⟨(R u117 Z1065 117),Z6242,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2198,(R Z7252 u94 94),Z2198,Z2198⟩,Z3261,Z4694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5080 u26 26) u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1129,(R Z6338 u47 47),Z1129,Z1129⟩,⟨Z2241,Z7302,Z2241,Z2241⟩,Z3378⟩,⟨⟨(R u65 Z214 65),(R Z5387 u26 26),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1337 u94 94),Z6610,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2710,(R Z7486 u47 47),Z2710,Z2710⟩,Z3730⟩,⟨⟨(R u4 Z551 4),(R (R Z5703 u102 102) u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1597 91),(R Z6911 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2885 u64 64),(R Z7739 u94 94),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z4170⟩,⟨⟨(R Z915 u114 114),(R Z6026 u64 64),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u103 Z2020 103),(R Z7108 u94 94),(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R Z3075 u64 64),(R Z4500 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5174 u112 112),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1165,(R Z6400 u64 64),Z1165,Z1165⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z7367 u47 47),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3488⟩,⟨⟨(R Z328 u79 79),(R (R Z5405 u26 26) u114 114),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u91 Z1386 91),(R Z6686 u64 64),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u117 Z2739 117),Z7567,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3784⟩,⟨⟨(R u68 Z592 68),(R (R Z5818 u109 109) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u1 Z1663 1),(R Z6970 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2922 57),(R Z7794 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4244⟩,⟨⟨(R u4 Z978 4),Z6114,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2053 u39 39),Z7186,(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z3101,Z4612⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z5278 u112 112),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z1206 u32 32),Z6466,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2581,(R Z7428 u104 104),Z2581,Z2581⟩,Z3585⟩,⟨⟨(R u68 Z372 68),(R Z5552 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z6779,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u53 Z2757 53),(R Z7644 u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3861⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R Z5845 u112 112) u126 126),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R u103 Z1803 103),(R Z7006 u47 47),(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u121 Z2942 121),(R Z4302 u26 26)⟩,⟨⟨(R u68 Z1015 68),Z6182,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u110 (R u106 Z2174 106) 110),(R Z7224 u47 47),(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,(R (R Z3232 u47 47) u64 64),(R (R Z4649 u112 112) u114 114)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5334 u26 26) u114 114),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z6542 u94 94),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2667,Z7456,Z2667,Z2667⟩,Z3651⟩,⟨⟨Z440,Z5583,Z440,Z440⟩,⟨Z1509,(R (R Z6847 u64 64) u94 94),Z1509,Z1509⟩,⟨(R u117 Z2834 117),(R Z7688 u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3884⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z5868 u126 126),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u68 Z1853 68),(R Z7047 u104 104),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z3011 57),Z4410⟩,⟨⟨Z1081,(R Z6270 u104 104),Z1081,Z1081⟩,⟨Z2219,Z7257,Z2219,Z2219⟩,(R u96 Z3308 96),Z4708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4719,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1103,(R Z6292 u64 64),Z1103,Z1103⟩,⟨Z2225,(R Z7269 u47 47),Z2225,Z2225⟩,Z3337⟩,⟨⟨(R u68 Z172 68),(R Z5339 u26 26),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z6562 u94 94),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2673,Z7466,Z2673,Z2673⟩,Z3691⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z5677 u102 102),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u15 Z1569 15),(R (R Z6882 u47 47) u64 64),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u117 Z2845 117),(R (R Z7720 u47 47) u104 104),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z4126 u26 26)⟩,⟨⟨(R u65 Z843 65),Z5970,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1865 u104 104),Z7070,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u121 (R u91 Z3029 91) 121),Z4420⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5085 u26 26),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1146,Z6350,Z1146,Z1146⟩,⟨Z2261,(R Z7333 u94 94),Z2261,Z2261⟩,Z3415⟩,⟨⟨(R Z249 u14 14),(R (R Z5392 u26 26) u109 109),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u91 Z1370 91),Z6634,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2717,(R Z7502 u94 94),Z2717,Z2717⟩,Z3738⟩,⟨⟨(R u4 Z561 4),(R Z5792 u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1641 96),Z6923,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2903,(R (R (R Z7758 u64 64) u94 94) u104 104),Z2903,Z2903⟩,Z4179⟩,⟨⟨(R Z942 u27 27),Z6050,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z7136 u64 64) u94 94),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,Z3089,(R Z4512 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5191,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1179,Z6418,Z1179,Z1179⟩,⟨(R (R (R Z2450 u79 79) u109 109) u112 112),(R Z7395 u47 47),(R (R (R Z2450 u79 79) u109 109) u112 112),(R (R (R Z2450 u79 79) u109 109) u112 112)⟩,Z3498⟩,⟨⟨(R u4 Z341 4),(R Z5411 u26 26),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1391 91),(R Z6710 u64 64),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u117 Z2744 117),(R Z7587 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3823⟩,⟨⟨(R u78 Z633 78),(R (R Z5827 u109 109) u114 114),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1706,Z6983,Z1706,Z1706⟩,⟨(R u121 Z2931 121),(R Z7806 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R (R Z4268 u26 26) u102 102)⟩,⟨⟨(R u4 Z987 4),Z6134,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7193,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u57 (R u53 Z3116 53) 57),(R (R Z4626 u109 109) u114 114)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z5303,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u96 Z1213 96),(R Z6490 u64 64),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2635,Z7439,Z2635,Z2635⟩,Z3596⟩,⟨⟨(R u1 Z398 1),(R Z5562 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,Z6791,Z1447,Z1447⟩,⟨(R u53 Z2763 53),(R Z7650 u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3873⟩,⟨⟨(R u15 Z710 15),(R (R Z5855 u114 114) u126 126),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1822 4),(R (R Z7024 u47 47) u104 104),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u57 Z2947 57),(R (R Z4308 u26 26) u126 126)⟩,⟨⟨(R u53 Z1041 53),(R Z6210 u104 104),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u110 (R u106 Z2179 106) 110),(R Z7238 u94 94),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,Z3243,(R Z4674 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4728,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1121,Z6306,Z1121,Z1121⟩,⟨Z2232,(R (R Z7282 u64 64) u104 104),Z2232,Z2232⟩,Z3353⟩,⟨⟨(R u1 Z180 1),(R (R Z5359 u26 26) u102 102),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1316,(R Z6578 u104 104),Z1316,Z1316⟩,⟨Z2683,Z7472,Z2683,Z2683⟩,Z3718⟩,⟨⟨(R u15 Z506 15),(R (R (R Z5685 u102 102) u109 109) u126 126),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u96 Z1583 96),(R Z6900 u64 64),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2859,(R Z7730 u47 47),Z2859,Z2859⟩,(R Z4142 u102 102)⟩,⟨⟨Z864,Z5986,Z864,Z864⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z7076 u104 104),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u121 Z3039 121),(R (R Z4488 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5112,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1153,Z6366,Z1153,Z1153⟩,⟨(R u106 Z2270 106),(R Z7352 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3422⟩,⟨⟨(R u78 Z268 78),(R (R Z5396 u26 26) u109 109),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u91 Z1376 91),(R (R Z6662 u47 47) u104 104),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u53 Z2725 53),(R Z7512 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3758⟩,⟨⟨(R u68 Z574 68),(R (R Z5800 u112 112) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1651 96),Z6937,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2909 u104 104),(R (R Z7768 u64 64) u94 94),(R Z2909 u104 104),(R Z2909 u104 104)⟩,(R Z4190 u26 26)⟩,⟨⟨Z956,(R Z6092 u47 47),Z956,Z956⟩,⟨(R u103 Z2029 103),(R Z7164 u47 47),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z3094,(R Z4598 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5201 u26 26) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1183,Z6442,Z1183,Z1183⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z7400,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3546⟩,⟨⟨(R u4 Z351 4),(R (R Z5415 u26 26) u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R (R Z1415 u26 26) u27 27) u32 32),Z6733,(R (R (R Z1415 u26 26) u27 27) u32 32),(R (R (R Z1415 u26 26) u27 27) u32 32)⟩,⟨(R u117 Z2749 117),(R (R Z7631 u47 47) u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3830⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R Z5833 u109 109) u126 126),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1765,(R (R Z6995 u94 94) u104 104),Z1765,Z1765⟩,⟨(R u121 Z2935 121),(R (R Z7847 u47 47) u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R Z4286 u26 26) u112 112)⟩,⟨⟨(R u68 Z1002 68),Z6150,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u121 Z2125 121),(R Z7199 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 (R u117 Z3149 117) 121),(R Z4636 u109 109)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z5309,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u96 Z1222 96),(R Z6510 u104 104),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2658,(R Z7444 u94 94),Z2658,Z2658⟩,Z3633⟩,⟨⟨(R u65 Z422 65),(R (R Z5570 u112 112) u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1471,(R Z6817 u64 64),Z1471,Z1471⟩,⟨(R u53 Z2807 53),(R Z7666 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3877⟩,⟨⟨(R u15 Z717 15),(R Z5861 u114 114),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1831 4),(R Z7034 u47 47),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u121 Z2976 121),Z4386⟩,⟨⟨(R u117 Z1058 117),Z6226,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u106 Z2186 106),(R Z7247 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3256,(R Z4683 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5074 u26 26),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1126 u94 94),Z6322,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2236,(R Z7292 u64 64),Z2236,Z2236⟩,Z3373⟩,⟨⟨(R u65 Z208 65),(R (R Z5382 u26 26) u109 109),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1334,(R Z6597 u64 64),Z1334,Z1334⟩,⟨Z2699,(R Z7477 u104 104),Z2699,Z2699⟩,Z3726⟩,⟨⟨(R Z541 u79 79),(R (R Z5694 u102 102) u114 114),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1590 91),Z6906,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2880 u64 64),(R (R Z7735 u94 94) u104 104),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4159 u109 109)⟩,⟨⟨Z911,Z6010,Z911,Z911⟩,⟨(R u103 Z2014 103),(R Z7081 u64 64),(R u103 Z2014 103),(R u103 Z2014 103)⟩,Z3072,(R Z4494 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5167 u109 109),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1161,(R Z6390 u47 47),Z1161,Z1161⟩,⟨(R u106 Z2284 106),(R Z7360 u94 94),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3470⟩,⟨⟨(R Z304 u39 39),(R (R Z5402 u26 26) u112 112),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u91 Z1381 91),(R (R Z6672 u64 64) u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u53 Z2736 53),(R Z7538 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3763⟩,⟨⟨(R u68 Z586 68),(R Z5814 u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 (R Z1655 u94 94) 96),(R Z6945 u64 64),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u57 Z2917 57),(R (R Z7786 u64 64) u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4230 u114 114)⟩,⟨⟨Z970,Z6102,Z970,Z970⟩,⟨Z2046,(R Z7178 u94 94),Z2046,Z2046⟩,Z3098,Z4607⟩⟩,⟨⟨⟨(R u4 Z144 4),Z5231,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1198,(R Z6454 u94 94),Z1198,Z1198⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7421,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3581⟩,⟨⟨(R u68 Z365 68),(R (R Z5530 u102 102) u126 126),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z6761 u47 47),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2753,Z7641,Z2753,Z2753⟩,Z3858⟩,⟨⟨(R u78 Z689 78),(R (R Z5838 u112 112) u114 114),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u103 Z1796 103),(R (R Z7000 u64 64) u94 94),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u121 Z2939 121),(R Z4294 u26 26)⟩,⟨⟨(R u68 Z1010 68),Z6170,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u110 (R u106 Z2169 106) 110),Z7213,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,(R (R Z3182 u46 46) u64 64),(R Z4645 u109 109)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5331 u26 26),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u96 Z1228 96),(R Z6532 u64 64),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2663,(R (R Z7450 u47 47) u94 94),Z2663,Z2663⟩,Z3642⟩,⟨⟨(R u65 Z430 65),Z5577,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1496 u94 94),(R Z6828 u64 64),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u53 Z2819 53),(R Z7681 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3881⟩,⟨⟨(R u15 Z765 15),Z5865,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u4 Z1837 4),Z7042,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z3001 57),(R Z4394 u112 112)⟩,⟨⟨(R u117 Z1067 117),Z6250,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2210 u47 47),(R (R Z7254 u47 47) u94 94),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3263,Z4698⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5081 u26 26) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1131,(R Z6340 u47 47),Z1131,Z1131⟩,⟨Z2242,(R Z7304 u47 47),Z2242,Z2242⟩,Z3380⟩,⟨⟨(R u65 Z218 65),(R (R Z5388 u26 26) u126 126),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1338,(R Z6618 u47 47),Z1338,Z1338⟩,⟨(R Z2713 u114 114),(R (R Z7487 u47 47) u64 64),(R Z2713 u114 114),(R Z2713 u114 114)⟩,Z3732⟩,⟨⟨(R u4 Z554 4),(R Z5704 u102 102),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1637 96),(R Z6914 u47 47),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2892,(R (R Z7740 u64 64) u94 94),Z2892,Z2892⟩,Z4171⟩,⟨⟨(R Z916 u114 114),(R Z6028 u64 64),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u103 Z2021 103),(R Z7115 u47 47),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R Z3077 u64 64),(R Z4502 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5179 u114 114),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1167,Z6402,Z1167,Z1167⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z7369 u64 64),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3489⟩,⟨⟨Z334,(R (R Z5407 u26 26) u114 114),Z334,Z334⟩,⟨(R u91 Z1387 91),(R Z6688 u64 64),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u117 Z2740 117),(R Z7568 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3787⟩,⟨⟨Z595,(R (R Z5819 u109 109) u112 112),Z595,Z595⟩,⟨(R u65 Z1689 65),(R Z6972 u94 94),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2926 57),(R (R Z7795 u47 47) u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4248 u126 126)⟩,⟨⟨(R u4 Z980 4),Z6118,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2055 u39 39),(R Z7187 u64 64),(R Z2055 u39 39),(R Z2055 u39 39)⟩,Z3102,(R Z4616 u126 126)⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z5283 u126 126),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R Z1207 u32 32),(R Z6470 u104 104),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2582,(R Z7431 u47 47),Z2582,Z2582⟩,Z3586⟩,⟨⟨(R u68 Z377 68),Z5555,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z6781,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u53 Z2758 53),(R Z7645 u94 94),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3862⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z5848 u112 112) u126 126),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1805,Z7007,Z1805,Z1805⟩,(R u121 Z2943 121),(R Z4303 u26 26)⟩,⟨⟨(R u68 Z1016 68),Z6186,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u110 (R u106 Z2175 106) 110),(R Z7226 u64 64),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,(R Z3233 u64 64),(R (R Z4650 u112 112) u114 114)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5335 u26 26),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1268 121),(R (R Z6546 u94 94) u104 104),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2668,(R Z7458 u47 47),Z2668,Z2668⟩,Z3671⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z5584 u126 126),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R (R (R Z1526 u14 14) u26 26) u32 32),(R Z6853 u47 47),(R (R (R Z1526 u14 14) u26 26) u32 32),(R (R (R Z1526 u14 14) u26 26) u32 32)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z7694 u47 47) u94 94),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,Z3885⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5869 u126 126),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u68 Z1854 68),Z7048,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z3013 57),(R Z4413 u126 126)⟩,⟨⟨Z1087,Z6274,Z1087,Z1087⟩,⟨Z2220,(R Z7259 u104 104),Z2220,Z2220⟩,(R (R Z3311 u112 112) u126 126),(R Z4713 u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22573 ok22573)
