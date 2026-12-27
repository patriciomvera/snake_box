import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s29928 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 855775195645329446) (lf 90117)) (node (lf 2751782949) (lf 1080966172666970140) (lf 2751782949) (lf 2751782949)) (node (lf 8781650092566125265038) (lf 1080966172667183162) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057660081) (lf 118756651761676) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9597722763) (lf 11677319175) (lf 13288407110) (lf 9597722763)) (node (lf 62125695688721) (lf 16912449580) (lf 62125695688721) (lf 62125695688721)) (node (lf 122609976533143) (lf 9150621006130030886998) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528440295513) (lf 990896381156114446) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14161191059) (lf 918836583665713159) (lf 14161191059) (lf 14161191059)) (node (lf 12819325103) (lf 9372080992216517935150) (lf 12819325103) (lf 12819325103)) (node (lf 123710025212065) (lf 1022405086678351898) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293463) (lf 7969876226739257507860) (lf 3293463) (lf 3293463))) (node (node (lf 15944730714125) (lf 1117018059967332357) (lf 15944730714125) (lf 15944730714125)) (node (lf 14564270279) (lf 117661435084876) (lf 14564270279) (lf 14564270279)) (node (lf 13355938164704931299370) (lf 15235481688) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3424597) (lf 990899680496353306) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597575) (lf 95666437472284) (lf 108863462883376) (lf 1597575)) (node (lf 828759099802173604) (lf 1117005965339246620) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 101553901350691461164236816) (lf 1008918473160163404) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 679987) (lf 5682272792713718054926) (lf 679987) (lf 679987))) (node (node (lf 81000833945388945089052676) (lf 918833288956182580) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550824099) (lf 136347495596076) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865689) (lf 9372081023002843512934) (lf 66526426865689) (lf 66526426865689)) (node (lf 2072827) (lf 114358739402766) (lf 2072827) (lf 2072827))) (node (node (lf 98966046916740) (lf 1026932874152804428) (lf 98966046916740) (lf 98966046916740)) (node (lf 1597507) (lf 7896044232040197341236) (lf 1597507) (lf 1597507)) (node (lf 1892579) (lf 1022424878290599968) (lf 1892579) (lf 1892579)) (node (lf 3375405) (lf 990876590483390486) (lf 3375405) (lf 3375405))) (node (node (lf 4228046863) (lf 1144052852273938437) (lf 4228046863) (lf 4228046863)) (node (lf 1679437) (lf 14362001492) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 6051198665889813790732) (lf 1941613) (lf 1941613)) (node (lf 3440987) (lf 90170691190816) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1613957) (lf 125353386082332) (lf 120958627938360) (lf 1613957)) (node (lf 11068532857727317475340) (lf 1080989262411497500) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8855446076609906966672) (lf 1008919572671791182) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 9224480056518695862450) (lf 6051252710184853962766) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 927837190414786694) (lf 1144013269854748677) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 134702591025317) (lf 8486313017503677579310) (lf 134702591025317) (lf 134702591025317)) (node (lf 9150593986187843141784) (lf 15234859020) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 210015244697662) (lf 999883789603913748) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 2214797333) (lf 123151745449989) (lf 2214797333) (lf 2214797333)) (node (lf 1026930679425286276) (lf 1080962874132299828) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563847118798886) (lf 936839988602601510) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211577) (lf 104463671476246) (lf 3211577) (lf 3211577))) (node (node (lf 11208532131) (lf 918829986595848220) (lf 11208532131) (lf 11208532131)) (node (lf 121510062301325) (lf 131956428636256) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980484301) (lf 6051252709085342334988) (lf 16980484301) (lf 16980484301)) (node (lf 3408231) (lf 108862389141536) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1253509) (lf 102263507337260) (lf 14899724350) (lf 1253509)) (node (lf 97318524477583) (lf 1135002771930857516) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544308436063486623764) (lf 1035951066443415636) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16980549813) (lf 90169483231246) (lf 16980549813) (lf 16980549813))) (node (node (lf 14026940559) (lf 15435874309) (lf 14026940559) (lf 14026940559)) (node (lf 1414164371814563866) (lf 7896044228741662457902) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 140202833862863) (lf 1022425976996937748) (lf 140202833862863) (lf 140202833862863)) (node (lf 3383707) (lf 7305703368091958116372) (lf 3383707) (lf 3383707))) (node (node (lf 7969822190145161576596) (lf 1080981567373705302) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8486466154191170060422) (lf 9150666023434607001652) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454227529) (lf 12751495230) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260743) (lf 90170288537626) (lf 3260743) (lf 3260743))) (node (node (lf 8412526037914533249156) (lf 13825064988) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12322920480632667160590) (lf 138555109113976) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 17114718439) (lf 990893082486964236) (lf 17114718439) (lf 17114718439)) (node (lf 3482023) (lf 999903581887250468) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155655) (lf 3539325) (lf 114360350015526) (lf 155655)) (node (lf 3288670245) (lf 112155823800348) (lf 3288670245) (lf 3288670245)) (node (lf 62127843434573) (lf 9150548933142830039098) (lf 62127843434573) (lf 62127843434573)) (node (lf 1085498367919390896) (lf 9396092940) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10403045515) (lf 963865986695086126) (lf 13959495760) (lf 10403045515)) (node (lf 11879702673) (lf 963872580610506796) (lf 11879702673) (lf 11879702673)) (node (lf 9076798002144061571222) (lf 9372081014206750490710) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872496543863466164312) (lf 7305793436785970806798) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7748434236364146507923) (lf 1008908580038639674) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139650796044462) (lf 12080283700) (lf 139650796044462) (lf 139650796044462)) (node (lf 123709890961617) (lf 1130507970409906202) (lf 123709890961617) (lf 123709890961617)) (node (lf 3490077) (lf 990906277163565076) (lf 3490077) (lf 3490077))) (node (node (lf 1279039888305635340) (lf 1144039658604183652) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1663051) (lf 131955086458956) (lf 1663051) (lf 1663051)) (node (lf 1941707) (lf 15235530856) (lf 1941707) (lf 1941707)) (node (lf 3359063) (lf 990906277566218266) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335443) (lf 1089564) (lf 120958091067440) (lf 1335443)) (node (lf 3959808043) (lf 125351037141020) (lf 3959808043) (lf 3959808043)) (node (lf 132506252353743) (lf 1144026463994544204) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007267) (lf 7305586271203111387150) (lf 2007267) (lf 2007267))) (node (node (lf 112159649513604) (lf 963869285229969460) (lf 112159649513604) (lf 112159649513604)) (node (lf 31339638579237) (lf 1117010363385823276) (lf 31339638579237) (lf 31339638579237)) (node (lf 103972048137830297449857048) (lf 1022399588180606988) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 208915598835820) (lf 122055320993806) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 5838659603) (lf 1117004866700378188) (lf 5838659603) (lf 5838659603)) (node (lf 13624729795) (lf 9150422829054728552500) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 15235022880) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522861) (lf 7674566193072293806102) (lf 3522861) (lf 3522861))) (node (node (lf 2214830105) (lf 98959536521244) (lf 2214830105) (lf 2214830105)) (node (lf 59928551661581) (lf 16643981396) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194605) (lf 7969660049559096819724) (lf 7584194605) (lf 7584194605)) (node (lf 3318163) (lf 96767761055776) (lf 3318163) (lf 3318163)))) (node (node (node (lf 581639) (lf 131948911755271) (lf 990899682912272446) (lf 581639)) (node (lf 34637904994343) (lf 1080990361923141660) (lf 34637904994343) (lf 34637904994343)) (node (lf 5839167571) (lf 1144027563506171982) (lf 5839167571) (lf 5839167571)) (node (lf 8121131093) (lf 7674566188674247294990) (lf 8121131093) (lf 8121131093))) (node (node (lf 2214731791) (lf 12483338298) (lf 2214731791) (lf 2214731791)) (node (lf 1405154423310975000) (lf 113261375242286) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 23220273178) (lf 1022405085873045518) (lf 23220273178) (lf 23220273178)) (node (lf 140203773386943) (lf 7969714097152671875092) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 5972959257) (lf 126452763508820) (lf 5972959257) (lf 5972959257)) (node (lf 56630687899719) (lf 8412724202890844700724) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108016365720846534) (lf 15235072038) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391803) (lf 118757322850326) (lf 3391803) (lf 3391803))) (node (node (lf 12013854883) (lf 12080021532) (lf 12013854883) (lf 12013854883)) (node (lf 8707854109071898132676) (lf 126459138850916) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584211023) (lf 7969714092754625363980) (lf 7584211023) (lf 7584211023)) (node (lf 3211625) (lf 14765260832) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1384593) (lf 5637505031) (lf 936856481612562500) (lf 1384593)) (node (lf 105015105872015) (lf 1008905279020367916) (lf 105015105872015) (lf 105015105872015)) (node (lf 48934106488855) (lf 1035953265466703956) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 990883187016384526) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879587985) (lf 16107044871) (lf 11879587985) (lf 11879587985)) (node (lf 12550824091) (lf 9150512897748741242926) (lf 12550824091) (lf 12550824091)) (node (lf 139653010940118) (lf 9932922900) (lf 139653010940118) (lf 139653010940118)) (node (lf 3260681) (lf 7010591491709087449108) (lf 3260681) (lf 3260681))) (node (node (lf 3959660571) (lf 1035951068658057312) (lf 3959660571) (lf 3959660571)) (node (lf 4899528773) (lf 112162668904506) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642313) (lf 1022435875957178438) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457357) (lf 990888685379911706) (lf 3457357) (lf 3457357))) (node (node (lf 56628003282983) (lf 15301640220) (lf 56628003282983) (lf 56628003282983)) (node (lf 131406606508239) (lf 918836584202731578) (lf 131406606508239) (lf 131406606508239)) (node (lf 17114718383) (lf 7969849200743446724620) (lf 17114718383) (lf 17114718383)) (node (lf 3473779) (lf 107763145932836) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 101166881374256) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 1080976068271767580) (lf 7046832169) (lf 7046832169)) (node (lf 62127843434513) (lf 8855464078357723643962) (lf 62127843434513) (lf 62127843434513)) (node (lf 958563) (lf 6493920524759159963662) (lf 958563) (lf 958563))) (node (node (lf 13624369291) (lf 1080959577006932014) (lf 14899937368) (lf 13624369291)) (node (lf 16174686353) (lf 1144016568389681196) (lf 16174686353) (lf 16174686353)) (node (lf 1777753) (lf 9298240000213807661152) (lf 1777753) (lf 1777753)) (node (lf 136905775325369) (lf 107761669537806) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 46731190542357) (lf 1135009369605242938) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819308721) (lf 126455917625396) (lf 12819308721) (lf 12819308721)) (node (lf 8302034753247350751392) (lf 122056126259226) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3211553) (lf 118757188632596) (lf 3211553) (lf 3211553))) (node (node (lf 2214813711) (lf 1117019160351539302) (lf 2214813711) (lf 2214813711)) (node (lf 647243) (lf 117661569302606) (lf 647243) (lf 647243)) (node (lf 1958091) (lf 1859688) (lf 1958091) (lf 1958091)) (node (lf 3490135) (lf 118757591285786) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1089541) (lf 112159246352412) (lf 7231979461982978293816) (lf 1089541)) (node (lf 12550758563) (lf 138546787287068) (lf 12550758563) (lf 12550758563)) (node (lf 132506252353741) (lf 8486529206778466173004) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023651) (lf 5903651735997144842254) (lf 2023651) (lf 2023651))) (node (node (lf 5301739535) (lf 1026919677798285319) (lf 5301739535) (lf 5301739535)) (node (lf 11363716797751741530148) (lf 1117019159478976556) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 136903762043081) (lf 1022408384273760268) (lf 136903762043081) (lf 136903762043081)) (node (lf 208915598835820) (lf 990874391325884436) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 963853893275631750) (lf 113258623828046) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 55531042054213) (lf 8412634130898297126964) (lf 55531042054213) (lf 55531042054213)) (node (lf 134705543946405) (lf 1022421580024102948) (lf 134705543946405) (lf 134705543946405)) (node (lf 3244337) (lf 87970996813846) (lf 3244337) (lf 3244337))) (node (node (lf 6509830161) (lf 5637505052) (lf 6509830161) (lf 6509830161)) (node (lf 12249124496039062568972) (lf 125358687682646) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389501005) (lf 990874390789013516) (lf 8389501005) (lf 8389501005)) (node (lf 3514795) (lf 7231979448788838760480) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 138547391594524) (lf 990906279982137406) (lf 1630343)) (node (lf 34637770711055) (lf 1135039055815114780) (lf 34637770711055) (lf 34637770711055)) (node (lf 712787) (lf 9298167932724164952142) (lf 712787) (lf 712787)) (node (lf 8389566517) (lf 87970459942926) (lf 8389566517) (lf 8389566517))) (node (node (lf 3288473613) (lf 13825531982) (lf 3288473613) (lf 3288473613)) (node (lf 11511308765289616048152) (lf 125356003328046) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 138553499295948) (lf 124804100063246) (lf 138553499295948) (lf 138553499295948)) (node (lf 1148555359906676926) (lf 7010501419716539875348) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12416393367) (lf 136347495596039) (lf 12416393367) (lf 12416393367)) (node (lf 98531217785703672605851654) (lf 8486529193584326639668) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243941) (lf 16845766704) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522875) (lf 14899396630) (lf 3522875) (lf 3522875))) (node (node (lf 55528894275619) (lf 1008905279020367900) (lf 55528894275619) (lf 55528894275619)) (node (lf 8707854107422429315212) (lf 139653278580836) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927727) (lf 7674593209172499939340) (lf 7449927727) (lf 7449927727)) (node (lf 3391851) (lf 7010510435711887654948) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1646761) (lf 136347495268357) (lf 14899773508) (lf 1646761)) (node (lf 8781442908838841073806) (lf 13825065004) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12618104419007622332438) (lf 1135033558256894036) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7986798679) (lf 7674638246268285353998) (lf 7986798679) (lf 7986798679))) (node (node (lf 1204243) (lf 16643981319) (lf 1204243) (lf 1204243)) (node (lf 2072763) (lf 1080959575597416494) (lf 2072763) (lf 2072763)) (node (lf 1843297) (lf 1022405086409916438) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 101165002326036) (lf 3244301) (lf 3244301))) (node (node (lf 102264984453258) (lf 1135030260460388448) (lf 102264984453258) (lf 102264984453258)) (node (lf 5436416069) (lf 123157785346106) (lf 5436416069) (lf 5436416069)) (node (lf 909421) (lf 1022435876628267088) (lf 909421) (lf 909421)) (node (lf 3457359) (lf 101165404979226) (lf 3457359) (lf 3457359))) (node (node (lf 127005338443943) (lf 16912449564) (lf 127005338443943) (lf 127005338443943)) (node (lf 122609439694991) (lf 9371864826031473524794) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129856913489) (lf 104463000387596) (lf 62129856913489) (lf 62129856913489)) (node (lf 3408249) (lf 14899511332) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1597573) (lf 1105925) (lf 855780693203468336) (lf 1597573)) (node (lf 12416524455) (lf 113255335444508) (lf 12416524455) (lf 12416524455)) (node (lf 101553901350691461298487368) (lf 9298276008120105762874) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 974931) (lf 990873291411587086) (lf 974931) (lf 974931))) (node (node (lf 42333143932939) (lf 12080685108) (lf 1818728) (lf 42333143932939)) (node (lf 3959840803) (lf 1144026463994478636) (lf 3959840803) (lf 3959840803)) (node (lf 48934106603545) (lf 9298240002412830916708) (lf 48934106603545) (lf 48934106603545)) (node (lf 1121531563521802424) (lf 999907978457432078) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 99516071190675) (lf 112155823800325) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515681) (lf 139650057355316) (lf 1515681) (lf 1515681)) (node (lf 1013430876934635680) (lf 16845586458) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3227941) (lf 14899380244) (lf 3227941) (lf 3227941))) (node (node (lf 4228128783) (lf 1135039056419192944) (lf 4228128783) (lf 4228128783)) (node (lf 13758980291) (lf 131955220676686) (lf 13758980291) (lf 13758980291)) (node (lf 2056395) (lf 7010402336126691033100) (lf 2056395) (lf 2056395)) (node (lf 3293529) (lf 14899429402) (lf 3293529) (lf 3293529)))) (node (node (node (lf 565253) (lf 117656804573212) (lf 108863999754296) (lf 565253)) (node (lf 24741897609229) (lf 1026943867054456860) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353681) (lf 9371981929517390020684) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056371) (lf 7969687072256372719630) (lf 2056371) (lf 2056371))) (node (node (lf 113811198697611) (lf 1116991671687872517) (lf 113811198697611) (lf 113811198697611)) (node (lf 12148170917) (lf 1144052852273938476) (lf 12148170917) (lf 12148170917)) (node (lf 1117015867454570696) (lf 1022431474018287628) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1139548161054703836) (lf 6789095454835348815892) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1677910037) (lf 1080977169327194190) (lf 1677910037) (lf 1677910037)) (node (lf 125907840311491) (lf 8265069185507607035956) (lf 125907840311491) (lf 125907840311491)) (node (lf 1099004218327990436) (lf 15235055652) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3424565) (lf 101165136543766) (lf 3424565) (lf 3424565))) (node (node (lf 123156108083344) (lf 136347495268380) (lf 123156108083344) (lf 123156108083344)) (node (lf 121509793849541) (lf 138552827412566) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980517101) (lf 7969687071156861091852) (lf 16980517101) (lf 16980517101)) (node (lf 3457381) (lf 855771897110446112) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1253511) (lf 98964972404780) (lf 118760007204926) (lf 1253511)) (node (lf 91277957943849737030778894) (lf 1144052852273938460) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48933972369477) (lf 1117010363385823316) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980582645) (lf 7231862345302922264590) (lf 16980582645) (lf 16980582645))) (node (node (lf 5436219409) (lf 14362386518) (lf 5436219409) (lf 5436219409)) (node (lf 1116994424494424216) (lf 138550143057966) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 16913244364) (lf 1022405086275698708) (lf 16913244364) (lf 16913244364)) (node (lf 3260675) (lf 90169885884436) (lf 3260675) (lf 3260675))) (node (node (lf 14563877013) (lf 1026938369496236039) (lf 14563877013) (lf 14563877013)) (node (lf 127008023044291) (lf 9371972909123995729972) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243913) (lf 1022435875017654328) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227973) (lf 7969714100451206758426) (lf 3227973) (lf 3227973))) (node (node (lf 88253503491431971867082756) (lf 1116991671687872540) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12322920481182758551622) (lf 139653412798566) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16175194343) (lf 990888684440387596) (lf 16175194343) (lf 16175194343)) (node (lf 3285391) (lf 990888686051000356) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1812045835) (lf 139646432804871) (lf 990910678565584966) (lf 1812045835)) (node (lf 1450033) (lf 15301640236) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 1144050653250650196) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114783975) (lf 7305739393590442262542) (lf 17114783975) (lf 17114783975))) (node (node (lf 3422773267) (lf 17046741118) (lf 3422773267) (lf 3422773267)) (node (lf 4228341807) (lf 8486466139891008454702) (lf 4228341807) (lf 4228341807)) (node (lf 193520556769312) (lf 124809469149206) (lf 193520556769312) (lf 193520556769312)) (node (lf 3293461) (lf 990896381558767636) (lf 3293461) (lf 3293461))) (node (node (lf 102264984453258) (lf 1035953267681312868) (lf 102264984453258) (lf 102264984453258)) (node (lf 7047094345) (lf 138550948364346) (lf 7047094345) (lf 7047094345)) (node (lf 909355) (lf 15235416144) (lf 909355) (lf 909355)) (node (lf 3260753) (lf 990896381961420826) (lf 3260753) (lf 3260753))) (node (node (lf 1035920284480454790) (lf 102260219002908) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8781650092566125297862) (lf 9298086856935755857978) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577312605488510992464) (lf 108861046964236) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3187075) (lf 101166210285606) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155653) (lf 3441021) (lf 104464745218086) (lf 155653)) (node (lf 3288670247) (lf 1116994970222805020) (lf 3288670247) (lf 3288670247)) (node (lf 8781650092016033906830) (lf 1116994970223018042) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507124990160) (lf 122060555780108) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10403029131) (lf 837765192095219717) (lf 972891875701358672) (lf 10403029131)) (node (lf 11216124826914795094032) (lf 17046683692) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804653068439) (lf 9298239994716249522262) (lf 135804653068439) (lf 135804653068439)) (node (lf 66528440164409) (lf 999903580410855438) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 10403111059) (lf 102260219002885) (lf 10403111059) (lf 10403111059)) (node (lf 17114325179) (lf 102266661453876) (lf 17114325179) (lf 17114325179)) (node (lf 123710025179345) (lf 1022407285701640218) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375389) (lf 990899680093700116) (lf 3375389) (lf 3375389))) (node (node (lf 18143888187405) (lf 1117018060839911524) (lf 18143888187405) (lf 18143888187405)) (node (lf 14027399365) (lf 123158993305676) (lf 14027399365) (lf 14027399365)) (node (lf 1958125) (lf 16846094424) (lf 1958125) (lf 1958125)) (node (lf 3473749) (lf 7674737332057157451802) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1204363) (lf 95666571690012) (lf 990906279042613296) (lf 1204363)) (node (lf 1400875) (lf 1144027563506122780) (lf 1400875) (lf 1400875)) (node (lf 123709085573325) (lf 1026932871938080844) (lf 123709085573325) (lf 123709085573325)) (node (lf 13651122103079349665842) (lf 5903633721598635327502) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 81000834017446539126980612) (lf 927840488210939956) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550824083) (lf 138546787287084) (lf 12550824083) (lf 12550824083)) (node (lf 103971162662587912732344344) (lf 9372081028500401651824) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2089211) (lf 118756785979406) (lf 2089211) (lf 2089211))) (node (node (lf 98966248267908) (lf 1035940073407561804) (lf 98966248267908) (lf 98966248267908)) (node (lf 4765294659) (lf 8264979113515059462196) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 1022431475360464928) (lf 1859779) (lf 1859779)) (node (lf 3440941) (lf 693636812966674454) (lf 3440941) (lf 3440941))) (node (node (lf 1288063580436119574) (lf 1144052852743716988) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 44535388921869) (lf 15033172052) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194661) (lf 6124985642184786214924) (lf 7584194661) (lf 7584194661)) (node (lf 3473755) (lf 7010510433512864399392) (lf 3473755) (lf 3473755)))) (node (node (node (lf 122887) (lf 126452763508764) (lf 14765457464) (lf 122887)) (node (lf 1433647) (lf 1117018059967332380) (lf 1433647) (lf 1433647)) (node (lf 8855446076609906933904) (lf 1026933971449708622) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2007157) (lf 6493974567954688507918) (lf 2007157) (lf 2007157))) (node (node (lf 927837190347636870) (lf 1144013270325116980) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12148056213) (lf 9297969756748374245422) (lf 12148056213) (lf 12148056213)) (node (lf 1117015867454455960) (lf 1022398488803180558) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 210015244632126) (lf 84672327663636) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 3825410069) (lf 123154228576340) (lf 3825410069) (lf 3825410069)) (node (lf 1026932878448541828) (lf 1116991671688134708) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214782563297027211302) (lf 1022431475763118118) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277113) (lf 990899680227917846) (lf 3277113) (lf 3277113))) (node (node (lf 11476967587) (lf 927837185984806940) (lf 11476967587) (lf 11476967587)) (node (lf 130306155323533) (lf 136354475212896) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 6493974566855176880140) (lf 1957999) (lf 1957999)) (node (lf 3424615) (lf 114359947362336) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1384581) (lf 112159112134700) (lf 12751536190) (lf 1384581)) (node (lf 105015240155279) (lf 1144009971319816236) (lf 105015240155279) (lf 105015240155279)) (node (lf 12544308434414017740820) (lf 1080987063388209236) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443547829) (lf 7010510423617259749390) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805715085) (lf 15436128358) (lf 10805715085) (lf 10805715085)) (node (lf 1414162721943142426) (lf 9371783754641110941742) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 140202699579599) (lf 1022431474555158548) (lf 140202699579599) (lf 140202699579599)) (node (lf 3178761) (lf 7674638249566820237332) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 1117010363385823237) (lf 1269787) (lf 1269787)) (node (lf 8486466157489772093574) (lf 9372026952319524274228) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454227497) (lf 16845881406) (lf 62129454227497) (lf 62129454227497)) (node (lf 3342663) (lf 7010555466210603302938) (lf 3342663) (lf 3342663))) (node (node (lf 1026919682161262724) (lf 688156) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114912858300559) (lf 139654620758136) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911055) (lf 101164465455116) (lf 16040911055) (lf 16040911055)) (node (lf 3359091) (lf 855774096133701668) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 155659) (lf 3359103) (lf 118758396592166) (lf 155659)) (node (lf 3825541157) (lf 1008918473160097820) (lf 3825541157) (lf 3825541157)) (node (lf 53331750412361) (lf 9371909862027747311674) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507124760752) (lf 5682263785514463297550) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 11476787339) (lf 1008901983103090734) (lf 122060556402776) (lf 11476787339)) (node (lf 16174686383) (lf 1008908577555300396) (lf 16174686383) (lf 16174686383)) (node (lf 9076770979996205891734) (lf 8486529217773582450784) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496543863466164280) (lf 7674728318260832927758) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1220629) (lf 1026922978548154426) (lf 1220629) (lf 1220629)) (node (lf 1564857) (lf 117659824472116) (lf 1564857) (lf 1564857)) (node (lf 123709890961569) (lf 1022425977399590938) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522845) (lf 114359142055956) (lf 3522845) (lf 3522845))) (node (node (lf 1279038238836817932) (lf 1144039658738401380) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5302231115) (lf 138552156323916) (lf 5302231115) (lf 5302231115)) (node (lf 1941675) (lf 1859806) (lf 1941675) (lf 1941675)) (node (lf 3408215) (lf 114359544709146) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597587) (lf 1105948) (lf 14765391920) (lf 1597587)) (node (lf 11745452195) (lf 126450682986524) (lf 11745452195) (lf 11745452195)) (node (lf 123709085573265) (lf 8486466156383682871372) (lf 123709085573265) (lf 123709085573265)) (node (lf 2007251) (lf 990874390923231246) (lf 2007251) (lf 2007251))) (node (node (lf 112159850864772) (lf 1008905279020367877) (lf 112159850864772) (lf 112159850864772)) (node (lf 31339638579221) (lf 1144031961552699436) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709622509769) (lf 1022401787203895308) (lf 123709622509769) (lf 123709622509769)) (node (lf 208915598835820) (lf 14899331086) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 10256777027746147745798) (lf 1135019265209892940) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8338874188302428700867) (lf 9371783757939645825076) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280644) (lf 16845635616) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408175) (lf 990879889018322966) (lf 3408175) (lf 3408175))) (node (node (lf 2214830097) (lf 360476) (lf 2214830097) (lf 2214830097)) (node (lf 12249124497688531386436) (lf 16912449620) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389501029) (lf 990873291277369356) (lf 8389501029) (lf 8389501029)) (node (lf 3375457) (lf 7969822190140798730272) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1171591) (lf 136348368306204) (lf 999906882167013438) (lf 1171591)) (node (lf 26941189316623) (lf 1117019159478976540) (lf 26941189316623) (lf 26941189316623)) (node (lf 696403) (lf 8412679181188222074958) (lf 696403) (lf 696403)) (node (lf 8121131061) (lf 7969714093854136991758) (lf 8121131061) (lf 8121131061))) (node (node (lf 3288473615) (lf 13691297868) (lf 3288473615) (lf 3288473615)) (node (lf 1405189058262892568) (lf 11677630510) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 190221015138330) (lf 936826794463068174) (lf 190221015138330) (lf 190221015138330)) (node (lf 1148555360443678942) (lf 990879888884105236) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 5973155865) (lf 131950321729620) (lf 5973155865) (lf 5973155865)) (node (lf 56630687883331) (lf 8486511179185817124916) (lf 56630687883331) (lf 56630687883331)) (node (lf 1108016365720846502) (lf 936845486160740400) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440955) (lf 122060555862038) (lf 3440955) (lf 3440955))) (node (node (lf 12013887651) (lf 918833285130780700) (lf 12013887651) (lf 12013887651)) (node (lf 8117504253868195217548) (lf 131956697071716) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584210991) (lf 87970325725196) (lf 7584210991) (lf 7584210991)) (node (lf 3309929) (lf 122056528953376) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1646737) (lf 123154362794028) (lf 972885278631592004) (lf 1646737)) (node (lf 131403384938639) (lf 1144013269854748716) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104419557713788998) (lf 1117018059967332436) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121147479) (lf 747675610448707598) (lf 8121147479) (lf 8121147479))) (node (node (lf 14027071633) (lf 16107233392) (lf 14027071633) (lf 14027071633)) (node (lf 12550758555) (lf 9298086850338686091310) (lf 12550758555) (lf 12550758555)) (node (lf 139653010940110) (lf 15234924564) (lf 139653010940110) (lf 139653010940110)) (node (lf 3293449) (lf 7674674278363839266836) (lf 3293449) (lf 3293449))) (node (node (lf 221203) (lf 1080987064797626464) (lf 221203) (lf 221203)) (node (lf 5436416071) (lf 113262180548666) (lf 5436416071) (lf 5436416071)) (node (lf 108807751456828358694338600) (lf 124809469542470) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490125) (lf 96767358402586) (lf 3490125) (lf 3490125))) (node (node (lf 56628003266595) (lf 15435874332) (lf 56628003266595) (lf 56628003266595)) (node (lf 122609573945487) (lf 8265060181606887161914) (lf 122609573945487) (lf 122609573945487)) (node (lf 16040714415) (lf 990896381021896716) (lf 16040714415) (lf 16040714415)) (node (lf 3506547) (lf 114360215797796) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 7231979457584931782704) (lf 1138821)) (node (lf 7046897705) (lf 1117004865827602460) (lf 7046897705) (lf 7046897705)) (node (lf 62128917192781) (lf 9150611983537613340730) (lf 62128917192781) (lf 62128917192781)) (node (lf 958547) (lf 6789068429939049660430) (lf 958547) (lf 958547))) (node (node (lf 7453250302387237781643) (lf 1116988374025961518) (lf 14496366680) (lf 7453250302387237781643)) (node (lf 1080961229026295952) (lf 112155823800364) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 53332287348821) (lf 9372026976508780085344) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905641107641) (lf 7674737325460087685134) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 46732801187861) (lf 1144016568389681157) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819308705) (lf 131953475846196) (lf 12819308705) (lf 12819308705)) (node (lf 1013431976714764448) (lf 124804905369626) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3244321) (lf 122060555845652) (lf 3244321) (lf 3244321))) (node (node (lf 4228128795) (lf 1135033558861054054) (lf 4228128795) (lf 4228128795)) (node (lf 614467) (lf 123159127523406) (lf 614467) (lf 614467)) (node (lf 1958059) (lf 2056296) (lf 1958059) (lf 1958059)) (node (lf 3211609) (lf 122060555894810) (lf 3211609) (lf 3211609)))) (node (node (node (lf 106501) (lf 5637373957) (lf 999903583229427768) (lf 106501)) (node (lf 12550758539) (lf 139646433132572) (lf 12550758539) (lf 12550758539)) (node (lf 123709085556881) (lf 9150611993433217990732) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023635) (lf 6493947546356924235790) (lf 2023635) (lf 2023635))) (node (node (lf 5301985295) (lf 1035926879268028468) (lf 5301985295) (lf 5301985295)) (node (lf 11363716797751741530132) (lf 1144040757645852716) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 136903762043033) (lf 1022418279878557708) (lf 136903762043033) (lf 136903762043033)) (node (lf 208915598835820) (lf 999881590580625428) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 117657945956486) (lf 113255335444487) (lf 117657945956486) (lf 117657945956486)) (node (lf 55531042086981) (lf 9298077846437966217268) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008066820260036) (lf 1022431475628900388) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3309873) (lf 6125057705276382412822) (lf 3309873) (lf 3309873))) (node (node (lf 10625756950164750401552) (lf 117653515894812) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12249124497688531337228) (lf 126458199326806) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8389500973) (lf 82472767504396) (lf 8389500973) (lf 8389500973)) (node (lf 3375461) (lf 7969849211738563002400) (lf 3375461) (lf 3375461)))) (node (node (node (lf 79791760605869320014184452) (lf 139646903238684) (lf 999913479236878398) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169894) (lf 1144046255204073500) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 680003) (lf 9371981930616901648462) (lf 680003) (lf 680003)) (node (lf 7852564565) (lf 6125057700878335901710) (lf 7852564565) (lf 7852564565))) (node (node (lf 5435957261) (lf 688133) (lf 5435957261) (lf 5435957261)) (node (lf 16711622837) (lf 126455514972206) (lf 16711622837) (lf 16711622837)) (node (lf 15034196172) (lf 15234875406) (lf 15034196172) (lf 15034196172)) (node (lf 9408965512754617893054) (lf 7231862348601457147924) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14563877015) (lf 138547391594580) (lf 14563877015) (lf 14563877015)) (node (lf 98531217821732469624815622) (lf 8855464075059188760628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755045) (lf 1022421581366280248) (lf 66527500755045) (lf 66527500755045)) (node (lf 3350935) (lf 10067181590) (lf 3350935) (lf 3350935))) (node (node (lf 29140078370853) (lf 1026919677798285340) (lf 29140078370853) (lf 29140078370853)) (node (lf 8707854109071898083468) (lf 131956831289446) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735119) (lf 7010555458514021908492) (lf 8523735119) (lf 8523735119)) (node (lf 3457387) (lf 91270471270436) (lf 3457387) (lf 3457387)))) (node (node (node (lf 7379454317793767374980) (lf 136348368306220) (lf 13154189380) (lf 7379454317793767374980)) (node (lf 8781505959783715651726) (lf 688172) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122610110882003) (lf 1144040757645852756) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114800375) (lf 990888684574605326) (lf 17114800375) (lf 17114800375))) (node (node (lf 1543675923) (lf 16912449541) (lf 1543675923) (lf 1543675923)) (node (lf 2072757) (lf 1116988373153251374) (lf 2072757) (lf 2072757)) (node (lf 53332287299617) (lf 1022425977131155478) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162383) (lf 7231979442191768993812) (lf 3162383) (lf 3162383))) (node (node (lf 10403070090) (lf 1144037459580928096) (lf 10403070090) (lf 10403070090)) (node (lf 5973286981) (lf 125356808634426) (lf 5973286981) (lf 5973286981)) (node (lf 893003) (lf 124809335406672) (lf 893003) (lf 893003)) (node (lf 3490127) (lf 7231979445490303877146) (lf 3490127) (lf 3490127))) (node (node (lf 127005338427555) (lf 17046683676) (lf 127005338427555) (lf 127005338427555)) (node (lf 131406606491847) (lf 927843783457488954) (lf 131406606491847) (lf 131406606491847)) (node (lf 62129856716849) (lf 990899679556829196) (lf 62129856716849) (lf 62129856716849)) (node (lf 3424633) (lf 11006705700) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1138823) (lf 1089543) (lf 104465416306736) (lf 1138823)) (node (lf 11879653541) (lf 1008919572671741980) (lf 11879653541) (lf 11879653541)) (node (lf 101553310987325458780586000) (lf 9372062984415078187066) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974899) (lf 999880490666328078) (lf 974899) (lf 974899))) (node (node (lf 24740957921293) (lf 837768490630152197) (lf 24740957921293) (lf 24740957921293)) (node (lf 3959840787) (lf 113255335444524) (lf 3959840787) (lf 3959840787)) (node (lf 66526963769431) (lf 9298276031209849946212) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521802424) (lf 891790798524825614) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 810731505810817156) (lf 112159112200268) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1450145) (lf 7527109350565335220276) (lf 1450145) (lf 1450145)) (node (lf 827491) (lf 1022407286104293408) (lf 827491) (lf 827491)) (node (lf 3309861) (lf 9932963860) (lf 3309861) (lf 3309861))) (node (node (lf 1812127759) (lf 1144046255673950320) (lf 1812127759) (lf 1812127759)) (node (lf 13758980235) (lf 136353267253326) (lf 13758980235) (lf 13758980235)) (node (lf 2056363) (lf 7674485122781442850828) (lf 2056363) (lf 2056363)) (node (lf 3342681) (lf 10335617050) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1155205) (lf 123154228576284) (lf 114361557975096) (lf 1155205)) (node (lf 26941055082509) (lf 1035951066443415580) (lf 26941055082509) (lf 26941055082509)) (node (lf 8855446076609906966728) (lf 9372026965513663807564) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1859795) (lf 990876589946519566) (lf 1859795) (lf 1859795))) (node (node (lf 783705509597364358) (lf 1116991672560844852) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12416622757) (lf 98967723868206) (lf 12416622757) (lf 12416622757)) (node (lf 1008925627905540248) (lf 1022435872064864268) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2089087) (lf 7010456383720266088468) (lf 2089087) (lf 2089087))) (node (node (lf 2214797335) (lf 1144027563976278094) (lf 2214797335) (lf 2214797335)) (node (lf 125907840344261) (lf 9371873829932193398836) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074083391570215076) (lf 1022413883576811558) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473717) (lf 990896381692985366) (lf 3473717) (lf 3473717))) (node (node (lf 2885984291) (lf 138546786959388) (lf 2885984291) (lf 2885984291)) (node (lf 121509793849485) (lf 139652339056726) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177933) (lf 990876589812301836) (lf 16175177933) (lf 16175177933)) (node (lf 3506533) (lf 104464342564896) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1384583) (lf 360453) (lf 122060556189758) (lf 1384583)) (node (lf 97318524510375) (lf 11677319212) (lf 97318524510375) (lf 97318524510375)) (node (lf 48933972254741) (lf 1135024762163740756) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712114405) (lf 7305649321597894688782) (lf 16712114405) (lf 16712114405))) (node (node (lf 9731956877) (lf 15033475168) (lf 9731956877) (lf 9731956877)) (node (lf 1531963) (lf 139649654702126) (lf 1531963) (lf 1531963)) (node (lf 138553499295948) (lf 1022413882368851988) (lf 138553499295948) (lf 138553499295948)) (node (lf 3416479) (lf 6494001592850987663380) (lf 3416479) (lf 3416479))) (node (node (lf 12416458905) (lf 1026938371845161046) (lf 12416458905) (lf 12416458905)) (node (lf 127008023109831) (lf 8855473082258443518004) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454243881) (lf 124806918635576) (lf 62129454243881) (lf 62129454243881)) (node (lf 3342661) (lf 990879889286758426) (lf 3342661) (lf 3342661))) (node (node (lf 125906229469349) (lf 1144013269854748700) (lf 125906229469349) (lf 125906229469349)) (node (lf 100949364581849158054887438) (lf 136355548954736) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114734831) (lf 96766418878476) (lf 17114734831) (lf 17114734831)) (node (lf 3408241) (lf 96768029491236) (lf 3408241) (lf 3408241)))) (node (node (node (lf 2885787659) (lf 810743599364210734) (lf 118760544075846) (lf 2885787659)) (node (lf 26941189365777) (lf 15435874348) (lf 26941189365777) (lf 26941189365777)) (node (lf 119311441649815) (lf 1144052852273938516) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783959) (lf 828740403741523982) (lf 17114783959) (lf 17114783959))) (node (node (lf 10134659219) (lf 17046683655) (lf 10134659219) (lf 10134659219)) (node (lf 69823216705583) (lf 9298122879135705120814) (lf 69823216705583) (lf 69823216705583)) (node (lf 193520556703776) (lf 124804636934166) (lf 193520556703776) (lf 193520556703776)) (node (lf 3326229) (lf 999903580813508628) (lf 3326229) (lf 3326229))) (node (node (lf 102264984453258) (lf 1080989263820882020) (lf 102264984453258) (lf 102264984453258)) (node (lf 7047159881) (lf 139650460008506) (lf 7047159881) (lf 7047159881)) (node (lf 811083) (lf 16846028880) (lf 811083) (lf 811083)) (node (lf 3342673) (lf 999903581216161818) (lf 3342673) (lf 3342673))) (node (node (lf 1035923583082487942) (lf 963872580610506780) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8191291231262545068174) (lf 9371873833230728282170) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577312605488510992432) (lf 990906276626694156) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3219847) (lf 7231979452087373643814) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 548869) (lf 3473789) (lf 882796793409601574) (lf 548869)) (node (lf 3825541159) (lf 1144016568389681180) (lf 3825541159) (lf 3825541159)) (node (lf 1712209) (lf 1144016568389894202) (lf 1712209) (lf 1712209)) (node (lf 132507124990128) (lf 14765096972) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 11476770955) (lf 918829990421299246) (lf 14765654096) (lf 11476770955)) (node (lf 11216124826914660876304) (lf 918836583665713196) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076798002144061571270) (lf 9372026971011221946454) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528305946681) (lf 855762001505796110) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013723795) (lf 102263507550266) (lf 12013723795) (lf 12013723795)) (node (lf 17114325167) (lf 112162266251316) (lf 17114325167) (lf 17114325167)) (node (lf 123710025179297) (lf 1022418280818081818) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440925) (lf 882786897804951572) (lf 3440925) (lf 3440925))) (node (node (lf 10477894764999764770828) (lf 1117018059967332359) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14564270277) (lf 125358016593996) (lf 14564270277) (lf 14564270277)) (node (lf 1941731) (lf 1859804) (lf 1941731) (lf 1941731)) (node (lf 3490133) (lf 990900780007997466) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335435) (lf 98959536390149) (lf 114361021104176) (lf 1335435)) (node (lf 3154485291) (lf 117653516222492) (lf 3154485291) (lf 3154485291)) (node (lf 132505178595533) (lf 1117004865827668044) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023669) (lf 6051207674188580175886) (lf 2023669) (lf 2023669))) (node (node (lf 79174300680324) (lf 98961684070405) (lf 79174300680324) (lf 79174300680324)) (node (lf 837768498751226002) (lf 139646433132588) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 103972048106303450790821912) (lf 1022395190134030348) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2056379) (lf 122060555796494) (lf 2056379) (lf 2056379))) (node (node (lf 1237015) (lf 1080976069681348684) (lf 1237015) (lf 1237015)) (node (lf 13356277955) (lf 8412553066105004310580) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 1022435873407041568) (lf 1859747) (lf 1859747)) (node (lf 3457325) (lf 84672461881366) (lf 3457325) (lf 3457325))) (node (node (lf 1288063580436119566) (lf 1144052852273938439) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 42336231399437) (lf 15301640276) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389533805) (lf 7010429357724455305228) (lf 8389533805) (lf 8389533805)) (node (lf 3490139) (lf 91270202834976) (lf 3490139) (lf 3490139)))) (node (node (node (lf 188423) (lf 126452897726492) (lf 14899675192) (lf 188423)) (node (lf 26941189349415) (lf 1135032458745249820) (lf 26941189349415) (lf 26941189349415)) (node (lf 8855446076609772716176) (lf 1080977167783460942) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8389599349) (lf 7010483402019495477262) (lf 8389599349) (lf 8389599349))) (node (node (lf 1187857) (lf 1144013269854748679) (lf 1187857) (lf 1187857)) (node (lf 9002839869819446395028) (lf 102266258800686) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 23220338762) (lf 1022399588314824718) (lf 23220338762) (lf 23220338762)) (node (lf 1720444884563640382) (lf 6789122476433113088020) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 5972893717) (lf 125353251864660) (lf 5972893717) (lf 5972893717)) (node (lf 1026932878649892996) (lf 1144013269855010868) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 131407143297191) (lf 1022435873809694758) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309881) (lf 108861718052886) (lf 3309881) (lf 3309881))) (node (node (lf 12013838499) (lf 95663149137948) (lf 12013838499) (lf 12013838499)) (node (lf 121509793800333) (lf 138553498501216) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211047) (lf 7010483400919983849484) (lf 7584211047) (lf 7584211047)) (node (lf 3457383) (lf 118757993938976) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1646725) (lf 5637505029) (lf 7969930296323065118788) (lf 1646725)) (node (lf 131403519221903) (lf 12080021548) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544308436063486509076) (lf 1135030259721961556) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023543) (lf 7305658328797149446158) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 16107044869) (lf 11879456909) (lf 11879456909)) (node (lf 11584834533905444192282) (lf 927837186387722286) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1144037465621446862) (lf 1022435872601735188) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3211529) (lf 990888684977258516) (lf 3211529) (lf 3211529))) (node (node (lf 3959660571) (lf 1117010364392734806) (lf 3959660571) (lf 3959660571)) (node (lf 8486466157489704943750) (lf 9372062981116543303732) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500738633) (lf 15235317828) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375437) (lf 7305703371390492999706) (lf 3375437) (lf 3375437))) (node (node (lf 1026919682362613892) (lf 14362001436) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 122609573945543) (lf 139654889193596) (lf 122609573945543) (lf 122609573945543)) (node (lf 16040911023) (lf 7231979437793722482700) (lf 16040911023) (lf 16040911023)) (node (lf 3391859) (lf 104464611000356) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548875) (lf 3383707) (lf 14899527718) (lf 548875)) (node (lf 7046766629) (lf 1026932871938015260) (lf 7046766629) (lf 7046766629)) (node (lf 62128917192783) (lf 9298167921729048674362) (lf 62128917192783) (lf 62128917192783)) (node (lf 132506990543024) (lf 5903624714399380570126) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 13624270987) (lf 1026916381478387758) (lf 120960775422040) (lf 13624270987)) (node (lf 132503030849681) (lf 1080966172666970156) (lf 132503030849681) (lf 132503030849681)) (node (lf 9076798002144061472918) (lf 9371972933313251541088) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872496543863466033208) (lf 990899679691046926) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 29139004465171) (lf 1116994970222804997) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564849) (lf 123157382692916) (lf 1564849) (lf 1564849)) (node (lf 123709890896033) (lf 1022431474957811738) (lf 123709890896033) (lf 123709890896033)) (node (lf 3408159) (lf 990910675210141716) (lf 3408159) (lf 3408159))) (node (node (lf 1279039888305586188) (lf 1080990363332509798) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5167996995) (lf 139651667968076) (lf 5167996995) (lf 5167996995)) (node (lf 1958115) (lf 2056414) (lf 1958115) (lf 1958115)) (node (lf 3424599) (lf 990910675612794906) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597603) (lf 102263507337244) (lf 14899609648) (lf 1597603)) (node (lf 12550791339) (lf 131948912214044) (lf 12550791339) (lf 12550791339)) (node (lf 132505178595473) (lf 9298167931624653324364) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007219) (lf 999881590177972238) (lf 2007219) (lf 2007219))) (node (node (lf 1171471) (lf 1008905281503756340) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 1135030259721961516) (lf 31339638464533) (lf 31339638464533)) (node (lf 136904298930391) (lf 1022405085738827788) (lf 136904298930391) (lf 136904298930391)) (node (lf 25502392436) (lf 9530310670) (lf 25502392436) (lf 25502392436))) (node (node (lf 83573018345606) (lf 1144026464464650316) (lf 83573018345606) (lf 83573018345606)) (node (lf 1613893) (lf 918833285667848244) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 1022408385884373028) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457327) (lf 999887088273063958) (lf 3457327) (lf 3457327))) (node (node (lf 6509830173) (lf 102258474057756) (lf 6509830173) (lf 6509830173)) (node (lf 12248998395249496195084) (lf 17046683732) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7315693645) (lf 81373255860236) (lf 7315693645) (lf 7315693645)) (node (lf 3408225) (lf 990893083829141536) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1237127) (lf 136347495137287) (lf 999907981678657598) (lf 1237127)) (node (lf 34637904994319) (lf 1144040757645852700) (lf 34637904994319) (lf 34637904994319)) (node (lf 5704933443) (lf 8855401038958056620110) (lf 5704933443) (lf 5704933443)) (node (lf 8389566565) (lf 990879888481452046) (lf 8389566565) (lf 8389566565))) (node (node (lf 5435957263) (lf 13691314252) (lf 5435957263) (lf 5435957263)) (node (lf 11511308765289616048152) (lf 117659421818926) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 190221015138330) (lf 1022431474152505358) (lf 190221015138330) (lf 190221015138330)) (node (lf 1148555360443678910) (lf 999887088138846228) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10268893333) (lf 136347495596037) (lf 10268893333) (lf 10268893333)) (node (lf 56630687948871) (lf 9298167918430513791028) (lf 56630687948871) (lf 56630687948871)) (node (lf 1108012517094375590) (lf 124806381764656) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3473723) (lf 14765178902) (lf 3473723) (lf 3473723))) (node (node (lf 1351717) (lf 927840484519739420) (lf 1351717) (lf 1351717)) (node (lf 8707800064226900869260) (lf 136354743648356) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735143) (lf 7674584201973245181964) (lf 8523735143) (lf 8523735143)) (node (lf 3342697) (lf 14899478560) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1384601) (lf 125353251864620) (lf 122060556238916) (lf 1384601)) (node (lf 7010555477762724118670) (lf 12482723884) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12618104419557713788950) (lf 1144039658134208596) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8523800679) (lf 91268994875406) (lf 8523800679) (lf 8523800679))) (node (node (lf 14027202705) (lf 16643981317) (lf 14027202705) (lf 14027202705)) (node (lf 9224227823600260169882) (lf 963865983540953134) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1144037465621446862) (lf 16845537300) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3326217) (lf 7969822183543728963604) (lf 3326217) (lf 3326217))) (node (node (lf 221195) (lf 1080987064931844192) (lf 221195) (lf 221195)) (node (lf 5973286983) (lf 12482936890) (lf 5973286983) (lf 5973286983)) (node (lf 108807751488355205487591464) (lf 124807858159686) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3539277) (lf 7674674281662374150170) (lf 3539277) (lf 3539277))) (node (node (lf 10846892702916925472774) (lf 16107044892) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 131405666967695) (lf 8855355991966666555450) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372026984762097385646) (lf 999903580276637708) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3252619) (lf 118758262374436) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 990896383437815856) (lf 1204357)) (node (lf 11342766245) (lf 1135019264605519900) (lf 11342766245) (lf 11342766245)) (node (lf 53331750395921) (lf 9371972912422530613306) (lf 53331750395921) (lf 53331750395921)) (node (lf 958515) (lf 7010429358823966933006) (lf 958515) (lf 958515))) (node (node (lf 1155085) (lf 1135002772535476270) (lf 1818844) (lf 1155085)) (node (lf 1466419) (lf 963882476215304236) (lf 1466419) (lf 1466419)) (node (lf 48934106603593) (lf 9150621013826612281444) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905708437720) (lf 7969885230639977381902) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 83417800140907063963435012) (lf 1144016568860000314) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819243169) (lf 136351522422836) (lf 12819243169) (lf 12819243169)) (node (lf 1013431976714698912) (lf 10335576090) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3178789) (lf 120956212019220) (lf 3178789) (lf 3178789))) (node (node (lf 2214780943) (lf 1144040757645852677) (lf 2214780943) (lf 2214780943)) (node (lf 614411) (lf 125358150811726) (lf 614411) (lf 614411)) (node (lf 1859787) (lf 6051171644292049518604) (lf 1859787) (lf 1859787)) (node (lf 3227993) (lf 120956614672410) (lf 3227993) (lf 3227993)))) (node (node (node (lf 172037) (lf 8926167068) (lf 855785091249979448) (lf 172037)) (node (lf 837765199679471754) (lf 1117010363385823260) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 132505178579089) (lf 9371972922318135263308) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023603) (lf 7010456380421731205134) (lf 2023603) (lf 2023603))) (node (node (lf 81605370723237347941498886) (lf 1080962874132037637) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11363716796102272647188) (lf 1144046255204073516) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 136904298930377) (lf 1022421578413490188) (lf 136904298930377) (lf 136904298930377)) (node (lf 16980549853) (lf 82473304375316) (lf 16980549853) (lf 16980549853))) (node (node (lf 117657878806662) (lf 1026933973664432206) (lf 117657878806662) (lf 117657878806662)) (node (lf 97926681079912863791333380) (lf 9371864822732938641460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099008066820260004) (lf 1022435873675477028) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3277107) (lf 91269531746326) (lf 3277107) (lf 3277107))) (node (node (lf 15100813465) (lf 123151745122332) (lf 15100813465) (lf 15100813465)) (node (lf 121510062301387) (lf 131955757547606) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315497005) (lf 7010456379322219577356) (lf 7315497005) (lf 7315497005)) (node (lf 3391845) (lf 990896382364074016) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1106053) (lf 139647037456412) (lf 990910678028714046) (lf 1106053)) (node (lf 91277957943850287122169870) (lf 1135043453861691420) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134467) (lf 9372026966613175435342) (lf 14430134467) (lf 14430134467)) (node (lf 7852564533) (lf 6789140487533087719438) (lf 7852564533) (lf 7852564533))) (node (node (lf 3288604689) (lf 1089620) (lf 3288604689) (lf 3288604689)) (node (lf 16711622825) (lf 131953073193006) (lf 16711622825) (lf 16711622825)) (node (lf 16913268957) (lf 16845488142) (lf 16913268957) (lf 16913268957)) (node (lf 3162371) (lf 7969732111551181389844) (lf 3162371) (lf 3162371))) (node (node (lf 10805780629) (lf 139646903238740) (lf 10805780629) (lf 10805780629)) (node (lf 118211393167559) (lf 9150611980239078457396) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731273498697) (lf 1022425979412856888) (lf 57731273498697) (lf 57731273498697)) (node (lf 3547567) (lf 7010483408616565243930) (lf 3547567) (lf 3547567))) (node (node (lf 55528894308389) (lf 1035926877187244060) (lf 55528894308389) (lf 55528894308389)) (node (lf 1695823) (lf 136354877866086) (lf 1695823) (lf 1695823)) (node (lf 8523735087) (lf 7231916387398939181068) (lf 8523735087) (lf 8523735087)) (node (lf 3506539) (lf 7010555471708161441828) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1138699) (lf 138547391594540) (lf 936857581124190278) (lf 1138699)) (node (lf 8781505959783715618958) (lf 14362001452) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122610110881991) (lf 1144046255204073556) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130791) (lf 792711606722494478) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812111379) (lf 16912523388) (lf 1812111379) (lf 1812111379)) (node (lf 16912957620) (lf 1135002771931168814) (lf 16912957620) (lf 16912957620)) (node (lf 193520556769360) (lf 1022431474689376278) (lf 193520556769360) (lf 193520556769360)) (node (lf 3195157) (lf 7674701299961603538964) (lf 3195157) (lf 3195157))) (node (node (lf 12483518610) (lf 1144037459715145824) (lf 12483518610) (lf 12483518610)) (node (lf 7047028805) (lf 126456320278586) (lf 7047028805) (lf 7047028805)) (node (lf 892971) (lf 124809469624400) (lf 892971) (lf 892971)) (node (lf 3211601) (lf 7674701303260138422298) (lf 3211601) (lf 3211601))) (node (node (lf 783718705347707014) (lf 918836583665713180) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 122609439662223) (lf 8855364999165921312826) (lf 122609439662223) (lf 122609439662223)) (node (lf 62129722695761) (lf 882782499758440460) (lf 62129722695761) (lf 62129722695761)) (node (lf 3449251) (lf 990888686185218086) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204359) (lf 2953019397) (lf 990899681972748336) (lf 1204359)) (node (lf 12416524453) (lf 1026933971449659420) (lf 12416524453) (lf 12416524453)) (node (lf 101553901283135817486237712) (lf 927853679062138956) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811091) (lf 666610817155891214) (lf 811091) (lf 811091))) (node (node (lf 42333143965709) (lf 837768495663366196) (lf 42333143965709) (lf 42333143965709)) (node (lf 11289668610479358230546) (lf 1144027563506122796) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 66526963769429) (lf 9372026979807314968678) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905708208312) (lf 108861181181966) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 83572884127876) (lf 963882479369502796) (lf 83572884127876) (lf 83572884127876)) (node (lf 12416589985) (lf 7600896326860307644468) (lf 12416589985) (lf 12416589985)) (node (lf 843875) (lf 1022413883174158368) (lf 843875) (lf 843875)) (node (lf 3162407) (lf 5903651740395191353366) (lf 3162407) (lf 3162407))) (node (node (lf 4228079639) (lf 1144046255204073479) (lf 4228079639) (lf 4228079639)) (node (lf 13893198019) (lf 138552290541646) (lf 13893198019) (lf 13893198019)) (node (lf 1663147) (lf 990869992742436876) (lf 1663147) (lf 1663147)) (node (lf 3359067) (lf 6125057710773940551712) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1220741) (lf 123154362794012) (lf 118759604551736) (lf 1220741)) (node (lf 11068532859376786292772) (lf 1080987063388209180) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8265082710607389065360) (lf 9372062994310682837068) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1859763) (lf 999883789201260558) (lf 1859763) (lf 1859763))) (node (node (lf 927820697673220230) (lf 1116991671687872519) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12416622741) (lf 7600869301964008489006) (lf 12416622741) (lf 12416622741)) (node (lf 1117015867454570648) (lf 124809469067276) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 210015244697710) (lf 7969687075554907602964) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 3825410071) (lf 1144027563506122759) (lf 3825410071) (lf 3825410071)) (node (lf 918844288368394372) (lf 1008905279020630068) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731273252903) (lf 1022424878693253158) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506485) (lf 999903580947726358) (lf 3506485) (lf 3506485))) (node (node (lf 3422855203) (lf 139646432804892) (lf 3422855203) (lf 3422855203)) (node (lf 121510062301381) (lf 125359358771296) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980484325) (lf 999883789067042828) (lf 16980484325) (lf 16980484325)) (node (lf 3539301) (lf 990899680899006496) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1646727) (lf 1089580) (lf 14765506622) (lf 1646727)) (node (lf 105015240155307) (lf 95663149137964) (lf 105015240155307) (lf 105015240155307)) (node (lf 12544308436063486623812) (lf 1144031961552699476) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16712114357) (lf 7674584203072756809742) (lf 16712114357) (lf 16712114357))) (node (node (lf 10805715087) (lf 15033491552) (lf 10805715087) (lf 10805715087)) (node (lf 1414164371814629418) (lf 7600896323561772761134) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025162959) (lf 1022418280415428628) (lf 123710025162959) (lf 123710025162959)) (node (lf 3449251) (lf 7010510426915794632724) (lf 3449251) (lf 3449251))) (node (node (lf 14563942553) (lf 1035945571099918422) (lf 14563942553) (lf 14563942553)) (node (lf 7896134315035445444742) (lf 9150620987438333214772) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500755017) (lf 15235219512) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162439) (lf 999887088541499418) (lf 3162439) (lf 3162439))) (node (node (lf 810740302977712260) (lf 12482723868) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12322920481182758551566) (lf 138554572243056) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16175194319) (lf 7010591487311040937996) (lf 16175194319) (lf 16175194319)) (node (lf 3441009) (lf 990893084097576996) (lf 3441009) (lf 3441009)))) (node (node (node (lf 5033271307) (lf 11677319173) (lf 14765572166) (lf 5033271307)) (node (lf 62125695688749) (lf 16107044908) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804250415255) (lf 8486529212276024311894) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781975) (lf 101164599672846) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 918836583665713157) (lf 10403094675) (lf 10403094675)) (node (lf 8523341883) (lf 8855473078959908634670) (lf 8523341883) (lf 8523341883)) (node (lf 123710025212121) (lf 15234940950) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211543) (lf 855765300040679444) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236565) (lf 1080989262411497479) (lf 18143888236565) (lf 18143888236565)) (node (lf 13490512069) (lf 113263388508236) (lf 13490512069) (lf 13490512069)) (node (lf 811051) (lf 124809469689944) (lf 811051) (lf 811051)) (node (lf 3375445) (lf 855768598575562778) (lf 3375445) (lf 3375445))) (node (node (lf 1035923583015338118) (lf 1008908577555300380) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8781587041621250719886) (lf 963872580610719802) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312605488510795824) (lf 114358605185036) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3375485) (lf 990896382766727206) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 90119) (lf 3506557) (lf 108862791794726) (lf 90119)) (node (lf 7046766631) (lf 927853678659469340) (lf 7046766631) (lf 7046766631)) (node (lf 53331750412365) (lf 8412679170193105797178) (lf 53331750412365) (lf 53331750412365)) (node (lf 1085498367919390896) (lf 14899314700) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 13624254603) (lf 95666437783598) (lf 14899871824) (lf 13624254603)) (node (lf 11879702697) (lf 102260219002924) (lf 11879702697) (lf 11879702697)) (node (lf 8191327264458147414166) (lf 9298276023513268551766) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66527500640313) (lf 104463134605326) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161207443) (lf 963872583764852794) (lf 14161207443) (lf 14161207443)) (node (lf 140200551866543) (lf 113261777895476) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025113761) (lf 1022421579353014298) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473693) (lf 990900779605344276) (lf 3473693) (lf 3473693))) (node (node (lf 1279039888305635348) (lf 1135032459349426276) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14564335817) (lf 126457528238156) (lf 14564335817) (lf 14564335817)) (node (lf 2056429) (lf 2056412) (lf 2056429) (lf 2056429)) (node (lf 3539285) (lf 108861986488346) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597579) (lf 98964972404764) (lf 118759067680816) (lf 1597579)) (node (lf 3959791659) (lf 123151745450012) (lf 3959791659) (lf 3959791659)) (node (lf 123709085573321) (lf 1135019264605585484) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056437) (lf 7010438366023221690382) (lf 2056437) (lf 2056437))) (node (node (lf 918813498284261508) (lf 98964972666932) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1482805) (lf 1026938369496236076) (lf 1482805) (lf 1482805)) (node (lf 103972048137830297584074776) (lf 1022398488668962828) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2072701) (lf 14765113358) (lf 2072701) (lf 2072701))) (node (node (lf 5838675991) (lf 1117004865827602437) (lf 5838675991) (lf 5838675991)) (node (lf 14161584323) (lf 8855274923874838855732) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 124805308022816) (lf 1876069) (lf 1876069)) (node (lf 3506477) (lf 7010483406417541988374) (lf 3506477) (lf 3506477))) (node (node (lf 1318945) (lf 95660598984732) (lf 1318945) (lf 1318945)) (node (lf 44535388872717) (lf 16107044948) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194637) (lf 7674512144379207122956) (lf 7584194637) (lf 7584194637)) (node (lf 3539291) (lf 7674638256163890004000) (lf 3539291) (lf 3539291)))) (node (node (node (lf 319495) (lf 131950321729564) (lf 12348883000) (lf 319495)) (node (lf 26941189349391) (lf 1144039658134208540) (lf 26941189349391) (lf 26941189349391)) (node (lf 1728595) (lf 1135020364117213262) (lf 1728595) (lf 1728595)) (node (lf 8121131109) (lf 7231844330904412749838) (lf 8121131109) (lf 8121131109))) (node (node (lf 1140973581) (lf 12482723845) (lf 1140973581) (lf 1140973581)) (node (lf 1515577) (lf 112161863598126) (lf 1515577) (lf 1515577)) (node (lf 23220338714) (lf 1022401787338113038) (lf 23220338714) (lf 23220338714)) (node (lf 140204310257855) (lf 7010483405318030360596) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 3825475609) (lf 125351037140999) (lf 3825475609) (lf 3825475609)) (node (lf 1630279) (lf 9371909858729212428340) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 124805710676006) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359035) (lf 114359276273686) (lf 3359035) (lf 3359035))) (node (node (lf 11476983971) (lf 1135002771930857500) (lf 11476983971) (lf 11476983971)) (node (lf 130306960629901) (lf 139653010145376) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523751535) (lf 7674566187574735667212) (lf 8523751535) (lf 8523751535)) (node (lf 3506535) (lf 122060555943968) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1253521) (lf 8926167084) (lf 990906280384790596) (lf 1253521)) (node (lf 105015105904783) (lf 837768490630152236) (lf 105015105904783) (lf 105015105904783)) (node (lf 1761367) (lf 1144037459110920276) (lf 1761367) (lf 1761367)) (node (lf 8523817079) (lf 7674593210272011567118) (lf 8523817079) (lf 8523817079))) (node (node (lf 14026940557) (lf 16107217008) (lf 14026940557) (lf 14026940557)) (node (lf 12819325083) (lf 8855364992568851546158) (lf 12819325083) (lf 12819325083)) (node (lf 123160269340878) (lf 124804502716436) (lf 123160269340878) (lf 123160269340878)) (node (lf 3227913) (lf 96766955749396) (lf 3227913) (lf 3227913))) (node (node (lf 237595) (lf 1144031961552699399) (lf 237595) (lf 237595)) (node (lf 1646665) (lf 9372080995515052818484) (lf 1646665) (lf 1646665)) (node (lf 66527500738601) (lf 1022431477910601798) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440973) (lf 7674638252865355120666) (lf 3440973) (lf 3440973))) (node (node (lf 1368103) (lf 15033171996) (lf 1368103) (lf 1368103)) (node (lf 114912858267791) (lf 7600977394952135344186) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718415) (lf 7674701295563557027852) (lf 17114718415) (lf 17114718415)) (node (lf 3424627) (lf 990899681167441956) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548883) (lf 3408255) (lf 11140923430) (lf 548883)) (node (lf 3825606697) (lf 1035940071326973980) (lf 3825606697) (lf 3825606697)) (node (lf 53331750412305) (lf 9371954898024021098554) (lf 53331750412305) (lf 53331750412305)) (node (lf 974965) (lf 6051198666989325418510) (lf 974965) (lf 974965))) (node (node (lf 11476885643) (lf 1035923580733145134) (lf 14765719640) (lf 11476885643)) (node (lf 16174686377) (lf 1116994970222805036) (lf 16174686377) (lf 16174686377)) (node (lf 9076798001593970114710) (lf 9371981940512506298464) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496542763149099064) (lf 882783599270068238) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 29139004497941) (lf 1116994971095728186) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564833) (lf 125356405981236) (lf 1564833) (lf 1564833)) (node (lf 123709622460577) (lf 1022435873004388378) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522847) (lf 972858890352525332) (lf 3522847) (lf 3522847))) (node (node (lf 2214813719) (lf 1080990363466727526) (lf 2214813719) (lf 2214813719)) (node (lf 630859) (lf 13825114190) (lf 630859) (lf 630859)) (node (lf 2056431) (lf 852067) (lf 2056431) (lf 2056431)) (node (lf 3473751) (lf 999917874867535898) (lf 3473751) (lf 3473751)))) (node (node (node (lf 7158066364012550996100) (lf 112159112134684) (lf 11812012080) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 136347495596060) (lf 11745452171) (lf 11745452171)) (node (lf 132505178579145) (lf 9371954907919625748556) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056439) (lf 82472901722126) (lf 2056439) (lf 2056439))) (node (node (lf 3154255887) (lf 1026919680013271092) (lf 3154255887) (lf 3154255887)) (node (lf 64324987297813) (lf 1144037459110920236) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709622509721) (lf 1022407284762116108) (lf 123709622509721) (lf 123709622509721)) (node (lf 25502392428) (lf 7010438369321756573716) (lf 25502392428) (lf 25502392428))) (node (node (lf 963853893275631750) (lf 113255335444485) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 55531042021443) (lf 8265060178308352278580) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076771388835266596) (lf 1022418281489170468) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3506479) (lf 720658410730946582) (lf 3506479) (lf 3506479))) (node (node (lf 6509830169) (lf 112155286667292) (lf 6509830169) (lf 6509830169)) (node (lf 12249124497688531386380) (lf 123159664394326) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315693613) (lf 7010438364923710062604) (lf 7315693613) (lf 7315693613)) (node (lf 3490145) (lf 101165807632416) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1368199) (lf 136348502523932) (lf 108864402407486) (lf 1368199)) (node (lf 25841409253391) (lf 1117024657037197340) (lf 25841409253391) (lf 25841409253391)) (node (lf 5704933395) (lf 9150548944137946316878) (lf 5704933395) (lf 5704933395)) (node (lf 8389566549) (lf 999887087736193038) (lf 8389566549) (lf 8389566549))) (node (node (lf 2214731789) (lf 13825515598) (lf 2214731789) (lf 2214731789)) (node (lf 1405189058262794264) (lf 123156980039726) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 139103322218701) (lf 1022435872199081998) (lf 139103322218701) (lf 139103322218701)) (node (lf 1148555360443547838) (lf 87970862596116) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10805780631) (lf 136348368306260) (lf 10805780631) (lf 10805780631)) (node (lf 98530627489893313900199942) (lf 9371954894725486215220) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 15235153968) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506491) (lf 122055857864726) (lf 3506491) (lf 3506491))) (node (node (lf 29140078338083) (lf 98961684070428) (lf 29140078338083) (lf 29140078338083)) (node (lf 8707854109071898132620) (lf 138553766936676) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927759) (lf 90169349013516) (lf 7449927759) (lf 7449927759)) (node (lf 3359083) (lf 10738270240) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1646745) (lf 131950321729580) (lf 14765555780) (lf 1646745)) (node (lf 8781505959783715651750) (lf 13690830892) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12618104419557713690646) (lf 1117019159478976596) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8523800663) (lf 7305703364793423233038) (lf 8523800663) (lf 8523800663))) (node (node (lf 7674638256168252850316) (lf 16644087928) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1532085) (lf 1008901980485746734) (lf 1532085) (lf 1532085)) (node (lf 139652943757518) (lf 1022401787874983958) (lf 139652943757518) (lf 139652943757518)) (node (lf 3195149) (lf 990893083023835156) (lf 3195149) (lf 3195149))) (node (node (lf 483355) (lf 1117015861816655968) (lf 483355) (lf 483355)) (node (lf 7047028807) (lf 117660227125306) (lf 7047028807) (lf 7047028807)) (node (lf 108807751488355205353373736) (lf 15235334214) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3408207) (lf 990893083426488346) (lf 3408207) (lf 3408207))) (node (node (lf 10847144907794660253702) (lf 16643981340) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 122609439695047) (lf 9150503897146556252218) (lf 122609439695047) (lf 122609439695047)) (node (lf 1974385) (lf 855760901994168332) (lf 1974385) (lf 1974385)) (node (lf 3375481) (lf 120957285761060) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 999903582692556848) (lf 1335429)) (node (lf 11879653543) (lf 1144026463994478620) (lf 11879653543) (lf 11879653543)) (node (lf 62128917192721) (lf 9372026955618059157562) (lf 62128917192721) (lf 62128917192721)) (node (lf 974947) (lf 7674512145478718750734) (lf 974947) (lf 974947))) (node (node (lf 24740957888523) (lf 1144009971790233646) (lf 1802344) (lf 24740957888523)) (node (lf 3959857203) (lf 1117004865827602476) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882133) (lf 9371981942711529554020) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905708437688) (lf 990900779202691086) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 83418980732527781374738436) (lf 927853682350473292) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515697) (lf 138550545711156) (lf 1515697) (lf 1515697)) (node (lf 1013431976446263456) (lf 15234973722) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3195173) (lf 14765162516) (lf 3195173) (lf 3195173))) (node (node (lf 4228128791) (lf 1144040757645852679) (lf 4228128791) (lf 4228128791)) (node (lf 13893214411) (lf 126457662455886) (lf 13893214411) (lf 13893214411)) (node (lf 1859755) (lf 6493893502061884063756) (lf 1859755) (lf 1859755)) (node (lf 3277145) (lf 14765211674) (lf 3277145) (lf 3277145)))) (node (node (node (lf 303109) (lf 117656670355484) (lf 104465953177656) (lf 303109)) (node (lf 26941055131685) (lf 1144031961552699420) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353737) (lf 9298194953222417596492) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056419) (lf 7231817309306648477710) (lf 2056419) (lf 2056419))) (node (node (lf 113811198713999) (lf 1080962875541815348) (lf 113811198713999) (lf 113811198713999)) (node (lf 11363716797751741415444) (lf 1144050653250650156) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 136904298930329) (lf 1022425976460066828) (lf 136904298930329) (lf 136904298930329)) (node (lf 16980484317) (lf 5903651739295679725588) (lf 16980484317) (lf 16980484317))) (node (node (lf 1253401) (lf 1080977169192976462) (lf 1253401) (lf 1253401)) (node (lf 97926681115943860034904068) (lf 927840484922605620) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1062975421309026468) (lf 124805576458276) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3375413) (lf 96767089967126) (lf 3375413) (lf 3375413))) (node (node (lf 15100813457) (lf 126450682658844) (lf 15100813457) (lf 15100813457)) (node (lf 114912724082829) (lf 136353804124246) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177957) (lf 7674539165976971395084) (lf 16175177957) (lf 16175177957)) (node (lf 3424613) (lf 999903581618815008) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1187975) (lf 95666437472300) (lf 999917877283455038) (lf 1187975)) (node (lf 91277957943850287122137102) (lf 1144050653250650140) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430134419) (lf 9372081009808703979598) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 7010501416418004992014) (lf 7852433461) (lf 7852433461))) (node (node (lf 5436088337) (lf 688135) (lf 5436088337) (lf 5436088337)) (node (lf 16711622809) (lf 136351119769646) (lf 16711622809) (lf 16711622809)) (node (lf 138553499295948) (lf 1022401787740766228) (lf 138553499295948) (lf 138553499295948)) (node (lf 3195139) (lf 990882087907393556) (lf 3195139) (lf 3195139))) (node (node (lf 12416393365) (lf 1026938371710943318) (lf 12416393365) (lf 12416393365)) (node (lf 127007486173379) (lf 9298185932829023305780) (lf 127007486173379) (lf 127007486173379)) (node (lf 66528037642343) (lf 1022431476971077688) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195205) (lf 7231844337501482516506) (lf 3195205) (lf 3195205))) (node (node (lf 55528894341157) (lf 1080962874132037660) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535523106831) (lf 138553901154406) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449731119) (lf 7674638245168773726220) (lf 7449731119) (lf 7449731119)) (node (lf 3539307) (lf 7674638258362913259556) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1006739467) (lf 139646903238700) (lf 114362497499206) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 15033172012) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804653084887) (lf 1135043453861691476) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712130775) (lf 96766553096206) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422724115) (lf 16912449543) (lf 3422724115) (lf 3422724115)) (node (lf 1564735) (lf 1144009971320127534) (lf 1564735) (lf 1564735)) (node (lf 1585320401054597152) (lf 1022435872735952918) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3277077) (lf 7969849205141493235732) (lf 3277077) (lf 3277077))) (node (node (lf 12483518602) (lf 1035953267547095140) (lf 12483518602) (lf 12483518602)) (node (lf 5973352521) (lf 131953878499386) (lf 5973352521) (lf 5973352521)) (node (lf 909387) (lf 124808529248336) (lf 909387) (lf 909387)) (node (lf 3244369) (lf 7969849208440028119066) (lf 3244369) (lf 3244369))) (node (node (lf 8486285992611741450374) (lf 927843783054671900) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131406606491791) (lf 9150512904345811009594) (lf 131406606491791) (lf 131406606491791)) (node (lf 62129454063665) (lf 990900779068473356) (lf 62129454063665) (lf 62129454063665)) (node (lf 3473785) (lf 96768163708966) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1335431) (lf 8925839388) (lf 107763951239216) (lf 1335431)) (node (lf 12416589993) (lf 1080977167783411740) (lf 12416589993) (lf 12416589993)) (node (lf 101553901350691461298454544) (lf 963882476215369804) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 811059) (lf 81373390077966) (lf 811059) (lf 811059))) (node (node (lf 42334217805837) (lf 918833285130780677) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550840499) (lf 123151745450028) (lf 12550840499) (lf 12550840499)) (node (lf 66526426865737) (lf 9298276032309361573990) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905573990584) (lf 990906276760911886) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 810731505810817156) (lf 1008918475777507404) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 104465954111648) (lf 837768492375031860) (lf 104465954111648) (lf 104465954111648)) (node (lf 1876195) (lf 1022418281220735008) (lf 1876195) (lf 1876195)) (node (lf 3309863) (lf 7010456384819777716246) (lf 3309863) (lf 3309863))) (node (node (lf 4228079631) (lf 1144050653720461432) (lf 4228079631) (lf 4228079631)) (node (lf 13893197963) (lf 139651802185806) (lf 13893197963) (lf 13893197963)) (node (lf 9224444023323630321834) (lf 78074720927756) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3391835) (lf 7010501426313609642016) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1351813) (lf 125353251864604) (lf 122060556140600) (lf 1351813)) (node (lf 11068532859376786292748) (lf 1035953265466703900) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8855378520966094717072) (lf 9372081008709192351820) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1728691) (lf 84671925010446) (lf 1728691) (lf 1728691))) (node (node (lf 7600842263877932630150) (lf 1135006071070359604) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101716973625493) (lf 8264952088618760306734) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117012018962432152) (lf 124803965845516) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1720444884563640382) (lf 990876590349172756) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 5972893719) (lf 117656670355540) (lf 5972893719) (lf 5972893719)) (node (lf 8412634141899923931268) (lf 1026919677798547508) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798918) (lf 1022425978204897318) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522869) (lf 855766399552307222) (lf 3522869) (lf 3522869))) (node (node (lf 3422871587) (lf 11677319196) (lf 3422871587) (lf 3422871587)) (node (lf 130306960662733) (lf 126458870415456) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906676941) (lf 84671790792716) (lf 15906676941) (lf 15906676941)) (node (lf 3359079) (lf 107762877497376) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1187973) (lf 102258474057733) (lf 122058542219326) (lf 1187973)) (node (lf 97318524510351) (lf 1116988373152940076) (lf 97318524510351) (lf 97318524510351)) (node (lf 12544182333624451366932) (lf 1026943867054456916) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16980549861) (lf 738668411193950222) (lf 16980549861) (lf 16980549861))) (node (node (lf 11879456911) (lf 15301910628) (lf 11879456911) (lf 11879456911)) (node (lf 1414164371814629402) (lf 837765193840148526) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 140202833862871) (lf 1022421578950361108) (lf 140202833862871) (lf 140202833862871)) (node (lf 3514795) (lf 7010555462912068419604) (lf 3514795) (lf 3514795))) (node (node (lf 14564139161) (lf 1080981567239487574) (lf 14564139161) (lf 14564139161)) (node (lf 8486430125394151096454) (lf 9371981916323250487348) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642341) (lf 16845832248) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211591) (lf 87971265249306) (lf 3211591) (lf 3211591))) (node (node (lf 1026913085091496068) (lf 13690830876) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12322920481182758518798) (lf 139654083887216) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16175194287) (lf 7674674273965792755724) (lf 16175194287) (lf 16175194287)) (node (lf 3457393) (lf 7231979450987862016036) (lf 3457393) (lf 3457393)))) (node (node (node (lf 5033287691) (lf 11678031918) (lf 14899789894) (lf 5033287691)) (node (lf 62125695688745) (lf 16643981356) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609976631447) (lf 8855473100950141190230) (lf 122609976631447) (lf 122609976631447)) (node (lf 2039929) (lf 7969849201842958352398) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 918836587491065914) (lf 12013707411) (lf 12013707411)) (node (lf 8523341871) (lf 9372026949020989390894) (lf 8523341871) (lf 8523341871)) (node (lf 123710025212113) (lf 16845553686) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277079) (lf 104463537258516) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236557) (lf 1080989263955099748) (lf 18143888236557) (lf 18143888236557)) (node (lf 14027399367) (lf 13690896460) (lf 14027399367) (lf 14027399367)) (node (lf 614443) (lf 124809066119256) (lf 614443) (lf 614443)) (node (lf 3391829) (lf 104463939911706) (lf 3391829) (lf 3391829))) (node (node (lf 1384489) (lf 1026922976333217820) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125297806) (lf 1008908577555513402) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507191877809) (lf 990910674673270796) (lf 132507191877809) (lf 132507191877809)) (node (lf 3391869) (lf 999903582021468198) (lf 3391869) (lf 3391869)))))))
set_option maxRecDepth 524288 in
private def p29928 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36540678e409b8300ec01f8dc0a447176c3664dc18192031c6e052218bb2152a90fc677095a1a5290ec5df0516181290dc51f0cb614ca90cc2d30589485e3f087b8a42b19342d5920d8a360ccc906852aa427200c35852118fda1b9c029441f883e47d68fa8052a41f14b4906c6ab24171edc3fa8802a41312dc03947e590021f9431152078f261bd63fd86f4a40b1c4c0d9520382a604b2900c43900e547e65bc91f917c91f4640087d0a3ff0a5c58b51fd8caa1f9e3fa87e70c451bce3fc86f2a2cf19b42e683fd068e1b148b3853ea27b19c4235913d0a7d1bbe3fd86eea3f7033489651f985f62b628fbc0eb00e518be313862f0d2e0b4c35282f4895312a4895c05322561e5a8fad1f50dcd1e563ca91f58fda1dda38cc7ed0e31262e4c4898b00e547ce070807282ef0a2c18f417582ee008c0ba51f185220a3c03951ef8bbe09ca8f6d0a923d7193c88344cd85c2479c26651e9835a13ea8b7c2a3054245ba8c0c6a30bd246028f3c7510eaa1e9a8f2c6a30cf2178436651e389f643be877879ca3c31fd43c651df8f621dca8eec15f043e476e0768072a20305a488051d98eaa1d428ebc7e10f8947561ad8548a3a7202c3a391d18d7e473e30d82dca39b1eb427c51cba1e61ff28e4c16f0991471e40087aca38b19b42e686bca387037c05e51c1869a14fa8b2c7af22c946fe0448172a37b027c19983b0a2f70e5c1e447d18f3e1f448bd51bb872246e622884c4a36f44ac02951b581663aaa3a2c7a90e8911b6228846ca3671a9418386d08dc31b8439051b18b76180a8d7c5c7221946b62e386bca357177c30451a98fa616028d3c5db0d9546962ef826ea34719ec36551a1869a41fa5a1c64f16851b6e36d87fea33f10242fe519d871e42a28a9c38f0b62454a8cdc22d0b3d44363d791650f3a1af4370860f22194666406879ca2cb1324263857722c9465e0d68fcca32b01ac03781b8a327174c36151918bb61b42884c0b31d051ebe405880f0dc21b6c3fe879f22111b7e36f87aea31f040c0b9518d820604d28a5c4d7212912f62d9914a897312e403784bca3170bc426a448d8d4a19ec18186ce890f12343198486a3130e7c1ce802ea30f1aa489f91858cda173435f51838a3a150a359c64f0d65460618386cca2ff085429a514f8b2a01c410a914ea2fb148429281f68fab1f542c047cf8f3a1f3c8bdc4c50c3a16028bcc6e10f9e16028bbc6b10b021ff440687ce8fab1f5426291758dbe1e92870d1750d521ff4370879d101643828bac3910ba6183c30986bd22e71104262517190021e7a8b7c39b073200ba8b6c6bd088311043cf516b805605ca858c391216145a62a88540a2cf1f0c40851658c321af28b1c5230a4a00ba8b0c66f0d79457e40287698fc21da28aec5a908120e2c04f83aea2b71b8440586bea2b317ec3ff88010fb5455e32686a8a2ab0e3c8a9c80f0db61e7c40586e10ffa1aa430984c4a2a3171c35f514f8b120e5c1ce833d0a6d453628f865f0b7a14d28a5c6af22931ff4370880b0d79451e7dd91459dfe060c6f85143845a09ca8a0c27d0bf944fe898880a8f871fd43e150aba156160289ec7c50fc21e3a89dc5810f461f843e950e7a1ce1b1289cc16921d144de26283af0f3a20343b251358f3a44c640687fc84af1b148988256a2671f8439651318e5a1f84409412f818603040118067025d44be0fa85e503f144b616780530e8644ae3ec86e8a2530c941af4101807e08540e081e081ff040407f8640814b177c05580a50b76021c117859ea24f11cc23b8640a13b14842a2859e87df0fbc84e836306c20f9419283c8a13b0df41bf83c887df0fbc84e51258bc6448e1cb859ea243013c10c8072823703f408d511f81fa055c08d511d86fe0f94221511b9f9e17dc7e151198076029238bc7fb0e2d445e10a804f038207e2003c04f042e07ea000c00d000e0004029834f0dc61d763fc875ca22b1a8c3399104a2271d24400870ca223442c26482df0f3a1854887c6e1221b1ff4358510b8e8e1d3c37086df0ffa1e94884c4c70992184c883c5730d6144162f483050d99440e17c80b30349440617190ff8c42132a36ec1d70db943f616a82d700e543ee3f387f50e9543e607d81208ecf0bf487890de8dbb0ccc329809f0a3614bc3db86dd0e461d9c87bd0c10afe0ec287ac067097543ce4068746a1e3432435f50d5a1aa13d2877c80d0f55110636d880e887710ec0358440a1db101c1c583aea1d71d243a786db0dbe203c3d286bd0aee1322860c5b5218143a617d85d504521b0c873d0c905c142f628d86550b5e42f2872c44b02261182871c51f0a6543862e983910d7a186426250b382ce42ca86fc2fd21bb059486dc22705c143661c28694a1af05bc17250d5a1461eaa869c65121a316cc35550cf8d821b0c30785710d55433616f86152175432e0b290c5a18a1b843fe86ad0c1e185436082df2193203c863c8010e9143163a3880b21870b7c30d86c0a183027c12050bf852e0b7285ec1d70a5d42ee17085750d5542e63ce879f0dc21b6c3fe880f216f1aa42b886bca16b05bc11484c70c420b92859c38f099142c630e84c4a15f175411286bf215b160440790ab90021f42854c44b0989429e192837d0cb60d02852c16f05c1428e406880aa1431b7c40a509f813e062284ec32906c9426e114822714bd) (ReplayFast.packedGroup 6 0x4cc103853d04f619fc190902d2022409479b9021027a0de41b183f523f639da190c69d09222f4c29e8bb50ce22b542e8824504920c845ef920f10221fd43c6872588a211aa374c1ad13d90c8634e8491176a1a8c33986cb0d2e196c5e584bb174e16ac2708449173211ac1c887d10f1509ee5e98ad503d614f410381e70ba214745ee8bb511ce23a4472813317b609fc92f85530aba01a4110824b048a09245e581cd03b62c4c53e85b304f61cc437490d3027a04a440287fd00a61f8440686e30e4a1f4c3a3880b0ff209042c090bf230a1b5403e8b7717be0044181832106c2413a398ce2f19fa33fc93346e99cfa40e4373c0bb004e0d8213fd24f04fe01cc373925f17b51b9e5ed841f026607ec56a86e71ff21a1c25f900a8dcf2f4c2ae8bb50422031429e824b0492156c34387ff0dce051c0938f308dcf23a447280530dce1ba43f687d90e621d0c3a447ff81ba3a747518363098214141944749850a0b2418f90d30ffa20343a3880b217e46145bb830317bd156e73e903906c60fd4822441f97b604cc0fd864517a62ed456a86691ea6403c12582491d5a493483180dd09223f3c344818f0fe23e6c40082e70ffe1d2485d8b7685030dac20f427f83f635ec6c78067026e2b5c5ea88ed11e209fc81785590ab607ec7fb90250a7a40841b08027005602ec09a8e77019a494213fd255050209fc12592530bee1564896903aa4a742248238ead225a02ec1b5802706c242026c7cd7b03f604cc03980c515ae2f5447688f11b1e40bc2ac855b24a340449288f369b1f04cc47888ed17aa031492a827f0496363c2fb855920763d1c928c13d2259363e0998bb7097e49326bdc1fb1b1e019c6bd924b02ba054c7d48f37032a063c73b92531ed535ee03392551af6495c8c6814f026a3f3c01180bb24a135ee2ab85f715a635ec6bc824b1d42499e05d92658116498e046859ea4af019c2d28f5324ae12440ae8fcf24c62b4c125818f1d5a494c7cd52638c8a19a492e526180a6045437a86e4a4af498413e824b24ad49868498f53159a493424d8195159e06d488d4d8f83f601cc6c7925f897e492a6c7d2551b1e155c569827d14f5363e09986450b4a363c5698bb3049619ac92f924c9b1f04cc32285a50cd2363c13e824b24ae497e248925d8d12496e3f8925990021ffc3545257a49a29d26c7c669211217cc0998d8f0c8a2b3492b849109821a243fb87ef0fc220343e2880b23822b2484c91ad09c22b6a92bcacd1ea6493484981950936446c0db8acea4ab403c2fb9008a4a7022405d52519d5a06447cd524f97ba493c5f08bd70aae40ba927cad904fa2a02926cf5321263ab4234909921020fd41b1524ba05e409c3439010865310041ff832906c1428632081092141115622a8457005d42862cb85950126458a3b9c5cd0a811b162e983dd0d8a42843b943e381c20f8c924c08d0179491e025804f04e1490e32d8694a45716bc0eb823ca3ab19dc2ee852123a948860288486a41f174433686c4a1b33a1c12590028a67196c86c8532a4133dac0bf8ddaa38f3bc40be8f708d3f19dc244862b0d311a7634e86250d3d456e6f58ef903063ed28abc4b52411443e0be81831b753f4e2ee839707fd3e7678981831c0537ce1998df29f033d6c795819b1c99396600d801d02e537ce7818f81030237ca729c5dd084a1822216c5dd085a1822018d21d00611d463a887552455389640687471c1f05a417140558c9a146c2d981d7241d00c647a8041243618bc01880550cba486414a8e0f05ee49144648e2510fd383e42e85b31192089c16e8747101a1ff48ab88de853f443c3df40558c5e23d4018804124360a7c922805510f622bc44e88c30b5619341148e0e80ab18bc14f924511ea00c4020921b0ca201542d98e53111a242c4c482251c1f0bec7074e538c5e23d4018829f00aa21fc31792451ca600fc0eb8fe480ab015443f4e55a38e1ffa02ad24500620154729c8c91c4b0bec47c429f853e23d202ac03100a9383e2ea91d29b2b050c89646e18dc21d1a14fc031053d015632880412436215c430805510d90a7e44c82f70082486c32888c911be21fc02ad0bf0b5648b2018c0310cba0a7c90c40318082486c01888df113221fc42e85ab03ae0894707823d10fe0154031801703ea00fc6ca82491fa5383e39487551012434a6cac03f1fc900c602a8063002e07d47998041243619fc018481b8e6e0ac4163869686d319342d586aa806300fc18188f9002a018402a812d0026017c05d8063002e07d401e80310032010403288df1036226443f885d11c616ac2ea822503ae19b472981e91f3a1774467835f016639647128e5b1c1e0c3c185813906d236548968e549f3b0bdc8ad92429e6714849104e539e66394c18781951f3949163399222a4871c8411e82790c0949063f08724a47f00ec020843107a548f61c890a8a263060468047cfa2621f3a85fc229217d488633a9220a4773b3c6e581811ebd48e62ee84290c1148de2ec8604a46b114426351d38d5644c48e952338fc21dc2918c229052e48be16e922da21e1d1a90cc03d007e4862915c81723091ee6158873b8f721f8439d47238f6e1fd439152298b261822913d1330e9940c677982ad206143ee87d8622a44b137428b50738402351a720c04120e537062ee84290c0536566e0803b007e)) (q (ReplayFast.packedGroup 6 0x134097452b8a3614aa08ac035022914fe28e853e83b300dc0ec433580720cd2051c0330145028601980a08257011409540b5808602d20f6c04703d90cde01c833683df011c0f74117806a045a1a8c04906a10d4e0248352869f01241a745418a3a15023bfc8010efd1ec640087b48dd720343754789901a1efa3bcc80d0f1100463ec80108ec31f643bc47598fb21d823aac7ed0eb11cfe3aa873e8e531d54394470f8eaa1c3a385c7550e151e463d887908f0b1ec43c2476b8f621daa384c7b10e111f363f091a88f971f843ef47b78fea1fca39cc7f50e711e063fa87808eb71fd43db47538ea61d6a3d4c7530f991e6e3a9879a8ef71d4c3bd47638ea61d8a3abc7a90f951cce3d487328e3f1ea438f471b8f521c6a36bc7fb0dad1cd63fd87568dab1fe436a471d8ff21c72311c7eb0c451bb63f486228dd71f8c31145818fae160214ec7350539014e37680528dcb1bac02946e38dca014a36cc6e300a5004636c80108daf1b5c00850cd85f617540b4822921cd42ee2e2851d22d11e7e17e816f05be1884170857f0c3615e435f880f10021e7c265452d8a3614b2297c51b0a5d1b762da86dca14f012c924503b809a480a804c6a324893f4e35192229cdf197490c4e538096470a6c9c4251fa5363e2dd8e529af716ec91f462f8d4218ba6afc6a32321202e35191a68fff17a48d947d38d46468a3e7c04f225d1f1607291188f1f147c8bf478d80a244a23b9c04d23191d2601e911e823700f408d474781064462398c6a3220907d602781f483ef013c0fb41f9809e07e20fec04f03f90d86028836086cb01441b2435f80a20d7a1aec05106b90d8e02883628d9f1a8c36746cd8d461b32368c6a30da11b2e35186ca8da71a8c36941fb809e07ea0efc03f03bd0bb635282ec815300ec054432b8a460caa090c03d0241047601e811c817f012c05f40c38096030a2a7c5210a9d1cb601e90f8826301340984135809a04d2099c04d0265030602580c08177012c05d40bd809602f2053c03b014d02ae01d80aa823f00f408f412d809a04b2091c03d024514d628f85348a73147c29c454d8a4215322a5c5210a951526290854883bb00fc0ee41e5807e07920f0c03f03c1078e01f81e2867f010419f433d80820cf21a1c04106850d060208340868b01041a245378a3e14da29dc51f0a751ae635086b887c7012c1f146e78b6e486a194c04f22f909ee02090a684432f745e98ad50442160c2d0827b06521b9c5ed8553179616fc5c48a7d044a2f6c3228ad517a617441c787cf0d511b9e5da86710ba21f445cc841f81660d34398432984f61b9c20f88f117b616242c18bb506521c962608bc10936424a20fc41f205d1b9e2c3858315aa19cc36685ed85ee29f411285ed06062dda2f6c16f22164292194c4e106521b9c1fc441f80d2107a1a4c6450d5109ee5e98ad517be1d1c405880d0ffa1684357422197a62ed43388ad517ba09ec110827f17be0bfc8c288110fea1e3434e84910e4a04cc5e98bb5044209fc2f683490a7a0d1c56a8bdf05fe461440987e10e5a16442e88773015a0fec5e9869d15aa2f7c17f9185101620343fe84bb0a0a1d223b9cbdf15aa0bfc12c8771844a29f21a4c8e511d20d223a4cd5f063d1ac632886b08e632ed434e8491174e1124235878f0fc21dc42adc39107c108865e98bb50ce22b542e8851d11d223940998bdb0c8a09fc5ef85ed05fe46141ea880b102620343f087ef0f8a088429f86890d161dcc0a58469093607a47a387d31e6d08865e98ad517be0bfc8c288110fea1e34405880d0ffa08842ad81fb1abe400a2adcbdb0e622ed2110cbdb17a62ed4338853d24be092c2ad86870e49076e11081db17a909fe56a8bb517a6179c1b18b9911e20d34034902120fe07ec36490070492413a13dcbd317ba09ec13f8749026623944748bb5069319fc56a8bdf05fe1474338918510261f843e2877303d2174429f83490ffd357e18482ef17ab29f48698b128fff4224823902f1abe3d4a3a4c74917691e9618181748f3b2b545da8bd306c62e64059834d1d3a35bc93280c28e931a8c33984510d9a0bdc1818b7702de131c3ce87a5101a1ec43fe874f21991d1e17f920e84ff09ec5e98bb515aa2f74473813317b609fc32280690ce2174428e8d931b2240bc7a992671d5a092c807854103fa1efc016880d06c21fbc84084690d11150e35184e10d960ca4318926684f72f74473827b0e8e150c7fb8d511a9e07ec88b81fd038e01a47ed802d0b3e1ffc8a7839717960cfc294901e8a8719fc5da88e911ca04cc108854300d203140fd90091ff23cd41bc8bd48a87084433f8bd3176a19c456a85d10a3a23a447281330e9223c43e88bdf05fe483c40987e10f8a150c1a3836f1af607f401280bb07fa0e5c8a98b889af7402479a8d5f81b22f56093912c91e32b545da8bd306c62e6406080b311db0d3474e474995aa2f4c6af8ff91aba1d240fe81c70b3e1f441cb8bdf17120bfc8a9920e8fff2b545da8bd306c62e6406080b3069a39ba36ac6d500211f4e06c82808fa31a7435186730d96138425d474995aa2ed45e9836317320304059834d1cf11d1e13d8bb511ce2f6c13f8731897e2f4c2a98bcb0a3e239c39886872016445c0fe917f1fda00a4331811f16260ab47884731a07a0c8624b8ba684f72f4c5ee88e911ca) (ReplayFast.packedGroup 6 0x2cc1c88ead0d52030440280df23ae1f543e641db9782095c5ed80ad00fe2b5415584e303b62e640598ba7098612743fd8ea2867314d4871821b0f1a01cc06f8ead1cda14f474e42ab978219ec56a86cb210e160c2c885e7173202cc2038eab1712030406d83cd0f1a130c0f541db9782095c5ed864517a619a4056807f0a3a138c5cc81db0cc62c4c5d384c3093a112c91e903d0f421e043f382ab08c1076e12b807f015a138c5cc8ba717822f6c32286a717a619a424e923d0986423c3d09175233213443db88070f5616fc0ed868884af01fc056867b0672095a806d00d15a9411e72881971c5d403627187f51732466405987ab034a13e417b81a7063d0ce603f80ad15aa40345d3864f179616ac35487fd23321fd433d86cf208e197419c8b128feb138c3fa50478cf61a5a806c67b2017196c34b48f1841e44b23f9c21b03c91c3e1c884c4834b1e9c38789ed035a059c0d2469f88ba0e363c087a086730bdc181923116ed0a0633d84df095a1b2c0f5869f0bce0d7c015812c8253040c09640ad95aa2f7c17f8bd3241e204c408880f2266475c3db917102522f6c19c828117ba439c0568bcb0cbe1ae43f68bc109862e9c24e830d20b102b6323855301590a065ed864505010c5624e812685032b545ef82ff071902b65ef866d15aa0bfc2e888e5208e42242a0853f20c61a240f48315029602b47e78ead01ae13cc0598280867304a45ed8ad517be0bfc5e9920f10260ce42d090e717ba19148c3433982522f6c56a8bdf05fe2f4c907880f22e20ce45ee87f31796197c35c90e30a6a1fb488b8bc1174e130c24e924b2126424488f900b04961e341fa8ea28fe7154c3f990629037192424e8688867304a45ed8ad517be0bfc5e9920f101e1b6c32286ac83b72f045ed8bd311d6239c8718535222e076c0398339174e130c24e9105211e447c27c83c506be0fd40d380ee8feb48f45cc42858dca1ccc14247d58a82091481747d1893a2e9a3cec4dd1732121e1c8846fa1522e9a0f5c487090a115c096412980fe2b545ef82ff17a6483c40a86df101e45c433b81eb02521e745ee438da30e16cc53e41eb974e19dc0f5825797ba088632c869683d7168432791868253196435c86990fda12445e081278dd213e2057c3330a5501fe5e98ad50ba204cc3e88bdd00fe44045ed80af0b7a2f2c323855322f902be11087d117ba01fc8808bdb000e2ed40998bd315aa174440d900f208e45f40f486130d0a049c3ec407f84421f445ee800717a62ed40998ad50ba22f7c17f920f1026204440791d70f6e45c403f8bdb21ce1fd4321865f21f244ba03fcad517be0bfc907880f22e220448f08813226609e45da86710266174428e88e511d2196412b87f503d607a42c185890b4216f42e08bcb171229f411290af015a095403f838b071a02bc5cc83fd22ce0d1c2aa869d0252124423747d184421f445ed8645176a04cc5e98ad50ba2147489e917d0aa62f2c40d85a10b7e1f5240dcbd317b6154c5e5800715aa23ac40d900d22aa0d8c5cc88f10166037c74e515597b62ed42708bc10982126c83d83610e4a00b48aa500d97b62ed41a3853d069a3fe45cc868709c2130488f481b800e2f4c40d900d0c4a14f4871872520fd45f65ed8bb517a642647a9917d069a11a45cc909309c213028becbd3176a19c4840853f06c6475c27087f71782150e24d8688824f2ed40998f53024e42242a1846909e21304849516984520b922a1cbc1176a2f4c47588e5069a2e6414085e7018a150a89ec645000e2f4c5da867102662b542e88bdf05fe483c409881104ae44cc8eb87b7225e154c29e8bcb227a0d84392802d22aa16848c35155a1c614dc331914f8436077289ecad517be0bfc8278f45015a0c5474e81951f8144be338853f0d1211a47a95129832a3f3279ac6731d33179c36547d195aa1e7474c8b990bce1f4274ccbd3083f2ed433885d1083d206e5da8ad517a61b2c2f3836317320d340598e990ff7037c060425785fe09e480182571e6a0c540ca8fa48f3b2b545ef82ff17a6483c3b8c80f0db645c48f68ba68ab708943e643fb82ce27b213fc59107f502b613c80ad0ee20952110c8eb04422ed45e98ad50ba2147440d88eb04421fec8808bdb0d422ed45e9827f0ab6154c5e5865f21c614d488b84bf0e4a441488f879d09c2126c5e0511fa01614f483d5105a08a1a1c8484725864a0d822adcbd315aa17443928b990166156a392c8eb04421fec8808bdb176a4264270872484ff23ac13f455b97a62ed41a6851d0f7e1f1c8ef855aa20319643398696903716842e087d5971229f41128451071e1f523fdc8eb04422f4c5da867115aa2f7c17f920f1026204440787b722e2206c5ed90e70fea190c32f8ba70ff62f2a87cc5531795439e5e985d10a3a16842e08b8914fa089485ac38f0f99206e56a8bdf05fe2ed45e9920f101e45c447582210ce2147432c87f50b4217045c48a7d071e42ba406c147225904a6093812910031b5436c47fb8aa61fe624b86888feb2b545ef82ff0d721fb427490610fe70bc4184476785e227b45bb876714f91fb626787eb97121fa68ce8ba68fc7195440d428180920a023f0c2f921691f7e02592668fb3147489e47d7871e440212bc5d504ad029601d80a48a67147c29947bf8ce247023dac5a522a90fbe02883ee825f))) (q (q (ReplayFast.packedGroup 6 0x1f9c1f083d90f7e460c23580b301620de410381bf09321b9438f81eca4e71144248846b174e1e2c8b890a8a4e3057c25f422b84e609d411581f8a4df114424b90a924db11ac8f087a0a4d7055c08f5265a27a1322878c2fd21e21e7a882c0070bce19cc18586cca08b075c3f14f458112030a399c391222a0bc456a8b7701660be40d2c1a5239115767e78fc50d0e3eba003cf45000e04dc0338bd311ca23a4822926517b6426488282130aba05740a98fcd1ea2063c0ca81971f323aac83080890176098c121902d01aa0a0e3728733050502be2d680aea4d32e2432491b50d3f1a7c8ce524b901e45c48ce515397b644be88290989e8b454c0038bd31e8a138426e8bdf176a17348e288131022203c8eb87b722e249945ed877117ba1fb45e5912f0aa6054c19090928ee313845ef8771238940e63b88bdc9e8b454c003806717a62e649328bdb24ce2ed41b1834d20724204343907b02ba054c7e08f45032a063c925526797a61e7626f879d17bd468e17891a2a4cb454c00384b70d39497e5da845117822f6c24d923ea4af0ccc83751b3a38a205436f91b2a2a7454c5da8bc1174e114492ac493247f47ec4f645ed8bce19cc36691150bd947ee0d6816723f517b62f68ad4a40745c436d91eca36b0cb41998bcb0b7a438a8a9cbc117a6001c036806704ae2f6c8278bdf238a203c36d917110221edc3c09153174d0c568e288150dbe0c523b3c76717b9454e334849d0c92112c8ce868923da11745c4855317ba0cb42e08bcb21f3197c871504fa09e47048738ad5018246d45cc504f8cf6138c3988b9917a62b540fd80c1016639b473e8ead0a7a1a1c74e84751d45095e259869c800f2f4c0038257209e360c5ef9153176a46848b385eb238a203c8b8845121f20d1c5d3919d247d454e0038257209e480c6c18bdf17a636346c591c522fe203c8b887ed17ba121c5cc85eb101e431c8a98b89072e16fc2cf822d23471e7c5bb504f97a6413c5ef91a324a749445da47ed8cbe16f43f686b8a25f2f6c5e98bcb0c8e154c8975251a38a203c8b8924f87f648d2926c5c10d71468e5e9904f17be095c3ced1c5101e45c43ce504f84ae001c5e988eb11ce138426f8b9906c604cc5da834d1e8a0c148d1904f063e06840ce81b724973a747c39249811202f2922c50b0d3948fe5c4923188460e5c1fc52238ce61b2a901c257095a1a7287cc67121f220428d1c289050e01ca87cd1e108d6124434e425784ae43e4003825717a6480c79a91a2a4072f4c8d091a3238317a43e951a197322f4c5da8363234146a617e82f116ed360e18287e98bd21b4212bcbc1000e1fa48d48bb523822f6c260849b240604cc2608bb517822f6c24d8f491b02360c274845124462f742de825717120e3c26291990f5613e40cb830520b1095e2f583972336095a911c49b1b02360c2f5917717120e5c2df859f045a2ddc90dc175243305bc7c8520397b62f4c5e58553212547068d491c1000d427e0d6909ea3f7131c8e1d0ef09f1470688a84e8a367124c09351a98fd22f4c8d3c4e323472f7c8e2880f22e22e9c225919187f6131a8c6c45d0f0a1eea3f4c7e909d5447e2d886a88fd32e645e0800717a61b145da8363069a1fa45ed84c1093641ea3f4d115000d1b1633d873084af2f6c5bb816f17822e9c261849d02ea3e420edc229223d001e0038ad517a6076c362825708462e243f4916721ce2f7c17f920f20c20c248a982f117b945fe5ed8bd3179645f62a99098a2ef19148aa5167976a2f6c5d384bf092e42428aac5b1067244f689a86a88fd313845ef82ff241e203c8b887e8a23f1aac476d1cb05c1095e3628007080a2b545e98b990166095c5ef87d51d56137c5da836311d91f5607080c08dd348cc3d146c583b6001c2028ad517a62f0436286e9215e439c3ea50f997822f6c5d384c3093a4242873c5e70fa542be5e08bdb176a130424d90908dd3101456a83eb0dd140f624e84f49dab03ac0dc46e997821ba43ea47eb832213ea374cbc117b6138c0998bb50982126c2288ea31e9213d40cd87ad22e2131a362cbdb15aa2f4c2218b9900d2038405981fb1cfa39b47568eab0d0e14f47518e9d08ea130220fc49d0226075c76a41db800e101456a8bd3083e076c5ef82ff241e095c4078b9922e2108c3f5441f800e2f4c20f86c51e6a2b545ef82ff241e205436f8bc1080a1ba2362c007083e2f042028ad517a61b145ee8659207a4404274503d8cee138c34c8bdf09220bfc86a920ea01b1b7c27a46c5800e107c5e0840515aa2f4c36287d597be0bfc90788150dbe1ba68f489ec8d8b001c1f48ad50ce617b4366441f97822b542218b9901d6038405986e91ca10ce62288281871e131212bc2ff0cda02cc1c886c483b72b545e986730502107c5cc80ad8bce1384365407f845245da003c07f015a19ec56a8bd304ae2f6c3c684e309be2e645e081db01662f740038bcb0aa6422475684070182030c06d8b89004e0e6c2e083410799001e03f80ad0cf61e3426f81db17ba2b542718b9901662f4c47588e70b7a197c3ea800706711f5603f80ad0cf61e3412b84df17822f6c5d3849d20191e3656a86cb0bce2e640598eab0182030c06e802301123f3409682ab9f32063c7a841db84ae2f6c3228bd30cd202b403f8ad50ba214740ed8bcb0b56154c84c84e31732) (ReplayFast.packedGroup 6 0x1a6447485168f1711ac3c586db0d6507ae33a84ad06b61a6416b81eaa49b2e9c8d98bdf247a45d4403879d095a2ed433785ed179648fe2d586b28f3b19d434a412797821e7409351eb900e46863848188a09f0d6c1fc479da0724682093c007016246cc5ef8ba7024e2f6c1fd879c824f02c45d38007024e46cc5ef904f0f3b2f7400380b123661e72827c675089641c4827866f17962ed41ad854c824f2f048d98bdf17322e9c1c885d3089613148ba9199102a1eac35e86650cce2f6c09384910d2947363208327067946ce33c85e10d9540e632c865b174e40e45ee51a197b62e9c24e844b247d40e68278bca816302c481c84e109ba2f7c5da91a1174d469e228866f2347191485c84c50ae615dc8a4d1490d514686228866f20e22f745ea924ea32f195c3f350718c9e480c85c84c5101e41c28c8c2d30d2d0fee333864521720fec8b25039a0722e9a85bc7ad0f561b6c85190b6a0732f0400380b10bc640e4274917f86b619f42a45105a1461314838c5770d79413e329844b0b561aa43fe9199232140e622584e324aa2ed2806c167213d1de61998653089211743be877908df11bc235479d8f3a2f7a5eac7a723b2468a3ced1a3089627b43a781670f1f45d426345ed8cea11442a6879d0d2a0d1c3c592730db647aa2a6c5490a9a160c2f2878f0bda07d23fad13f0d551fb60e281dc8fa3044c23186ab0f0a201a3cec6750d2a1a5c24882d508d60d1c2a4854d0b061f3c2f6c1c10a690d9e192835c8677403440341db82ca076a058cb99000e0e4419d8bb509de19e42f080b10bda190c1c886590cb62e9c5ee8367179502c6003833b09de178433c8bb517320e4405885ed97b62e9c243c66b24de11be1a38548884f191c22884970ecd1066267924c87b3178433c83810a910d2e3d084c48163001c19d84ef0cf202c41aa834a834b19340d243678b5644f48544355896a1a521a5c5e10cf21a5c2a4854b04320d74016911503e90cee0588b9909be2f7c2e9833b17b6199c24386bc867702c426f8bdf17320d2c32c865b17ba0cec5e5434b816212b4003867d0d290cee2d590e0866f063c7a04315860a4792058cb9909d6001c8f280b1178106962d5913c81630bdc1c8830506062b545bb80b30349001e00385ed01622e6421384f1062a2f4c8438355176a2f545ed917f066e2f743fa87ed17be45d440a91c4866f149c338836722ee2e2420c833b0eee41c43aa8335066e0d2c1c9926e86ab02c45cc85ed062a001c5e9846f06aa2f7c81c917e816317b45e983d917b61e745da80b10fa22f723cec31517a611bc88243d987222f4c3ce8bb508a20f645ef917323891fd622880070bda109c18a85e71d321b4431287f5061e145a3fac42709220e041fc8ba7072e49a23cec5ed000e12d433b8ba70d2a190c32c923d17ba45d48d0878d900e1aaa38fc64f223d0d56037867709620d540f545ed97820c54003806f00d627b40dc9196862b2f4c2f68bb50e3e0c54270878c862b1c7c2f68bb5062a2f745e98b990f3a2f6c3e8c34d0b9e19c428e8451037e1efc2a98bcb0fda1e848f08ba7092e11aa3cecbd30e3e17b43e88bb48ee316f432f86b88e3f17b492f871f0bda0c545ee84e90bce19cc36687338616088238fc4e70bdb2f4c3ce8bd3234e0c545ee85ed17b62f04275871f174d17b62758b990e662f0218acbd3062a17b45da87f50ee22e623fac0b117a51f463e884ee8bdb499c18ac3150bda497a3f7c7df07f91e263df86890f121fba18acba70bda2f6c5e0871f17be2f0418a8bd28e3f2f4c334800700e201ac38f82c7209d17b65d391cd17a62f043fa8bb50bda46cc5ef51cd89ce1fd60038bd30cee2e9c32791a10d521ff48cc90a30fea47145ef51a18b4216ac2998bcaa30716fc19d90e2a2cf45d431150f98b7a43e23b3c3330d3d11c604480ba86431b6c3f8400797a611c43b38321000e45fc8b3846f17be40e68e2880f22e21fb481c5167976a46848b3815b02a2057c7e68f512122145c0ca84691d560f9c83f50af820641ee0a8812c8ecf0c840038bc108e22f6c3b38bdf08de2ed4857849b02be4242237d0e70cf611ba238c32117a611c45da91a117ab3cd43c6d25117bd11c619080070f1a11c45ef478d8cee3cd4237d1c117322b543c680b300ce03047554321800e0b1c5e9846f17aa2f6c334879d176a41ec5ef91c51022203c3db917111ca2f2c3f68bdd0c8a0c84346507b97a62f6c3ce8bb509c22e641b1834d24e20c8483d510597be4714243c80f22e2121a5eac46f17a6499c5da87d124a62f7a474c1b721f91f4627083d9173111be0038bc108de2f7c238876797a6471440887b70cda17341638bdb0ece19143e8868c91cb191c2a9868a88e32f4c8e2880f218e11c48d18bdc88e3203c36d847088df2394237925e91cb11bc88284e68f8f480c8e6446f9782001c1638bd308de2f6c3348ba70e3f127432487f50d1a1edc3d0446f800e2f042378bdd09c61ccc5cc446f858e2f4c2378bdb0cd22e9c322849d24061fc4346446f89c62e641c884710ffa4664237447185a62f521ecc671069a114433980b117ba196434a849108d62e9c3c581eda2e248f2058c8e511d202c45d341bf872211443e087c722e2477c3c884cb07c2066c23840b1869a173c1c884510ce2147432790a90f461e8491991d723c2)) (q (ReplayFast.packedGroup 6 0x1afa080c045020238ba458d12b0945151e2c1858b04e515161568531823e387a23dc15308f60e0425f42c18d0e14a44c2427b864a0d02080c0491d3a4d74080806f026504060808ea31d5a04d42a380491d3a00ac07d83611c3e09ec298866306823a4422d8951128e1a1c2948e7d05823982298c547008e39b49898e7d0d0e254445e845b055a3a447308531068109ee0248e9d008e39b42a286250cba09ec32d93551d22398422d8529128d04060248e9d008e39b4756854702a60e0409884bf01f6197413d86930cb6387c7488e7d0202398415685291161151e0238e6d00923a7466a8cd312b2054c23d8381026200ac98c854706c14d7e98c812c92b325640248e9d26bb120475551178dea04524acc0471cda012474e89590a8e334c66a93190269256675180471cda012474e87251d224d7488b8e610a723ab4294894712b2125c4c2535da6ba054434e535d826200a49adc69d26b308640fc535781f6053409841c183820772975c45125d54d56080854aa6a7056408d53218c8e4c8299bc673266d4d4606e8470a69f18042ff859ea69b0c0c6af534b8c160c7434e5349a1fa1a723e3c49d0f8d4d1e2ed93368c1b47c4305c60d0b06182a9a2c5bb0862180a3dfc51d0f7d4d0e35491350e1d43be877903ca6831384368533f8cd6126c92e47eb881a0e442e485a50d5220143fe88072466466436f83dd0fd613223c4c5c90a3a155c3c4533d82a204ca99dc06702590d6e1ad867d090948169089204a673157c34451258a42449299bc3030d994cd640887b70d114cce1d584050c054cc62ec86028fa7176c3e9532f89be46ca3ddd2170f451dae3b587baa65b0b1c2488698a6570e3c1d553298b8e169c20985f8a64f089c16e517b884645ea992c5a50d5d4c8e3d887daa643157c295531f82c6443298ec5a50d514c6e2d286b0880710ec22280e108054c6608381050c814c5e04080db22310f4e2c1859107990f2e1e9858907954c561e383bb0b3d1be608a82c90e8a1be2989c15104320b62891c341067a16fc89153118b1616741e7530f8306045a200c6630a7509fe13f8400a61b01b4260530b81da1112984c06709814c1e1e08444a60b039c22153038b0616441e7530182ba130297fc5f721314bf62a88334a5f7040c81d51598b4a45621e1c36f24210ede1db83c30b3d4be60798116a5ef07140f052f581fa0472979c083014d02d603b80b4a5e3020406d80bca3a3428c87991d0a5df1afc976d0c905b945668ac86a8801f46dc02986ff0ec604ac007834ea5d719ac24d846aa5d3482c29552e7819603247d34e4381ae033472152e5806a00e401b8ed2a5c70ddc6bb4d459ad2351429e8d7e8e371c6c372456f8dca1d5c2b74b65a5c62d9432b8c78a5c719243258b448fa319443e8472586fa1c92970c34107912a9e2d585b3154d4b7e020803b0799444e17c91038452440c88982e0a5bb16cc35752db82b2048a96cc15d097601ac0dc52d7a27e1aba96ac49302264b4e2248460a5a3038c05552cf829e04ca966c0dd01814b2e0418172a593036c0554e4583363912963c11305654b1617682a302694b0e183822d230218d417652c18c9e4342941c5ad25054afe11682eca57b0e3c1d852bb8226118a95cd1990e054ade33386c0a56b196434a52b38cde1b02958c10302614abe112925ea19f205440390cea55b183c35452ab8b260bb2954c22921494a9e0b79298a54b0734196853aa4ff199c93f52998f4e45d48ec881525312d0632b8b40a5430a5c113928a96834a845a0517f8bc645fa951c1d70caa14b2950c65316a54a7e0b79284a53b059c263529b85fe1b0294cc2fd21854a5e17f85d50d854a568c98bf4a527193c35652918cd21f9a947c2f921af08a486b528d85f208a43d391d921ad4a2e0b782e2a513075c158528782ce4a1622584c6a5070ccc29752818722175c1f042e985d219028c4d1890b3d49fe354913f0d811dfe3bf880ea4fb112c0f5527b895a49ca827c423072e178c82743558cb60d5293cc1751f3149de33986ce97ab17a45ea4afd8baa2bf2939c67724e52b9e2ea8ae6a4eb19cc939c65d05a61a62938c65121724592934c7af0d81156e2eb855aa4cf1944356525f8166175c12a52558dd61ff2929c07100da130a928d1e70991459e2be9166a49f0e4405985d707b9493688582dea36b054c09941fb843207ea8d4c06900da06e28d1c15b037201a416c511f80ce1112865c16505bd41c61738174a073053c0964bd5860a1b4a5ccc5bf068123a6327911f226a46723cec29705c51e2e2f5859e8ef30bf4865469f9caa13e21fdd1f5083907ae33391a2824f022c06140b1810a4462003c0b103d6049c00391b317be40e45ed83fb17ba2e9c3bc8b89099e42521fdc007016246cc5ef81eb20720fea0f5c1eb17b602c4093800723662f7c34f8bdd08322e245d387798cce46748ba881523521b0234fc007016246cc5ef81eb07f70fec5ed45ed889641c20f5c5ed03d62f722f6c127000e02c42f685e3174e19d420c8b89089646743d091e10d2a46d42a48491095a0d1c34f8bb50c1e11aa2f6d1b317be2e645d38bd524790d5633a854c83d7001c09380b1249a2e640f58bb5174e46cc5ef866f0bc619d41aa844b0bda2f2c2d5878b17121de4248879c8f1723ac4738423072e0fe41a3878b0922) (ReplayFast.packedGroup 6 0x6046e954678b6a1f32a32c44b0722132a8cfc5c9233d518e2ab85fa9ed33b947b481811bb1518618392bea8bf112ca2ec38f0995516e37587b2a8b3039405554578b0616441e4517b8b8245eaa2ac6530b46157c2258333071e14ac3dd84caa8a7172c2fd54518cea152aa23d0e3288e0cf28b5c02722d5513e9c987c49edf014c3bd841a86fb196c1aa85350a720df419285bf067937867778f6f030237821acc05106b200ba846c497211951360738746a89709bc13685eb24911fbe2c985970b3a1fba0f9c5e503e6152a729c26f1ca609daa24c2a1285a0bb2a23c07103ba14d2a22c5a9047d1f9622587e48f1319243c44d938b7617741cb8d9307f24c5c13d83cc8b030e3c2c087cd23b21e8c3eb5173a2c211448b95443810602a28e0c4df238151065178c25013e2a82a1fc667175150f613c860aa87716ac326852ca873059c8b254378c8e193463b5435980205a45165433844a48aaa18c5ad0a36075c11291790e424302a17c6730d9913360b786c30d8215e42bb8619099944fe869913f252d50b6012802902e549961c79264a857160c31286cca8530e3ca075427844a09f48699425a456508e39488088feb1fd435f5201886e4802a10c6b1239642fa865c29721954c9e14b932696a7157c5a9400386da000a37cc1430df149be335926ea26f0e3c89b53cf8cce4f3a3b3c6530ecd504e2f09412a3ef01348fb40a381a2028a987c141261d239633488e4a83f0e1425f53ff82a64ffaa0ec3eb0fa94ea60ae93a8842b140c10a539f8a1e4e7a990c5a326411efe2e787bea83716dc99840b5818e02d2a0cc21b03bd4b9e06692e69c870364721400581b60012a0bc15525e90406021810084f70df413d5415870a44aa1b3c37d06cd504e33c8548822f051408b54118ce6202aa07c169099150369d98548a81315cc2ba8a9f0b66319417982f1167a2ffc513829702d25022a05d175099150262649407a3ce0b8aa02c4410d7d500e2b8857525dd50061e08608a7ff11f409853fd867a4f141a053fb86ee036436c46ff81ce02aa007c387097d001604092f10bd602ea001c04908d2003c00280030dfe04aa9fcc65b0a6909ae117826b24c54fde07083eb24914fd62f583fca7e74edc08e53f181ca1d1a9f7c0df08e14fb6048808f0b3d269e12589a6a7d703ac22253e98bba0e5c9f3c5bb0b3d4cae2d8932aa3ef053c8fb53e58cf63f4a9f1c25f27c3037c3ef53df8cb210629eec62b0c661a629edc37f06bd4c2635185e90d9618c42cf427580d64c22136c2750b2609b29ecc51d0b8a45e29ebcb9d09c22f129eac8170d852e665cc83cea7a7037492451ef851647ba9e8c0e30e8d1e2633884970f114f3e32291488fb30d342a887d8a5f304e497c53cd890204c29e5d1b70f2e129a9e4c5b70a694f1e1ae939906c101de03b80c701414f162df8534a78700e41b891b6a783012490253bf86fe0f9c1ae53bd87d6038405e53bb8a16057426153b982ba4e329dbc0232231445e0c093b0814f0f14053475fa22e1d7a9dac0e322314ece192837d06794ec603c80a0a1cf19ec27190e6a75f0dac1a747018e8a1c029d6c5b70c094eae2f386d0a7530e1c28784c0a70b03f49c243c380920f0a9d3c015003a01ca9d2c013003601ca9d1c0ff02394e86033806b09854e7e1c380eb08794e7633b867506c14e6e2159156a733178c2a55397857a49aa9cac2bd0e914e4e04280870b3d4e4623c92b0842b0e1c0a984790975070610a81c0a6fb00d49be538f806a05141bb937ca563054c958538d8076038c03950e78bce1b4a193c4e321cd0996193834284bf097c132859e814708ec051538b8a0206e2903c0470dcb1b943a282c8894701bc08f4117822e481c251538988fe041c098538786c60d940358027017d4e160ac811ca1eb01ac87a5383843a14d23acc3f5249100163ac91b7000a0d3a9c0c46919f50b2e0a382caa2c702248b150739a1e13cc6864d3789e63562692c0c919992d5666c81451a492d4e2ab8c6896a3147c2908b5116aa155c5a94207840e41cc69b537f82920504672537da36e1bdc08b537b81b6020405d42d1a36e1a1c3a182d0a6f305642614b61870a0d020a6c14d01f604725aecb6116b9081e10682071a594dde06780d7197135f61e28342857f006c02b80a683c30afc0f04d4d9aee13cc6bf4d3b9a7635341018d469a7708441038d3a90470e044114d759aea13cc6be537599ca13cc67153739b22292628f852114914dc60aa8122a6df061c9b6c7090e9d31be635855118dd35ae07e8120949335ac524936b8aae157c51f4b618aa22d820f0c51f0a4a07829b4d0f30e6d4d9e01180a69a07341468182ad19ad33ce024804519e50a1606a8284a6cb18c431d85210a46122c24483e506bd4d8e6c88d810d0e3572524c51f0a4229242a98a40a6c3148429281f8a6bb0b8c2bf84caa6ab0e342304d219a42116c692530787d64bc2895c51f0a460d023abc7570dc9208e290852308ea0d82410c821104601ca748cd811af213cc694433f877a0e0c19f4d6b8a3e1484527ca43149e15445254d1f82ae048a4c2c985139d28ee51d85511479346e0fc826e99f3039c98341e1843a078266ac6550a520ac24c2cd1f1a360ab466c49599ad635f42348cf885bf1e9c8ec82de92a30e44264494781da110a45ec5c70cce)))) (q (q (q (ReplayFast.packedGroup 6 0x4a8a903c037240d55762a9854919391ee62d792a303ae1ee2aadc5bb0c093e767ce8fc6aab30e1c21e555788624c0c9a255559b1e139aaa9c4310c111f9e3d087a70fce47642be82e285cb0bdc172554980de5522aa8c27928d5553e3308418aa9b14842ec8607a89e181a3a9c75306d1552e2de94bea1831b8486047538aa61d4aaa4c067087d551e2e4840d0bf1551691e8c54aa87089c39354c38e960b8a1efc5e10a96530c0f3834704b20f7c8ef872e8ea70c8440d46fb8ea61bec08a47d389be1f4a8cfc5a7233d550620985a70bf954fe2e385f8aa7b174ca3351898bba4622952d2a5218154ee11385a90f994ce63239338a497492c35f54dda9ba54caa9cc391281d54de24d84f4899b1e7c86484ccaa5710c4a9547bf8aae1efaa39d473099551760b4945caa231774a8855358b724872a99c5d30d7d54c6a94815f0a2546868d0874eaa5f19f42f2854aaa5b01a403382d8aa5716ec8d555298a26003c28a53fb8bf617e49fd8688aa4f10c4305551588621452827c4dd209d4abe13e92ae972719245c982f72a2a0bc41798b7113ce29dc586932702260a5c3a587810e720ad40e681d7177a197c2de853b065a112c2315525844a09f4a355515972654541818b71060a2b3c1148bc505ee19244f388ed8d5a0594476552381664a02a90c229013e09f416e86e12889541e1cb9506aa27059c7cb547d820a04d29d7c55f28f92e4e9d78b9305e22f12a6dc16729b61af2a78d2c102ce53a25c9d5130c92548458689e70226499c401878128ea2ebc873867b17263f4ca788bc0aa430bbc9d754758c9251d2a8fc58326060f441c18442aa3b019c14952558a3649541b4551b82263c4a0adc15b0371545e020803b07a14ece261848a86b319f41ac454da1c64ecc2a654d982d2131a9d7cb7129b20bcca8b8b0d177e19a49d755198aa616bca845517a3ca2f1ca6c82f316e2199c58693af8566279a3aec75d275d0a6e2dc865f0535536632494d916e254545e295171782169435487fd23324a7aa8bc6491abe4f94a8b526f872249baa8bcbaf09ce0be4567828b1b1e45545c15515978a544e93e8bc6aa2310948d854678716519aa87c6672359458691a844122c154362e39160aa1705a49424d93884a364aa36c2270b5251b2391c5a304fa4a8c391922aaa13075c951873b0569541e2ee8425296e09ec1e45369852e089c0eb82e326d20ad2a1ec09f066616bca1e550585fa4c9aa1ec76924820ecca358405287946ae14591aaa6db4db40c55503852e199c977550182fa3c42977c2fb0baa08a497753eda7da05c2154c52d05521a2aa7fc81525350e36230838d098953f687987b2a9f74f841fe513ba2765192a52c5d7071645e287dc391294915ee36686cf0bce139a159c44b0226192414b81690566132c2bf857b21f60b8aa7cc44b29c553de2ea93cea9eb203c36d90d2a9e7174c35e54f18b4a44f2a77c7fd29db466491e46238abe322a159c2970c921e843d391750f021ce48ec846105660b8c341857d0c4511be335849708924784237526f869a49baa75c16f22163242a74d1352509539e17c9420a553085c1494c9185f24aa2616cc2d18a2102464854e5813e376aa06c6ff28b218228e5c67b0c8145b62dc86b88e2b472c86d429b8bb20a6a36ad16d23390a6ea0690e285330a6c14c86d50e2a0762a71c16f2532131a999c5ad06660e3c2ed85b9233a1e8c3b49332a8f70ccca3d506f9e2e423c22d906ea9a31ff485188bca96f1094a5b94d0a9c33f147a4818f1f21537e2e385a50fe95376220870ea9b7110494254d989aa41728cdc5df2335522e28e83912915535e0b38f5ea9ab3f2478b81831c0944f689e923ca227059488954d385d6167aa68c5bb084a51baa67d1e7250953367408f3b032a3ed2a65c425072e0f32a64c3830689531e0b7945e86b30d642a451c3a3864a12877c40d21de48f2a62c7a32479530e2f08548a9830e141a254bf808200fc29d54bd8c920ccc8c69484a97703743ef476788961d9aa3ac44928e952e628e85cf07221f32948c51d25211a063c0864f0a3602bc19987e70d021172a5bd31707f952d69c980a8a8f71ff48cc945f0896200c3c088050ed251ec95e546da8da0b8aa59c06f087d52c608988c2a95f17ac1ff54ad8cea1522a55c14308c152a62488460a94f18b431a869aa94b175c3e654a382d25192a44d0f32332112c0b49488a94305f4230549f809e01442a754638b8a518aa4ec38f075d526e2e285570cd21502a4cd24904e5525e01a803908c51d563bb8755066952562df8536a9271cdc28e86710dd551e628e9478a6cf019c9b340ff81fe04823c2c7850e7917c619986530a360e3c2d392170ed21f3405785f107551dae3b592bca9231e14311548f8a3a173c3e6548d82d2520c8f382e0a917173c8bc47f98c921fe2a44c4cb0afe0b82a43c57f05c552161999320a90705a4a2f535da33243cc9ae54818e16061aa3fc3a71e111fe633587f8a573517c95c818aa8fb4c84991d3230bf11c9ea03945e831308fc0c487090e4d51ee0c08462a8f319c43f354778bc219e42a55475892e1182a39c7a10f4e1f9c8ec857d05c906fe1a681bf0f7d51a61c79468a8e30e8c2fe417b804e05eaa37c397079d05ee015817aa8db187c3e6546b813e16d411f5469a276517a7b1cedf1ec6) (ReplayFast.packedGroup 6 0x1be2629cb932b2247ec52c46818b5e2ae21ecc68107b1265617781748d030cd4ac285ab0c52189c9f48643227a2e7a1dac3b50c0519762c985bb010a1f14a0045678c52189c9f494cb1b1e02143e2407f8722175c03f41a5866a16ac07c95850c8648345c640f98c860cd4637958507b2069407c82e511d20e3c1b487fd2332197207cc5670aa615941538c39132e26546398333089616ac38f9099100a200ca3d92170ed21e04340932b257a501422e80f901a6051493041db85f2076a57fc2252af51ace301860501da10f232ec4c902ce28ca0d2c33507b216ac63785530abe561428d8625034a19745e98c75192648fc40288030ffa47848cc923d15fe3154aae917f068e4bac642465d866a31bc2a9958517b2198c31285d90a9209ec19a83d90b5656143138bad0d661ff48cc923d0cba2e7a0d2c1a52b26314a64bc3912275314eac28c6f066a157c5ef4aff8bc6179462a8aff0722156c55a4901a03e14a47ed46f98c52189cacd46e5a72644620d2c3d9066a31bc2a9958518e60694372923d18a51b9619a8c6f0aa656142af94e9193919762dd84252a9a532a1ecd5850cc22f921a4c32106910b96ac28b8d18de0b945bf8b932b2a0bbc19a862506d21ff48cc923d253e02b45f342e5ab2a0bbc19a83d917d20da40b787fd233243cc26391c92b4a18842bf82e487b3190caca8c6f093a0cd491f88030f02325c40386df0ffa4664402921709e20bbc331865d0cc20a9c27c84f5035a06c40d784d107b200242b2855f0ace504c37283fb07aa139c23a908e8dcb4a7c4804009893a48fc4018781192e201c36f87b7100a485c2d5881b0a5650ec34786190662082c23086e500121be21ecd08b07b20d14261906d02a6057c0ac83311e9640fc789804501e6567493055a78abe172c13e9158ab4b131c26484510722307c8738c1cab47567416455a18bba0fe2acfc24101a208f2acec567041650eaacdc59f01620f32accc66117b944168cc9104a9e748f422094f2ab2f027c70255958cc22e2aac8c49d172556362d7855aab0b0bbcac695912b09564e2ec934495bb174c2ea8adcab1b31bc93e958cab230bf4ac892b718dd564640790c70f3d563e36d8368ab1b0bbc5b68c6f2b0e0cd433383690ffa428cac5c2fd0d81562682d81991d49561e3308baaab0b19845bc55838d1a15942b386e4946b19bc51a52d389264b4aac0c2f905c155ee960943d100953a6a9584310b76198c31486270bba4fa46c782910fde09eca2794ca847315fc11c51cf8d861b042bc91cea93708a487d540588960ccc231456d871e112c2d683330a3655e48ce87670f461e8490b87690f9a1e0405783b107561734231820d06f2034c0a2856ca7f719bc2f652818cda17b2937c5c70d8531be637865d175131be637833506d21ff48cc844b098e05bc943865d05de280a909c5ab227906fe33881be98df198432e8be0989750148ce4aa78a3643ec40283688e2b4b040b28714866b19743318bcd066a198c5d2475da33243cc3f047558c4a1cc2237c3051fa50cd6a4d87550eba46cc19a8b930eba138426f87550bc231bc3318643089611bc6258aa7268511be3218625090e11bc2b99212a3db169435946fb9caa1ab219ac44b093a31bc15386430f8e1bec40187fd0f024664230833502fa4a1237dd29318dd0cd6225920323da4a148ce84c50f5a200c1c984f50f021174230837101ea050437d8334a133517c89a871e8ebb198c5e8429f8f4648cc94041e98ba219a428e844b0b4a155c14f925d0d52456492d804703d212844028803048a475c3e590fb0f9a1e043db853f0bf20e4ca4b875d27f5325e01a803908c923b6a7486b28eab1d54637866311da49f464b48ed8cd217b45e847558cc618943aa8b93015a23b436584df24dd23b647687551726137c31280ad0cc649ba476c6630bb62f2c5e4855721311b9627c84f5028e035c3724755ab021d54abd822918de198c321862517963f4c17b88ed13d1560624e8c6f0cc6190c92e8bc88eab1d543e38c6e8eab1274637864311d2480c3d6903d01ae4a4c3aa925d05de2dd23aac44b10061ff43c0919908ba1c3c8548371083a0e4c3aa557f869a548aabdd57b0cc62b42abdd57b2936198c5e886252afb17a4366526f97922e549378bb0aaf7198ca4d830517a1526e93e8c6ea4bb19a42d2855724b90a7e2d2829f29355016374924e9937501491a4c6f8cc2198c5e74b5396a631ba3abc5570aa2326a299c65b0a6508e611c83b08a67176c33985328adb1d5c2b650d588264352abcd19d0f764a0aabbc577215149a62f383f8a4870fe48eec38106c11fae32887ea8a6716dc9d692430a66180c8ee86968f1b1ebc8b292690d8645d430785710f1955d60ba8f96aae705d4a895571871e45ca89bc5b5013e44daab7c6670d794d5691e811308964d52ab6c6c32406203a12dd56d16d5071e10b81c704b607d2ab6d17f16dd496e32485a524b61fe2ab5c133025a19dc98c55698cb21ae2ab3d0271dce116c80f4fbf9f7e3f1422d8ece8237055408d556585460bb2ab1c027004a511a3b5c0af06661daaab0c02300ce047a3c5c22d0f15522ea4587fca85345d4a1455538b76554aaafd14d0382152a266c2fd0999466e352919aa89308c4a2452838ca64a0aa65c5bb299502be32980aea86f194ca1b52a38b5e)) (q (ReplayFast.packedGroup 6 0x4619a8c6f0aa6157c03f800908ce00443128427035e56642ed9511268a139c36541af8cc20b9461b4009866a31bc03f81e9172606bc91f87fd2332200c1538643247a00220d7cc6f00fe07a45c98223066a198411b81db173a23cc47b81ae83b7076c1938010846f19841778b7883d3076c1118011066a19843e982ef03d208dc5ee41e98022076c26f91b30c4a02b43e9822300fe31bc19a86430b56001c14e822903d22a9c5cb429d98de01fc11181db00221f4c26f82ef2366001c32181e916e9076e0ed862500224d1c14f41db866a0a742d582230c862dbc0ed89e4853f2ed414e822318de0cd432195a714e90a763308bb8853339f479c81951f5d08de2d183270a362de40f68b9c8447088c566801100fe0cd4193828d247e1ff48cc8236851b004433086250e622b6211bd23d159106f619885650a5506a62ed91b080131274225878108ba0cc4230876706d21f1c90187fd02821eb48cc903d250a035ca5080f5022a1bdc3b0841d0abe002203fc1a900fe2e9a0d4c237066a561c177801118de0a9c321862508de202c2d5851b17462db446b88d3159606f40f68ba109c62e3a03fc1a900fe561c63783350abe16ac00886430c4a4cfc14c828d17410a66ac38c6f03520cd42af85ab06d220143e59547171d0a362718bd48353561c19a823705de2ffc1b487fd233243cc54f8227034b05bc9458621098d01feac38c6f046e0cd4321807f15de569c54f407f8c860cd463782ef2b0e08dc03f855f0b5600440d28bf3267e0c9c5fe41a5ab0e0cd41b48643066a31bc1779587046e01fc2af8011054e189440288030ffa1edc8798185034a2b9452e81a90bce089c36982f7214906962e5855f242e50ec8ac8209264200e42d5851b0452569c3e6886907260e5414c928e80ff157c2d5807f034a551a03fc5ab0a362ffc03f8aee846f004431280ad171e00443128731066a561c2d582ef0a362b2c5b681ed82de0e44a4d874d0f4643fc94741af85f205bc1c88201035e1d343d181ec835f06bc05985d707220be4114851b226648cca4d816b24be096492785a30406102c14242238eaa0042100c16f220507b6265862122d106f61b488070dbe200c3db85ab0cd64cfc24d958283532bb42718ae480230044ac28bac834b563c3ed41858cd6150a0b6c0b3053e48f20b5c51b2b1903e60d684f6814708940b29580802303e4ac28c6f066a146c33082a70c8606940088ca3134a26842d180a3093e12840b585c9072248f43d192170f961f3429685fb0bf205b4104820082d71984008958518de028c24b8c890942127c248816b09e20cd40d28ca30b4626844d280f90c8618ac3128c5709ba0d6c2428ca1068e19a42e2853f0f821f0c8eb87b10fba1fdca42852d0bf617e4472820b01b23dba051c16b09e256140088661089626844d281a5194603e46378335054e190c52c8167297a30fc0de8c57030a028c3fb87f926723224334904f1941028e2d1851b242e14ac29683310145061622585770b8a132c65087a1209e1edc3fc8c8881471f2c0b3844b0bf617e410480d908361ddc3ba871924221bbc0b681a902221f3423083950f0e028c3858184837b112c2d189a1134a146c15385c9072248f40f687a30f421a3c90b87cb0f9a1e04295852d0bf617e40b681bd0662082c100c4110e3507b60f687f082d7561400886610519004619a8369034a05ac3fe91992aee53bc008416d841208dc0dd81d8802331bc008861901f2200c3db8781100a1f2c90b9585066a0a9c32181bd11f616ac2fd85f901b250ec104852b066200dc90a92110eee106c24e816d0d1d06f625094ab0d1d05b62d585fb0bf20364a1d8209053a14aa008c01104020cd42d580f90c86201490b852b066250ec01b8c6f10061edc3fc87cb0ffa4854ac286890d16206cac884a12b3a06f40b691590bf20364a76841b04461ddc4b39210853b4f0c3a195a28447106c1118777209e265c9084223883624f48fa41bd98de200c3db80f900221fe43fe9199034a56146428c9d22fe55120b6c1a501f2190c0088c6f10061edc344959104021fe4ac2816b0b922e7c5dd904f17b105aeac28bde80230cd42d580f90c86201490b852b065e50ec01b8c6f10061edc3fe9199034a561415386690d12116492a81bd044615dc2e2899d099605b40b7816b00220a72111c643066a31bc40187b701f2201490b85ab0cd214ac34484a10922088c5c983310ff21ff48cc87cb23ae0694ac2862b0c4a14fc1a383d90bf2321424284dd2a890f66637866901f220148eb854110061edc3218335242e2394ace943b2b0a0a9c90380d922b22f7a100c3350b5603e43218805242e14ac198943b10061edc3e591d7242a0694ac28c6f054e30ec1728c390cd2171485d88e50d1217ec2fc82010942036490342238cd21d4a0d2c3d9044606921ecc22301f2561419a8661187e02bc3d9919928be059c52c422387b216742dd80f9066a198432185670cc610c41118681065a0f2432e83cc84475614330822318ad1a062d592e906d1198e275862789aa42522b3c3d90b3a164c34084250b76198c31486270ace182413d94fa8d0316ec33186612a0e54ac26a428d8896314c6374223ab0a198419a86810b7610c42c986090b3a088ca6284310b7603e4ac283350a361984321921721f614ac580832d051a) (ReplayFast.packedGroup 6 0x2f0c26786f1029a329c01a84a88de332dc0248cbb0c6218ec2458ca908d2258c9e544a58a3e14940ff84a5042608340ef8d2e894b07fc29085251ab608140fc8d46822b12946498d251aca361419f893d022a17d464980cf0066359428f827b278235b22facc931aca060c0bf8ce7190a344a08acc931aca04542fa818302fe33746428d048beb35946c2833f022a129464980cf0066349449e8ca12782355208ac4a51926033c01986310c521a6c6928d651b0a0cfc49e851f0a4604542fa8ce522560d0c13d806f074235a497a83c31a1e1bc40bf89428beb324c06780331aca147c343879b02fe09ec5e1833f0a3e148c895834300de0e8426787b109520124679814d19c112a628f852100a612a43bd87a90842106c2fa87570ad6327ca1b913c8eaf1d5c426c64f22791ec667192f51a191e6e343879b192504562528c93019e00cc31886290d3634946b28d85067e24f40c18ca1022a1a1c3cdc84d2409045608a8d68894b324c6928d651b0a0cfc49e851f1a9a333c9ba84a51ab2045413d8d68822b084c6498183019e00cc6b2804907861bc401986e30dea147c292852322560d0c03883a10142002c08a81df0f6112966498d651b0a0cfc6a68ccf26ea060c6ba84f1019e00cc31886290d36349449e80410c7614842798d570d0e084c03c8d331ace01241e186e300a61bc437a879b094a124c66c912b199a0174038875f26c2122c49c8c80894b16342ca92f9094a33d4233804d0ebe0ff42734d339942359203ccc93030635946c2833f019e41cc03c8ca11acd01e603c80330a3e148c1e186f11a5a0282667cc93019e00cc6928d651b0a0cfc28f852322560d0c13d806f07424bd4839807902fe02843788ccf078635a42798d66999f34cc1098d369287028403b8079199e250c68741e1995e07846594d33842608346ab81e11a6534fe5128a2b069a286269ec6552a1134d6024836d240934c602480471a7d34960a481471ab12d7606b8d2496b735fc9c08d6c96a314845a88b5d134a157c5ad4d2d87420d0a690c5011b152d762908b5d16a134069b18bc299e3180c9b94cef8b464eba66fc8e512b9336628f8523068635cc1d083c500ee32e2664c44908c5331e28f85231af933169b18bdb0eeb36443ba8d789943147c13d4c939926362a64ec0eb192f05740dc4c939aca34a4895806b00de4e2c6c24c8981c606e2642c0fd225601bc08e4c6f8c6218ec62ac04d00a2122a629c38726f130ee2c286290d7130de07383c10155250e02589428653085c1308328935308ec4d4434f87aa0d3a5eac26308e12e9e05d802302592b0e04087c4954f09dc4ce82728fc316342c287e10c0926962a9855117b5265e4cb818f032233124d0c6310c521a5a4cec5210a4a085c0fc499799e2066c664496782ce28124a1c03d0a4a148c04480fd005d24e649c8d66927b24f41bd83791ae124f69718d7e867f147c291833e927335dc29e8d4291cb23946c848fb8a4214949ac48e59a9214f46b748d79a42336215ec2bd1a3d21a66c88d650a5234e2394c7290481206e95194fd264d200607293a522311fde3fb868f830605fc66b468b82d21a3a190c6ab064223921a4c3490d151fe66778cc7032a34023fbd13119b11f862908525051e0a2c0fb47c79a62354c1568cde8f8734b42948d3c8f8309f458047b1855a34d23cecd391a9e08ec66047779a7235741568cea8eeb17dc6a747618a3e1494a0c475f8206458a3aad3a10ea70e1c2214723a962214a38dc2250e451c6625692b48df32d9c52c811318f51bde26f86ce8da7199ca79468f8a3a173c64b468d870e47ca340cff1205a08ec70346619f42372c11d8fa88cbb2e4c5e145f982262b0a2e2cef920aa116c8244567844a154439145659f92423c27990848a87044c0eb8ed88a8340947f5823b1bf9138e2718e048a7f00f401d803f1db2373c0c18fa08a572e4c4a144f789aa136421892de89c73f240c1817f1e2e4bd47cb44a1869a41f224fc64524b91216843907f07ae3aaa237d1c516e911ae2e9956e889f0e041c383f8889b37446ef821903e907460268051091d027649c8937005d0266089807f100e1c240c58099013a061c4018781100a485c32785b10666483494187d108ca08341bd81d1089a113c0a4880088bb15fc120445984be1f7a213c59d0b16545a20ec09f2342436a158c8110e72204c92092170b5e089c14b865503ae4a8c11e82b12b3e0ad4297837504223652208c16712a1102e2ea828c87c3466485843d9872246ec37483e08767064474143ada59e0c7a1cac397295d0e4e14b811306b74db41714177860a05da1a8c44b232d0cd60b4879c866308a492f922721490cbe91682e285cb08a4ac042a1876615cc1d6429f8b62527214ed21725450a368e9828d0c2a4bb2146c6bf0c1e474a11bc5b3044e1d3c40381690d56185417142318b4a5082111c2a104620bb20f4c6512582044c4018739056d076e8f590d2837b186435f41af8b8e452207bc65702260ad203fc5b10d610046004803f007a0b12004c2a70c860cd4637800900fe19ac2248497002216ac1b49255100a200c3fe92170f0247843db9199037a1174230868d0d120cbc07b81430aa648f4224846b250a0d440b3875e802331bc03f8009092e19ac32180110d121fc486391710cc20bbc14687e116f1))) (q (q (ReplayFast.packedGroup 6 0xec02087cf10a2532c47348518f9e11bc2fa869b11aa32cc9fd85ed11d2241c336892523aa248a3e7c69b09e21a9c02f80650f9e134445f843d10a2421245fc7cf0d362354474891690a311bc34d88d50c9e101c90988be8f9f11bc34d88d50c9e0e8445f85ab0ebe44f449b475f8d361a9c4288cb288df1a6c27886a700be00ec02080650bde11bc221875f00be01942f784f108de110c34d88d523da201c36f85a50d4e01042688cd10f9e104c833845b09e9334646a869b0c9e44f448b446f88de17d434d88d523da1ff4851950d238a241c8bf88e91245241e34d88d511d22472237c69b09e21a9c01d804108de1d7e26a83ca88df17ac2fa869b11aa47b43fe90a32a1a20143e585a50b8e10142fe82790ebe1b0c1f382f705fa09cc116846e8ebf17d434d88d523da201c36f87fd2146171c2f786a7235a471436184fb0cca064c2a4875e88df17d4483917f08dd333641481131131210e4218113116532fe4178113114132f61998cbc917f32cc45f897b124a261e32d8ccc917f1a6c3538cb300821b9c01885bb124121462dd80308d371a6c668887505de22fc65f898711aa00f401f854310a132fe6688cb30cb63334495869b10ea0bbc45f88d5007a00ec65f885099a30bc434dc8c911ea217417988d50d3622644148cb18ca632c2667c0092321333601f80410b7e14ea423c8b70226211a663c5c70bf5330e2dc9568997f044c04f8dac997b434c90590bc997716d48de4cb983ce3cca65bc17f02fa36b2659ccb311de17d493e88d4996732cc43988f5196632dc1798858996f219c2fa866705e232d643082b3103d32ce47a869b196a32cc4144cb585e6075c44c4cb385e62264178803d007e32cc2a1890499670bc400a8013007e05e40b48f609963044c4854caf8786237a654c03d007e010465483331fce3c0c0eb8113103d32a601e803b10da20fc652c09f022636aa3e7c03d007601046d5947f1e0509b613987cf04d93286457855f116d327e2e39570992737942948dee990b335485e4c818aae25da1a4c645055a0d22389c71307a12f5628d91fc96bb16842d585a5297e25ea4c9cec91b9206047ac41a5a39215fc0d2496383363cb24a1c16f071e444249ccf551c8a3c9a2fac5f5222a23e248ac16f05bf0b7c263491192aa1c8c42983c31312230c32b890b05e22452485c16926d11ec601e803b007e36ac11d8ed68f370ccc04f8dd48e270e5c22145f58bea23e237ac1471dd917d62fa87130de91d7e4c9898d0eaf16944764713802a004c0b846f58bea235447786f500c201945c991c1097e00f401d88d9092e3e447888e01030220a237ac06100ca13c426188ef1192127490c46f192160f0c488469b91be0f0c47a45f58bea23e232ec5ab0b6621b22fad2c300c617a4183822d002e17d413b91e503f117d600a91be8a7b146c8bc87212455148eac8925c894b1b7443b43c38cbe552a1bfc04f009616742c88276869f037c954433fa5b600249d143298cba289a0abc3e502ad081e318863b09160dfc9b2411582aa06e2053c0cf019204549bb8ca5014e32a4103818f1955081e9fb8cbc814f033c08a80a726ee32fc0648ca5065232c40f08cb70a7a0cfc025875f040d0cfe000851f0a4200fc4bb8529195d081e06781151956045406780a7019232949bb8207032632d2103c263283a32f208ac0c9022a334a0f0c3e702af148429193da822b2b0c053c0d51a9d00066b29415000101e61b591b68017147c2928d3b2832081a000c00103fe045428f852503be002a006c0df17a9002e47d82068003045464980010016055c97a8d0f031e053467b400b800234cc6b4800b192635946c2833f1ae2035c6bf851f0a464dfc672803507861c4c1a183c50de232ea005cd651b0a0cfc64981a71d2100066b28d85067e324c0538c93000204546b28d85067e24f469985f5094a052428f852303c200d437180530dde1bd43b183431aca361419f8d33192613cc6b38d7509e2052402086310c760e841e28cb9030601e4050807700160034666930f00961d7c249848b069e139a0f0cc93000213cc08a8d651b0a0cfc49e8d330bea0524163851f0a464dd46be815706861ec40f08cb907421b8c377869a8003359428f85231a5a35946c2833f1926029c6c28d65067e24f408a84a51a6600042fa8c9302920b1c3ab879b03c2330437180530dde1dec34d893919c24e546854939867e24e40ab92f51a2d24e61ea8ce319ae10841eb85f71986336c3d4c0df24911e6e6638d648eaf36146b2833f127a045469985f51926052428f8523006a484438986f11afa3302378cc93030606ca000c5f5192605241638d65067e010428f852322560d0c02e806f078a4ddc0f086e300a61bbc3bd841b1ace32e434d87b11a1a060c050807700023334234875f19e91a6e0bf93b083c300d401b803303c2329a2fac8fb1a6112a60be869a814f03145ae93770102029a252cd650a3e09ec6498d651b0a0cfc6bb80d71a9a052449e851f0a4635b402484a5197e00cc2fa86e300a61bbc3bd912b068601ac1d080a100ee106c03a8cd107aa02f2252cd65198e361208acd651b0a147c29184a5022a12a46be8cbe8d3703d49be44a99aca361425281150c6218a434d8c931a4a0cfc49e851f0a460d0c13d83a1078a32dc65d8cb91966012434384f301ae) (ReplayFast.packedGroup 6 0xbd2018c899049e00c42dd80410dce06bc00b806303ea3ccc47a887f10ba237c46588e3044a17443af424f85e6093a1d1c52b12dd0d7e3658c8086231954944424f86220d7c32c8673049e0c2c34b424f862219cc32c82f1049e1a840308015002e019493b86cd0b1a1a54152912709750d7e12783c300c200fc03284c306be20fc425883b106a209c40f849d03ae3fb21afc24f00c2019426182f10d4e00f401f835f0de22424482890f113a107c430435f85e200f401d8015002600fc0b4817906be3d847618dbf055a060c7b883191ebd0d7e127806100ca130c45d88ad114e12747c8431184a60bcc4888876849f093c12988f8849f093c1af85b92ad2196433990092822176c27f84fd0c120c4434c435f874a093c9ef825300be006403283a312aa246c4a58673015a17d4498843f12920d7c20485510e3241d41a6893e87470e9412793df04a606bc02f8063094a225c496899b10a621dc149827d074512961d2824f27be19640d78673015a1a542488647094a1d9c44246478ece245a252c24f0ce617d42eb84a48beb02b400c80650bc220a2252c44b049e19cc1d293df0cb21a5438c84910ece249448e87d912450e9612793df0786094c0d7806100be018c032898b111a25144908673015a24d41d2897b0812312a1d2c3c304a6018c030805f00ca262c1278673015a24d44a281af111a1964a0885b90fa645b427f8957266205b41a68976849f32bc0d7806100be00f40318065049e224c41083a5094a2214267954f110e21ec149885702261ec477244a5835e0e9444888870abe168c01e804128aa1dac19981811e090e960d78253112e17d44429333110d093e129824f133e0e942fa89292666253a1d2c24f10962f6c4a78063035e017c01f8041052621cc13e83a31252133c814901d0a523f621d1c03b00821e6a127c8d504a6093c42983a305e617d446184a512590e8e129803d0082266c2af83a30e3e3c1417987228747094c01e82f3099e1c8c78a424f85e60e9499983330b5a0e840d7805f007a00ec00980170082018c0328647064e137c05f843f236607dc36580af1e0a37d47479069200a1ecc42388430746093c9ec46cb8abe154c4c6464780ca0ccc030803d008212fc323855f108e21444af4647866639021d2c3c300c2019442c83a5097e191c65088a11152133c84643a5835e017c01e80130cf60c9c26f80bf0d9620dc49283a5122e157c0598e1c906f16442c1803b0082133c1e8464790b200f4323895f106e24742af8113099e3c52323c06500c212fc42c803b00320104335849710da170420c84cf22f60f44312835d0b22152432382f111920a5c65a88e3199a5462436c03d124a0e942af8f0e90b317d43e9882f11422474178866b056623fa428c4971e0120b62dc85db0c0920a68d984df06ba152238fc253125a0ccc4aa46b383ae430499345f5899e35ea1d2ccbf1235094e42e88a304a61acc414882d0bea1c7c11281d7074920b645b827d10b120a645182530bea1acc38f805f035e018c149803f00822404817471f80be06bc0318293078600f401d803f12f621b4457827d1fb63b9c6ed82ad20220c6441f81831f5114fe13e885c8a7b06047b5440b807e010429c42538bea094c42e88a3081600f401d82f30a7a08ec6d682f11132075c15686f11bc60bec1858df08a7b217417988a3044a00fc17883a5104e227429f82fb061e3f921d2c2f10786228c2ea871f107e20b429e82fb052e47441d286590cca1f8a38fc2f1007600fc6e7803d1db20054009818102f23d8229ec8a3105a540c425425384a617d21d2c29725dd094e45185d510ba089435983c308160bc41d288af0de20bec99382970e9a4bbc89986670cda094c4c18cb912ed0e9645185d510ba089435982f1007600fc02085af10a220a438f81d70a7a373c1d28fe88e3f228c11285d5104e227438f946a90a306bc00b801310ba228c2ea82250d6616e417882350d4221444139139113921462d7803b007e01040eb853d1fb634e41c4934f079920a645182250baa228447f922b0e3f0bec8e887208d670bcc2fac40b11e90ed61da86b288df00fc0209494881706bc43f840b0bea0bbc42e871f0b7e06bc43f846f1132509c46f471f835e20a44438867114e194438f4829835e193c42e887f0e3f11bc98e8805248200fc020822504fa2264915853711bd17d6428882911aa232c42e871f100a490417785f4905320a423788d5119623bca68871e91671914327894e9053214417788cb1132194423785a5007e4c748c387fd11c62354851837d22a2237c30c83330fa220a2451c1af10fd21460d7887f0817232423785a508151f3e089947488170bec205475f8b62146c0eb87cf217a434c40292410ebe1f323e7c75b1006434a3afc3a504811a6e2ec94ac881708a4205446f91aa239c23786a7006216ec02086e7035e21fc46f88cb10ba2bfc41445f5835e21fc1128063002e07d401e803b1052333404f946b0492368a237d27d11dd06be65981af08de1a6c46a85f511b64fec93d88d8835f217434d85b310a206bc2fa866d0cde1a6c3e7846f11aa434c3fe9199247a236446d88cf209e238a0d7c7cf0ebe239c34d85b311aa193c0d785f490a31f3c237869b11aa17d445693fb21c222a4451904f250222ca3e7c69b11aa23a4465446f88de)) (q (ReplayFast.packedGroup 6 0x4b5215fc04b00a20e2413f82bf09d10cf60b282e4857f0084205805d067a0d64217805900ae012c02681b91cb20afc41883a51f020f747c483a71b7510f67a68ea7032a3f22217c05900ae012c02681ad037239647c044019e9a066c75343dd809601340c783db832238aa1bfc18f1e990d66205838907ba012c028891f06b225b42ee83fd085e25a41c7837f11160bfc907880f22e21004264437f8b3a0a2c9234359809601441e88059009a01742e383590bd64fd41bf82f7085e25a433686bf0f6a0f6c4b8442f8cfa527a1acc011003a006c00f888b085e25a42f18358885f0bfc2d385c7071e147490788130f9a0894435440b87120144025839707a20f3c02b801b223110060b3883c87bb25d402c8057009601340dc8e5910aa06b47c043dbaad21ae4312862b27650f462c1858907f90f0e0cc81a11e510ea6312862b09150e96025804d1f7a3a340ca8f42874706640cb8e2c8713016402b81b909d6012c026837d9d5644a47a840afa33a1eec057435f82064cec238434987ee0fc42cf42c580120b1219fc47923690c8606e81b882a30544096813309064c62157c7fb07ee4f82129c01121f9093e1f180c1017a110c21e808b0bbe4f9a123d195098109162d185a5179d031e01980c70db107de1f380bc835f16d40b4822728d102fe18b869c817319143288b428127056419f4065849a092c7fe40639ce639a41248e8080c316a4112827d0479017e11780b901250106232861308bd00fe116826e807b1794a2881c106f900ee2db93f8803341446f583a72091005e92786e928c9004e2dd85d9085e180a008c25311f2005c01e801311de006414a80110616479447182c7078619342d5832080330f0c00b864d0b5606bc00c887f04520be491740198032232200bc013007e010400b840111bd005e42e803b002e00f60098e6f0c6a333a00bc8a3035e005c03181f5007a1f6c02f88df0b6e239a02fc0130012094c030805f00c601942f785cb04fa17ec205898b130651dc1af403d87861b6c45986aa80770f0c009803f00821684200865c80330bbc0094015a48220143574013848a0e8c44c824f035e00f401f8389048e479401d801500262254442888f0b4a006444986691e360d247f9403b807e010429c942b0a6d004e00b8063035e0e8c12391e503ee004c8318251201d00561d1824723ca0e24122801506be02fc00c89910aa2260a00cc2470746006400a803a817f248c2a889208027091c009805f035e006405f8e85002e018c0d783a3048e47940fb801300be006405f8899007a00fc7358e5f1c3a09241568e75062e39ea123c3a306060e9201dc05f007601040329277285e160c2c883d307a213fc2214245848a0064467424580be019400a8019074210fc0d7803b007e018c122889108120a4c2a08856848b09142da822507520e2c1d18899002a093c12384091332434c402948f23662632123c05f002a06bc031829300ca00641d0843f002602fc44c803b055e091c11d83db1b350abe2da822500be00540d780630526175c1c5806500320e8421f8899049e00f401f8ee31fae352c15790ab28ce1f6c40285fd0d5626621d4c3dd01660ea2122c015049e21bc122887487bb0e8c44c8015049e1024203899912d6194426f915512bd0f6e0d7803d0076005c01f8da71b9a375c156824b08990ea602f8015035e018c14985d70716019400c83a1087e004c05f8899049e00f401d803f00823a2c6cd8e5d1c2e39c41ee83a904760abc3b7925910e9091e00a805f00ca00641d0843f002606bc05f803f01663972122c5a71132194435484090b4e175c1c5805f00ca005400c83a1087e0e8c00981af017e005c03188050ffa48cc3e585fd048e0f6c6658347294a504c12281f71ccd091e20485a7035e005c0318247049652940fa8d40884f16741e6441f84fa50ca1d1c253113200544cd801912760e8c40289550f96093c4d185a500c2017c01e803f00c60194213846f133e107c49689871316214c391844b0fa214a476c441f84a606bc20f889688df094c0d788970abe2624237892d083f107c8cf4427849e094c4d18651035e225c2e5842722b10e8e12980151336093c4d1931b1131006612980150032266c44c8427074625cc43b824f04a6268c2d281af112e172c8699427100a26243e585fd082611bc496442784a606bc44b841f84fa21da1d1c24f04a600644d181af112e2264030805f007601040318065074624b42118397079a21dc2df822521a650944c543a3802a006412981af00be00ec031829310ee5394429401991460e2429f801511ce0f0c44c80191146169417b94210606232200cc5e7268200fc02080190c4a19cc00a86790a72439c1e18b5d0746226432880150d521ff48cc841f17b6257c4bd86cb267d107e44c8651002a107c8ac835f11dd107e0d785770b9646e444440198bce004c0d7805f0176439c1e188d900c606bc00b81f5113219442288019071300544734019803201942d2931d100a1ff43e59199098a0e242bb85fd080a4f1c1fe43c3849e23d2018d32703ae43cc3f140158062094c47c8899074a4d1c31a86250606093c00a8013007e01040b982ed0b16167429d84f7084e0f0c43a886711d2218a1e1c24f078624ac41794f112350f0e12785b51952253c4a988350c96059c93243a5849e) (ReplayFast.packedGroup 6 0x14d61788a6d0b724874562822516da071c5ba85cd0a3a330c29a84d316d237042da90b5298a2daa29ac2f305e22c0c32b89dd0cb24f7ca888b7116d64d5424884930d2a19dc5b742b585ee40241788b7b05ee402417985b90cb22a0c58c89f3175a089c08982970cae32c45e88535039a0ad441bce250e6d20d60b48351298520ce17d8a5a8f73431c8b88169281e131c2bf87b88fcb0a5c3f248318cae4d52417c66f06951e3617e816f0f1920a6248849e904f0d443d04723836a1c8c25a850f0c191c8e0db8723086e4d2a1acc44b06b219bc882877c89f713ec72a86ae904b15449514821ab22470a40fc167035a478c26441f583ea086434b481d86664634941480982261fbe04f92b88fc7394c04482768fb301bc88f47598b9a171c57e473d8576077237bc03301a246da361c0dd0eb11b062d387cb28e21f322ecc169052e503c87594868ae3147c32d8640876b1e3c00941f3845a0c04139409d8cea402a009c81524de433c00388150d8607cc1da8013102a174c360866f013907ce00981f2876b004c40a92b70ae1004e2dc80130d72002432187711986205495b873d0e9e0bc42ec825b18062a3c5948c130226075c36e82b517de54d430d951115ba1afa12dc1690fb1004e12d86f70026205493783b50fc60bc460047e3902a49bc12d86f7076a1f640b489ec8fb320543a790c2876b20548c2874f05e60bc40e38b75076a430a0e3c5b9038d1bde40a92b724de2f6c12d85b9243a004c40a92b715e61754a1f86be84b7205495b825b0ae3201c36086c30c1e15c43548be084b72054937880704b61bdc8c986c10d86183c2b886a9013a2f7237bc8152565096e40a86c3102a201c2b881f3255a1b020f9c815230a2f5a04ecbb923aa2e72009c01307aa20548c2874f239e1b04337809d04b5004e4039293102a49bc3a786f70026473c94a4013a30a49bc5e9801303e51bde4039293102a46143a791cf23261b04361866f0baa1bdc12d8b970d6e4adc00981c715d1096e12d8b748def13c426a45d9937227649938a02876b2dd40b489d5264e26da0f9d19315ce1b0a04ec4f12315004e27884d30d4a0ed404e85bb002502761da926f09e2179433a949f0a4208b435291930d8219bc26a86b50d6e167c269839b0dee0e64892864103e6027422b8c4c876b49bc95b8bdb256e13c42f28521045a1a948c986c10cca19bca4f8be10d6a1764269839b0dee0e649f4864103e600bc22b8c4e838f19d491b83170441004e2f2869b1e66004c91b9511076a071c84e47d18efa1cdc32b811308164cb423047bd8b72180a2ecc6a10bb216e42cf47bb8b7218223dac09f0ed2490495282a08f630ce40b494068f0f2d1c14b8aab044e28dc62e873f82d21c16a6782e2897b16d49208769013e43da1adc27d28a50cae1cc832a806f00cc01b8039006a3b5c6d083c51da506361819008802b0ec41ad801505de23cc0c685b310b5063625e818d1156194435888030f62250225ec81d104a434c32888030f6220ca0c6c18d0e16202435886ab0c9e22920c6c033006a06b40c6401591c20d6c479801510b5118e2d292d72a19005600a8579044e08944419115122619b425e40158b6600cc01b801486b70bcc178835b114a2094382889a86b700cc01a846310662194481822702d20a5c1ad4463807200dc01a844b0cae118c3c3873f056a0a5c46347b1806e00d43d84705806600d40b487b50e0a062a3d9c5b525791ca6072829287630ec439488f28f37196c90f47858cee1a523b2c65b2a4e460c37884b70f351ca6469864f0f661df43c091991006441c85443b1806600dc01c87650762260417988b905e221c485e890d0b5e1ef411387288763197c17984191172249c1d8894c8ecb1e143b282f3006600d441288a505e24ae40b4889a8ecb0ec4019803910ca20cc2da92bd05e21d94481919921e6089c3eb43b1871e00cc01c86570f661e0c3be876923320ec42da881d05e2520c42f4785a7be00dc01a82f305e2227c48c88fd052e112c32b94970f0a0ad23dcc62105c51c16382844b0f02525a3dac6150c2600cc01a816903164d7438147b38896525a3d8c7810e72525c31082b48a5f16ac1b4920b0a5d0a7e8af829e8f370b5c34e452f806e00e4326852e802b0054120468d81fa05c2008c0110d1914ce00885328c1b0044306478b802246223b7c01124011dae00891f68ebf00449cd472380224d2222ac01108a91c7e00890a08e3300448ab46f7802245ba378c01123e11ba60089120805f00440174073802201ca365c6a502e91ace2ea8540874f376481183a7203910be35191ca8487090c3ea842e8cfb00441c391da8cbb411c0d081991e6101e60248078848f057412346478caa242a2fac2270d650cc617c833084030be410045d18c8a569a11cc575047115f65c98ba28a8319bc64d453f8b5e34f2237c5dd08dd117e2cd845e8a731a943c54537829e06e2295c653280906fe2e781be8817195c20541f781c207da02fc39f00bd0d3e130834e89ef19ec37b43df8cf20f7a252c5912a3d11be1cb94b688cb16eca83445f8b161fba226d12b224510fe32a87b8885f0bfc884440b852e4b1a09fc657258d000e09f800287bb03f48df407981ae01e21d2d59123f50e267e6906103323aaa14ec29d10250d2e2bf857d08960d441a543598cae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25e43d809710ba2dfa04bc87d099a025a0c4c0dd01be0c7a087c2fb159504360e582350147008c152409790ba025c1938bac812f21f49ef885d002a025c54f8c4118c6319c88a833115dd025e43e829710ba00540519115012e2bc442c8c4481472a94624822702d2501ca9c409785e205d443e93df10ba05a404b9115154a312427585c92a720e44688953b0f45025e43e87b90e1a05a414b885d08ce21fc54d892f12662b9411385a904fa0be40d680a310be062416f81a30e9a0434087809708a6490403081cf0dae1bf4095487f82d21724a9c83910f461e9c8ec946d05c608a452e487d90ba20ea43dc85d10e70bcc584486783ae55e242ec87305e60bc4581885d10ce21d408982f116d2027c43bc167257121d617889dc90e7219c42e865910e60a5c33b87d113be089c393c16f0e4d21ce179801513922c145898871813e16a4113838f290605a4437c7a30f4e1da492091d9075e51ac2f9946c90db19643e8486785e24f7c4338b7127be219c17986590cee21b43e88b0c90db219c9ef89e690cf219c17889dd10ba089c4368705852e05bc382486d90ce0bcc4e4433184fa0cc2433c2f110ce0c640ba81ad29ad21ae78c817d1f99219e32c86770d32124422591fa90cb44541938b1d01462af2431c1ad250e059ca4087a690c30bc45bd485f835a05949b78e0e90bb0bc4536865910aa26ac33b87d1852e112c0b4935d0fa1216e8cc950a90b306b488948578f72203c8e2485585e62992428c675044120fe2249491199106f61c785d5044a42d43d18813037a131212dc1692816096a41ec451226d07160e281e280630a5c0184833817e2c123c7c5c7000d1d46329865716b1101e2098407143d1cee51e8a0b0812286a1c5c29707150c46188873b21791cbe0fc82768b9b01ac03882928b033aac0d08f508adf059c4d645559ed63e2c2fb8f9a856321f456d8abb15a22b5456682b12a1915361788c168a6b0bfc55d452990662a0a272cbc716e20bec567438b94de089c00a8b8913be171c3dc8169101e0b8c35e874f0c321e3a142c16922c1071e0e081e5050e09ba05fc0bf101e071c8639327219626ba0b5c6750cb216f42a640bf838e29bc993874f22ea05ac14280be856b154440d4285971a0c9c5c0828382de48d2108c6752abd02fe5c18b7d14de00540e380bf264e1d3c8ba8211002a54e45084211a64e1d3c8ba82112a72285a108d327081a17243a79175222a0844a9c89c08497139c8d942118b524c9c3a687cb2281071e1788b68835f4abc39791df249d05ae00a80bfa4de2e2200accc30b0200540d78535056a0bcc2dc81c7017e05ac532821113620e3c865816924a108464d5811329121df4295416b844e07540b587a31612520c4e4416ba48205ac1088b37139e554491c4211a87a37044e640bf802a02fc0d78535056a0bcc5378b0503ab0a5c40d93270e9a1d2c34e92170e720b1c642416b8b5e146c1c5953d291e05ac5af9115158100562dc8cc3017e07540d7852705e60a3c0f281c728b20c3418d82b5002a530496d8fe510ae0a0c14284e5192507560e385b905e6330c15a81af017e0054428921d0b9a0bc4305939f06120c7a00ac52729824b6c33f80150bde0b5418c830b062e079490e860b03f61bfc2848855018a03842b7821105060a140ea824b0a52404c6f281831351092e6f790190476092a142cfb90a523ec2141cefd0a523bca0eac1d703aa011c0a0824b0a52404c6f28285030615544db424b9bde40647428183134d08460238fe31f3e3b447ea8fdf1cae0dd4108814104960a0a2e6c5b91b8202fc2698cc28b0302fc26944e58306272205fd511017d12f6015802d054905e69d293a702f105ee9c6801b276902fe9ef81af056a0bc417985b9243a214405f84bd04421a7433b84e502f615ce038806d097505ee29381e5061205ea25ec52705aa0c2c0f284eb02f7412c82f85291fc102fe4288cc327be06bc29382b505e20ef4305831706360c3405f822116c219dc015817b09ca4ffc7db8f3d031e3dea0d7c5cd0a6a0ad42c08cc3035e43743a7917521f20cb401d81cd0e9a12f49208169044e1d44a51844b099615cc11e82790c164eb41de85dd16f91d462e68535056a16040d790dd0e9e45d487c832d007607343a684bd16fe5444a9c8b8e8b9b14d42e682290b02214415a81c702d20b848ec88171506461453d45cd8b72487452d4581935614d415a82f30b024c9c4e44581838e21444f991d9102e0ad48c289ea835f27a453c8535056a05a486e874f22ea06bc804830d250a13241c783911846363c62141af94f214d415a90dd0e9e45d40d78169250a31b20d7c1c7056a14d453c81af145231a43a890dc876b089c2da8580835f29e429a82b505e6071c0d78a3f13a614743368297264e0d443a541af8a6a29e411382b505e6071c32c81af089605a41da8c8b107e2d220d7c227083206bca468c30835f147433685cd107a06bc598483d844e20f229ac2f110a214d45bd485790ae14a481848579dfa0ab481a48558c1618142ee95588adf3f447d190011ff63b74731820d0a520dd40a080430add214e1c784c508a22a246038b2113f650c45704851905a212e1869008908f13141c784c702ce27d2421c26707c6167a41dc2f116d90ad615a82fd107520fe28e866d107b0a5c41a483b856a) (ReplayFast.packedGroup 6 0x5ae1138297027f05a417191e72469043e75d8f55030636d2051c659014500b6178802d16d9028e108835521c6178c1b3402d857a0c5c185809705e60bc400a802d222a50bc8f281fb0bce2c0c4ee8b7716de044c56280a304fa29b2051cb751dbe3b6c1288e1116d64e1c1a68ee0805b025c17982f1002a028c0168b2b1642327c593402d90c2025c1788b6f10ea028c15e82c705e200b42fa80bf813e044c43b40a385e2277417882f316062dec04b82f116de0af416382f1005a2da49ef83590b9100b633784490226195c09f873719d21baa009c2c705e60bc432c86b90ee2170400989df13c627744d589e913920ccc14b83108027196435c82d505e61dc40f285c1057a004c5bf8a6f170a2c1408981d71dad004e3b886590d721704009826505e200b45b6925716e500b63b886590d72170400982650616160ca17802d175a495c5e8402d805a1dc432c86b90b82004c1328633088e0c2c15e831705e60bec051925714f22c3c5688ca52592151a051c09705e619645d28a7317422c2428d866f0caa0a5c018c6eb208900667da8ef902fa3de2009c30b0cb21ae42c182f30ee217042c282bd06320b5c04b82f10d42004ca6086910c82028c054803109760e041c38549021e456c00c83308063196435c85c105e20bcc350858500261a4432080a3015212f416a877103ca0af4a6092e50616160ca17858b06320c5c16b8097002a12d40b580bf04de043c8ad89bf03462da450689cb006226ba0d1c641014602a414a94c10cfe07d4152801f0e32075400881a283ab02a40ea41f5896a190405180a9052a530433f801d274e068c00881d5874e26ac112827d145a2d0452988490ada29020d1c0ef080a140c3af81a3140a090c4fb41a3a1ae27843a69233249d043e32c86b90b820bc417986a10b0a004c3488641014602a408781a281470094051416b8b06152c2a481c90dd20d740fa80b70a8d043e35086590d72161400986910c820c2c2c185c10b161dc418b82d505e60bc400a80bf04de043c178830b0cb21ae42c1942f2b2e14a453640bf839207e2016c30b20b9004e32c86b90b821dc417982f1002a1a5433a8013005a02fc087cb69058e29bc5c38b89160a05ac5c240bf817e196434a867506161ae42c1942f0b820af418b82d505e2068c8378bad14e6027c5b6810f04564b2470241bd8666329453c41a38ee20b1c17982f1002a27744f689eb135627a44e4816b8aa20a5c21f40bf8cb21a5433a830b0d7217043b882bd06320c5c17982f1002a02fc2e2816b22b6273c4d889f903aa28a20b5d2c90dfe151c28c816b17fd02fe32c86b90b821dc415e831906160bcc1788015017e146437f915b139628444fa8a0f141a0ad44d740bf85e602fc597402d8616417432c86b90b8200b45bf86590d2a19d400982bd20dd00b616a86590d2a19d435c8583062e0c2c01685c104564b2400982bd20de29ccacb89e2805b19d400982d505e61dc40f286590d72170415e8319062e0b5c04b802d288602a405586ff004e008c03580c51f9241bc8478131273a0822016c0130616196435c8583285e0af40d1906f0059068e18c82d709c500b61788bad021e27e2009c6590d72162c2c1831706160b543b885c1068600b40fc826f06320d141c1851900d602aca1782bd05e60bc400a801309ca2ef411a915b135628ec20e401386321dc432c86b90b820d0c178830b0b16160c18b82d5005a07e4137834507061464a178013037a2dec15881a2837b025c17980150cfe06f42944125824a3e040c781951c750ce614b8b1883470bcc0d18b0485630bcc1788097002a2dd419c86fd05610ce617880150a9a30542a8870285631d6435e880f22e2214a0dec2b105f62f645e88b190ace2f7a009c09705e60bc41c581bd00262a4453189bd1556114c11487b080270e3c0099175067213244d98169151106f61c580970e0e16d41c7801322ea131419c861d037a2b32383c38b012e0bcc17880150e0e15346058a05082620f2383c453044e0b743a7917528520ce451b441d93921074993881b0e9a28e45208a470f964ca2158c88105611c0e17982f1002a2cac5488c1515c61c6c2a646fd8cda19bc5d946d782d2501ca2e45f5852e29b22e4c29716e1114e30d829713922aec8668b18883b26fc50089ad0e3627fa158c2b10a510e2e179883286630bcc05f89ca85bf06040bf8ec6846b0bcc1788b2f185e0e2c5f5420989e605248128f471f163fac83b8f0b041201141b684a8839f3e6483081931f99072e0b7816713f905ae5138a9f167a318c57782972a41025e42e82f116da0b7c11381cb012e027c2da885d05e60bc40b2816b046a427c17e87070e061da487990ed05c60a5c4328b4482d7072c04b82df039e2174179801502d60cc427b8bac86632cf46318c67052e445457782f92a4105ae0e5816505be025c04f83a110ba0bcc17e90df23b2205c1988b3d0bea317c0b5918518c10cc60e78097074219dc17886590d4212b434c82d7063205d46da8f551a0e4b24ab58e35032a3c7a16fc85d14e508d60b281ad0839073e33b87328397025c1d0885d0cee0bcc17880150cb2273c4d889f9145a16d414b8227039628cc17e85c7264e00c43a68a2902d628ac28e90b48397445419389c514320be486b9227255d025e42e809713c5068e178838b16d1)) (q (ReplayFast.packedGroup 6 0x15268878ebf02fe36aa16cc15f05b114fe038930c8a7b1fdc656868f194e05f4655453b9b62060c75844038bce100c93445298326065c791406580ca018a272c82301450e062f78380880f17bc39d8407081a281a1c0d36b149d0d8e1c0836289c706b41ae408d811a030a0e1c1c303c512f668181930f8d12a60a084a8883b012402380431cc9031e0ee92f7018d035606a84bc82570124095434386863aa206ac0d5083912f620e80d901a2371a1b0c2ad14c909fe13f838106c10e761cb83fc850b15842b485591929082e25e820b04263fba132c28504c907260e4802e86c3179c1ff827f073a0d821b3c0d506cd099649c82651c62068478e40cb86ce036406544c5811207da063c5250c8102d606386f3016912f67ee820d2081085e027821700e5124e7d48e77032a3cda229cfa9031e3cda224c65d1d0e3eec0ca8f4085a3084c1684447817e1bd21aec35d178510fe6db8de7033e366a142c265050a06640cb8e2086df10fc844836f20ed10fe1bc836b2101107620e80cf01ae375a20ecdc301a63e9a1d3cf5f1ca2066c798438b9d4206547a34367a5ce390c738435d8aae188a1acc71308890d567c58fc3031e3d1a138c22f24c609c2065c0cb1c910d2e2af8551156104ae0218e2881e703cc09543459ea606547564343832a3d3a19cc1951d650b461bd82d0866311a44ae43118d4613a2164c5850b2a0f3215ac5eb0611080e7fc820320210ac607e93ec854b1c041644295813e4af2142cf1f1eaa065471a426584ca067c0c9819d1c45099649c8191031e389a020c2650082063c71642659eba010472742439b2e38440c08e32846b367c1eb8df88457082c1078fda844314f46ed4211802627ba104c5b3044a0e442eb82090f9a1e8c402870f0c264342104c61d0c224d0a0fac66f13c90796228926d2375075627093aa834712b4912416b8cae4aea09fc0fd259500460258010821b070c0ee40bf828a05240a58ec4814716542c683fc811f02240478272812f057425d40418322258a016c06d2a390056086859e8027004c8808097002a05ac224802d05e2211c3d0801502d6025c224802d0082028c089865700260bc432c878108c2124434c867516ea51e42fa80bf16d1005601682f116f64f7c04b802d008205ac05181130cae005417881d516e1025e016809705e22dba018c409226d00b632c8097002a05ac02080a3006210640d18227052e1f44438813f0cca19d40168c2a83471964018841900820a5c0b580a30cae025c0d18a9508961f44a4186d70cca459a0d1c1a3008205ac051866f052e0d2c09f41a38cb200c420c8041052e05ac05181130cae004c04b81a315562a640f28a790a360ccc41f866504410796224865908322a6404e8ab328f21e84a4141a38cb200c420c8041052e028c0b580150026089c0d181e503ea02744388c390a3a19c441a41f58cb210644388c3483cb112432b86dd03ca214461c41a3812e0bcc3c34031812e0bcc01887870062028c020816b002607d40d18851191e19c411382970059068e0b580410146044c32b81a283eb05ac01880410146044c32b8aaf03474b4c42d877c806301040b580a30226195c00a81a303aa00c453b41d5aa1a1dfc9694031834619bc0b584490082195c009865903aa19d404e80311779075632c801502d6010405181a3177e19bc22482970226195c28e81e50dd61cdc5de80f70b7a073429d832d107d068e0d18013013a028c04b88571765068e04b8a7500820a5c0b580a3022600540098097034614fc2a882210cea2eca0d1c0971761028e04b89e50146075402082f1002a05ac4ee82970cae112410481f50cea068a104c66f14f254345ea881083eb028c337816b08920754178804113ba195c32c803113d1028e0ea82f1012e004c00a816b0082277432b89bd146e291c22480a303cb146c14b867128b620920eac9f3012e2794009809d00820bc400a816b13ba0a5c32b84490347068ca3c89ea83472044a8640a390a22932018c2970061010632c804108320bcc58282f3012e2c2c0b582f105e6005464f81a28083005417882f3012e05ac0d189c90082028c5908b2309264354a8640418b8e19640518a6716422c6c59185a908921704249950d1026204440a917322c249043c086df0afe13e40be817f294201041208653065a073429d8b24834729ac59589db044e0ce439f416b90e629cc41d8bad0026088433289e3044e0a5c0b482e30e9e45d42ec401585e60054589801514fa00540d1816b052e025c113813f1769068e00a89ec82d70bc400a8b76805b147441a4013812e0bcc00a802d002627b453e8bb502d62c4a009c02d06160b1c04b81a30026075432b829703ca47944d58a7514f6102c224949283cb0a5c54189ab14ea20bc09f41d590aa004e0d1802d06160bcc2d4822700260754a1791e50bce0794588868b160d0796339886c83ab004c016822703460b1c04b82f303aa102c14b883683ab2c64051cb0b0b8e0a12009c02d0346004c35b809705e6075432c89f313ca2724224866f0cae0a5c0f28675014627a4018c51b006107964e482970cae27cc4f28449044e27aca3c874b05fa0b720eac02d0b52068c185809705e64454a1791e50bce27844f289c913d626fc2248657052e1474338949b0dd9068e016809705e629cc4f18ba11612) (ReplayFast.packedGroup 6 0x4e62c6856081e704e4079457d82aa3222297c21d0e790266297809887bf175c1ef45238c92148a1f3cd8507ce121623c9094847736fc11d8f6087cf121433b84b31daa15f41f583e7091e115c2c3457d89663b5433b81250afa05d4349859585ce0c7a2bec12502ea0ba417384730af9161e8df80cc8a5b0bfc17e8ac4890b17bc24283c70cee15cc2c3852d0d9d161e23c843c8a5b0c0c296457dab123f1a2b9c4eb21290ba617481748a5b05d4296456baa5a1d1a2b4c04900863a5a2b3c013098515660ac93f289273c1c2498f848a5b3e5c7e481911d4d124e0c08df6890b0e1c215c0eb08850d161c08344880715f45e143ff8ace26fa1e3c0e10ea50ec62ca858d07fd0ba635282e8864b51bc981858706490e7e84392ff20590e2e31c863d01250dbe3b88385073253021b1c3790ad50d5e991852c8687160c2c5826e86273e4c789817d1f8d0aae7018f9302fe3f1a14cc1411ddd09fe01a8d94839301449cc8357039109762d185a914f1085670c8d9d030238ea095c2ab1f9903361558fc8812f3f24702817f1f2d003e04b800f0bde1c0c3ac400f8e0603340ac800f0e664e149ab83548107020c34640cda36a0a64066812b0bde025c10a827f078e0eec12e80e500e20a4a14cc21528b209fa066c0cd012e04ac1898299012e085413f80cd0e3e4fc409243138256085413f80cd012e17bc18980e5012e1c7c979804086270c4c37f851486273a6431891b30d16360c201425d8fd20974984427f819a08542f7812b062609fc04b86a307164bc4002937b1d324eac1338631262a4b22189c09721290a6614c842309710a6628a84b884ff0f04389412b812e3cd410a92f124ee1cec066c31b092604ac0ae821501c606e404b85ef1e6a09fc91185910a1649dc33983130b060f248d9867f07620e841b18d8326f60332095d2d10429033609584b509e219d434b836f0dea421c32d80cd068207fc2b9427f870e143c98240cd890a3dbc06680d91ced08568da827f0e06025c8d98d830972154410a80c10176179c36e9230842b085438184b90a16025c39f4215812e09fc6c18703097208542ac91b30a2a108c1b1812b2a5204dca9884f129aa10ac1a182991f9a0e7c1098701240908560ae93a90429156628a84230fa910ae01a80331b5909fe8da827e873f15a42ac8a4a84ff025c8d987031b061cdc1cf85ef04fe1c4c345842b0bb211c41bf45d98e06025c39b91b31b060e7c39d93aa84ff025c8d987031b061cdc74c86310bce1a8c13f85510bb1100e13a8402873f179c9d4827f01ba02ec013839f24851cde38187370bde025c3accd8300e21544149473f88921cee3d280408e6f025c6c187030bde12e42a880c10e661cdc389838a8e6f54a4a5985148e671c0c249c4b92752124a1a1c3431f951c7e13187e90ff50d2e1a58a788e37210c3ef468b870e1a2a068c0d101a64092386c70d0d9d1c4e1c385090d150d9e91d8cb706ce3b0a386c6d10c6a4aaa381c673199e025c93b83030b8b004c17a44938a16194a020c0411f31101e7cb8f17030238121a2c3451f9d025e2498175012d0f0e20383c28927124c282830309c2025c9c8942d0b8a11222fbcf37032e406a2e2d1e524921ea47a280690bd208b468d43c3a0a20f0c74f44938b8a12e21c5c5e3068a124c2fb838a8b8b025c9c885c50a0a138438185e91e8a1b242244707852e4932381c097266e05d2380c0c9019e367a37ec1831bb519569f8831e8b8b025c33987a50af50e2e1c58fc28ae7008438c4215a83e0f2a04bd1b5012e141410a84e125e218ca10ac655012e140c27e83cb070a138410a85c50aa202f42b94399879617043b883cf07320d022b9c4bf02a6025c2828632842b46d404b86550a0613f41e5838509c214142e29115018618ca04bc573070e17bc87a875307d612e404b82150026135409246f58272050c79c4573897215cc88a90f50bde0a4c25c80130c451bce1cb93f48c47135432940658bc61554032817d0c451bb626a93028dd718a431e863b0e3d1ba64cb87f886cf060c6df40cb86ce032a200c4011f2d098e13187fa8dbb009c8ee43558bc615540c7835508a617dc7a946d7866e3d7c798819d1f7514a62948fb91e5e06747af46b99bb638242fb8dfc866f0cdc7bf81971e490cde0c983368d23017402c84c08d1f0b6418f46758cea3b9a22cc3f108b11a2e3ec84c08ceb3c6c2fb8f0a8cbb06447434653a10a40ac2fb90968c670e9c31986528cab197427e85050ca9197626992d90cab46d41bf46539c7e065479246338322063c717437f86fe3f22311cee70bee3c6a229c4531ed50dfe1bf8f968a973f0c785817d1f150f6e3118fa8824b152c09283db1f0115262a48fc88a9b3c5c7e4817d1f2d01962aa85e302fa3c2a031c06500c6153480a46239dce05f47b545f59e1237ec0c08f888bc7446c7d4453ba2b614ec2e442b985721fb2227c0b12629100e2f386a304fe1f7c05d8589004e113c8ee84028bb31f7c05d8589004e490a29dd15b032e14ea2e4cf2b03423932294c5291efa063c79f432587964c441cb8385089a0c941fc44278b16109a2e2c3cb004e0e6c5cc456d8c624e4a29fc53f05b1159e13e89aa805f08cc01745618b2e2a9a2a6c2511fe904ae022812a80e301c42a6455180d6019c25f454d80da12fa2a5c1251e41))) (q (q (ReplayFast.packedGroup 6 0x13541ae8011096612c407c847906361bc40258e59024903e6008835d09aa12cc258831b0de20134025834a81ef112c1c640938bba0e72008c67700260044049835d10163f4c23c830f09a2139204cc5ab1099024e008835d0bb6556a031c11310c50046248835d01320e1c177801100c6024c305840503c2289c6108a9f167a01fc04f829e8127018c00884b10cee0d741c382b905de1244327860b080a03dc0498395100a200c3b4878121ca2d241928b2e8127282c51c89d1197a26d2031c011096219dc1ae83870572530400984db0c5e024c305840500c6309c6328aa3146216d404f949d0eda1c2c806406380261bfc17784910646018c0898f03037a2e2a031c657142a26ec52281d708962072008c38705de02641ae84910b76363c91b801101f2182c90e840503c22a7c59e940918c2310457790d3044a522a008c35d0b7648dc6c7838705de19dc3178093096612c424882a10c16487420284350c720a1407b83c305aa0c2c12981fb0022018c44543c38d2e196c2758395100a3c4c0898a6916962ce455f85b307850a1607b89b5050a286a1cad2c106d229e2150c35d1b1e0e1c17786770c5e024c00982a10c7213ac7898113162d0a8600989f081f3004c5d540f786764a4a04cc67706ba18bc0498013096212441c382ef072a03e426d860b080a1bfc15c94c101322a945198b45185231b42d990d3013e075c4028769248211741d74099878e03dc54c8a6b10f229e404c81631be503de32792c1100a200c3b487810e7203dc5ac8b350666027c15040f7994a03dc61a43c7937a276c50b8cbd148d0ae6317865b0b6e0ae49c1900a81f3004c1ae838705de0e542dd8d8f246e03e45528b4518e631242d990d3100a487457b83c3844a52e207cc35d1b1e16ec009838705de0e5433b862f012612c41e1860b243a10d407c803b0cb61a5c129801f0a5d03e620282ef0966124476a87d501f22abc5358a9d022606b470680b314c503e632792c11006201c3c087390dbe0f1c07b80f9169d03de08981d708c2188407b43c781f232321e1cd8f077326f41428a22872b19dc317809318f629645b38ab9072a136c61f8ca50dfe182a1caca5918f612446c7883118ad0e1e33b8ccf0b890e060098be486df4b44702435d8272001a192c33326550c8e599876716ad0ae601d865b0dce0ae48e641e189ea07843d586130c1e4412142c5b31099097e2d5942083c31bec27a415f9a4e344c0c78cfa82bb23944bc413982ba057c3b0851f0a420c5c18d830d134236441428139000200e428f852108ce34e46ae8d291b2235e41068147014e0d7420983230d1a362a09cc5ef13420e1c318863b0986054c1e1813903c20f1c247415f87720c940af815d0bde0c6c186801305e60bc41e193a125b617ac12f877122fe425423c817506de51642a483810a510dbe35085c10dca0dba12fc5eb00264e8435086b704be11d422c86f309a5097e269839704be0e521dcc325077211dc2ec815d0bde004c39883c28bb313ac1dc43cba14e097a1dcd09509a60c9400983cb02ba1adc35085ef0786097c98b834f05e64b6c18d815f0772100ca9790f90bb210344f086638cc63f322ecd0891bfa3f0c785818307010f2e0ae8385861a0c6c1c4437f89ae025a192c15d061a0c6c19284db1f9241748a58479032e3d32192c15d06fe0c6c0af85d909aa3f246c39317064a1bb498883cb08f20e142268f4d22d61b722ecc15d061a0c6c26a853b9d4e3f240cc905c8787173401684c286ff057418d83c30c4e1ea41bf43c382ba1764a2c830d0636057c1c4847708f213ac26d86a3012614ec1e1437f88f20dfa2ecc15d062e0c6c18685d90312189c23c924906ff13541bf46dd831e3e5a331cf190306381a2ecc15d061a0c6c0af862708f211dc33186cd0bb20992349c4d50a9917662c8858327e213541e7456789aa5352242c5a5235d0d2e7e38f4b032a3a920afc15f06960efe178817486970d2c0ae85ef061a0c6c26a9095078e11221a5c38702a6159c23c862682bf057c0ae830d06360d2a1a9c3371f990d2e2f7812b078e09920afc4850bde05741c38947061a0c6c9858397077e13543508013098600b40a9825f04c905760af83530bde1dd41c3815d19f2147c290852500260bcc0f18d910f3a0d2a124d0d90492093473645559dfe37c40c08f7e8443088477343ed9eea379c0c08ef4874f0e9c1f6819d033e38ba1f6ce3f03423c921d3ce871e82066c7bf43558d6a13521a2c6fd1dcd057e0ae83550bde0e1c34993a10986054c0af875527760fb41a2907108910d162f78355070e057434993bb27421d54261815f02a60fb422283bd22fe135487c85ef068a0e9c27185d887db0e1c22283ed077e1354350871b063d11ce0c0855486ab0e7c0ae847708e61a4c9d08c9706aa135435a82e886a713540ae432380921b8c02987350ec60c8c97e8352874f04ac1e383a68d27057431cc01309a9005631c80148d1b11d46b7468b829a5352311cdbf1b6606746f845d99ea63ab40cd8f9a87cf3bfc761819d1d690f1e1f583c682bb194c1f38387098605740af831f02a617bc3aa907102560fac092458782064b2a1b7c36f0795158682e8f4d03423a9a1aac35508f20e7a1f3c01307ce188a272d07106fd111e0a0844686b716a41ad4321829e0c821d8c4e50761) (ReplayFast.packedGroup 6 0x3f4c31882af01fd0486a6583970e4a06f207fc17504c900a600a82f50b721a841868291022a1cb4145817509d24b6c24e8207055e099200ac0ff005200540ba91a306cd03fe68f802881df176c2ee84ea8053005401480ff01de048407583228243005407f83ba81df03fc014801502ea0bd42dc842d09ce13ac36293e50bb6098c187854901de134a07fc02900ce048a065c0eb0c1500a600a8175005203fc8ca80cb024211140514121853e0482065c0cb01fe14dc8ca8029002a05d4187800708e60d6421540cb81fe048418780ca824300a407f8537024200542758175061e0c8c1acc3eb074d0c8e0ba80a2824313ac07f82f50a6e0c8c1f5830f021103fe0148015077500a600a8175022a025c0ba8015022a0bd418f8029060a1b1c1e684d30d42045439685c10242048c015802300de02ec37480ff0cbe1ad41a0835907310f36014829f905a0bd2014c115002a05d404b8015022a134c39684eb05ea05d42e083970242048c015802900de01b40ee914d06820a7c1e643fb82ea025a1ddc17506cd028e2398006802b0054a96801506160bd424480a30d46446405585c1077615b436643bb86321a8c0ba858d0a9a0bd498b81750d6a078e0a88264802b4c5c00a80e3061e14dc084c175074d005617a8489014605d418f86c9002a1bfc3dd8065000d005624481750a9a0bd405185c1063e1b1c18286c909121a8c61b86b507761eec08493a10efe019c98b8175002a19049c486328213446433a80250a3e078c3bb40cba7ca5552051c1750146038c29b9317061e0e9a051c0a3061613a4275817505ea1a8424493170a9a1ad461b87b904c9028e24481750146134c2a640a3891213a427581750a9a0bd424493170d6a30dc1e282f5014611e431940a387b61e1c107854b0202032c1d086a107aa02fc051803707f5028e084863308fe120c24080a30c810fee03282c107f50a160ba84d505091ee624080a302a117162e28e4c87d30fa407347b19df6060c7db47ab87ae07123d2c11325711e567d787951ee1081e1038e908f2b05fc6f14787a38e3eba3bfce911a011dde6c8877716a115763bf855d17b51dfe7df8b531f9d1df62a68489012d1db67c88e0103023c423b1d2d106950e7e1cf91528837106c4c9475f89e654047c8425599da34640be8d2a84a3175412a42498492406c7fb82511ced1d6698b834a8967162c91444b19f2205fc70044898246048414cc067276d050e0a181470531050e7d681431d95111e3348bd886eb1a94a6943738c4a18ac244437186ee0dac83c42c186e20dcc841837520c9010e02480430eb23a5472d8e8905823a6a20dc41b1b5205fc75e441b830605f46dc437186ee0dc205fc447017e3eac0a181471d910dc61b8837920d50dce1b9837b20d107161bb841b0f2a1d52039c4b3096201ca084c10903891d6602480431cf11d561bb84a6889f039422747539de23dc40c08de28483075c2d782408e7f0604786473d80262c5239dc82724791cde17d80f921ad0a7614e950e8e670dac1fd45a3a5a21ccc2a643578b460d5a39ac6ff28b2182a399c0a92ac202aa390c27d14f11c3e0e693c48df719bc37d455b844a0e442ad86190c3a42b4a99455b87221c3ca6e87a30c2e156a1f0c5b321a6089440287fd07c243ea1e7c4310b760f3a38fc11301ed1c6e113946b0e42466487987d6899716a411381690dce0e3c04f886e876b0e3c26583b48e2753549a98096847f16a413e8225047d1c0e23087018d06102a37ec2970cae1f9a37dc667176d132e30884ca8deb05341b341f183e25142325c64f0c8a300a265c61d0c2e187c2654621a1a229b2154c7b70c96168c2af82a917a90cbe35587fd233205a426484c70afe188419744cb8fce132a307c03b0c1e1a720b5c32d02d51bb614b864b0fcd1b9e228945c8dbb177c14593ac872b0e548a446b9813e36fa16fd2091f51043e08782df1b8a05f46d2469790d63e6205ac043016916262c485910c0519d622780aa88e719d423986b88ce319c40f2c34d03c91a36102820f1fed17662ec8ec68593000419682c88c1f08740ee444380de019c2214285850a3a0479d819b1ef10a161428e3b033a38aa2ecce0d033e3ada27ac4f51f6613d47ac819f1c9517261f186010bfe4f8a2e2c199033e3d6a29ac3f727c507de0fb8027277d0ece29a8193076514d67bd81991c7914be14593ee8a533d7c728819f1f7510ee9a7843a89eb13d47bb81911cfd13d60c981991c71139683081971ea10ce619c8e1a89a33a0c79e81951f6d12760098402853b157c14e41fb83f61724a6643b7893a126c51240e781ce1bfc05883b6891f13a484a447785fa277223ac9bf05fe27ca03ec5a50b5226ea03dc07d00f61f3222ec53516310b460a582d0886b193c3268651167d104e116830123dd0f1e17f89be87870bf45bc439d8c8a49fa1cac66f175d0e362e391608343393c0d08f2c86bb3dec77d81811bd906f62ee8425037a363a077c43501dd098e13187d50c110d2e7cc8e0703023c62192cef91ef206046f543238bba1eea084c5bf21c500be0848223005e0bb215cc58d0b0a180a150c2fd264e432495b424f81c2093a14fc63307d613aa142c19f03423c820fdc1fb032e065474041fb9e7606647154011802600440f0c4d51b0906f69f183fc81f347649ea40118026)) (q (ReplayFast.packedGroup 6 0xc07582c30a3e0004196831b10d21e7453c40eb8052147c06a863d0a4a000c18c82c52352077a073cd2919d605f40c18d1727e2330206ac0d50052147c2908d291b22138c00340d5805218c406a8fd309d6000c177817500520bcc2c685850c0616342c28425281a0dfa06ac0290b0a1634043c30d0c0900a607380290b1e1664351830f0d9634646b1819d19fe14dc18884eb01ba03ac24083fc8053039c00182ef061e0c6c18c8029262e465406a860b02ea037408a8c970a6e021c0f140298006039c09880090052000c073830f05de0422014c14f005104c607383190636000c1798203232a091c06a860b09aa04c2103c5472439080e073830f00060bbc17992cf0509078e7c88f49033a4162043c0870ea506261eb8732811b176c2dd80e9024e0232074c3f10bba0fac9f1860881cf000c17984d501d2081c073814d262e18ca074c207012d039e101931700060bbc07486a3042e05d4073830d28b21f142278189004617a4016812d04c9039e00182ef02ea080c07486a3262e002407381e3063d039e0018217040603a435180e705e61b2498a84d681d3080c00182f301d24fc434940e984064c5c00182ef04560c2c0ba808501d108ae18f820301ce000c17782f3042e05d426b8255262a0ad42754221850e1cba101c20329a9039e00182f309aa164c2cd822101ce02c49d085650805088611082038406000a111c4b11f89088604b800329aa164c2cd858b05de0ac210bc54d040f2654001420385e613520ffc023026903561f5824e810303f4a6a40159bfe1cfc7c64003802a0bc40408003262e165c31e801503fe0bb426a80d483ff0b9c9f893d102721d1a040c08105e200520f0c68d040502162948199032638fa040c4d5002a0204181808500061a9496180ab031207843e2831b005a008c08f854c83c3005400180810606021498b81e101c614dc20041e1863e54b488c8023272e15320c4c5db0b76039c30340aba5a202aca2c8139aa5a0c7a07fc6350715020600a86a50006021498b84eb07d202041e884e909021002040c0150d4a000c04293170b4613ac1f482bf072e0f2406a822301de46548d480e3276a4ee40ee85370dca009c04093fc81df12242a640d5861e15343968632810313ac04084e8810b000c9e88084818719548578448810b000c07f856b0ca9000e001863d010a00542cb82ed061e03066608d2902fe345a001c0c326e2030c3968085002a000c181826506064b0c06085e707d60fd4366863505da117c068d52d0311000e39680850dae021439692db29c218cc00a82f105ee0c04185830d01821e5416f83d507d60fd410780d503c206b479880031f81030e00a80ef23520214187822303ba0c6418d80c30ea60884068822d05da0a8c81c83e70c46060411d83611ec1034618c8085002a1d4c8d4830f0446077418d822b232a001c09c83a707ce188c06e92cd07d60fd40c080d1192e0f547928f9100063e1a09cc76b08e502362cf83490119030e09c85db010a00549a383030c6a0bb42c580c306361812061c0150d4a04e404292c306064d1c31a82ed0b1608cc06180ef0e5a0992061c0c3055e10b405d41e197861a145e286ad0ffa428c95b8bc68273021400a81e1027246548d4831b03fe0e9c06e8c9709d6021400a83eb07ea12cc17686350c7e122c27441ff8ed6053c2599565025904e600a82f109aa04e20f0c01505e20c3c186813909d6363c26b4139810a025a048c09102e50216042801505e2078207fc2e70029032e075911c810b005417884d501fe0c6c00a82e7010a4f4c1fb935105d609bc0e083d501ba325c19086c327ee0c64821908f045638147a6908520fa034c0014085810a03fc18c831b017e032c098c65317b6410c8478687212d032e00a82e7235246543b58560810b005417382eb05e21a94065808509ad032e07f831b01964fdc30540cb81fe0c6c00a82e7019614dc2b040ff9ad603be00a82f10acd03a67dd8eff02fa3dfa060c0c32ac2030205fd3a1192d021e2398bdb0d0e38247cd81811e3500a6241935e802b005418b8028810b4fa40774029802a0c6c014408187e60ea2021c139001d00a6074817506ce03fc0748029002a1f14a2c8027010e0bd435085c1008602043b88c3b289e17a42f385cd128e4b82040c0150052039407f82f501d2010c10394590b821f14012914f0102008c0ba86b5186e0f1401b90e3053e02143628134810b47942e6802d0526085c9e6813103fe107423382c1017e05d42a5855d010a035c5e181cb172622c47c8429f8f8a02041324207a4a612e43628292810b152c3af855c808705d427584e90a9a516417a86a10b821f14042912507aa00948a783a10102039435a8c37078a00dc871826508f212043798043052607fc16080bf0a96157406b875f1edd03a600a820701d20452103c48907f603fc17a86b70e5a081c3508015005205d414f87310d8a17a4144863109ce11641324207891205d404b84e909d603fc17a801502ea1adc269872d25b61a841cb8403040e14d4132429f805a048a131ce091f9e05fc7cd40ff861a0052014c015063600a2077c4e727ca13aa014c17500520d9c00a830d06360a4405585bb262e446407782f50d424e4c3188c3b1fa630dc275849d07623a42014c01505ea16e4350830d05220454396828b0052) (ReplayFast.packedGroup 6 0x137c35184f106064794a24813927ae2b6405981a3011a0bbc0688e3e8347001c5dc8be117561e245eb418b8a2e13840b382bf0f4e476426f9275222a062c56c8b7923fe4a3a0c5d11502ce0afc3d19233060647945ce8ad92a462ee41a68bd6813700f428b84e102ce136404d818b039254ac0d189510f4e45d48ec880703be0cf411b8a5a83bf192c31041a383462dac5c7871514e107262708167039225448ba8807264a001a0e4c00717362dac2d28645065d068e56482f916d5062e28b84e1060651240c5813986064b0c11082ef0271062e26f830309c2059c17780d11ebe3dfc19b812f0109026e01e851709c249d426f82f5222a059c18181df01360d9c7bf80c1a6f6021204dc7731e8a112201ec18b02ce00f410e809b09b2145c26e82bf22ea205494b8be12a1e11ac003952b15d500f604d81a324f608740c58167057e4a645bc8167057e45d440a9297238a2e748c982f7039251245d58b1717ae2b6406081dd150200f42a18bce857f25449428c46843b0afc0c5821d175253c453f42bf8136068c93d81670f360afc94294f122ea29e440385ab0d62299215fc435171e059c4a89175100e434453942b782ea3d7a07bc68301ed062e5f2809b0a2e13740c582b7057353c454142b782ce0adc624895122ea201c8688aa48317026c93d81a302ce1e6c0c5928522ea201c1b4926716b1062e0c585ab18d9062e0b38c49168a254489a86b08137136404d818b05720afc0b382c118b6321c64192850cce54ac8ba94ff15f50b060b3866f246a45d440a929b000e54ac56c42bf8b8e059c1c68c5b190e0aee33394da85730ad40b3821d17b654ac15d94f115520ae452f42bb95e6316415cc2ff0d65062e5f282b7031645d440390d115050ade322864f18f1026e00084d90a2e13bc04d85bb0c5e363c2ee9331089e04820c5c167250a48d462e409b89b20ae404d8be50f1e059c1e185411771026e28b84ef05de001c33f8be51772114400085c7072e059c91a85410f461e843d382ff242e1e0439c870b175623dc4798b1715b2044c32b853908c22a042df8499092a2f3c0c592a303ae026c2b1912d056d0ae600382b9056a2eea15cc451056a059c2638bad22ea201c8f642b58b4a171c0b3910c84ab1ff40b382548563121493889d6853f199c4f740e9800217742c5859d01d1088618191e50bd208b41109142850b05a41da4277813e1eca074c0e907f909bea5382ec82731ea409c924884ab466491a4247939e50844e2423b8ba60bfc2ad422b8b6616c44d7421d8cce191485c9438842f125ca3a810b083507c63b9844883c7434453c41c9829a0722068c7730892034492441dfa6ae07220e8d4d9108d072622483dd0dad071e2e385a5263d070e19c8ecc830746044df415f8ff6000406f83ca80cb0194a2c836682bb199c51a4157985231248ae8aa482a72fec2048bf0826304c41d98f5d033e393a098c3b31f6d04763d88dec81d74b24020813326ce04d2042c2f70109039e2ea8736801704f400540c78cce111a060c5e503e1029e1b9878480db070c0e3405389e2208201cc6350391002e10282cc8003361407586310c76000402e800b014e142c98081d1005220aa005c00100b20174075800b09860004005806d00a600e2053c00118de0144027804d0a42360467e88e5066235ba036c0eb00a20134318863b0a3e14840e8869112b225944ad895d0aa63622029c00b01d600a201ccc6f01d60144026851f0a4220e44278841108a154c5ad400b80020144027804d0c6218ec290800b03a200e4284895919bd00e6000800b0c7618c40e8805900ba03ac25f8516801713fc00084fd0572002c3ba8051009e1d840ae400b98de03ac028804d0a3e14844b0897f131e26945ad40019b16014c18d8053001603ac0148039062e01b4629876101d60004196851f26c621a45214039814e0efc036815700a630dc00580eb005218c431b8039062e0a3c14587e1018219f40a9941d0dd5030607580010a424d8c5258a2f19d6116c6a2406d801603ac014806c80a7002c02940a780161352029c0eb005203ac2c685850c0a4dca005c00b09fe362a01cc0eb01ce4dca005c183018e002c01c8053014e0bcc6b540a7829a03040534053801600e426783bf0a7a014c3b082f3062e0c340f184bd023900e62679459007203ac179830b0155002e690800a818f0c6418d8038814f03ac2c685850c0629240af406d8b1a1614678405381d600042c685850c1229243ba8d7f19ce116c516400b80160b2426c400b8b1a165c00582bd00722b0c07293f3133a01b415c8729061a09da01cc0eb0b1a16143048cc4801716342c284d900164fc43048775000d002e2cb863d00161d8418b82c503bd002e1d08131127a13c40758001065a163428f85850c121dd45ed9363018e23ec0058039008e25f43e18d4680731dd405380010072014c3bd84211af1080e2878c9c83c7000428f89d3139e0ccc4e5415d80020cb428f852110d20572075c0eb1b090046256801083bf0bd418682ec830713f46c5411d8c7a0b1408e8984818f18c431d86370a3e18a410e82bb018d029e0538d2301b23472098d37f16a90476000832d11ad04266238c71037e316a075c01309aa362c31886291b0a13f434a40d5803a016408e402981aa03ac0aa802901c64fca014c02901aa)))) (q (q (q (ReplayFast.packedGroup 6 0x2e840b484510dce19ac3768b0883672db40b3945f0f421e043d187690fa6133c17980130366202412d4277813e089c1c94031899e00c44ef80310447278c4ee94c70f421e9c8ec82f30026112c4f7864913920a5c948928f13d60c544df4031899e088c01882f301d62da45828157844e059ca67833481d7059c5f48b2d044e0cd43a79175246a254460f8327183900c611184cf05e605d401881570e36089c1428167013e16d40758277066a2c2213bc38f0e9a1d3c3b49175075e25442f98c4481d7138419380eb1b7900c60b3809f0b6a0e3c5b6844b28be1e8c3b483af080a145c27087a5164e00c458e42238446133c537425b951e299c3e78a8884470bcc0b38a730896517c53682230e62199437e8a648447059ca2f80130f4e47643d087390f02112c53281130cae1bf4205833508c21a0c84d415790e2001a07bc07501ee07440ab84cf05e627740b7822329f205bc50489cf13620e3c92895048447285c51989db137a0a5caa141578446096c0b392850f4e476426781570f3e2da20abc167250a1e9c8ec815702261e7c3f78a6c82af1e8c3b4816702ae06ce1c782f314ce027c65d827703662c9212dc4cf02ce096c5f48a9321be1d3c8ba929d099218642bb90f084b7059c1c784c922ea20543d391d90f461da42dc80130f3e2a1c601809f0b6a199c1d7929b080a46ac56f4223975a133c1118bf11532089c22582f300262d9459a8c3d02260cd414b82b30c8e1d2c9488665186a0a6c61c4223975a059c267945f0f421e0422582f300262d94111811308c21fbc3d0873915222adc38086fc84470bcca2f87a30ed20e3c535809f0b6a32ec14a81b316b107461788074836716e432f81530e6a36e422d92b882a745aca16944681ef01d426780f709fe0bc40ba81b302a60abc4fa415383a2054a0d9c1750026088c5c681b305822fba111c223057610141c7816704b6112ca2f87a723b21e7c89b8a8c84b7300417e825a857731d460b816728be1e9c8ec82f316c62ad4131c2270669088e0ba85a70576171c16181b3986e088c0d987950d0e098a161c38f080a004c0b382c328be1e8c3d3876923b20ebc04f879f151d0b0e601828515410aee2d38175080a004c0b3838f05761bfc1798b650586112ca2f87a30f421da43c08739075e027c5488a6b0566044c38142c38d722a9215dc013058503de26780f705e2054c0e889f529f228220e8c1d105924a9c50041d1871e171c0e886672a1e1b5440789f922e247220e8c5c70026280c51782fd053e492a0a9ca1714662814a6387a723b20bcc4ed92a1137903de28b84cf05e203dc0a980070026171c15d82c10cce543c22081d085830b0454b87a723b2437a15dc5c717de0aec5f4415381ee145c0a9800682af05a494c41538026171c0ab8153050a29fa0abd50f088242ca0a9c0131806112c547803117ee137464f8c0881ef2e345ef8517059a059c1c784c90f461e843b487810e72055c324815310e20bcc53582b30816044c07b415388960b146058a9109ba054c89b4157980a055c55284dd09963172166c01317b60b0e63c8c1b10e22ada0e8c1d10586114422584dd183d0b261c7919d286a1322162c7cf05e62caa161d4db08223072160d28718490afe181870c857b11c41be41b3857a0d9a0a4d0af0b290236081812920f6095a03ac08d007a13fc27884d90742108c21983c11f9a42447038149019e06cc38886ef014201dc03a80bd1d550abe0b78f9880030004a5d427180020dd2135c0010875097e00085c884b300049f6424f80020ba2123c00108b108de00094b48443000413841518002054210ec001055d07ae000824e83cf000421741df8002513a0e4c0010f1506f6000919a83470004135418b80024fa20c1c001263105b600087de814b000405241398002167a046c03d09b213fc04683c11f9a198c703817f1f3203461778d6a811b059c93c403d807a27c4046803d09b2145c27084df01a2278c901872b13c221342d2816d2a5627b2068c51709be138418191e5289204e406889e1109a16940d480068273060c4df8673027105b64df85d702da02cc1a3818b0cf2068a0c5c18b13c9068e2f091e50a9e0bdc0f38259045227720c5c34d13d5034650c8a2b0b9e28645128d3f01660f62046c03d13e2023401e80d113c6145c225818b03d6538c501418b8c9e068c26e818a8347281452b8a37092e486a0c5ca23247a45d440390d113790346046803d09b2145c0c5844b13e6068c2dd87652a564cc4068927309ba0f1c0de94dd0c3619b448a8b74837b27dc4e18a1d04be2732068c62f01a1068e22581a324e613740de8a0113ae0bf40b78706837b169487094e313ed068e22593fb29c627ea0c5ca3313f2062c516862f0eca54ac51489c50b560bec123927b01a1062e0b78484811b00f404689f0824326f486989da81a300042dd84ef01a20e5c9f485dd1b1e06f4a0d844f04f6109a046c4d9007a278c28b86a5011a16eca959331137e11d406884dd077217544f089ab0b66156a068c0010b7613bc09085dd089e363a046c03d13c6001c2d28517011a137442689e081372134511408d93e64fec4f2403d807a136428b809b031602342708167057e1e9c8ec87a323ae137c2788bb927ae0344182952b23ca2f845eb87bf17b9034656c833d16f1023600084e102ce) (ReplayFast.packedGroup 6 0x3ee3339335117903a613d80e881e71c4c28c40d58a02071a049c74d1026473a03cc5eb03e501be7dd865d1efd0176138825880b71a842dc81c880a301040a68276809f0ae423e91b4806b00a46c1401fa9521a72005c01f001639f4026830b0891007e00583191cf9002e00f80d51c3e0134717800b009e03cc09e8e6d040a0a9200fc01f00b60a9c02882a70069002e02c801d00160a9c298800b054e007c02d82ad00a30774730400b809a38bc0288e9d1d5611a47518467009e39b402c805d00de01e43a1800b0cfe130427e8ea680f3014474e8ea106d6013c02688191c5e3aac2348ea31cda081409e810100f246dc728850511ba103c20b841511a223ac04988cc80df013471780511d3a3aac2348ea308ce016402e8503097500d602c801d0a8900ae0158fa900de3cdc01a8f6b033a0c3c80d4035a05600d48c5817481eb008c25140f1a7ba033e1aa824e817b0fac0f5406f806a14dc187901b00d63dac06e819f1ced01ae0819038806b00d40158fa8806b40b4280902a805700ac0d3845320e217da015d02d034e00ac01a814d07b64b2c1a24035855e409c0378f6b006a13cc81293f71cee0664838901a806b0abc813806b08ce1204810814d1dce00d4067836d0092013409d81a7017a22c49e580f52b21033e06b80cf019240946ed93071ced02f605e80f081eb03ac81540bd805641ea037c2af00d612048108467005641ec0788253032239dc813836d00923544085902b017a06c4279806f095102f6813836d205603d4085813b1aa2045c05e806faace01bc81240f1a022084c81740bd81ae00d469a406f87d613fc1c181ea80d704d4015c2af204e04ec0d3802b004603c407d810307b63dac0c881931cee406c0a0806b07ee0fac1fa9025204213cc02480bd267a04cc77390271aa201bc03380bb04d2099c0f0938f089a559a05ed02706ee0f5407d8ee701e200ac6a884670906137408b81831726559c5e181c50cb634b2035c1031ed6064473b81a701f60f6c7738107020a03c4011802b055e409c0268d51017a01ac03380e1204a13cc1bb813308ce120c08b902b2ace03ac1a0857108050abe19f902c8283031406b80bd07d6409209dc13b02823cdc129c14d1dcd04961738124843712b433b921f0c56315434e821b0c1610dc21c82528437086c256869d043e19dc90f862b18aa0b5c075876f057d086e256869d063a12b430585070435077e2dd85dd03be363a10dc2af0e4505e60268632807b00f428c40e596ea2ff40df8bf28043039439195270862162401083cf00b2016c02e880081cb549c218858900420f3c28c84b7096a039402d880081cb549c21880210a3212d42c483cf0b760f24072871904364fe41a080270f8900ee59d884d16890086010869d08620b5c1604021886216ec3019527096e12d427e850b05221834147804b0042007c40083d3068200ec0ee82ef061a05e409842c1aa4e16ec30182c127be1a7401e821f00ba008400f880105a60f4c307834085830c7492242bf8d3a0c7428c42bd80063e6215cc18320750ac6075851280eb140427e8074847b16cc868942304790abe0269220849f093c339867709d10a0e00792748497191433394de837b104c8d583e3037908060758510835f089c38240878b721a84267955303be555a018c087035e00c400789ec8063092c1578875050619e439889bf2366021c17880310452479417b80b307be101428c81a70401092e15783d5035e092c14142af810e27b443a81af055e21d414186790e620ac44df41af850619e439889bf23ca0bdc8d9808705e20c9c26f82b9140227dc4fe840d035e26b215cc08713da0a0c33c87312366137c00982b906510a0e14189ea855f003c17889e113ca0af44f384e102ea0aba15ec49b24350aee2ab81be806314040184087850627ac8f285b90bb6021a141c2f113ba004c4f7851d05e619a44f189c9052e0aec1a889e10f420c9c14189e48577272414b873a857326fc15882db02ea05bc68a82b913c20c9c00783b71f210ae687781ed0b5226c2158c01304520bcc517870513b10a6e8ba86df0f2248d427c818f08d90a560b48f968527002433b919084ef3b3470d81911d81096e25584af0de108de075850900e212bc255860c844705d47cc821982de259a10bc47b0b1256820e3c4fd01d506ce0ba869680e3054407581b3038e13f42a88071042e0afc1778d8305b20a4c2ca4217a36a085c37d812b06fa058c9c2931705de198c1584217a36a04ac1be9385262e198c4f941d18432512a0e3c0eb09fa085a0d9c0eb02a206cc03881c70aa213f40e8421782ea46d409541b382a203ac10b84fd036615440e8d1b503a106cea958d830365085e07584fd0d76085c296830920c1085e353952b09b1074615e812a838f0a2c17783010d1d05460e3815101d612b400789f305722eb20e3c0eb095a46d40a884fd038e04aa0d9cbad171a2eec327915482af27cc4ee82fb137d054600380eb096e12d4284860c81ef054434c40eb80ea133c07589df00ea03dc0e8822301d701d407b81d10366133c5b480eb099e0bcc582815714dd03ae26782f301d62a4a0d9c07501ee074401881b30062096c0ba94830f421e040b485b90bb61f4c26786a105e6004c11b8295042e2c2c13b8a74852b2c5413b8a7e84b71f4c17980131752)) (q (ReplayFast.packedGroup 6 0x279c00a810f029a3eec0c7817f1b5d006600a8403002600640a692cf029e06e406e808709aa416a00cd1950cfe00644f383a701ba04540dc815b192e04dc1ae80bd07da017c022809b1b4a37746f483770636374c10780d904fd026e02280330302034c77b8ee906360ddc4788ede80bf3abc0c08dae802b005498b91a9232a05ec0a783a6802b4c5c02f813104ca005409982990269017e0a6857d04c90066352805e802b279c00a826508f213d404380290032004c04d81930332382c71d8ba309b6116c1e28e368137004c132847909ea17645d1845b0b8a136c1e28f57033e391a00cc0151f76279c00c817d0322385200cc9e7002a0064014808704ca11e427a84831d76342404d865901ed026e5d184db08b60f147b94087802a021a04ccacf05fe2f1a043c36713cd00564f391a9232a100c33f801300220c6418d83a7090214dc3b580e3010e0c947b48215092600542fa8de106e209340cf83d7041e052c05a8dba810f119c4f384db07421db45d180870222052c75c8e13033e3ba2043c0c5010e090c7b1819f1eca1eac7b34087818a1554043843f0132129c1b68f83033e3a4a04cc0c50f261bbc04c8f6d222e3baa04cc7990e8a083c167408786ee1d540e28797046a04043a9820f0ded017e0e58d08802f005c2014055a6f60d9a00bc0170cf60154009934713ce072c5d1805f181a53c4545405fa50a1e9c8ec833c802f004c4f3816700aa279c02f8ba309aa112c1938c5112a2005c3d08405185a1e04aba82ef266e2d340b5945680bf2f043ab8ba280ab2b3c88a840280a71c84015403d93ca27bc32286ad13ce200c3db8645093606144d585b3007a182c2028106807b191413c830d018e3f4c8f281cd0c4a27ac9e4855313d100ee2af81d706ad00e617c839102de07b430e86110c2e187ca39401f8a1a03aa002c527015e007c01c89f302ce00f40028037800649e2002c527015e007c01c89f302ce05d42f783a10862014c01d84cf010e549caab8f8928ae00143f983170636122413d8e3b006e050c1058f5b0ad23e14064818880a7364c0058464807702bc00f843100a627cc01c816702ea00ec75f800b1d8100f60ba80210026135431780d51f2500e601c82f114b216ac5d6801f0a4e1d4405780550b264d1401e405594b21a94225818b2686288a01ec2f109aa00e41788a590b56007c5d680af0a4e119404d403b975a044c37c8099167500e601d82f1003e02bc01c803d08620c6c305403d803e02bc178803b007254ac2188527175a112c3a8851b007a124402a815115722c0437c95110b5e08942308c5721f61e0a02ac43108ca5454277813b0c15014e96d9371007900e600f80af0a4e1354001803880770bc4352801f015e149c01080d509aa00e66c9803926e235ac24482aa80732eb4789951b0df216ac01d401f9506014c01c801300be007c3e08ca2803f00e40298013035e2a0c5d6844b0a4e1d4400f805480bf06bc541803900be434c40292412456089456d405f8702014a02ac9bf14a6296402f8120803f044c0eb90d303d2200c1638781003d014e029805480bf508c20f405380a605140298bad015e0bc460b8c1b043205d42af805f099e3e5202fcc1b08960e94607403980720bc40298b7a8073014c5bd8039173e2eb404c8be480732f940d780551506434c4029217007220945ef4039975a0c0486987fd2332201492085eb045a4a1c85492850afe058c12082ed012a2934151805f007252b202ac1af17be2f8c2af8a8300aa2f920d7c05316562d8c4ed8bad250e45d440391ed05e22d9a029cbad00a6276c0d789bc80a70b6c0ba816f175a02bc0ec8053022632c443181df155d014e0ec8bad05b605d40b780af03be2d3c0d680530e79077e2678f9683b30b6c17a41bba8ba479c19a40af971a2eb40578867150505161788a04815f2cd42d68b4506660e3c46088c50a36467405787672af21e8c3d09175041a0dec3b48781100e0eac95e852b080a034c0a286e30e2e06ec85a85f10b862d8c3de836916cd06ee0dd823903b1035606a84ea83bb4b6c9b880ea81f3541417e80f8839319ec40582f3000505b694284c9071e2dfa07dc0590c161464148828f0039031e113823c8037278c25684910036031c07d816d038e295c5298a590b4a127c526917f0135071e26f848c82db03ec3e989f281f703ec06389f081f7278c93e80c713c612b452a829f0bd9031e178801b80364cbc25689f322fe27844f1829f29e5006e4f184af095603ec3e9801b02da27cc063844b0c1610a44f0847729b903ee07d816d895a27ba07dc9ed13d6278c0b689dd0c92124428e86690aae1a243f881c705fa03ea0e3c9f100620bcc3f289da82db20a44f540e18b26162c070816c81d30bb418d84b281ab062c21281df01d2109a005c00b01a9066e00582b0807b002c01e405b8016016a0c1c00b040101d6005807482a3002c11b413b8016096a038c00b00e103ae00580ea822f002c0a84073801601ca017c00b005d0166005872280af002c299404d80161dba025c00b08a90076005871880371bc4005ce5900b2015c00581b9022d002e09d800b0a02007400d804b009a05cc200400b803600740b9800a82f3141428590948273176c09c4141881a4222005c04b009a002c7a8819b1f3104ee72c8117809605e2083c33b0d5d) (ReplayFast.packedGroup 6 0x246018805d02ea001c2af81691f3501fe018801d105901be1788222800b0bcc002405d84220174178801305e6059c0ba80ef099e0af202ec01300ba01bc1788a0280df0bc403f805d00262fbc17980131806027c0b3817500162c540ee806e80ff017400982f109a6280c04f8bee80bb004c02e82f30b7a197c3b884d3162a002c0ee8091012e284c03f8b7e812f089c00982f3162a0a5c04b8727145d025e113865f0b7a004c19a82850e361d342e182790f6a10142f987bb17b5024602e82f30ee2134c0ee800b00262c5432f85bd154226e403fc16902a601be0898ec080bb004c53f801313de089c02e844b00260bcc58a8cb1037630ca02ec013145e31aca208aa105e602bc58a404d8bbe013201cc9e900ba2f3c0108bb100722f2c00980e080bb01745b9811514f101760378bd113d250e48ba880700b901be0108bb1007204845e5402180de2f3c03f8bd113d200843bc8b72804300e45e5802100de2f3c03f8bd113d2007433782ef161e194485b810523d101fe0378bcf00722f2c0398bcd0c8a01fc20280910f5a1b6c0f14091804200e45e580732a6e2f3203fc039179601cc5e6806f179e06a48bb8b8480df004c5e680b100432ef401c8bcb00422f442ed806f179e16e45d2807f2822202c8d986d1179a19945e4849703ca2e54186923880ff00e45e5802117a201bc5e78ba5001613848b68cc305e62e543218bcd161e0e4424b871f13d101be01c8bcb00422f440378073179901be3228039179600845e8806f22aa2e12037c0391796176c037955280a70a6c403403980a62ef403f8bd10072003c1938b950722103440f89e8807301fc5e88091060a0c0c5688b730072004c93a8096807301fc5e88053177a2f3401c8b95064e2ec4058c49b08a247ec4f44097979e0914a738b0e807302440298bbd081a01fc5e8830316e60c1456883910072207c01882448123014c5de807f17a247945e48091179a155c849849b17620c9c3628b9515a202cc0a087d51d5902460298bbd00fe2f44009942f179e09142f38b95081a27a40d684fa80a701fc5e88091060a0c340298ad0812301fc5e884f723ca07545d88bc9172a06fc2ab8bcd00262f3c122884d174901fe048807f099a2dca048c9e905e60ad45e7407f80fe0bc45e7407f93d22c3c98d87fd233250e202ed2dd14f1008602e8bcd0042004c5e7402180ba2f3410d8bb100422e14228828122ea201c3d391d913d201fc58782ef16e6437c53c405d8cce01745e785ed174901762dc805d172a48e4037c01d13d101765d286670ba6536c4f4405b810a01ba026c22f0442068c139402780d20742006cf4d1f9210f40cb800d20b9007600e831b009a0c3408e80290276016c013815926ae4bd4132405b80b614bca894027804e016c18d94d4804f0a4402d804d0ab24fc418d8313052202c4a2c9119073616ec02e805b009a009c00e80290a0604ec1e48b6128360fbc23784ee80bb1a8c09c404d851e0c6c00e811d0052016c28c804d0c0210c437f85ff00ba052c08c82ef01c6025a02ec31b0a920c5c36581610206024402e414b8636007408e802900b6146421886ff1ad6025a08ec05b2129022e9f7838880b7016c145801d02964fbc1c2405b863600740a5805b061a04c202dc11d05160a4405d87fb004a008c045805b09a90476186831b01d604ec0388509003a052c1458d5f029e4fc495893ef270a0efc0b582ef023a1be40e1411d823a070c17f85f915e905ae8fc811c829f04c41a982170ff5052e0058028828b007418f41018a0a425206cc3bf1392004c001800b26e21414283831b0056421418c80d9080e4c5c96881012a4e194c0b388b51f223e6c1688f708287425417881dd099e05d43b1413f939204fc00581dd05e206ca09fc9c905e205d43be40fb85aa0b5c02680fa826f03ac28c412d85de2722090c67b268d047e403866b09360a6a08ac22702de442c0d282e322ea185440390d0820f006c289404b8096122a077c2f12ae5027e1d082f3013e069c077809f034e0efc04b40efa88603ba057c22704c61b84120409f820e0efc04f80ae8223141c00140af9f2e0bc4057410787420dbc7e44105880a182a039c18d002604145bc807311d22db2039c18d020a01cc5b44105820a01cc0b7810719221d3c8ba816c820f44540098ad8820b01cc80482f7222a05bc078910b05ca2b1a078c5b1128501ce00e86730042202c6c7818d0026139c14982f4803b212c00e40498092011c803401d85220a3c18b801d0c7201ca071c6cb04b1031e1fb80c681c31f4c0e440d580161352068c59b01c1032e28380ca803f142400f40c98eb60aa2063c0df048d01ce18b8291051e0074039848e803b007434e4073862e0a3c14880730d3903160059512816b04b40998457020a079a057c1690add026e33b80110d31021e06e815505de047c01182a3257e02ea041c3a109a5017e37787c8808b142c64b401980323eec00a814d008a017c0ca80d101fa020c0b880891b31017e09f8dae808b00640a680150cfe279c02f8087270a3eec01981ab09a2415c9ca9033013601141078205202e3ffc13093ee81370ddc1b69053098a4132022c0451019021e00a814d0032021c07e91bf03f5021e9c2939501e1017e79d9395270a03c479e4019a82e00562018013002a13547bc40158032))) (q (q (ReplayFast.packedGroup 6 0x39492d884d172104be0b78f96807713dc0ea803b1fa604fc0978f45259a1b5a01dc03b000d04eea2694d4807713dc007814303aa04ec01d87730ac104fe27b813e8287075409d84f700161b3c09fc03b006a05d209dc091259a03aa08fd0af2aca41ea032c303006901860f8805a806b019400682eb00c2075401a86790ce63d1408f813b1abe0c6ca2481fd0492001c5698ac905762b5a09dc00d00ca075417580611e8a19ec3b9800b0ac1047e00681d500ca0bac0308f450cf607c2030c00d03aa19e42f48061289204fa032c00d03aa19ec31a9461027600ee02d92cf074d00363398403028600ec00680350ce60194177814b1392047c081414b80524242032c9ef01b206b434f8064828700d4339849b13de036412a8064801b19ec8da867304ea0c0c177853f192e01bc18f800d0dad047e08f90d28283434c94989b0806b00d433d8a748277049c7a282ec806b19e431a8303027617a41169461006a0754a168061027f07e43f1406180d20a1ca4c4035827600d433980611b0504ee01a867b175e0c0c33d81d505de04845668b0b07c22e42030c029065100d602b813b028219e433d8625027e4b7440292410286052c63f803515f254942e8806117021c3c63e414b828604ec96e88050f9613c433d80350296155c291835b15d9052e0a0867b176900d609f84f10ce600d20a1c6730cf62eda0a0c67305de13c49a68003027f19ec4f2413b8cf60482080d3170de9011602281b721e901160228101192d049e1168126800b00143134139800a0f0a084c005021101f6002807c824b00144e34123800a23ca090c005177104760028bf88233001452a4113800a3062082c0051375040e00289f081df001452840e3800a2f12070c00515b103660028be081ab001464c40c9800a328a062c00505e9030e0028a608167001455640b1800a31da054c00518e1027e00280d4812f04940fd40918faa4b3428c407fa7ee4f4c28c4075800a137403a80c500fe01ac83893d30ac101fe838807f0d1653541ee844880ff4bc40614057800a2a0403f8057150501fe4d5807f02ce024452d8097236629ec04f8a75246a1e8c919957f14e20c0c9d5409f8076071c53b40978122296c01d8a7709c2137c5388a750166175c1ec8347069a504c53d4091800a01fc01d8a77060e4b0c3ff91c123ca45ac270807514ea29ec1b284a114e101fe002803b14ee29b403f8a5b1b0601d4ab9407f800a53ac540403b800a2a0403287fd233200ec5388411135500ee03f8327007501fe0028a831502015e02b87fd00c9015e0028a81233250e44d5403b800a2a0401d8a7d0b4a26ac0b388ed14e5014e322866b0936014c98e403b8bb629d402b8a6f2a2229c401d8391093629cc3388a7b0cf2121a02bc005150245dc8aa8a7f0c9a015c53c4065a5ba4a4c539405d800a2f5a01ccbe5000b001401c403b80e629fa01bc16f0eba1ff498e86130c2a4a34263403188923d1436b4013844a4904360823e800b001435d8030800b004c01d82f3006e0bc402e80050152019403f813f01b2050a03fc44b0cce0acc42387a122ea1e0440a950f00fe3042032c03b05e200dc0ba8b7f02ce01947cc407f82260acc2958bec802700ec01b800500ba199c17880130b7246ac00e87bb0b86059c29686bf101e45c4859928516fd00ee178807f006d004e178800500ba004c04b803b084610c45fa86d3180100ee02e8013012e00ec5bf8bed08521b4c5f3403b803e027c01b4013812e101417980a904ba171c02e803b002629e45438cef01220ccc2118a848077171c2028b1f164a0244677842306662c6a009c0a9080a004c32180970b8e017401d8b72812f007c04b80368123199c225855f2a7e1f743ed80c922e248f458e4013803e0bcc0098d6b0e5a45b420c809102464dc4aa483eb0c65004e009850f003e106417886ff01c200da009c0a90832532400f906f22da004c17980a9175a03bc05840e182ea1522026c25f0faa01349de40b1939e26c45148a2f053a28b2054c2f30ee2077400584cf0cbe16f401b81532ac602a41a540af829a1552055c4e51f99028e03592fb0335024696d81dd26e2144a041d09509e21354278803880df135401cc03705e205d41798013007100de17989c9000a01744d582f105422772002c005006227ca002c03100de00dc002801308060196005809e806f0bc4179801309e205d40188219057900c60328005006e00c2032c2f300ca13dc00283a1002600c404f83bf001607740558d831abe020c18d85cd005a12fc07540838016357c00f80a280cb020c00283a10062027c0ee82f102ea004c070801f061e01940034083800a00c404f830d01060c3c07540838a12003c031c60b000d00de041809e800b0bc400280af05e602c401b8031002602442018b6d00c62c0a01cc167057900de01880130072197c20c8036816300c45b482f300ba2dfc01c8771160a29bc14b811302ca089c42f8b9303ba0efc76140af971a001405882f101c6133c3b880af148d038e05882f300260bc44f9803782d200da058c00505e230545f8865f08320bcc1788a0502ea086402e8013181e000c0d68f5d017e3014ac88f8e800b0bc4002886116d2017400982f30062024400191b322fa2dd2048c03100ff133cab9400585e2001403f8090815f133c04bc1750529) (ReplayFast.packedGroup 6 0x32406780cd0602008a066c005003e0332067d2c506a5032e06593170a920bbc01d40cb8256001402680ea8193164c2ce8127045a03441fc40c789d2030e05984d0817b01acab29038816b1d2408d85948103112498b8081237d02ce1d181a081630314173830f0d2d02b605e80f527790296830819f1d550286275807509dd02367e48f4d032e4172032c01d011a00449ad404f803a013c03240098bde0022003c0fb000d02760748006813706f400340938436001a048c151000d02368d28006803b0074003407d8bde032a03dc413000d01ce2f793ea80b3016400340678d36001a032d553000d0176052800680b7177c003404f8bba001a023c5b7000d00d601a8008804704cc09a806700450026004804f00ca0c0c023807300ca0c0c36784e7009f001c032830305de01cc3678003064e272408189e70fd62782013c21f004d011e056857a808b006c022400986060022019c9e313ca040c9fd89f2803b003400e828b061a0c6c06480e50016006c01980910a7500c65db91551425005e006831e80130024339800f0af50026339957d0d9a179c0048017063200c200bc00f001a011c18f4009a4ee11e402786730d9a179c804800f002e01bc0238565088602d400480c4809f49dc02784790ce61b342c9808d023e09ba027c047002219cc36685e70b2655f402782ed0c5a1a52027c00f1e8a01bc04b4049a67a0eb2023c01100870c6434e40338852137428a402d8c161a741cf402581ba40e4011c02301750066316831f294e026c022400d803200340028317061a0c6c01282ef005a1a94059858b00661b5c176833f294e0172019d31727ee27cc04f87130aca2f1a016c06f0a7500960028025005200640274025804a008601080c4804b0c6c186800d003200940b282b7035a2f1a012ca0502ea1b5c080805a803300940628047004a0c6c1868317005a05144ee8293000e006409c846316dd00667dd81ad003100b60128047000a00a44ee402585de009400e828b139226fc0769296804b00140128029000e171c03e8103279e27ba012c2ef001a001418b830d063600944e489ed0206171c2d28042804b00b4116867f004a06b47d7803300224f74a5382ed019e3f22019c4ed00c20fd41f5834f262e3f040248fc31f4a372c1b580d3040a00cc13f912d1d9e04f49ab8f30804b038c53b8b0d000e19442d985c7004a0e5200ccfbb002a00649f89144808f001403d867f00520bf418b830d063609e481b8fbb01264adc3e5880f218e028404e85c70496011c084805b20b2058c34382e10aea331a023c5ef206e051c6b18279069e02cc80185a1008e08142fe85fb28c6035c1bc81ef0e3a048c36c409d84f20c3418d82fd1f76028495b880f0db6358c04e86150162431435581630b42016c059c0c702bd02c6077828b0249028617e8093226608a4874819104a1027695b880f218e199c073940305ba15e411393cf01de0a2c061407b800a1e3406f82fd061a0c6c7dd878d00f602740d68104813b01ec3c680b280f70c6c1868317028a0bf40498d611f7640dc3c6800d04f2089c04e80e3035a06c403d409d844e0bf404992412a0a03e491591d90b8e205c04e407b8f96490416587410dde03bc2e385a92a82511403d80a0813b02c404e80d481db203c36d81410205017601489f2809f00344f940438ca245240fa802580221a72006c30d004a03c4006402d805a0172006c30d008619ec3668025064e1fec002800d0cfe00a418d810901da279a021c04f004b0014006867f00520c3436281132af90036002830d00861b14abe9115176e0034014802480870c3402180f1a7ca0396148831b00c214bc05d81ff0dad010e186800501e203940148bdb008603b4366867b0227003401d40ed800a1a8c186831b0b06164c2c885e7043a016c9f8806f0aca03b4252826a81cb0c5c072410988924e4402d40f1862e2f0c072c69d0086001a06fc0290231032618d81cf0a5e0e2205fc04502f2004405f40b7833a3d42058cbd3230a0322054c58120c101fe9bd83a680ef0a2405b807880e70c0c00740538112463a01ec9b9234e26ca01dc02513c9008601289e5007627cc01289e50cee00844ee8057044e0bf408180070b4a171c146403b802249d2010c2ef0041009608189e327f627cc23389dd004a00ec88a8283137e272417c8231020500ee012803d13ce003c01d830507fd00f6012810300a627ba012c103004a26fc2338007060a003c88a803d13b90096039800713ce00942ed955313ba0be407889de80e727742788467000e00f43398021820600841c389e48043008403989f2804301cc4ee8077101e431c36d836900421b744df8157199e42fc4e440778cde562a02fc4dd1441017602e805b0252112202ec02d27de037c5d386d6809f0c6c016830d00c204cc9f786d6802708942e5827d0b52434c3289427100a1fd411e924122661f2c30b866d03a608fc128835b0bfa004c03b805f06c50136004804e80770094015403580ca4d1a012c30d001f003c01d87e923ca0754351828b040e182c283804d277a05dc1a1802526b1003e01d957d006a1fa400585e9285e479427b81d5027e001c007807f01ca048402e81090152155c058405d80ba04bc0898789023904be0b78f91092e0362072c5a5025e0394601884d17ed03965ba85a50aae)) (q (ReplayFast.packedGroup 6 0x1c177800500064182004c009000e4172004c00b000e4182000c00100820022000c0010013544c0024001800a0bbc00780030d4a004400e8009063246a48ca8019000202743b583a680130bbc008801d000e1a9400480628023003400282ef001e000c00386a50022002418c91a9232a3b54101807d00e61dac0aa93dd294e0ef4195802e802300140038015035a0bbc00780030d4a178c18c801905da000411983a7276a02ba004c00f000a30dc087814d015a0992003c0130022007c0608035000e004404c8009000a06b402b85b305de117435888070dbe004c00f802309f2124400182f700420a8c00b94a6804300d4003801101320014009801f00ae0bbc0d6800d05ee0bb41198085017601a40868660803f00d40088009000e026402b85b305de117400286b1100e1c240d6801302c6076c0c380950216007c04f94d4803f004400982f7003e0d7c055401f85ee0e2200bc00524d641ec02a82648027004c003831905de02fc002869d0005004e00882f7001e4d44054806b001d001e00b801305ee0c64003800e802f004c007801105ee005c9a880a90026003c17b801100d6005e045831e8027004c00882f7000a002c03a80612a260d7c0404013800a01d428081b500220bdc099801326a21582009c1b5000a01d417b8133002201fc2808005074e021c203401180220c6c177822d05ee004c08f801f002e0084002802500ea003a009c01106360bbc17b8013000a0084012800f04ca01d40194025800a0c6c9f8802500ce03ca012c31b0071008618d800b0075004e006801185de001400980110006020c20140118022006e18c80bf0d390046009801b006a13ac009801b05ee00d4274800505de000ca2480110051007e3b992c48037004c11682f7002e047c055401380420bdc00f8025001e004c08b80268027009400f800f05ee004c02980aa8027009400f800f00360014009814d1f3900960028075003e0bdc0248013006e00ca00fc179003e010c012401f863205e484a801f00590086018802b00420bdc0028075007700e4007402785de08b40cd8595004e0b6201cc0a3015500c6015802105ee00c40198773015600de0058081000900ce1168035001e0bb40029317001613bc2a483eb01fe04da018c021045a0bdc05b802b00420bdc3b980c3001607ea015c02105ee00d4014803100561dcc063403180560bdc0108029011200c401a84e9000a05cc07e806f1f3900c617b80290e8e08b4034828901b65124136402b800a0bdc0108029001a006c177802105ee00a4015806f1ad63e72015c03505de0bdc014944900060284008c5eb0cee00340088079011e014c1fa804a805308b401a800f05da001401484e90c5a18d4008869480430c6405f869d004200961778005063600a4088800b0149008606c8319017e44ba00dc005262e161c009c03500f20284059400980a200e2003d0af01550016081800700261aec00d84e90009001e00d801300761aec00482ef139219440038059008a00842d9802b137e53dc018804f09de0092015c009000e0164010830f036e006c01d82ef003a004c35286bb00b600fc02e81c10d0200cc2774007803600ec1778009003a024401b89bf00b6026c03d8301007e011c98b831f00da001c010931300561a0405886d68063006c01840378012004c048801b00760bbc4e4801d0baa0bfc01b831f000e057401094f50d7d00de00982ff0baa006c01d82ef1392194435d800905ce07d400786bf09de203c02786db04561aaa019c009003a006c01d801305de272489f89bf00f60fac0314021803600f4009401b8042006a012c9b914420094004800f0a264f4c03d823b137d009600480eb001608ec0db800f137e492403d40218026002401089e7012600cc4df82ef0136168401290e10ffa46648b28163001e13744f040338012024c00985d505fe4a5cab687af1362058c2d98209001e0e7402f4021802613c403782ef139200cc01b89bf0baa0bfcab68020806f004c35d8009045a0c04a24829f09e200740328573009a4252019c0130bda278a010c013227e26c2009c0130037277408a8056802700d44f94009802600ec0048032802700dc0108013006e00241168301003601bc84a84eb00ee01c40dc815b04ad01c600b811f0119006e0098301006e08b435286770036029c05c8043026e01c436b82ed0c5a03da05cc00f03364f4c03580a8802700dc01080bd137e00dc33f810305fe0a4c4e4801300ad00de06281030b8e00dc14f80b90d7a203c36d90d30259031601b80bd801227ca01bc03713e627743c68102806f277408186c5006e26fa053c4dd014e028c00740b98bda26c205bc2ed28fa0992058c00b00e209e4052c65300c501c69fb8507001641c429d40678a0e002c09d93f700160534283843c80a30bfc070404d80ce0f9403140418016003a012c0b90d510006176858b0b2608b4000400f80460c3c026814d001e1d640528f98801f4184002800f004601347cc8041004a0292020c04113b901367cc80b720c20c3c0114025804a08b405e404185fa0862011cd8d000a066c011813100a2042c0208005236a0134058801a8047008c0a6812a80474c5c0028071003e15240118005003e041a038c023262e00140c183670035008e98b8023000a145403883670205008e06580c503ee) (q (ReplayFast.packedGroup 1 0x104001400185ce0002001c06f2a250006001801b001200040a4800b0002002417780b5262e001400391468017030c04f80968013002400640038012) (ReplayFast.packedGroup 0 0x140008175000500060008003aa26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29928 : (runProg 6 (evenMask 217) (s29928,get4 s29928 0) p29928).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h45 h46 h47 h64 h78 h79 h86 h91 h94 h96 h106 h109 h116 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s29928 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R Z7603 u116 116),(R u1 Z4 1)⟩,⟨(R u4 Z973 4),(R Z4822 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2028,(R Z5547 u106 106),Z2028,Z2028⟩,⟨Z2901,(R (R Z6877 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4195 u27 27) u91 91),(R (R (R Z7832 u64 64) u116 116) u128 128),(R u65 Z202 65)⟩,⟨Z1192,(R (R (R Z5100 u27 27) u86 86) u91 91),Z1192,Z1192⟩,⟨Z2233,Z5808,Z2233,Z2233⟩,⟨Z3060,(R Z7005 u46 46),Z3060,Z3060⟩⟩,⟨⟨(R u65 Z422 65),Z4375,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1581 96),Z5312,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2484,Z6234,Z2484,Z2484⟩,⟨Z3428,Z7147,Z3428,Z3428⟩⟩,⟨⟨Z657,Z4681,Z657,Z657⟩,⟨(R u68 Z1853 68),(R (R Z5445 u27 27) u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z6686 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3710,(R Z7373 u46 46),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3982 u78 78),(R (R Z7672 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R Z1018 u116 116),(R Z4856 u78 78),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨Z2056,(R Z5665 u106 106),Z2056,Z2056⟩,⟨(R u57 Z2928 57),Z6901,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z250,Z4266,Z250,Z250⟩,⟨(R u121 Z1279 121),(R (R Z5154 u86 86) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2258,Z5868,Z2258,Z2258⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7026 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4490,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1659,Z5331,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6318,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3527,(R Z7184 u46 46),Z3527,Z3527⟩⟩,⟨⟨(R u15 Z722 15),Z4729,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1924,(R (R (R Z5464 u27 27) u91 91) u106 106),Z1924,Z1924⟩,⟨Z2753,Z6734,Z2753,Z2753⟩,⟨Z3737,(R (R Z7410 u64 64) u128 128),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4028 u78 78),(R (R Z7728 u46 46) u116 116),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1101 u30 30),(R Z4890 u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2080,(R Z5710 u106 106),Z2080,Z2080⟩,⟨(R u121 Z2945 121),Z6932,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z332 u79 79),Z4309,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1329,Z5203,Z1329,Z1329⟩,⟨Z2293,(R (R Z6026 u64 64) u128 128),Z2293,Z2293⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7065 u47 47),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4561 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1762 u106 106),(R Z5378 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2635,Z6425,Z2635,Z2635⟩,⟨Z3582,(R (R Z7264 u64 64) u128 128),Z3582,Z3582⟩⟩,⟨⟨(R u65 Z840 65),(R Z4772 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1965,(R (R Z5490 u27 27) u91 91),Z1965,Z1965⟩,⟨(R u117 Z2787 117),Z6779,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3786,(R (R Z7473 u64 64) u128 128),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4134 u86 86),(R (R (R Z7795 u47 47) u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1161,(R Z5071 u86 86),Z1161,Z1161⟩,⟨(R Z2159 u46 46),(R Z5769 u106 106),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2979 121),(R (R Z6958 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4349 u27 27) u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5226,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2435,Z6142,Z2435,Z2435⟩,⟨Z3341,Z7111,Z3341,Z3341⟩⟩,⟨⟨Z595,Z4608,Z595,Z595⟩,⟨Z1815,Z5412,Z1815,Z1815⟩,⟨Z2678,(R (R Z6597 u64 64) u128 128),Z2678,Z2678⟩,⟨Z3647,(R (R Z7319 u64 64) u128 128),Z3647,Z3647⟩⟩,⟨⟨Z914,(R (R (R Z4802 u27 27) u78 78) u91 91),Z914,Z914⟩,⟨(R Z2003 u47 47),(R (R Z5506 u27 27) u91 91),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2843 117),(R Z6835 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3830,(R Z7536 u47 47),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3879,(R (R Z7622 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u4 Z982 4),(R (R Z4839 u78 78) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2033,Z5556,Z2033,Z2033⟩,⟨(R Z2909 u128 128),(R (R (R Z6883 u64 64) u116 116) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z212 65),Z4218,(R (R (R Z7842 u64 64) u116 116) u128 128),(R u65 Z212 65)⟩,⟨(R u96 Z1216 96),(R Z5106 u86 86),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2238,Z5816,Z2238,Z2238⟩,⟨(R Z3073 u64 64),Z7009,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z436,Z4394,Z436,Z436⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R (R Z5317 u27 27) u91 91) u106 106),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2491,Z6260,Z2491,Z2491⟩,⟨Z3456,(R Z7159 u46 46),Z3456,Z3456⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4690,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1871,(R (R Z5450 u27 27) u91 91),Z1871,Z1871⟩,⟨(R u117 Z2740 117),(R (R Z6702 u47 47) u116 116),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3716,(R Z7384 u46 46),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3990 u27 27) u78 78) u91 91),(R (R Z7683 u46 46) u116 116),(R u65 Z31 65)⟩,⟨(R u53 Z1038 53),(R (R Z4862 u78 78) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2064,(R Z5671 u106 106),Z2064,Z2064⟩,⟨(R u121 Z2932 121),Z6910,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4278,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1290,(R Z5162 u86 86),Z1290,Z1290⟩,⟨Z2268,Z5962,Z2268,Z2268⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z7034 u47 47) u116 116),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z506 15),Z4502,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u65 Z1698 65),Z5337,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,(R (R Z6346 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3534,Z7196,Z3534,Z3534⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4752 u78 78) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1943,(R (R (R Z5470 u27 27) u91 91) u106 106),Z1943,Z1943⟩,⟨(R u53 Z2757 53),Z6743,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3756,(R (R Z7433 u64 64) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4035 u78 78),(R Z7772 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1134,(R Z4894 u78 78),Z1134,Z1134⟩,⟨(R u57 Z2086 57),(R Z5716 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2949 57),Z6940,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4314 u27 27) u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5211 u27 27) u91 91),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z6042,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨Z3257,Z7077,Z3257,Z3257⟩⟩,⟨⟨(R u4 Z564 4),(R Z4570 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1773,Z5397,Z1773,Z1773⟩,⟨(R Z2660 u116 116),(R (R Z6446 u64 64) u128 128),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3591,(R (R Z7286 u64 64) u128 128),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4784 u27 27) u78 78) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1971,(R (R Z5494 u27 27) u91 91),Z1971,Z1971⟩,⟨(R u53 Z2809 53),Z6788,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3794,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4151 u86 86) u106 106),(R Z7806 u116 116),(R u68 Z169 68)⟩,⟨Z1172,(R Z5081 u86 86),Z1172,Z1172⟩,⟨Z2198,(R Z5774 u106 106),Z2198,Z2198⟩,⟨(R u57 Z3001 57),(R Z6967 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4355 u27 27) u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u94 Z1479 94),Z5265,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R Z2450 u79 79) u109 109),(R (R Z6165 u64 64) u128 128),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3355,Z7119,Z3355,Z3355⟩⟩,⟨⟨(R u45 Z609 45),Z4656,(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R u4 Z1822 4),(R (R Z5419 u27 27) u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2683,Z6634,Z2683,Z2683⟩,⟨Z3675,(R Z7339 u46 46),Z3675,Z3675⟩⟩,⟨⟨Z924,(R (R (R Z4807 u27 27) u78 78) u91 91),Z924,Z924⟩,⟨Z2011,(R Z5522 u106 106),Z2011,Z2011⟩,⟨(R u117 Z2847 117),Z6851,(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3839,(R (R Z7545 u64 64) u128 128),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R (R Z7642 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z989 4),(R Z4845 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2040,Z5573,Z2040,Z2040⟩,⟨(R u57 Z2916 57),Z6889,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z219 65),Z4238,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u65 Z219 65)⟩,⟨(R u96 Z1228 96),(R Z5114 u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2242,Z5848,Z2242,Z2242⟩,⟨Z3088,(R (R Z7015 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨Z453,Z4414,Z453,Z453⟩,⟨(R u96 Z1637 96),(R (R Z5322 u27 27) u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2502,(R Z6281 u47 47),Z2502,Z2502⟩,⟨Z3470,(R (R Z7166 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨(R u15 Z707 15),Z4698,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u53 (R u45 Z1885 45) 53),(R (R Z5455 u27 27) u91 91),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u117 Z2744 117),(R (R (R Z6710 u64 64) u116 116) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3722,(R (R Z7391 u64 64) u128 128),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z35,(R Z4004 u78 78),Z7697,Z35⟩,⟨(R u117 Z1067 117),(R (R Z4866 u78 78) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2070,Z5693,Z2070,Z2070⟩,⟨(R u121 Z2936 121),Z6917,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z290 15),Z4291,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R Z1310 u30 30),(R Z5184 u86 86),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2276,Z5978,Z2276,Z2276⟩,⟨(R (R (R Z3183 u30 30) u46 46) u61 61),(R Z7049 u46 46),(R (R (R Z3183 u30 30) u46 46) u61 61),(R (R (R Z3183 u30 30) u46 46) u61 61)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4514 u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1726,Z5357,Z1726,Z1726⟩,⟨Z2606,Z6366,Z2606,Z2606⟩,⟨Z3547,(R (R Z7201 u64 64) u128 128),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z4758 u78 78) u86 86) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1949 u46 46),(R (R Z5475 u27 27) u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2761 53),(R Z6760 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3763,Z7453,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4042 u78 78),(R Z7783 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1146,(R Z4899 u78 78),Z1146,Z1146⟩,⟨(R u57 (R u45 Z2095 45) 57),Z5736,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u57 Z2953 57),(R (R Z6945 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4328 u27 27) u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1420 u32 32),(R (R Z5216 u27 27) u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2395 u106 106) u109 109),(R Z6094 u116 116),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R Z3261 u128 128),Z7086,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4579 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1788,Z5403,Z1788,Z1788⟩,⟨Z2667,(R (R Z6492 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3596,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3596,Z3596⟩⟩,⟨⟨Z873,(R Z4792 u78 78),Z873,Z873⟩,⟨Z1975,(R (R Z5498 u27 27) u91 91),Z1975,Z1975⟩,⟨(R u53 Z2819 53),Z6812,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3803,Z7492,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4177 u86 86),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1178,(R (R (R Z5091 u27 27) u86 86) u91 91),Z1178,Z1178⟩,⟨(R Z2215 u47 47),(R Z5781 u106 106),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3013 57),Z6976,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z387,(R (R Z4359 u27 27) u91 91),Z387,Z387⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z5273 u106 106),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨Z2454,Z6174,Z2454,Z2454⟩,⟨Z3375,(R (R Z7127 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4668,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u4 Z1831 4),(R (R Z5424 u27 27) u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2721 53),Z6654,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3684,(R (R Z7352 u64 64) u128 128),Z3684,Z3684⟩⟩,⟨⟨Z950,(R (R (R Z4811 u27 27) u78 78) u91 91),Z950,Z950⟩,⟨Z2018,Z5531,Z2018,Z2018⟩,⟨Z2865,(R (R Z6855 u64 64) u128 128),Z2865,Z2865⟩,⟨Z3859,(R (R (R Z7565 u47 47) u64 64) u128 128),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3914 u27 27) u91 91),(R Z7658 u116 116),(R u65 Z23 65)⟩,⟨(R u68 Z1004 68),(R (R Z4849 u78 78) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2051,Z5584,Z2051,Z2051⟩,⟨(R u57 Z2921 57),(R Z6897 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z237,(R (R Z4254 u27 27) u91 91),(R (R (R (R Z7852 u47 47) u64 64) u116 116) u128 128),Z237⟩,⟨(R u57 Z1253 57),(R Z5137 u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2246,Z5858,Z2246,Z2246⟩,⟨(R Z3101 u128 128),(R Z7019 u47 47),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z469,(R Z4473 u106 106),Z469,Z469⟩,⟨(R u96 (R u94 Z1644 94) 96),(R (R Z5326 u27 27) u91 91),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R Z2506 u128 128),(R (R Z6292 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3491,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z713 15),Z4714,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u117 Z1903 117),(R (R Z5460 u27 27) u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2749 117),Z6722,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3730,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4016 u78 78),(R (R Z7717 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1082,(R Z4883 u78 78),Z1082,Z1082⟩,⟨Z2076,Z5701,Z2076,Z2076⟩,⟨(R u121 Z2941 121),Z6927,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z323,Z4301,Z323,Z323⟩,⟨(R u94 Z1319 94),(R Z5192 u86 86),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R Z2289 u106 106),Z6006,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3205 u128 128),Z7057,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u4 Z548 4),Z4540,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1744,Z5366,Z1744,Z1744⟩,⟨(R Z2610 u116 116),(R (R Z6398 u64 64) u128 128),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3566,(R (R Z7247 u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4765 u78 78) u86 86),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1955,(R (R Z5479 u27 27) u91 91),Z1955,Z1955⟩,⟨(R u117 Z2781 117),Z6774,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3780,(R Z7459 u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4126 u86 86),(R (R Z7790 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1155,(R Z4903 u78 78),Z1155,Z1155⟩,⟨Z2138,(R Z5758 u106 106),Z2138,Z2138⟩,⟨(R u121 Z2973 121),Z6951,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4334 u27 27) u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1444 u91 91),(R (R Z5220 u27 27) u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z6110,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3323,(R (R Z7094 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R u68 Z587 68),Z4599,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1805,Z5407,Z1805,Z1805⟩,⟨Z2672,Z6514,Z2672,Z2672⟩,⟨Z3635,Z7302,Z3635,Z3635⟩⟩,⟨⟨Z885,(R Z4796 u78 78),Z885,Z885⟩,⟨(R Z1998 u47 47),(R (R Z5502 u27 27) u91 91),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2833 117),(R Z6825 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3823,(R Z7508 u46 46),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4187 u86 86),(R Z7823 u46 46),(R u1 Z180 1)⟩,⟨Z1182,(R (R (R Z5096 u27 27) u86 86) u91 91),Z1182,Z1182⟩,⟨Z2222,(R Z5787 u106 106),Z2222,Z2222⟩,⟨(R u121 Z3036 121),Z6985,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4366 u27 27) u91 91),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u15 Z1567 15),Z5280,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6222 u47 47),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3418,(R Z7141 u46 46),Z3418,Z3418⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4676,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u4 Z1837 4),(R (R Z5429 u27 27) u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2729 53),(R (R Z6670 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3692,(R Z7366 u46 46),Z3692,Z3692⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z4816 u78 78) u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2024,Z5540,Z2024,Z2024⟩,⟨(R Z2880 u64 64),(R (R Z6868 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3866,(R (R Z7587 u64 64) u128 128),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,(R (R Z7604 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R u4 Z976 4),(R Z4823 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2029,(R Z5548 u106 106),Z2029,Z2029⟩,⟨(R (R Z2906 u116 116) u128 128),(R (R Z6878 u46 46) u47 47),(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z206 65),Z4197,(R Z7835 u116 116),(R u65 Z206 65)⟩,⟨(R Z1207 u32 32),(R (R (R Z5101 u27 27) u86 86) u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2234,Z5812,Z2234,Z2234⟩,⟨Z3062,(R Z7006 u47 47),Z3062,Z3062⟩⟩,⟨⟨(R u65 Z424 65),(R Z4381 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1583 96),(R (R Z5313 u27 27) u91 91),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2485,Z6238,Z2485,Z2485⟩,⟨Z3451,(R Z7148 u46 46),Z3451,Z3451⟩⟩,⟨⟨Z663,Z4682,Z663,Z663⟩,⟨(R u68 Z1857 68),(R (R Z5447 u27 27) u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2737 117),(R (R Z6688 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3712,Z7377,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3984 u78 78),(R Z7674 u46 46),(R u65 Z28 65)⟩,⟨Z1023,(R Z4858 u78 78),Z1023,Z1023⟩,⟨Z2058,(R Z5666 u106 106),Z2058,Z2058⟩,⟨(R (R u57 Z2929 57) u61 61),Z6902,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z251,Z4270,Z251,Z251⟩,⟨(R u121 Z1280 121),(R (R Z5155 u86 86) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2264,Z5871,Z2264,Z2264⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7030 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4494,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u1 Z1663 1),Z5333,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6326,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3530,(R Z7186 u116 116),Z3530,Z3530⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z4730,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨Z1928,(R (R (R Z5466 u27 27) u91 91) u106 106),Z1928,Z1928⟩,⟨(R u53 Z2754 53),Z6735,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3738,Z7414,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4030 u78 78),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1129,(R Z4891 u78 78),Z1129,Z1129⟩,⟨Z2081,(R Z5711 u106 106),Z2081,Z2081⟩,⟨Z2946,Z6934,Z2946,Z2946⟩⟩,⟨⟨(R Z333 u79 79),Z4310,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u94 Z1331 94),Z5206,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R Z2294 u106 106),Z6030,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z7067 u64 64) u128 128),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4562 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1763 u106 106),(R Z5379 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2639,Z6426,Z2639,Z2639⟩,⟨Z3585,(R Z7268 u46 46),Z3585,Z3585⟩⟩,⟨⟨(R u65 Z843 65),(R Z4773 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1966,(R (R Z5491 u27 27) u91 91),Z1966,Z1966⟩,⟨Z2806,Z6781,Z2806,Z2806⟩,⟨Z3787,(R (R Z7478 u64 64) u128 128),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4142 u86 86),(R (R (R Z7796 u64 64) u116 116) u128 128),(R u68 Z166 68)⟩,⟨Z1163,(R Z5072 u86 86),Z1163,Z1163⟩,⟨(R Z2161 u46 46),(R Z5770 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2981 121),Z6962,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4350 u27 27) u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5234,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2444,Z6146,Z2444,Z2444⟩,⟨Z3351,Z7112,Z3351,Z3351⟩⟩,⟨⟨Z599,Z4609,Z599,Z599⟩,⟨Z1816,Z5414,Z1816,Z1816⟩,⟨Z2679,(R (R Z6600 u64 64) u128 128),Z2679,Z2679⟩,⟨Z3651,Z7334,Z3651,Z3651⟩⟩,⟨⟨(R Z915 u86 86),(R (R (R (R Z4803 u27 27) u78 78) u91 91) u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2007,(R (R Z5507 u27 27) u91 91),Z2007,Z2007⟩,⟨(R u117 Z2844 117),(R (R Z6838 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3833,(R Z7537 u116 116),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,(R (R Z7626 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u4 Z984 4),(R Z4842 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2035,Z5558,Z2035,Z2035⟩,⟨(R (R Z2910 u116 116) u128 128),Z6885,(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z213 65),Z4228,(R (R Z7843 u46 46) u47 47),(R u65 Z213 65)⟩,⟨(R u96 Z1217 96),(R Z5108 u86 86),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2239,Z5838,Z2239,Z2239⟩,⟨(R Z3074 u64 64),Z7010,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z440,Z4398,Z440,Z440⟩,⟨(R u96 (R u94 Z1633 94) 96),(R (R Z5318 u27 27) u91 91),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2493,Z6266,Z2493,Z2493⟩,⟨Z3458,(R (R Z7162 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4692,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u53 Z1874 53),(R (R Z5452 u27 27) u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2741 117),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3718,(R (R Z7387 u64 64) u128 128),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3992 u27 27) u78 78) u91 91),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u117 Z1062 117),(R (R Z4863 u78 78) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2065,Z5675,Z2065,Z2065⟩,⟨(R u121 Z2933 121),(R Z6913 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4285,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1291,(R Z5164 u86 86),Z1291,Z1291⟩,⟨Z2273,Z5966,Z2273,Z2273⟩,⟨(R (R (R Z3180 u30 30) u61 61) u64 64),(R (R (R Z7035 u47 47) u64 64) u128 128),(R (R (R Z3180 u30 30) u61 61) u64 64),(R (R (R Z3180 u30 30) u61 61) u64 64)⟩⟩,⟨⟨(R Z517 u27 27),Z4506,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1706,Z5339,Z1706,Z1706⟩,⟨Z2581,(R (R Z6348 u64 64) u128 128),Z2581,Z2581⟩,⟨Z3538,(R Z7198 u46 46),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R (R Z4753 u27 27) u78 78) u86 86) u91 91),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1945 u46 46),(R (R (R Z5471 u27 27) u91 91) u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2758 53),(R Z6744 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3758,Z7439,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4038 u78 78),(R Z7773 u47 47),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1135,(R Z4895 u78 78),Z1135,Z1135⟩,⟨(R u57 (R u45 Z2089 45) 57),Z5719,(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨(R u57 Z2950 57),Z6941,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4322 u27 27) u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1417 u27 27) u32 32),(R (R (R Z5212 u27 27) u91 91) u106 106),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z6077,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨(R Z3258 u128 128),(R Z7078 u46 46),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4574 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1779,Z5398,Z1779,Z1779⟩,⟨(R Z2661 u116 116),Z6469,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3593,(R (R Z7287 u46 46) u47 47),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z854 65),(R Z4787 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1972,(R (R Z5495 u27 27) u91 91),Z1972,Z1972⟩,⟨(R u53 Z2810 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3799,(R (R Z7486 u47 47) u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4164 u86 86),(R Z7810 u116 116),(R u68 Z170 68)⟩,⟨Z1174,(R Z5087 u86 86),Z1174,Z1174⟩,⟨(R Z2210 u47 47),(R Z5776 u106 106),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3002 57),(R Z6969 u116 116),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4356 u27 27) u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u94 Z1481 94),Z5266,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2451 u79 79) u109 109),(R (R Z6166 u64 64) u128 128),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3357,Z7122,Z3357,Z3357⟩⟩,⟨⟨(R u45 (R u15 Z612 15) 45),Z4658,(R u45 (R u15 Z612 15) 45),(R u45 (R u15 Z612 15) 45)⟩,⟨(R u4 Z1825 4),(R (R Z5420 u27 27) u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2690,(R Z6642 u47 47),Z2690,Z2690⟩,⟨Z3677,(R (R Z7342 u64 64) u128 128),Z3677,Z3677⟩⟩,⟨⟨Z930,(R (R (R Z4808 u27 27) u78 78) u91 91),Z930,Z930⟩,⟨Z2012,Z5525,Z2012,Z2012⟩,⟨(R u117 Z2848 117),(R Z6852 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3840,(R (R Z7556 u64 64) u128 128),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,Z7652,(R u65 Z20 65)⟩,⟨(R u4 Z990 4),(R Z4846 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2044,Z5574,Z2044,Z2044⟩,⟨(R u57 Z2917 57),Z6890,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z225,Z4242,(R (R (R Z7848 u64 64) u116 116) u128 128),Z225⟩,⟨(R Z1231 u86 86),(R (R Z5128 u86 86) u106 106),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2243,Z5849,Z2243,Z2243⟩,⟨Z3094,Z7016,Z3094,Z3094⟩⟩,⟨⟨Z459,Z4417,Z459,Z459⟩,⟨(R u96 Z1638 96),(R (R Z5323 u27 27) u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2503 u128 128),(R Z6286 u116 116),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3471,(R (R Z7167 u46 46) u47 47),Z3471,Z3471⟩⟩,⟨⟨(R u15 Z708 15),Z4702,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u53 (R u45 Z1888 45) 53),(R (R Z5457 u27 27) u91 91),(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R u117 Z2745 117),(R (R (R Z6712 u64 64) u116 116) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3726,(R (R Z7392 u46 46) u47 47),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4009 u78 78) u106 106),(R Z7702 u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z4867 u78 78) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2071,Z5695,Z2071,Z2071⟩,⟨(R u121 Z2937 121),Z6920,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z301 15),Z4294,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R Z1311 u30 30),(R Z5186 u86 86),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2278,Z5986,Z2278,Z2278⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7050 u47 47),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4515 u106 106),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1729,Z5361,Z1729,Z1729⟩,⟨(R Z2607 u116 116),Z6378,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3550,Z7202,Z3550,Z3550⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4759 u78 78) u86 86),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1950 u46 46),(R (R Z5476 u27 27) u91 91),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2762 53),(R (R Z6763 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3775,Z7456,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4046 u78 78),(R Z7784 u47 47),(R u4 Z158 4)⟩,⟨Z1151,(R Z4900 u78 78),Z1151,Z1151⟩,⟨(R u57 (R u45 Z2100 45) 57),Z5746,(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R u57 Z2954 57),Z6946,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4329 u27 27) u91 91) u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1433 96),(R (R Z5217 u27 27) u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R Z6098 u64 64) u128 128),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3263,Z7087,Z3263,Z3263⟩⟩,⟨⟨(R u68 Z581 68),(R Z4582 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1789,Z5404,Z1789,Z1789⟩,⟨Z2668,Z6498,Z2668,Z2668⟩,⟨Z3613,(R (R (R Z7292 u64 64) u116 116) u128 128),Z3613,Z3613⟩⟩,⟨⟨Z875,(R Z4793 u78 78),Z875,Z875⟩,⟨Z1976,(R (R Z5499 u27 27) u91 91),Z1976,Z1976⟩,⟨(R u53 Z2820 53),Z6820,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3806,(R (R Z7500 u64 64) u128 128),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4178 u86 86),(R (R (R Z7817 u64 64) u116 116) u128 128),(R u68 Z174 68)⟩,⟨Z1179,(R (R (R (R Z5092 u27 27) u86 86) u91 91) u106 106),Z1179,Z1179⟩,⟨Z2216,(R Z5782 u106 106),Z2216,Z2216⟩,⟨(R u121 Z3026 121),(R Z6978 u46 46),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4361 u27 27) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 (R u94 Z1539 94) 96),(R Z5274 u106 106),(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨Z2472,Z6206,Z2472,Z2472⟩,⟨Z3382,Z7137,Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4670,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u4 Z1833 4),(R (R Z5425 u27 27) u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2724 53),(R Z6658 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3686,Z7362,Z3686,Z3686⟩⟩,⟨⟨Z956,(R (R (R Z4812 u27 27) u78 78) u91 91),Z956,Z956⟩,⟨Z2020,(R Z5532 u106 106),Z2020,Z2020⟩,⟨Z2869,(R Z6859 u46 46),Z2869,Z2869⟩,⟨Z3860,(R (R (R Z7566 u64 64) u116 116) u128 128),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3915 u27 27) u91 91),(R (R Z7659 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u68 Z1008 68),(R Z4852 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2052,Z5585,Z2052,Z2052⟩,⟨(R u57 Z2922 57),(R Z6898 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z242,Z4257,Z242,Z242⟩,⟨(R u57 Z1254 57),(R (R Z5138 u86 86) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2248,Z5860,Z2248,Z2248⟩,⟨(R Z3102 u116 116),(R Z7020 u116 116),(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4474 u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z5328,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6294,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3495,(R (R (R Z7172 u64 64) u116 116) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z716 15),Z4718,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u117 Z1907 117),(R (R Z5461 u27 27) u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2750 117),Z6725,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3732,(R (R (R Z7397 u64 64) u116 116) u128 128),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4022 u78 78),(R (R Z7722 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,(R Z4884 u78 78),Z1088,Z1088⟩,⟨Z2077,Z5704,Z2077,Z2077⟩,⟨(R u121 Z2942 121),(R Z6928 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z328 u79 79),Z4302,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u94 Z1325 94),(R (R Z5193 u27 27) u91 91),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R Z2290 u106 106),Z6010,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3211,Z7059,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z551 4),Z4550,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1750,Z5372,Z1750,Z1750⟩,⟨Z2611,Z6402,Z2611,Z2611⟩,⟨Z3568,(R Z7261 u46 46),Z3568,Z3568⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4766 u78 78) u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1959,(R (R Z5480 u27 27) u91 91),Z1959,Z1959⟩,⟨(R u117 Z2782 117),(R Z6775 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3782,(R (R Z7460 u64 64) u128 128),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4129 u27 27) u86 86) u91 91),(R (R Z7791 u46 46) u47 47),(R u68 Z162 68)⟩,⟨Z1156,(R (R (R Z5058 u27 27) u86 86) u91 91),Z1156,Z1156⟩,⟨Z2151,(R Z5759 u106 106),Z2151,Z2151⟩,⟨(R u121 Z2974 121),Z6952,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4342 u27 27) u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1447,(R (R Z5221 u27 27) u91 91),Z1447,Z1447⟩,⟨(R (R Z2400 u78 78) u106 106),Z6122,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3331,Z7095,Z3331,Z3331⟩⟩,⟨⟨(R u68 Z589 68),Z4600,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1808,Z5408,Z1808,Z1808⟩,⟨Z2673,(R Z6526 u116 116),Z2673,Z2673⟩,⟨Z3641,(R Z7303 u46 46),Z3641,Z3641⟩⟩,⟨⟨Z905,(R Z4798 u78 78),Z905,Z905⟩,⟨Z2000,(R (R Z5503 u27 27) u91 91),Z2000,Z2000⟩,⟨(R u117 Z2834 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3827,(R (R Z7511 u64 64) u128 128),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4190,(R (R Z7826 u64 64) u128 128),(R u1 Z181 1)⟩,⟨Z1185,(R (R (R Z5097 u27 27) u86 86) u91 91),Z1185,Z1185⟩,⟨Z2224,(R Z5788 u106 106),Z2224,Z2224⟩,⟨(R u121 Z3037 121),(R Z6990 u116 116),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4367 u27 27) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1568,Z5283,Z1568,Z1568⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6226 u116 116),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3420,(R Z7142 u47 47),Z3420,Z3420⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4678,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u4 Z1838 4),(R (R Z5430 u27 27) u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2731 53),(R (R Z6672 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3696,(R Z7367 u47 47),Z3696,Z3696⟩⟩,⟨⟨(R Z968 u91 91),(R Z4817 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2025,Z5541,Z2025,Z2025⟩,⟨(R Z2881 u64 64),(R Z6870 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3868,Z7597,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3877,(R Z7610 u116 116),(R u1 Z7 1)⟩,⟨(R u4 Z978 4),(R Z4825 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2030,(R Z5550 u106 106),Z2030,Z2030⟩,⟨(R (R Z2907 u116 116) u128 128),(R (R (R Z6880 u46 46) u64 64) u128 128),(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z207 65),Z4206,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R Z1208 u32 32),(R Z5103 u86 86),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2236,Z5813,Z2236,Z2236⟩,⟨Z3068,(R Z7007 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z427 65),(R Z4382 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1588 96),(R (R Z5315 u27 27) u91 91),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2487,Z6250,Z2487,Z2487⟩,⟨Z3454,(R Z7150 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R Z674 u46 46),Z4683,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u68 Z1859 68),(R (R Z5448 u27 27) u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2738 117),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3713,(R Z7379 u46 46),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3985 u78 78),(R (R Z7677 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u53 Z1027 53),(R (R Z4859 u78 78) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2059,(R Z5669 u106 106),Z2059,Z2059⟩,⟨(R u121 Z2930 121),Z6903,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4273 u106 106),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R Z1282 u91 91),(R (R Z5156 u86 86) u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2266,Z5954,Z2266,Z2266⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7031 u46 46) u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z493,Z4498,Z493,Z493⟩,⟨(R u65 Z1689 65),Z5334,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6330,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3531,(R (R Z7187 u64 64) u128 128),Z3531,Z3531⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z4731,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z1931,(R (R (R Z5467 u27 27) u91 91) u106 106),Z1931,Z1931⟩,⟨(R u53 Z2755 53),Z6739,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3739,(R (R Z7422 u64 64) u128 128),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4032 u78 78),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1130,(R Z4892 u78 78),Z1130,Z1130⟩,⟨Z2082,(R Z5713 u106 106),Z2082,Z2082⟩,⟨(R u57 Z2947 57),Z6937,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z334,Z4311,Z334,Z334⟩,⟨Z1338,(R (R Z5208 u27 27) u91 91),Z1338,Z1338⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z6034,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨(R (R Z3237 u47 47) u61 61),Z7071,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4566 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1764 u106 106),(R Z5381 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2658,Z6430,Z2658,Z2658⟩,⟨Z3586,(R (R Z7277 u64 64) u128 128),Z3586,Z3586⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4774 u78 78) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1968,(R (R Z5492 u27 27) u91 91),Z1968,Z1968⟩,⟨(R u53 Z2807 53),Z6784,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3789,(R (R Z7482 u64 64) u128 128),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4149 u86 86) u106 106),Z7803,(R u68 Z167 68)⟩,⟨Z1165,(R (R (R Z5073 u27 27) u86 86) u91 91),Z1165,Z1165⟩,⟨(R Z2162 u46 46),(R Z5772 u106 106),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2999,Z6964,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4353 u27 27) u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1473 u61 61),(R Z5258 u106 106),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2448 u109 109),Z6150,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3352,(R Z7114 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z602 15),Z4612,(R u15 Z602 15),(R u15 Z602 15)⟩,⟨Z1817,Z5416,Z1817,Z1817⟩,⟨Z2680,(R (R Z6626 u64 64) u128 128),Z2680,Z2680⟩,⟨Z3671,Z7336,Z3671,Z3671⟩⟩,⟨⟨(R Z916 u86 86),(R (R (R Z4804 u27 27) u78 78) u91 91),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z2008,(R (R Z5508 u27 27) u91 91),Z2008,Z2008⟩,⟨(R u117 Z2845 117),Z6848,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3835,(R (R Z7538 u64 64) u128 128),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3881,(R (R (R Z7631 u47 47) u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u4 Z986 4),(R Z4843 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2038,Z5570,Z2038,Z2038⟩,⟨(R (R Z2911 u116 116) u128 128),Z6886,(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z214 65),Z4230,(R (R Z7844 u46 46) u116 116),(R u65 Z214 65)⟩,⟨Z1218,(R Z5111 u86 86),Z1218,Z1218⟩,⟨Z2240,Z5842,Z2240,Z2240⟩,⟨(R Z3075 u64 64),(R Z7012 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z446,Z4409,Z446,Z446⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R Z5320 u27 27) u91 91),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2495,Z6270,Z2495,Z2495⟩,⟨Z3462,(R Z7163 u46 46),Z3462,Z3462⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4694,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u53 Z1877 53),(R (R Z5453 u27 27) u91 91),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2742 117),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3719,(R Z7388 u46 46),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3994 u78 78),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u117 Z1064 117),(R (R Z4864 u78 78) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2066,Z5691,Z2066,Z2066⟩,⟨(R u121 Z2934 121),(R Z6914 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z281,Z4286,Z281,Z281⟩,⟨Z1302,(R Z5176 u86 86),Z1302,Z1302⟩,⟨Z2274,Z5970,Z2274,Z2274⟩,⟨(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64),(R (R (R Z7036 u64 64) u116 116) u128 128),(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64),(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4510,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1712,(R Z5353 u106 106),Z1712,Z1712⟩,⟨Z2582,Z6350,Z2582,Z2582⟩,⟨Z3540,(R Z7199 u47 47),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4754 u78 78) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1946 u46 46),(R (R (R Z5472 u27 27) u91 91) u106 106),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2759 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3759,(R Z7440 u46 46),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4039 u78 78),(R Z7779 u47 47),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1137,(R Z4897 u78 78),Z1137,Z1137⟩,⟨(R u57 Z2091 57),Z5721,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2951 57),(R Z6942 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4324 u27 27) u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1418 u27 27),(R (R Z5213 u27 27) u91 91),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),Z6078,(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,⟨(R Z3259 u128 128),(R Z7079 u47 47),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4577 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1782,Z5401,Z1782,Z1782⟩,⟨(R Z2663 u116 116),(R Z6486 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3594,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3594,Z3594⟩⟩,⟨⟨Z864,(R Z4788 u78 78),Z864,Z864⟩,⟨Z1973,(R (R Z5496 u27 27) u91 91),Z1973,Z1973⟩,⟨(R u53 Z2817 53),Z6800,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3800,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4166 u86 86),(R (R Z7812 u46 46) u47 47),(R u68 Z171 68)⟩,⟨Z1176,(R (R (R Z5088 u27 27) u86 86) u91 91),Z1176,Z1176⟩,⟨(R Z2212 u47 47),(R Z5778 u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3010 57),(R (R Z6970 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4357 u27 27) u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1499,(R Z5268 u106 106),Z1499,Z1499⟩,⟨(R Z2452 u79 79),(R (R Z6168 u64 64) u128 128),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3359,Z7123,Z3359,Z3359⟩⟩,⟨⟨(R u45 (R u15 Z614 15) 45),Z4660,(R u45 (R u15 Z614 15) 45),(R u45 (R u15 Z614 15) 45)⟩,⟨(R u4 Z1827 4),(R (R (R Z5421 u27 27) u91 91) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2691,(R Z6646 u116 116),Z2691,Z2691⟩,⟨Z3679,Z7347,Z3679,Z3679⟩⟩,⟨⟨(R Z938 u27 27),(R (R (R Z4809 u27 27) u78 78) u91 91),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2013,Z5528,Z2013,Z2013⟩,⟨Z2857,(R Z6853 u47 47),Z2857,Z2857⟩,⟨Z3854,(R (R Z7560 u64 64) u128 128),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R Z7656 u46 46),(R u65 Z21 65)⟩,⟨(R u68 Z999 68),(R Z4847 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2045,Z5576,Z2045,Z2045⟩,⟨(R u57 Z2918 57),Z6892,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z228,Z4246,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z228⟩,⟨Z1235,(R Z5129 u86 86),Z1235,Z1235⟩,⟨Z2244,Z5854,Z2244,Z2244⟩,⟨(R (R Z3099 u116 116) u128 128),Z7017,(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩,⟨⟨Z461,Z4418,Z461,Z461⟩,⟨(R u96 Z1640 96),(R (R Z5324 u27 27) u91 91),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2504 u128 128),(R (R Z6289 u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3488,(R (R Z7168 u46 46) u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z710 15),Z4705,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u53 (R u45 Z1891 45) 53),(R (R Z5458 u27 27) u91 91),(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R u117 Z2747 117),Z6717,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3727,(R (R Z7393 u46 46) u116 116),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4010 u78 78) u106 106),(R Z7703 u116 116),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1070 u86 86),(R Z4873 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2072,Z5697,Z2072,Z2072⟩,⟨(R u121 Z2938 121),Z6923,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z304,Z4297,Z304,Z304⟩,⟨(R Z1313 u30 30),(R Z5189 u86 86),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2285,Z5994,Z2285,Z2285⟩,⟨(R u94 Z3203 94),(R (R Z7052 u64 64) u128 128),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4530,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1735,Z5362,Z1735,Z1735⟩,⟨(R Z2608 u116 116),Z6382,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3559,(R (R Z7226 u64 64) u128 128),Z3559,Z3559⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4761 u78 78) u86 86),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1952,(R (R Z5477 u27 27) u91 91),Z1952,Z1952⟩,⟨(R u53 Z2763 53),Z6770,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3776,(R Z7457 u46 46),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4048 u78 78),(R Z7787 u46 46),(R u68 Z159 68)⟩,⟨Z1153,(R Z4901 u78 78),Z1153,Z1153⟩,⟨(R u121 Z2123 121),Z5749,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2955 57),Z6948,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4330 u27 27) u91 91) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1438 96),(R (R Z5218 u27 27) u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R Z6100 u64 64) u128 128),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨Z3317,Z7090,Z3317,Z3317⟩⟩,⟨⟨(R u68 Z583 68),(R Z4586 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1796,Z5405,Z1796,Z1796⟩,⟨Z2669,Z6506,Z2669,Z2669⟩,⟨Z3620,Z7298,Z3620,Z3620⟩⟩,⟨⟨Z879,(R Z4794 u78 78),Z879,Z879⟩,⟨Z1977,(R (R Z5500 u27 27) u91 91),Z1977,Z1977⟩,⟨(R u53 Z2821 53),Z6821,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3808,Z7503,Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z175,(R Z4182 u86 86),(R Z7821 u116 116),Z175⟩,⟨Z1180,(R (R (R Z5093 u27 27) u86 86) u91 91),Z1180,Z1180⟩,⟨Z2220,(R Z5785 u106 106),Z2220,Z2220⟩,⟨(R u121 Z3027 121),(R Z6980 u116 116),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4362 u27 27) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u94 (R (R Z1551 u78 78) u86 86) 94),(R Z5275 u106 106),(R u94 (R (R Z1551 u78 78) u86 86) 94),(R u94 (R (R Z1551 u78 78) u86 86) 94)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6210,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3413,Z7139,Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4672,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u4 Z1834 4),(R (R Z5426 u27 27) u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2725 53),(R Z6662 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3690,Z7364,Z3690,Z3690⟩⟩,⟨⟨(R Z964 u91 91),(R Z4814 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2021,Z5538,Z2021,Z2021⟩,⟨Z2871,(R Z6861 u116 116),Z2871,Z2871⟩,⟨Z3861,(R Z7574 u46 46),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3977 u78 78) u86 86),(R Z7663 u46 46),(R u65 Z25 65)⟩,⟨(R u68 Z1010 68),(R Z4853 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2053,(R Z5653 u106 106),Z2053,Z2053⟩,⟨(R u57 Z2926 57),(R Z6899 u116 116),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z243,Z4258,Z243,Z243⟩,⟨(R Z1256 u27 27),(R Z5147 u86 86),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2254,Z5865,Z2254,Z2254⟩,⟨(R (R Z3103 u116 116) u128 128),(R (R Z7021 u64 64) u128 128),(R (R Z3103 u116 116) u128 128),(R (R Z3103 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4478,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 Z1649 96),Z5329,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6302,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3498,Z7173,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z717 15),Z4719,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u117 Z1909 117),(R (R Z5462 u27 27) u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2751 117),(R Z6727 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3733,Z7398,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4024 u78 78),(R (R Z7726 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1098 u30 30),(R Z4885 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2078,Z5706,Z2078,Z2078⟩,⟨(R u121 Z2943 121),(R Z6929 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z329 u79 79),Z4303,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u94 Z1326 94),Z5197,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R Z2291 u106 106),(R Z6018 u47 47),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z7063,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4551,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1760 u106 106),(R Z5375 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2623,Z6418,Z2623,Z2623⟩,⟨Z3569,(R Z7262 u47 47),Z3569,Z3569⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4767 u78 78) u86 86),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1961,(R (R Z5488 u27 27) u91 91),Z1961,Z1961⟩,⟨(R u117 Z2784 117),(R Z6776 u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3783,(R Z7464 u46 46),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4130 u27 27) u86 86) u91 91),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1157,(R (R Z5063 u86 86) u106 106),Z1157,Z1157⟩,⟨(R Z2157 u46 46),(R Z5760 u106 106),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2976 121),Z6953,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4344 u27 27) u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5224,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2432,Z6126,Z2432,Z2432⟩,⟨Z3333,Z7098,Z3333,Z3333⟩⟩,⟨⟨(R u68 Z590 68),Z4604,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1813,Z5409,Z1813,Z1813⟩,⟨Z2674,(R (R Z6530 u64 64) u128 128),Z2674,Z2674⟩,⟨Z3642,(R Z7304 u47 47),Z3642,Z3642⟩⟩,⟨⟨(R Z911 u86 86),(R (R (R Z4799 u27 27) u78 78) u91 91),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R Z2001 u47 47),(R (R Z5504 u27 27) u91 91),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2835 117),Z6830,(R u117 Z2835 117),(R u117 Z2835 117)⟩,⟨Z3828,(R Z7518 u46 46),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z4193 u27 27) u91 91),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u1 Z182 1)⟩,⟨Z1186,(R (R (R Z5098 u27 27) u86 86) u91 91),Z1186,Z1186⟩,⟨Z2225,Z5802,Z2225,Z2225⟩,⟨(R u121 Z3039 121),(R (R Z6991 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4373,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u15 Z1569 15),Z5303,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2481,(R (R Z6230 u64 64) u128 128),Z2481,Z2481⟩,⟨Z3424,(R Z7143 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z653,Z4679,Z653,Z653⟩,⟨(R u68 Z1848 68),(R (R Z5443 u27 27) u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2732 53),(R Z6678 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3707,(R Z7368 u116 116),Z3707,Z3707⟩⟩,⟨⟨(R Z969 u91 91),(R Z4819 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2026,(R Z5542 u106 106),Z2026,Z2026⟩,⟨(R Z2883 u64 64),(R (R Z6873 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3873,(R Z7601 u46 46),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3878,(R (R Z7617 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u4 Z980 4),(R Z4838 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2032,Z5553,Z2032,Z2032⟩,⟨(R Z2908 u116 116),(R (R (R Z6882 u47 47) u64 64) u128 128),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4214 u106 106),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u96 Z1213 96),(R (R Z5105 u86 86) u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2237,Z5814,Z2237,Z2237⟩,⟨Z3072,(R (R Z7008 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z428 65),Z4386,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1594,(R (R Z5316 u27 27) u91 91),Z1594,Z1594⟩,⟨Z2489,Z6258,Z2489,Z2489⟩,⟨Z3455,(R Z7154 u46 46),Z3455,Z3455⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4686,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u68 Z1862 68),(R (R Z5449 u27 27) u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2739 117),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3715,(R (R Z7382 u64 64) u128 128),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3986 u78 78),(R (R Z7681 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u53 Z1032 53),(R (R Z4861 u78 78) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2061,(R Z5670 u106 106),Z2061,Z2061⟩,⟨(R u121 Z2931 121),Z6908,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4274 u106 106),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1288,(R Z5159 u86 86),Z1288,Z1288⟩,⟨Z2267,Z5958,Z2267,Z2267⟩,⟨Z3158,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u15 Z500 15),Z4501,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u65 Z1694 65),Z5336,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,(R Z6342 u116 116),Z2560,Z2560⟩,⟨Z3533,Z7193,Z3533,Z3533⟩⟩,⟨⟨Z758,(R (R Z4751 u78 78) u86 86),Z758,Z758⟩,⟨Z1937,(R (R (R Z5469 u27 27) u91 91) u106 106),Z1937,Z1937⟩,⟨(R u53 Z2756 53),Z6742,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3741,Z7428,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4034 u78 78),(R (R (R Z7732 u64 64) u116 116) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1132,(R Z4893 u78 78),Z1132,Z1132⟩,⟨Z2083,(R Z5715 u106 106),Z2083,Z2083⟩,⟨(R u57 Z2948 57),Z6938,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4313 u27 27) u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1394,(R (R Z5210 u27 27) u91 91),Z1394,Z1394⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z6038,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨Z3256,Z7073,Z3256,Z3256⟩⟩,⟨⟨(R u4 Z563 4),(R Z4567 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1765,Z5389,Z1765,Z1765⟩,⟨Z2659,(R Z6442 u116 116),Z2659,Z2659⟩,⟨Z3589,(R (R Z7282 u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z849 65),(R Z4782 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1970,(R (R Z5493 u27 27) u91 91),Z1970,Z1970⟩,⟨(R u53 Z2808 53),Z6787,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3791,(R (R Z7483 u46 46) u47 47),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4150 u86 86) u106 106),(R Z7804 u46 46),(R u68 Z168 68)⟩,⟨Z1169,(R Z5074 u86 86),Z1169,Z1169⟩,⟨Z2189,(R Z5773 u106 106),Z2189,Z2189⟩,⟨(R u57 Z3000 57),Z6965,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4354 u27 27) u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u94 Z1476 94),Z5264,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z6162 u116 116),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3353,(R (R Z7117 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u45 (R u15 Z603 15) 45),Z4619,(R u45 (R u15 Z603 15) 45),(R u45 (R u15 Z603 15) 45)⟩,⟨Z1818,Z5417,Z1818,Z1818⟩,⟨Z2681,Z6630,Z2681,Z2681⟩,⟨Z3674,Z7337,Z3674,Z3674⟩⟩,⟨⟨Z917,(R (R (R Z4806 u27 27) u78 78) u91 91),Z917,Z917⟩,⟨Z2010,Z5521,Z2010,Z2010⟩,⟨(R u117 Z2846 117),Z6850,(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3837,(R Z7542 u46 46),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R (R (R Z7632 u64 64) u116 116) u128 128),(R u1 Z16 1)⟩,⟨(R u4 Z987 4),(R Z4844 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2039,Z5571,Z2039,Z2039⟩,⟨(R u57 Z2914 57),Z6887,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z218 65),Z4234,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u65 Z218 65)⟩,⟨(R u96 Z1226 96),(R Z5112 u86 86),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2241,Z5846,Z2241,Z2241⟩,⟨(R Z3078 u64 64),(R Z7014 u116 116),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z452,Z4410,Z452,Z452⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R Z5321 u27 27) u91 91),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2498,Z6274,Z2498,Z2498⟩,⟨Z3467,(R Z7165 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z706 15),Z4696,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R (R (R Z5454 u27 27) u91 91) u106 106),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u117 Z2743 117),(R (R (R Z6709 u64 64) u116 116) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3721,(R Z7389 u47 47),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4002 u78 78),(R (R (R Z7687 u64 64) u116 116) u128 128),(R u65 Z34 65)⟩,⟨(R u117 Z1065 117),(R (R Z4865 u78 78) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2068,Z5692,Z2068,Z2068⟩,⟨(R u121 Z2935 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u15 Z289 15),Z4290,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1308,(R Z5177 u86 86),Z1308,Z1308⟩,⟨Z2275,Z5974,Z2275,Z2275⟩,⟨(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64),Z7044,(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64),(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4513 u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1720,Z5356,Z1720,Z1720⟩,⟨Z2585,Z6358,Z2585,Z2585⟩,⟨Z3542,(R Z7200 u116 116),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4756 u78 78) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1948 u46 46),(R (R Z5474 u27 27) u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2760 53),Z6755,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3762,(R (R Z7443 u64 64) u128 128),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4040 u78 78),(R (R Z7781 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1141,(R Z4898 u78 78),Z1141,Z1141⟩,⟨(R u57 Z2093 57),Z5722,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2952 57),(R Z6943 u47 47),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4326 u27 27) u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5215 u27 27) u91 91),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2388,Z6082,Z2388,Z2388⟩,⟨(R Z3260 u128 128),(R (R Z7081 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4578 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1787,Z5402,Z1787,Z1787⟩,⟨Z2665,(R (R Z6490 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3595,(R (R Z7290 u47 47) u116 116),Z3595,Z3595⟩⟩,⟨⟨Z869,(R (R Z4789 u78 78) u106 106),Z869,Z869⟩,⟨Z1974,(R (R Z5497 u27 27) u91 91),Z1974,Z1974⟩,⟨(R u53 Z2818 53),(R (R Z6805 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3801,(R (R (R Z7488 u64 64) u116 116) u128 128),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4174 u86 86),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1177,(R (R (R Z5090 u27 27) u86 86) u91 91),Z1177,Z1177⟩,⟨(R Z2214 u47 47),(R Z5780 u106 106),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z3011 57),Z6975,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z384,(R (R Z4358 u27 27) u91 91),Z384,Z384⟩,⟨(R u96 (R u94 Z1527 94) 96),(R Z5270 u106 106),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R (R Z2453 u79 79) u109 109),Z6170,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3373,(R Z7124 u46 46),Z3373,Z3373⟩⟩,⟨⟨(R u45 (R u15 Z615 15) 45),Z4662,(R u45 (R u15 Z615 15) 45),(R u45 (R u15 Z615 15) 45)⟩,⟨(R u4 Z1828 4),(R (R Z5422 u27 27) u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2692,(R (R Z6650 u64 64) u128 128),Z2692,Z2692⟩,⟨Z3682,(R Z7349 u46 46),Z3682,Z3682⟩⟩,⟨⟨(R Z942 u27 27),(R (R (R Z4810 u27 27) u78 78) u91 91),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2014,Z5529,Z2014,Z2014⟩,⟨Z2859,(R Z6854 u116 116),Z2859,Z2859⟩,⟨Z3858,(R (R Z7562 u46 46) u116 116),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R Z7657 u47 47),(R u65 Z22 65)⟩,⟨(R u68 Z1002 68),(R Z4848 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2050,Z5583,Z2050,Z2050⟩,⟨(R u57 Z2920 57),Z6895,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z236,Z4250,(R (R (R (R Z7851 u46 46) u64 64) u116 116) u128 128),Z236⟩,⟨(R u57 Z1242 57),(R Z5135 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2245,Z5856,Z2245,Z2245⟩,⟨(R (R Z3100 u116 116) u128 128),(R Z7018 u46 46),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨Z462,Z4470,Z462,Z462⟩,⟨(R u96 (R u94 Z1643 94) 96),(R (R Z5325 u27 27) u91 91),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R Z2505 u128 128),(R (R Z6290 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3489,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z711 15),Z4707,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u117 Z1900 117),(R (R Z5459 u27 27) u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2748 117),Z6719,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3729,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4014 u78 78),(R (R Z7704 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1077,(R Z4875 u78 78),Z1077,Z1077⟩,⟨Z2073,Z5700,Z2073,Z2073⟩,⟨(R u121 Z2939 121),Z6924,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z317,Z4298,Z317,Z317⟩,⟨(R Z1314 u30 30),(R Z5191 u86 86),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2287,Z6002,Z2287,Z2287⟩,⟨(R u94 Z3204 94),Z7053,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z546,Z4538,Z546,Z546⟩,⟨Z1738,(R Z5363 u106 106),Z1738,Z1738⟩,⟨(R Z2609 u116 116),(R Z6394 u116 116),(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3563,(R (R Z7237 u64 64) u128 128),Z3563,Z3563⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4763 u78 78) u86 86),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1954,(R (R Z5478 u27 27) u91 91),Z1954,Z1954⟩,⟨(R u117 Z2780 117),Z6773,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3778,(R Z7458 u47 47),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4122 u86 86),(R Z7788 u47 47),(R u68 Z160 68)⟩,⟨Z1154,(R Z4902 u78 78),Z1154,Z1154⟩,⟨(R u121 Z2125 121),Z5752,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2956 57),Z6950,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4331 u27 27) u91 91) u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1439 96),(R (R Z5219 u27 27) u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2398 u78 78) u109 109),Z6106,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3319,(R Z7091 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z586 68),Z4598,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1803,Z5406,Z1803,Z1803⟩,⟨Z2671,Z6510,Z2671,Z2671⟩,⟨Z3633,Z7299,Z3633,Z3633⟩⟩,⟨⟨Z882,(R Z4795 u78 78),Z882,Z882⟩,⟨Z1984,(R (R Z5501 u27 27) u91 91),Z1984,Z1984⟩,⟨(R u53 Z2822 53),Z6823,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3809,Z7506,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4186 u86 86),(R (R Z7822 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1181,(R (R (R Z5095 u27 27) u86 86) u91 91),Z1181,Z1181⟩,⟨Z2221,(R Z5786 u106 106),Z2221,Z2221⟩,⟨(R u121 Z3028 121),(R (R Z6981 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4363 u27 27) u91 91),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1553,(R Z5276 u106 106),Z1553,Z1553⟩,⟨(R (R Z2476 u46 46) u47 47),Z6214,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3417,Z7140,Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4674,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u4 Z1836 4),(R (R Z5427 u27 27) u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2728 53),(R Z6666 u116 116),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3691,Z7365,Z3691,Z3691⟩⟩,⟨⟨Z966,(R Z4815 u78 78),Z966,Z966⟩,⟨Z2023,Z5539,Z2023,Z2023⟩,⟨Z2878,(R Z6865 u46 46),Z2878,Z2878⟩,⟨Z3862,(R (R Z7577 u64 64) u128 128),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3978 u78 78) u86 86),(R (R Z7666 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u68 Z1013 68),(R Z4855 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2055,(R Z5663 u106 106),Z2055,Z2055⟩,⟨(R u57 Z2927 57),(R (R Z6900 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z248,Z4265,Z248,Z248⟩,⟨(R u121 Z1268 121),(R (R Z5150 u86 86) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2256,Z5866,Z2256,Z2256⟩,⟨(R (R Z3104 u116 116) u128 128),(R Z7023 u46 46),(R (R Z3104 u116 116) u128 128),(R (R Z3104 u116 116) u128 128)⟩⟩,⟨⟨(R Z490 u106 106),Z4488,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5330 u106 106),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6306,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3505,Z7179,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z719 15),Z4726,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u117 Z1913 117),(R (R Z5463 u27 27) u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2752 117),(R (R Z6730 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3735,Z7402,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4026 u78 78),(R (R Z7727 u46 46) u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1100 u30 30),(R Z4889 u78 78),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2079,Z5707,Z2079,Z2079⟩,⟨(R u121 Z2944 121),(R (R Z6931 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z330,Z4306,Z330,Z330⟩,⟨Z1328,Z5201,Z1328,Z1328⟩,⟨(R Z2292 u106 106),(R Z6022 u116 116),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7064 u46 46),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4554 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1761,(R Z5376 u106 106),Z1761,Z1761⟩,⟨Z2634,Z6422,Z2634,Z2634⟩,⟨Z3570,(R Z7263 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4769 u27 27) u78 78) u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1964,(R (R Z5489 u27 27) u91 91),Z1964,Z1964⟩,⟨(R u117 Z2785 117),(R (R Z6778 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3784,(R (R Z7467 u64 64) u128 128),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4133 u86 86),(R (R Z7794 u47 47) u116 116),(R u68 Z164 68)⟩,⟨Z1158,(R Z5070 u86 86),Z1158,Z1158⟩,⟨(R Z2158 u46 46),(R Z5768 u106 106),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2977 121),(R Z6957 u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4346 u27 27) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5225 u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2433,Z6134,Z2433,Z2433⟩,⟨Z3337,Z7109,Z3337,Z3337⟩⟩,⟨⟨(R u68 Z592 68),Z4606,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1814,Z5411,Z1814,Z1814⟩,⟨Z2677,(R (R Z6532 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3644,(R (R Z7306 u64 64) u128 128),Z3644,Z3644⟩⟩,⟨⟨(R Z913 u86 86),(R (R (R Z4801 u27 27) u78 78) u91 91),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z2002 u47 47),(R (R Z5505 u27 27) u91 91),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2836 117),Z6833,(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3829,Z7531,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z188 1),(R (R Z4194 u27 27) u91 91),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u1 Z188 1)⟩,⟨Z1189,(R (R (R Z5099 u27 27) u86 86) u91 91),Z1189,Z1189⟩,⟨Z2228,Z5807,Z2228,Z2228⟩,⟨Z3052,Z7004,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z421 65),Z4374,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u15 Z1573 15),Z5309,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2482,(R (R Z6232 u64 64) u128 128),Z2482,Z2482⟩,⟨Z3427,(R (R Z7144 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨Z654,Z4680,Z654,Z654⟩,⟨(R u68 Z1851 68),(R (R (R Z5444 u27 27) u91 91) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2735 53),(R Z6682 u116 116),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3708,(R (R Z7369 u64 64) u128 128),Z3708,Z3708⟩⟩,⟨⟨Z970,(R Z4820 u78 78),Z970,Z970⟩,⟨Z2027,(R Z5544 u106 106),Z2027,Z2027⟩,⟨Z2895,(R Z6874 u46 46),Z2895,Z2895⟩,⟨Z3874,(R Z7602 u47 47),Z3874,Z3874⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29928 ok29928)
