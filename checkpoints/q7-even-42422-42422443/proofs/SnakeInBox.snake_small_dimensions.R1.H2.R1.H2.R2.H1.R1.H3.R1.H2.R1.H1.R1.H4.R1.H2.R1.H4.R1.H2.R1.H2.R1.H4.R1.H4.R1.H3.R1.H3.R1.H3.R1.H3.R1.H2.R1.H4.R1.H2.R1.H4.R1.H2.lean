import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1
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
private def s40580 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3326231) (lf 7969714100451206758426) (lf 286725)) (node (lf 88255274414894044227608580) (lf 1135009369739460666) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13624713411) (lf 8855473083357955145782) (lf 13624713411) (lf 13624713411)) (node (lf 14967038159) (lf 6789077436038792790028) (lf 14967038159) (lf 14967038159))) (node (node (lf 1646725) (lf 3293511) (lf 7305793446681575456800) (lf 1646725)) (node (lf 103915728511147) (lf 1135024762902249558) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695947) (lf 8855473095452583051340) (lf 1695947) (lf 1695947)) (node (lf 16712081637) (lf 7231790287708884205582) (lf 16712081637) (lf 16712081637))) (node (node (lf 14027071633) (lf 3449251) (lf 7969930291925018607676) (lf 14027071633)) (node (lf 3691421747) (lf 9297996777246626889772) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192781) (lf 9298194964217533874272) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194319) (lf 5903633724897170210836) (lf 16175194319) (lf 16175194319))) (node (node (lf 483355) (lf 8926167092) (lf 483355) (lf 483355)) (node (lf 16711622825) (lf 113255335444532) (lf 16711622825) (lf 16711622825)) (node (lf 118211661586583) (lf 1022435873407041568) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 8191210134026410508308) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335431) (lf 3211559) (lf 8191183115727181119514) (lf 1335431)) (node (lf 15503515811) (lf 1080976068271767557) (lf 15503515811) (lf 15503515811)) (node (lf 918844288368394372) (lf 9150512904345811009594) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15101321377) (lf 8191048000041778364428) (lf 15101321377) (lf 15101321377))) (node (node (lf 10403045515) (lf 3375445) (lf 7674674287159932289060) (lf 10403045515)) (node (lf 8707709976289488486564) (lf 1117018059967332357) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 8855446074954330406990) (lf 112713566560397) (lf 112713566560397)) (node (lf 892971) (lf 5903651735997144842254) (lf 892971) (lf 892971))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 1035922479140995116) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132506252353737) (lf 846753702403866636) (lf 132506252353737) (lf 132506252353737)) (node (lf 958515) (lf 7010456383720266088468) (lf 958515) (lf 958515))) (node (node (lf 1279055281267048460) (lf 136347495333893) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 855787295844155546) (lf 1080981565829988404) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332287332425) (lf 1022421581634715708) (lf 53332287332425) (lf 53332287332425)) (node (lf 16980549869) (lf 8191048005539336503318) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1613957) (lf 3473717) (lf 8191327230915257237530) (lf 1613957)) (node (lf 12416524453) (lf 1080977169327194190) (lf 12416524453) (lf 12416524453)) (node (lf 127008023109831) (lf 8855446063959214129210) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859747) (lf 8191102043237306908684) (lf 1859747) (lf 1859747))) (node (node (lf 112711552868493) (lf 3293529) (lf 8191246172719034187814) (lf 112711552868493)) (node (lf 12819193999) (lf 1135043453861691397) (lf 12819193999) (lf 12819193999)) (node (lf 52232238784527) (lf 1035951066443415636) (lf 52232238784527) (lf 52232238784527)) (node (lf 1663147) (lf 7305631307199385174030) (lf 1663147) (lf 1663147))) (node (node (lf 100615582834835) (lf 918828891043889196) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957911) (lf 9150611975841031946284) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728659) (lf 846758100450377748) (lf 1728659) (lf 1728659)) (node (lf 1859763) (lf 6493992585651732906004) (lf 1859763) (lf 1859763))) (node (node (lf 6375563279) (lf 1080963975187660854) (lf 6375563279) (lf 6375563279)) (node (lf 16980091067) (lf 7527109351664846848054) (lf 16980091067) (lf 16980091067)) (node (lf 1117015867454570696) (lf 1022435875957178438) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1729450434685173856) (lf 8191102048734865047574) (lf 1729450434685173856) (lf 1729450434685173856)))) (node (node (node (lf 204805) (lf 3473723) (lf 6936804522011184791584) (lf 204805)) (node (lf 12550758563) (lf 131950321729620) (lf 12550758563) (lf 12550758563)) (node (lf 1646791) (lf 1008918473160163404) (lf 1646791) (lf 1646791)) (node (lf 13208400242012121219110) (lf 7674701295563557027852) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 3288473615) (lf 3506535) (lf 7969840217733447778360) (lf 3288473615)) (node (lf 1369155862660448272) (lf 6863008545114027376684) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 122609439694991) (lf 9298167937122211463254) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175177901) (lf 8191183109130111352846) (lf 16175177901) (lf 16175177901))) (node (node (lf 5972893717) (lf 1080958477495304236) (lf 5972893717) (lf 5972893717)) (node (lf 9076653869361651826838) (lf 102260219002932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106488855) (lf 1022435872735952918) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549861) (lf 6936804515414115024916) (lf 16980549861) (lf 16980549861))) (node (node (lf 1335331) (lf 1008908577555300357) (lf 1335331) (lf 1335331)) (node (lf 12819308721) (lf 1008906378532257846) (lf 12819308721) (lf 12819308721)) (node (lf 2072781) (lf 5682263784414951669772) (lf 2072781) (lf 2072781)) (node (lf 3178765) (lf 7969849206241004863510) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 155659) (lf 3473693) (lf 6789149501329412243482) (lf 155659)) (node (lf 1026913085091496068) (lf 112155823800325) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8338874188302428700867) (lf 7600977394952135344186) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338137) (lf 7969669056758351577100) (lf 6510338137) (lf 6510338137))) (node (node (lf 1384601) (lf 3391821) (lf 7969885240535582031904) (lf 1384601)) (node (lf 103915460059277) (lf 1080987064797626464) (lf 103915460059277) (lf 103915460059277)) (node (lf 1679437) (lf 9298276018015710412876) (lf 1679437) (lf 1679437)) (node (lf 16711983273) (lf 5682272792713718054926) (lf 16711983273) (lf 16711983273))) (node (node (lf 1543675923) (lf 3375485) (lf 8191237178713918963774) (lf 1543675923)) (node (lf 3959873587) (lf 8265060173910305767468) (lf 3959873587) (lf 3959873587)) (node (lf 101553901350691461298454544) (lf 8855473108646722584676) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1958095) (lf 6936651393026784149524) (lf 1958095) (lf 1958095))) (node (node (lf 2214813717) (lf 123151745187847) (lf 2214813717) (lf 2214813717)) (node (lf 11584834534455804051498) (lf 1035941170838618164) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 135804116066455) (lf 1022420480512458788) (lf 135804116066455) (lf 135804116066455)) (node (lf 8120901689) (lf 8191291198819703324692) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 1597579) (lf 3440941) (lf 7674692296060883664922) (lf 1597579)) (node (lf 1384489) (lf 1135019264605519877) (lf 1384489) (lf 1384489)) (node (lf 1026932878649892996) (lf 1026922976333430842) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15101272273) (lf 6789122472035066576908) (lf 15101272273) (lf 15101272273))) (node (node (lf 13624369291) (lf 3490133) (lf 7969840206738331500580) (lf 13624369291)) (node (lf 8707709976289488437388) (lf 1080990361923141637) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724033677) (lf 8855464089352839921742) (lf 114912724033677) (lf 114912724033677)) (node (lf 811051) (lf 7010456380421731205134) (lf 811051) (lf 811051))) (node (node (lf 3556974613) (lf 138547525812229) (lf 3556974613) (lf 3556974613)) (node (lf 1499191) (lf 8265105209906579554348) (lf 1499191) (lf 1499191)) (node (lf 8855378520966094717072) (lf 1022439170599796748) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 811091) (lf 7969687075554907602964) (lf 811091) (lf 811091))) (node (node (lf 4228128795) (lf 138547391594548) (lf 4228128795) (lf 4228128795)) (node (lf 33539064504365) (lf 1035951066443415604) (lf 33539064504365) (lf 33539064504365)) (node (lf 103971162662587912732344344) (lf 936852083230507068) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 909407) (lf 6936696430122569564182) (lf 909407) (lf 909407)))) (node (node (node (lf 319495) (lf 3408183) (lf 7010501426313609642016) (lf 319495)) (node (lf 1515689) (lf 1135020364721520718) (lf 1515689) (lf 1515689)) (node (lf 8486466157489772093574) (lf 8855464078357723643962) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13134568224772871192612) (lf 7674638245168773726220) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 918828891447050372) (lf 3473761) (lf 7010609521500759752752) (lf 918828891447050372)) (node (lf 16040583311) (lf 819749693805723692) (lf 16040583311) (lf 16040583311)) (node (lf 100949364644900102929465358) (lf 1035953265466703956) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389533805) (lf 6936714440123032567822) (lf 8389533805) (lf 8389533805))) (node (node (lf 819738705199775878) (lf 94563637493767) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 135802102669479) (lf 9298239971626505338924) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327403610181) (lf 1022424877485293588) (lf 64327403610181) (lf 64327403610181)) (node (lf 8389599349) (lf 7231862348601457147924) (lf 8389599349) (lf 8389599349))) (node (node (lf 6375858199) (lf 1135007170581987382) (lf 6375858199) (lf 6375858199)) (node (lf 1564735) (lf 8486340043499488362550) (lf 1564735) (lf 1564735)) (node (lf 9150593986187843141784) (lf 1022439175700070488) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3293443) (lf 6936804516513626652694) (lf 3293443) (lf 3293443)))) (node (node (node (lf 335897) (lf 3350935) (lf 8191183119025716002848) (lf 335897)) (node (lf 24741897609229) (lf 138546787287045) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564335817) (lf 1117004865827668044) (lf 14564335817) (lf 14564335817)) (node (lf 16577781959) (lf 7969876222341210996748) (lf 16577781959) (lf 16577781959))) (node (node (lf 5435957261) (lf 3506539) (lf 7674737348549831868472) (lf 5435957261)) (node (lf 16174686381) (lf 8412535047308448284716) (lf 16174686381) (lf 16174686381)) (node (lf 131406606491791) (lf 9298185951520720978006) (lf 131406606491791) (lf 131406606491791)) (node (lf 16980484301) (lf 7969840194643703595022) (lf 16980484301) (lf 16980484301))) (node (node (lf 10268893333) (lf 1116987274648551468) (lf 10268893333) (lf 10268893333)) (node (lf 66524279136309) (lf 1080966172666970164) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511432038939215151126) (lf 846761398985261082) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147495) (lf 7969822183543728963604) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013838499) (lf 1026922978548154426) (lf 12013838499) (lf 12013838499)) (node (lf 12685090977) (lf 8265105215404137693238) (lf 12685090977) (lf 12685090977)) (node (lf 6510338135) (lf 6493920523659648335884) (lf 6510338135) (lf 6510338135)) (node (lf 3326221) (lf 8191246163922941165590) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 548899) (lf 3490079) (lf 6936768489915630878746) (lf 548899)) (node (lf 56628540153895) (lf 963882479503720524) (lf 56628540153895) (lf 56628540153895)) (node (lf 55530505150531) (lf 8486421110491804434490) (lf 55530505150531) (lf 55530505150531)) (node (lf 6510338081) (lf 6125012663782550487052) (lf 6510338081) (lf 6510338081))) (node (node (lf 1138699) (lf 3408207) (lf 8191327234213792120864) (lf 1138699)) (node (lf 103915728511117) (lf 1117015860944044039) (lf 103915728511117) (lf 103915728511117)) (node (lf 12248998395249496195084) (lf 1035941170838667342) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1117024664420122792) (lf 6789077437138304417806) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 10403094675) (lf 3473789) (lf 8191291221909447508030) (lf 10403094675)) (node (lf 12550824099) (lf 9150503889449974857772) (lf 12550824099) (lf 12550824099)) (node (lf 123709085573321) (lf 9298276031209849946212) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175194321) (lf 7969669061156398088212) (lf 16175194321) (lf 16175194321))) (node (node (lf 4093861909) (lf 125353386082356) (lf 4093861909) (lf 4093861909)) (node (lf 11584834533905444192282) (lf 117653516222516) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9076770979996205891734) (lf 846773493613166640) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775325369) (lf 6493947550754970746902) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 7158066364012550996100) (lf 3178801) (lf 7305766421785276301338) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 963883579015348302) (lf 3288670245) (lf 3288670245)) (node (lf 98531217785703672605851654) (lf 1135009369000935482) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1013431976446263456) (lf 7674566187574735667212) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 3020005387) (lf 3424599) (lf 6936768496512700645414) (lf 3020005387)) (node (lf 12819243175) (lf 1135033558861054054) (lf 12819243175) (lf 12819243175)) (node (lf 15906480325) (lf 9298239990318203011150) (lf 15906480325) (lf 15906480325)) (node (lf 1941731) (lf 7969687072256372719630) (lf 1941731) (lf 1941731))) (node (node (lf 83572884127876) (lf 819749699107340332) (lf 83572884127876) (lf 83572884127876)) (node (lf 31339772698647) (lf 9298122878036193493036) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728595) (lf 846754801915494414) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 6493974571253223391252) (lf 2023669) (lf 2023669))) (node (node (lf 6375612439) (lf 100061195714565) (lf 6375612439) (lf 6375612439)) (node (lf 68723570860077) (lf 1035953265466703924) (lf 68723570860077) (lf 68723570860077)) (node (lf 103972048137830297449857048) (lf 1022424880303865918) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1024113) (lf 7674566193072293806102) (lf 1024113) (lf 1024113)))) (node (node (node (lf 1368199) (lf 3178809) (lf 6936723457217891975200) (lf 1368199)) (node (lf 3959775243) (lf 123151745449989) (lf 3959775243) (lf 3959775243)) (node (lf 5436416071) (lf 9298194943326812946490) (lf 5436416071) (lf 5436416071)) (node (lf 15906676901) (lf 8191183108030599725068) (lf 15906676901) (lf 15906676901))) (node (node (lf 5301723147) (lf 3424613) (lf 7969840213335401267248) (lf 5301723147)) (node (lf 1071961176731369614) (lf 94563637559340) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 122609573945547) (lf 1080990361923141716) (lf 122609573945547) (lf 122609573945547)) (node (lf 7315693645) (lf 6936768483318561112078) (lf 7315693645) (lf 7315693645))) (node (node (lf 963870385950048390) (lf 1008900883457245228) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015642742935) (lf 100061195714612) (lf 105015642742935) (lf 105015642742935)) (node (lf 12544182333624451366932) (lf 1022439171136667668) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8389566565) (lf 6936723450620822208532) (lf 8389566565) (lf 8389566565))) (node (node (lf 10551960982613441822734) (lf 918836587625283642) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 516151) (lf 918834385179476022) (lf 516151) (lf 516151)) (node (lf 1826971) (lf 5903597691702104670220) (lf 1826971) (lf 1826971)) (node (lf 3514795) (lf 7010609507207108591638) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1106053) (lf 3227973) (lf 7674692299359418548256) (lf 1106053)) (node (lf 33538124849165) (lf 1026938371710943318) (lf 33538124849165) (lf 33538124849165)) (node (lf 5167996995) (lf 9150548943038434689100) (lf 5167996995) (lf 5167996995)) (node (lf 16175128805) (lf 8191327223218675843084) (lf 16175128805) (lf 16175128805))) (node (node (lf 9731956877) (lf 3359091) (lf 7674701321951836094524) (lf 9731956877)) (node (lf 16174686353) (lf 7527109346167288709164) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092566125297806) (lf 9298239994716249522262) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 7969849201842958352398) (lf 1957999) (lf 1957999))) (node (node (lf 10805780629) (lf 100064484048948) (lf 10805780629) (lf 10805780629)) (node (lf 94300641405253634983526424) (lf 112155823800372) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 119311441748119) (lf 1022407286104293408) (lf 119311441748119) (lf 119311441748119)) (node (lf 974935) (lf 7305757411287486660628) (lf 974935) (lf 974935))) (node (node (lf 1351717) (lf 1080966172666970117) (lf 1351717) (lf 1351717)) (node (lf 104466222612656) (lf 8412724203990356328502) (lf 104466222612656) (lf 104466222612656)) (node (lf 794719) (lf 7231790286609372577804) (lf 794719) (lf 794719)) (node (lf 3195157) (lf 6125039693076896153626) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 8191147086930162090010) (lf 1335429)) (node (lf 10847144912192639614982) (lf 1008918475777507404) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926090784102505085681668) (lf 7896134307331279798330) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510223393) (lf 7010456379322219577356) (lf 6510223393) (lf 6510223393))) (node (node (lf 9597722763) (lf 3211601) (lf 7010555471708161441828) (lf 9597722763)) (node (lf 130304812884133) (lf 1135030260460388448) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249124497688531337228) (lf 8265105228598277226574) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1117024664285675688) (lf 7305586271203111387150) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 12013723795) (lf 3383707) (lf 8191291225207982391364) (lf 12013723795)) (node (lf 33538930286613) (lf 9298086849239174463532) (lf 33538930286613) (lf 33538930286613)) (node (lf 132505178579145) (lf 9298276037806919712880) (lf 132505178579145) (lf 132505178579145)) (node (lf 16174948529) (lf 6125012668180596998164) (lf 16174948529) (lf 16174948529))) (node (node (lf 4093911053) (lf 131948911951877) (lf 4093911053) (lf 4093911053)) (node (lf 105015911276699) (lf 131948912214068) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287348821) (lf 1022420481854636088) (lf 53332287348821) (lf 53332287348821)) (node (lf 16711884985) (lf 7231817313704694988822) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 565253) (lf 3309873) (lf 8191237158922709663770) (lf 565253)) (node (lf 11879653543) (lf 1026933973664432206) (lf 11879653543) (lf 11879653543)) (node (lf 118211393167559) (lf 9150548933142830039098) (lf 118211393167559) (lf 118211393167559)) (node (lf 811043) (lf 7010501415318493364236) (lf 811043) (lf 811043))) (node (node (lf 5167521805) (lf 3178841) (lf 7969840207837843128358) (lf 5167521805)) (node (lf 16040583345) (lf 1135039055815114757) (lf 16040583345) (lf 16040583345)) (node (lf 8707800064226900869260) (lf 1080981565829988436) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958091) (lf 6789122473134578204686) (lf 1958091) (lf 1958091))) (node (node (lf 1237015) (lf 837764097616855084) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 9150593961442522431532) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761491) (lf 1022405086275698708) (lf 1761491) (lf 1761491)) (node (lf 2023651) (lf 7231844334202947633172) (lf 2023651) (lf 2023651))) (node (node (lf 1812127759) (lf 1026920777309929477) (lf 1812127759) (lf 1812127759)) (node (lf 8389107765) (lf 1117019159478976564) (lf 8389107765) (lf 8389107765)) (node (lf 136903762043081) (lf 1022431477776384068) (lf 136903762043081) (lf 136903762043081)) (node (lf 925793) (lf 7010501420816051503126) (lf 925793) (lf 925793)))) (node (node (node (lf 204807) (lf 3309881) (lf 6936768493214165762080) (lf 204807)) (node (lf 11611234443) (lf 125353251864660) (lf 11611234443) (lf 11611234443)) (node (lf 5973352521) (lf 8855365009061525962828) (lf 5973352521) (lf 5973352521)) (node (lf 134706081079461) (lf 7969840193544191967244) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 927820697673220230) (lf 3359079) (lf 7969876242132420296752) (lf 927820697673220230)) (node (lf 1369121227708629008) (lf 1035922479140732972) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 114912858267791) (lf 1135043453861691476) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315497005) (lf 6936804512115580141582) (lf 7315497005) (lf 7315497005))) (node (node (lf 3825410071) (lf 1026915282100977708) (lf 3825410071) (lf 3825410071)) (node (lf 7010591510958326464662) (lf 1080963973643681844) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544308436063486509076) (lf 1022420479572934678) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7852564533) (lf 6936768486617095995412) (lf 7852564533) (lf 7852564533))) (node (node (lf 794657) (lf 102263507550266) (lf 794657) (lf 794657)) (node (lf 12819325111) (lf 9298077847537477845046) (lf 12819325111) (lf 12819325111)) (node (lf 14966939803) (lf 7010402336126691033100) (lf 14966939803) (lf 14966939803)) (node (lf 3227913) (lf 7969840199041750106134) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1646727) (lf 3162439) (lf 7305766425083811184672) (lf 1646727)) (node (lf 90673421238059478307651596) (lf 1080981565829988359) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980291) (lf 9150593979034708475980) (lf 13758980291) (lf 13758980291)) (node (lf 16175128777) (lf 6493920524759159963662) (lf 16175128777) (lf 16175128777))) (node (node (lf 10805715085) (lf 3506547) (lf 7969876248729490063420) (lf 10805715085)) (node (lf 132503030833297) (lf 8412553061706957799468) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750412365) (lf 9150612004428334268512) (lf 53331750412365) (lf 53331750412365)) (node (lf 909415) (lf 8191246159524894654478) (lf 909415) (lf 909415))) (node (node (lf 14563942553) (lf 112159112134708) (lf 14563942553) (lf 14563942553)) (node (lf 12416639129) (lf 1035940071326974004) (lf 12416639129) (lf 12416639129)) (node (lf 119311441649815) (lf 1022421579755667488) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 7231979442191768993812) (lf 7986667575) (lf 7986667575))) (node (node (lf 55528894341157) (lf 1116994971095728186) (lf 55528894341157) (lf 55528894341157)) (node (lf 103366442483872) (lf 9298167919530025418806) (lf 103366442483872) (lf 103366442483872)) (node (lf 778319) (lf 5682272791614206427148) (lf 778319) (lf 778319)) (node (lf 3162391) (lf 7010483408616565243930) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 548869) (lf 3375389) (lf 8191075029336124031002) (lf 548869)) (node (lf 125905692565667) (lf 927853678659469317) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161584323) (lf 9150666024534118629430) (lf 14161584323) (lf 14161584323)) (node (lf 123160269340878) (lf 6936651388628737638412) (lf 123160269340878) (lf 123160269340878))) (node (node (lf 1253521) (lf 3342663) (lf 7674728328156437577760) (lf 1253521)) (node (lf 97318390292621) (lf 1026943869269082208) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893197963) (lf 9298194953222417596492) (lf 13893197963) (lf 13893197963)) (node (lf 16175112393) (lf 7674512145478718750734) (lf 16175112393) (lf 16175112393))) (node (node (lf 14027202705) (lf 3506553) (lf 8191291220809935880252) (lf 14027202705)) (node (lf 3959857203) (lf 7600977387255553949740) (lf 3959857203) (lf 3959857203)) (node (lf 101553901350691461298487368) (lf 9150666047623862812768) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1974511) (lf 6051207677487115059220) (lf 1974511) (lf 1974511))) (node (node (lf 12550627475) (lf 117656670355508) (lf 12550627475) (lf 12550627475)) (node (lf 16711622809) (lf 963883575726948404) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068487) (lf 1022439171941974048) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781943) (lf 7674728321559367811092) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597575) (lf 3309863) (lf 7010609509406131847194) (lf 1597575)) (node (lf 127005875298467) (lf 1080976069681348684) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412634141899923931268) (lf 9298086856935755857978) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025179345) (lf 6051252709085342334988) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 11476787339) (lf 3391829) (lf 7010609514903689986084) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 1117018060839911524) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980237) (lf 9150593980134220103758) (lf 13758980237) (lf 13758980237)) (node (lf 909411) (lf 6493947546356924235790) (lf 909411) (lf 909411))) (node (node (lf 1220629) (lf 3539327) (lf 1220629) (lf 1220629)) (node (lf 93091568007182266614972436) (lf 1080958476085788716) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 132506252353681) (lf 1022420478901846028) (lf 132506252353681) (lf 132506252353681)) (node (lf 974947) (lf 7231817312605183361044) (lf 974947) (lf 974947))) (node (node (lf 1279055281669701644) (lf 136348368306228) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 846779546229620890) (lf 1117010363385823284) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66526963769429) (lf 882808887701962812) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980549821) (lf 6125039690877872898070) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1105927) (lf 3506485) (lf 6493992592248802672672) (lf 1105927)) (node (lf 1384613) (lf 1117005965339246597) (lf 1384613) (lf 1384613)) (node (lf 7896134315035445444742) (lf 9150593969139103825978) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876069) (lf 6936768482219049484300) (lf 1876069) (lf 1876069))) (node (node (lf 774698310208405636) (lf 3342681) (lf 8191291208715307974694) (lf 774698310208405636)) (node (lf 12819161231) (lf 1135043454465704056) (lf 12819161231) (lf 12819161231)) (node (lf 52232104534087) (lf 1080987063388209236) (lf 52232104534087) (lf 52232104534087)) (node (lf 1071986468854513834) (lf 7674566188674247294990) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 118207768879251) (lf 927836090298646572) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091751) (lf 9298185928430976794668) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972369477) (lf 1022420479438716948) (lf 48933972369477) (lf 48933972369477)) (node (lf 1728691) (lf 6789140490831622602772) (lf 1728691) (lf 1728691))) (node (node (lf 6375858203) (lf 1116992772072472630) (lf 6375858203) (lf 6375858203)) (node (lf 139100906021037) (lf 837769591886659638) (lf 139100906021037) (lf 139100906021037)) (node (lf 1008925627905540248) (lf 1022439174492110918) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3162371) (lf 6936768487716607623190) (lf 3162371) (lf 3162371)))) (node (node (node (lf 335877) (lf 3506491) (lf 7010591498306157215776) (lf 335877)) (node (lf 12550758539) (lf 131948912214023) (lf 12550758539) (lf 12550758539)) (node (lf 14027399365) (lf 1026932871938080844) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563297027211302) (lf 7969849200743446724620) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5435957263) (lf 3359083) (lf 8191201146618365050936) (lf 5435957263)) (node (lf 11216124826914660876304) (lf 7527091331768779194412) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 131406606491847) (lf 8486529212276024311894) (lf 131406606491847) (lf 131406606491847)) (node (lf 16980484325) (lf 7010609502809062080526) (lf 16980484325) (lf 16980484325))) (node (node (lf 3825475609) (lf 1080958476085460999) (lf 3825475609) (lf 3825475609)) (node (lf 9076653868811560468630) (lf 1008908577555300404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232641470535) (lf 999881587292880918) (lf 52232641470535) (lf 52232641470535)) (node (lf 138555110105316) (lf 7010591491709087449108) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 2617548835) (lf 1008908580038639674) (lf 2617548835) (lf 2617548835)) (node (lf 12819308705) (lf 1080963973643927606) (lf 12819308705) (lf 12819308705)) (node (lf 16980385997) (lf 5903624713299868942348) (lf 16980385997) (lf 16980385997)) (node (lf 3195149) (lf 8191210135125922136086) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 286731) (lf 3490077) (lf 6936723453919357091866) (lf 286731)) (node (lf 1026915284114751620) (lf 112159112200268) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1613893) (lf 918836584202731578) (lf 1613893) (lf 1613893)) (node (lf 53332690018337) (lf 8191029985643268849676) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1646745) (lf 3440973) (lf 8191246169420499304480) (lf 1646745)) (node (lf 103915728511141) (lf 1080987064931844192) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388921925) (lf 963883575726997582) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712081609) (lf 5903633721598635327502) (lf 16712081609) (lf 16712081609))) (node (node (lf 1812111379) (lf 3391869) (lf 7674737351848366751806) (lf 1812111379)) (node (lf 12550856883) (lf 8412634126500250615852) (lf 12550856883) (lf 12550856883)) (node (lf 101553901350691461164236816) (lf 9298194966416557129828) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1974385) (lf 7010438369321756573716) (lf 1974385) (lf 1974385))) (node (node (lf 2214813709) (lf 123154362794036) (lf 2214813709) (lf 2214813709)) (node (lf 11584834534455804051482) (lf 1080977167783411764) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9076798002144061571270) (lf 1022424878559035428) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872496543863466033208) (lf 8191327227616722354196) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1335443) (lf 3457325) (lf 7969840201240773361690) (lf 1335443)) (node (lf 2751782949) (lf 1135019265209892940) (lf 2751782949) (lf 2751782949)) (node (lf 1630279) (lf 1035930175722389562) (lf 1630279) (lf 1630279)) (node (lf 15101272225) (lf 6936696424625011425292) (lf 15101272225) (lf 15101272225))) (node (node (lf 7453250302387237781643) (lf 3539285) (lf 8191201135623248773156) (lf 7453250302387237781643)) (node (lf 11879669927) (lf 1080990363332509798) (lf 11879669927) (lf 11879669927)) (node (lf 15906513101) (lf 9298185947122674466894) (lf 15906513101) (lf 15906513101)) (node (lf 614443) (lf 7231817309306648477710) (lf 614443) (lf 614443))) (node (node (lf 5704458261) (lf 94561490010117) (lf 5704458261) (lf 5704458261)) (node (lf 31339772796951) (lf 8412679162496524402732) (lf 31339772796951) (lf 31339772796951)) (node (lf 8855446076609906966672) (lf 1022399588314824718) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 811059) (lf 8191048004439824875540) (lf 811059) (lf 811059))) (node (node (lf 6375612443) (lf 837769595174993974) (lf 6375612443) (lf 6375612443)) (node (lf 4094124085) (lf 1080987063388209204) (lf 4094124085) (lf 4094124085)) (node (lf 103972048137830297584173080) (lf 972880880249536572) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 778303) (lf 7010483406417541988374) (lf 778303) (lf 778303)))) (node (node (node (lf 581639) (lf 3424567) (lf 7674584212968361459744) (lf 581639)) (node (lf 1400875) (lf 1135020364855738446) (lf 1400875) (lf 1400875)) (node (lf 8486466157489704943750) (lf 9150611983537613340730) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598678076771388835266596) (lf 8191147079233580695564) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 918828891648401540) (lf 3490145) (lf 7231970450385677025328) (lf 918828891648401540)) (node (lf 855780697633505422) (lf 837764092583641132) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 100949364644900102929432590) (lf 1080989262411497556) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584194637) (lf 7010501416418004992014) (lf 7584194637) (lf 7584194637))) (node (node (lf 963853893275631750) (lf 94567060373548) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 135802102669463) (lf 9298276000423524368428) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972254741) (lf 936830092997951508) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121131109) (lf 7674584206371291693076) (lf 8121131109) (lf 8121131109))) (node (node (lf 6375858191) (lf 1135007170716205110) (lf 6375858191) (lf 6375858191)) (node (lf 4228341815) (lf 8855274924974350483510) (lf 4228341815) (lf 4228341815)) (node (lf 1117015867454455960) (lf 5460875833932270125068) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3326211) (lf 7010591492808599076886) (lf 3326211) (lf 3326211)))) (node (node (node (lf 598041) (lf 3547567) (lf 7010609512704666730528) (lf 598041)) (node (lf 33538393350181) (lf 138547391594580) (lf 33538393350181) (lf 33538393350181)) (node (lf 1712329) (lf 1135019264605585484) (lf 1712329) (lf 1712329)) (node (lf 16577781927) (lf 8191237151226128269324) (lf 16577781927) (lf 16577781927))) (node (node (lf 3288604689) (lf 3285391) (lf 8191246182614638837816) (lf 3288604689)) (node (lf 1450153) (lf 8855256905078282829868) (lf 1450153) (lf 1450153)) (node (lf 8781650092566125297862) (lf 8855473100950141190230) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980484269) (lf 8191201123528620867598) (lf 16980484269) (lf 16980484269))) (node (node (lf 10805780631) (lf 1135001672419213317) (lf 10805780631) (lf 10805780631)) (node (lf 66524279136297) (lf 1116994970222805044) (lf 66524279136297) (lf 66524279136297)) (node (lf 103367511432038939215052822) (lf 1022420479841370138) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147479) (lf 8191183112428646236180) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476983971) (lf 1026922978682372154) (lf 11476983971) (lf 11476983971)) (node (lf 12685025441) (lf 8486466144289054965814) (lf 12685025441) (lf 12685025441)) (node (lf 6510338135) (lf 6789068428839538032652) (lf 6510338135) (lf 6510338135)) (node (lf 3162383) (lf 8191291199919214952470) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522847) (lf 7010555466210603302938) (lf 77978150488493595035746308)) (node (lf 10846928731713944436742) (lf 1008918473160097797) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 46734412161093) (lf 8855355991966666555450) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510288977) (lf 6493947545257412608012) (lf 6510288977) (lf 6510288977))) (node (node (lf 1006739467) (lf 3440975) (lf 6936723459416915230756) (lf 1006739467)) (node (lf 130304812916909) (lf 1117015861950873696) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827885064449117683724) (lf 1080977167783460942) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1080990369708572840) (lf 6936651389728249266190) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 12013707411) (lf 3506557) (lf 8191327250706466537534) (lf 12013707411)) (node (lf 12550824083) (lf 927836086876094508) (lf 12550824083) (lf 12550824083)) (node (lf 132506252353743) (lf 9150666050922397696102) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507191877809) (lf 8191029990041315360788) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 4093861901) (lf 126450682724357) (lf 4093861901) (lf 4093861901)) (node (lf 105016045559963) (lf 123151745450036) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076798002144061472918) (lf 1022420481317765168) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712114393) (lf 6789095455934860443670) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 106501) (lf 3211569) (lf 7674701303260138422298) (lf 106501)) (node (lf 3825541157) (lf 1008919575154917454) (lf 3825541157) (lf 3825541157)) (node (lf 98531217821732469624815622) (lf 8265105217603160948794) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 827491) (lf 7969714092754625363980) (lf 827491) (lf 827491))) (node (node (lf 5167489035) (lf 3473751) (lf 6936804525309719674918) (lf 5167489035)) (node (lf 11879637135) (lf 1135033558995271782) (lf 11879637135) (lf 11879637135)) (node (lf 13758931085) (lf 9298276019115222040654) (lf 13758931085) (lf 13758931085)) (node (lf 1941707) (lf 8191048001141289992206) (lf 1941707) (lf 1941707))) (node (node (lf 83572884127876) (lf 819749693805658119) (lf 83572884127876) (lf 83572884127876)) (node (lf 65424767508503) (lf 8412724198492798189612) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839167571) (lf 1022424877082640398) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 6789122476433113088020) (lf 2007267) (lf 2007267))) (node (node (lf 4228128783) (lf 100064484294710) (lf 4228128783) (lf 4228128783)) (node (lf 8389107771) (lf 1080989262411497524) (lf 8389107771) (lf 8389107771)) (node (lf 123709622509769) (lf 972881979761164350) (lf 123709622509769) (lf 123709622509769)) (node (lf 1024097) (lf 7969714098252183502870) (lf 1024097) (lf 1024097)))) (node (node (node (lf 1630343) (lf 3211577) (lf 7010510433512864399392) (lf 1630343)) (node (lf 1417387) (lf 123154228576340) (lf 1417387) (lf 1417387)) (node (lf 5973286983) (lf 9150666026733141884986) (lf 5973286983) (lf 5973286983)) (node (lf 16443547845) (lf 7010609501709550452748) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961593089371192508422) (lf 3457381) (lf 8191201142220318539824) (lf 9961593089371192508422)) (node (lf 1071961176731336846) (lf 963864884029063212) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 114912858300559) (lf 1135033558256894036) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315693613) (lf 7010555459613533536270) (lf 7315693613) (lf 7315693613))) (node (node (lf 1253401) (lf 1026915279751708677) (lf 1253401) (lf 1253401)) (node (lf 135802505322663) (lf 963870381587218484) (lf 135802505322663) (lf 135802505322663)) (node (lf 12544308436063486623764) (lf 1022401787874983958) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8389566549) (lf 7010510426915794632724) (lf 8389566549) (lf 8389566549))) (node (node (lf 1318945) (lf 927843786745823290) (lf 1318945) (lf 1318945)) (node (lf 12819325111) (lf 8265060179407863906358) (lf 12819325111) (lf 12819325111)) (node (lf 1728667) (lf 6493893502061884063756) (lf 1728667) (lf 1728667)) (node (lf 3383707) (lf 7231970436092025864214) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1187975) (lf 3260741) (lf 7969840204539308245024) (lf 1187975)) (node (lf 59926403915789) (lf 1035945568885194757) (lf 59926403915789) (lf 59926403915789)) (node (lf 5167996939) (lf 9298122895628379537484) (lf 5167996939) (lf 5167996939)) (node (lf 16711999717) (lf 5534689832924518449166) (lf 16711999717) (lf 16711999717))) (node (node (lf 10805715087) (lf 3391859) (lf 7969849227131725791292) (lf 10805715087)) (node (lf 11879686313) (lf 837764094328520748) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092566125265038) (lf 9298276023513268551766) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211047) (lf 8191210130727875624974) (lf 7584211047) (lf 7584211047))) (node (node (lf 12416393365) (lf 102258474123269) (lf 12416393365) (lf 12416393365)) (node (lf 11511308765289750265880) (lf 963882476215304244) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 122610110881991) (lf 1022418281220735008) (lf 122610110881991) (lf 122610110881991)) (node (lf 974903) (lf 7674692292762348781588) (lf 974903) (lf 974903))) (node (node (lf 29140078338083) (lf 1080966174076698682) (lf 29140078338083) (lf 29140078338083)) (node (lf 104466222612640) (lf 8486511180285328752694) (lf 104466222612640) (lf 104466222612640)) (node (lf 6376054863) (lf 7674512144379207122956) (lf 6376054863) (lf 6376054863)) (node (lf 3277077) (lf 6493974574551758274586) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3260709) (lf 6936804518712649908250) (lf 1597573)) (node (lf 100616656707747) (lf 1026932871938015237) (lf 100616656707747) (lf 100616656707747)) (node (lf 97926681079912863791333380) (lf 8265069188806141919290) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738332016672) (lf 7305604284502109274124) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 10403029131) (lf 3244369) (lf 8191147092427720228900) (lf 10403029131)) (node (lf 130303739076749) (lf 1035953265466703877) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027432139) (lf 8855401038958056620110) (lf 14027432139) (lf 14027432139)) (node (lf 909421) (lf 7674521152677973508110) (lf 909421) (lf 909421))) (node (node (lf 14161207443) (lf 3408255) (lf 8191291226307494019142) (lf 14161207443)) (node (lf 31339638464533) (lf 963864884029325356) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353741) (lf 1022398488668962828) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367919390896) (lf 6493947549655459119124) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 4093812749) (lf 131950321729588) (lf 4093812749) (lf 4093812749)) (node (lf 105015911211163) (lf 136347495596084) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426882133) (lf 1022424879901212728) (lf 66526426882133) (lf 66526426882133)) (node (lf 1121531563521802424) (lf 7305604289999667413014) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1155205) (lf 3375413) (lf 7674737332057157451802) (lf 1155205)) (node (lf 12416524455) (lf 1035941170838618117) (lf 12416524455) (lf 12416524455)) (node (lf 118211393151171) (lf 9298122885732774887482) (lf 118211393151171) (lf 118211393151171)) (node (lf 1876195) (lf 7231862344203410636812) (lf 1876195) (lf 1876195))) (node (node (lf 5167751181) (lf 3211609) (lf 7969849215037097885734) (lf 5167751181)) (node (lf 16040468623) (lf 1135039056419192944) (lf 16040468623) (lf 16040468623)) (node (lf 1695823) (lf 1117010363385823316) (lf 1695823) (lf 1695823)) (node (lf 1958059) (lf 6936696425724523053070) (lf 1958059) (lf 1958059))) (node (node (lf 5838675991) (lf 837764097751072812) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123407855654) (lf 9298167914032467279916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134467) (lf 1022407285298987028) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 7674566191972782178324) (lf 2023635) (lf 2023635))) (node (node (lf 4228079639) (lf 1026920779524898870) (lf 4228079639) (lf 4228079639)) (node (lf 8389107757) (lf 1117024657037197364) (lf 8389107757) (lf 8389107757)) (node (lf 136903762043033) (lf 1022435875822960708) (lf 136903762043033) (lf 136903762043033)) (node (lf 8389599345) (lf 8191093041535610290198) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 335879) (lf 3359035) (lf 7010555469509138186272) (lf 335879)) (node (lf 1400995) (lf 126450682986501) (lf 1400995) (lf 1400995)) (node (lf 13490512069) (lf 9150512914241415659596) (lf 13490512069) (lf 13490512069)) (node (lf 9003074083391570215076) (lf 8191201122429109239820) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1187857) (lf 3408231) (lf 8191246178216592326704) (lf 1187857)) (node (lf 1369155862660481064) (lf 1080958476085526572) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 131406606508239) (lf 8412724221582542372950) (lf 131406606508239) (lf 131406606508239)) (node (lf 16175177957) (lf 7010591488410552565774) (lf 16175177957) (lf 16175177957))) (node (node (lf 5972893719) (lf 1035922479140667397) (lf 5972893719) (lf 5972893719)) (node (lf 9076653869361651925158) (lf 1116992771199516724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 1022424877619511318) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 7010555462912068419604) (lf 7852433461) (lf 7852433461))) (node (node (lf 15100813465) (lf 102263641767994) (lf 15100813465) (lf 15100813465)) (node (lf 12819341497) (lf 8855364996966898057270) (lf 12819341497) (lf 12819341497)) (node (lf 122059885199514) (lf 7674485122781442850828) (lf 122059885199514) (lf 122059885199514)) (node (lf 3260681) (lf 8191201127926667378710) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1187973) (lf 3211591) (lf 7674701306558673305632) (lf 1187973)) (node (lf 90673421238057828838834188) (lf 1080981567373705302) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1679563) (lf 9298167931624653324364) (lf 1679563) (lf 1679563)) (node (lf 16175128745) (lf 6789068429939049660430) (lf 16175128745) (lf 16175128745))) (node (node (lf 11879456909) (lf 3539315) (lf 8191237177614407335996) (lf 11879456909)) (node (lf 16174686377) (lf 8486340038001930223660) (lf 16174686377) (lf 16174686377)) (node (lf 62127843434573) (lf 9298185957018279116896) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449927759) (lf 8191291195521168441358) (lf 7449927759) (lf 7449927759))) (node (node (lf 14564139161) (lf 112159246352436) (lf 14564139161) (lf 14564139161)) (node (lf 16711622839) (lf 1080976068271767604) (lf 16711622839) (lf 16711622839)) (node (lf 135804250415255) (lf 1022424878290599968) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130791) (lf 7305766418486741418004) (lf 16712130791) (lf 16712130791))) (node (node (lf 88253503491431971867082756) (lf 1116994971229945914) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1597507) (lf 8855464076158700388406) (lf 1597507) (lf 1597507)) (node (lf 15101321431) (lf 5903633720499123699724) (lf 15101321431) (lf 15101321431)) (node (lf 3211543) (lf 7231844337501482516506) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 90119) (lf 3391773) (lf 6936714446720102334490) (lf 90119)) (node (lf 774711505958748292) (lf 927853682350473292) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13624729795) (lf 9298239977124063477814) (lf 13624729795) (lf 13624729795)) (node (lf 1843297) (lf 7010438364923710062604) (lf 1843297) (lf 1843297))) (node (node (lf 1384593) (lf 3244363) (lf 8191237162221244547104) (lf 1384593)) (node (lf 103915460059301) (lf 1035951066443415557) (lf 103915460059301) (lf 103915460059301)) (node (lf 1663171) (lf 9150666036628746534988) (lf 1663171) (lf 1663171)) (node (lf 16175112361) (lf 7969660050658608447502) (lf 16175112361) (lf 16175112361))) (node (node (lf 7674638256168252850316) (lf 3187075) (lf 8191327249606954909756) (lf 7674638256168252850316)) (node (lf 3557187619) (lf 918828887621337132) (lf 3557187619) (lf 3557187619)) (node (lf 101553310987325458780586000) (lf 9298240000213807661152) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040911055) (lf 6124994653782087483412) (lf 16040911055) (lf 16040911055))) (node (node (lf 12550627467) (lf 123151745187845) (lf 12550627467) (lf 12550627467)) (node (lf 1116994424628641944) (lf 1008919572671742004) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 122609976533143) (lf 1022418281489170468) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577650871) (lf 8191237155624174780436) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1204363) (lf 3326247) (lf 7231970438291049119770) (lf 1204363)) (node (lf 15503646887) (lf 1117004865827602437) (lf 15503646887) (lf 15503646887)) (node (lf 1026930679425286276) (lf 963872580610719802) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123710025179297) (lf 6125039685380314759180) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 13624270987) (lf 3424597) (lf 7231970443788607258660) (lf 13624270987)) (node (lf 8707709976289488486540) (lf 1135032458745249797) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027432133) (lf 9298167932724164952142) (lf 14027432133) (lf 14027432133)) (node (lf 909387) (lf 6789095451536813932558) (lf 909387) (lf 909387))) (node (node (lf 3556941843) (lf 3277185) (lf 3556941843) (lf 3556941843)) (node (lf 93091568025196665124454420) (lf 1116987273641623596) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8855446076609906966728) (lf 1022421578413490188) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 974931) (lf 7305604288900155785236) (lf 974931) (lf 974931))) (node (node (lf 2214813719) (lf 136348502523956) (lf 2214813719) (lf 2214813719)) (node (lf 855786745484361882) (lf 1135024762163740724) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526963769417) (lf 1022424880169648188) (lf 66526963769417) (lf 66526963769417)) (node (lf 16980484285) (lf 6493974572352735019030) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 122887) (lf 3522869) (lf 6789140497428692369440) (lf 122887)) (node (lf 12416589993) (lf 1117005966346223694) (lf 12416589993) (lf 12416589993)) (node (lf 8486430125394151096454) (lf 9298167921729048674362) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13134604257418382426180) (lf 7010555458514021908492) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 918813498284261508) (lf 3318163) (lf 8191327237512327004198) (lf 918813498284261508)) (node (lf 16040583335) (lf 1135043453861691399) (lf 16040583335) (lf 16040583335)) (node (lf 52232104501263) (lf 1117015860944044116) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941613) (lf 7969714093854136991758) (lf 1941613) (lf 1941613))) (node (node (lf 118209782161559) (lf 94563637493765) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091735) (lf 8855473077860397006892) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972369429) (lf 855765299705135124) (lf 48933972369429) (lf 48933972369429)) (node (lf 1108019663920054450) (lf 6936714443421567451156) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 4228046863) (lf 1116992772206690358) (lf 4228046863) (lf 4228046863)) (node (lf 16980091053) (lf 8264979114614571089974) (lf 16980091053) (lf 16980091053)) (node (lf 1117015867454570648) (lf 1022435876628267088) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3195139) (lf 7010555464011580047382) (lf 3195139) (lf 3195139)))) (node (node (node (lf 598021) (lf 3522875) (lf 7674674284960909033504) (lf 598021)) (node (lf 1417261) (lf 136347495596037) (lf 1417261) (lf 1417261)) (node (lf 14564270277) (lf 1035940071327039564) (lf 14564270277) (lf 14564270277)) (node (lf 16040911047) (lf 8191210129628363997196) (lf 16040911047) (lf 16040911047))) (node (node (lf 2214731789) (lf 3391851) (lf 7969849224932702535736) (lf 2214731789)) (node (lf 1450157) (lf 819749695819005996) (lf 1450157) (lf 1450157)) (node (lf 122609439662223) (lf 8855464093750886432854) (lf 122609439662223) (lf 122609439662223)) (node (lf 15906676941) (lf 7305757407988951777294) (lf 15906676941) (lf 15906676941))) (node (node (lf 5972959257) (lf 1116987274514333740) (lf 5972959257) (lf 5972959257)) (node (lf 1515577) (lf 1026922976333217844) (lf 1515577) (lf 1515577)) (node (lf 52232641372183) (lf 1022439171270885398) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023543) (lf 7231952420594004721684) (lf 2023543) (lf 2023543))) (node (node (lf 11208532131) (lf 1008908580172857402) (lf 11208532131) (lf 11208532131)) (node (lf 12819243169) (lf 1116992771199762486) (lf 12819243169) (lf 12819243169)) (node (lf 16913268940) (lf 6051198665889813790732) (lf 16913268940) (lf 16913268940)) (node (lf 3244301) (lf 7674728322658879438870) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548875) (lf 3522845) (lf 7010510430214329516058) (lf 548875)) (node (lf 1026915284316102788) (lf 963882476215304197) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 42336097181763) (lf 8265060181606887161914) (lf 42336097181763) (lf 42336097181763)) (node (lf 6510338129) (lf 5903651734897633214476) (lf 6510338129) (lf 6510338129))) (node (node (lf 1646761) (lf 3457357) (lf 7969930276531855818784) (lf 1646761)) (node (lf 97318390243469) (lf 1117015860944044037) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 1008919572671791182) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712081577) (lf 6124994650483552600078) (lf 16712081577) (lf 16712081577))) (node (node (lf 1812127763) (lf 3416479) (lf 8191246185913173721150) (lf 1812127763)) (node (lf 12282388643) (lf 8486421102795223040044) (lf 12282388643) (lf 12282388643)) (node (lf 123709085573325) (lf 9150666049822886068324) (lf 123709085573325) (lf 123709085573325)) (node (lf 7583965233) (lf 7305586274501646270484) (lf 7583965233) (lf 7583965233))) (node (node (lf 4093911067) (lf 125351036878853) (lf 4093911067) (lf 4093911067)) (node (lf 11584834534455803985946) (lf 1117005965339246644) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 8191327264458147414166) (lf 846767996055027750) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130777) (lf 5903651740395191353366) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 1597587) (lf 3506477) (lf 8191201130125690634266) (lf 1597587)) (node (lf 3288670247) (lf 1135019265344110668) (lf 3288670247) (lf 3288670247)) (node (lf 56630687948871) (lf 1080966172667183162) (lf 56630687948871) (lf 56630687948871)) (node (lf 15101206689) (lf 7010483400919983849484) (lf 15101206689) (lf 15101206689))) (node (node (lf 1155085) (lf 3359063) (lf 7969849213937586257956) (lf 1155085)) (node (lf 12819243179) (lf 1117019159478976517) (lf 12819243179) (lf 12819243179)) (node (lf 14027432077) (lf 8855473096552094679118) (lf 14027432077) (lf 14027432077)) (node (lf 13355938164704931299370) (lf 7305604285601620901902) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 5704687637) (lf 94566925893676) (lf 5704687637) (lf 5704687637)) (node (lf 34638441930791) (lf 8855401020266358947884) (lf 34638441930791) (lf 34638441930791)) (node (lf 8855446076609906933904) (lf 1022401787338113038) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 679987) (lf 6051252713483388846100) (lf 679987) (lf 679987))) (node (node (lf 2214780943) (lf 918834384642424837) (lf 2214780943) (lf 2214780943)) (node (lf 68723570860085) (lf 1117015860944044084) (lf 68723570860085) (lf 68723570860085)) (node (lf 103972048106303450790821912) (lf 999902478013808700) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1720439936224313406) (lf 7231844335302459260950) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 1171591) (lf 3506487) (lf 8191093047033168429088) (lf 1171591)) (node (lf 3959791659) (lf 117656670355540) (lf 3959791659) (lf 3959791659)) (node (lf 1646665) (lf 8855473085556978401338) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 6936804511016068513804) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 3514795) (lf 7305757426680649449520) (lf 1171471)) (node (lf 1071961176731369638) (lf 918828887084269612) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 100949364644899552838074382) (lf 1117018059967332436) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584194605) (lf 8191093037137563779086) (lf 7584194605) (lf 7584194605))) (node (node (lf 7896026202252887867526) (lf 963864887183458348) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642841239) (lf 837769590141796404) (lf 105015642841239) (lf 105015642841239)) (node (lf 64327403610133) (lf 972858890016981012) (lf 64327403610133) (lf 64327403610133)) (node (lf 8121131093) (lf 8191093040436098662420) (lf 8121131093) (lf 8121131093))) (node (node (lf 10551960982613844508694) (lf 918836583665713157) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 4228341815) (lf 9150422830154240180278) (lf 4228341815) (lf 4228341815)) (node (lf 1827027) (lf 5534662810227242549260) (lf 1827027) (lf 1827027)) (node (lf 3416479) (lf 7969822184643240591382) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598057) (lf 3178821) (lf 7231970441589584003104) (lf 598057)) (node (lf 26941055082509) (lf 1008923973335646294) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777865) (lf 8265105227498765598796) (lf 1777865) (lf 1777865)) (node (lf 15503777959) (lf 8191246158425383026700) (lf 15503777959) (lf 15503777959))) (node (node (lf 5436088337) (lf 3457393) (lf 8191291218610912624696) (lf 5436088337)) (node (lf 1450129) (lf 9150404810258172526636) (lf 1450129) (lf 1450129)) (node (lf 8191291231262545068174) (lf 9298194958719975735382) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906480301) (lf 7305766415188206534670) (lf 15906480301) (lf 15906480301))) (node (node (lf 12416393367) (lf 1135001673023848492) (lf 12416393367) (lf 12416393367)) (node (lf 66524279119913) (lf 1135009369000722484) (lf 66524279119913) (lf 66524279119913)) (node (lf 103367511432038389123694614) (lf 1022424877887946778) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147447) (lf 7010609506107596963860) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013887651) (lf 1035930177802911802) (lf 12013887651) (lf 12013887651)) (node (lf 12416589985) (lf 8855401025763917086774) (lf 12416589985) (lf 12416589985)) (node (lf 6510338127) (lf 6936642381429482881036) (lf 6510338127) (lf 6510338127)) (node (lf 3244303) (lf 8191327228716233981974) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 7305703371390492999706) (lf 1138821)) (node (lf 10847144904496058220550) (lf 1008918475643289676) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 55530505183301) (lf 9150503897146556252218) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332287299617) (lf 6789095450437302304780) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1812045835) (lf 3457359) (lf 6789194542823244169252) (lf 1812045835)) (node (lf 130304007577741) (lf 1135030259721961477) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249124497688531386380) (lf 1117005965339295822) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1117019166727536808) (lf 7010438366023221690382) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 14161191059) (lf 3539325) (lf 7674737355146901635140) (lf 14161191059)) (node (lf 837769598262853778) (lf 8265069181109560524844) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709085573265) (lf 9298240003512342544486) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175177937) (lf 5903651739295679725588) (lf 16175177937) (lf 16175177937))) (node (node (lf 2214764557) (lf 126452763508788) (lf 2214764557) (lf 2214764557)) (node (lf 103916399648923) (lf 125351037141044) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076798001593970114710) (lf 1022424879364341808) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114361) (lf 6936669408524805292054) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 172037) (lf 3244337) (lf 7969849208440028119066) (lf 172037)) (node (lf 3825606697) (lf 1008919575289135182) (lf 3825606697) (lf 3825606697)) (node (lf 98531217821735768226848774) (lf 8486466146488078221370) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 843875) (lf 8191075021639542636556) (lf 843875) (lf 843875))) (node (node (lf 42334217674763) (lf 3490135) (lf 7674674288259443916838) (lf 42334217674763)) (node (lf 16040468647) (lf 1117024657909678192) (lf 16040468647) (lf 16040468647)) (node (lf 130305886822541) (lf 1008923970718318676) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941675) (lf 6051252710184853962766) (lf 1941675) (lf 1941675))) (node (node (lf 10000416900) (lf 819749699241558060) (lf 10000416900) (lf 10000416900)) (node (lf 34638307680295) (lf 8486511174787770613804) (lf 34638307680295) (lf 34638307680295)) (node (lf 5704933443) (lf 1022439170734014478) (lf 5704933443) (lf 5704933443)) (node (lf 2007251) (lf 6936696429023057936404) (lf 2007251) (lf 2007251))) (node (node (lf 6375612431) (lf 100064618512438) (lf 6375612431) (lf 6375612431)) (node (lf 4094074925) (lf 1117018059967332404) (lf 4094074925) (lf 4094074925)) (node (lf 136904298930391) (lf 1022435875420307518) (lf 136904298930391) (lf 136904298930391)) (node (lf 991345) (lf 8191075027137100775446) (lf 991345) (lf 991345)))) (node (node (node (lf 57349) (lf 3227961) (lf 8191102054232423186464) (lf 57349)) (node (lf 11611234467) (lf 123154362794068) (lf 11611234467) (lf 11611234467)) (node (lf 5436416069) (lf 9298239979323086733370) (lf 5436416069) (lf 5436416069)) (node (lf 16443547813) (lf 7231970430594467725324) (lf 16443547813) (lf 16443547813))) (node (node (lf 13892722831) (lf 3506533) (lf 7969849220534656024624) (lf 13892722831)) (node (lf 1071961176328683662) (lf 1008900880973856812) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 122609573945543) (lf 1117024657037197396) (lf 122609573945543) (lf 122609573945543)) (node (lf 8389501005) (lf 7674638246268285353998) (lf 8389501005) (lf 8389501005))) (node (node (lf 1677910037) (lf 1026915281966759980) (lf 1677910037) (lf 1677910037)) (node (lf 135802505322647) (lf 1008906378532012084) (lf 135802505322647) (lf 135802505322647)) (node (lf 102762974708232082422267924) (lf 1022405086409916438) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8389566517) (lf 8191102047635353419796) (lf 8389566517) (lf 8389566517))) (node (node (lf 270361) (lf 927843786880041018) (lf 270361) (lf 270361)) (node (lf 1564859) (lf 8855355989767643299894) (lf 1564859) (lf 1564859)) (node (lf 1663131) (lf 6789041407241773760524) (lf 1663131) (lf 1663131)) (node (lf 3178761) (lf 7305757412386998288406) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1253511) (lf 3293509) (lf 8191201133424225517600) (lf 1253511)) (node (lf 90671650296583557193433100) (lf 1080981565829988357) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12175202411205714526218) (lf 8412724216084984234060) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15504023721) (lf 5682263785514463297550) (lf 15504023721) (lf 15504023721))) (node (node (lf 11879456911) (lf 3424627) (lf 8191210156016643063868) (lf 11879456911)) (node (lf 11879686289) (lf 7896044227642150830124) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092016033906830) (lf 8486529217773582450784) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 925807) (lf 7674728318260832927758) (lf 925807) (lf 925807))) (node (node (lf 14563877013) (lf 102263507337268) (lf 14563877013) (lf 14563877013)) (node (lf 11511308765289616048152) (lf 1008918473160097844) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610110881943) (lf 846764697520144416) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798679) (lf 7969840197942238478356) (lf 7986798679) (lf 7986798679))) (node (node (lf 55528894275619) (lf 1080966172666970119) (lf 55528894275619) (lf 55528894275619)) (node (lf 104466222547104) (lf 8855446061760190873654) (lf 104466222547104) (lf 104466222547104)) (node (lf 6376054863) (lf 7969660049559096819724) (lf 6376054863) (lf 6376054863)) (node (lf 3293461) (lf 6789122479731647971354) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138823) (lf 3309861) (lf 7010591495007622332442) (lf 1138823)) (node (lf 12282306727) (lf 1026932874152804428) (lf 12282306727) (lf 12282306727)) (node (lf 97926681115941660810297348) (lf 8486430117691059191866) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321433) (lf 7674539165976971395084) (lf 15101321433) (lf 15101321433))) (node (node (lf 11476770955) (lf 3260753) (lf 6936804524210208047140) (lf 11476770955)) (node (lf 130304812884109) (lf 1035953267547095140) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724082829) (lf 9150548944137946316878) (lf 114912724082829) (lf 114912724082829)) (node (lf 893027) (lf 7969669057857863204878) (lf 893027) (lf 893027))) (node (node (lf 12013756563) (lf 3441023) (lf 8191327255104513048646) (lf 12013756563)) (node (lf 33538661720085) (lf 1008900880974118956) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709085556881) (lf 1022401787203895308) (lf 123709085556881) (lf 123709085556881)) (node (lf 958563) (lf 6789095454835348815892) (lf 958563) (lf 958563))) (node (node (lf 1279055281669750804) (lf 131948911951879) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 855787295844221098) (lf 138546787287092) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332287348809) (lf 1022439173552586808) (lf 53332287348809) (lf 53332287348809)) (node (lf 2072701) (lf 7674539171474529533974) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1220741) (lf 3391797) (lf 8191246166121964421146) (lf 1220741)) (node (lf 1384615) (lf 1080977167783411717) (lf 1384615) (lf 1384615)) (node (lf 127007486173379) (lf 8412724206189379584058) (lf 127007486173379) (lf 127007486173379)) (node (lf 1892579) (lf 8191093036038052151308) (lf 1892579) (lf 1892579))) (node (node (lf 81000834017446539126980612) (lf 3227993) (lf 8191210143922015158310) (lf 81000834017446539126980612)) (node (lf 12819194023) (lf 1135039055815114759) (lf 12819194023) (lf 12819194023)) (node (lf 52232238784583) (lf 1135024762163740756) (lf 52232238784583) (lf 52232238784583)) (node (lf 1859787) (lf 7010483402019495477262) (lf 1859787) (lf 1859787))) (node (node (lf 5838921751) (lf 918828887084204037) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730989123407855638) (lf 8486529189186280128556) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134419) (lf 792714904921833492) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 7969714097152671875092) (lf 2023603) (lf 2023603))) (node (node (lf 6375563287) (lf 1080963973643681797) (lf 6375563287) (lf 6375563287)) (node (lf 11658900734477227950124) (lf 1135039055815114804) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 136904298930377) (lf 1022439174357893188) (lf 136904298930377) (lf 136904298930377)) (node (lf 8389599329) (lf 6936723451720333836310) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 598023) (lf 3391803) (lf 7674638256163890004000) (lf 598023)) (node (lf 1532075) (lf 126452763508820) (lf 1532075) (lf 1532075)) (node (lf 14027399367) (lf 9298086866831360507980) (lf 14027399367) (lf 14027399367)) (node (lf 1892455) (lf 7231979437793722482700) (lf 1892455) (lf 1892455))) (node (node (lf 1140973581) (lf 3424615) (lf 7010609525898806263864) (lf 1140973581)) (node (lf 11216124826914660876304) (lf 1116987273641361452) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122609573945487) (lf 8855446079352376918102) (lf 122609573945487) (lf 122609573945487)) (node (lf 16980517101) (lf 7305739393590442262542) (lf 16980517101) (lf 16980517101))) (node (node (lf 2214797333) (lf 1035922481221517356) (lf 2214797333) (lf 2214797333)) (node (lf 9076653869361651925142) (lf 1135007169977434164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232775721031) (lf 1022425977131155478) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980582645) (lf 7231916391796985692180) (lf 16980582645) (lf 16980582645))) (node (node (lf 15100813457) (lf 963872583764852794) (lf 15100813457) (lf 15100813457)) (node (lf 12819341489) (lf 9150512902146787754038) (lf 12819341489) (lf 12819341489)) (node (lf 1843405) (lf 8190993956846249820172) (lf 1843405) (lf 1843405)) (node (lf 3293449) (lf 7305766419586253045782) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1253509) (lf 3227975) (lf 7969849211738563002400) (lf 1253509)) (node (lf 90673421238059478307602444) (lf 1135024762163740677) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13758980235) (lf 8486529206778466173004) (lf 13758980235) (lf 13758980235)) (node (lf 16711999689) (lf 6936642382528994508814) (lf 16711999689) (lf 16711999689))) (node (node (lf 14026940557) (lf 3252619) (lf 7969885255928744820796) (lf 14026940557)) (node (lf 16174686353) (lf 8855274919476792344620) (lf 16174686353) (lf 16174686353)) (node (lf 62128917192783) (lf 8855473106447699329120) (lf 62128917192783) (lf 62128917192783)) (node (lf 909391) (lf 8191327224318187470862) (lf 909391) (lf 909391))) (node (node (lf 7969822190145161576596) (lf 113258623778868) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 136901614297257) (lf 1117004865827602484) (lf 136901614297257) (lf 136901614297257)) (node (lf 122609976631495) (lf 1022425977802244128) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130775) (lf 7674701299961603538964) (lf 16712130775) (lf 16712130775))) (node (node (lf 88255274378863047984037892) (lf 1135009369000722437) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4765294659) (lf 9150611981338590085174) (lf 4765294659) (lf 4765294659)) (node (lf 15101321423) (lf 6051207673089068548108) (lf 15101321423) (lf 15101321423)) (node (lf 3277079) (lf 7305631313796454940698) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 286727) (lf 3440925) (lf 7010501423015074758682) (lf 286727)) (node (lf 8412490009117514285188) (lf 927853682484691020) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14161600707) (lf 9298276005921082507318) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018385) (lf 7674521151578461880332) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1646737) (lf 3375437) (lf 7674737335355692335136) (lf 1646737)) (node (lf 95119232770189) (lf 1035951068658057312) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663115) (lf 9298239989218691383372) (lf 1663115) (lf 1663115)) (node (lf 16711983305) (lf 8191020979543525720078) (lf 16711983305) (lf 16711983305))) (node (node (lf 1204243) (lf 3219847) (lf 7969876249829001691198) (lf 1204243)) (node (lf 3557187603) (lf 7896125292435443646508) (lf 3557187603) (lf 3557187603)) (node (lf 101553901350691461298487312) (lf 9298276029010826690656) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1958119) (lf 6789077440436839301140) (lf 1958119) (lf 1958119))) (node (node (lf 102264984453258) (lf 123154228576308) (lf 102264984453258) (lf 102264984453258)) (node (lf 1531963) (lf 1026933971449659444) (lf 1531963) (lf 1531963)) (node (lf 135804653068439) (lf 846766896543399972) (lf 135804653068439) (lf 135804653068439)) (node (lf 2039929) (lf 8191246162823429537812) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335435) (lf 3375405) (lf 7305757414586021543962) (lf 1335435)) (node (lf 8486322021408760414342) (lf 1117004866700378188) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1026932878448541828) (lf 1008908577555513402) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123710025113761) (lf 6493974566855176880140) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 11476885643) (lf 3473749) (lf 7674692301558441803812) (lf 11476885643)) (node (lf 8707709974640019669132) (lf 1135032459349426276) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323589) (lf 8486529207877977800782) (lf 130306155323589) (lf 130306155323589)) (node (lf 909355) (lf 6936669404126758780942) (lf 909355) (lf 909355))) (node (node (lf 5704425491) (lf 112159246352389) (lf 5704425491) (lf 5704425491)) (node (lf 93091568025198314593222676) (lf 1135001672419541036) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8265082710607389065360) (lf 1022424876948422668) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974899) (lf 7674539170375017906196) (lf 974899) (lf 974899))) (node (node (lf 2214813711) (lf 138546787024901) (lf 2214813711) (lf 2214813711)) (node (lf 1548349) (lf 1026943867054456884) (lf 1548349) (lf 1548349)) (node (lf 103972048137830297584173128) (lf 891816086956720188) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 139104597409980) (lf 6789122477532624715798) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 188423) (lf 3359031) (lf 6936714450018637217824) (lf 188423)) (node (lf 1450153) (lf 1135020364117164037) (lf 1450153) (lf 1450153)) (node (lf 8486466154191170060422) (lf 8486529196882861523002) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13134604257418382426148) (lf 7231916387398939181068) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 7527046280383705464964) (lf 3440993) (lf 6936804530807277813808) (lf 7527046280383705464964)) (node (lf 16040386703) (lf 1135043454599921784) (lf 16040386703) (lf 16040386703)) (node (lf 100949364644900102929465414) (lf 1135030259721961556) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194661) (lf 8191075022739054264334) (lf 7584194661) (lf 7584194661))) (node (node (lf 118209782145171) (lf 94566926155820) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107859607) (lf 9150666019036560490540) (lf 101717107859607) (lf 101717107859607)) (node (lf 46734814781461) (lf 1022421578950361108) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 7010501419716539875348) (lf 2007157) (lf 2007157))) (node (node (lf 6375530511) (lf 1135007169977434117) (lf 6375530511) (lf 6375530511)) (node (lf 138551150198956) (lf 8412553067204515938358) (lf 138551150198956) (lf 138551150198956)) (node (lf 1117012018962432152) (lf 1022439175163199568) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3227907) (lf 8191147084731138834454) (lf 3227907) (lf 3227907)))) (node (node (node (lf 598033) (lf 3309885) (lf 7969822190140798730272) (lf 598033)) (node (lf 26941055131685) (lf 136348368306260) (lf 26941055131685) (lf 26941055131685)) (node (lf 1646789) (lf 1080976068271833164) (lf 1646789) (lf 1646789)) (node (lf 16040911015) (lf 7674728317161321299980) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288473613) (lf 3457387) (lf 8191210153817619808312) (lf 3288473613)) (node (lf 11879686289) (lf 8264961094718503436332) (lf 11879686289) (lf 11879686289)) (node (lf 131405532684431) (lf 9150611998930776129622) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906676909) (lf 7674692289463813898254) (lf 15906676909) (lf 15906676909))) (node (node (lf 5973155865) (lf 1116987273641295879) (lf 5973155865) (lf 5973155865)) (node (lf 31339772813353) (lf 1035930175722176564) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038939215151174) (lf 1022405086678351898) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 991351) (lf 7674674278363839266836) (lf 991351) (lf 991351))) (node (node (lf 11476967587) (lf 1026922976333217797) (lf 11476967587) (lf 11476967587)) (node (lf 12685090993) (lf 1135007169977679926) (lf 12685090993) (lf 12685090993)) (node (lf 1826911) (lf 6124985642184786214924) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 8191237156723686408214) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 286739) (lf 3408159) (lf 8191102050933888303130) (lf 286739)) (node (lf 1368103) (lf 963882479369502796) (lf 1368103) (lf 1368103)) (node (lf 55530236715075) (lf 8412634134196832010298) (lf 55530236715075) (lf 55530236715075)) (node (lf 53332689952801) (lf 6051225687487578062860) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7379454317793767374980) (lf 3490125) (lf 8191291205416773091360) (lf 7379454317793767374980)) (node (lf 130304007577765) (lf 1117015861816655968) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124497688531386436) (lf 1026933971449708622) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1117024664420122824) (lf 6493929531958414721038) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 10134659219) (lf 3441021) (lf 7969930293024530235454) (lf 10134659219)) (node (lf 12282388627) (lf 8855355984270085161004) (lf 12282388627) (lf 12282388627)) (node (lf 132505178595533) (lf 9298240002412830916708) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488510795824) (lf 7674521155976508391444) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812111373) (lf 125353251864628) (lf 1812111373) (lf 1812111373)) (node (lf 11584825526706189451290) (lf 1135020364117164084) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 9076798002144061571222) (lf 1022424878693253158) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130745) (lf 6125012669280108625942) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1597603) (lf 3522861) (lf 7231979445490303877146) (lf 1597603)) (node (lf 3825541159) (lf 113258623828046) (lf 3825541159) (lf 3825541159)) (node (lf 98530627489893313900199942) (lf 1116994970223018042) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709622460577) (lf 7231844329804901122060) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1140957195) (lf 3408215) (lf 8191210142822503530532) (lf 1140957195)) (node (lf 11879669903) (lf 1135033558256893957) (lf 11879669903) (lf 11879669903)) (node (lf 130306155323533) (lf 9150666037728258162766) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958125) (lf 7674539167076483022862) (lf 1958125) (lf 1958125))) (node (node (lf 83418980840614172431630340) (lf 94567060111404) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638441930775) (lf 9150548925446248644652) (lf 34638441930775) (lf 34638441930775)) (node (lf 8855446076609772716176) (lf 1022405085873045518) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13651122103079349665842) (lf 6125039689778361270292) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 4228128791) (lf 918834388467810358) (lf 4228128791) (lf 4228128791)) (node (lf 4094124077) (lf 1135030259721961524) (lf 4094124077) (lf 4094124077)) (node (lf 103972048137830297584074776) (lf 1022439173821022268) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1024121) (lf 7305631311597431685142) (lf 1024121) (lf 1024121)))) (node (node (node (lf 1237127) (lf 3522871) (lf 6789149504627947126816) (lf 1237127)) (node (lf 3959775267) (lf 117656804573268) (lf 3959775267) (lf 3959775267)) (node (lf 4899528773) (lf 9150620990736868098106) (lf 4899528773) (lf 4899528773)) (node (lf 15906676933) (lf 7010591487311040937996) (lf 15906676933) (lf 15906676933))) (node (node (lf 5301739535) (lf 3375461) (lf 7674692308155511570480) (lf 5301739535)) (node (lf 1071953479747289230) (lf 927836086473228332) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 114912858300615) (lf 1135032458745249876) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389501029) (lf 6936723447322287325198) (lf 8389501029) (lf 8389501029))) (node (node (lf 963870386017198214) (lf 1008900880973791237) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 100617327796375) (lf 918834384642424884) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544308436063486623812) (lf 999880487781253140) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121131061) (lf 6789149498030877360148) (lf 8121131061) (lf 8121131061))) (node (node (lf 10551960982613844508686) (lf 918836587491065914) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 516155) (lf 9297996782744185028662) (lf 516155) (lf 516155)) (node (lf 1827019) (lf 5682236762817187397644) (lf 1827019) (lf 1827019)) (node (lf 3449251) (lf 8191183113528157863958) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79791760605869320014184452) (lf 3195205) (lf 7305757417884556427296) (lf 79791760605869320014184452)) (node (lf 33538393350157) (lf 1026938369496236037) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302231115) (lf 8855401037858544992332) (lf 5302231115) (lf 5302231115)) (node (lf 9076870067985174806694) (lf 8191291194421656813580) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436219409) (lf 3482023) (lf 7231979464182001549372) (lf 5436219409)) (node (lf 1974449) (lf 9297978762848117375020) (lf 1974449) (lf 1974449)) (node (lf 8781587041621250719886) (lf 9150666042126304673878) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9298240007367613317292) (lf 7674701296663068655630) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14563877015) (lf 1135001673158066220) (lf 14563877015) (lf 14563877015)) (node (lf 11511025036863824265240) (lf 927853678659469364) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311441748167) (lf 1022439171539320858) (lf 119311441748167) (lf 119311441748167)) (node (lf 974951) (lf 7231970434992514236436) (lf 974951) (lf 974951))) (node (node (lf 8338730055520019054755) (lf 1035930177937129530) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 855787295642878112) (lf 9298122883533751631926) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 6510338127) (lf 7010429357724455305228) (lf 6510338127) (lf 6510338127)) (node (lf 3178773) (lf 6051252716781923729434) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 7674638252865355120666) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 1008918473160097799) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 55531042086981) (lf 9298077849736501100602) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510288929) (lf 6936669403027247153164) (lf 6510288929) (lf 6510288929))) (node (node (lf 1812062219) (lf 3490127) (lf 6936768495413189017636) (lf 1812062219)) (node (lf 103915460010125) (lf 1135030260326170720) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124496039062568972) (lf 1135020364117213262) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1117024664419893416) (lf 7231799294908138962958) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 10403111059) (lf 3359103) (lf 8191246189211708604484) (lf 10403111059)) (node (lf 33538930286629) (lf 8855364991469339918380) (lf 33538930286629) (lf 33538930286629)) (node (lf 132505178595473) (lf 9298276032309361573990) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507057660081) (lf 6051225691885624573972) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 4093911061) (lf 126452897726516) (lf 4093911061) (lf 4093911061)) (node (lf 103916399583387) (lf 126450682986548) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777753) (lf 846777891659677752) (lf 1777753) (lf 1777753)) (node (lf 136905641107641) (lf 7010456384819777716246) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 303109) (lf 3260721) (lf 8191210137324945391642) (lf 303109)) (node (lf 11342766245) (lf 1026933971449659397) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821735768159698950) (lf 8855401027962940342330) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811075) (lf 6936714439023520940044) (lf 811075) (lf 811075))) (node (node (lf 3020038157) (lf 3539287) (lf 7010609516003201613862) (lf 3020038157)) (node (lf 12819243151) (lf 1117024658043895920) (lf 12819243151) (lf 12819243151)) (node (lf 15906480269) (lf 1026938369496236116) (lf 15906480269) (lf 15906480269)) (node (lf 1958115) (lf 6493974567954688507918) (lf 1958115) (lf 1958115))) (node (node (lf 10201768068) (lf 837764092583575557) (lf 10201768068) (lf 10201768068)) (node (lf 34638307680279) (lf 8855446056262632734764) (lf 34638307680279) (lf 34638307680279)) (node (lf 5704933395) (lf 1022401787740766228) (lf 5704933395) (lf 5704933395)) (node (lf 2007219) (lf 7010483405318030360596) (lf 2007219) (lf 2007219))) (node (node (lf 6375858209) (lf 1008906381149601846) (lf 6375858209) (lf 6375858209)) (node (lf 68723570810925) (lf 1080990361923141684) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709622509721) (lf 1022425980218163268) (lf 123709622509721) (lf 123709622509721)) (node (lf 991329) (lf 6936714444521079078934) (lf 991329) (lf 991329)))) (node (node (node (lf 139271) (lf 3277113) (lf 6789194540624220913696) (lf 139271)) (node (lf 12550774955) (lf 125351037140997) (lf 12550774955) (lf 12550774955)) (node (lf 5973286981) (lf 9298276008120105762874) (lf 5973286981) (lf 5973286981)) (node (lf 15369543845) (lf 7674692288364302270476) (lf 15369543845) (lf 15369543845))) (node (node (lf 13892706443) (lf 3539301) (lf 8191210149419573297200) (lf 13892706443)) (node (lf 1450033) (lf 1026915279751774252) (lf 1450033) (lf 1450033)) (node (lf 131405666967751) (lf 1135039055815114836) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389500973) (lf 8191147080333092323342) (lf 8389500973) (lf 8389500973))) (node (node (lf 2214797335) (lf 1026915279751708679) (lf 2214797335) (lf 2214797335)) (node (lf 135801968320663) (lf 1035927976698888244) (lf 135801968320663) (lf 135801968320663)) (node (lf 12544308434414017740820) (lf 846759199962005526) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7852564565) (lf 6789194534027151147028) (lf 7852564565) (lf 7852564565))) (node (node (lf 270353) (lf 102260219002885) (lf 270353) (lf 270353)) (node (lf 1564855) (lf 9150503894947532996662) (lf 1564855) (lf 1564855)) (node (lf 14967005339) (lf 6936615359831718608908) (lf 14967005339) (lf 14967005339)) (node (lf 3211529) (lf 7674692293861860409366) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1384583) (lf 3342661) (lf 7231979448788838760480) (lf 1384583)) (node (lf 90673421184014633310388236) (lf 1080981567239487574) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13893214411) (lf 8855446073854818779212) (lf 13893214411) (lf 13893214411)) (node (lf 16712081639) (lf 5903624714399380570126) (lf 16712081639) (lf 16712081639))) (node (node (lf 14026940559) (lf 3473779) (lf 7674728343549600366652) (lf 14026940559)) (node (lf 16174686381) (lf 8264979109117012951084) (lf 16174686381) (lf 16174686381)) (node (lf 1712209) (lf 8855464099248444571744) (lf 1712209) (lf 1712209)) (node (lf 7584211023) (lf 7674737325460087685134) (lf 7584211023) (lf 7584211023))) (node (node (lf 12416458905) (lf 112155286732805) (lf 12416458905) (lf 12416458905)) (node (lf 12416639145) (lf 1026932871938015284) (lf 12416639145) (lf 12416639145)) (node (lf 135804250415303) (lf 1022420480244023328) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798647) (lf 8191201126827155750932) (lf 7986798647) (lf 7986798647))) (node (node (lf 55528894308389) (lf 1080966174210916410) (lf 55528894308389) (lf 55528894308389)) (node (lf 104465954111648) (lf 9150593966940080570422) (lf 104465954111648) (lf 104465954111648)) (node (lf 778327) (lf 8191020978444014092300) (lf 778327) (lf 778327)) (node (lf 3326229) (lf 6936696432321592819738) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 7674674281662374150170) (lf 1204359)) (node (lf 12282290339) (lf 1035940071326973957) (lf 12282290339) (lf 12282290339)) (node (lf 97926681115943860034904068) (lf 8855364999165921312826) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15101321425) (lf 7969687071156861091852) (lf 15101321425) (lf 15101321425))) (node (node (lf 13624254603) (lf 3342673) (lf 7010591500505180471332) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 1080989263820882020) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980293) (lf 9298122896727891165262) (lf 13758980293) (lf 13758980293)) (node (lf 893003) (lf 8191029986742780477454) (lf 893003) (lf 893003))) (node (node (lf 14161240211) (lf 3473791) (lf 8191327260602071187536) (lf 14161240211)) (node (lf 93091568025198314593337380) (lf 1026915279752036396) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132505178579089) (lf 1022405085738827788) (lf 132505178579089) (lf 132505178579089)) (node (lf 958547) (lf 6936669407425293664276) (lf 958547) (lf 958547))) (node (node (lf 1279055281669750796) (lf 131950455947316) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 855787295844221082) (lf 1008923970718318644) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66526963769431) (lf 855787289937690684) (lf 66526963769431) (lf 66526963769431)) (node (lf 1711436585663037500) (lf 7969687076654419230742) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1351813) (lf 3424565) (lf 8191291202118238208026) (lf 1351813)) (node (lf 11879653541) (lf 1080977169192976462) (lf 11879653541) (lf 11879653541)) (node (lf 127008023044291) (lf 8486511182484352008250) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859779) (lf 7010510422517748121612) (lf 1859779) (lf 1859779))) (node (node (lf 112711552835723) (lf 3277145) (lf 8191237165519779430438) (lf 112711552835723)) (node (lf 11476983951) (lf 1135039056553410672) (lf 11476983951) (lf 11476983951)) (node (lf 44535523106831) (lf 1026943867054456916) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859755) (lf 7231844330904412749838) (lf 1859755) (lf 1859755))) (node (node (lf 84023517546404981246148614) (lf 918828890909671468) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730988573316399126) (lf 8855464070661142249516) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1728707) (lf 1022418280415428628) (lf 1728707) (lf 1728707)) (node (lf 1859795) (lf 8191075026037589147668) (lf 1859795) (lf 1859795))) (node (node (lf 4228079631) (lf 1080963975053443126) (lf 4228079631) (lf 4228079631)) (node (lf 12685107373) (lf 1135043453861691444) (lf 12685107373) (lf 12685107373)) (node (lf 136904298930329) (lf 1022431477910601798) (lf 136904298930329) (lf 136904298930329)) (node (lf 8389533793) (lf 7305658333195195957270) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 139269) (lf 3440955) (lf 8191147090228696973344) (lf 139269)) (node (lf 1400971) (lf 131948912214021) (lf 1400971) (lf 1400971)) (node (lf 14564270279) (lf 963882476215369804) (lf 14564270279) (lf 14564270279)) (node (lf 13208400242012121219142) (lf 7305766414088694906892) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 2214731791) (lf 3457383) (lf 7674692312553558081592) (lf 2214731791)) (node (lf 1369155862660481040) (lf 1135001672419278892) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 113813078204559) (lf 9150593984532266614870) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175177933) (lf 7674674275065304383502) (lf 16175177933) (lf 16175177933))) (node (node (lf 3825410069) (lf 1080958476085460997) (lf 3825410069) (lf 3825410069)) (node (lf 9076626847213796245654) (lf 918836583665713204) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232775720983) (lf 972859989528608790) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712114405) (lf 8191147083631627206676) (lf 16712114405) (lf 16712114405))) (node (node (lf 123156108083344) (lf 963872583899070522) (lf 123156108083344) (lf 123156108083344)) (node (lf 12819341473) (lf 9298086854736732602422) (lf 12819341473) (lf 12819341473)) (node (lf 2072801) (lf 5534689831825006821388) (lf 2072801) (lf 2072801)) (node (lf 3326217) (lf 7674701301061115166742) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1384581) (lf 3260743) (lf 8191210140623480274976) (lf 1384581)) (node (lf 97318390292645) (lf 1135024762768031830) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198019) (lf 8855464088253328293964) (lf 13893198019) (lf 13893198019)) (node (lf 16711999657) (lf 7010429358823966933006) (lf 16711999657) (lf 16711999657))) (node (node (lf 11879587985) (lf 3408249) (lf 8191246184813662093372) (lf 11879587985)) (node (lf 1466419) (lf 9150422824656682041388) (lf 1466419) (lf 1466419)) (node (lf 62127843418185) (lf 9150621011627589025888) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194343) (lf 5682272796012252938260) (lf 16175194343) (lf 16175194343))) (node (node (lf 1269787) (lf 5637570565) (lf 1269787) (lf 1269787)) (node (lf 136901614297241) (lf 1135019264605519924) (lf 136901614297241) (lf 136901614297241)) (node (lf 122609976631447) (lf 1022431475360464928) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712130743) (lf 7969849205141493235732) (lf 16712130743) (lf 16712130743))) (node (node (lf 88255274414891845003001860) (lf 1135009369605242938) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13356277955) (lf 9298185933928534933558) (lf 13356277955) (lf 13356277955)) (node (lf 123710025162959) (lf 6124994649384040972300) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293463) (lf 7674566195271317061658) (lf 3293463) (lf 3293463)))))))
set_option maxRecDepth 524288 in
private def p40580 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe7439b87a6a4231b743d351498db202ec8a4520f8176105c24b520d86160f4c1d2520b8d8a1e7c1dd92098f622b743708bbaa40f2e342ff8ba2a40b119c04752038fb601ba42ac8fd10a921664628858a40319b434a48278fa6209a8fec7030e3547de47386ac8cc70f5433151b98dc212048fa47d18e060b32331c9a3134a198c8fb85df177e46e41df8add0dae0e5c1ca83a7030a060c8ec817f0b2617742e985d517362df4064875301761e7c73289130fa2202c0cf81d3035e06cc7058ddd23fa020c07a80f7233e392c73787450e1a1d8c5dd91ff8db61c0c36151fd934a268c06c87090f622eec28982ef0c620fdc8c782cca373268c33191f7030606142c991b921ea177409a8f81032e066c83f8e6503ba03128fbd1f704c6121c2ed874323f547de4d189a523ce47dc8fdc3d5074947de36082612241479e3a18311062647842ed490b8ea62e6a3e6c7cd1215474e12e91e6a38b0974361516ba3be1b0a331d1d30782198a8a2c185090e45148fc4663a3a617845be8b9b0cc6164c4d191690f4e2ed439987370e8e18cc368841723f247dc12b916b074607c42ea864b0d86233c3e989170de2164c8b191c516b547de5be8b9b176a105c5d681d913462b7406480bb23ed47e61318185074547de71a8e6b085247b6043808b03bd1e863d38737225d198e5d691d30f42198a8f4c4410d21474e5df91cb8f662eb28dcc3c923714646380919091971f4446551b984ba0e7418583d116b546ce08b81508cc71ee43d386dd177517162cc85688b83170404585c48b2709741ea91b9073a17e45c685930e0246cc5dd45938b260f548dc83a50bf22e342fb8ba3073a0e9c2f389a5134617c45d68185030647642ef8b9b0d862efc3a986c50f3e24243e988d90cc613ac28991ca8cc710ac2208bb90c6a1dbc37c8663041e474c8f482cc8b2717e42408b8c8b1b164c39d858ca37346e43a185f717460c4c18583110e7a179c4d289a323da17c45d68185006210ec8ce85950b6e05228fac7010d8547ce241847f006147c68e98bbaa3df18d433151ed8bce17e42fb8b8d22522e8a8f5ce65033643d2471c7d311c61ab28f4c2ef1775479e1ea83a0a3cb19c48d151e38152060c8f0c4850061477e23e8479006147761e186eb0541476e46e891ca3b318fc3208030911b23bc44651d78d9a13ec8eac46f017612528e9c7b10f722efc8e8c5df1759473e12e82d0a39b18ec3739190a37b1ec48de48dd920223728e5c7b11775239647286aca3930f148b451c7885a198a459c8df11de22ca8e2c6bb23870f4c1ce51c182de05228dfc5330acd46f63818bbaa377245c48c8886a37317e45c651b78a7216528dad05b1f8a069480951b387821ec45df51b181e603d41fb51af8e0e089a8d6c70722e146ae56d87b115bd46a61b9806f10ae1f6e47587daa34f0c3c3a2811b06b946961ff8444a34700fc11b81e50411030e01d82910185468608a81130e89467e0a487850295027e04f825f0d8504de01e81368d231e0c348519d8e7a1d0c2c5519b8c4e1c6a8ccd19921121144846519988a611648435197807a05cc04745838cda11842c1519583ca0812841c1e5040d1016029840508ee110a840d08108a2113c8415081a10e115484051938dca1b7c349519184ae1b0a8c7c17b08da463a2c1c0510b05463e028823b011d463611a836ea31717643614131822205cc0985189a2ee03148c3c2530dda461623d86c28b07089c01784468afb160c2be8744a307117426a852ca303014c230808ea2ff0e143398208a2fb0444098517ba2ee031437682a0a2f30e4c0c351778076030a8bac833102f241c40b516d80a245b28b8c23722e145ce1f183ed07d243228b8c05103ca089a8b7c051047645b61138019011d21e64828878a2d7095c15382a10746026c07d80c48f9f07e41da87cea2d31b8c3b087a6a2cf0e041c1808ea2cb0dec1eb83f2a2c71dcc1e887aca2c311ac047515f8ea61dc4299915da2ba1e7c48487d310b623c41c486a90e5d457634e86a10e5e0e248adc8f51202217a8acc10f0269455e1e7914122621eb23e7c4170eae02ec319864b11a21f3c8aac829111644cc3558496a2a7020c2e148e9911e1ab43e888e8a2a302ec737514f8e1213d28a6c5392252176c8a5c485088914ae48c885a84370c341bb821b06b5149629280870a55452627c846f0929451e3be879aa28b1d0c2ed5121a242176a8a1c43b006143c68778e53091a43c289ec257077e0e82899c6d9226544b631987590da644b2895c12d0aa5344e3c2874499031edc689912b0f6634543ae87a70d6a1b8c3758c810fa6216c5a29141227a31328a0c3cf030244fe1d7824d071944f689e83d5073944f66688b451a122aac1888313176e082c09a913b876a07e40968f4499031d743d386e31a1218cc3758b450dd2320436288cf19a2105c5db81f90eae192a89cc13d039944de29c8601226b12042ed512ba2560f3c89a512ba25644d662687b307823452898c91b10bb243442e512b874e44ac42d87d310062edc0c081d9226144ce05d827aa26306740968cd0a2570604895512f84ba0e72896c1f90c9544ae1d3838b06062eda894c4810a72176a472c90d11c9449e1ff845b0ebe1092892c919122d448e3e88920a24314fc2a080308d2318f438382250cdd1a3e347808d0d21) (ReplayFast.packedGroup 6 0x31601d80c483df19040f744098c7e102209ac03d026919be31e866ea2b300f48ac414b809e052a0a6c04f029905460278150829f013c0a740d9809a0362063c03b018d032e01d80ca826700f40994149809e0522102c03f0409083601f820c841300fc104420b807e082a211c041084510860208420884f0104213442580821092214c0410851196e31d865a89a7013426952698dc249a2893c041224d1f0e3e18012a54703bc950c4510a11029605286c2880f111c31f84070e894a7e6fd8f01031e3e3294ec74502424a6294dc53b0a7a00c2880d10120e2184c83951018c32185c88052998d7e1af405591d8a52f42c486383311f85448e268861f0a4d225e37c866089931bf426487ad2246225a269c0f709a64a4a94ac25301ee03f416791710545133e267914aa527029406c529184ba0f64168528f8bf217dc64f5287a50e014c2c6528b8c821afc10482a299db11bc27c84c886ff1dbc3b88cec86fb0dfc1be52898efa163c39a879aa50f1df42c6858f080e1112929c5bd24a548d60b7816d0f353eb62dd8590947316fc31849e38e0211dc278437d86fa023a4d5d04d1e7e0c6c83448f58ba218c2473cef3222212fc88648df809e01441b148659d4237440c78e7690b73afc7d681b91ff520a67598e87031e3772356c7010a1e1c6a261c7010a2e1c6a038c08100fe01c400a807b00fa20a438182ef0e3619dc9459235010201fc038801500f601f417787030e3619dc94588290d0223d436b928710b627a44dd8a9d049a0f343bb91e10c6a1be4430886511de21ac3d988df11ce248c541889b0d5a1eb428984c31471216e03d807f00fa19dc040916d00e2005417787030e364a2c4f182cd049626ac42d87510c661b5c0fc864724b32344480890f0f3d278e3a886d70cee0bbc381871b079226ac126925910b725c48f0885b1232242494449ab8ea218cc36b897513da278c4d581f90df2144c32389d3119e17e448bc919122e458a943c08100fe01c400a807b00fa0bbc381871b0cee4a2c9349286a51b44944675259849a07e4181925d24f523d6040807f00e2005403d807d05de1c0c38d8677251649a4414892d12ba24e43aa863506061dbc37c928712620f349468911121e242447789011232237c47a891711361cbc3d6842b0ac614c42f39259129a16d43be858aa51b1a0493f8954a50f0dec1eb9286a5170bbc381825d07aa0b44166916d06f60fdc0ef851301b14a26340927f131d4a1e1e383f093c71ecc4f15235807600fc1d39285246a25d41db8938a50b0bdc154528382be46a2413c82710b54a0639a85710f3549fe3a886cf0f3d49f617b82570545212e42f890110960cf293dc633119e191a849d09d1f6e0cc4849482b91de20aa93cc18f1acd3fc67f98f31031e389a797c7010a2613ca712cff11c4a063c7975009a0123d3c0c4904e85030a0436152778e02144c38d489591de2252939c03d007601047bc9077032a3972936ce171c56063c7fb4e178312065470b4d258ade1d12469cd471a4a06546bc48298cee2ac43408aa70e0649a44b682ef24ee26a437c876f0da618cc3ac8647119e23444698919120223bc42d88d9105221049368661041e0b34125825d13fe0c0c1d49272a4ef07e44d45275862a1d12939c38f04f649c60c78324a4df18bc0ef526d87ae0f544e489ff049a0ea48f0526b91a623bc4205269807600fc17482530545499e46889011051499635d871aa4c73ae418d8e76a2b7456c3975261855e0adc1d2525f86f60f4c1ad525d9232216c1c4525b91de234a92cc7b312a1226e37c865e8fb323f43ec806e8a13142444d806ea4af2344480890ea4ab05b40475237a47248dc3cd47f9920a1fe2929c5bf011d48de0bb923691e72434479872ea4a3158451847f1920e1fc2249c46f0925493e1d68af6a49b0b841b988551069492e291808ea493013402882cea48f468c1665245867a2474921c901109549063ac923f920223d4397483d921a20f23f5c9050fd5476e3b786f909e213bc2f3842b0f5a476c32f523da40e218291dc7750ace22cc32f47e3920e1f8a91cc179246f03fc047523587620eb449652338202023a918c1d307f148be38c83f8a45b05e41fc522b9142154a914c85d109116c62d887db80de1f6c45f489b91361f62285c50b117b22f444dc8fd1135489e3f6881991fa2062912c0f7011d488e0bd808ea4430bbc1fb42fb85fa0bec047521f849a0ec41c6521d85d2486e38182d0a4330d8c1ad811702da052a90bc23103f548563bc92149163240445851d1a3a2164c5b551f1919a225a8e8d1f1177e1b745dd87b923a1482e081808ea41321ac43251f1a3e24822903c8ef11bd47c68f8891912120ec436287b117761b6c5da87510f3d47c642d9140a3c30c248e3c3cb0711211e29589088fa7476436146638c6a471a2ecc0f501b1164e2c985d10cc5164e8f88bbf0bb21ec45dd86db176a1d44357825d07aa0bbc166820f0f662eb43318593241a0e945ad82ff0ee6482c48487d307a2211c48b833f0f5a04f437e92068bb309742ec91e10e8247ea8f0c5d923e22efc12e89a513461ec45dd83d505de1c0c1d282d10d860c4418980a523c1485609e833ea37b10b432f45d9a3e22efc12e8663134a268c2ec8185030647648de86c2a3e309741ea83c1073a1cdc90891f0a427)) (q (ReplayFast.packedGroup 6 0x45c96ec16d0291175e96285d7027630049438bed25da4af44e089bf0706459c9728b590a2a4b743aa8631123a165c4528be3225714cc89552ed98024a1c5f685d702762f6c224842d07062d645f18137025a3e1a943d2c50bae04ec4e089bf0b6a4a1c975d16725ca4ba628a8630a50f1df4943816d029249ec0168444a58b4b145fa85f118021be43b792e78f6630143ae8b5922fe178437186eb17aa2fec57587cf17c54b960ee9166a5c7092434952e184921a5a964c8230425175e96485d725754b7e16882d304b6089a2ebd2c90bfa175a96ec6f90eea27044df87ad07920f3c5e58709256e03548e745d7a59204ec2fd8bdb08924af42fd8bed137e27048b381dd16b21d54600838117c614cc3c787950bae18ec34952db90721f5a2ebc42d0df21dd42f386351202236c47088dd11e622d448e82ff0ada1eb43a281af0376175c7fe52d182e604ca965c30307154b265fa92d125962fd42f3813b180218045f687750f6630143ae86f907024b2296cc11d25af0c540138186a5ab07e48bd52d38f662fd2965cbf525964b463db8c02a59730045ed86fb17ea179c09d87b3180a1d7412486930dc61dbc8bf523ba34204ca90bc0eb14731f5c41c82e0827748ec09d92bc89971b4490b413b82761ebc601413b827648ec96584cb147202242df86930ebe1e6c39d81db0902176c967d1b302fa47c6088813494734b0c95d44cb8276022491d92cb0d2e30045ed86fb0c6a4b0c5f684490eea10b42fa890111c223748f8891d0f5a076c51c908b09ee06cc26552cba4764aec91d85fd25954b3636b879ea597300491d813b0b7e0224349875f0f361be439e92c317da1dd42f3863517b6240446e891d0f5a0f241e78bcb04ba0e940c181db236604d40be52c9a2fe1b8c34952c7827e1fe43e552c598061edc5fa52c38efa02242dd925f0f354b0605085d8a57f028406c413ba47604ec95dcc030f5e4af2958c117030d04ee958923b027617dc95d8bec827748ec09d92bd8bbe301209dd23b25624aec5f6814f18021dbc37c8787138226fc95b813b0e1212045f185330ea6436c3d6891d2566229421584f509d603dc286808f17aa1a245fd8429082e3f9c2b0854ea1b726fc4e092b707920f3c1fb8bcb03ba0974047823d059904ee5f68c0117b6112421690db21d63fa411a813b06e6215c41b82e101b6033c0738ef91cda026406c52bb8efa16d4944927b0292045c47e52b98a1a11dc27552b1a47617f460092b117da48ec4e089bf17b61bec21692b70eea179c95987ad079218841fb52b38eea4acc48f52b785da4ad6175808ea567481c44d52b18bf648ee91d8bf4a55f19142a788a911a948ee60086f918021dbc2f887b70f66300c6028be324761eb41e483cf17960f048b492a307e14ab637487a6a477247c92d923aa52b1d1494a8590a55708d48d452a9847e0832951c2470d254a8617a82f3011d4a5608c8148a51714e42ed87450b2a04748e05285822e0522940c6d30c8d49f63eb883905c549ee2c6858b0a7a052292fc75f0d2548ee3ae917f0d8a1b8c3748bfb17aa48663ab9217882e19128fbc0ff03bd46f6123869689db1ae4276519587fe111a8c4c7c30f9545fe3d383c1078a2f2c8ab8aeaa2f71d6493d517980964a8a8a6c04b2541448e120917e9f5b0b9c94a4e178c764a2a48cc6352475237e46f9218921b00fc8ca490780764622482c03b22f524063ba91bc91fb014c8a648fb8936448a44bc635112d23e639d928091ef065c70b489b8c6a226a478c6e1250923be370927c91db0c2c92f48eb8efa3eb246cc037242d233604d91788c8b18cc322465f8c6a197a0fec03703f907fe01b81fe83f700dc0fd441b8072106a20cc0390831107601c841c817b00cc05e413f808e04fa097c035025d034e02280d2842b012410a42178092085a109c049042508660248218883f00e420f4201806e0802218c04b086110ce0258432885f012c2174437809610da21ac04b0869201648688049113243444448a3921a228a3eec9190fb922b648c88d8913b2464456487391d621ca40dc8eb103520de475883690ff23ac44e487d91d621fa3e3c8fd0f8d21c647e887090d723f443e484f90d6213a422c86b108920be435882e902721ac409480d90d6203245ac8cd116922a646688a8911f23344474811919a2042405c8cd1015234647791f6918b23bc476483f920220fa452c901114921de48088d090d321a443b48c390d2230a44fc869113d220e434888290cf23144334839918a20e2411c8c510452076462881c8f8b241c3e2486f920e21ba3e1c9050f85207e482881e8e5f23ec397488591f21cba3efc8f70e5d1f76478872e88eb221423a406f8fbe01ba3ebc7dd00dd1f563eb806e8f971f5403740138f96004a3e4c7c900251f1e3e380128f8b1f1400952a792461eb2952c6f30cc318d433046478c66191a324c6330c91192e319864a8f9f1b643e7514b80a6452a267c053099d4a4e0269292a383013c8e045d9809a17624f1c50f13c51ab636f86aca43b094c90e519f809e467a8d7c051235d030e07d80c2a34b014c8d251dd84ae47728d9c04f2365420e11b9082826300f40984583847a160a8bec03d22f9089e0288226888f014c223444b80a6112a222c0530889110e02984428893014c2244207807e081a064c03b0191) (q (ReplayFast.packedGroup 6 0x483417f873d02760f448b192150df2083c67e82d509ca19ba9cbc5d10c024ebc1df939b03b24e5a9cdcd0517562cdc9978909224a4e6c9d45397877e0e9c3d98cb119ae2ef45a4812d0eb60f5412e83a5241a0bfc189813b026a0f449a193971e6e247440583eb107e068c7ad826d06494ebe2e891d2a257166489553ad81f2032a9d5c16b029d4ea609d93a784ba48329d2c705044619ba9d1c7050d854e8607880caa73f06e475e539d907e0c829a8c12d0641171666b85990a6617143ad812d26a14e6e9a18ca0a6831d4c9a0539986160f4c1cf539792424e5c9a18cb0a72f248448991d3074e4d1c3cf869b22c54e561dd92cca67f14cc99f52cd8ea64b329afc6d126bd4e4e12e83a4a7232eac67b81f9166d4e3e2cf859919a94e3608b814aa7170c0419e5389983e13e4609538783e20c9a9c2c30b0e894e0e0f8840b0cb54e0605d812d03414dfe375937d878a1e9a9bcc75b26f22e628e1c30b238544be18583d3225d4dee0fc87590c8d4de63ab8bb2a6ef1ecc6615375a6564ccc68253738e4e1eb29b8c7b318814a063bf837b0f361d1c3af8d0f03f24a025edc3bf17b54dbe1bd83f2a6db1d7c32d536b86f61d743cd47698ed248fa9b4c6a1071d4d9e350879ea6cb094c152536384a60b429b0c2530d854cc636a9330a6bf105c325535d872a1d129add1f30d854d6641a885506e94d5e451891aa6ab1ecc5d553538f021d12988c70526214cbe3aa86d7265d4d462a988a3115d4d3e36a8c76a69b0264018534b8ef619ba9a4c6f9265a24748b153478eaa1d4c5cc534587aa0b941fa52f58eaa4bd29a1c6fd22c54d0636a879ea67f04f499ec59b0ad14c7e184931ea677166c2a75339827a10b42b653378eee1de4675533582d20522999c7b71a314cc636b8b0ea65f0edc3cf532d8c6a1ddc91f532b8f5e1ecc681532984c60e82993c4b10d854b1612683b123c1357e6af92c4a64b06940d48fe0a6471d243a98cd4a6431f74484523185ae0d9491845c58a66171298fc30116d14c7636082a4a6370c241c5531982de053a98bc0f909714c2e9858bbd07563152985c3b907662da2397c8450e5d4c1e042808903bd4c0698083b9076a2d22980cbbd07762b6a3e9c18503060e6c3e952eb810614ba973c18107154af67f681ad1df94aee14c86c2a52b05ac0a4528b8a8a48fa90cc53325cd44a6373865aa1b71c243614bdb84ae0e724e0c09d22ed26fe0bb808e82774c1c09d9295137e27042fc85f717b62fb498692ba93834c1c95e9295260e26fc3d78c0313821d7c5fd8be30bba2f5420b86cf16b21d1c86d8bed0a664bfa86dc75f17f62f8c39a85dd17aa105c5ac87310b1e162c8939159025a3e124e0c75f17f61b3c5ac8be30e8e4c1c2da8bed0a664c024dfc13b252a26fc2fc85f717b64a2c5f649bfa60e4af4983813b252a27044df87af18061dec33e90db25d604ec94a93070ef62f8c31e912917da165c2ee930b17a9436e5f18753180604ec983929521b64864339887717f62d6448786cf25e9436e5f1875302764a545ed86fd0c7a4c1c601877b22522fb43b8867d138226fc2cb85bf262e2f5436a9319121e24743cf87ad074e0f2438392b721b64b941fa53198a6622942a78673082e2fea98bc5dd260d44a629c85b50e8a163c894879aa5d74bac3cd52198ef619f44e089bf0f364864972916717aa1474318531592264c4e405819ea6231104275530d8e6a1cc422087930b154a2e3c0928aa43319cc90c86d117f54c1e5fa813b252a1ecc3db8c0518061dec3ae93070bc22f545f1930d2517120431e853908824a2c2c5530797ea1ecc60287b718062f6c2f0930717a94c3e2018420a5a70f548975295a52a17f496952198ce648645fd52d397ea04ec94a92d3180a2f8c3db8c030bc22f54300930d97da1664985c67317f6105c36887570a664aba984d25b0c894b4e2fe92d2a5fb0764096819ca52b4a5497e8c050bbe4bf460285e117aa04ec5ed8bf5260f19cc5fd8be30da213e42378757082e4c16247888b10ee1912981c1e904094bf63d98bf50bf62fb497e87470ebe2f8c5ac8bfb0a661b3c980c5dd17aa105c97fc12d0772155c3cf88a912254bf63d98bf5027617ec5f687710f3a2f6c37e85e70c7a4bf43d683c9079e2f2c12e87070ce617742e885cf227a1bbc36152fd8bf62fb45f185330ea604ec3bd87710c7a24743398bfb0c6648fc17f85cd0e894bee1ff8442a5f306942b452c5916a2212959c23d0d3144a608c92dc8873022c29c9129087216cc2c5858d22ff045c8cf413b82761184962917f02764acc28892f789024bce38484eaa5672f6c2fc92c525762f6c9798bed258a4af409d92b318014bce96292f325754bd61dc879ea5e745fc09d808b0efa16e4230927aa5e31064434806ea5cf166c2b3517fa2fe4a5660187b70f5e4af45fa517fa2fe17f4600876f0df2179c9738bf4a2ff30043b786f9027645fc95e8c0117b64a545f6813b0bce4ace9598be2a5df0f3c18187ad11e6246a959c7530a6610b43b786f90c6a4acc34387ad12022fec1e483cf11b61b3c5e5825d0f9a23cc17f839d074e1e7a94ac13b18021be43b785fb22ff179c046808b010e26fc5fa86030f6616e43be8539180a1d748bf86b123024a52943c75d0baf11b43cd413b8bae4b8409d45d78bae4a1c2fb8beca5db) (ReplayFast.packedGroup 6 0x1ac0368f370a3a500c3f4c44d07fe10849fa907d001a17742e5451da7ea41f4006806b089a0c6c8318799070a171c194855b0af204fc7d5450386960d043a243fb87f609b49fa907d001a01ac033806d089a1094214802d07fe122483c80bd08a21f9483d88550a3a172c3c3879920c60dd418d93d487f70214136806700da190c32983fb091202f43f287e91032227c0fe81e1001e00440f190530fda181428e907b27a21c3428147eda7ea41f4006844d1af24fdc2e18fab0ae2501a1fdc44d08420ffc83c83fb08a23af407b907a87f71134321842107fe41e420183fb005e00b43298085015a0b5c9fa907d001a019c6bc80cd020a50047d5940503c6414ca0386230a4641fc262940b0b8e1a5c2ad865d086e21ac3f680d2a81716d43c6814d28130d3c3a254078b86172c2bd86730e8a0d3c113540584da4fd483e800d00d6019402e806d089a07f440a88170f86214c0998f37024a18a42e594038f0e1e641ba9062a803190c136806d280207f440a800d00ca01742268421005a0fec09987c302123cdaa00c2d7015a0334082808527ea41f40f0800f0022078c82993f70c4650029fbd3f520fa0034035806d089a170c2e5855b0f0e1e6433993f720c6089c428832906e550060e3907ea7ff195c21253f9a7d241ea9fac45720ee114c83c83ff08b241ec22693e9894a10829f1c09b018945d622286710a510036006907d08ae41dc229907907fe11348ba8420a327468409a5175801a41f422b907708b24fca006c06d089a05bc0bd81751f56418c79b919322ea003483d845108aa41e483b9195087a19b432e905306621094321865720920c6c0f181ff042e207c40a400d8c52003265dccbb0f6a32e2006c00d02f6020c22693e327d14f5e19881e3042d00360ba816f1f5645d425d91931e6e04240bd90630106022422693d720f2113c83b93f5084210a49df802f0c86412418d83fb27f200342b2907f0c464ff62e093fb8d0214ba006c879001a4fdc32e8436a7f338b4036844d102a0804136862920b61c6429753f780d6019402e87f90f8604fc0f1832927ed0036035806d001600340ff881510f21fe421b813f0cba0ca419893f7844e414a9fad3d720f2113c2529076a7df0ffc8ca867308494f5e26a93eea2eb464c22693eb20f645d483b844f20f211249fa808327ae18a429653d78a364f5a9fac17b01064f9c2945175a3264fac83d81751e6e05ec8318083089a4fd4294870b0e324efc82d9049063645d29fad19327e64fae226845108aa41e497d9076a32705ec041844d0b6e464c9f5852720f6114422a907920ee4fb61ff8420a3274fb483b919327e7129483d53ef89b24fc483f5193a7de11dc9f690770b7605bc7d5807500fa02242268d7908a241e42b785770ae60ffc220907f27a6464c34b87450e02278c36180a303da00c408e81bd1ff14fbe9f690770ab605bc7d581751e6e04240bd906300d601b422693ef20f6114483c83ff234a109433686430cae414c824833103c60c6c09f81ff103a1ffa9f7c5b702f6020c22693eea7e3071c75e53ed8b6e16ec0bd808301121134227845520f241ec9f693efa7ce14b29f6c4410a1e1a5a9f5c44d27d64fa483d53eb889a114422a90790876108483b53e98a5e4f9e38c83f6a2eb113421484210c8600a48ba826504da031c716517580ce01b4100917505c54f9604980d2a7c712b4259907b08aa41da9f0d07f0c52129483b844f20f2136475e93e102de4f729f0cebd20fe11349ef85c28b9318a4296808301ee040c75e907f0b924f7e2bc93dd838e3eaa2e4c5c927b71e641fb53d988aa41ec22b907d0c52113c83c844d0ae613549ec91530a594f662279079089a115483d84d508ae41f42b984490c524f5e33b85c0a7a3113425d845108b241e483e83ff088615cc83f84c127a23af29eac1331e6d4f466bc845120f2116483e844d07fe110c2b791a50cd24f4c3a286650cda014c02093d11ff2028408e803104b6176416653d38ca610929e8c45120f2116483e844d07fe110c2b9907f0af206f47d553cf813203c406c53cd8e821ce41af53cb813a4f2607e80c4a78f08fc10453c5a3e64e8a9e1c77f06b548160209204a783116430a80ed0a114efe32b8428a77b14e42c753bb8eae1d643a58b9aa773038406f905ca76f03b40718eb6a1b3116422a90d88a0f00d401c80371e91140e28180670a0d4ed61a2814ea7674a6c2c752ff8eaa4bfa9d8c73d0e86163a8cac45b23294ea60f181faa7370a3410344cd8ba24cc42664d138616344a9a3c175026d4cc61e091d2a50305e42e1808703bd17161e0937f04ae1cdc1d144cd8ba2171430e85dd0bfa17ec9988cd7190e32c4678853308de1bf43b891d3074e0efc5de8b49025a1d6c05d87cf1a1e4a040d181a10352069c3d6891f123a225445284cd0aa610b42cd8d150ce63462940c75b0a662024403880324b6229489285532686166c09d92811a314cc68e983a7077e4d1c998879f121244941ea825d274e0e9409d82ff0ee64d0c8b18c9b19261a8c29987dca72f06a40d043058176068a0f9c30503e60c92999c313074517169cb939b1a0a33c43b88bbd266604ec09e85c4a6671dc418583d326660dec3bf835d027217129cdd3970c0617443d98cdd23a60efc5d58b37265e243c4849243224a0f5412e8709074a)))) (q (q (ReplayFast.packedGroup 6 0x35c66b98d71063634e2183cdc31b9215846b24125824a0c1c190547f897e45e2a3ec63b0c7a51ee04580890d2551e62358719020614b2900c46124011f6e3ed85a8a31b1f5c42c918ca8ef1abc35a82d0a8eb114c1fe854b086616b4a39c87d117d05360b78579029951c60b7857908be171a900c23d240151be1ff8424a8db120427845898b0216243a2546b8476089aa04d19f28120522a34c0fb22ed519e1888261073951966b48d21031e062c6a093f11ae9518e121865aa8c3401471b818f1e89517e37682a6a6530614994545d82ea45f2a2dce5b215609b4869531782024c5aa2ccec71f6a071483f51e78e86479aa2bc6c104c2098c89054558c62514e0ed81dd28a31a2ca23c68d011d133e2da877d288e148c29091670f361cd433b84cf0b15511e35c86b30c621c6c0ed9446a89f0904106544d80560822a25c1f10c8d51263bf835ca88f1a2c17d49018c6a2402a22c75d2421510e0b5814aa88304f47da543f82da053aa1ec8ad1211479e2ed848723cd50ee29c858aa87311043c0858aa86f1dfc9c254358dce0a92a19c09b074150c61e091c2a85f1204275542d8fc620caa15c30b073950a62da879aa6d71dfc9b55427911e2352a12c2430419508e2338428a8434b443cd541f86ca165c3cd541d849a0e2289cc3d12271506e2fd858aa83304e41ae4c81990233f2a0bd41102de052c8e08571069a503aa0ac5250a5e03dc27a54138a5a19dc22454118232046ca07526f820249baa07c7930f1a1d120a1c02b004a050c9d9540da3424fc2a05c31b03f510162238443080a4e8aa03c11b02321d12a02c09901e245dc06293cf095f11dc38484aea8071c1c1665401805605ac10f8148801705bc00553fb8a964fe6084812ea7ef1abc35c84b8a6971a4c9a58698a7eb12dc25186c2a7e70c4413083a2a7e305c409953eb82da08ec1a38384a7cb207c10953e1806603a43e553df8cca139c22253dd8cd215dc22353d982ee03cc90253d588d614bc9e8c7150e221b0a913c1f7083935e63cc840f165f1b6c34a48d98c521c6a435c883100113ce2a583fd083113b627684f2902b012c0238fe88a3b147440a47ed820614ba3f4c4ad0a5d1f9e07e852c8fc3118422445c98b92168c2cf8b1a8b932c942cc8b2e895f1bb49b0449d811a0214296440f8f321a5a1b0c49d095e1b0a1acc3610e7a0d62006c1610212158409f4009889a002482d840f020641ec228845520f241dc1ff84210012416c207810320f603d475e845120f24fd483e800d0c3a1722006c00920b6103c081907b08a241e49fa907d001a11343f085730b851f86004905b081e040c83d80f51d7a114483c93f520fa172683f85c927be4faa2e4d07f0012416c207810320f6115483b80f51d7a114483c93f520fa11dc278866527be4652207c00920b64fd483e844d081e41dc227845520f241ec38c85c90fc214b48c193e08fc317742e4c40f20ee002482d845520f61c649fa907d089a18a4297440f8012416c0068041081e41ec2289079048e4602207d3f520fa00342268629094a10a49fd85ca85bb008c0474009889a002471682dd20f2113c83b845120f612a407e82d7001a1084011840f24090b760048e2d27ea41f43f085730af241fc7d585c9001238b4006803b05b91f8616b93f520fa003422693db0b8d172607893f08a3b207c10a42dda302092416b83f680130024824844d05ba41dc9df93ff07fe41e422893f285bb00248248243007e0b5c9fa907d001a113c22a907920f6460407b8ebd27b6113c83c93f520fa003422682dd0b8d103608e874485bb4fd483e85730af24f7483f4067848600ac8d0801b8caa0822004c0091e6e003409b4009801209b4006844d081a414c0f1801b20ee49cc28e8ebd0126019c8c0808f20f2008c22893f880cf4fd483e800d00ce01b4226824905ba418c83d831b27a207ec91380d28a3b4fd483e800d089a013490282dd20f6114483c83ff084a1a243f442dd8c5212942e5868d0a5d006e00482d727ea41f4006844d089e11549ec907920f618a416e8ebd09b2172400d9181081f09241fb401b8036111433b85ca85bb0024206905303c609b4033806500ba01b404982dd11b207f4092840f082a1f1c3f280bc881b4fd483e800d089a014411e808f003649cc227845527b241e483d907f0cda111c222857909b20fee9f88faa801715e40a5400980163cdc004907708aa41ec07b8ebd0126113c83c808504da4fd483e800d00ce11342068415017a1f943f387e1103220e41fd800f021223647d5831b0af2418c3cc85c6881b002483b845520f603dc75e809304da019c032805d00da1fb40fe851d102a206408387c30fca103405e47ed80163cdc004907708aa41ec07b8ebd089e41e4042826d27ea41f4006806d089a078c829866d05ba080418d90630f32172c291869685bb115483d844f20f24fd483e806700da113440a88170fd620cc9f282dd09761c2c9ec85c88a3b115483d826d00ce01b40fe88190fca02f420694048017002483b845520f603dc0058ebc87f7113c83c806700ca0174036844d0c86103c3e181e320a619b4349870b05b9002e0068133021e04447d581b91ff10026042826d001a01b422683fb0012002c04980951d7a3fe407b907b08a241e41ff84250c8607f440a88170ff2214c8be93f520fa) (q (ReplayFast.packedGroup 6 0x1fdc43c8873118616a42d687872a5d489e0ca9058869300948bb4211aa7a4ed4866834906963f0c0368229005600b46c9954121a2158491386432a4a089c858822b212e4ffc86583fd2a763d642a5841d10da21e43fc843304220032a9dc17323421e3c1c2552586963f0c11483490ce65492913c34b1f8608a4015802d1b26082484b822b2162089c32e866b23423d64913953aaa8305ec3cc8384a44f0ff40368561086621ec3f8886f244d54f61a4834b1f8608a43ca9525870a05cc0bb8f59231f463c82c53b5aa7a4ed41a48229002e00ac3c784610f2a1e64a9f90b10456425c891834b1f86009400f8017005600b46c98445088e4a6c2c7874509ca0474a928ed0aa7f19b4113553d87064ed2a92c1b920214ed6a928f5906963f0c1148017276a41640bb9173230203cc0e28ed0aa4b0d24114817307094ed61a5918f1f85466ea6495191da1463e0ca95091c850d26012801f002e00ac0168d93061e4ed484b822b21620d248cd866d08c21114a9b929b0e8a1e5490092e10c9a5494261918eaa4b4ed484b822b21620d24012802b002e007c016919b0cda54dc94d834b08c21114300858ea3370dec86693b5212e08ac858834306920c3c194834b1f8601b40348229020e009400f8017005600b46c9952502f611b4a8e855b2536165409f87450ffa4f4c43e90cb07fa10cc32e8d79081e1c0c2e5919b07e95496866952521a154be036822907fa10bc21984190cba13e434a846b219d5496083834b1f860ca40348561027e1fec43787f1276a425c11590b1068643241a4830f2a4a432c1fe952f244f01b403493fb0a96489aa92c34b1f8600b46c98467084a194ca92553ba19654c62338424a76b0ca41a58fc300d2041c01693b50f061e14a8e90d12a6e43342b0813f0ff621bca985539a7fe432aa98c06d045200ac10486430cae432c1fe9530aa6f1184223553589ca0362a98c41d0a9654bea468f58aa57063c721952781f212cc06253b5861e0d2c7e182290056364c10493b50caa54963a2811f03764042a8ec17b0f3211b42e353b59b260c3c114802b041219543a2853d023e40441bc9173276a41621a5c2291b265474a9290c7068e0d2c858822b2a36425aa92d51d1b2608bc11990b1212e0d5ca93551d821e3d6408b90112a62431c0b69525219654b48b9952b01e65472a95c229003e4812a92d525219a54c4863816d045254ac82c810f1eb2045c8088017031e390c07c9180aa4b54c4863816d045254ac82c810f1eb2364ca9290d10a960e143c38117202201b4034802507fa54bc2d688bb10de063c20c8e43091254ce07c80c4aa6308a4015822f2162089c11990971b2619aca93552f8ab6053aa96c18920b154ae0878f592a53045c0c49010aa4f5344a035525870a1e44a91c797280d543ea878ed0aa4303e48bb551f81b23b42a8ec1bf1da1546e015801b280d54660d681a71f86045c80855178a961084865551587fe116c210551388a210baa88c249011d543e16190c8aa1b501c0a553b5834a06a47e193b521910d561a683550e89542e22f8442aa13364c0d69507a80a3b42a82c09901e20312a81c4a9018954062b2842ea9ff043c0a554fd84864602a7dc24907f153e604d8904a9ef005c00f808ea9eb005400e808ea9e7020c04385caa9e311a40808526a9df100421154ed88d213542b98442a9d712cc21054e98efa1dec22352f180960ff497854e784921a52a72c46902de15d42e153ff88ce4ffa486c2371219538e0148420a9c3024c24680bc85f31b8417c54df82de4e32a6ec0f122ed536e01d80f9011d536622783fd085e1064a6bc86f10f5137e20184268577137c27386c2855f0abc15d86c289e71134043886d09e61224062427d8112022c336869684eb09d4350827ca9ab1184336914aa9a718840ef54d18caa468aa67c57f0236052aa66c1172381532e0ba8132a99313942215153810e454aa63c22b03c607faa62c4e5257d000e43e9203000610ba97dc45b09ca4bea8b0c10322c1530e01c845724054fa623193e891ef23dc6f0818d1bd953063b08208a6fb1bac399937ca97f0a8415380fb0189366605091d89b0b1afca5f4d4385664f0a69fcd431b0a366418e8d3ea97f0a9ca4b82a4a9770c749d454b3807e00ec15354978c7619049e34d8982ea172a6a1cd891a860c5c69d4d8986320c6c6c44d81895a03126b5cd6b032e063469b4d6b9a8606246b54d7f806a00e46a44d239afe348c0ca8d429aff065ca5d4d7d8e721cfc2c586b70d7a13ac69c8d7f1afa3604a4b94b31b0552f6a5382a0a977066468d4dc59b8a36046c186071afd3716a5d8dc50c16371aa5dc6150c1e3722a5ccd7b031235b2a5bc70b25c552d64688861071d52ce25e855d191552c62a58d509a8f351c2a58db0a95f05c409b54ad871652ae0ce94a99016218aa53c63b0c8235caa52c52b1075528e01280c4a94321cc3fe549f81d649f2a48c46d0d29523ea479490a90b1ce43a09484a93b18ec320949b84860822a4cc24305454abe3688417255d525e6bd854b1b01525626e93ce85f30be438d54938c7618fc21254919afe184c6c0548f8c2e18646e2548d82e604daa45c91b10ba0e2aa44c63b0c7a01e403b8692a90f089c16647e981fa1fa296dd2db05b152160a3835ea90703f429354818bf232626b9c2410411) (ReplayFast.packedGroup 6 0x43442a582a88b4b11b4aa2457da0b206240ca90111c86045ca848fc289e703f425693cb120910662a59517055312cc86542019eb215f43fc8fc3231e3d642be87f91f86033c84b8d930832404408f811d040253dc15490d1281e1fba154c101219e036c0aa8047006a019c22c86130fb6157c2e890d284033d64067857d0ff23f0c4358e4302aa011c84b803500ce041c015808302f205dc86890c7063604bc3f987f51036216415481fb04024ea40088643216213cc866953f24020ca43c3837089e7114c27942a980ce00b405b80bb2406530c22c90cb219e1294316842316ea14bc2d2868116f90a7e14f86b5055121ae01280f922ee094c48244198ff23f0c0aa8067004a007c0c78e4329b603e48bb80c5095a54ac0bc817704ca122486790cb21a2431c86c831b27f61fcc40d887303f6004420c47f9803e045c8088189031e4164721816b29b515f6043844d08c211ac2368467219a433c86890cb02c208441a58fc2842311b486884672196118486683fd08d6433c2268087004a158410888792a26107e25d84bf2a3d0d2e01a8067004a364c08b9011031e390ca0280c51da2122443540cf9eb200d40338025003e364c0678fc3022e40441a5841f20b205ac2be87f9031e390ca6d80f9280a0314256952b08c23b4424490cf21964334435c0e325e11fe60b5802d1b264ffc865854b21a2504423687ef8c56172a2becd9302c2057c86890c72a3615eca8e441f9eb2033ca948fc286db541c72143539da254d4869434b819e3f0c016844d06da43341a990cb08ae115486890cf02de15e4a7b84430a2a170a067c02d019e4334230835321960d2c22b845521a2433ca7690d32a5e05e408094f68697033c8668353219611847ac8155008e00d4033801f00560d2c2be808301b61f643f2841f20b2536c08080f31c86433c76894e104ca08122bec017230205e482c841f88c200b40d890d30ae6466a1a5c0cf219a0d4c86584611eb200ac868854b289a190c102834b218e15f432886430a9611840aa8035020e00940168d930fde107c436886f10d21fe445d87f727f64d9414380c5080a156c09f83690b591fbe230804700ce00940168489018a390c24690cf22ea135426c90d31da218242af80dd0fb515f62a58155008e00d4033801f01b601bc43487ef083d0d2e01582050c8611840aa8047006a019c00f834b00de21a420f84890afa1fbe8c7808329b60404721848d219d15f60128017230203140bb92271c850d2e2308017005a364c06d918102ee416407280ed01be390c8678ed1050e13649ef836122e9033e7ac802d06da0d2c86895390ac20554023803500ce009401583fd0a960824321841d10da21bc43c80cf0fa913ce2b0804700ce00943f787f310f2480c067c42f01b612ec067951e86970db41a58f59005611b41a990cb0afa13cc104457d8272007c00b80db011e05ec0bc90c7252e416419780df2a1d13ce32183fd08da0ca40aa8047027200d4033802b0f9601bc43c88690836122427994f70afa089c94b87990b9607748c7457d88da197433984330ab6171a279c46d065204e4041817b218e4a5c19782272192197433882c308623b4425d84bf0a52433a1b6c44f06a6432a1a5cf5902aa011c01a8067069643442368353219613cc863836d0afa1594869886b0c3a17043c391a890d7009400f801701b6023c0bc905901da037c8678ed109ba03622bec4f308da011c0338107003e005c09f87fd2406036c916808e86db0ff4236804700ce041c00f80170ab604fc1b687fb0ffa1974437887d240610bc06d84bb011e05e42db85bb20b21a5407280ed0c86390c867841b0912520a279c46d008e019c083817b29ee547406d855b258d0db609f886b08650d4e01693fe869700ac01683532a7108460aa804700ce00942358467219e432c9f084f31c85019e015822900da0d2c7e18211218e08cc84b836d08c211b423390cd21a2432c0338f59276a0d9c1a9c2090c8651d2033c34b1f860844863836d08c2433423690d10ac2119c86583fd010e08cc84b822f216201b40348229020e00940158d9300ce19ac113832906a604fc86487fd038a21f4768842f097603621b6c211218e08cc84b822f21620d2c7e182290056364c1b6811100ce4044335822706a606ec864436d8422431c1199097045e42c4114802b005a364c7ac93ff2196082400d86430ca20db4113830f0afa551ca0787450cce1a5c3c29542aa8f0844863822f21620d2c7e18d930e76047c8d39011058652860dc8ed08afb08a410890c7045e42c40158227061e0ca41a58fc300da009400f8017005a364c8689475219a54dc94d87850afa163aa3ac54b07fa0034a50841c86db00b410890c70466425c9ff90cb1eb208bc858834b1f8601a432e866d219a551c86893b50ac20db4a3a55478422431c1199097045e42c40158229041219cc335801b06963f0c6c995470b8e05e482c954b0e8a047caa4554b86963f0c08e9549834a4042aa3c211218e08cc84b802b04520824328801b040a0d2c7e18025003e005c6c9929b04a61d14152811d2022069482c954582f2536aaa1c8d90b8154f614393f50189199e33387030d2d54ee32b8694aa5f06c482c53b587fa01b403493b527f6152c32187f310e61072a92c66b044d4ed62b0806d00d24fec2a587ef0fe6))) (q (ReplayFast.packedGroup 6 0x364c108952280cf0d4c7e1810f1eb2045c80880cf011a00b411b806708321fe211bc45306964332033c01100ce43342ae90d306a63f0c0878f59022e4044067818920b2188498340678022156c1b683531f86043c7ac8035022e4044067808d00ce041c0168443088e1c1411b84351da201149018189083e1fcc82c9097025e0c6c0df9173218d08de11b90cf01c645ba11bc02d019e0234008855b08861364768802d06a63f0c91390d3022e0704808401186da0d4c7e1810f1eb2033c0838011219a0d2c1218249046e425c86390d1063613cc09787f711861e242d644f38022433411b90d106a63f0c0878f59022e404401687ef0ff10d2e01683531f86046c08c94a1219e0db40878f59022e4044067808500ce041c012823d048609248589097218e0c6c11b90d10ffe04bc3f9881b275209940c784571c86432c154c4a9018d08de1a98fc30232046c6c9940f28e100461a98fc30232046c0678089011a00b46c9801108a6113c86890cb281e4f4c154401186da0d4c7e1810f1eb2045c80880cf010a009400890b1046e06240c790591c8654ac27990cb219e0d2c2a5887d21a10046008916f9da210d61a98fc3021e3d6408b90111b26063ca028e42883f0d4c7e1810f1eb2045c808818f258e390a008c0cf010a0094008841f098a433c869916f2a324162008c3531f86012c1b6810f1eb200d40338435002210bc43c87cb01be038c82c90cf019e02240429506886b012c1b683531f86043c7ac8035022e4044067808500ce00948d0842f07fa432c1218249212e431c8c787d7103a10d43fc518f819e021401280e301ba463a8d0c3531f86045c808809700960db40878f59006a033c0428067020e009443d88790f8a1f2c1fe80e301ba432c8c7d0cf2a06390a1b6c3531f86043c7ac80cf02be09248634353819e02240468d9306a6156c1b6815502b2056c7ac90c721a2543c2e3436d86a6156c0678089011a00b41b690d10b8e463c8d094e9219a159486983f90c4a4c1a8d0d18f218e0d4c2ad80cf011a02241b690d10b8e1e1c09c80671b2608f4121879321624a5c84b91a103c63d6418d837127ca21428c7c3530ab6033c046808906da43442e38085003e005c8b3440d823e10321b6c3530ab6033c046802d0ac2157c86690d329923b440678089010a5464a69905886a7463c82c835306da431a3fec0dd1c850d4e3fe90d102b604e4067810706ca0d4c09f823d252d0d4e916880111861ff4868815b06a6463c82c90d30f1218242d587ff295e3d62916c353231e41648b7c0cf01120214a2647ff819e0234016854b2a2e129486547fda31e41641a9862f260e033a1b6d173019e08ec8588241212e078c033833906da4b243ff436d820e04fc0aa81bb1eb204448084353a31e4164867835302aa05647ac90c7022240440dd917286a70db47ac811120220d4c0678085004a06e4a8f4353a45a00b41b68f5902260454a508352850f0a1c361435389760444808918f20b2011c09c80cf010a019c083802503720d4c0dd8ed1219a432400182c30ffa45bc09f50d9897a544a1b6c36d231e41640678089010a009406c952e86db011c0678067005a0db440d922d21b2432c11e8243049242c484b90c703c60c6c0ff86432a614b1e0678085004a364ca9e9176886b0c6c9d4826522ed0db66c987fd06da041c09f84bb006a10d4808811f023a4b1a21ac047019e0214033802503720d4c76890cd08a24ed421a52c7820e04fc01a918f20b2011c0678089010a019c01694a10f9621e4963952f9da2071ca6990d2a58f12ec8c790590272033c21a90cd09ca434c0e490c9058645be8b99296886b04e421a865d2a5e0ca40448085011a45bc16192c6a31f011c09c80cf00ce041c0168157034a404408f811d02223d6401a918f219e03b4a5092030ffa04fc0d7951921923b44161952f84924a5aa96c3610189436601c84552405033e0678111021e40447e190d9034a4162a94c45f011d546e21884bb279d52862268451219a364c22a84592196546c86850d9819e05c486c94a129ed546e9e993dd0e8952860889011021e3f0c07994a0aa1f1e443cb91a0a1b343648688087019e05c40878fc3022240440ef8625037a434a86cc087019e043c7e181112022009486c90cd06a706f40dc8352a1b3033ca8790cf21b2119c86550d9821e3f0c2b0844d010e00941fe90d910f2107c21750d98072043c7e1815b008e019c6c990d8aa1f033c0b895098202541e31681dea8eb4044a968f58a89b189c0ef53fb88ba136422152278b0a489c22e90cf01d2038c7218ed109ca4f3a9dac88300dd4b1e864832f218d48b66c9836d81d20db2913c44309aa532486780e31da1466e38585249b0303f46c0518f804a06c4a8c90d31da213748bac0f701b143663e593e106db038c1b6487d822e40443fc887382f203e4435c62b03bd1fe60c78e4284231e4410847ef8a96432c23394ea8fb70c6c1ba457d89b20362154d407042315ec2e342018c5605e42e540cf819e425c7ac8d93040204ac096857d0552390c0c79011022e047c08e8fc304221f6c868862b02f2503c2e547db8422011c01a8067005600b46c9854b2a2e432c2528425219e190c32980e908b21d1490187d50ffa205ca6390b10cd6089c1948785001a54dc86642a9804a007c07c80c50b4a) (q (ReplayFast.packedGroup 6 0xa9aac2c0fb019510062008426aadf55a4ab78420ab0700b409a558180a610fc0185473859a51cc165557f82de052aa01c22528050886110942503dd55f61529505059555ee152950526c555e6a8a846128c555de31d86c3090211ec24384852aea1084486865aaaeb0b342ec82d4aae74674ab8d1c10b29518ea318696aadf119cab4556d8d9a09e2ab5d45723ce0e92ab4c65b28c60812ab3cd211ad2559604d80c8aac709242308698aac30bdcaafc6e10e3555763d787b119a95536112954d06c60d6c016955b82da052aaacc25b043e07baaabcc6901762c92aaac85d0721554e38085fd09e1554636e86eb164550ae12b942aaa9f094c37086c2aa9b1a44a2fc46108854646370848123214f1e376945f278e0a92aa5c0bb076a38daa19c0c9013a50ca909c6eb04ae484a925c5212495552618183ab25cd507618183a92839191e3ac886124b6191aa8cc2472a314f1631e93c4a7fb11b49fe51db8c6a476a16ec04105b94bc622792f08007012c00153c182ca4f02203c053080d448e01f9122902717dc40951398bee44e20a1c07d02854cfe3bc933ea587022c9614e178d62385a8e3c309238d463e027918e8ccf08f433354e181c65382a5dc22b29754f6612493d8a81708cca054d7988da35e2207c249081d4fbe23393ee899b179c2665345877e4d1221cc5fd0871551e3d8932aaa2f11942e354ff8486545aa09c461282549be121926ea75311849d4456f88d615ba00dc243003505a60b494fea9cb188ca72554184925502a9fc23d2a7d53ae23294eaa9e318bca784d858d6236129efc46127bd240637d8900a74b1e0c9d2539b847e4e6a9dcc0e327714ede07793b6a68717e49a148978ede225a44dc76f113523b63bf88eca9bb0264a6e554382e245f2a37c45b28dd54f62329492a34b116c8d25083807e420a8e3c24d238d54ee0d681b11dc14d961749364a393472458e86d70db2331c2f08c60a393472466386c9198654f465f87af2a754726a9e91c9197d54f63688c610d9e1784663553b8d023312a9cc7830cdd54d623685caa4470914911552f847e08122d5c2470d31169e2d3806b0b5554ae22c80ef0f95548e07e80caaa3f11a42e3551985f61a5aa8bc4672a75544e38493cea8e71c2495f442f8aba181c21794730b5110be2ae84bd085d51e60f181fc814b097c16380a4a82719b422253dd81ee137495f53d38d6613c29dfc467277d49be32b820885bb146c29182dd08413f4e0b387d8894f03ec20c41ed894e07b47e984551fae115c7ec926f0c5e3ea43118fdb01ee5282253c1ed1fa611547eb84571fb249bc3178fa90c463f6c2538f95089e4f4c7ea526fa4de129c7ca81ed1fa6115c7ec844f1faa11547eb844d0b96170404181790ae64f747d4526f83da3f4c2278fd508ae3f6422a8fd7089a49bca3c80830b76504aa3cc1ed1fa6115c7ec926f0f3211547eb947907f2540e08081dea4df07b47e9844f1faa11547eb84d509b23f6c749926f036a3ea2a7dc0fd095a4f8a937c1ed1fa611547eb810108ae3f646acc17903bd16960bc926e894f07b47e984571fb235642538f090b4a53ec3c9878d281953ee22681ed1fa6115c7ec84a71e1205d4a8185ca8b4b07b47e9844f1faa115c7ec84a71e1205d42d2803d2302091ca7d550383da3f4c22b8fd908aa18a47eb544d8e1614a2253c1ed1fa6115c7ec84551fae18a425345a583da3f4c22a944d1fad129e25381ed1fa6115c7ec8179089e3f5402995030b4a543e0c78e02aa0707b47e984571fb211547eb844d031e380c2e5868d0fd1129e0c48fa883db07b47ea84511fae114c7ec8629094d540635786bb054152860da8e92a8e3100421044a783da3f542288fd7089a51c4253864f085151c622694710852194ca5054e98efa1652a50c7a70bc951c60f68fd508a212947eb42a981fa0aa28b0c24722c1513608080f71f52069c74940a98152029c36153dd9fb64f4e0da8e9309b24afa9dac1010a5d07b699081eca753199426b84448adf1c648de41edaa2a11341ff94eb07fe11347eb84591fb24f4c9ee93b50082380c24f84b128de51340f693ef04024ea47d441ed88b23f6422693dd00a635642b785730e8a3f6ca388fa9036a3a4c0f6840d03563e52a38cf091f6e080431587990d021a2491b8fc91f860c6c306870d175507b602993df0d8607b40518030a89b11647ec8d5927cb05d491d53b587fe4ffa9d4c18b032a3e54784945d1fb2115c22984591fa63f547eb932187fe4fa2964c4dd258f03dc29352978e0211dc919c6df0d8548b6a528320a44f44848d0c1830061463e0b59232a2e71b7c23b82af13c5123e237848ea2df4bd41809320a1a31cd439d879aa19b16343be88f90b1542c631f863d0e7e1ce42c582d388ba1112165c2d30d760b2a1b6c77f06d93bf642e931a9b270f5c1ae4bdb9dfa158477c487d8f6a3412409d1391026248c8b147ff8e1213ba3fcc30b07a62f6a3f9c30b07a60db23f7c6c70c8916b607992be89e70bbc90d44358e6e0d7220fc0f90833026c8bb436d86f60d721a9cefd223e12fc88e434b88aa0ff425e9500842305b41a28148819f480c45f85ae80cf1084a8a840109d5004603390d1002218ac108401180ce4344008855b019e08de04680890b8508461fc80110ab6033c046808900ce43442e383531f86) (ReplayFast.packedGroup 6 0x4d4189839eacc30934acec46f2b39597e299859b1b6648fab2ec36926a1596e3a684caacb31e042209439299a1652139c7b5188109a6134827311a1595e17b86acacab05c40ef42038f6a080ab29c09b2a6559261818324ac87082c89d5635825a0c0cafac1f926f60c3e9358324840758d418795f52c861fe41e282031881590eafa96352c86592459b8c770f9e2eaab24d649078259445b15649a4221cdcb2492d32ca32bdc3e78c0cac93484439b92d316c5590e2f09634abeb1d9cb1a96490dd60f14b288bab025a0eac18196430f0a1e9c39b86430f0e0f5cafa868eaca358d41e28203a4221cc439a8202a9171bf40c083cf0bf2522c3d6564d85de1ab2b24d64907560ebc56a5649ac6a17843a696492c9a2c241e795492c9f23c4430564d825a0c0c3a681f9064a20ecb25c52b22815926b1a85e10e9a2b545ba88f12c8f21848a056318a564be61e7941c91e3496c26548ab83f20ed47a2430fac6a23c41d383c1078a0c3c6208b37175604b42f08c770acf02ec6a6430f8ece58d41e283c1074e1d3436e8567187a2bdc5b1812d0bc2303405d830f186614cc2cd8553114222ac44e880d03424be40d1561585de47f297cc5f725f10c3e57b96350ec2178460680bb0db22d8c096863b0e9a1e1429c874505fe0c3c18695692ade102c0148187226e306c23784971116229441f85590f120c822b3d635078a0f041d385e10f46159c5998ba718ea02eca54c12d1a9b06048a094a90341159eb1a86dd0ece1d343c396150b8258c42cd8567025a0c0cb208d4d026a00b4015956e8acf261456a856716e9240e05d874d0aa6229c45588a910562034481827903460b5c0e983f706ca1e2ab18c74d173e2ca409682ef07ae0c0c0c0963122815856b1a86dd2bd618ec3b387850a7219c43a2830f061a04d4ab78023005212140c391210bce58540968181079e0f5c790561595aa2ea48a6c6f922ad159e36c80bb049a14cc0c091410bee218442f886322ae223441588a51162202c35286fd092a44cc13c85530ace067c077823102ba4532478d63511e21784b0a912f18795856b1a87870c761d849088c4118ee0f4c3fc963d28662cdc5d58cdd0b8202ec1da9614ac7b14e468948f1ac6a1d342f0963d19ee31d45d3812d06060eac0c083cf0716217c431883f10160c940d081f1015a02ec4788b32ac8b02a40c356438f0e33742e0859b1b5659063a685330b3648ae3ee922aac7f1b4ca0e81f90c8d58f68b49634ac770e3cb1cc52b119d58d61eb9634ac6f1ab42f256358f5e1ed46829635188a2a6454b825d274e1c0c0c2818323b246142f256358f5e1ed4682874d070e0f3c0c08baf060604b41d5954910be20fc19083652c620bdc1e383f3295e3db2b19c1b51dc558c642f8863107e202c190819d06ca074c1fb562f85de0b2a3e3c6bb054911d63e38474ac5b1d0cae084850bb558ae10f9574ac531b8415248e38c6a238a8f7c6f923dd463611a918cac4f094c1729402ac4b03cc06c561fac3e2dd2ae0c30d2b81080e9be86eb04a656f438182e92be6492415082a50406468cb11d3cf059d080e9be86eb0ec2080c3a2830f2c41137e3b08ba68803100426f85daac431b042428487296600c2b0fcbab09f62e12b0ed5232b0a1c6ab0dc847243d58662fc8ca4ac2f118c275514b8b2a117c8a556158b363962b09c17f226d58463968388ac1f416c7e281ad1da558363da8b36ac171ed45d5472b90ba1caaa40c5f7290158263819186a38b1c0c8e256078126037405e554f8e06553ab02c4610b1945ce8b986acac071ab415b89e2ac0306140c191d8abff1d8432d54a5a94a5522afec3970d851cae39588f2abf7143c23b84b8abf31b5463a55f783363832afad5632b7557ce375937d26c157c6232842891d323a424755ef8ec257b6371865aabd7010401f865aabd301cc018533d8a664cf2af3d575043e478a3b4c6350ed1579604f80c8abc71af43a255dd86121d4caee472b8d521cac1c455dd8a665772af0c5b50efa4ef2aacc027061a556410f81e70d721204aba55df8ebe55a26dac70909e1351e6a38db4abbb1de48ae55db80a2014c33755d98d820a8aaebc1f103dd57560bf819caba700d401c8556ab5f18d4ad755d18106528a93ac02d005e49d2ae7c4fb091d573620681868a1b11ec28655cb89823b42ae4c6d30c89153e2a795c791522212ae2c5390e89570e2fd943a91c71bec47155c1861e00c2adfc17f071d4cee299933aab7b1c2424086c2ab7708941ad55b98f0608941af5563aac61a42286c50d0bfa4bcaadbc08b01121a62adacf592b0a37b2ad9c40b0aad55ee129957d2af646b415055b18b3633c2ad7c775247d1f2640e87c8ab5b119421055ab807e00ec14f55a9805200b40c355a7836a3b4aad2c4032b494cf63b5933cab4b119c21051858dbe4612ad1c80b034109e605d86d904f156862378496ab3f3d6c809818f1c89567636c88d0ab3739dc0e38f00ab333ecc0e38ec4ab2f3aec7d481c720e9084608b8210ab2b12f48bc54a1ab2a52847ed5595836206b4775553baa7641a47d381c71d7154eea9d8fcf036a3a42ac9cf011e7e071c73b4dfb9c6a37440e38dfaab2306447fa558f834a3f2aac6c1b51d1d12d6a2b91e70745128625084b50d85562e31a87dcab131df42c75587813e0312153d4bf0136))))) (q (q (q (ReplayFast.packedGroup 6 0x18c2b01c7b51691358e3da965e9abf1db4194874d2756076cb278b310a66166c6b188ff027a18946af522d87f20ca49d583f106121db43a68d63075e522c64f960324ee31cc36d922d19d15a2e36f96149ac71db43a6853311fe17dc09e88af1ac623cab2fc3cd06121db43a68cf10bee14cc47f88af1162597a13fc27f051e1b0ab28c5fb0a7259442ed56898db65852ab3c2650bba17ec1848c870db202ec88383af0302559c6a6886110be522c91f8547111a32c424c913708721c2427b956500ce3952b27c2532b561b84381961505424924b2756518c5a1accb0a564f8486492ab0cc3f905620fca45bc2f707f1213e1e683090eda04f447f960b116e0d94427560b85de0fe22a7c633082e153aa1ac25728694776685967919550e463c0858e8407080c1c883c904e647741d3960b07820f145e28ae716aa50740968863101617845e980bb030206828eed60b040609cc3a691690bc22fc45e984170f6a2fd45aa87cf025a2b9c17b84cb11aa235c45488450ab2155c3c4872d06460c840f883ab23ba2f12b05c273040658629c5c36927154e761b4812d07563d829a9d107049a02ec36c8861111a20ac13c913305ae07c438d865b09ee102c24c522dac9e441a6eac74d2739213e427833c8f771c24af9427387220f5413944df8c7a4d4a139c27309be0c243a6960b0f760da41d5922c931355245d547bb87220f24aa4960a84e709cc26fc7bb0dba1c2c1c883c90e9a0bbc38185e10e3613dc26f8dd50612262490bc369075604b4a52832093132dd44c48985268606045c284812be62b548a083af049a1b6405d886110c63534446882b101604ac24c913304f2067c2098231242d37563a683910f76178436e84df0e0630345b1934306d20c040968c1b090257ccb0e8af72ca20ed405d8c3d064218ec8b488432b7a0f7c1ed880b058238a40d081a71ba9137e3dd874d123e247448d925b107e2174b448309220e5a1c5ba8ad50996137c9bf56898e9a30345b184cb06d20c040968c3d06420e9c8b4567faca230f23ddc7bb0bca0e441ea967ead0f0da4b42c12d07560c82b40c533247d59fe3b682ef0f5e1ab46228ca50612522cb3dc3ab175d484e00f9212accf211c1c4565f923a599c47952c587624b14423c8470f3d0c7e41f831eac1b02ec6f6521380ea04ca397c6b50f4d0e461c8872f0782519cb3187b5242645a4105960d0f431b743d0560d97562cdc89d8cf6a73b0da418083b926a121f621d84088e5f1cbc1c8939d0f771eec43e557b8626060c1cf539d84ba18ec36d82ef0e06471416884d30e3523be9ce92f48e5f0e4410187af0f6a34145d78cfb04ba0bbc381872f059a0b4463d91a32a0a1f3c4778b3aaaef05dc0ef472f85de1cba9ced39d121d1cbe36f847b04ba1c0c92482cd238a190431e8741044e0e9403f96008a7f18d439743918a7e080c1c887b517e94d4e29c93528f1704b4afa43918a7e1e2c1c8874d06121ed4abb876122d24dfc1d38b371756441c1b4922d825a48b2abbc7b50f160f3429f839119ee55dc1e2960d2c7e2eaaabbc53f0f160f343da8bab06d20eac09690dd291a3db2883c3af238d240e172957a8a7f1e1c10183912cbe240cb4291070ec21b74381967b0d0614fcabb825b2add59ee3b086dd05de1c0c38d96690d06134c96495770bb6096cad4956ea20f0e443c38903220d597e1e282f707ea0fc40bb964184920e12883c6dd05de1c0c38d846b0d2a539c98383f699b718cc3ee88cf0995240e3c582030722336c5aa83030ece1e1c88385c117d214cc2cd85e117a60eac09696410d5236ac1e2890315cd441e3c3967e99b75a0437f863d07221b74b3d84810d86092c2f086710f0e17043c583cd06121d9c3a69423220e5a1c430885f24b6597c63684cb19b55a1e3c583ab23c1441e3c385c1173e2dd45d3859b082e441ab3dc3910dba5a143c3820305de59eab42c5e1072159ee37f871b0cf219ecb3d8526ad0700ac0c356818f0e080c1c8967f8dba0bbc37f871b0cf659ec36e86790dfe0bbc38d96792cfb1784293567b810604041c283f6a67f0f445e2478b84062f141e8878b04e523fe2fb933e8f170e441018bc50e9a1e2c61f8b63060223fc61985330bee4d2247fc6dd16c60bbc381871b11fe120489b86ad2be653ec8f88c0d15ee45d605d8db3825a37ba47fcc1b2686247c9038897041e0b34165825f22e91e2e1018bc516c60c041b4876d0e9a1e1cb3d85c1186614cc2cd8db311e623fc3c5567b840659ec5e296792686306ab3dc3910e9a247c92d8671187a132c2f08c0cacf314e43009659226d0e461c8966b04061ebc1e58bf8acef3eb4995566fa80e0542b2ec5392c6f59bc2ed439184060e44b0cc7af17f10e46b3582030eda0c243d787b51a0a0604b2e8d010df20e441c5920912461eb417796372c3159c6a8282a28723340437c8181074e0ebc59d82f72c6e0e4490489232c321eb21c8c6e106120e441259670acbb59ac3d781810f6a3414184874d2cee0e2c42f883f2cba2ebab3bc6ff152e2a641d383af16760bdcab083f507e2040433c867b137d59d631d954eace721743e69367071159c638182cd22e20a82b37c47b0bc959b61d995dcacd71ebc6225669859608f496f532b88d6149a3ddc7870f764caab2fc74d2cbd599e35187acaccb1c0438d5663a3e2) (q (ReplayFast.packedGroup 6 0x123eb5a8c51091e1ebc627448fad6a31443d98c3f091e17e445b8513183922deb5a8c510f6630fc4f689ef0bce17dca2a85b51869123eb5a8c510d9e22dc5e4848f0f6630fc615935309963042247d6b518a21ecc61f8c2b119e235443b9125111e243c8b1848f0de255849ca8afa916f5ad462887b3187e1b3c615875306f6320c3108b672d8a21dc487879f265e0e9c45b56c5ad6a31443d98c3f1856132c2ee8c1099075ad462887b3187e1b3c61589ed13de320ca2a851b091e3044b5cd6b91115320eb5a8c510f6630fc4f689ef0c5618a42da85bd0b7e0bec1eb8c82ad7321dc265448f985613dc289851b183a3044b5c848ead6b178460896c5188e5b1c627875d18564dfcb5a8b66ad8f177c3db8c3ead8b177c61f96c50f6e313ab62c5df187e1a043dc8c4cad87028495856c189d65afe22f8446ad7b02840c348cb91962352b5dc2f72c5154462359510ad73105c3408c46ad6f0dec3bf879a916f22dc57d56b58f9e2beab59c3c524215ac6204846328295abe12d95bcad5b0c043ad88f2ad57174c3a256a985162432b53c14f02921df4a0356a58f2e15c43a256a38522129a8aac0bb0db24552217c453085d0c7e99783b703f20c7c48750db84ba436ab38c70304a60ba4b3856958e06094c1749695054959c6b3882ce8a3b08ac28e55538a26554a0a1c075028547763b891dcac4f0f5cb13535f8eae4d7a8f7c76f23dd57862fd95e0abf71b7cafd44cb8eae132a9bdc6d326f54f6602693d8881f11b4207516f8eaa45bab43c2e52d0d5a860428698ad3f211c98d569d882e585427b848f284e132ab28c6d12ca15a6e1148214a58b1b5c9624fed827a3fb2acec08b2b3957ae37195eaaca3105cb284827904e44cab4cc0830a4d5a5e8f68200ad1b17ec29c8481287218a498848e988de23a2b28c4f9091d56760418528aaa30c241e592e6a85b501c0a453cb841e0cfa9cec7812739108e1ff8422a7071c04277535b8dfa56726bcd42d05b1357e31e8707230d2c9e27e8c8691ff1c049ad47c9806e1f24a6347a9890217f42ed4729a70644ca0fec7c903f9191e8d1867122e1122e289863107f249dc3599311067b09246bc42738c8e1ebc3db833d04e6331a19ec7b50c8e1ebc24587b70e520e1c19e8cd68917122c1d586470f5e1edc3948387067a2e72245d3530f5e191c3db8729070e0cf43b68309164e31ac132824d238e23fc36c8d5f0176218464b82d7105612042fe87010a2644ccaa984eb03e25374a8a945b1a42395c72a87a9091623428e4c6e12391191e32387b70bbe09cc1d58b92a45b0ebc1d58adaa3930bdc14f95012795191e39491690f6a1edc1e6922d0bbe09ccb2891c91726330c58e95512a92191c17b81f12d0f094c150522da38e1ca48b487b72d0e48b42ef9650ad0f1edc2ef82730ed14f2e15093cb2ac1597e9088cc2aca309cc65f47298f6e1ca2b01c70926c5559e129870305d20b329a9c51b2d15333e27d8c9691ff471c43086fd0bba31acb3086330c6a333c3388cd28e531ca447f87af198e4d4c3da8cd711fe1ca41d3876d06122c9e59382f70dc249dca458c96a6a71ca41c38265078d14760f1851d03fd1ca63db88ff0e521d3c3b4c5df17251ca61e287b50f6e23fc3b487292ace1edc47f83a70dba177c5c98b1d049a471c9168861197e1d842f08c6126a61bc4380959d19191da63da87b711fe1da4ab3c5df19851da63db88ff074e0c242ef8b93163a471c916885f197e1da43388cc0a94b027c483539d88821652916c1f90da6191a47fc8ff0f6e09ca6b1c6fd17152dfe289961491ff1ebc2ef8b7f11fe358a8eec6fd0be61eb2641d65f07ed23fe5bf874d074e0f343b683091906485c370927711fe20f4395853323ba2e9290bc387078d23fe48d88af0eda4a3c3d686fd11fe327a641c38705ee0f1a5bfcb7f0e9a0e9c1e68309070e0ca41e382f719060f343b68309242e52948ee5217a9162e3a8eec74d06125a1a641c7011905357e126968d220d320e2ee85fb09761204289913724ee59e4275817f0db610ac1c5886124b6481c44d8c83099647725bfc3cd0f6a1d34184921717790cf63d7833c909f5a441fc433d84060cf46b182ef109d2cc672690610316406a427c3290f0e213c0ed9641109e0c246af86212459213e1fc8365079a0c243b6874d16fe213c2f383ab2d0a20ec892852b0f5a1a9c8f0484f87f2597c2ee84f70a264a3c5bf870307f20d941e683090eda213c6398c9f268611bc264891d12360334921885d067650741078b3125c3094c1674b7f909e2e9219ec203067a0bbc17295672c050cf619482030f0e0cf40ed964125c252bc0ed81d30bba593cb28817f273a2dfc56f80bb220e0ebcb49d31310c54b86a5781db0bba0ca43c3969306ca0f8c1c292e1048208ec16587b52a0a0a7c5a45693a73a1ed45de433d867a080a970c3090e9a441c42f883f0f6a2ef41d49350867b0fe41948787067a4b84b20816d2d254b863c3832907f217749708385048208ec3da8b4904a60a7ca809695aa0a0b3a970c7870bf614e404585b702da163c3c092e0867b0ca43c383f906ca0f34184876d2ace441c42f9243067a04e4b2096938bf614e404585b70b1a18c42c785130f0223f4ad48444aacf1db43a687b52acd5a46042808307095a3e3da8cf0ad1b209c13c565faa3a) (ReplayFast.packedGroup 6 0x31e62668cd50bba32142ef8d19156e2ad41e4956b02fe0f44601912f0ff22eec1d38b472626310e09680bb2b46244a5fbd54917752eb61e695dc967304b45dd4afb86062eea549c1951ca527b60d38ef28e8f1ecc15344999cc6182473242a7854e310c1e7849913da1784683449993da341c54983c515261d1c681870313da341c9be86dd18f248646628499294a13dc17c4a9398f22ce405d82a718860ebc66294a917591d1e63c874716722eb405d82a718860ebc12689ed1a0e33fc447941d10c220acab691330e1a07c40fc8cf90ec21b8c32d840b09211d1e36589ed1a0e0a9c62183c515f64dfc5499169175a1d1c6628cf90606105c1c4930910c12bee4f68d07078a1bac662937d04960b94ade82a5194613ec24c4a93854e310c1d58bac93db2a4c59c89ed17ee551c37087032c2a589c1eb921d15f6134cb3a49ed854e310c1d995512412248c48a8a931672551c9a18ca32cae27b463c4a93854e310c5498c2b1989198e3ba8662a987578c2ed53c58ede1eb2549c2a7079e310a34fc2232a71126667f888f152602b401d84890922102c20b8cf90c7617943b086e322d2196c24c8297092a032c064846f010e009c012809d194623fc9e2946289331b1436a86d91a0e2ce43b082970cb5124624c869f09214f0631e863b0d294c564889271a4b64dea8cfc5251be533fe1538c43079e218c1538c432a922eb24f6d3131759169e3b885f70f590a9e2d391d30b4e27b41538b39074e0f046838bad0eaa33fc487883f04ba0f541d282ff2a8e1c0c17782d1059a5374486919f0ce233e40fc900724e238e28cfc3c11a0e169caa382ef07aa09741d282ff274e2fdc4f68cff121e490c3b98703059a083c19d836507ee337c983822699ff0f0468382a72dba2ce266fc31104c20e92548c09f01852a3e727818b20c5169e1ea89ed054e2ce45d683b50b4e04c45478f6d025a3312547c3c1151e17922d3c2a71672169c5d683b502fe27b454883c11a0e337c63c956501764c4c7278e3912260c6cad14cdf95222a3e1cb82a71672169c5d68a8f1526060c0c291d913da33148f8812d1e8e17440fc8f8119f217e437295bd19452a461538b390b4e2eb41da818313da428c86e831b026a3db22d3c1f10b4e0a9c59c8bad15220d941bb820503ce50c46838cc50eaa0ed49ca812d121e20fc1934a91854e24345d685a70616060c4f68b3906b60d643b287850f06467c66f8cff011217dc37c82050f5a079c48d94310f9a4cbc6834a8da62a4cba2d3cbf7030627b41538b3915222a34b6c855b2c86341cb7096e30dae31e4ab296df017645640a494cd175a37bc0a9816b02da398c2e89313025a38b472785a71cca1ec448881d706ce22fc2fc888d2782530c24c5643854e2ce41e094672dca4ab43b08cc523e2590c5d656e593da0a9c59c8c792aca02ec72983b517595b8e0bf89ed054e2ce468383bb2dc231e4ab280bb0ba239945d681b1262a4c4ab70cd0708f62a3c5498183030a47643d889ef1a055b7e4f682a7167231e4ab280bb1c095b665fb89ed19be46cc2fb813d0ba23f8a37dc26d1f71198e37d866293db2eb415383c92db2341c1e88bf704ba5b7caa38703274e2a4c547818503064764aba821f23c647142e889ecadbf0f445fb93a704ba5b6468382a715262a3c38496df090206140c191d90d86551c4f6c17f16720edc1e482ef230a1b6c1668c792aca33e48d19313017607e448989ed1c795b7e2e893a6adbb4e5466256d9878244bc1e88bf6ac87590c67c42a7854e33e4b6c8d07078645a2b6dc75b025a0c92999c13523e24ccab6cc7f92db21ec468156d9854e33e431d919119462fdc5d6934312361f34989960918f14c4e36a92f4854f0efc15396d90b8a341a153d6d91a0e1bac66287f917ee4c4c63c8257054e07c49af88cf224a4d0c65185d50f755b663fc8bf7262631e43688bad15262a3c8e98183030a476497a87b12db14c4e32182572db61cdc18893c7175a1d649568d070d9e0ee43cf9547122212b498956db975a1d6412b8a93151e0e8c3fc8bf7030a060c2f091d91a0e1b3c1dc87b10f3e5b666818909232244949a18ca2adaf026c01856d587ae0b3495b814506f20d62b69d20723dd51561e79454a2b718cc8ad56cfad9e2fbab68cc0504e63152b67c273187507ee11882d9106a20643ec800703f50e360c0838ca627496c98956cd88c211129b2c47b0dbe558438d84b9013a51a290cc6e126c91dae3b59218ad97309c1398be0ad931c0427556c7984609cc5ef56c58b46080a667cccf18d55ad621d84eaa8371cd4398941aaaa71204aa9569f8f6a335ab0dc1d9034556ee13690caaae34e544788910a8ab17e43d6544b8c42176a9d2c3cf07194c4e17b944b26254c469ce844126224e940a391f2a6e7152c7b6515b882e1b448ad53678ee61eb2989c6e12a021c6a92cc6fd08de2344430891f26e60e228adc4f911d1206e40d885699071cd439895710b1531461d983cd2d3d313e184915b23c131360818528988f06041c74c3fa4b2132a61ac85d0f9a4d9c1c64c2ba72a0604b0d4c1d8e064612608c7370e6256ea5e4c04b009247ba5b3c0350072156257dd5670dc20ba410e871b08d61a524f7c6df238927b60db9312916f1ed4687448fad6a314424787b11899123e2478c472d6a31443d78681189d))) (q (ReplayFast.packedGroup 6 0x1a4a8a1c63d0c7e5b3289fc68f0e723bd63998ef49fcb1ce43a082b705660d6a797c23f040d3bd63cd846d2545366608b8d989b6715e42754d1981e60b422ebc7390c7618f4399868f047a175a686c46d0d25175e2eb86929a131c1422095389a070f5c1fb4caf88d214b2656c46b2781321634b840f190711ac3184c598f5e1ec42a74c43ad3e33625ddc70325212c5e3dc854e93ef1edc10187af198d27ae234922493bf080c15349db8d5e4f4a4eac7b70406294a4e8c9d11776177c4f249d1977627942ee8a0113a21ec44fb49d193a22eec4f28b1700a6008c02680791e5e27543d789fb0b6a19dc4ed842113be123c34085f3085a27ac20b911697772c5c6218c59009a278c5dd4c59809a2c5c0298c4309da181403980790a5e1c0424084f49887181458b8073003a01e44ea85ed0f661ee43db8a0113ee27ec3ae96b3127645dc2f089d10a4e13e48a84b17962e275430e807500f218042e14b178c3a01d403c85cb162e18744f287b90d0227da58bcc43140212ec03c80730c3a59f458b8a01188718743d989e497771ee44fb4b1793d618744f285e70046013402780790b2e17844ed842513a213e4b2884171dea22347f281ad1193232430d4aab807e53f20a6c45f029a15e4016844284372eec10d8aab162e17dc6784b178bbe3462555c53915562c5c89b8183030a17c42f38a891516341466191d9040632bc3ae877d286e450c3a24b17955617c42fc8ca09557179c3d585f91556177c65883d5226e06140c18abf0a72310c58b8257285644fc1ce4c43a26e0efc58bc5dd190e2d24ab280bb19ae47c46d98bbc9557177c55d421b9776310c64187ab04352a3605d8a8c9483013c0298594947f290451f8030843717742fc8c850bce086cb468b8b192604b462c8a3f14821fe41e98b172ad602ec8f895651bdd086e2ee85f9190a1e142f387af195e57842da804f287610ac6568481226e10e421d81851a062aac511821a9a071e144cd821ba44e0f4c686821b24bd2aae3c2943b08560ee46818cd1155630fc686875f1a11375610788ec995b31646568b8b1a074c4c654c8ed1222083cb694c858bce32a46818dd51909450e6898053227d375629c85db03061df4af092350291340e654813b0bf217742408c9318b22e2c3a98d02995304ec2fc8ca917165a3489b81830f5e37546574ca98bf232a4649968d226e060c6ea955c995317e42ee8ca918b25a3489b8183190a3756af0814902da4b0a654c7310bf2179c9898911121e496c903883f1baa32bc2da875f287610ac265889b19525a34684513f8622450c6894c838bce17c42fc8a891516328489b8183030a47645d583b9198604d4101812d195e1df489f8c81249a04ec1e88c832b8a0e641ca8f6c990704ec18083b90eaa2a2c544873719061d7c215843b19ee00c4367826125ea24444879207107e47bc192820f2bad49362f885f9194244dc5d583b915160614544818323b205fcb1e875f19ee1b3c97a891310161fe41e988ed033a4e4448681b71e8d44fe89b85392cb24c34b1e4c43988634662fb85f119b9310e2fb8bbb1a32060c0bf85dd18de1b54621813b23660f4465c817f026a2e8497a812d0772244c405819d03623c241c98f0a98871b5465c87530f3a1fe49808b2d1742310c3cf4c9b8bee17e464d4d198bce17742fb8a7718de32e453d8ba1096a4c4c1dc812d077e244c596880b0176068c0d581a09a271cf4ab94d0d8a720f4c68996012ad5340e1dc93130602243c41f8dd526a232bc1b2877d2851335629c877d2985307e20b92fe97772eec62a9371177631542ee85f70bf230dc60f8439226e05fc98585f9183e17dc61b8c2d0ea6304c36a89f713e6179c3cf891310162da40968c3f033a31240e987af195e16d43be875f0c621e6c28a9166990b1ebc2a74c3f8ea61b5461f4c5385ca0a8a5ddc5df17750c363c2830d0e892eee2f88c40968f031406586e1013d2ce61988216956f043c99a4ab580a654a21f7c0f32d220fba2a7ccd50a9e314c55a8c8504ba340c1e092ad0e6e0e7255accd518062d1c244854f18a62ce455b8ab51a1a55ac0bf95650176076489f8d1907762a345dd513f8a9e314c65783c11cb60ed45dd4d0d8a9e13346294c038912153c6298b39195e33546868c03077e4ca4abd81d907a2133483f90f52a664fc4732819b1f0134362a787f918a533562a783d518a532be2f88b388a9f2ce42f8854e95f70ebc05d9693227d153e681854f0bc232122a7ccd50a9e122457d8601226e32bc5a3956501762eec67cd1f119df04b46fb4caf8a9e2bec89b86011a0633541e28bbb23e204b41d58f7695f7340c66a848916721814657852509f22bec5a383c5177604b41d58f73295e4d1c8804afb995e2ce48a4964b110d159e11a949e8a9f2ce467c8cd50a9e1d6c5dd454f8bc2321466a854f1a1a45a45dd83a7078a04b42b38b468a9f17846428cef19aa14cc59c938f0ee22bec2a74d078eae153a681ccf9167133fe11a924c99f31ecc68c4cc5a4e2247a59ccb39054d328e9b492f498f31b5c1dd879e97ef0b941e34b398bbe34642ee8c850daa4c8c59c8c5307661e7c484852b079e2fda59cc5dd099a31e42ef8d1919aa321459c8b4704ae0efc5dd9333077204b41ea8f6c96730eec9ca80bb1226202c59c8ab7156a06840bf83d52ad5) (q (ReplayFast.packedGroup 6 0x18ec31f953081a712ec0694dbf8a3e47ba6dec2492409349e0278d269b771d64afa4db984062e4a6dbc249232d36c61ef93c29b4b1ec45fc4d9b8c260a9a6ccc16b03bd364e31d863d1b2536562298fd29b271c649514d8f8a66155a6bdc70b0d2535b638d868e962f2c5c1534d6187c60b426aec6b70c761ac431e868f271e1c6a091c1231b8e12fc6e14307860e35842ae855f1ab935866e085651ac1356e0b5938c9a93013c08b94948ff704046ac4123898213146df400d801a35248ac8d8f1ada048c3fd8d7b0c4236f40de8d5a9b1f1fec6bd800d2a863522699c7390e7e013c02985908adf01349a64123801a35243fd8d7b02e2048c2e88d6d03be03e4079856f1a6606e46ad4d8b81f2077a3fdc00d1a9245643fd4d7f895a17923fdcd5b001a35240d281ad1ada1fec6994d27821e476268cc2f729b92d6e2569522919b03e48bb802527e11fee02695a28fb32ca405d8c6c824700346a481231af61f64aa18d6c8fb31ce439f87410e6605fca61456f82e200f4027810f25320dc607981de824736f409181ab1ad90d0e2d496c50b5d048e0068d49007a06c40da8d5b1a66013c6cc400d824600341b883f7024635ec0cb8da529721fec69388cd0ba2045c1a141238fb21fec69380f906e200346cd81230e7218ec3208733260e077c2b7816b02f2363c6ad93cd1b761e6c10483310f122d6a3fdc195033635ec6d283df001a0dc40ca8d7b0ff651a4983856f8d6e1afc31e8641044e15bc1eb8d188ff706546bd87d986e236540068d9b0e721adc35887330c5a18ac6dc8dbb0f361c6c38687890a9d15be39c874103be05ac6c9437186e2349c0ca819b2c8635ea1b8c00d1b3618f432080fb0ade35fc6c782b10472089c1b88db125fe36dc0b58db90fb2077a2b7cd7b2972065cb518da486e31fec0068d9b292e362c18d94a502be00d431e864100a208e4113832925fe15bc901885706e115be07d803b0e7218f4399844d2736023c6dc92350add1fee02480450ff552960068d9b046a08cc6ca94971b155256320863f00765b5a6dbc00d1b3603bc0718db68ff71fec699539b889a116422896591b7536de6ca8d331afe1fee1598d8e868736f40d88d5a801b00341a18d7a801b003408083e31b6255dc3ecc6270f5636f21a1c343001a0654a7d8d26868735b41a1818f1a4d0d0e6b6834303224e6a1a1cd7b1ada0d0c0d38d32868735ec6b6800d292a06ac6de400d801a205c01a83431b1e01243fd8db71b2a08b4a528d7b02ba36e438687d9147152966db834307c651a635b86bf05994e6e1f48da49b6f57a46db8d3303665a4a6dbc3ed1af636dcaf196749b6f0d0c6c7800d102e529c6c58d271b6e0f9c6d24db784e252ea3fdcdb90c76190407780e301d236546998d272bc64e6ca348da51b160994a5d43438fb236e41a180ef01c636541598d328fb31134b3e4343868652941a38d5b02aa592c01a87d9106a595cb468d94868752941a18db1068e356c3fd8d95056659423fdc231294e362a006c6b70d7e1feca5b94a5068e0d0cb2b83291ab636c41688155021207240d781bb027e36f46bd8d6d0ab603cca628db7001a54746dd567d8c7618f4b4f8db8a96f59f46d894b707c23652a5bd67d1b6252dc07596cca96f363c116967d1b6201244198035296e5b4c3ea54b78c7618f422694b6ada70574b66c3e31af55a7e22c8dbb0f32539ab49c3e11b615a36077870d05c159f6b3e86b70d7e0f2416654b7a96e0b82b3ec3ed07ce35ecb3ac1971b49595e122863d0c82089c1588347056636c46ad9651838a34cab25c049008e363c1a38d5aabd30fb46bd4b5b9b16352418d8b5a9aff35fcb255309821e4fc26bfcd7f06520cc455b8d5a9aff0d9439c863b0c7a1ccca4b96510662356c6bf844d271e4a8c3cd8719261236e42288db69aff525cb28832d1b62595c6bd96751a92362c18d815f1afe08bc024920310ae57a41ba567581be0adc6995659a61236dab2bd4972ca20cb41f28db0aca335240af822f1b16078c18d8213103e21441b7564b845e525c6c581e30426207c42896511af6592cb2b8d4902be0dbab2bd4971b1659446bd964b045e078c109881f10a245646ad815906e357a41b8565182c6362c0f1822f0426207c42895e906e5592ea4b8d8b062e590e1f58da4abd31e1c9c7846d0f1236eaa34c09928d1578e04c80c2916f316445b8d10abbb57743589615047a32b2aeec2ef0e721adc35f87410d621cccaeb96152a520f5c1ae82d107ee48d407b9506abaf0deca524d2f9a5e06940d38d2aa27f013402882d49deb1adc35f863b0c7a54a416682ef227d355639c863b0c7a3bd2697cd55037234baad1c03d0c8218fc0508111006155ce1c983c6aadb18ec31e868eaabb0934b3355298c7a1904a7ec23d044d52a6045808d070950ae35b86bf07ce50aaa52c63d0c8251aaa4fc561019d50ae1ed82cca647092439c863b0c7a1ccc9719237264550a6236938ea4f349e469bc195031634da9e9c24919594e3e12393c09e5f18ec3208f2ea6d31adc35883e70e354cd604385190189354e320863f00f657a2696cd531a5a06b46b35279a4f234e2991c6b70d621c6a986c3d724414c2631e863f0af2111a97fc7390e820d7415893cca52353eca61524d84862aac236934aa44b045c46651ef8c7618f48a8c087010a) (ReplayFast.packedGroup 6 0xfc03f808103f222ac1da812d1c6e300c0ca89b3208e0154a6990aa8f1739a43c58f659eca25e23c5c3c11cd207ec03f80810f16273c34c935313a91e2e1d3874b0da60c0c7b2878b14153d962f189d49cd3178451349e9807600fc02090a521de39541f095ba93bb27a44ee405d93e601744b04c0384e627641e092d30f6a1cdc9088a6093d327a453385df13a927a60fd85df13be275455189a30f9e259493487b9180527764ee8ac325fe49a405d896c93bb2b0c4fb807f00fa01ec04089dd00aa2b0c535803d007601044f4859b14fe17ec6fb854b1cd527a603f807d00f602044ee8055007601044f48e691eca39aa4f4c07f00fa01ec04089dd00aa2b0c535841713d22a9a7b2c5fb0b8d27a601d89e91ce2187c9cf49e98c524e7a4eecac313ee29ac56189e913ba01fc03e838513523d9497f93cd05de18b41ea83f69ecb00f4020812d1ec94f3620b8aa7273f5a2497f539b85a24d368d782caa5ff1ed43d78abaa55f4e9c18591e9044a1e0c46f5299a5321ebc3db8a96a5330a9c3d98ac2a4e71b6c32d5241844a4a8a8bac6332481426e137909a9fcf49a454f4fcf9e7a38cc0c790009f830efc40a4f69838206e47da4db39d8e06f47454ca9a08a0c748304a8d9ff24e7c7d54a5d8bd65102524c75f225128ce37682a2945f37b479a818b1e3d283e0b18f68940b10b48df49e9939209cc4ff49bb93d207ec4ff43c3937607ec4e4405d878601724eec9c913520da456149d38dae55724c1d4772c2925f63ab92ae926702ec1da812d2b6920663d58dee8f7708943cc835885332aec3da8ac280ab015404794f529ee0a643dd881901b2177449985f9140924ce2fc8983149224cc4e983cf030220cc4be49338bf2260c52486d50ea600f49d3912f074e1e7c489880b126604b44be49838bbe1eea419c3030eb61b54419493382fe061c0ce83d9036a06dc73f48199032260ca7b8055011e0a640a589329307015404782990f7617742fb8819141d24ce2fb84810e121eec4998983129a49a4af98a770f6229fa4c1c7bb0176260c2ef8a7e930700ec9ca83bb1856244c4ee880b274e0f640bf8e050362067a499c5f7038606dc1e789dd0ff244bc2ef894d13060e9c5468a7e9033120438494f729ea015404782990f76177489b85df02fe061c89783d9103224cc3d5803d007628bc20b8aa7239a26a48ba896c945f00f401d80411ef2397409680bb077e2b7a499c055011e0a64a7b94f50f7644dc499818692c7105c8964933a25e0e9c3a987850bba177c89b817f10321b543cf891310160f6401e85e7126606740d081d3036a06dc9398e7f091a3df431484d9287524ce2ee85df226e05fc40c83d9225e04b41d387530daa1e7c489880b070e44dc0bf84810e1200ec2f389330176067c0e981b1036e49cc3d88e050a96086c73185131b6524ce1df892c903344bc1d383d9070e28ac4998819025a25e2499c75318f21ec449f926904352066489880b033a074c3d887af0436289c17787e386f60fda3ddc03b00821f8c2f889870f762a5c40c8a152bf61ec45444833875a211c1c547bb890217840fd87bb142a2a0c3e78950903312242f2481585ca56aa14cc055011e0a642f88a528fc717e42f88a328533015404782990bf228ba14cc5e700aa023c14c94f529ee17dc52691e90bbe29740c38a6b0fc6177450587850b6a2604a1d9313085632a23f1c7af14cd0a662fb85f9149a44dc51741fb8ec257aa05ec5b526d502961e2805d84a61baca59405780a2013436086b905a9015602b805500b717dc2fc8a3080ab014c02785e700a9015e029804d0bce12048a740558f0a46da003c23d08c219b43494005808a3a7c0028e0b01e2001a002c00504ca011474f80491f820acc7e3826d121a3eea003c00504ca011474f809922ed001602e80a5008a3a7c0028e0b01e2026414e81fb018d001602e80451d3e01247e082b31f8e0294003800500ae016c16c8835106620643f180bd00aa3c4c0ca8fb507d23f3ca058fbb0532243202ac815126612240248fc100aa0874112821f008a3a7c021803d12c63fac07b84d9011e149c22284490b6e00a43c293b292c724cc244848d27da3f9a499c45d08b63fac2468fe680bb01540228e9f1fb644bc02e8e0b0336064c7898fa102225af202ec0491f82011474f82b31f8e0174a8281fb80923f040228e9f05663f1c05286b50d5e35941b086ed0dbe3fac386896280bb02940228e9f00923f04132826b04de3eec70590830dca4e8202ac0451d3e01247e082b3014a1ad497f91711266015414f80f10132241202ac93300923f040228e9f05863f8c052829d1c1601547da81a91f42028494c83bf030d0156499826500923f0497f91711f76011474f82b31f8e015402b805900ba0fa40fd8fcf063652bc789493380923f0497f91711f76011474f82b31f8e24cc13694dd1c1524ce0228e9f00923f041618fe307a224ca97fc0491f8219b440a442388b6108a052c0451d3e01247e088151aca029415f82c701aa535436140a5808a3a7c0248fc1102a359415f80a50576036294cc19503163c4c0888fa0a32f46bc9b14fd3850627025cecb9b0f5e2e726e3c00d0816351c3d594b11b9115be01d86410c7e15ba6e1c17129a534ae69a81b11a550b4e31e863f05a5364e2358d929b831144901400d801a)))) (q (q (ReplayFast.packedGroup 6 0x179402e856a80ab00f401f8019007637943ce829904ba0f5402a91d3074a3c5c39b873d03163cb41f4879b0f621ecc3158a890bca017636f807080ab00f401f83d51e8e01f403d801700fe02042e88f4d00aa05240e48f0280330c7c03e807b007a00fc03f808100320f547e0805d135225b40528aa703f204b47a381fb07a2272402a85d11e9907ee02e80a5154e00647e0896d063e26a40fc803d07aa00fc0968f4700763794455807d002e4e9c78b89c90292062c7818f2d065e0fa47a140a580ba0a643af8981145600fc020865b0d5e19cc00c8fc112da26a41ea825d063e01f403d803d0076005403f8081025a02ec2f288191bee17442fe93a722da55d202ec01903f60f0402e894d0bbe1ee4541405d80320a643ae83c124223f041c380a512a20172052c31f1f820f0414c875d0f4e1ba4052841707aa0974a18803b00820f0c4b880bb07a239721e1c7cf063d029601e803f12f244ec49f4019863e00644dd89ff014a24e44ba87cf0bc2273a00cc31f053201fc0408019078627244ee89a9025a151c4b69269128e589c3494547935200f401d803f04ca0f1c4558ded154e02ec3af898114550f0e00c80a50a8e1c2c1e1895512610f0e00c85470e160c7c4aa83c312e21f3c2f089ae92ab0a640fd801700fe02049b583d70d261a4400587ba8a8f07ec18f8547074e25744aa899b153e4de44c349558a8e25741d38299063e01f4040870305de1b744ca936b12aa23642e14995878625c43ab89878da658d24aac2ef053201f403d83d706f602f44aa495d8532029403e807b126225849b583d706f61c0c17786dd11b225560ef83f68a8f029414c875d129a48444aa896080330a644ca89870032151c4b6944512c1151e18f894d0eae18cc3b9803d007e09344aa89a9075207e462789b30a8e3d124aac31f053200fc020875d0f4e4844374899b14460ea40fc84172149253614c89c303f61d749088a9e8033261c1e6899506121dcc194831f0532005c00c83a7129a471c42f88632412202c4918955138607ec3ae8a9f131e0c544fc86770eb604b454e86f9265a1eb429985e70c2229c4aea8cd492ab0e9c8e3886124b60c7c14c8955157601c436f8a2b082e26ca4aac31f0bc24dec2658978929b261c4ca8329063e0a6400b801912da25544b0875d0cee0c544ae86f9129a233c26589d4930f27644ca8329002e006418a898712da25462ef8950930f0c241e6831f0532282c1b2898713521d6c1d4941d13d2217c41f963f06422a9c2a38673265a2ac24c3c31f053207ec3ae87a70dd21ee42ef8987142a1f3c5414a0b8e16282c14c875d0f4e1ac40fd807f0102289c5248a4d8ef61a4a524c2990eba01f4040879b0bbe170a513c2990efa5712505c309079a0c7c14c803d007e26a43ad941d1a7e217cb1f8aa70ebe19cc558932d0a6214cc3a2877d14fd27664ca8329002e006418a89d90f720f1c4fcc1fb0bbe2a0a4aac96d03f625524ecc9d913f2282c4b685e312a31ee44a84a0b879a58fc2f089a893f30f344bc963f127d27661d386f5063e0a6420b89b30eba253446784ca929b0c7c3ab863306120f343b98299224a14ac3ee87ad238e4c6c29985e702fe33544a649b392da26a48e396392259265618f8299007a00ec00b8015007e010412980a505ca251c55382a3135204b43768a2b082e061c0c08f22930300fc02086e50cb5251e01f80411491232e36c920e8ad715ac3d887b3151115ae54b87b915750c7e2b58299136627e452c88cb14c249a44a3899514d601c436f8a0b130207e4180875100fa00ec00b803f0176552c1e3831f07aa052471c832f1bf9265614c875d1196298436e87a724d2251c4fc8a590ad626cc1e0898113b20f34b1f48cb93f229642b589b30ee601f401d8017007e1bd43d887b914d6294c05285e3128e282c05d898103f2232caa583d507be27640a48e2322ae06c46fe48cb817600ec01f81f92a9638e41e083cd13b115ae14c807d00f601fc0408055130227e452c899514d6232c53087b914a64dac1eb80a5017a165c4a38693149a4dec34887bb0ee2233c2158139113a15aa465c299132a29ac4fc8a59130201fc03e807b0102015493486dd128e289c529936b07ae0dec17796150b2e0fdc27b937b03a6232c30d4a2793f229644c09269128e07e44ca8a6b0dba01fc03e807b0102015401d803f0bc6282c05d8e3d0c3e58524cac9f914b20a644c0879d0f621ecc5308a530e0649a433b807105de0f5c9a989470d6a282c166820f132a244498949f9853207ec3408a6b0f6229824cad25b240e4dec44b899493bb26a41d3912f13fe0ea440a896c93872a9c3408aba93470a6401f804112c61a0432d86e712c1259614c898f0d02266a3c5c6dd2c290a6614c87af0f15258e7f389548f170a643c5896524d231623c5c9a312c627e453382990f164b34b18890892c7258c533829918b21e7494c9353144e1e2c966891310164e9c4d1817f2701258e14c8a6718b21e7494c9353144e1e2c96689090a56244492d82ef0e06006403f89c3238e27e412e83d5059a268c113867112c62a8a3c5c299076e268a14cc2990f16277405289d58bc224fa14cc78b12da49a414c478b93ba1e2c5618a2b13aa4d4c97f4c038ee6313a3c5c1fb13ba1e2c2f08a1c8f1739a47b2878b1cd201f403d803d0076) (q (ReplayFast.packedGroup 6 0x256e2498aaf006600dc01c8035034606840bf801912b645544529185226620b444784910c2a154452d518589262abc1269331091d287e2f08a1e9a4f14042484a73806e00e43ac864a9477229441f95d30e5a0c924c9d25723c5124e24987b31509124e24987b11551124e6938a73230a264c51d84930776256c8c8c7032ac1461e01980392b414616693888b10ee4612539cd2714e5124e019803909ee146c2498a1e9a4f1b3c6934a7394e6244492d9185a3c6349e54d86810f5e2ab2539c79f0ea6296a4c9ca5b14e6287c36a8d27006e00e401a87530f3e243c452883f0aae1cb4192899294e71ec455487010072003453986d7230e256a539ca5b0ea61ec45548701007200348c2824b1a4e00cc01b80350f3e2444487890910562294295827b0aae363c4ad872d14e6464489b95bf091d478e01b80390ea2192a693c3b91325005600a8d2693d700544f551df802a4c8a8ecc01528a12ad600a8ab4a3430054ab5518f802a5b528c0c015262145d600a945291ff005447f44b5802a12d28b6c0152b8145ae00a962ca2cf0054ac05161802a492a89dc015231d44b600a9226a25700549115121802a546285ac01528ad429600a91609fd30054a2344cf802a133a7f3c01523cd3f0600a93b29ecb005494d4f43802a4ada78bc01525c91f4e00a87d29c2f005470b4e69802a4a726fec01525410df600a837c9b8300549294dbb802a48da17dc01505f5365600a91f29a9b00548f14d19802a477a689c01523b1335600a9120989f00548c04031802a00c2047c015011d310e39e879a983f08b411a90b491e718cc3ac830111e52b0e39f873b0e6a59ba55dd4c10f4d2ac600a846924150fbe07a83ee954f1aec9b245ff8efa5a92245c5ff091527e602589f880ab093402a4aa38096365254fcc5918852a763a18d12952f080cb6541e38092078a544c6e12ce12a0e370969494ff1b4c6dd4979814e25e240ac4fb10290c36320830c94ef1bf4a2a4a2b8e9a4cea4cac75b14551ba60db89948afb03dc2be456b847a1ba2241c4830ad529c61ec92ae90fb14ec43e4005808e0012535c3d705d608741654a678eae5a72478c75711e11f26129957c83c7078c3e44a6185d2593a52cc3af1a99088612d822094a71e0caa64a49a2a64ff2515c3032d09289e3ad935094471accb1042dd8a420b7250ec03925e1285636595ce9417005423682472471101e336840693ff0d1c96e49f981da37024f9d3852b9927a61d9955086c70d8c1ad811b2ab5278e3ad912a93bb00540c286b90902579a4ecc813027527563d88a98939f1e04aed49c98f6a0a9a4e1c6af0d6613ba4dfc6af0d6a0b3a4ddc7032c2a0bbc35a9248936708b496d49af80a6013c29c877d0b2126a6029804f134714e4a74499b9fd212fc7f54995809a013c4c7c1b3035e3a7a4c3c053009a26068478ec7097e422a4bcc01504c246824bac6ad0a1e11dc380863f0c7a0034a9b840b09de3464afd4971802a1ab4123850f0e0211dc4f184eb22e603d423091810e661cfc39c93c10b7648d42c7496d8cee45c24b2c34d0e8913a627484e10d85258e2ba931892c305b4a6785030292053c2c3940692bb00548d3916a92ab0264a994951802a459a4a6c4d301b214b429380a30e0648ca4a3c0152a210dbe0af831b06dd1a7e12087450036195434c94e70dfe1a7a49fc03301ba1f2a49cc087010a1a5a498c01521a209244df490b8e921d54485492d9f0239fc0e38f0a922700d40198de2904f0054b0095c4902b11bc37b84c68fc70b949b182cb235a54021c7c8cf11ae14ac417838f031e09ea38fc6ed04b202fc15146e986ae54922b5c25f01ae02aa2acc50109f6306a2a8c5590e3e15422a3c3d90e060f0e12e82cc863f1bac14f82a503ce0822158c01525690a661ae82b106bd07ee00a804f24a90296ac283f4810337e40d68dce80ff1b0425c407d836607147d2407b832a062470940718dba1c6a02ec7010a2617f4a174055875e07e4413941c80833d6c722819520b500ee18e831b1c9900663ae937e802f0c048ba401580321ec400a80190f3a0c7c14c801700e21b7c01d403f85de00f61eb87e280770a643409269063e00643a9812d125a263cab88978802f04b44cd401580f6006400a80550f6200641d8838704ca00643ce803d00760f1c0408ded00fe09b40fc8f5905de266a00ac019063e00ec01f804104a649a462986c50dda005402e8a7700fa288c4cd8533183d005601f807b070e00ec1298c530d66005c00a8539014a061c2ed40a5807e00643ce803b04a6314c37685fb0bc9010603d838700320ecc3d8831f00321e7414c803d008201f44b080710dbe24fc20b83c71edd01ee18f80190f3a0a6403d80a5125a0ee402e807d12c201c436f8c3f127d02969348815077e01744f9407d8532268c3af896280f7015400c831f00ba01ec0fc807f07764b34489880b010201f40e98304810300f401d960c80ff0a6403f8a9f14461d7c4c0407f80321e7414c868100e21b7c50e407d80320e9c18f92cd1226202c3ce8265078e0f5401e803b017637bc9cb8de280f700643ce831f053200f401d80411336259403886df12f2105c05d8df080bb1ec400c4055807a005c00a803f00aa01740c38f1680bb00f401f8019007637943ce82990326062c7a28f2d07be3d1c3d58f4d0c42) (ReplayFast.packedGroup 6 0x18c1d38181006600d40d08807107e124c3d9898480c70e9c0198037006a27f44d3830303020684403883f00c60c9213dc033006e00e43408aa50da61924933827a89271d5452d4337874e00641e085e109260e9c01b803914a228244a2897f13ae455436c824d10ee29cc8998a57105a223c19b868114bd124e00c80370072124c4e68973126e1d6c03291548927006401b8039006a125c3ad830300ca0c9442188a90aa2222c4038033007200d40d18555129e124c49e4555806a00cc40381a3006e00e48aa86171425125e0198037007200d44bb892b130a455412688a522661544416880b111e068c249c61509210cde01980391a4d0cd640588d4864703f429442758136061a032c037006a28ea02fc6cf132649fa001c7570fdd000600184930bbe000402f8aa51252019453e82750b7e16f434487991b82077419183c91e860fda191c59714d214cc19a8323148d0cd637c842d0be62462191c92914d216f42df85970646225c1078334864700e401a88db1146154213ac4930bbe017c0018001154a019453e875f0d0e1a243408ab906461e6c39e877f138e1be44948033006e0f44325891f123620ac903885d112e24041078a47066a076c19b82d705ca25ac366827504ee0e9c969824d13f90cde1fb83f907aa0e9caa889fc866b1c240478f430a2a035416786c123b50c8e37c876f06ca0dec4d389c706020f4409e92450c95019637c875f0b6a1df43cd89a706ca0dec4e38065123a4d0c8b18a470bce0cd2032c301006e00d441f832300c71d6c534405f8006124c000806300ca017c2f38337066a1a043d885f714e90cd63af85b50efa1e6c343868906f60e0c24b8053066a313a24bc77d0b6a49ea02fc4930002000c031806500be0cde3d886811479017e00184930002018c032875f0d020cdc2ee87b10ea600e40068035144217f424b88a50ac6154453a85970efa017c8c995151f09125e487931313310cde00184930002018c03286810f62297a19acf1725d1019651b8a570c6a1dbc37c8065066a26e401c80350ea60cdc8b1891d114a125c215805f1b1e29ba19bc039006a165c2da8a6f0a6615544509125113a1f743d683370ad10cd601c803506f61dfc52b8753066a165c2da8a6f0a6615544509125113a1f743d6856905fe0f24a0c433594ae1d4c2fe877f06f61e6c39b898d14ae00dc01a833514de14cc97789e711da0f4c3fc890d06ba05a47a64335807200d4866928928de45647c240658df21dbc032898d0bee29bc02f85dd0856286c32f943d262501962da85f714dd018e00180010926018c19a806513724d0c48e84978df21dbc46e865e80cb019419ac42b085a29bc109c5b500bd019652b87530df21dbc4c6865f11b61f3441e8a5b13ce1fe49ca895280c71ec4249800300c617cc216875f0ede1a0448088e1116a01944de837b0efe1e6c2cb91bf14bd019648088dd123a0f448ee406380c61ec43408a7480c71d7c2da877d0f361a041b2837b0f6200dc01a89bd13321d541808323107644949a140038002177c5608aa118b2177c56085dd144a01945218003111a244403140658db62dfa031d3131341000e36a91868003124c2ef82130da20004560875123c6235445480030ac62992001c6d10bbe2b048f188d51152223c46788ad0ea21814019803914ca125c8c386a50005017e3be95c28003084c2498001066a1b1c36891e311aa223c43b890f1152233c45687510c0a00cc01c8497230e1a94001931312fd000e02f806100ca018c01c803516ce155c2d7872500051b1e3a886d123c6235445485631362124c36891e3119e4494330c6f90c9717dc8b14563807200d46c7433580021d4436891e311aa223c454876f11ae211446788ad007200d419a8d8f0ea2158a19ac76f0c0a0cd42b1c6f912fe296c3308dd513ad0cd602f806100ca018c0198039092e461c5b386a50b5e000e45f80030cbd00063b785df0002271c19a875714d10cd636880370072192c46a88a9066a1b1c534433594d21b4401c80370c96233c89286f9066a179c8b14335919e22b446b884510a2226c21588970df223544549125007200d419a90cd0f5a29f42ae85630aa9214601b803506ca26b44d340018bbe00dc534935f119e235c45688450df20002363c039006a165c2da85550a6629f2000c5df07ae000433042138926177c50f892714524d4c55c876f0d8e256c46788d7115a2114952821310a2271c1eb800090a34d4c55c86c712b6233c456889b0ede4a9446b8845224a496c37c8635066a1eb44d3842b006e00d43ac83010fbe0c8c2b1836514fa16d48664335806e00d419a832d134e1d6419142138bbe4d4c55c876f0d8e256c46788ad254a235c42291250df2179c3d683c900020f444e34001841e00040308063006e00d4194837b04264f0c4d3881f05fe1d644288373064526b61808322924f1b3c8f18877121e124c2ee8927074e49fa493c6f90ede249c36791e3119e44943d88a2105de26b42fb85f9141a280c8ba848a935b458c3d689ad07922a161bd83f0943f287c5124a5b806e00d41d69648943f177c560935318b1256e01b80390c91124e2498aaf12b6177c542495b89262abc50f895b0f6e2ab24adc493155e296c404895b074e51143dc8aa894b700cc01b803924b6223424885011552296c340935f1535))) (q (ReplayFast.packedGroup 6 0x92c1c4886110be14ac92d883f22f6132c322831b03ea07dc4a48411082a049405980b90252462249bd1d9017624ba468c5970a6e132c4be88cf0e5a14ac0c7838a8a6f02ec568400f9c52388c0af823306360dd442987f1102e14dc097800f02162beca0545378c86105ca118e2e8a6b145c38c868d0e021a2c1fb8179227647641d6804d2cd111d623a86170c32443a23ad07d0c2641ea239c02d005e0c52238c1951ca109a60af81671f1507ce7d081ad1d65078e37e87ad23ba11043b98bea824f41fc7f181a5206d02c634080b10bbe049c2f08c62824f19dc2988499003207f40588cc9172a18d437c941d10c24824b308923191e110465f85e90c2232dcb098afa8163126400c81fd0a6251141d386770bbe02c45d88cf50bc250740968c7d10c2217c43180bb111a2294405914913c60684653961319c502c633b9445074e14c424c801903fa177c3c3805f0dba02c42f0964703fa2ddc36c80bb13221be431a824d0f0e20ac903966111a244cc13c8b8708e211cc16b82310e021a2c261961d12a247640a98897298e078c40b8107024e214c09a83751bd502c637c876f0c6a0c0ca0e875b025a218442f88632412481c41f923f1016248c5e4832503e614d429b8441126e18442f68305034602c423a8268926f178463a84cf8176296224cc681288a0f042678b65093204b400c81fd0cee123c29883a70bbe30f40ec85f10882246c40283050bc2303a267c499288a0f0433b848f0a62133c2ef8b630be2110448f925b099617845af44cf926e24ac2674937a88a0f0433b848f0df21ddc24c8531003224dc09685df0bc22bdc57884cb082e233c46a912511521eb43048550926f51141808499074e04b453f44998d021262495c68d0dba24ac9b54499926e4dac00c9445078219dc247875d09320f6c3cd877d16c22f0c5798c29184a1be49bd928d0c951e8616084d30d85126636e961505de1c0c9b5868b288a0f0433b8531003259a402694dd01ee25441fb91750f424b245798c27181602ec24c492b87ae24aa49bc2ef0dba1c0c46c9445078219dc247853100322d845798c29184e1dbc37c86d303f245ec89285f10f5914c636e83c90a624dac346892b88da0decb0a803f020244ec0bc835900a24762298c3cf0a611e86345870305de5854b34964d0a3e01344a88ef5129914c61e884cfa88a0f045e18b4d00322b843408bc70f9e17845e043ad86f60d6402882ef2c2a00fc8ec84c329e10c864b8897522e507f60fe8af907aa0c82127c5390bf6133c2ed41fd849e2ccc0fe87b9167d07f61278b3303fa1edc5a041fd849e2ccc19087b3168607f43d0424f9256093c1d68ad6849f14c43d78b410642093c3d0c3d715d1093e19083c9049d14c659f85df0f622d0a190c7a115f20f3c2988321126e0dec3bf8959092e2b5caa4886310160e9c0c085df163e4bf459945318f422be41e7818116861ecc5998b1f15ae20cc29847bb86b21eec11e8692928b428c86e831b1ed924de5a0893716821edc2ef8b328f430c844ac87a1168225145a187b30f622ccc59f9175007d25163d08b41064225643bf837b0782125a49eca931ed91e863d083c1126f1ebc5a147a1a25e0c865748321168209cc3da87af15f22cfc5a183c10f410c861908b3f0f721ec4599892b8bbe2d0a190cae912b207f45a187b3166645d49108ae903fa2d0c58f875306ca2b5c1808321025a23bc36a85318bba2c2a190cae915ae07f41dc8b4284a3148c290895127cd093e58f830903fa2d0c3b989590ea6093c2f38bad22ba2cac29885dd099e2b5c58585db02fe20ca127c75306121dcc127891b0f5a1a9c34d9666849f1d4c184967283fb1dcc4a989570cee511459e8ad7074e0f0431a86f915f20f342ef8b33163e04b42f8875b0f5a0c043b9891d123620fc91f885d06420c9429a853723c20d9c127825103f90e3e36981f926f60e3c53f49299eee0c6c85549279e6e06646f74497892e0fc2481c7f907aa240a397c72f2861246699983a30ba23dda470d1ed0851237647888a6915b02ec20b96b90921228e383825d07b208949d38a712aea028416a489d81164baa178c51705e203544e1871a90a3083c44b4845a7762ed43ad8ccc907b027ca96482d8066039c901472982b6114c2b08342844714e430082232cf11c9635986b90946027ca9946d784ba4e9c1ec805713b91b1e31d875f0e8919ae01a815d01d61f2a324c25d07aa0b422f9d6ad123515a63bd837b07ae459433f867d182236ec1f8456388ba1364963455596d22bf49bd8c48892f1d743cd8a0b07e5124e3d98cd888f30f045b444418df24f1219bc8a110761d6c0968995283e154a187c2fb0e35088e684823d044611043c187052bb646042c5939d028e05bc6ca89eb09e909ee335917080cb02ec446882b0e521242031c4790811017e0008337074e00dc01a8063077e017c54a89a712d6019424989c7060209ec5528a730eb20c3a249c039006600dc01a837b0efe0c2c47683d3121a0d748ac8de51e9212cc2f2427b8d021ee455c4065874e1a84366827b1571017e02f80650d921b5c4a9868112bd019624989850eaa4bd4487806514a1124e249880d122a4bd43cf875312fd124e01980352c35018e19b83a700c6124c4b98755092e4bd4487806513ad125e36786c913ce1a044f84493866e) (q (ReplayFast.packedGroup 6 0x218442f8863105620fc4058279132a48c40d149738eba177c24b9169255a25dc05887b912e525de3dc8ba692e730f465f8971825a133a455d3f30746082c39e831311564d1ca10496b8a66571c6c7495fa846464c7b78f23031a3ce24adc7b915cd25663dc8b1c92af1ee456a48ab876a07e4455900528c206249d6904692a702c44a7cb7512971ee45bd494983d2082a4a0c7b9185924f63dc8b22926f125c3ae92ad003202c4566492f8336066479f492b8a2a14440474927a8b6249c13582711c95249e84d8e3c923347ac7c04901920238b4835819b1e6d240649e8197124d1b4630c8617223d0b5635a86af059e0f8416a45edacfe309a24bc75d255a177c1e486d10f4e45a424b85ed2af64ca4a1186b5073a1d0ca33838307021acc32182ed0062313c20448e39cb63ddc0ca90748bdb177c1e485ed001e0b8e1e782e2892f0f248b4800f07e603fc8f681df260e01d4526849685c70f4417148d1a1f63ddc2a59104910f07f41da8bb28eef0f34571472f8ab24e2462045598ab2303427e8c088da3177c36846d383923e52368c3c907e20fd43ae87a728ee03ccabb46458f72309a321c6b50d5e44fa2f6d169001e4dac3bf837b250e125c02787ba8a6f00e401b80331c75104620891030c2241c2208c60d0c3241d2171c13b0f722f120fac90d041a0bac16640b185c6246c0fa800f003210440588b0888230b8c208891f24b64dec29b83c122d21ee463a453785c610443dc8c0c8823003c60983c1082114d639e92d2882345a46628c7e86771dcc19d438d83d2196a171c1f7001e10441d4941d10be229441f82e318ee1bd4b1f8c75071a1df42d38c6c871b1b8c181875d071a3182298c6d325a90b8e00787b9283a217c41f88a518ce0ea4181875d025a2654b6d89e306ca07c40fc8c6f18fe1df437182e2882307dc00780190eba104424c83c10f4e45a435a93330f7231fc10d8c67076a04b448c88ab0622082a24cc7b9182510563ae83c10e5d10460fb800f0eba31dc60686f507821e9c35a943117a61dcc3d685e714321d7425a91f118c20ed409685f71eda31b41cc877d104d0e3609689952db60d940f882e38f36196c2cb840b0aa107de00c8b090032003c058c7b9161d003e00c875d0cee511436e8531093202c42f0800f26d6177c17184112c7e2c344a08b0903ee11042f685e916060e3458341f78cee0b8c2f08019288a14c424c800f0eba1b749b585df03ee10461d38acd16f22d3c5ba91c7226225ec22085ed0bd22dbc5b9838d871a451a171c5df001e4dac05884990a6251141d386770eba0b8c208841507b614d220ac49908220b8c2ef800f26d602c42989445074e19dc3ae84150a6b1e6c3be853516ae471c43088f1172d14d61d38535088214dc5aa85e916a514de1d391c710c2496c2658769074e14d42f88440882b104417180b10bbe003c9b586330932511436e8677082a14dc1d38b551316471c37c838d10c259845c24415849a0e9c4cb8b57071a471c5c4841510c114dea2283e908220b8c007936b0162126429883a70a6a1104308860920f914d648f891b24b6217426591c716a1104617185df001e4dac29894450dba19dc00c892f15b22b2456a877708220f6c1f3838d159e11bc27c85ed0e0659a406684c888230064171800f26d62b2433b8ad90eee177c56a80b10a621d743cd877d15a61be42f487ad123e496c2658ad085c702c424c8531288a0e9c36e82e3025213dcb0a438d8d160f9c261895085c714c424c80b12c7e177c33b8019163a2c842f8844103ef07d448d400f816219dc298800f093207dc171841107191056319935a871b0b8c24c824d001e1784298867716de2de41c688612412481c491890116e616d45ba85ed08810e36a2284990a620e9c1c64411849a165ca2283a708222e04478897d10c25842208c46f08222e5c26594271195104623786d3049a238c4678887099645243b442e380321b7405885e1001e2b3456786d114ce2b420fbc2e310c2496c0fb891b016214c424c963f001e178400c892b0822132c589934315c91046581934315c50eb60c0819c85c714c4aa4849883ef14c424c81f590ba5522092c5f12901003e007837b2a8102e6831904906363cda007c68b0b2e02c424c8531288a0e9c346878d0f1613dc28b862901721b4400781f503ee1d5c265841712fa233c982872d024907de0ec8b9283eb02c424c8531288a0e9cb1f81290032076458e41298eb20c0c36884cb082e233c98281258a561aac1c440b98bc202c431984990a6219dc00c875d01720c0cb1f875912822c3404785bb160a2c1c29987750fba0cda05cc5e1093219dc00c8b75159a2de44bd808f0b762dcc3ba86f900bf17a48ab400f8f16145c36e94450bc20064380961d268e02c432184990a62003c02f963f017224dc0bc94230a6e105c79c40b99bc60f7c6f7405f801e1e2c28b868d0dba1a2ca2293470bc214c400c805f07be05e489d8f6323b20eb47858051126a0cc47a9405f801e1e2c28b87190162190c00c94250d1a1b74a2285e10e02587434593470f0e19dc02f870b1e62378c796823101ce0b8c41c94231e72105c20a894912961f5c0a9808e801f1e2c05886430032509436e94450bc21c04b0e9347093214c43c3867700be0e9c29a83df001e23446b887592c7e0c0c36884810d86) (ReplayFast.packedGroup 6 0xc007882e85af000c16b85e317250b5e5b88003871a003c2f08499129612641c685e10006068c007801905ae508c2ab8757082e0c3405d8559092244dc30095650c1a39aa2acc88b10ee5722186c30d0a0222b2186c6050a4a105c0068479171602ec12684f922b6399c37880c90f4a027a16bc38d093218142f080030efa068c1e0800f00321d7431d86e30d0e464c29c95c505ae4dac18685972ade577c0148485081627cc06491370bb614942f3861b171613e42ac461b8a02156605d84911c3a37cc44681891191155e1c68499001e25ea24cc1a3074e0e3424c83030006093409680bc893304b41c685570006068c1e0800f0ab20e342f081a30782003c24c45598f9e1ee46244557871a18142f0877d03460f0400780190eba18ec3718687232614e4ae282d726d60c342cb89d12ade577c01495a9081645ac89b85510bce15d43978525114a3c3c79388c7034a186a1c6c5e100061df40d183c1001e00643ae838d0bbe30345b18c412cfe02ec096863b0dc61a1c8c985392b8a0b5c186956f005256a406491370ab2467a1c6c5df0719125e41d84158a56311a1c6c1a3082a17845ba8003071a1b34126877d074e003c3ae8497174e18cc3ab8417001a571417f8557226e05fcb1d87ee8aaf2dd45c2961f0dee23a224bc539034610544c5838d0bc2000c3be83c100321d7437186870ce61b1c5d482d70de60c34ab7876f00521214ad48cd50bce455a20ac12d0606000c12685e103460e9c0c08c4710c6202c0d080bb079e02c21c6c5e10006003c5d5897118ed0cd61808bc484ef014411e808e83ef52343cd40bd83b20604a558c468007178424b841504ee04b405e8019071a07f43be81a3074e003c3ae942303ee105c006919300062cdc57383cd1ef20f747ae870d0251000e0d184150efa0e343ae942304ee07dc096801903fa105c0069193092e02f41d3800f00062bac1e681a30eba105c0069193074e3de41ef8f390c3204a2001c4170a023e0c2928601226e3e140bf80030c220cd40ce4497882a068c1e0801915ee003c3dc8afc882b02f400c838d03fa09dc3be81a307820e9c3ae85e30b6a508c3cd836507b6523420a8ae115e20c04265926b144d105609686330eb60c0c4ca88411076496c2658ae30eee1dcc7bf8f790a861f7205ec019071a07f405e8415114e496c2658496882b09dc0968019071a07f405e936b0b2e105424bc5e103ed105620b855088031784578438d83460f040078019071a2bf42ef87b915ed0e362f0838d0bbe07da1c6c6730dc61df4343863b04ee068c1e0800f00321d742ef85392b8a0b5c9b5830d0b2e577cab7840b004600a44f9913722d6179c0968551114e22844469125071a1ee45a283cf08810e3659b8a1516290b5e239956f08420e3213bc01904ee177c56a42778032003c16b41a3801e00642ef81a304ee2b5416bc7b915b509de16b82770346003c00c893c85af00648b481a303fa1d642ef8937082e04b416b872d11ba155a16bc2d7025a177c0d18937003245a40fe841704ee1d64319800f0f722cb43b8896a85af04b43ae85df034624dc00c916903fa105c13b87a70d624ab4007877d2846464c7b783ab0f722bf410d84cd1f0909de00c9169034607f43ac86330eba177c49b84970f4e1ad435892ad001e2c7459b8417025a0b5c2f6841526662b9c180877304ee508c7bc8f6f12d62ca4ae28399226e257c7918525162a4eb40c984fb1be50b5e58e812d03fa1d643198303075609dca1191931edd09de3b2877d12d62ca20d1c75d0bbe125c8b492ad0032068c13b82d70162100402a85ec8803003c24b81a304ee0b5c3ae85df255a02c402a87cf12810b5e3ae85df255a003c4a782d704ee068c3ae84970f4e4ab400780190bbe1004211c7b916c5100605d86330bbe1acc3579169075e108c20084170f721da2211c3af049a1bd436285e724b2108c30087b9173e1dc48ab44238f722e12200c4230a4a100472b87b92c3d1006ab295850802432c38690f68847108c72a8429a742548ca3644238846585c21442d784ee068c3ae85df092e1e9c362800f00322da44438b99245a17c416b8757049a267c319925917161104640856904462d645d0853318050b5e478891e84ef1d742ef87a704ee0b5c355488797561f3c66146ab87aa25dc1f842778eba177c24b92ad001e254c0d1875d092e1e9c36286b522d24ab400780190d56221c9998277105f1ee45cc427781760e1c13b81f10f72086c2669145019237dc49389191cb6065c1f28e348d5710540d186330eba177c24b87a70d6a1acc3579169255a003c00c888716aa1da45d587730eae105cb5c86f50176262c8eb8491170a13dc35585e70ba218043d683a3173e247417f96808d5712d4275946d2aca108c72382b71cb909de05d935f11aa235c447882f11961aac13b488783f20ed405d88ab2aca390c954954a83471d742ef84970f4e1ad48b492ad001e00640d1933312e625fc0588887126632fa443c1a30032003c3ae91690f4e1ad499985df12fe1ee4443497f974e25ee3dc8bb292e7068c3ae85df0f4e0b5c4b989778d6a1abc1ea91d324920fd4a3b85ad01aa47b44a84887870e221c665821b025a13347bb497385ae068c1ea83f083471d7424b9169255a003c00c8973176631244438c7f19960934a0e80bb025a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c3c79d81ad1d05000e2ef805f00ca01543ad812d00061ee42f085330162068c1e080190bda19cc247800f2b5e0bfc1938334801f02c40d183c10032178402f806500aa1d6c09680030f7217b4339848f0c6a1b8c31d8c0d15ee1dc444591d71836003cade833504b625ac20595de8007068c1e080b100061d5c02f40b18bbe015418180650eb6017c00c875d0dea0e3429987710f7202c420a87dd247e24741c78336882b18cc31a81fd0ce62cd21c7c77f0c962b9a058c05f0dea02c41c6c05500ca04b40018019071a0e3c2f087d914b10e3e3dc805e871b017c00180190d5101562ef805f0032068c1e080030dea108c3dc8ad501622e7a007d36b00aa1dfc94380030b8605bc0bc875d001e51f403a801907ae1eec1fb83590dc62434155821f056a196c4ae94710d850ceeaa491310b4d0b5e31583f680cb017c0d183c10932017c00c853f00be000c03286f501631dc42fb915680bf000c0d183a7001e006416b80b119722e6459187710676332c3398cd10df2177c02f8cc286770934181838e81630b5c0588003001e0cec5ac8ba126d614cc2cb838d12fa17845bd438d801e2ecc0078673176e1be40018ba10ee2006456d85df00be2eaa19dc2d70162000c00780190eba0c0c3ad833b071a2bac59681fd0efe1dc42998673066e562c5a2438d801e0cec3ad82d7060602c4001838d17da2fec3b885330ce630042ef863517ea1fbc442438d85ae09343ae800f067604b4181800303460e9c00c936b0efe4d1c1c68533082a0cda1c6c46d19ca17842ef8c6f1492170c8a98cdd017605e40658df30c32378a19dc2d70606000c0d183a7001e006409686330eb629fc59685330ee21f7c442925b1152132c4f18b0f0bc62cda16bc0b10006068c1e0800f003230b45e58479186e2bf416b8673189215543e788d5182622a42f189e318810b5e9b5846d0b2e003c0d183c1000630dc3b88c2d0a6611e43ad812d00322bf4247863505ae0bfc1938c4928f61f3c2e185e318250c9e9b585970efe015431d8553114e481c44b820f06be505c9e142d78eb648aa058c00303460f041d3800f00321d7498f80b1185a11e461b8afd0ee604b43ad853305ae123c31a87dd10762284b6d81f103f2312437195b30cb50b5e3398a7f189102c60d1800f00060e9c00c80b117322b6c5d083cd049a471c299920912460b5c5db867326f22ecc3198c0285af11042f485df175502c60d183c1001e4c7c00183a700321d7405882d7165a125c09683cd10be4824452883f12465b6c0f881f919ca1b8c339865b19d6102c22085510c12177c66e42d78ef2006400781a3074e000c1e0931f016214cc3ad83cd0e56246c16b86610bbe320216bc7790eb614cc3bd867305ae07f431987dd0bc2233c2658b0e85af14cc3ae91c70a560cda058cb23238e48242958923016233443398531199502c63308cb880ab000c0d183a7001e00641b2837b064e0154058830905ae0e3456d8ba1079a1dcc12691c70a66218442f92091056490c49185df0bc20cec5d58b7b0b3217a48998d070882147216bc3270032003c0d183a700060d941bd8055016232e459191c7079a482449185df05ae330c64085e908810e364ca883b0a560e3424bd1c716590e363ad83090a661de424b40b197c62fb45ac8995108622a44f185df17e9015619381a306f60d9400183a700320154058838d0aae177c4ad45578aae177c354c7b91651155e181875b0a661de424b883b1329125e29587dd0d5247821c6c0b10032177c4ab42798a661de499c40b1864e093402a81a306f60d941d380b104f22654181849684f3177c3dc8b5481630c9c02a836500061bd43dc910710be482441f8923132a177c3258b9e80ab0c9c1bd8055079a177c3dc8be080cb1ee42ef8cb480ab155c19381a30f4a0e9c3ae85df0bc202c41c6824d283a0154430882b04f21ee40328cbe8aaf006429fc5df12b110067908ff9032a386216bc01906f619cc193800f0bbe178416b80b0864f068c1e0800f0aae068c1e0800f0eee0c9c1bd83650006068c1e083a7001e1d6c2008c49179630dc98f86730ee614cc513853f091d100600181a3078210043abc5df0ed1100619381a3291a0f9c1ed837b06ca0f041d384010bbe1d5a3f7c8a913c51da63dc8c328eaf1ee419a44018ee214cc096875b144e20ec3ee87b90c6a351469e848f0f561c343398d4f1a96187c61e432786f6000c0d183c1001e00643b4832716be2da42f18422864f006400781a3074e0f04001836506f61da43ab812d080207e4193927110811da63f78af515c22b2c299877106021da23f7c7cf0eef2da43dc85df16c51da63ab8cda861b009c18640b181622dc23acc70d14711cbe0af81631e011bde3b9876f0ee22faa19ac30306691bce0c7818b1e6d1b3607a808e8d5706ec7da46458dea358a30dc3090ee6212c98d42d78c362c745c98be105ae32fa30dc7b916462e645f18ccb05af0f3402a40038006068c1e082d7001e155e61684998bbe191216bc49905ae155c2acc3cf0921155e24c824d05ae000c0d183a7001e1d741e7914110c220ac13c85df1726330c02a8cbf0dc6019638680648933000c0078019127a177c58e44918302076457d438d8f722e4a16bc5df05ae178400181a3078202c41e78c0a862b013c0288358861b009418a42d785ae) (ReplayFast.packedGroup 6 0x290c8bb495b92b6410c11990568943102c00682c90582128253ec63f0c7a1af435b96c094eb1abc35a82cc94e72434981835a937304144dc489d9bc2227470a4a6fa27a27041d24a69806a4a0a0f5c02703d62412533d13d13820e82532d4a327e1297e0e3910294b311b4a31868e91bb11b48de48cfacf63112330c66107ed231e07388dc8103065404048ad919e231a442c8851159233e467958d1f8d279e4f3818b031237aa4e3c97d0e1a01ea4bec9c71e4e25f47ff49c7938e25f40c58df2938f271c79d400f801e23540ca8a5893735264047431d863a26e252dc3370d85296670381ad1bb5295e01394fc94a30efc96b4a4d862200c2524c09b072a061a506ca0d20f5291e2f683dd111d290e37682890d8501ee03d8ff0863b0c747ab83171e8128f639987410e7e39a250dcd2f1a59277e465929f10ca06e44ef489d8636383a442c0eb1109221e02694050132221a152c6ed054920be417889c9117286c51e81a7111528f675781a51d3528ee50c8f9d1d5e28de0e29032943328dc50c8e9a946f06fc0dc8fde94433b4480881b91f850ac607d82b0943f0f742f644e189c20aba50ec0c5053a027a4b9c3e71aa9216e42d8973034e069474b488f8032288450e8a1f111d28be6fe83c694530a44ac24a2580061792510c70d0031287e0d381a50e1a3a6a50ec70d1435006600c8a1d034e06947474a1d9d6e06e47d24a1b9f623b0c0dc8ffe943306ec7774a138cfe023a507d07b1f6206ec7ff4a0d9cc206547be40c78136031a03fc6b500fd2826a9e932694070b44a3b807e88fb11f405549eba526176a03dc9eb00f6062c6f449fda1a641640d88fc292fb06240ca8e1c84c7098c01848878e821cfc4be431d93720c7418c90948527011c443408d811a0a4a4f8c04b008e3eba354c0870106171a149c0890b8d0a0614982808cc305ec1c245018a02198435495f71e2927ae03d8f1a93cf38540ca8f1c93bf3fcc7fd8ff51ffa08d450e49dda4f2347c69b8d1b03123472366c2470d99275e013820893ab3dcc0c49028939b1acc98e4995810a4afa3e3c6af0f8d232e46589949393117c2244285850a4aea4e3c18f1c61270e08294f4937b0934a5a420b83ce082a4dcd097218e0c6c7ac49b1804e028ca4349ad9f92437419c90b2850f0a6c14349ab8d6657624d0d0332222070477744fd89fa0a9a4a5c94b1e5a3ccc18b8f34932f26844cb8f730636429a4ccc9991e75269e8478ec3098a421a4d0c99706320c5c7a5499f817226ac0e592631d692666832831b2095265e8508f67063a437a4b5c46d12d5264601a8039006637c2072c0e51321221e0258886932b23c478081591e65264e4c981a9034a3f124c9d013035e3e42072c0eb01c9264607280ef01ce38c24c6c035006e00cc6f2498b835e3e024c2cf011e6e071473b4619865e0ce482745ed8c3217b246ac8d51d8525fe11a822d209d25f60908d1292f718fc93a497783763fda4abc04712ad25ce75581ad1f3125c60da8e8892d71a5c34782432bd92566023895892cb1314874482f81d620ba2f6ca8d0bda3a840e28f8c92bf0cb47d1489d913a20ba4aec1a5035e06c481b48cb82ba232a4adc231046a411244ec0ef113925264a4820b0c821d124acc04b00923efa4abc049008a3a324a9c81703fd25060238940929f014411c808e929732a418c831b208d23a64749013038a3e42474c1bf03723f12368c6110da1229e47488a692830114745493d866a283a49bcf9f035e40d2499c7b913a923de70e8e61037e376a478c15f02ba05547d346cd809a1b32474c8e9034e069473948e99e0206e473b46198bda18640d981af1d11237606e80e91da9039646e80e501da392246ece2701d24172456c8ad1d6e037471348d791ae237407480e31ba1237671880dd1d85235e07280ed01be376a46acfb1038e423a467c1ad03623b5a465c16302ae3c1a464c04d01e2023a417d3b9276e3b52415c82f105639ca154c4630551231e75b8fa5038e417a456c0e501be374a455c8ab0f6a2b1a37bc6f70f590aa607e82a891571c2c62c48a99e763c9c0d38e828e5f08d445081590e5d210e0ae8842914f39d478a81ad1dfd22869ac82d8913b0384761445b80a6116c047488f9d5e222e0d68f9c910f011474c488581c2039c6e8413f821204fa43bc1b5035a3c4a425c1ad1c15210e0b081551f6521060ab81651e2120be0d681b31e150aa6a7a82a8905706bc73f47ef8b0a05423efc7b913911f7635886bd09711f6e719819320011f6618c831d213d1eee11987da8eef187c255889c8ed30b94ac2475793be330a280c661033223da27ec54f0a0213f462d472b9d763fdc0dc8fa88d5306440c98de28cc349b451746199f2e3fe40d68ea88bdb17b40df81a903763a2a2f6ca8d034e069474a45e98ae2259202ac55700aa06940d58e9e8aaf155c02a8db28aaf3a847c681c7200515566e98e79031e3a8a29fcf931e0e063c70045319bb63a0c0c78eae89334c1c1fc44978d1e11848d2946288f305dc08089468847094c20ac63b0dce1b0a1c7d14b1f810e3602689ea866f079c102433582c205940b38f32864f028405382d085ff12cc9f141a382061c6423585288163079415a805108ce195c841827f1a3253ba032d4072885017e0bc85c280ab069c7b440199d463fcc0d68f90801f)) (q (ReplayFast.packedGroup 6 0x48420787dd151a221c50d449d8b7207c44b985e5078e26a42eb965d0c7a0dc4640849d138747bc6ac45d7870225440608e16893b05fc4b9873f0d7e1d04358877d074e175c1fb949d07920a8c912859506be10ac09d889b0f66236c77e8c5483e307c4177849c89df0abc2774573809a014c276449d86e215cc545849d03e115ce2dc85bb03e215cc17d804d13520fac2e8804f143d15ce001857293470fac1ee82fb009e013400e801f030e17b22b9c1f10b7616e41b885731e8525c653f905a91df1acc35c871a90771ae424389ab1b021c6a401c49b0e351cb69fb871a83e3000c0f885e4864b4e5493f81fc83e307c436f83250b761a3438183d52c2a0e348e7432583e2000c1e385bb0cee1c0c12992490649154e4e996670d9e07f2192c32523b115460139682864b1b8438196152a0600fc7d641f1944a0dc41d38597064a0efc9a383ad0f662eac6618b370eaa4cbc096890f114a20fc2a8855308161cb4b6d81f110064e42406c301144d0eb61df80030efa0dc46828bbd19ae2d2409683ad07be0fa49838a8d0be21c7c1e88c050fe629cc2ba8acd1ebd1c7e2668f80875b000c66b812d1a0a07642f884cd1e7d0c961b883a7064a0eb49bb81d326e24d54096818103390eb6192837126ee0dc4192935506e20c949b883a706060eb41fb836506f61ecc5fa812d144e0f34477883b0d4249721d6c597074e0dc4001832526e20f243d9812d06060f1c3c9954910be4824452883f122a1544b6d927f081607c48948cf6864b000c1b883a71a0a2ef466b832503a604b40018c550e3e218c40583ac8e3f000c62a89712a910c960018bbd18aa0f1c9a3800319ae04b43ad83030efa0e9c3c9879907ee203442f883f064a07c438f8af503b2060478a480d87925522401c6e526d90676181819d10062034295891519451c8e61f81fc8db31bf436c824d283a49649048723254d25c61e78c548fcf2a2c2b9c7b3157d0dc61b885730e160f9c6aa87de8cb708fc98145738cb615cc3d2837107d615d43f385d10b9e0abc523493fa5260aba2b9c93f06e21c2c32d800305d611b4a9a88dd0b5605bc3c08572927f178432d48e9898212f4760449d8b72127232dc65b0b721f7a464c5d10bd9196e32d83708fdb1ee43d88ca4855b0ab415c86c28fcf1c2c1b884690fda17841b884690cb71f7c499849d8b763d0a23ec1c11d79103e23486bf0a5a11f46a943718e160dc4a9e87330d6218f452c947d08da47bc13b863b0d6e4934a44840f0e721cfc35f8741074e000c24e85d10bca209c1e3871f0546344c6a494850b2a10ac3dc87b1155231146809551247a226a24ec70b06e254f439986b10c7a296400185e5268e0dc4a9e870b0e661ac431e8a59000647bc6ac849d2cba1cfc3a081210cb61f742b78a1a8cb711b4a4487390fd21f9c51e449d8e160dc4a9e87330d6218f457b8a5886e312740bc953506e21df43c980030bca14e423d935d1ab22bd4ad483c70dda1c7c9ff931686e312740bc953500060dc2298d0331cc2063c7be4371893a05e4a9a93472cba0dc42ba9503151a0f7c298870d0bd323a455c45318a62286451b8f9c8ae72a5c3d187a5078a2be432d449d893a1f7a2abc3fd089e10ca24eca250f261e642dd877d08da1c2c4ef88c90956127434985570ba22bd405486650bd1155e57b846d0b7623244ef870b093a1a4c32e838d268e12943f487990ab6216c00c80550ae6229c465808110ca4a7c0dc8ffd1c1a3fd422783fd046a24fc43c8432893b1df43c988c909561c2c3cc85bb093a155c2e88af50152135c2f4c5e91345155e464870b226e12720f9c1f31d5a06b47cd41f3834e069474c405580aa155c0f981b112e123263c985bb0efa11b455289c315ee11b455285bb160623244474b03954a1df43c993470b7611b45814aa58efa1e4c1218aa50ae22c1457a935d0e3e2c1e2f083c6960b2bdc552c77d0f264d1c5528b05110e223a582c09b15e92a963be8793268e2a942e88af5014222b4386800e954b4d1c4e3447788ee4a4a4efc7930f3216ec3be89df0bd317a41fb49df8dca1e4c3be8aa513be174457a802901524ea48db49df80061c2c2368aa50fd21a242dd838d110a1b943c984a50cb612243cc877d0f0e597400c934715f215cc45382650102277c432929f025a06e43978ff48103062404049c395ea026c4e14aa58d121e4c2dd877d08da14e49a38b0311922a944474b039386271a57cd3032b892bde2ba8571000658da4e1caf50142270a57ac40d030e0e54ae243718b760dc2546c0f91ab11f9e26e8a8c88fb2a343f3847d0a492bce8b6835c95d340fc0d491108bd3501c2f4814886c71d0c1b14ae5a942565a49ec15d127901560bf80548f77057c3dd42f18e060bc249fc045127d0dbe119836e95c308ac9eb4adb82aa4fe2532c0f914c9292608e8a48827f055409f4ad982e2362a420c15d108121f6115947888ff11fc43e4ad7809226ca569c24919092b461298c5291df1d544774acd9e9a09b46fb4ab99da63a3c0dd8ea2955f1ee43d88cc6955b0e4c1fb4aa98f72369203ed60f00fa3a3c0d78eb68df71bec7024aa58e8a10345244aa1a86e5a9a54dca9b21ad290e04f8a429537569c82d4a97a61e54542ca4a95820214b2549ca97054d2a3607b8cae89e31af435b84f094ff38b413690489487) (q (ReplayFast.packedGroup 6 0x284a69bd02b1cb2063c7ba4d2f88b2115487c4d2d8092011476749d593aa41c24afc95f1f4d34a6784950f1f29349e78481951c0534760c58e589a37395c814818b20e1277e71589df20b1346678e818d1e651f663ec8f47062e3d8a689d0291ee6063c72b4d09807609b4a304d0783223cc20f5c1e503d5331666290e09a03090c1024cf7847646ba67accf5031a065c7934cf59ffe064479d4ceb825a30ba671cdb9054d11c6238906899b7406c7b0818920c1332e73e81891d4d050e09b8135268e050a664c4590b5d2b5e0708ad6998b3dd418d90a8996f44142b08fda996b40b47bb818f1cb532be07d8fd327e932a60b08f08994f3d64721818f2021296ea1282430dca296a652c12d2aad28160fc8e3c8eeb1dd45024b2789f22c9a651c7b30f6e2efa642cbbf07762b72580c0bb1601289e1d98a2697db31f45f68b6c98fb0ed41d583b9160131de3dc87b319e131d63d98bbc98c715742b28fd8871b0134029838c98c30324065961d0052009c04380850dfe55bc34a4c5b817633ba600cc010801314e18887ab1201005e3bc8016988f321c3da8c88985302b40ca9387054530965c783b51631307e38382d095c72c441398ae298075b3c6794c018f561cb25f6c3ab075e2b7a19fc309263648a419f47498ea61d2461746478e060f1c37082532ace4d8ca82864705452fae5ae8273177d2f8666c827317cd2f4eb638cb297970a8c1e34bc98f5e30525e3c7af18e12f0e3d78c9c976719ec0474bb1a1fe43f42af8fd484cf099c5804bad99621ed46594ba987e628bc1fb4ba38ea61d446144b9f8ef245ba02bc487090a015c01841e7ad664df41e291c903ce46e25c5c0030ead279e4f38b8a972f35ac6bb4b918f623102450c23511411b261d986c90ea61e7a3c8c79107ed24a66c18d51032a34a2379c92921c5100620086f31c5a06246f74b8b9e6638a40c78ff491c739bc7c48195211d0c46471892f1c6a065c6fb426184c20c440f74b89a1ce3f8c19890bc970f4064725818f1ebd2e06888870d21ad2dee8118f6d031e394a5bcce4d1ec2063c80d4a1d96f228740654b79896e290a5bbc6b30d7211ecac346ab9fee06f47d441278d56049a5bac55f0aba3eba579cb431ff207247c64315862a2bca5b9c84110863cf20f3c1e700352dbe5b78f3684fb118413e8276968300d40198dec966b0904102459f9682167a507c08b010614b201dcded007638da2d1cb35141d167e62f85a318e116662cf85a30b322e8a2cfcb910b3e2e6a5b7ce77037e3c5249bc937200241f40dd8fb296c32d845b78fe103723bc25b7c1bb037e3a72368c6d116dd2d665ac85a103763a7a5b8c42304a6491a368c6d116892dbe36890910c1a42325b3c7b70f662d2a342c6850d06023a59fcb3f1d712d961188235183e24348504b2b965641f45959001037e3b125b0ceb1206a07147cf4b5f89a61c5c1574b59837e168206ecb5901c203747094b599d46039c6e74b338132087c0184b1b8096011477c46ab96661aaa2d0cef3206e06e47f1459d8b42167458d4b578efe1e6c39b835e96a7056c0b081671e0d2d462be802927f526d64da813d149d27b65a881a913d92d4681b81b31d652cce599895d1f4206dc7cb4b4f8d924d3a5a6c7950f1e1d125a2c6130c12423a5a1c1bd03863eaa5a0c59f0b3231a259fcff5037e418a59ec119069a054259acb35035206947ef4b35a06606bc7ce4b33835206947f14b2d834e06947494937a64a24da595cb2b206a069c7784b2b835206cc7584b2990ee3a1a591c2572d75212e71a884b1bb92c867798fe3035a41fa4fbc9f7054d1d5e15387b50ead2c3e58783b907762b52467c8cf07660ee45b14b1f8f361d7ca114b158d9e57e2589c3cf267d2c3e59d83b5175d1fce3bf87f2876f2ebc3d88baa87630ec458783b7249d0ec65d78b6307622b52587cb3b07523112586caaf19852c2e14692a89613056c5844287850e0d8607e83612a452c260b38fa6960b058c0ab8fcc86c327041b046ab8d56400a581c7b30f6e33ca57ccecd1f7606b48264af788f612042924af58e12108a566c0872d412ae61e8813a954b0f3c5804a8d844a0d62545d0e121720cc47ec4a7382b23eca52cc7530ea21d545ca4a478fbe4dd2279c25d07aa13ca51ec3cf07a22f3a51bc37906ee023a513c3bb1595286660b8c8904e62f624efc26d208d147e3d782a68a33147c28c808e93a7022cb4c425584aa00c24d1c1112c89262e7c090e7063642ba4c4cec7038a3ed24b9c6e123e9253681b8f81031e3992277c7010a1e13bc35649499ebe0654725472d8e5a3cfc71a818f2005209e38080708fbb39bc7c4818f207d1cb63968f2b031637da396c19503123882131c12119be098c1d244938f6e124a2ebc0f7129912763819668881f3e4c75281ad1fe90eb64c58f12871b1c0427a43718dbe1cb20f8c00306e207c43a087330b761a341d6840f0aea1adc35f87410d6217441d283dd07be1c6c1c68a1a881f1df44d488272cb90eb61b881f10d1a577435b86bf0d6216ec2dc89a30e360e341674371881e07c439f863b0e661df41b883bf12924d1c1d68cc317564e440968d3a875b07c4207934712e61ecc1d6440f83e218ec1b883a7081e341467b8c41079e49fc484852b1311103e2dc81f129261cfc3a085e5268e12742ba86010ba2) (ReplayFast.packedGroup 6 0xb8e8b48698817f174424c8371017e0f7c2cf8617078a0b8c2f093ac85c717343d1969723da4c1c6ae86970a7e0b8c3c18a8d0e8a36641a780f3059514fe29f8c7c8c2f1264523459fa3da3a0c9da449986e212642cf86172d164eb230bc49906e2167c8c845c99dc63f440dc90228b3f03e40ef807523da4c1c6f48b5b1b0212b43708027004a0274a4188ff054218ec104449986e247b49838b050932178490883f122d2173c39887330b3e185c038459fa60e47b4a81810113a61c0426a93d50d2a0af43374499960a1b741b883df093258522ccc78902ce33fa29fce3b1b3614c224ccb05093217441b891ed260e02fc89d9503020205e42e785e113a64b243008cad27aa0cdc5b085e90df614fc3c482a70b92167c2cc80bb113a06ec6fc46fb9c761e2415385c90b3e1bec05d8e1919d706e46ec4c7da06a398c0c78f7e960b17441b880bf160a2de463e8a2719d6344c6f180f31ab234dc6cdc7891b35378e5138ca71a2603bc5bc823516821c2c6f19697008a373c69b84591471378e73e8dd7031e3a9a675cc7d160a17441b880bf0b9e289ca8181791a6e4c1c5138ca716f21e241538b671946342410683370c7647fa63ed219160b0dc41ef83c70b9e2c123abc9d32a05185e37f869486e317441b884919c9a1d5a1b8c0bf18fa279c28083710c023ab41e385e107ee17041e48d530f120a9c2e4859f0b32185c05d849119d6378a756c501078a3ab428785e49d5b1b84b324c7d9d5a31f41fc8e299c520f1a63ecc7d1d5b0dc4756850f2a46079c6bf4ead86e21c0403883f92abe0f1a1b8c5d106e131f673383f889fb46441e34371817e0dc463e8a470bc21d5c292897d0f6e13f263ec37107f231f41e28e298f4a17843d180c9019600a40138087010a55bc34c4c7d948e0dc61fb83f9017e31f42e783711c521b742f087a313a654d44e989e70b9e180c19a8d530f120a9c30b83d700f6277438587030f421b0c44282bd19fe349c198929f0b0e50b2714c9dd2a9e0f1a1b8cc7d07f21e2c1e385e506e2558263ec3f918fa37a66bf83c516b531f61fc919118c30f1c36e85e10f463182582c6e10e06559c6f48ad094e751d463e818d032e3c6a4bfc54b29b102fe8f894af1c5202fc8ac83f914e6126409a8137268e00b4015808b01121084102897f0f461e94ab795b692ff054c044808b07ee1c2c36e95ff0d2a1bfc38d92c913a622141a484d507ae0af4549801903b20a4c29b897f1d5a28e2539ce290bc905960b28b0514e6419a756c85b089e115c8444e97846a08c484e4e299c523a0e2f08a469c531ab43018e2922b252bc09a8137268e17841fc802d0226022c1e38e830ce21d8c26f4a8983b21caa1a4c63d09024e8a05fce97148e0d2456c83f9053a0a2414b83f7017e0f5c3819615151254a404f93352372520a05fc3491abe04dc04480be9d2f178409a95d1026d3a360888274817f456423d80bf026a04dc9a38d810b9a00b40458e830c02111c9e0940527053a0e22286030b221ce4b044e1f96c2184c51d4d1d81fe59523edcd1d0fb606640c68e1e9cf30f941ee85009cdf1ee45894e6b8bd21c3451d453f8a7e06ec0e28ea489330f1424c8e489cd303e4abb4e67878a291a72ec025026937a65b8890c96f337a45bc44e9858213a2498c77d0b1a163c02996051261395655a858e9bd74df43759501013d186e7c0819520fd0f361e6861a99931df46f5450b88b2142c6644e51897e22f2726c7b90f6e153a724d169063d391e7289021031e3daa71dcf631c9e063c80e4d198e060bec46c4cdb9a32336a71bd15923e24d1c09b808b1ba938ce38d84610dfe11126f3c7890b5d26b634287629267379c4d68fd1066242da3f3c9330fcd38c662790cc9be337c4396493da8ee24f270dce1b1e4a06547fe4d539aa63f3a717c54f18b25b42714c7350e761cfc8c94e278efa43442c84e25832a39c270ed4f30da10dc637f83709c2f16d49444e1583e24a221b8c3711c271ad49324e118e02276c38d4df99b9a06fc6fc4e0f9cc6435413690ac9c1b3c340c48f9a86e31b841b894ff054537c630886091f9d37ae2e9858e9bc303ec6f04de99bd2064c0cd8f1c9bd337ac0c88e149bcf26b4197832d1f79379607d958526fa2d1a6f0ccaf2b0d0d2609b813501060d226edc23b232d20f607e883c9bab14e42c6858f0f0223f26e9cdd51ba638a26eac18d0332385219ccf071e9e0ce47b14d199a32065cac8447188e23daa6e9c1931fe9374693986949b9f059c0af8f749b7703840778ee69a0f08d46834db38c1e181c7e74da58b1a163c3c08444908739ac0ca8f84908321044214d8f832a3c2a5bbc6bd16ed349e6938e249ae30a2414e86c29a4b1cc439a858e927b094c49e82a296e715dc69249a7806a00dc79648e991d2269a421c84316e6056c780427d84fa19b449c4d539aa637d40c58f289aa706540c48e1e9a4f349c6f3818b1e31349e0ca81891c21341e116900898fb341c7f94bed99ea275249ed363235a0b2a19ac93d066a354a584c035006e3d12513cbed18fa289a0b2c165161134768398d1d20552b2e6938fa895932b2c56e82731591280e9fb8a029ac703ec15c95869aa7419c0af81631e79352e2298457222922f622c8505117a33226a2c5bb0b72023a69ec047008a3a4a69dd06b204606247b64a138cfa)))) (q (q (ReplayFast.packedGroup 6 0x4840fb86bf0e820e8c27882b107ca289c22544f183ee3612169c121002a188400681f71b0a0ac479783e507da371c69f8b9c824304848ac81210e7e00540b587390c420b4ca9094dd004a13c40a591430b15112e6d787ab1b410b4e35b800d056255841f28dc7153d048600a8df9002a188409088cd05ca0ac20fbc3eb0561048639f87390b1e1d0431e863f024215bc278844b060e37fc0068bc3193d005600a800d1aba02ae0458136802b23d45cb86310ba200340fb82d305620f9c31880151aba021c04581330bfa009406c8a1a802b1af435f8015156e3f9405544b9801a55b2169cd610c6107de31885d10d7e1d04158829103ed0ac600686b70c761ac431e8d6c846f18ac6ac41f18b6a07c20fbc3c707ba0e92091c585029d00360fb800d024605e4a81800d024605e40fb91f70d6e1ac438d8123001a07dc4e14123801a4d1c11b87a5024653ec5cb4237800608dc158892913ba1adc31e863f001a07dc0f896bf0d7a049427a804d0c821ac41e3949d15a10ac66b0823783ee293c091c123046e1ce439f87410e66378ca614237801a048c0fb82370f4a24a40f88a7d024908de006812308da07dc39c873f046e07c452085bb172e0ac404d8904846f29f49e781251a6a360c6a881891ade35246b2412382464d1c00641239ac200340fb812303e217445cb4123801a07dc35b863b0d6218f411b8d0d0e361adc09189750c05048e6f285e4801b1ce4399879b291a1ce4399879b001a048c04380730202477a091c1f70e721cccabb879a801b000c31d87390e6618f43cd800d08d64b8c1248d9302461e944dc81f70bca1ab46df82d2801b048c0fb800d08161af435884b91449048e69989b903ee1ce439f863d0c7e293c6a4858f2a6e1cfc39c8d490b1e3714006840b0d6e1af46be84eb060e4f3c64c81231a5534ce4dc87391c1926e60fb89b91ac2293e6bf937d16b526e62e88003172e523c39987390f3607dc006840b0d7e1d041ed837b26d20e945898d47161907de39c873f0e821ccc69c89b903ee5174a6141f783ee26e60018d391ace293c31589290b6a18a453e89dd0f4a016c32085bd0b7e1e644dc82fb1aa926e6314862b0d6e1afc35888d923de4afc4dc83c68c831af4320863f030a44b2527ca4f0d7a18b439987390f361cfca258d6b1a66084c23091de9ad734e435b86bd0e661ce43cd86bf0c7a18fca9b84eb0b5a0fb4aeb82ce949f35ac6b387a51a721ce431d86b10c7a1ccc3cd846b1b26092497192770a460b4e85882d303f60c1c39987390f360f6c4a88dc7149d359e2ee8d669acb06b46b24d678c7a37a46b386b70c5218ec9f19565010a0be46864e0d8e7e1d0439994c29bff048c2fc8d349bd3359c6f48df98bba594a6f4cd6729f635ae69c86309acf1ccc39c87410e7e34e4a614d618ba22772482d49d120934e639987390c3a1e6ca468d38920b1adc35f86b10e3647bc4824d398ba235846f48b97972e35ac6b381911a7137a639987390c3a1e6caeb942a83ef1ccc39c81f69bc71ce4399945d02621e6a6b0c6250e661ce43cd8de30bfa16b41f686b70d7e35826f1c6bd0e7e512a6e9c07900e614ba6bbc11704e9352e07d8caf168d348e0f9883681fb03f42568b46906f0064207885b046a20dc01c8a3899971adc3588cca9a3f01e403b93c099ff1adc35883f719974f4c38d4c7d8cd21a3a630c67106e130c6a9b867b189d149626e852490071b7c40186c2984b11646a545198a32384a5f0c7b30f6e301a598cbe11861268e35d86b513452a2625285e483e7216c22b844f03e6422241bc16315110b8641b82e0965f1c34539484f8196561442748ffa27a50ca04cc8ff0e82174404c86bf23f52c1e583832f065a37fc7c7818b1f452c1e4e983311c7e414c0c5900c91ff174404c88ff23a52c163e3829f139a473410448ff81320f0447f8a46959f1b6cab44abb88b249f247fc8ff0ba2474c04c4a8f9ba62cc2544c15902ce3eca4f8c9f1037606bc7fa49f19f4e06a47c949d39f5638140c58f96935b2a3c80e49778096011c70689f091ff02641e085cf13de1792207c40f11fe3ae40dc8fa691ff069c0d28e908f4b348c68f8d77033634e2375cc2507720eec56746998202460a30bc4ab093657f229fc6170d3225dc7d442a1a0c60cc482940c1804e0074012825911fd02fe2e8850081331244177853f017e39a429f80bf0ba20264b4880c129ba032c8bb802525ba2c1c2f08a2715122a4a060c0bf01325a4429f80c10b9e094c3d285e10dd60314150802704822aea3d2ca4704a61b84a5e954e81830f14523853f078a02fc1ed809929525a442e88d7f2abe0924a8981fb0bd9026629f809901820f5c71483f4818314fc04c83d701811e8e6658eba818331841fa409981320f5c73383f4813b50aca0282ca813302fc29f83d7013217341bc837707ea557c1e293690e02180ca9a809d0182179204ec785189e164402789ad0a0502666c0809d0132486a37dcf95035a3a9a34cc1af03523e5230bd06b1fa2069481142e3a60e47b41f482e3148d14fe24880bf0a7e55dc1f181010b3f03cc4c1453f817e523429f85d10a020f1c3d29615017e17444ee85010a7e0f1c3d189610bc20f6c23592c90bd914fe05f948d0ba227742e7954e893312b4a414371965e1c6a05fc371093202fc30b91ed260e) (q (ReplayFast.packedGroup 6 0x140246bc2ef04ba1c0c1ea82cd19be53f2469c00d2a0a352c0648a57059d23365ea8273182522de194813d23663ed20b9c00d02e648ea445cb292b2520de00680f5127d1f6e1f083db165e2fb23e4cbe304e630b23d3d159026e04d48f88083004a150489a80d900a91d063a09599036a06c474e4741a57a4242397c4811b691bde00687408a9307a439641138bee086c5d08cf1197231bc1e78832813b027408985488d571aac0d581b11f2915263d386310bfa17ec2e885488cab0acc1fb456fab62153a2a4d159026e04d4041802501b231642258bad11161bf427d86be8227044c04e4537824e15bc579895d1f2d0ae60938af312ba06dc4e941138c6217f42e685d10bce4564af086050f4e044a13cc7b11479044e3c39159026e04d4a46808b0112020c0a9802d00560094089844301b2031446b82930f921cbc3ed8a8f184a0fccb0c83f907920b9415c8a271a024d2c68d85370ce61b1c3b2885b04f204ec98f9093046616c428485430a92522c9a4848e84f31bd43d886f70caa333c48e891b1162217441b9551091e09e46114837979e0ac45ae472f943e1cba3e4d159026a523409b81130efe1b1cadc947a8f4f18c42fe86b18ba2456409b81350106009408980d90d62474c1ee9392813b02743d2c5fb0c611da65ef8b8f06d232ca3acc00d01ca501439684010bf20f445ef47419642501419d43ad875a3cfa39fc12d0bee02ec6fb473988e22c6c14a46bd8bf2327232acc7309f6327a23ec1b715e50a5611a92da81cb039414a81c3036e072c750429581ca27b480181bf1d8d0396072829508fa3fe214ac1ab036a3aa2072c9ed20fd02760728631001a174404e80bf2a0a4ebc32a86b71c5e17b414d9585052a358a32ac3d70ed20fd204ec5d10d7a0f1c04e8e2f05ca271c14dd5050d6e223a04ec00d0d7a0f1c13285cf0ba2589c17283d704a61a3c49c83f7082a1b9c51b8461013a2b4432a8961108217b44bb82c705350276a82809d27d617b235fccf118aa0ac45de46bd8ba20efc9d3861b07ba56141f38d5313ce1e2412e83a5062605442f682b3160e3164603461b899a271ca8286be8a0f00341aa81170ec61934b2241e9aa0a1adc02a40e583d20394318433b8c363992186c00d0ba64d72072c5d10bf614042e88d5312fa11641868335058a17444be830d13ce264407283f727262fda072c5d112fa0e9c1e48e7901ca01ec3868235099a0f1c132927d14c62af44fa8a79133a0c0c8af430d86f60f6c1f3840100f60b563868ab8858b1cdc621429b81ca264403d8d271aa630944d941e983d218c400695050e661ad42e885cd0bf617f416286bd07f20dec3ca878f169a1ab44bd830d1082032416a829b2826141c149888b0032223c0f9930b067608c47649047035a3eda399c2952b091af62e895050e650b1600685fb0d5e1acca828a291ae228740648083004a052c1e385d10d6107a6a8286310ba217342fd85cf0d7a0b1439c81e907e60ae41fc41e9801a18c435d95050f0e0dec5a686ad07060c3442080c5019252fc07d826503d246b4891800117da29cc386930b0f4634bc56b900b034e414239cc6bb0ba21cce1d083a30e6e1cf459e879b07c21ac2162c5cf0d7a1744a828a290e660fdc1eb82c50d6e255c397c82f1116216c4478455106d196e417865b114e0064207812d0e5d1c9e36a87b10f3e2424892852b0f5a169c39392e7186d1ccea8283db0d5a17b235fc6b70d611af600693612bc91ade0a795d102a11ac644784cc8d5b00343ca89608cb7223c63346418bce23a231fce171c2918f60268b328c7705fc5ac449f893e28222dcc11d14a109468ba82508adf06ac5a144f58b7258121b1c73b06c513c61df8b2289730a2c32d438f94820e3a19dc0ef0eb1082e4d892de83eb082c0fa430794ea1f22169c76112d509e62fa827885630f3c19d41f7877e240a00ac7af18d5003600a800d1a3d005616982b103ee13d400a800d0d621ccc6c9938f08c212e43d383071a3a3712183c7390e7e162c00682a702d20c1c3d78ce089731af41588d9309ea1adc006938f08c213ac39c82d30e7e162c00a83eb07ce3714153812509710b4e0fb84f5002a003439c873f0b82362422f91590b290ac600686b70c7a18ec34786b10e3632b404484f503ee1af439f84f083ef0b4c35887330f4e0ac41f581f685a707dc1588015001a0fb4a4b83eb1a7e328c31f42b183ee005400682b1260e32b20fbc56f0f4a07dc27a856f07ba0b4a2b7c01509ea07dc2b7800d0d621ccca148d931b8a1e9c4fb456f89ea07dc3a087330e7e1ce4b5194c283ef0ac40fb800d0c7618f434793d3245d07de006863d0c761a3c67f83c9002a13d415881f726fa0f045ad89290ade1edc1018ce3184e32fcb1f8b1c8adf00342f882a683ef003431e863b0d1e33fc00a84f5056232b4121873f0ade07dc1c996368c7f0034a4b8d3f19c513d600a84f48adf005452744f5801a02620fbc6bf0d622f2a00ac0151b2607da278d17d0bb512e66e487891b3907de00a861f0c5a003435f86b10972148466593c1048607dc15183f9002a187c2ef86bd0e7e0f1c32085da83ef1ce439f87410e664a4200ac015001a50a40fb444b98b2311a169c9290f56234a0fbc0150d6e1ac446c84b88243316445b8a9f082e311a00ac5df002a0b4caa180150c42) (ReplayFast.packedGroup 6 0xb143bf879b06521c2c30f8251245e0f4c3d083c7110a2bcc2ed883b29a22d5c8ac89e700f616646a94af3a3e228240a0835e94d753ec629496d85921e82204c03d013a146c28985210a46187c151c9511fd2094433b90d108921c6438a87110d0248bca1187a11366102436083d5078e4b844b682a293471e9c2fc872c8813176c5288409236625e44d1817c807b177401e4507abc214e4a1c8ad7226900f601e8c58857305141ae8a37145e141c1fb403d857214e404e861f0426578422e915914d656742948323189a021401e9285029225ec2ed85010e5a00ac3af86b30d821ec410482a3242e086a535d5e1013a084c22e85390c3e29aa56bc117250a4b7496143558dce1d8c1aa4a918f0a0d7451b943b0b1e135c0a28507175129ae28a9439226a13644a892c3250a29ac49542b98bba316404e8ad70c3e0ae43d88c9b2b3a053c09d800507a21e9c2a486f7108253ec55083110e820f741ed8393115a221423895a908d608d42108991152228e256bcc59013a1454288861f12a2434489a94fb0a2214544a890d1226a05fc16287b115ae1dfc3d381130d8e0d7c1888349271a0f1cb13947a95af144428a895121a244d40bf8481236604ec53c930b0f4e044c18883c7116e2bd46378cb9187e339255ec5db09a601521afc35f02fa09da141c90105060c42556c02527912a8607b92be85730dec0d1c1a31a0507a615c81e907b61402548c457151f210c8424a7d9412589c377434987a60d241f94a79a3e205f48528a73955a0fe2531c2c521a21dfc363844728f6173c13b8b5686931fe41e983970dde0fdc1a492a2916f04f445b8e0b032a1e9c7894a5b87a20cea52bd0410f124082006c00d2315185e006861689d3003427440c1801a030207ec00d01f9294600693d0907b003441e4803801a200a4d1c00d1345293e0068a5a94870034afe4a41801a2dca515c00d195d28a60068de0943b003450e4a25801a2d321aac00d06a9287e0068b5e94370034b574a15801a3072277c00d09dd0d86006836092e700344b94287801a0a1a504c00d2c890ab600682ac93eb003452149f3801a4d724f7c00d154127b6006950c8503003414044e1801a13824eec00d2bc90a1600682848f4300343d04065801a0192058c00d01611c96006872493ab00349f24961801a25824e9c00d21b5270e00689ee84ff003413f45d7801a175a34fc00d0d3d140e0068502937300344f949b3801a2d1a4d8c00d15210abe00682ae933b0034ae2497b801a5a9a2ffc00d0bfd25de00696aa92eb00348c9496b801a47124aec00d2c79255e00696088153003405444af801a12ba4a7c00d2b7924fe006954e9253003494b409f801a027a206c00d08190aee00682ba8b1300342c44907801a501a482c00d2811240e006940491ff0034a064405801a101247ac00d282123a6006941691b30034a0748d7801a469a427c00d120d1b0e00686c28e8b00343a247db8dea1ed48b18c068f4b19ec8b0435d86160f4c51b878507ee0d6c1ae8145129d1cfe0ca8ddc8e4f589c68b45439d02150c74246f1832a397a35bc3fd086502762ee809c8d631bd437c8d1487970f2cb36465b86f60b941fb42b983d2039415c8151029e009404180d88c63345c2168cf2890b541435b447387660eec57f440b805200bc2428cd485070724565409d85060274b44942285330ee464242838c62027423985fd0bf60a0c2f3840b0532196c2a78cd718aa33c46588767079e28ac37e93570f59196e2fe85fb08161bd43da844b175a315c6798a15079e46ec2d3429988e617f42fd8283053232c414dc6fd0d7d0a6604e85cd0bf6174414c829a8507027423982830c61194e66c8c8919e62efc39f8b4a8c3733646798c07177e17dc09e812d1e250a0e2fe85d10bf6133414186b108ce1084014844b175a13ec4274283899a235c14c861b050623641f3864f84ba0b141d242838fb60f7473c82c52b0a0a0c1d1447388e618c22e7c11722fe50ec0a5447398b202743d282990b9e17342fd85d10bce235c14d8ab92616003446b878708ce508c9df84210c9e1a24016847302a22d34420817d240a3d0c06d83f9078e099456884232a0a1bc420780190cb622843aa87268537027446b846728464efc21086530c9e0a6a46bc37b0efe2c7a14dc02d12f6235c0a8878f02fa37f45d4888f05360b0415148d7878e1404ac2829a8f4b1e94318484f99ea25f44ea83bf01911e963d884cc8533119cac18420814b559405240cb87263baa04ec7a501390296a8280c90196015401280830295027614c809d0c6217442fe85cf014917666a9878913cd0296006954f0bb20f1c46b80a507ae213a46bd48d2c15234e601859b16611c8e3918b24899f315c64484cf1695029605280be8bb30f5446c85d911ae354c20083d111a623a43c489e707ce384c9068be70b362fba474d3a7180d234e3d788d291af541427948d388020f44b0a93a70db647445f28aed17ae1f3c5fe45d9a2b2523409a85ed07ee00942ec484f909e02fa35bc6b70bd9132e66984cb1a150a66006809d0c62173caa788d7078e18c42e8867711a61dfc1bd936f058a0fe4ac28e7922b20a62469c2ef0e06384c1fc88d3291a02fa0f1c8e91212449422081e3192123a63cf927f0e422e8ca458c8e91af18c42e893a70cee235a46cd66311fe))) (q (ReplayFast.packedGroup 6 0x1b543678c7e802f4cdc52c879f18a2078c4878c370a66005a191c7b119350ae62dc8976854702743ce83c705371e641fc42998e6e0d6a093c12708fa14da127c09d0b7e16f417d879907ee0f5404e85bf0b7a0bec314879907f21e7427e42099b2a5ad401841e98db619c493b86832241068e8c8893f09a648720bec3a90db1005e5b48c37002e31220a4c76d271505064b0879a82531f242a74121860604b4a56409d8bbe000201ecbb118c632da000c5dd007a000409481410242027430f81490a461484239809d0c3e00f40008129028204840a485230a7205f42fc8c9717a61e9c3b48b8f025a068c2ed8759064a07a20d1c7a70bf253ec550871109e24bb4375959b29420e4c415417d813a187c01e80010252050409081490a4614e43d3817d0bb62ddc396417da9f61754550831109e620ea0a4c4f72b3a05243c2943b026e10ac22e852901ee05f43b38bad0f6a112c54f86fd08de131c5de8895025a247c79f8e8703661eb20a4c14902fb17e45d64149ab3a0a643d3928502922ab43964121813a187c27b8c8919660484291852108e611bc2fc8c070ee60f449a184c91236033442e84f318ae55245f54121991232cc23785f90dfa2b1466c8ac109ee56742a786cb02fa0ca43c2943b026e2efc215845d2a2a1d6c09688150a5231341918a8f024237dc79f8d4f1ebe224c44880db082602ec49781d511ca20fc5a592ab04961b9c614417d8d9611bc2fc86fd0fb6247c4468895092a131c056842b0b1a173c4d14141813a04a430f803d000244dc29c85150a2205040be8a910a26068c1c387b5043505f604e8129226e53ec2898001007a187c0be87a706221ed47178c050726296a0d1c7b52da1050604e913729f614e428a85110c3e33640a081a30f0a28dc1ae943b0b1e2efc26b8117028a04b45048ba906aa133a0d1c511180e0f441118d170ede18d46448cd9226e05fc3d38bbf0eb604b418081a30412045c13d8c57030e10841d59549014252b442f81b50a8648fa104d345169602ec1ea88188347163426c9593036206d47394141813a44dca7d861f028205f604e913729f614e428a85110c3e1e14a1d81430b1e135c15c83108283144c2a79137180e1f6c1e8891b10ba1e9c5df8311067655241c98c56825317740948001007a027430f81410d7a56743d381a302fa10245d687b5053505f6550938d153e1ed42b78740828304a4000803d013a187c28885130a2a05f451b87a70346082413d8421049e050452b424f890253ec1888a8f078e2bd40904209881229cc53891bc8347153c6798bbf0dea0ac462b84090ff253ec32941418f6a060462a41298bba027430f803d0002050494787a70a9246cc55087410c3604a44694141813a144c000803d028205f62fb968f19e5050604e8513000200f430f87a70a9246cc30d8a9f0f6a3014678856f1fd9000601e809d0c3e00042ee95e102820dec0a290a51a050506109845d049e578429c85072b3a14a4626832312f64a140a480850ebe176c01582091356268c64b8c5d171e32ac3e78b18800300041be809d06f617740d1809d06f611ac3bf879b0ebe434416285dd0c3e145489a834923e209ec1af8a63271a05043828a7c800302742ee861f0002148c29085130545000604e803d0bba187c000959d029e04dc420928f0252152413d8a3d29f62a8437b83110e820f6c1ee83c708e22214456826508d608d4210844305b2264441a87391546115c88b4129a51e1524a7d831107261bdc1d683d117ce04b45ae4001813a187c01e85dd0f0e13dc288851509022544868913529f646cc8f88a7902fa09ec0478a1304ee42945d4844704521a24121800112b20fe41e483a7078e453c1328ad1019a1b143588421236647c4420817f0d7e04a46398bd90bee22da094c37f099617dc65e8c3b174a04a467444cb8f5a247c490925b240e231440884cb0e1e073c44d80eb25b6113c42144738e260d7413d432596ee0f6c4f342998a72163455e845d154214a4b4887d284f756a420541e98bb62ddc280403d83d2027401e851b0a261484291861f0a72093c14c840b1baa176c210871322b21b0435c84d316ee300473c82cf29aa08f4a0d919d2876137c13d8dd08533027401e81e9049e187c0bf85d5053256a438987af0a360c946348bd7182a24fc3a992c515c50c9628984f70daa0c9437e846f127e11cc323871d0e421d4c3a489bd1649191e36a84730f3e2444484888d224a47549a18aec864b2f7464a8c210ea6314214cc09d0a262a8428d94fb049e14e429085230c3e0d7438884f106ca523497686470b1a34942c795150f0211140178acf0f5e242c14c871718f20c945924717921e20fc2fc8bdd192a20345c647138a72144c29087852876163c22281450f49093e28985210a46254433b824f0426111438c8a732b5107a60f4809d007a1af62908523146e4c32204d0b5241907a6204809d007a146c289861f0f4252340f494fb15421ebc35e864786220f6c1f384f30c8d1c4653987130e2e1c423d0c409013a00f428987af0f421af62fb86bc8f43027401e851b0c3e1e8404e85210c3e53ec2ea91b323e205f418882fb14e620ee49f83c68fa71d043c4953a8f431e9c2a44409807a0df420447118baa47c452187d314d50df604e85210a460df48ec851b0e2226cc38a871921a2) (q (ReplayFast.packedGroup 6 0x291216ed0911c4a3e2a125c1b11d7901de2e88ae480e301dc03882dd049626da16ec04d009e01dc2f683c900aa179c021824b013219dc5438441123621744f484f313c9092e03880dd809e013402a85fb00e6007401180790c3a17749098421018a229c42d8d530102152c4da929e80ef1ecc0214071809a013c1eb85ec80870134279804280a31edc29b404380ea01cc00f801d00ee1c1417482ef0e060f5c8bb818700a2010c50089d100e2000c4fd8133070a541c2ec405192de24d4001872080871c141eb804300a21e1c00186770e2e2a6455987730be24532028c07500e6010c0ef804d003e00740c3804f01320152021c04d05de014438182cf0d6a007c00e8705030e01cc174917707ae1c2c03a805300860084027807700f25854125872305ba08141c295ef0d2a273c0c0951f01ba18b4691424b85de01340288703059e1ad493b824b0e0a0f24001871314951ce63d88a808e671ecc18f4723939628041398ac68e4324ec139896885d3094c174870324911c76029804f221a3f8c2b091128e2f271400189ca8dd301340278b210dd2261a389c677156618d49a984c9145a2a049ad891f23b91c463d98a348e1f1c0c1ae470580a20134b17467f8e0619fa37bca252c811bae29c877d0d8d1b6608e8a4d030d1b3e2fc86cb98b22eb21d4cbbd07522d2235fc1b51cf91af6a6887448cff1b848c8893f0cee3eb423588fa8b27164c5b581810d7a2ed433f8bbf134a177c2f08b9b054e02645be81d904f6105c21386bf074e0ebc56e83cf0be240e48429109260e594c1f28e488d7f1af433f8bbf0bc2164c4d285df013209ec2138bb517362df420b82a703b22dac1e785f1210a43ec1ef91088d7b19fc5df86bd0bc22df235ec67f177e1d8435e937f15b91af62c98b6b0cfe2efc2acc5df0ab20a9a33fd1cb23a219fc5bf8c588cff31648e585dd16fa2e344d2867f177219e433d84cb054519fe37e85f90b262dac1e786350882247c9039661112e2b7410782f7127e1c0c8c884d325c10d5631083548cc3070c0de8fd08cbb406c0de8fc88c931c243244653a06e0f7c801409f813e120a323c0f32ca9186e80e8fcb03723b6a2b7ca4314110d7e02a915906bd1526801902d032e06647958e2122b2150e48180548a6f000c1014523822e4a52290c46b010623ec5288a0f0eee136c361451b821e4b4228ac45902ce1f5a288d4f303e2454a271c66509c61f82283c4dd0bad13f63be879b224e433227bc29f0f8e27345b844ef88d609da192d5a9064a542a24ccd8116b61fa424c80c18dc2030226bc249189d12fe26b8ee121da12fc87544d789ae3b7425e8ede89af13044b244cf93363a7a265c1dd03b6023a17cc52305f1132626485b522ea0272264c5b5135d131e1bd804f00a22d5a24ac7090e0e46920a4c13d0291122e368820384060a9a23eca2914561cca101c203063d11ce91a89ec88df188430e800088bb241c0a844438a1e24a436f847b0cee0c842778aa70c02465218fc4430bca110c18f8c2704ba28545864443863e309c1e0831f184e000c96982a70e6e1ed4b2f431f863e2e4a209c6f905610c7e1e7841319820c7c6618443198e117407e8b1c88bb19c4b1f8cbe8887104c660831f19861e7433b89f68827104c18f8cc288271dbc32e83cf070e2954177870306fa2c74a0e88612412496c48a892314ee110464685e72c9a4cbc66386dd00e2286c13d8d0108d64dec21095ef197d0df638186e1232224fc0d1895709020f5cb3b431f8e162e2c5574017802e31cc2ef831e802f0df418f8a11002e45d45e34017802e1ebc01f8c70802f1ec4637831f14221ebc6389175002d0dfe279961509a625aa1bec7b118dd0c7e18f8c6d00061edc638431f98e61ecc63640fd8dfe0f148b480fc861f458418740fd878a0bdcaaf867b01fa0c7a1bcc8af0ad909663db8c5684ab096412a435f86be3cfc73b81c11e290d7e1af8e87034e3caa1afc1b5035639d21a4c5b30b6e0bea151c2a3261a0ddc1bc91612c2a0d2419e809c85470274314829b0b6e16cc30e824f0f3a0bec47785390bb64a1470987032c2a464415186db04f615443b1835f06fa1e04a7e8371132a0b3a1bec595081a1114a9f916701420b3a1afc2fb078e122a1aece13059d0d5630e809c86930bbcb0a83d7044a29d2192d46d09da1c14b5f43238e124ae214dc24f18b2027414d951d26190ae6355902d1fb6069483a429b849e0a6c62c42a384ba0f547a1812714e60e14b48823b847651ca14dc09d049e023414d82ef07aa198214dc5dd013a18a412787af05de58548c886db2a3a0fe41d3829b18d22f5c60a83cb18e10a6e391829b17ca30bc666875125890a6e61f8c4b17fa0f2c673424f813a16f42df801706f6078e7a18d02822722cc3ba4017813a187400b85bf0b7a0f547a191a107ea1e441fb87970619005e3d8879d049e027430e8017157216d498c81e3024e05fca2e86f70bba044a0f1c09d0b6a4c6430e877b0b7e16f43148f430cfe37040f18055020a174c13a811d11b1078e38382c301aa19bc13d950a802f02742df85bd1e861774127809d0b6a187413d95ad2d7e0a8c00b83a70535005e2da86290c3a078c97b801683c70f249ed4017a68e005c3af91290f321e341fc82b9052e1cb403d897d0e1a326a00bc7b1064604ec2a4817f002e) (ReplayFast.packedGroup 6 0x1c8c34c867709391c8e2f48a3b1cd603bc285457f8406000c8f69307063e15fc2f2872301f239a426384b314ce2d8439c87490e822c4a3a4d37321dd1c8e39195771ab21ce45bd874116260b141cf4741858a512239cc0030e711c8e00180ff0e461ce6467913d161d1c8e5bd8a8523a62c4a2bfc203000647b49838d99227603e407f85e51406366407f80f901b647b4983913b02d6080c001857f0ebe10940168a85252915fe2ba857f0efa1e1c4b0890713de25ec4828b79119e0ca46968b411a26329c6e78d3708b24aaa390c1850039014e029809c8e3b18b404e47198f06558c54691e92b6e304446b814a8e2f4c54997435b86b245fc1ad47138f720c7a28bcf77194a396a1aec74d0e9e1d2c5ca42f1871a145c06a82f10b060d72382c55d05351b662da809c83ef06140fb461987564b2a2cfc19120e9133e00187de886b1cc421a42519ff2064479b403f802a1ec43da8c6b000631a200ac015000631a43db85df063d0056635859f18ce133c00a8c650992317c01f8c0b043a2f4437c864b123e481c1ea82510e0900fe2678c670aba186401f8bd08c33005463284cf18ce132462f85f7079e110448d885d13d231aa267c73318d50056633867718d2005433b86dd099e0c3c0ed86d90f150c3e33c86ff0c32021418744cf899e31a22cfc7af18d1144623c8e12899f1edc18f42fd8a7217ec2ed862911dd08e61508370843b1fcc476837b0efe0f4c185821d05fa0fdc11c84cf21a201e438c86c7044a51ea17ec10102d613ba10ec37b07a61c4c10e81dd01fe0fc4288837b043a0bf43bf830b21a21b1c4519150843b0bf43f9871311da0dec3bf830b274e08746cc8d5b00a623e43cd86c7000e506a17ec3d30fe61c4c2ae8d9905fa167a389c71306f60f4c1f987f30e2e07c447a814a8e2f0dec1e983f711da1c4c38b87f30efe0c2c86886c7000e4e9c2e885ce8e2f0bf41c6471391da0dec1e983f70fe61dfc04592350ebe4c3492044cf82de133a388d57f29be15043d4470585de58544288a748dd30f5417287e3120613da36cc6290139007600e86d886ab00741aa44cb803a132a237c01d08dd0a8e00e82a284ab007412a4209803a08220f4c01d03d11a5600e8d1883c700740f14349803a0d2213dc01d04f5000600e8000849f0074127430f803a0c3a04ec01d0139102600e84088537007414d440b803a102a28cc01d0a3111e600e84788d0b00745094643803a351230cc01d1765176600e86848b87007451b4263803a098a2b9c01d145d15a600e892a84a30074128455d803a45d229bc01d0ad114b600e8dbc8a5300744bc44cf803a2ac2263c01d2a8912d600e8a0a884300744a343a3803a36da1c6c01d23b10d4e00e91a0864700748c742fb803a12d2174c01d14450a8600e916083ef007489640dd803a44aa065c01d29b5023e00e90b480f300748524075803a3f9a039c01d240901c600e8f6480b700747a14053803a3702027c01d05f5013600e8d4c8087007466a4031803a00c2011c01d011d008600e8950803f007c30c82a0803f257c7d5401d803e010c00e80030fcd007600f80990039007e00f801d004218742ef82e9098e0372010c5d10039007e310801d803a008400f857300ea01cc026804f03be015490994fb0a6d0076010801f0ae6014c039801d0646031490980230c5a14da011c01f0ae60134027862d00a900860298021009e032c2c68043004629ec2ef87388047007c01085730c5a032c029804d009e1d045ba855d0abe06d474c402180a6013c065858d0bee17c4536401f80a6013c065858d008601d40398079003e077c296802100461b4453640238bea17ac51a402180e601e4021801f0a5a01d40ef8053009e032c2c6807103b229b41a98a34803f01d4039801f003a013402785dd018a016c010869500a900862ee8079008601cc294805b07460d4c503801d018a032c00f804d009e008431d871d00463e8470581870176250c32181f68047032c029804d038a2f6a010c0730746016c00e85dd018a032c029804d009e0f7c01e80210326382c0dc8ddc80430e8c02d807307ca008c010801d003e010c03c85dd0a520d4c51f83d5030e40fc386901886a7032c029801f003a01340278353099e158477c81b9038a40f41c6871c8747016c03c804300e617742948053009e032c2c6801f003a01345088a3114f6133c27d8efb0372071481f88e7071b0f540c3405b80a6013c065858d00b504ce1d183e30589032e065807500f2172c4d485c281971774065813285d3010c62c88ab157d04ce03a801f02660e3400f801d009e013402a8187070e0ba403980c5008614dc2ef88ab04350e36026804300e6014c03c852f09da0e32174c04305d215cc3148dd285d3032c00e8073018a0ba21c6c073009e013402a801d018a007ca6585d90a6d0ba6027804d00aa26a4909805b0a6d032e039807510d5010e06580430c5a26ea065c07500e6077c021407180a6013c8458fb52122261c9284043884201c4021804d009e17541c682e90bb21c14a7d921311161c4400f801d030e014c026804f099e261c37481ad032e032a382c01f00ea1a5609985368bb317c42fc8a3485d301cc029801d0bba031490985370bf2016c10982e88a6f007c00e8187009a013c425888b062206541c994588843174403842e98f5e))))) (q (q (q (ReplayFast.packedGroup 6 0x156c2ba81470af236b46d390d9086e36a425d84c51a624f3c550946480d70ca431c863502b2363410b8825110618dc035855b0aea15e46d68da721b210dc2368da90976131431785d71a6101ae19486390c6a05646c68217104201248ac8d41006a18dc6ad8d69021601aa0acc34f06ae05646ba816103aa1cd403241d58c5623642e0416182b235d41a791591a8200d402c86370c6a156c2bc8da7009605846d1844f086621e43e580db046d05862b8846511b208020acc16f06a2367c0ac81a9271a35a20acc575036e36b20abc22f046636346c3834f06ae1af2087c22d096a364202cc0591aea055c6ab815d1a82058c28d8d9680b301640878d9702be05646a08ab71aad043ea468d4102c2043c6d5419980d21f0a087d54100b301646d5816102b635048ac8d5680d71f14034c097012a34c4030c9031a41016602c8d5702aa4d1c6a040598652018402c80690c7218dc31a81991a6201ac0838117021e35a46a0809702be1f146cb8821068e085c6c6406b865201ac03486390c6e18d4a21800b0ab6369c21988811046085c10a419980d601a431b863501e60754a21800b0ab6369c21988811046066410acd8d068e365c8ac815f1a810756035806902a618e431b8635004a043c06c8d410976057c6cb83471b1a085441288830862135c6d341998c7218d410a4193a1ea3f440e38ee2831b06340c981b1036a38144818e9483272c844818e64831b41fc7d58e2d038e240c75e412ba3e202da061d0e7038e3b6a05bc0c3295e02dc0c68f97018647b498382030f0e3c840c9890301f239a42638555203a2d840958b77033240c4394856111822fa442c83310f76403480391ad050e1ffc301419981f2240c2aa812b1cd22ddc271847d143a0fc20c9c0b7031a3e5c7908155006a011c06191ed04061e1c70c819b20460fa41f5901d202608d4073819301e6356481a81972062066480683312352116422b9033205e12942b141998b0654fc336863f005e1394222419782aa00d40238196832702dc70c80c31e42066c81183eb2026039c1f4901d046a06347cb8155006a011c10187870aaa04ac165819302f22d842c19031032f114ca4f4193816e06347cb80c31e4238640cd902307d60fa480e82cb0aaa04ac7549013046a055401a95030a6239aca3f85832061063610180c3000647b49839159275605ac94a81df01960dca061c0b704061e1c7fc81d703aa06348ac8f210802065c01a89031a763aa407280450256258c242943f029e0544595847b09660224041802b004a40bc50e80c30a96115c8d790131a0e16c20c6cff903aa075c3c381270bda3e5c4818e19080200cc0cc9023291a26b40c9818d089a141c9a385a308b224da0c9c235046608bc4c990072d5240320c6c047235204f40679347126d02de2c3853d08022adc0c980b7291a418a05bc53d0b0e10042bf8ab70bda064c716828b0012080c3c3818d0a7e16bc0198fab008e06040ac80b7209208cc29291b512e24b6a292c5ed24c20acc2d0428b81ce03a482d907b143e149426e84ab106d02de7d581591c5a00cc2f68401268e24dc2f4861b01ce02dc82d96a905162c1c573461b8012011c067855b0ac204dc09a9079011600b4a6445e9846a08bc82d96a920a516be20087370e7a25d20c9c1a5031638120c6c193031a38b22d0cb07178914f62c38203000616148ac93ab02d64a540ef83738a7a03cc1b996368b0b47b43c385a101e659540ef95771ab216140a9894d0a0e14c42d780470c3637bc7278e63006a064422c8b7b07d6391411a80ef0bd229a230dc0470066064c0c780e916f63dfc7b183eb08b23d6c95582350bd304f406745af9e16063c70245a18b22063c2d094af1e1516860dc94af1cfd16466758e048b0f060448185870b224c1c8f680f9019605ac2aa812b0b42299c2e48c33178a064409e8f0a8b43164407c820312064c1c8f680cb02d615542c3812b16ee39a430d8153098e0fac16285e914de08d461989e1178a126450e813d147639ac2718e9528fe3f722c8c9030b0e03942f681970256053c0a88d3b090a0224041802b004a030c23d84b7269a27d22c3cab715b217b22c2c1bd1e16063c4818e048aff2adc093965501e615562d085198a3207040de8e948a333aa40e38f9684a304b418f41418c9e2c4a095c12b0bda15d45958373040605040018251035206cc73a831f0bca152c2598eaa84a3000c2f6857516562dbc18f854b0bca12cc7fd81bf1d7d0506095820306e617b42ba8b2b0b0e09445b78141063e17942a584b320ed09461288189034e39fa128c12b04060dcc2f685751656161c790825102831d740a04251863e17942a584b3205d065e128818d032e3c82285cb3f035206cc75243738256140404c8401000617b42ba8373078e196c589437384ba0e9439b8961058904ae98391ed04061e1c001857f03e20fa41f585910b0a36640b5913b01f20c7c2ad85e5091204ac1b9812d175e1ec45d5851924350dce7bf8f29037e3a12095c31f06e604ac0b38f1d1cf606fc7b1437381b60dcc2aa959f037e4054728901686e7036c391850b11ee0dcc2d78453207606fc77b437386e6407c0c78f6686e7230442c823507a20dca391c5310a171c3428545918406000c2bf83e90efa07c43cd90d107d61e1c2ad8b610b2210d42f28b530912) (q (ReplayFast.packedGroup 6 0x36ac6d48da7015e350403580f700c102be0178d57008e18e431b81090f8606b4048857d1a6101ae0178d570c7218d40ba83a304ee365c59c8d8c80d3017c6ba8869007200bc6ab804700b206b40d78d311b3e0adc6c880eb00de08b41618d8c80c306b4698405f90ea208c01c809700d2017c6d5854b1a8205c48be80611ad1017e43a8823012e21c43f28869007200bc6ab804700b2017c6d4806b01b603fc07980f900de36446988d21021e08c4a708d8d1b0e0994486406b80be36a40bc88751046025c4368879007200bc6ab86370c6a01ac6d3834b0aae10c46d6855b09761894301406b90d200bc6ab804700b2117c55a822900de038c0778d310d9a364202fc17910ea208c4368879005e355c31a810108d218bc02f855b0aae369c23c827700d5025e0178d570c6a115c22a844f1b5636a46d38179020213bc23c806b955636346cb8ae11b0d01a6437889910da21e401c802f1aae011c31c86370c6a01a46a081090f8602440358d69012e348404980b3015e34c42d680f3097610c46d394c50afa36b46d485050c0a181c6ac8daa812f01a443487f7005e355c6a08637007221b4023863902121f0c56d806b1ad20164481841f1a62025c0bb8d970636361c1468d91046a0384037409780d635a4039cdf91b1501ae6a0802f02fe063c04b8d21110e34c2034c86d007200bc6ab80470c7218dc9f8810702221f0c0348d6880c321b40178d57008e18e431b810d033100be030802f26123502017c02f00c201cc6d6816b00d6368c02c86352756156c058887b1176155c6d385791b56115c2a585a90c0a181ca818da8816300bc03085231ad2042c0358da3007218e431b863310de05146d585791b4e012c22787c50836025c04a84891a622554690407380c205ac0358da3005e18d40918ab72756258c6d38d410ab636ac22986b729ae02c2030cd75005e01840ab8daa80c301840178ab71a8201ac6d1805908ae152c058886f117616a40c4855b01f501860178ab71a8201840398da880c300bc30a860f00c236aa035c02f01ea4a54012806b1ad22adc6a0818f0207549c69040f580d635a40178ab71a8206246ba406b805e2adc6a0803500d636440818da901de016429192ed299a46cc6ba8d971b56156c30a823508b203d446088bf103a27e490180ed1b4e01246c38d8d03ca54fa0abd4cd12c635a40d58dac8207055c6ba802f156e040a0abc463005e05ac89d8101156e055c2968d9682af350431a8633048613bc6c38d8d06361472081c0731a8103ee8d98d6881eb165c02c809d068501ce0ca81891a4253ec6b4406b80d635d48ac8d41032a06246908d6901f60bfa035c0ff02d6037a030c9631b5900be0358d8d005e05b41a28d9f02ae368c0308229045a364403980ff01ea05846ba4061a2b2350401a81571b4600bc0b6806b1b1a01240308dab0652016431c86370c6a085c412881f1046220c0ac824103aa36440818da908b24f843eb8d2101b6038c22d8d312a36369a081c463020607ea0eac02f02b2090419486390c6a01ac6c68217103e45646a0803502ae368c1a28d9f009201846d580592a5636a4231913b03f635d407b8161836634c20acc3290c7218d40358d8d042e208440b81571b4600bc0b680611b5618cc6c3887d04ca056422c8da900f209246c882a904da34820acc3290c7218d40358d8d042e00bc8ac88231a8200d40ab8da302da012402c87d701b614b20abc15700c236ac22b806b1b1a0ca431c8635016221d44118218805f01ac6c680611b560ca431c86351b2e08bc10b882110de45646a0802f1b46051622b80b0805f0ca46cb806b1b1a08bc31c8635042e20848ac8d41102e03b46c384670cae49bc017842481db18e4319831b03fd037e1238072816318dc319854b083901ae1a38d9706ae0d3c19486390c6601ac0b08357069e1cd406f80ed01623644035823d068e365c0308dab065201640258453028a36a407781591b46100c9ff8d8722b200dc6a0831b23190516235913b1aea03ac0ac8da3094a569206fc0b11b2201ac11e80611b56016431b86350ab616046d3804b08a610cc43c91591a8200d4335952b1aea36a4235913a8163037c0a3814500f236a40ea85810a76369c05880e301d234c431e8d2083ab01ac1a38d9706ae0d3c19486390c66058206fc06b068e365c1ab834f065218e431980df02c31d14a6891591b0e350418d81ff102e214c1b740df86ae0d3c39a811b01be02c4076cda708c2101a06fc35701be36a407680651ae9037e11e846b227635d406f82b31a6102c60308dab08a6012c03583471b2e016431c863302b2368c0588d8722b200dc6a087d50636254a0acc0611b56114c02580590c6e18cc01c806f10d210742a58157a2b23502035c3471b2e055c11982350236361c6c881e5056a2434174827e80c305bc030806b1b1a0d1c6cb8233046a361c6c8846d04ee0b9c486406b80c208bc115806b1b2e361c3c285710af20d042ff846d0d3d01ae117951d1b2d01868ac8d41006a05bc19480590c7218d40ac8d8d0092085c40f806b1aea05840308d3101be1f2c22685c703aa36a422a84511b464fbc6d341d5a9ca06d46d6406182c20ca431c863502b2363410b8821009245646a080350c6e537c6b4810b0f8a02540304161865218e431a81591b1a085c41288830c6e) (ReplayFast.packedGroup 6 0x2ca04bc0e307d60f941f683d100d2025c05880950157164c3db8202812f036c1f583e507da02ac1e880e301be09741d08097012a08fc1729302812f0f941f58329012e0fb449980c71f96164c084815507ca01a41f684b521ca5b1409787f510ce0fac1f29467070e01a41f682ef05ca54bc20f9547213e393c13883bc818f0c642c98789018e0cc425a8fe081c70fb405a80df87d64b4c06d40978a46025a06dc2ef00d247b406f80db0f0e291a06fc3eb22d2000c2d540db81fe01a40ef816b1ab20b9417783d101560fac1f683e5144e004c86e893321e63f4405883330656025485191ab01a21eec126885307121fc442f8adb0a9a4a2a068cb630f662db2063c789096a42ea05ac4b5058902ae055816b016701a48fb40b185ca2432055c3e507da0fac05880af016a0f941f68f63055601a41f580ff1ab23dfc3c480ab018e0b141ce80b2818f026415386091f0102ae8b48003234602aa05ac3e507da0fac05880af00d203fc0638f07016a35648b480031e22468c3c48f03062e164a063c3e507da0fac05880af00d20cbc05a8003013207247b540b580d203fc6ac82ab07d60fb41f280b3073a0b141778a4681670b9451340b19ec23db41978f08815f0ce40578f5306623c2a057c32f065a3c12055c0950b25025e1cf8313252902563ec894481231cc414c4079a61631643da85930756315a035c7430e7a395454e40698bbe52bc03480ff05d6076c03c80df096a0b9417783eb07da0f941aa81db189e01ac16286851c624b4c048841f1ab61544a24803d0bba089c00b893321e209e409d409180da0244a218095004a070ca908b7a80d70d540358091012a070c0e08b7b29ba3b8a04ad01b20523c7c8159025204e373c2a583fd085d024681690f5196a06fca6e8eea80db01b47ed902d037643d2036c6610da6408a035c35503b6173c97b858d007a32ec2d688d1032607240e58e9280d312d417282ef07d60fb451392d3058a4c043da87b10b260ed45a5405f80be0ecc1d4405f95fa0eec62a40598156141a01bc77d03e21e6a017c4dd0c4e47b42eb402d822e27fa009c01300be368c23184a529c6004c02f8da308c601b40348d75094a4ed438581010a4e12ec02c8dab015e00bc6ab802d1a82042401b80470c7218dc31a95271a4201ac6d3843710f622043e2883901f634c426e8a1f0b1a364400b80e7016a0b7a035c01309aa01ac6d6406d802601a43168d7480b301640368d3100be368c009846300d2175c3178d7480b3004c0368d3101ee01646d3802f1aae017c6d184630c7218dc31a84bb09ba36b42b284371102208c0d881c91aea367c0bc82c300465a6c6c6406d802600bc6ab81c71b5a188c03487fb1ae901660178d570026017c6d183ff29da36b402c805f1b460ffc00994ed1b5a01ac0178d57037a2a846b4406b805e355c00984d900b3071c698402da68e004c02f8da3005e355c02c8dab015e4c849f48da7005a114c04b93f110f235d445c81a51ad202741a185d101b500de02f8da3002600dc6c380331a4212a49df40618ef61e042e3401380c23484036806b1aea004c6d5945d032a3502030c06d00c201ac6ba80131b56017c6d1802f1aae03c40d781b1279e367c6d684a109d2031c37395f080c301ac6ba802f00c2355a036c06b1aea00bc0368d5680d7017c6d180131b5611940bc80911ad202c469080951a6203cc011806b031e350204ac02f0372355a035c6370c7200bc6ab80911ad204340588d210066011c04a87c51042017c6d180131b561194042822900d502c600988731b5502460098dab005e355c3158d5901e634c42e881c71b59004e0178d5701d635d40098109021a041c6a0401381d635d40858da908b200bc6ab80470c7218dc05780911ad2004c69880e3038e36b430980f5117222fc3e1887f01a2024c2828d210912594a009cda901d635d405780911ad2004c30380b0802736a40758d75015e02446b48059021e35044818d210b5a12ec074810b08b2017c6d1802f1aae011c31c863702062004009806f027e02cc45e836b01d9040e22c805f1b4600bc6ab889f1106141404b84892a2a369a048c10b005e355c0dd8d9f08b2017c6d1802f1aae011c02c86390c6e0f8c6cb86131bce22e43e18091012a040a087c02f1aae550c6b481bd037236b469880f31b85042e0178d57006a00cc6a08d21120634c40dc8106815f00bc6ab855f015e36b469881b90ba235a2057c02f1aae157c0578dac820f550c6b440fb80be368c0488093020503d602c8621068503b69ec8d9681d700bc6ab81a5036235a4058c5d11b5902be02f8da3005e355c2ad856125f6369a04bc6370c6a1584219405f805e355c31b863300be025c6d58457028a106c6a08489015e36a42468d212a0a299469881ad1ae902be02f80971b5605146a080b102e202ba06dc60b1b5902c6a8480af80d235d204bc05f0c6e18cc0578da908d202c46ba81790c5e025c20d8489276a172ca2285e4812f02bc6d48469016235d40bc8101004608a49a38d41089e025c6d3882108f22aac40b8d9701da361a058c0af00d236a2057c05f0c6e18cc22a841b0912123469088731aea00bc6ab950500c101b60d28d6880d300bc6ab81a5035a06c46b48d3127ba36b202fc039005e355c43a886d1046017c6ba8069089a01b422b8455089e))) (q (ReplayFast.packedGroup 6 0x26407e8c2f182a09ec62581d9084e105c08581e7162d042e60a82a7184213e42f791190eae421207ec003017a02649bf8737078a0a9c2e291f9162e0bbc27880211b0238749f140bd817a000c2c983b501320a9c01f80fd185e305413d812d0f9e07641828c4b1012201c37187612ade223445285512292278c6109137187103f600180990b260a9c1e0914505f603248f885f10a2d02f60018b11164a00fc57f83c122d207f420b82a70be2164c04c812d228a0bec06491f1062223847c2403f8006177c1538605007e000c05e854f0b26042c07e837c82170eac0018b2503020f3c08540bd8c0a133a01fc03f0006156201fc24d007e0ebc00185930bbe0c0c09680bd054d06be16584ef1305015e02b85da813f1c2404f4121830204820c8c19117fd05e60c88bff0f6605e20c8c00317fa1edc0bccbf1032205e45fd41918f621ed45ff800317f905e60c88bfd0992177c0bc8bfe83231ebc2ef8bfe82f31ebc3828bfc82ef2ba4847415982ee01ca0a0c0e1052902263858a0e80df05ac0b8806f019a06fc0dc85910112377a045c459019e17d4284406f82d601bc0b88ddf0116382c0e180891c09022e0bb816b00de38040ed8dcd02f238240b88ddf02fe022c2838e07011238146cd8613058a51240a0408987be0644701406f82fe05dc0b881bd037602240ac806900de393c1ef8b7880df06ec0bc806f1cc60f7c0d7406f837605ac0b8806f1b9616441ef81911bad01be0dd817f02d605c40f583df00de37b40178df31b36184c0018b0f03f6233a037c15303fe01bc0c88e43005e03bc72b41ff88b206440178e5680df064401a80471c8600bc11a87891cae01bc5348613118604f41a141eb82fe00bc7308d9b0c2616120d7c17102f237d40c88e5882b339940b88df707be064472d40898112022c2654133898212f477640cb8a3207240e581c31d1101fe768870d1dcd01ce065807300fe0f8c03481330a22486a099c3e9040204cc0ac41998c4e540a0acc19907d20f8c03484f700fe08040ac82e303fe032caa183e907c601a40d785510bbe2cd40f541ff8ad213b20f5c6cf18b2249c5528918835f08041c283e9225d056626b81dd04020fa40998a4722d22b32099c37b026501fe06583e9120603cc2d6807f03be1c241bb85690baa17f40d740cb82b2240c03483e30596056407c8217040207fc06583e907c6299c03481eb0452089c112422986f619f4a35422587d20f8c73493eb0449089e5138ddb06f601e2112c46f00d908661659513059907fe10083e922d207fa10bc1591cd201a428880f907c611e426b88ef0c425b249e7921a83ff056473480f90bc607fc4eb80c482b308040ac83e9026508061bb820083ff0fa403481ff0bc64eb46f580c484030e04b2041ff82b2000cb2041598402056410b81ff07d245a41bd8acd2aed085e0ac820106f6291c0ffc1dd03fd05661bb81590542540a0acc06902b20f8c4c1420182b20fa49cc837b07c601a427b82cb144e08948b4950913061a3a0acc3e927320dec1bb83e300d203cc0ef820109ee289c8b482172c4a097ca01868f0542056210bca270ad2209c38c868e840303cc0ffd48d07d2077c1f18b7b0c421eac65a413380fe474c03483e309ee0e140ff80032a12289cb0a94af041501fe1f1806900fe097410a8385040204cc1654215810a08ea03fd5a90aa201a41f182152aee47b4983950301e65a440ff82cb0006089c8d7877b183e2824206875f084a01fc2f24215849207742a8806907c60e1410082cb0d0a089a100c06907c603cc100821528e6028412e8187023a047c37b4215870a03cc0ef855d00d20f8c27b800323a6289ca84948d0417329c5bd82d51a25080607981ff058e0afc4a792930d8507fe1c2806907c651dc07981df0d661abca848621035e5894342820a835f313c275413380d20f8ca33822704ba307c079867d004500860d7825703fe080409980f929f20f54a3380e31ae61a1c010413382660e82100d1d3035e03e412b94f904021fe40bb8241070908061ea80e283ff21cc0d741fb853e4fcc1218b0483d3324c3d88c96835f0a7ca1a825723460a940d741d58f6a164a0d7c3d5060d06aeac988771ce606c444541a599e21ecc66e419d8baa15ba0c4c54906be06242cf419986aa02620c9c0991be105b6aa1813114e505860738d792c0d056636e91fc8187030c7e540a58ee617cc8b1404f800616f42df804f099218ac30e86290b7a547433b8159232202920acc24f09924a3c02e8447081629cc13d40a58b7e18749a993470c56132405283110e5a174cab987930f1a0e344f9840d0aa209ec01882ed0e060c9a0abcfd70e1a3f0a0a2c5c3062904fe0ed81dd0bb104be2e68042824720dc02a410f962602da07ac21d06f6000c1eb810901e904360c0810b83b20482084c3d70345041e08380e10ff9041e76880e71bad040e08191110c12443a081c6130c1a444a07dc3ab024103d61e380e28153187c290404d809a07da04fc0a9013d03c634081e881db189c34c40eb86ba2112074c6290e39038e1f8806907e501c6038838e81bf1a0463040c78c8638c205ac3ab033901a61778068812f1ecc12c4069812e01a407f83ed07ca031c00180b503be05aca2480db955204ea063c06907d6291c8b480ff2b6e077a059cbe10a3e2fe204bc09702e2) (q (ReplayFast.packedGroup 6 0x4c22583bf03d602ec2c987b10fbe0f4460388a3274e55940358cb30bfa33e454f406b8f6a1ec4001855b0c622054448888923ad004e3ef83550f6a000c3d8801319e61ed4001870b0f621bd42c982b118ae0bec54f91f1025a1ed400187b10dea0ac462b85f70fbe3ddc1da81eb0ff2301c113813d1e25004e3da80030e16112c3ef85fb00021e142c98143153e04b4009912f0099004e3da80030fbe1c2c36586cf09f6004a010c3bf004101861ea83bf0fc5008604e80690041017ea9b92f6809b17f41eb91370f0a10e407495a90e5e5b0c05080d50289004e0748f888023016c1fa400180d617ec0268001044e00442c695e100c2027403481dd03b60f7c074822b08c209dc709947280230134113806b0bf61634008809d01c607740ed84d68023177c00083c9009a05fc03580610bf6177429c809d044e074c03481dd03b60f8caf0858d0722163c074842b0eca38bc709813f2c2a2984381846104ee2aac3628a27059e02840c3801101d6004c02f80850f3e24242959549243e2b22042ca1915f62bba02fcbcd0f5e2f3a009c01321262a2c042848f00be1a9432f88db0f9a20143cf819f16022862042c309263652b442f9209247e24542a2879f1661017e24786f91136236c3e688e50f3e099a026c00100d601842fd85390f52176c2ef80e9013a1c9435986c10d7201a40ee81db02461c6c02689cd00be38bc3be8143010a0f8c167823d018d0216034820a809b17ec29c85db0d7201ac04e80690f52048c36083df05a1000603585fb0bbe01341a982fb07be0002026c5fb00d6089c2c685df000201a4074846101ba384c042804d087616b427940dd80d617ec2ef800103ba076c113858d01d201a4af0846104ee1774a8a85390b1e34941c88183030a31f4a3186af0d6a021410485ad059d02162fd93b10b1a076c0ee8277155607ba035c06b00c202149a38128810b51742fd806b00c2177431580dd010a03c409d40dd80d614d403585b30b6a018429c9347025204144f9899d0732038c315969101ba0fd2094c3870bf6177429c85db06a60bec074862b0d661ae41ee83bf11de277410d872c81e30e1c10d80f0820b17ec0358737268e0e1c03085dd0c56021409d821b25a603c61c983bf2aca296a042c3492a8229ca035c5fb04f616dc2d985b50a720214094834905fa089c2ca806b088a177c07895530ec6028400e899c80d717ec094834905fa089c04285b70b6a177418786710dba1b843b19565081a2674074862b030e028433d810500d504a62da8061045502162ee85fb04f656b42da80610eca1e0404281fd027604a42a78273119a123c10d86f904522ae43d642298a9e247c92d965b18b208b20fec5b70b660d2431583f9067a1a52042c5770f021d942ee85fb04f656b42db85b30b6a01841d381fd04520f241ee822f00ba0bf43818239010a4afc074823d0e1d08be09d81290a9e09cc466848f04361be43d6891f1236496c3e6965b268208b662482d318a908a62db85b3045108ae2ef8e2e8453016c16b41fd8aee1e042db85b30b6a01841ed83e703fa2ae402e82fd0e0612744ca823883fb52341f483db0aee15ec2da80610bf608a40fe81d484530fa41ed85fb015a06320fec401067618a42ef85d5141a38bcb6484bd05462f4a0ead0790de23dea091c0f30b5a27aa04dc1b11b1d019e7e590630362439a030c123045257842fd85dd04561abc35985df01d207f42d9809b00c2276c03384eb014211fc00e8a410c9a1d8a04dc70b013501862ef82292bc21c2c36585fb0e1608a4af081230456177c07486af03fa18aca2e85dd089613ec11688e3153e16dc2d980610ca20752116c0a1001d07560ea9541025a26640d88f0e80c31d8c34792b309be0184337843f0039026eab2809b018a1b9c56641fd824617ec115870b013a1774b2982290b1a54549d885390b1e34942ef86b52bc2112c54f806903ba076c13e8aab18fa44a40f781d5025a26fc03495430b5a10ec53a804d07be289cb0681fc845708a4af0870b0bf6177429c822b072234942c7858d2af231f2115c62b01d2048c2fd809d28ba08a4af0870b0bba177c1159505035607540968a9e845717ec091809d28ba08a4af0870b0456088c116800f0e1a2374456422d8baa1c2c97b82bb055e2b4c16083f68457048c2fd85d50bbe027411495e10bba517438586cb089613ec00792bf159a24e438386c30846097416083c707dd048e11485fb0a721ea42ed80e90d6608ac04e93470a86048c4e3422b8bf614e42ed86b30e161ea411495e10c560e4469284970b1908a62ef85390bf6089c3d482290bb6121c0b58069252a0464115802b2c4a18ac35c86c103ba08b42b582ce845b49ec4ce8461189e1d8c33a88fc845705ac2fd821308c223f40ee86848453177438585df0a72089c3d480e9156e1b64225870b045213ec36542298e1625f44818a9f03aa04b445442278a46533404e4225967e142c80e81a71db5085e2368c82840327c480e958f20c507fe54d81ff039606dc75b41ff9dae06cc82f41fd83fa1ed400181ea83fb153c57e827315d507ee8f291710b861a0c8d141eb8f622d2a0f3c37b25d904be504839b0baa1b0a085c15901c50146028800281fb04045288481265502f6a5787a6807f286c241812e800717842ef8003054e00fc05e83c522d2) (ReplayFast.packedGroup 6 0x148ac8f5506c6240c2ed8e411ab6065482a4225800a089410083d3000a08941008351000a05a40248f5512065b0c720818f201d091e2468a16844b001489b83d52d8508068d98ac3226905be39b873d13aa0b12087c73707ee0b1401b8384815f02bc08740918efe02441ac803708e502be05783e707ba01a404c9221043a089415980db120605bc35a85d1074a1cdc39e803708ba2c1c1004225815e0f9c1ee80692442087406d85d1044a17b48ac8963058a0e9435a86bb055626c4693832d080105d614087b90f6609320b7c4e1106d043e172824081631ebc3a340af85de07dc1f383dd00d202c40578491021e537c123938c821f1dfc072847305660242057c1f7016202bc0348ac323664c640a786d1226a283a058c0af03ee0f9c1ee80690922049c058835928920b1425c945d04f60acca9d81ab133e0c6c3088af88163036c17581d91f6a29740c387bf00a102be177810f03ee0f9c1ee8069015e052c0a7938d023203946a18490815f043c1ee8069024e5a8c057917d0162063419d809b1f560acc12540b1821e01a41ee8127092245f405783e704f602c410e944906be0b4a058c3e707ba01a40588b13077e0acc0d5899f036e0d22057c06907ba049cb51810f07ce45f41ac80db003e0e84057833b08e206541978e0a821f0f9c1ee8069021e05bc0ba82ef063e0ea41d083a307590ea6087816f02ea0bbc034831f056606ac1d1c12d04f50e861ac80db015e007c0db819503190e7e255823886930acc486953b06362be2140cb9104dd043e177849107ce0b1403481f7021e4b3c123c3e700d20f7491096b70ebe3044a3d410f80d20f741f380e51a8601a41ee80e524c2043a0fbc2ef092214e41f383dd00d248843be81f1006e162c3af8461048e1a4c0038665087e0d2423d82b50502293c120826103ed0e761c2862b03e25a5a1cdc3cf012d0e4e4c5827a87234bdc092438f8e66082a1c4c44119010bae06d813d05d50e16315928087030b443dc82ae86fb3e54198900a80eb1c8403a419b80d23d7c7e38ed71c96066c86981c507be435a07fc10101fd08be117819e86e7076c61843278316063c82894af1ea109ee13d832681ff03fc0798e1086df1b5c4b542ed800214e4aa98b7f226e1e1405086db02b626e206ac2ed01aa19221b5c4cb01390d7e23682c486bb1cac59686fa869703cc4984349847201a404e4339aa2a1e142c68465152d09ee3dc833880bf09ec02f434586f60f5c12080e285f30dec07142f7827a17ac0e642f1a0923ee40d68eca83f71b8417b927704a61c0cb43921905f207ecb11422f817608ba116c22d17920d1460982f101ea2f02178c22d0f6208b45e4834918261c04194822d05de1ecc60684c90aba02742df82f086930d74116834b074e0eec5788349065247248b88a828697302437e822d068a304c1a58c0d0f5e0d7c60a890909924494325801686bf08b43d78c1524fe1a04607435d845a0d1460987af0cee30521a5c7b304590d263d88c12868b1ec4116424b838e092a1a1ce0b038a37721a0c2d719410cf6126830904b506964be8db30e59014602881a483d301440f4433980a231d2195c051153d034602880d0812f014404b40db80a2036a03cc05100f10c9e02883b686330144947431780a21ac218ac05114790c4e0288a8881670144059430f80a235fa183c051164d0c160288a2685ff014458142eb80a231da174c05116cd0b9e02883b085c70144b3542df80a2124a16bc0510fd90b560288aa885a701442b942d180a2233a163c0512c6d0ad6028965c855f014498542a980a24c02151c05123550a860288cfa853301445c7429580a23442145c05116950a1e0288c8884ff014462b427d80a2341213cc051177909ce0288bf884e301445d7426f80a23112135c05119c1099e0288c7a84bf0144678425b80a2301212cc0511a1d095e0288cb0849b014462a424980a23452120c051078d08fe0288b5c847b01445d2423b80a22b7a11cc0510bc908ce0288c86845f01445ec422d80a2305a115c051167508a60288b48844f0144377420b80a2335a0adc0510ec5051e0a38fd902aa3dd20a3c15b1951015e0a385390bb6556402b41fda8ce15420f7c051000638ba0f5c37b2d6e0f5c21a419f80a22bbc0cf87b115d5067e0288aef0f5e2bb40cf8ae7010b1574042419f80a21ecc577418780a217c42fb8ce0828b05140c38e4504d638e20c3c27104de42620a2d0a3219209b472941338c2604a68208f8b031e39c2060c0c11252130c062411380261b0c504825f04b6010a082c1130cc500fe240803e81e309544e040eb91ce04cc77784c52215037618183cf071501462ef8050818f286c12d962a810b013c04e401380560094009406b88c219b411e866706e1004e20680428007000c2ee87de80071ed4001806b00260f1c3da80030f6201ac62b81810e161f7c04283cf0b26186490489230fb611043934085800617dc3678cf3009a0002035c0130f6a000c385844b0f620efc2c981eb017601ac2fb86cf19e644dc1c9956523e22a7c096881880d71ed4001870b0026112c1df81eb0176164c3d887df00d633cc2fd800108122a7c71b956519dd01ae3da80030e16004c22583bf03d602ec37a87df00d6169c48f888d07aa02148eb86ca810b1c242fe84291cc901ae3da80030e16)))) (q (q (ReplayFast.packedGroup 6 0xc2c9d388df0e62097c451825d01921a3c0c28249078629d4165947304321c24b1280870106095ca31844922fa10b40ea9517013a004a064c0a7043a096a05fc3d12272204c40786a72aa9029e053825f04f2082c18083d10bee04f43bc85330eb64d241248707017e083c90a884924865ab448e86a326cd02fe3bd87790ce619bc12c842b11e60de2053c3d104be17dc09e854f04f2052442688b5267a082a03bd0cf2b96434a02dc07700b63bac0d990f480ef41ac75d81cb20e9016e0db9632805700ac17783d507ae07ba015c05b00ee029c07882ef07ba0f84034827b017e45642808cdb056e1e8c064802b07ae053a064c94b0212069c18d8f1e817f01dc07883dd00d202fa03bc0f107ba01a415b8077014e0f5c8d9405b80d202742df85bd00b5029e07883dd00d2029c05f82b700ed02fe15b835c814f0f740349159014e1b642808239096e128c15640a787c223e48ac877d01e20bbc1ee8069056e03241e9834d0aa24ac46bb86c7014e1b6413d80bf04720c4406793c72551033e4a5803b032a1afa064c117056e0f848ac855b01e20bbc3c383dd00d2032436c91591612470419a827b01b6252c66281d703b20c7c0968f611cfa0d9c02281b5019e1bcc22987ef1ee103261f082ef15ae19cc08b83dd00d22c2c954828f017e032409741099d92069c802402b85de0f84146952f16160f5c015867325860542078c2e507aa0c1206bc09d091503268d994cd15ae1994866408f8f621ee413540758556038a039c961006d00463be93bd09ea07c42dd80e300e60042032c3e923da4c1c92f80368087174483a401380261eac1e783d1008600fc07a82730d02068c0bc819f0e2e2d52021c49101660a9c17787af05c62eec2a387f906fe4e9c050890d1b7208ac36f86db0192026413380430541004e1e883cf0f561ecc3db8013092202cc04b82ef02120dfc27985470516164c36f86db2742243404c8287052a010e05d8a0480270f3c3d983d10f56004c01fc0db043a05d2009c3d101ea1a0438181a3062a067c0c8837f09e608fc0fa86df274207e40ec822f1c4638f42e880f32caa05640ef806f1139002e01f91ed00d2004c1f182c7056a08e439a873b08161504013838511fe1e6c00580650932023c0214065a60e47b403480650922384c37f880280cb1a5c381837080870c1465a400b80160ad41c282c70e6a004c1f1873b0f36080c01388ff007e1504205823923da01a402184ad096e03e4078840509da0492021c08f060a182469b400b858e009c11c82b50026002c0214013802600fe8f683df07d20e7403a81df2caa05ac163823921a2009c1018065120600fc2f881330fb901d615a808300ea052c08d82c680eb03cc1ce83e907be01d41df82c721a20194101407587be0d4c120406587361552009c2b5004e0b1c39a873b00ca0e1411c847b0026102c034807501ae040407c808f00da387c17340d7aaee038a047c255054901d6013873b0e6a019423d80691206002c04787c7060a01b2021c0f308ee1cec39a80748017240c07991ed007e08dc32384770d5e1bb437284b11322002a013c2fb07be0d4a005d1ed004e002c1ea8352804f102c3a184eb01ae111c1108042801703cc0ef8153260e01a4abb86472c4a04940138e4700162e1c3ee8129040e03bc11a845925b60904493408f8e761cd4361808f022500fe255803f0bad028e1638903047212242a082b50146049c0b4957f0e5a10046a981c3036e3c5408a81a50bde17ac2528b511ff625fc70d41158e761cd42398202814708e41638049120611ec39d873500ea08e436f86ed058e0ad41e480af07b61244868934712fa1cb44e3860d030e086c59b8c2b071d01d61648112809700b43d34049895625b2016c6472a864fc401281150f525892005c00b009200b4161807523620362024c00b00ea4f3c01480a1282600140258e6d03fa40f2016c0490b2e002c03a93cf000a00b41a389ff004a046415f82c301b258941d280f7013a05dc0518b130c2a2d12051ce65206e062c83f4049801601d4002804906a20d3c0519159029a15e452989c8829b012c7c3804b00ea4f3c736818f032a40f42d6908a814700148ac8075279e028a024c075279e00140258ab700920534051c2dd0b5a04a2024cab7223a3e1c73694cd031e40f2005c04b0092430403a82250016589401480a300d24f7c166400b80160124130400b8092415411290bd00ea4f3c720804b2182001412e8201059a125485f81a9201e045c550800b21864fdc04e90c50c2a091a100c049044a42f403a92c1040108961ea8049044a098603a93cf1c82001413096c3201d0986024818b20a9089603a80052c4a00941eb9294840306a480741fda2b2063c7c34075800a012c8ac890300ea03dc26c80e91b323e1c7368195211501d624092f3000a080489b807505660b4c11280a1022e139c104940107ed01d61128281040244dc0508005022e1204024804b2182139c26c843b041201d429481fd04c2162415d82850cb207d2169c2250502080489b80a1000a045c29c84810092012c01692dd0a06430427384d90876082429481fd04c20aec1428659289d0a0610091372d860012100c00505020802155c0af07ed0a06112800505020d5c1a3915912060aac6ad8654855744d439a80650e590a0611284810092) (q (ReplayFast.packedGroup 6 0x49fc61e40dd85a202d409981810eaa0f3c3d880b101ba482448a8923088207f43b980f502362fca0fec7ad0d361e7a099cb63039e02c407a8b5513d2482448a811324fe2e9a05ac5e705a207f410080b50bf22e1205ac1810eaa0c0c101831f025a02d40db8619241224543cf86c90d42044c2a98133162908063d8812e83fb179c0ba85f9183604be097823883f71c944e641f98db2000a07ec25302fa04cc07e418b866e24340c541f78e160e4a008c2ed002107d61b7801083e30dcc00841ef8e160e02032c70b00c903fe07f801082eb1c2c0ba41e983f60042060c0c1002103f607e801080d701ac0084085810a00420ebc511002107569108010835f06bc008404f809e00420e8c70b03d103d607a8010827f04fc00840798e1601e20e7c70b04f5073617e801083532dfc00841a58cfe00420d1c37f0021067e22180108323068c008418b8fa200420c2c70f0021060eb64801082fb464400840ed8e1603b20bcc3710021037e06f801082ef0bbc00841739c6600420b7ce13002105a6b14801082c71c2c54a415189e600420a7c8ef002105364b9801082971c2c9da41498aba004202ec05d0021050e4e1801082771c2c49c40078e16001a09cc38d002104d6b0a80108267255c008412f86420042095d553002104a649f8010824f1c2ca0a411b8cee004208cd21d00210456385869682271a04008410d8cf60042084c6790021041638a801081e31c0c00840db8dc2004206ac6df0021033636d801081931a3400840c78d16004205fc70b0a5d02ee2878010814f144c00840a58e16089a038c2ef00e1024610e8000810f1eec40d940a80e3000c0084051848a085200ac795002901360e4824a807f03a4189403181d20c3a013c1630acd00563c78172802300fc195803f071e00c40268011002a0d54013829a802b004401f8015009a32e4194817f049e00fc0e981dd03b627643428050806300c40268015007e00440388c2d05360c240e98181017d01c6026803f197100c60ba801506120ca455c804d00221dcc0188cdd027a17dc1d989e90302522c1e6833f10c602fc1a08365041e20440e9870900ea074401580cd07f24b84120404d802a0ca40008070802b04ec01f8015185a08740264015807e2e64008818107721ecc06e831f2412177448a9313002901c601f838e80a31be4668403f806201440088071070e086c62c803f04ba08741ea813b010e2e841e8812d0e3d00fe0088c5900e2087409d813d07a201c412e87710a66004462c8387043600fc1ea8061010e1c7c09682a3272a243c48491250882169c5db8645129e22c42b6842b0ce614341134087a91a47c40b783a480e30abc043801100e2024401f93410bba304a048c0111222481c1eb8c5905f20dec1a280912c4e083c44b848e810f00443a983cf010e0ecc0c08c351236169c353869b108e4e92043c051079e00fc00881810bba2e84419801680e3014401f80110ea604ec04383cb030231442ee8070810f04ec02880110ea6086c61b8533010e00441578b690f3e2e7c48486a3122d021e0288c370a66086c34d869d014a2da2038c6d5002d0146028803f009a01c41eb82f880e316d4b5b875f06f60b14109809d000e36c202bc3f90056038a028c001007f015c0088753007e0ecc0288bf52aa2482448a89230f3e2d3c3b98a77095e3282028c03f0022015c101875306f6060400883b307ae589c67e83cf0df230d448d85a700a20be4032807480c31fe41df86e880af004459b9395121214ac8a0803f9882086c1ea8bab025a00fc5fa83d102561c7a026cc59002100c63d98011810e004410d8387006209f400085f9009a095a018c5f1002300442668087002217ec13e824d079e09e4157810d0415004604385390062095c37e8057027600043b983d122c609f448f891d112a490c00885db0d821ae423d8af704660c1c81f8ced222203340dc802b07aa0b3c19e93ca802300c412b86fd00ae04ec8b1891b10ba0f440bf8011049a0abc98d401182fe00c412b86fd00ae04ec8b189211022021c000827d07a207640e781cd019a04e412e800100c20f5415490f520fe07dc98391ed183e004434b4057810e09e401882570a72029c2ed93a708f6093411983cf02fa08a429c85db090e1ae4359878507ae589c02b80c700e1029e13c803104ae029c11480bb049a0f3c97c817d241208cc49185dd0712124412085368177029c114808704f21e141c38143007e1774119956518b6082a01fc329007e1242053c7f9049a0f3c0bf82792c4e0924220891b10ba029a018c087226e088c0bf8249006209341e784411236217413c80a7855e0372018c08704460c5c89b817f0902274c018813b00020f448b1827d1242076440881cf019a0e7c397403184ba021c89b8183030a1c24018843901d20c8c10f8208806344bc1ec91370306061424089d30e1214e40fb8a75043e00c4104843b09565ac2043c0a704b6097c13c85f7010e09341e780bb0492589c348822908564be4b1f885f04b222c4339854f0ed6082a05dc41304f1021e12f85f704f2029c12d88a30ff24e9c12e82490452060c0c280c90a9e1a3c043820f041604d42cd812d020a095c38480d5129e213c3728233017613346fb4087814e096c9d3912f07ae021c057806907ce0d64067d4df0139021e053825b07ae) (ReplayFast.packedGroup 6 0x78c2dc4039800600b2018d1f1001500be0178015131100be1fd833a805b002c08d8240805302d43e0401981b625b40be400d801656a41208d7712060a24b51829d1d1a00341ed88cb00320a5c4ad89a70ba2250413288ad29f6235438680c1105e05cc93e919929d6420200cc24100165a8c4818d77003206d40d68027115a1754a7d8feb0e1a04a2013c5d1001500660ec800d07b6002c120829d2d460a244818d771d1a56a42e888cb115a06aca9d8035046a1754a7d801903623a6c386814d02e6565474c401984ca001477d870d029a05cc01384511df1003600589031aee02b400688c9031a00544c7400d8016240c6bb96a307ee01f413a811f04820a5c5248e8d04ca15444d3898500320384006894100120bc47d5823102aa49f4012ca2500050036b5183f7053a0a24524800c80335a8c1fb829d0512292475e800d802a262400681190432000c1b68cf6802b01340db81cb1d15002e005802506aa006401885e7002a09040be85e7002a026412080190522002c481888f0d5a0fdc1e48019015a01e40ba81cf03020c0c1c588631016068409687128033002c00c8501048200a400580248053179c1aa802f005900668ac800b00f24d1c04e804b00520d7402a85ed048202bc04c83db04ca221400c840f02ca037411a888f007e135442d829303e600e496d402980164d1c04e915900f200a42f380a30d55012e005804b0052179c012404b80164d1c04e915900f20d7402a8241015e026406e888f011204da017c01501321e1c0058029015e2214120807900f600bc2f688a707b6020447889e7253e21941eb804b01ba05d416a81cf05ae0c0c199948a80974a7c0dc826509a2136c1428fef06362282017c239002a026401780730ebe126c12086ed1abe2b44094846b048635ea017c015048212bc3014029801600a4025872c805300a400a402d815e0312014c355015e0904005802d02fa00a44e3402d88d6141a014ce5d026e020c03280d8802b002c03c80151fee41d40c0835500a600a42809159268e0d7402c91008053002c03c80151fee060483a835500a60264481835d00ae0dec4b1803122010056005807903b20054280890303121e8c1aa81a7016a09c41288f1e802b002c03c9159268e0ae404e8099002a015a005c06900f200a40178159005a01140e081c7203640447ca823501c245640b58f1f2a1200d40af902909821834386850908b2002c815402d80f200a4017802d02b23b647688ea7046a06f4749915902d639f4a84803502be063c6dd807f1dce375c30680f90272565411b8ee51dd201ac3c48d2d011500a6017802d0052056412083df00d20e74065915902d65424036808500de3b4c0e18ea2810b3abc0e18eee80df1c3408c406d808a07040e5901d202640d40818f21134208d4070878902ce00d4386808a805f00b4014815903a601e40179021205a3acc120804504ca01a41ce8653203241040e2823501c23e8416c915902d620e47959509006a145481f402f805a00a40ac8079030200bc77590e3008a06e47ed915902d632d47bb80692a1203e401a815f21a636ec881823703be08d43869105010a04fc3c484591896164c13f871724f900be016802902b209041ef826500d20e7431d915902d6542401781bf10523b5c77d80f90e1a06ba017cef31702439c86b91131f0226840228269046a038401a8aba805b01b4017802900f2240c037802d196901b6034806d005e03cc11b815900f2240c037802d168234dc5bc8ca70c121e240b38235054e164c316816f027e344c0b480ef01165094684896680db00bc07982370052056403c89030272031c064816b02e20d2c037806d1a6e32d432e8d29058618240de855f16ae0df41b58be880df09041ef8190805f03cc11b802902b2000c86891350245002e014862b001500a61aa80990052090407e802f00cb12bc11c402f8c0601946af8238805302648f6930700d2056403c802f00de03b42d281990202058c89d84dd02e2027cb0185c9005234a40e281bb1d4d027e1eb8e2702ea0b540478181027a3e52037c02f00d201e40ba818120221c3481440299b32077c034947723da54844e08029013e307c30184450b9a23aa017c02f01aa08e2017c09902264c1c03c80fd041a056407180f123da01a409a802f0b4a06641b0913b1442054c0b881071a6e2d045bc8d3d1d2e02a42cc8a39057a07b41be8331064e01ba03cc3a7060a01e406d817702521b0435c89cd107a053a03cc0bd03de01e4315806902b20c141d390d103f6512a05ec1ef06aa0092029c0b504dd009605e8025058e0ad439a873b0a82014c02a957f08e6080c0c9803101ad014e48180a30a01009605e8025120614040748241018a05dc17982f500a6000a062c9c702f9009605e805501ca00ac04e8025018a0a6c3888318818b18a436c85390af200040e685db06a2271c35c8b772a7204ea012c5dd0e5a00940fc81cc804b55fc01280c511d21aa2021c0b50266174405a81d90086550c983806902b2154486990e31eee067c11a815f0f7e1ef416d883510aa0dd437980fd0409067e132841f040a249a099c2410f7e046e2ea812881bb03d40d240b585a202d409980dd02ea02c407a8b13033e08b49898909224a110408d848e833f0b4406e8175016203d45e2819f18364d0c48d81130f9a))) (q (ReplayFast.packedGroup 6 0x87400c83d3225e02bc1e193eb00e9006600180f0802705e43368182802300041e48012801f05dc0eb957723865a42000c3550001002e2fd80018016000401b8007002216b40a8400b80020044302800f00061e1c01b81db03ba0e1401480070042056420c80190d0a1f8401b9543070a356c2d683d500d2002c00e81cb039200e200ec06903360d0c3868b65118e3e2488f911b032e3faa005c92d01d62e040e8812d0bee002a007c0030122001a000c00f0db2003c0fc800f0002001c4ae815b019a07d2007c00f006e004404e801d279e517414d8319062100760038037072a0044007809d257e174c46c86a8801f007400a8055001e02742e98003000e0e6446c400f803a005400e80550022181401588ad0bba03a404e829b009e5174a8e83190d5206ac465953b14e64f8c01a8235064a00f40078195004a45e4845401d819e00da008c03f000601740538045007e17f40d480110d6a033400e809d01fe01240349201004651cc1ea805e809300740ed809c803b01142e9803f0256028402e81a900220334046815b292219a421e801d0e8901162fe8036807f17f401b803f0db201143c9878d000e54741868056808b00fc04e40439fbe06c483d403f800e00fc2da8384807f05242fe85dd090207740ed802101d24bcc6278689014a274a011c10d0212008a01ecdfb109606c40da8dcc804b19044c04015802a009201dc39d021500e674d870d1d1d00de01b8353000d00de1ea80068063134c0a7402f8bce43440929135058a356c03491ed025e001c3f981250902179c96983d50e120f0c2c183910c2e049a016c15d02aa3eaa014c21d000d005600a804d1d2a06d47d54025804a2c82013c609040500964c7898880370efc003401781ee1082006c2e9016208aa005cb8300022e12003c025000e003400b83df260e002caa181590aa203f41eb8305040a006c01380290f6608fa014c01b0be2001c1e4800d03a6006c005817f004a005c07e830502b2550c1ef8551260e081401380d12636218c40882f72412248c0348043047a08ec9a1819f0c020a62013c5d10de6183430489970b4a331200dc01b0f0e002c2a8800d002e4c1c012800701fa081420f830507be01a4aa18159005a00a401d831d124a039c74b82e08037003400380170016009407e830507ae0f240e9817f016600bc98d88631022006c17b8a928037006c00b82ff016a09aa00dc00d000e005c005802507ae026400d8523260e03c48f680692b5214e401385a51b4a02ec11c402f802e025c029402782f2037c0ad84de804b001c0068017004a0e1429c83d7003623643ef4025801a001c00b8159000643441e4800b07ae148c16a81cf02ea552490489230f7202d437a93670bce56240c3401988d61774a264017801a01a4005800d0bba594c07480070baa174431583c92a8605640e9855102fe006497b85ad07be076c0ee83d70b9e000400b830504a6009200bcb41020e051c01e8017004e2e0c64580fb1831009e1498077097e08d4013815700fe13ec52f4027830a28e422682768033002c00685dd2ca603a400385d12b520f7c0ed81dd07ae00040f88aab189e517ca9b829f0cea1cbc05282c10575001e005800d2b5201a400c8241073a17442ea802703ba177407496530322094ca39802f006216b457a80068063580ca09402f83b601a42e792f30b5a24f40f58002804f00641208239095e00348f680190482009c0b180fc804f002c0068019048208e437685d1073a01a40ac95a9004e356c08b816b1aee173c0ce93f702e613f40014027801600342d6823923da4c1c00c839d048201a42a880fd04a6357c9cd81eb02290066085800d801a00641fa800b001a0064013802f05ca0c12017c05b2d7a5b0c48181110505006600585d1003100b605a8270804b1f1c14f84152935006600c800b001a015c108802d004a2b940178410804b002c016811b06090066005800d00ae0844016802500322b940f482d0804b00ac005800d00ae08440168025026256a42a883051a0227f45728b0912060c445658047036238ac79a904713be039c0aa823124fa00bc838816f08b2565422a907320de41b40bd954127be127c19c9516805f04144b640258016003402b802d01ea0092016c00b001a015c001837b004b006c2e98a2480374b64005400d80160904006802d006200e4013802507b600bc00d87b90059006e02980b504e202bcad48551000600fc08b82550dea0ac404780370472006c519403f84a206aa017c02507b6009c01c80af006200b4006800b2d8600fc0ec80b5005e000c31f8187008a252201fc02d007e000a022c70d11c500fe013802500165af408f811d079200e401683a711b200bc3688053016a09c4090831e805f11ac07b8049017d009601c802d0016174c01796bd023a0094155402f801a00e40578031007e009c19d800b005a0114025802e808b06d473f81951bb100fe0138039006200b4006824104ca002c01f8065008a06cc39f8e86808b02bc0ff8885122600bc71a8ec71e7e011423881e700050116022809302be08d40a0816105b2122427f883111c61fac069919a80cb00e401f800b005a0054057804b8006079c1fb403f80165b0c01680392d7a0474001836d1cdd00e6016809d007216fc00140398016090404e85d10ba6085c01c88d90f32) (q (ReplayFast.packedGroup 4 0x3c01881430471003e2e88014801b0004057801900220b9412e84a726662402001c071001e0fd400c800f14e6000404c801d120600641cb800f00060184005801125da04c40c6833b001a026c028818b12e1007600780010032002c04c801500274bb4539400f8032002c29180010022003c07996912a860072007c0190016148c00180010022003c1cb83e92a864c1c8f68099003a16b4018947301e2068c0828012803b0264061892d016602ac096836905be0a9a007c0030002003c071401980320d5401b4019806e0264010817700460084008800b016e44f400c801d03a9008601080af23a5008601b8099227a0044010801902b24c1c8f695030b4a03b40a5913b02e2434416284a500c6098a010c011001602dc01b80990042008e0ac80e3021e4e4a010c075003b550423a4019806e2d6c200915900b217b2005d3a700161fcc1e987f90022000404c801900d2107caa1815906b244bc486839d001a383c05580271315006600587f3000600041e9807502ee002c3f9800101320f4c00a8903002206343fc837702620cec020809b001a062c53f400b843a00646ad801d00160e740b583d30022540c04c8103040500763fc83d3061600640b5821d1ab605641ad890d2a86107c0348011028a0254005809915aa17c448c40198002) (ReplayFast.packedGroup 3 0x707aa002c00880190002000c00480690a464c1c0ac803b01c605b4162801b083e00140f0800d03ca08343758113005e17445c482d4801b1e1c2e88cc9005e439c7c08e65215e435c1368086800b0564071801b007601a40b680111a02174420f898d199200bc0028fe321ce3e04732898b222642bc0fb90d702aa08d413680e724fa167456a4009801a0fd400d800d0032002c0098019001e0064006816d1206006400a8003001a1e1c00880410ba2063419d803301ce026c0048fab1e6e011c016801700ce08d4955882d003e215c48680b906e9005e1c1870d002e010a00ac001001a006400581d525da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40580 : (runProg 6 (evenMask 217) (s40580,get4 s40580 0) p40580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h14 h15 h63 h64 h78 h79 h87 h90 h96 h106 h109 h110 h116
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u46 := (R u110 Z2348 110)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40580 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3430,Z7302,(R u1 Z6 1)⟩,⟨Z890,Z4416,Z890,Z890⟩,⟨(R u65 Z1692 65),Z5499,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u109 Z2438 109),Z6753,(R u109 Z2438 109),(R u109 Z2438 109)⟩⟩,⟨⟨(R u68 Z167 68),Z3649,Z7461,(R u68 Z167 68)⟩,⟨Z1104,Z4616,Z1104,Z1104⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5698,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u116 Z2703 116),Z6893,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u68 Z378 68),Z3861,Z7754,(R u68 Z378 68)⟩,⟨(R u57 Z1239 57),Z5113,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2044,Z5845,Z2044,Z2044⟩,⟨(R u117 Z2835 117),Z7038,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R (R Z4274 u90 90) u106 106),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u96 Z1438 96),(R (R Z5363 u90 90) u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2230,Z6330,Z2230,Z2230⟩,⟨(R u121 Z3039 121),Z7142,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3500,Z7350,(R u65 Z26 65)⟩,⟨(R u87 Z956 87),Z4497,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R Z1760 u106 106),Z5539,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u110 Z2484 110),Z6776,(R u110 Z2484 110),(R u110 Z2484 110)⟩⟩,⟨⟨(R u65 Z212 65),Z3707,Z7516,(R u65 Z212 65)⟩,⟨Z1124,Z4681,Z1124,Z1124⟩,⟨Z1957,Z5734,Z1957,Z1957⟩,⟨(R u53 Z2725 53),Z6917,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z436,Z3885,Z436,Z436⟩,⟨Z1311,(R Z5152 u106 106),Z1311,Z1311⟩,⟨Z2073,Z5989,Z2073,Z2073⟩,⟨(R u57 Z2918 57),Z7059,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R Z4301 u90 90),(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨(R Z1497 u125 125),(R Z5386 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2253,Z6534,Z2253,Z2253⟩,⟨(R u110 Z3201 110),Z7185,(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3568,Z7389,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1010 68),Z4540,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1808,Z5568,Z1808,Z1808⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6815,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z270,Z3730,Z7615,Z270⟩,⟨(R u87 Z1169 87),Z4721,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z1986,(R Z5769 u106 106),Z1986,Z1986⟩,⟨(R u117 Z2751 117),Z6939,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z522,Z4144,Z522,Z522⟩,⟨Z1370,Z5180,Z1370,Z1370⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6129,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2943 121),Z7083,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z720 15),Z4356,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u96 Z1530 96),Z5419,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2289 u106 106),Z6634,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u64 (R Z3290 u32 32) 64),Z7224,(R u64 (R Z3290 u32 32) 64),(R u64 (R Z3290 u32 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3594,Z7434,(R u4 Z149 4)⟩,⟨(R u117 Z1067 117),(R Z4574 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u116 (R u68 Z1854 68) 116),(R Z5665 u106 106),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R Z2635 u52 52),Z6850,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u4 Z340 4),Z3791,Z7692,(R u4 Z340 4)⟩,⟨(R (R Z1207 u23 23) u32 32),Z5088,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2018,Z5800,Z2018,Z2018⟩,⟨(R u117 Z2783 117),Z6989,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4174,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1392,(R (R Z5330 u90 90) u106 106),Z1392,Z1392⟩,⟨Z2198,Z6214,Z2198,Z2198⟩,⟨(R u121 Z2977 121),Z7118,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z811,Z4393,Z811,Z811⟩,⟨(R u96 Z1637 96),(R Z5466 u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u110 (R u109 Z2382 109) 110),Z6732,(R u110 (R u109 Z2382 109) 110),(R u110 (R u109 Z2382 109) 110)⟩,⟨Z3372,Z7260,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3455,Z7321,(R u1 Z12 1)⟩,⟨(R Z914 u90 90),(R Z4473 u106 106),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1706,Z5521,Z1706,Z1706⟩,⟨(R u64 Z2460 64),Z6759,(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨(R u68 Z171 68),Z3672,Z7469,(R u68 Z171 68)⟩,⟨Z1110,Z4658,Z1110,Z1110⟩,⟨Z1924,Z5705,Z1924,Z1924⟩,⟨(R u116 Z2707 116),Z6901,(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨(R u1 Z389 1),Z3873,Z7773,(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),Z5131,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2055,Z5853,Z2055,Z2055⟩,⟨(R u117 (R u87 Z2848 87) 117),Z7043,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4287 u90 90),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R Z1469 u61 61),(R Z5368 u90 90),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2235,Z6362,Z2235,Z2235⟩,⟨(R u64 Z3071 64),Z7160,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3530,Z7356,(R u65 Z30 65)⟩,⟨Z970,Z4505,Z970,Z970⟩,⟨(R Z1764 u106 106),(R Z5545 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u110 Z2491 110),Z6782,(R u110 Z2491 110),(R u110 Z2491 110)⟩⟩,⟨⟨(R u65 Z219 65),Z3713,Z7526,(R u65 Z219 65)⟩,⟨Z1128,Z4693,Z1128,Z1128⟩,⟨Z1963,Z5739,Z1963,Z1963⟩,⟨(R u53 Z2732 53),Z6923,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u14 Z452 14),Z3966,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1341,Z5158,Z1341,Z1341⟩,⟨Z2079,Z6018,Z2079,Z2079⟩,⟨(R u57 Z2926 57),Z7063,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4306 u90 90),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1505,(R Z5398 u90 90),Z1505,Z1505⟩,⟨Z2264,Z6545,Z2264,Z2264⟩,⟨(R u64 (R u63 Z3219 63) 64),Z7192,(R u64 (R u63 Z3219 63) 64),(R u64 (R u63 Z3219 63) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3574,Z7402,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u116 (R u68 Z1016 68) 116),Z4546,(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨Z1816,Z5573,Z1816,Z1816⟩,⟨(R Z2583 u52 52),Z6823,(R Z2583 u52 52),(R Z2583 u52 52)⟩⟩,⟨⟨(R Z279 u78 78),Z3761,Z7643,(R Z279 u78 78)⟩,⟨(R u87 Z1175 87),(R Z5073 u90 90),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2001,(R Z5774 u106 106),Z2001,Z2001⟩,⟨(R u53 Z2755 53),Z6949,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4151 u106 106),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1376,Z5188,Z1376,Z1376⟩,⟨Z2150,Z6138,Z2150,Z2150⟩,⟨(R u57 Z2947 57),Z7087,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z724 15),Z4362,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1553,Z5426,Z1553,Z1553⟩,⟨Z2293,Z6678,Z2293,Z2293⟩,⟨Z3325,Z7238,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3613,Z7441,(R u4 Z155 4)⟩,⟨Z1082,(R Z4581 u106 106),Z1082,Z1082⟩,⟨(R u68 Z1862 68),(R Z5669 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u116 Z2647 116),Z6858,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u4 Z347 4),Z3808,Z7712,(R u4 Z347 4)⟩,⟨(R u87 Z1212 87),Z5096,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2023,Z5805,Z2023,Z2023⟩,⟨(R u117 Z2787 117),Z6996,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4180,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1398,(R Z5336 u90 90),Z1398,Z1398⟩,⟨Z2212,Z6253,Z2212,Z2212⟩,⟨(R u57 Z3001 57),Z7123,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4398,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1644 96),Z5474,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u63 Z2407 63),Z6736,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3380,Z7275,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3465,Z7333,(R u1 Z17 1)⟩,⟨Z926,Z4480,Z926,Z926⟩,⟨Z1718,Z5527,Z1718,Z1718⟩,⟨(R u64 Z2464 64),Z6766,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨Z175,Z3682,Z7480,Z175⟩,⟨Z1116,Z4663,Z1116,Z1116⟩,⟨(R Z1946 u46 46),(R Z5712 u106 106),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u116 Z2714 116),Z6906,(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩,⟨⟨(R u65 Z418 65),Z3877,Z7784,(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),Z5135,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2061,Z5860,Z2061,Z2061⟩,⟨(R u116 Z2891 116),Z7048,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4292 u90 90),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R Z1473 u61 61),(R (R Z5373 u90 90) u106 106),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2239,Z6453,Z2239,Z2239⟩,⟨Z3088,Z7176,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3545,Z7363,(R u65 Z34 65)⟩,⟨(R u4 Z982 4),Z4520,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1788,(R Z5549 u106 106),Z1788,Z1788⟩,⟨(R Z2505 u128 128),Z6787,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u14 Z236 14),Z3719,Z7568,(R u14 Z236 14)⟩,⟨(R u87 Z1160 87),Z4702,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u110 Z1967 110),Z5748,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u117 Z2738 117),Z6927,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4130,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1349,Z5163,Z1349,Z1349⟩,⟨Z2083,Z6061,Z2083,Z2083⟩,⟨(R u121 Z2930 121),Z7070,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4329 u106 106),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1509,(R Z5403 u90 90),Z1509,Z1509⟩,⟨Z2268,Z6570,Z2268,Z2268⟩,⟨(R u64 (R u63 Z3266 63) 64),Z7196,(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3581,Z7413,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1043 53),(R Z4561 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1825 4),Z5579,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u116 Z2599 116),Z6836,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u15 Z296 15),Z3778,Z7647,(R u15 Z296 15)⟩,⟨(R u87 Z1179 87),(R (R Z5078 u90 90) u106 106),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2005,(R Z5779 u106 106),Z2005,Z2005⟩,⟨(R u53 Z2759 53),Z6972,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z545 u79 79),Z4162,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1384,(R (R Z5317 u90 90) u106 106),Z1384,Z1384⟩,⟨(R Z2158 u46 46),Z6158,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2951 57),Z7097,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z731 15),Z4376,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5444 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u110 (R u109 Z2325 109) 110),Z6716,(R u110 (R u109 Z2325 109) 110),(R u110 (R u109 Z2325 109) 110)⟩,⟨Z3337,Z7248,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3635,Z7447,(R u68 Z159 68)⟩,⟨Z1093,Z4598,Z1093,Z1093⟩,⟨(R u53 Z1877 53),Z5677,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u116 Z2693 116),Z6875,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u68 Z361 68),Z3833,Z7735,(R u68 Z361 68)⟩,⟨(R u87 Z1218 87),Z5103,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2027,Z5812,Z2027,Z2027⟩,⟨Z2806,Z7004,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z583 68),(R Z4254 u90 90),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1418,(R (R Z5353 u90 90) u106 106),Z1418,Z1418⟩,⟨Z2219,Z6294,Z2219,Z2219⟩,⟨(R u63 (R u57 Z3011 57) 63),Z7130,(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨Z864,Z4405,Z864,Z864⟩,⟨(R (R u96 Z1654 96) u128 128),Z5488,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6740,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3413,Z7294,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,Z7340,(R u65 Z22 65)⟩,⟨(R Z943 u23 23),Z4488,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1734,Z5533,Z1734,Z1734⟩,⟨(R u64 Z2474 64),Z6770,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u65 Z202 65),Z3690,Z7503,(R u65 Z202 65)⟩,⟨Z1120,Z4668,Z1120,Z1120⟩,⟨(R Z1950 u46 46),Z5718,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u116 Z2718 116),Z6910,(R u116 Z2718 116),(R u116 Z2718 116)⟩⟩,⟨⟨(R u65 Z427 65),Z3881,Z7805,(R u65 Z427 65)⟩,⟨Z1300,Z5146,Z1300,Z1300⟩,⟨Z2068,Z5869,Z2068,Z2068⟩,⟨(R u116 Z2904 116),Z7055,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4297 u90 90),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1485,(R (R Z5378 u90 90) u106 106),Z1485,Z1485⟩,⟨Z2243,Z6494,Z2243,Z2243⟩,⟨(R u116 Z3098 116),Z7180,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3550,Z7374,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1002 68),Z4530,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1796,Z5556,Z1796,Z1796⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6797,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u14 Z243 14),Z3725,Z7592,(R u14 Z243 14)⟩,⟨(R u87 Z1164 87),Z4713,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z1973,(R Z5757 u106 106),Z1973,Z1973⟩,⟨(R u117 Z2744 117),Z6935,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z493,Z4134,Z493,Z493⟩,⟨Z1358,Z5175,Z1358,Z1358⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6110,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2936 121),Z7074,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4345,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u14 Z1519 14),(R Z5409 u90 90),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2276,Z6606,Z2276,Z2276⟩,⟨(R u64 (R u63 Z3272 63) 64),Z7206,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3586,Z7424,(R u4 Z145 4)⟩,⟨(R u117 Z1059 117),(R Z4566 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1836 4),Z5659,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2604,Z6843,Z2604,Z2604⟩⟩,⟨⟨(R Z329 u79 79),Z3784,Z7662,(R Z329 u79 79)⟩,⟨(R (R Z1203 u23 23) u32 32),(R Z5083 u90 90),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2010,(R Z5786 u106 106),Z2010,Z2010⟩,⟨(R u53 Z2763 53),Z6982,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4168,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1388,(R Z5323 u90 90),Z1388,Z1388⟩,⟨(R Z2162 u46 46),Z6194,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2955 57),Z7108,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z4382 u106 106),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u87 Z1590 87),Z5452,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u109 Z2336 109),Z6722,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3353,Z7252,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3642,Z7454,(R u68 Z163 68)⟩,⟨Z1100,Z4607,Z1100,Z1100⟩,⟨(R u117 Z1903 117),Z5690,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u116 Z2698 116),Z6889,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u68 Z371 68),Z3840,Z7743,(R u68 Z371 68)⟩,⟨Z1224,Z5109,Z1224,Z1224⟩,⟨Z2032,Z5840,Z2032,Z2032⟩,⟨(R u63 (R u53 Z2817 53) 63),Z7019,(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4266 u90 90),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1426 96),(R Z5358 u90 90),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2224,Z6314,Z2224,Z2224⟩,⟨(R u57 Z3015 57),Z7137,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z882,Z4410,Z882,Z882⟩,⟨(R (R u96 Z1658 96) u128 128),Z5492,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6748,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3422,Z7298,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3451,Z7304,(R u1 Z7 1)⟩,⟨Z897,Z4469,Z897,Z897⟩,⟨(R u65 Z1694 65),Z5503,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6754,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩⟩,⟨⟨(R u68 Z168 68),Z3651,Z7462,(R u68 Z168 68)⟩,⟨Z1105,Z4650,Z1105,Z1105⟩,⟨(R u117 Z1913 117),Z5700,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u116 Z2704 116),Z6895,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u68 Z379 68),Z3863,Z7756,(R u68 Z379 68)⟩,⟨(R u57 Z1242 57),Z5127,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2051,Z5847,Z2051,Z2051⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7039,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4278 u90 90),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u96 Z1439 96),(R Z5364 u90 90),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2232,Z6338,Z2232,Z2232⟩,⟨(R u121 Z3040 121),Z7146,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3505,Z7353,(R u65 Z27 65)⟩,⟨Z958,Z4498,Z958,Z958⟩,⟨Z1761,Z5540,Z1761,Z1761⟩,⟨Z2485,Z6779,Z2485,Z2485⟩⟩,⟨⟨(R u65 Z213 65),Z3708,Z7522,(R u65 Z213 65)⟩,⟨Z1125,Z4682,Z1125,Z1125⟩,⟨(R u110 Z1959 110),Z5735,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u53 Z2726 53),Z6920,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z440,Z3886,Z440,Z440⟩,⟨Z1312,(R Z5153 u106 106),Z1312,Z1312⟩,⟨Z2076,Z5990,Z2076,Z2076⟩,⟨(R u57 Z2920 57),Z7060,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),(R Z4302 u90 90),(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨(R Z1498 u125 125),(R Z5387 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2254,Z6537,Z2254,Z2254⟩,⟨(R u110 Z3203 110),Z7189,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩⟩,⟨⟨⟨Z88,Z3569,Z7399,Z88⟩,⟨(R u116 (R u68 Z1012 68) 116),Z4541,(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z1813,Z5569,Z1813,Z1813⟩,⟨Z2560,Z6819,Z2560,Z2560⟩⟩,⟨⟨(R Z275 u78 78),Z3732,Z7620,(R Z275 u78 78)⟩,⟨(R u87 Z1172 87),Z4722,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z1988,(R Z5770 u106 106),Z1988,Z1988⟩,⟨(R (R u117 Z2752 117) u125 125),Z6940,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z523,Z4148,Z523,Z523⟩,⟨Z1372,Z5181,Z1372,Z1372⟩,⟨Z2138,Z6130,Z2138,Z2138⟩,⟨(R u121 Z2944 121),Z7084,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z721 15),Z4358,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1535,(R Z5421 u106 106),Z1535,Z1535⟩,⟨(R Z2290 u106 106),Z6642,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3317,Z7228,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3595,Z7435,(R u4 Z150 4)⟩,⟨(R u117 Z1069 117),(R Z4575 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1857 68),(R Z5666 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2639,Z6851,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z341 4),Z3801,Z7694,(R u4 Z341 4)⟩,⟨(R Z1208 u32 32),Z5090,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2020,Z5802,Z2020,Z2020⟩,⟨(R u117 Z2784 117),Z6992,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4175,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1393,(R Z5333 u90 90),Z1393,Z1393⟩,⟨Z2200,Z6221,Z2200,Z2200⟩,⟨(R (R Z2998 u90 90) u106 106),Z7119,(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z814 1),Z4394,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1638 96),(R Z5469 u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u110 Z2388 110),Z6733,(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨Z3373,Z7262,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3456,Z7322,(R u1 Z13 1)⟩,⟨(R Z915 u90 90),(R Z4474 u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1712,(R Z5522 u106 106),Z1712,Z1712⟩,⟨Z2461,Z6761,Z2461,Z2461⟩⟩,⟨⟨(R u68 Z172 68),Z3674,Z7471,(R u68 Z172 68)⟩,⟨Z1113,Z4660,Z1113,Z1113⟩,⟨Z1925,(R Z5708 u106 106),Z1925,Z1925⟩,⟨(R u116 Z2709 116),Z6902,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u1 Z392 1),Z3874,Z7776,(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),Z5132,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2056,Z5855,Z2056,Z2056⟩,⟨Z2859,Z7044,Z2859,Z2859⟩⟩,⟨⟨(R u14 Z654 14),(R Z4288 u90 90),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R Z1470 u61 61),(R Z5369 u90 90),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2236,Z6370,Z2236,Z2236⟩,⟨(R Z3076 u52 52),Z7164,(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3531,Z7357,(R u65 Z31 65)⟩,⟨(R u4 Z973 4),Z4506,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1765,(R Z5546 u106 106),Z1765,Z1765⟩,⟨(R u110 Z2493 110),Z6783,(R u110 Z2493 110),(R u110 Z2493 110)⟩⟩,⟨⟨Z225,Z3715,Z7528,Z225⟩,⟨(R u87 Z1156 87),Z4694,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u110 Z1964 110),Z5741,(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u53 Z2735 53),Z6924,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4125 u90 90),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1344,Z5159,Z1344,Z1344⟩,⟨Z2080,Z6034,Z2080,Z2080⟩,⟨(R u57 Z2927 57),Z7065,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z709 15),Z4314,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u14 Z1506 14),(R Z5399 u90 90),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2265,Z6549,Z2265,Z2265⟩,⟨(R u64 (R u63 Z3221 63) 64),Z7193,(R u64 (R u63 Z3221 63) 64),(R u64 (R u63 Z3221 63) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3575,Z7405,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1023,Z4548,Z1023,Z1023⟩,⟨Z1817,Z5574,Z1817,Z1817⟩,⟨Z2585,Z6826,Z2585,Z2585⟩⟩,⟨⟨(R Z280 u78 78),Z3762,Z7644,(R Z280 u78 78)⟩,⟨(R u87 Z1176 87),(R Z5074 u90 90),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2002,(R Z5775 u106 106),Z2002,Z2002⟩,⟨(R u53 Z2756 53),Z6950,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4152 u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1377,Z5190,Z1377,Z1377⟩,⟨Z2151,Z6145,Z2151,Z2151⟩,⟨(R u57 Z2948 57),Z7089,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z725 15),Z4364,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u15 Z1565 15),Z5427,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R Z2294 u106 106),Z6713,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3327,Z7239,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3620,Z7444,(R u4 Z156 4)⟩,⟨Z1087,(R Z4582 u106 106),Z1087,Z1087⟩,⟨(R u116 (R u68 Z1863 68) 116),(R Z5670 u106 106),(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u116 Z2648 116),Z6860,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u4 Z351 4),Z3823,Z7715,(R u4 Z351 4)⟩,⟨(R u96 (R u87 Z1213 87) 96),Z5098,(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z2024,Z5807,Z2024,Z2024⟩,⟨(R u117 Z2788 117),Z6998,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4181,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1403,(R Z5337 u90 90),Z1403,Z1403⟩,⟨Z2214,Z6254,Z2214,Z2214⟩,⟨(R u57 Z3002 57),Z7125,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4400,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1646 96),Z5476,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u15 Z2408 15),Z6737,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3382,Z7280,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3467,Z7334,(R u1 Z18 1)⟩,⟨(R Z938 u23 23),Z4485,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1723,Z5528,Z1723,Z1723⟩,⟨(R u64 Z2471 64),Z6767,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R u1 Z176 1),Z3683,Z7491,(R u1 Z176 1)⟩,⟨Z1117,Z4664,Z1117,Z1117⟩,⟨Z1947,(R Z5713 u106 106),Z1947,Z1947⟩,⟨(R u116 Z2715 116),Z6907,(R u116 Z2715 116),(R u116 Z2715 116)⟩⟩,⟨⟨(R u65 Z421 65),Z3878,Z7788,(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R Z5138 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2064,Z5863,Z2064,Z2064⟩,⟨Z2895,Z7050,Z2895,Z2895⟩⟩,⟨⟨(R u14 Z660 14),(R Z4293 u90 90),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1476,(R (R Z5375 u90 90) u106 106),Z1476,Z1476⟩,⟨Z2240,Z6454,Z2240,Z2240⟩,⟨(R u116 Z3092 116),Z7177,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3546,Z7364,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),Z4526,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1789,Z5552,Z1789,Z1789⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6788,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u14 Z237 14),Z3721,Z7578,(R u14 Z237 14)⟩,⟨(R u87 Z1161 87),Z4704,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u110 Z1968 110),Z5750,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u117 Z2740 117),Z6929,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4131,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1351,Z5172,Z1351,Z1351⟩,⟨(R u57 Z2086 57),Z6070,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2932 121),Z7071,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4330 u106 106),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u14 Z1510 14),(R Z5404 u90 90),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2273,Z6581,Z2273,Z2273⟩,⟨(R u64 (R u63 Z3267 63) 64),Z7197,(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3582,Z7414,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z4562 u106 106),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u4 Z1827 4),Z5581,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u116 Z2600 116),Z6839,(R u116 Z2600 116),(R u116 Z2600 116)⟩⟩,⟨⟨(R Z304 u23 23),Z3780,Z7649,(R Z304 u23 23)⟩,⟨(R u87 Z1180 87),(R Z5079 u90 90),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2007,(R Z5781 u106 106),Z2007,Z2007⟩,⟨(R u53 Z2760 53),Z6973,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z546,Z4165,Z546,Z546⟩,⟨Z1385,(R Z5318 u90 90),Z1385,Z1385⟩,⟨(R Z2159 u46 46),Z6170,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2952 57),Z7098,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z758,Z4378,Z758,Z758⟩,⟨(R u96 Z1580 96),Z5447,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u110 (R u109 Z2328 109) 110),Z6719,(R u110 (R u109 Z2328 109) 110),(R u110 (R u109 Z2328 109) 110)⟩,⟨Z3341,Z7249,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3637,Z7448,(R u68 Z160 68)⟩,⟨Z1095,Z4601,Z1095,Z1095⟩,⟨(R u53 Z1881 53),Z5678,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u116 Z2694 116),Z6884,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u68 Z365 68),Z3835,Z7736,(R u68 Z365 68)⟩,⟨(R u96 Z1219 96),(R Z5105 u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2028,Z5814,Z2028,Z2028⟩,⟨(R u53 Z2807 53),Z7006,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4257 u90 90),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1419 u32 32),(R Z5354 u90 90),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2220,Z6306,Z2220,Z2220⟩,⟨(R u63 (R u57 Z3012 57) 63),Z7131,(R u63 (R u57 Z3012 57) 63),(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨Z869,Z4406,Z869,Z869⟩,⟨(R (R u96 Z1655 96) u128 128),Z5489,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u63 Z2418 63),Z6742,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3417,Z7295,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3493,Z7343,(R u65 Z23 65)⟩,⟨Z945,Z4489,Z945,Z945⟩,⟨Z1735,Z5535,Z1735,Z1735⟩,⟨(R Z2476 u46 46),Z6772,(R Z2476 u46 46),(R Z2476 u46 46)⟩⟩,⟨⟨(R u65 Z206 65),Z3691,Z7509,(R u65 Z206 65)⟩,⟨Z1121,Z4673,Z1121,Z1121⟩,⟨(R u110 Z1952 110),Z5721,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u53 Z2721 53),Z6911,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3882,Z7820,(R u65 Z428 65)⟩,⟨Z1302,(R Z5148 u106 106),Z1302,Z1302⟩,⟨Z2070,Z5958,Z2070,Z2070⟩,⟨(R Z2909 u128 128),Z7056,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4298 u90 90),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1487,(R (R Z5379 u90 90) u106 106),Z1487,Z1487⟩,⟨Z2245,Z6502,Z2245,Z2245⟩,⟨(R Z3101 u128 128),Z7181,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3563,Z7377,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1004 68),Z4533,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1802,Z5557,Z1802,Z1802⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6798,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u14 Z248 14),Z3726,Z7600,(R u14 Z248 14)⟩,⟨(R u87 Z1165 87),Z4714,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z1977,(R Z5758 u106 106),Z1977,Z1977⟩,⟨(R u117 Z2745 117),Z6936,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u15 Z500 15),Z4136,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1363,Z5176,Z1363,Z1363⟩,⟨(R u121 Z2123 121),Z6114,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2937 121),Z7076,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z717 15),Z4346,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u14 Z1520 14),(R Z5412 u90 90),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2278,Z6610,Z2278,Z2278⟩,⟨(R u64 Z3275 64),Z7212,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3589,Z7425,(R u4 Z146 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z4569 u106 106),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u68 Z1848 68),Z5660,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2611,Z6845,Z2611,Z2611⟩⟩,⟨⟨Z334,Z3786,Z7670,Z334⟩,⟨(R (R Z1204 u23 23) u32 32),(R Z5084 u90 90),(R (R Z1204 u23 23) u32 32),(R (R Z1204 u23 23) u32 32)⟩,⟨Z2011,Z5796,Z2011,Z2011⟩,⟨(R u117 Z2780 117),Z6983,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4169,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1389,(R Z5324 u90 90),Z1389,Z1389⟩,⟨Z2189,Z6202,Z2189,Z2189⟩,⟨(R u57 Z2956 57),Z7109,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4384 u106 106),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 Z1633 96),Z5460,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6725,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3355,Z7254,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3644,Z7455,(R u68 Z164 68)⟩,⟨Z1101,Z4608,Z1101,Z1101⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5691,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u116 Z2699 116),Z6890,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u68 Z372 68),Z3841,Z7745,(R u68 Z372 68)⟩,⟨(R u96 Z1226 96),Z5110,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2033,Z5841,Z2033,Z2033⟩,⟨(R u53 Z2818 53),Z7024,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4268 u90 90),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1427 96),(R Z5359 u90 90),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2225,Z6318,Z2225,Z2225⟩,⟨(R u121 Z3027 121),Z7138,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z885,Z4412,Z885,Z885⟩,⟨Z1659,Z5495,Z1659,Z1659⟩,⟨(R u109 Z2428 109),Z6749,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3424,Z7299,Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3452,Z7310,(R u1 Z8 1)⟩,⟨(R Z911 u90 90),Z4470,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u65 Z1698 65),Z5504,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2454,Z6755,Z2454,Z2454⟩⟩,⟨⟨(R u68 Z169 68),Z3665,Z7465,(R u68 Z169 68)⟩,⟨Z1107,Z4653,Z1107,Z1107⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5702,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u116 Z2705 116),Z6896,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨Z384,Z3866,Z7760,Z384⟩,⟨(R u57 Z1244 57),(R Z5128 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2052,Z5848,Z2052,Z2052⟩,⟨(R u117 Z2844 117),Z7040,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u109 Z645 109),(R Z4285 u90 90),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R Z1444 u90 90),(R Z5366 u90 90),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2233,Z6358,Z2233,Z2233⟩,⟨(R u121 Z3041 121),Z7149,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3506,Z7354,(R u65 Z28 65)⟩,⟨(R u87 Z961 87),Z4501,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R Z1762 u106 106),(R Z5542 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2487,Z6780,Z2487,Z2487⟩⟩,⟨⟨(R u65 Z214 65),Z3710,Z7523,(R u65 Z214 65)⟩,⟨Z1126,Z4685,Z1126,Z1126⟩,⟨(R u110 Z1961 110),Z5736,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u53 Z2728 53),Z6921,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u14 Z446 14),Z3890,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1313,(R Z5154 u106 106),Z1313,Z1313⟩,⟨Z2077,Z5994,Z2077,Z2077⟩,⟨(R u57 Z2921 57),Z7061,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4304 u90 90),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1499 u125 125),(R Z5388 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2259,Z6538,Z2259,Z2259⟩,⟨(R u110 Z3204 110),Z7190,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3570,Z7400,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),Z4544,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1814,Z5570,Z1814,Z1814⟩,⟨(R Z2581 u52 52),Z6820,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R Z276 u78 78),Z3756,Z7624,(R Z276 u78 78)⟩,⟨(R u87 Z1173 87),Z4723,(R u87 Z1173 87),(R u87 Z1173 87)⟩,⟨Z1995,(R Z5771 u106 106),Z1995,Z1995⟩,⟨Z2753,Z6941,Z2753,Z2753⟩⟩,⟨⟨Z529,(R Z4149 u106 106),Z529,Z529⟩,⟨Z1373,Z5183,Z1373,Z1373⟩,⟨Z2140,Z6133,Z2140,Z2140⟩,⟨(R (R u121 Z2945 121) u125 125),Z7085,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u15 Z722 15),Z4360,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u96 Z1541 96),Z5424,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R Z2291 u106 106),Z6654,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3319,Z7229,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3596,Z7438,(R u4 Z151 4)⟩,⟨Z1076,(R Z4577 u106 106),Z1076,Z1076⟩,⟨(R u68 Z1859 68),(R Z5667 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u116 Z2645 116),Z6853,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u4 Z345 4),Z3803,Z7700,(R u4 Z345 4)⟩,⟨(R u96 (R u87 Z1210 87) 96),(R Z5092 u106 106),(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z2021,Z5803,Z2021,Z2021⟩,⟨(R u117 Z2785 117),Z6994,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4178,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1394,(R Z5334 u90 90),Z1394,Z1394⟩,⟨Z2207,Z6222,Z2207,Z2207⟩,⟨Z2999,Z7120,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z840 65),Z4396,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1640 96),(R Z5470 u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u110 (R (R Z2400 u78 78) u106 106) 110),Z6734,(R u110 (R (R Z2400 u78 78) u106 106) 110),(R u110 (R (R Z2400 u78 78) u106 106) 110)⟩,⟨Z3375,Z7266,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3458,Z7323,(R u1 Z14 1)⟩,⟨(R Z916 u90 90),Z4477,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1713,Z5525,Z1713,Z1713⟩,⟨(R u64 Z2462 64),Z6764,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u68 Z173 68),Z3675,Z7474,(R u68 Z173 68)⟩,⟨Z1114,Z4661,Z1114,Z1114⟩,⟨Z1937,(R Z5710 u106 106),Z1937,Z1937⟩,⟨(R u116 Z2710 116),Z6904,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨(R u1 Z398 1),Z3875,Z7779,(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),Z5133,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2058,Z5857,Z2058,Z2058⟩,⟨(R u64 Z2879 64),Z7046,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4289 u90 90),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R Z1471 u61 61),(R Z5370 u90 90),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2237,Z6409,Z2237,Z2237⟩,⟨(R u116 Z3086 116),Z7173,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3533,Z7359,(R u65 Z32 65)⟩,⟨(R u4 Z976 4),Z4508,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1782,(R Z5547 u106 106),Z1782,Z1782⟩,⟨(R u110 Z2495 110),Z6784,(R u110 Z2495 110),(R u110 Z2495 110)⟩⟩,⟨⟨Z228,Z3716,Z7534,Z228⟩,⟨(R u87 Z1157 87),Z4697,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u110 Z1965 110),Z5743,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6925,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4126 u90 90),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1346,Z5161,Z1346,Z1346⟩,⟨Z2081,Z6038,Z2081,Z2081⟩,⟨(R u57 Z2928 57),Z7068,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z710 15),Z4321,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1507,(R Z5400 u90 90),Z1507,Z1507⟩,⟨Z2266,Z6557,Z2266,Z2266⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7194,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3578,Z7408,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4554 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1818,Z5577,Z1818,Z1818⟩,⟨(R u116 Z2597 116),Z6829,(R u116 Z2597 116),(R u116 Z2597 116)⟩⟩,⟨⟨Z281,Z3763,Z7645,Z281⟩,⟨(R u87 Z1177 87),(R Z5076 u90 90),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2003,(R Z5776 u106 106),Z2003,Z2003⟩,⟨(R u53 Z2757 53),Z6956,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z543,Z4154,Z543,Z543⟩,⟨Z1379,(R Z5313 u90 90),Z1379,Z1379⟩,⟨Z2152,Z6149,Z2152,Z2152⟩,⟨(R u57 Z2949 57),Z7092,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z728 15),Z4373,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 Z1566 63),Z5428,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u110 (R u109 Z2322 109) 110),Z6714,(R u110 (R u109 Z2322 109) 110),(R u110 (R u109 Z2322 109) 110)⟩,⟨Z3331,Z7243,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3632,Z7445,(R u4 Z157 4)⟩,⟨Z1088,Z4596,Z1088,Z1088⟩,⟨(R u116 (R u68 Z1864 68) 116),Z5673,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u116 Z2649 116),Z6866,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u4 Z352 4),Z3829,Z7720,(R u4 Z352 4)⟩,⟨(R u96 (R u87 Z1216 87) 96),Z5099,(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z2025,Z5809,Z2025,Z2025⟩,⟨(R u117 Z2789 117),Z7002,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4182,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1409,(R Z5338 u90 90),Z1409,Z1409⟩,⟨Z2215,Z6262,Z2215,Z2215⟩,⟨(R u57 Z3003 57),Z7128,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z854 65),Z4402,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 Z1649 96),Z5477,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u63 Z2409 63),Z6738,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3385,Z7284,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,Z7336,(R u65 Z20 65)⟩,⟨(R Z940 u23 23),Z4486,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1724,Z5529,Z1724,Z1724⟩,⟨Z2472,Z6768,Z2472,Z2472⟩⟩,⟨⟨(R u1 Z180 1),Z3684,Z7501,(R u1 Z180 1)⟩,⟨Z1118,Z4665,Z1118,Z1118⟩,⟨(R Z1948 u46 46),(R Z5714 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u116 Z2716 116),Z6908,(R u116 Z2716 116),(R u116 Z2716 116)⟩⟩,⟨⟨(R u65 Z422 65),Z3879,Z7797,(R u65 Z422 65)⟩,⟨(R Z1282 u90 90),Z5141,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2065,Z5864,Z2065,Z2065⟩,⟨(R u116 Z2897 116),Z7053,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4294 u90 90),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1479,(R (R Z5376 u90 90) u106 106),Z1479,Z1479⟩,⟨Z2241,Z6462,Z2241,Z2241⟩,⟨(R u116 Z3093 116),Z7178,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3547,Z7365,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z987 4),Z4528,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1790,Z5554,Z1790,Z1790⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6790,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z238,Z3722,Z7582,Z238⟩,⟨(R u87 Z1162 87),Z4710,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z1969,(R Z5754 u106 106),Z1969,Z1969⟩,⟨(R u117 Z2741 117),Z6932,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4132,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1352,Z5173,Z1352,Z1352⟩,⟨(R u57 Z2091 57),Z6090,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2933 121),Z7072,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4332 u106 106),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u14 Z1517 14),(R Z5405 u90 90),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2274,Z6582,Z2274,Z2274⟩,⟨(R u64 (R u63 Z3269 63) 64),Z7199,(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3583,Z7420,(R u4 Z143 4)⟩,⟨(R u117 Z1056 117),(R Z4564 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1831 4),Z5582,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u116 Z2601 116),Z6840,(R u116 Z2601 116),(R u116 Z2601 116)⟩⟩,⟨⟨(R u87 Z317 87),Z3782,Z7655,(R u87 Z317 87)⟩,⟨(R u87 Z1181 87),(R Z5081 u90 90),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2008,(R Z5783 u106 106),Z2008,Z2008⟩,⟨(R u53 Z2761 53),Z6976,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4166,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1386,(R Z5320 u90 90),Z1386,Z1386⟩,⟨Z2160,Z6174,Z2160,Z2160⟩,⟨(R u57 Z2953 57),Z7104,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z4380,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R u96 (R u87 Z1581 87) 96),Z5450,(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨(R u110 (R u109 Z2330 109) 110),Z6720,(R u110 (R u109 Z2330 109) 110),(R u110 (R u109 Z2330 109) 110)⟩,⟨Z3351,Z7250,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3639,Z7450,(R u68 Z161 68)⟩,⟨Z1097,Z4605,Z1097,Z1097⟩,⟨(R Z1893 u45 45),Z5687,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u116 Z2696 116),Z6885,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u68 Z366 68),Z3837,Z7738,(R u68 Z366 68)⟩,⟨(R u96 Z1222 96),Z5106,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2029,Z5838,Z2029,Z2029⟩,⟨(R u63 (R u53 Z2808 53) 63),Z7010,(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4258 u90 90),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1420 u32 32),(R Z5356 u90 90),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2222,Z6309,Z2222,Z2222⟩,⟨(R u57 Z3013 57),Z7132,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z873,Z4407,Z873,Z873⟩,⟨(R (R u96 Z1656 96) u128 128),Z5490,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u15 Z2419 15),Z6743,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3418,Z7296,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3495,Z7344,(R u65 Z24 65)⟩,⟨(R u87 Z948 87),Z4490,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1736,Z5537,Z1736,Z1736⟩,⟨(R u110 Z2481 110),Z6773,(R u110 Z2481 110),(R u110 Z2481 110)⟩⟩,⟨⟨(R u65 Z207 65),Z3692,Z7512,(R u65 Z207 65)⟩,⟨Z1122,Z4674,Z1122,Z1122⟩,⟨Z1954,Z5722,Z1954,Z1954⟩,⟨(R u53 Z2722 53),Z6912,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3883,Z7824,(R u65 Z430 65)⟩,⟨Z1305,(R Z5150 u106 106),Z1305,Z1305⟩,⟨Z2071,Z5966,Z2071,Z2071⟩,⟨(R u57 Z2916 57),Z7057,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),(R Z4299 u90 90),(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨(R Z1495 u125 125),(R (R Z5380 u90 90) u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2247,Z6522,Z2247,Z2247⟩,⟨Z3158,Z7182,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3564,Z7380,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u116 (R u68 Z1006 68) 116),Z4537,(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨Z1803,Z5566,Z1803,Z1803⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6803,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z251,Z3727,Z7602,Z251⟩,⟨(R u87 Z1166 87),Z4715,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z1982,(R Z5759 u106 106),Z1982,Z1982⟩,⟨(R u117 Z2747 117),Z6937,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u15 Z512 15),Z4141,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1364,Z5178,Z1364,Z1364⟩,⟨(R u121 Z2125 121),Z6121,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2938 121),Z7077,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z718 15),Z4353,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R Z1522 u32 32),(R Z5413 u90 90),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨Z2285,Z6618,Z2285,Z2285⟩,⟨(R u64 Z3276 64),Z7217,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3591,Z7428,(R u4 Z147 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z4570 u106 106),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u68 Z1851 68),Z5661,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2613,Z6848,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z335 4),Z3787,Z7688,(R u4 Z335 4)⟩,⟨(R Z1205 u23 23),(R Z5085 u90 90),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2012,Z5798,Z2012,Z2012⟩,⟨(R u117 Z2781 117),Z6985,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4170,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1390,(R Z5325 u90 90),Z1390,Z1390⟩,⟨Z2194,Z6206,Z2194,Z2194⟩,⟨(R u121 Z2973 121),Z7110,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u96 Z804 96),Z4386,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 Z1634 96),Z5461,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u110 (R u109 Z2376 109) 110),Z6728,(R u110 (R u109 Z2376 109) 110),(R u110 (R u109 Z2376 109) 110)⟩,⟨Z3357,Z7258,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3645,Z7456,(R u68 Z165 68)⟩,⟨Z1102,Z4613,Z1102,Z1102⟩,⟨(R u117 Z1907 117),Z5693,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u116 Z2700 116),Z6891,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u68 Z373 68),Z3854,Z7749,(R u68 Z373 68)⟩,⟨(R u96 Z1228 96),Z5111,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2038,Z5843,Z2038,Z2038⟩,⟨(R u63 (R u53 Z2820 53) 63),Z7028,(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨Z595,(R Z4270 u90 90),Z595,Z595⟩,⟨Z1429,(R Z5360 u90 90),Z1429,Z1429⟩,⟨Z2226,Z6322,Z2226,Z2226⟩,⟨(R u121 Z3028 121),Z7139,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z887,Z4413,Z887,Z887⟩,⟨(R u1 Z1663 1),Z5496,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u109 Z2429 109),Z6750,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3427,Z7300,Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3454,Z7311,(R u1 Z10 1)⟩,⟨Z913,Z4472,Z913,Z913⟩,⟨(R u65 Z1700 65),Z5506,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2459,Z6758,Z2459,Z2459⟩⟩,⟨⟨(R u68 Z170 68),Z3671,Z7468,(R u68 Z170 68)⟩,⟨Z1108,Z4656,Z1108,Z1108⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5703,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u116 Z2706 116),Z6898,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z387,Z3868,Z7771,Z387⟩,⟨(R u57 Z1245 57),Z5129,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2054,Z5850,Z2054,Z2054⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7042,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4286 u90 90),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1447,(R Z5367 u90 90),Z1447,Z1447⟩,⟨Z2234,Z6361,Z2234,Z2234⟩,⟨Z3052,Z7155,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3527,Z7355,(R u65 Z29 65)⟩,⟨Z967,Z4502,Z967,Z967⟩,⟨(R Z1763 u106 106),(R Z5544 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2489,Z6781,Z2489,Z2489⟩⟩,⟨⟨(R u65 Z218 65),Z3712,Z7525,(R u65 Z218 65)⟩,⟨Z1127,Z4686,Z1127,Z1127⟩,⟨Z1962,Z5738,Z1962,Z1962⟩,⟨(R u53 Z2729 53),Z6922,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u14 Z447 14),Z3926,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1314,(R Z5155 u106 106),Z1314,Z1314⟩,⟨Z2078,Z5998,Z2078,Z2078⟩,⟨(R u57 Z2922 57),Z7062,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4305 u90 90),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1500,(R Z5397 u90 90),Z1500,Z1500⟩,⟨Z2263,Z6541,Z2263,Z2263⟩,⟨(R (R Z3206 u125 125) u128 128),Z7191,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3572,Z7401,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u116 (R u68 Z1015 68) 116),Z4545,(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨Z1815,Z5572,Z1815,Z1815⟩,⟨(R Z2582 u52 52),Z6821,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨Z277,Z3760,Z7633,Z277⟩,⟨(R u87 Z1174 87),Z4724,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z1998,(R Z5772 u106 106),Z1998,Z1998⟩,⟨(R u53 Z2754 53),Z6943,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z535,(R Z4150 u106 106),Z535,Z535⟩,⟨Z1375,Z5187,Z1375,Z1375⟩,⟨Z2145,Z6134,Z2145,Z2145⟩,⟨Z2946,Z7086,Z2946,Z2946⟩⟩,⟨⟨(R u15 Z723 15),Z4361,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R (R Z1551 u78 78) u90 90),Z5425,(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R Z2292 u106 106),Z6662,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3321,Z7235,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3603,Z7439,(R u4 Z154 4)⟩,⟨Z1077,(R Z4578 u106 106),Z1077,Z1077⟩,⟨(R u116 (R u68 Z1860 68) 116),(R Z5668 u106 106),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u116 Z2646 116),Z6857,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u4 Z346 4),Z3806,Z7702,(R u4 Z346 4)⟩,⟨(R u87 Z1211 87),Z5095,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2022,Z5804,Z2022,Z2022⟩,⟨(R u117 Z2786 117),Z6995,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4179,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1396,(R Z5335 u90 90),Z1396,Z1396⟩,⟨Z2210,Z6234,Z2210,Z2210⟩,⟨(R u63 (R u57 Z3000 57) 63),Z7122,(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨(R u65 Z843 65),Z4397,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1643 96),(R Z5471 u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2401,Z6735,Z2401,Z2401⟩,⟨Z3378,Z7269,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3462,Z7329,(R u1 Z15 1)⟩,⟨Z917,Z4478,Z917,Z917⟩,⟨Z1715,Z5526,Z1715,Z1715⟩,⟨Z2463,Z6765,Z2463,Z2463⟩⟩,⟨⟨(R u68 Z174 68),Z3677,Z7476,(R u68 Z174 68)⟩,⟨Z1115,Z4662,Z1115,Z1115⟩,⟨(R Z1945 u46 46),(R Z5711 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u116 Z2713 116),Z6905,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u65 Z415 65),Z3876,Z7782,(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),Z5134,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2059,Z5858,Z2059,Z2059⟩,⟨(R Z2882 u52 52),Z7047,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4290 u90 90),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1472 u61 61),(R Z5371 u90 90),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2238,Z6418,Z2238,Z2238⟩,⟨(R u116 Z3087 116),Z7175,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3534,Z7362,(R u65 Z33 65)⟩,⟨(R u4 Z978 4),(R Z4514 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1787,(R Z5548 u106 106),Z1787,Z1787⟩,⟨Z2498,Z6785,Z2498,Z2498⟩⟩,⟨⟨(R u14 Z230 14),Z3718,Z7536,(R u14 Z230 14)⟩,⟨(R u87 Z1158 87),Z4701,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1966,Z5747,Z1966,Z1966⟩,⟨(R u117 Z2737 117),Z6926,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z464,(R Z4128 u90 90),Z464,Z464⟩,⟨Z1347,Z5162,Z1347,Z1347⟩,⟨Z2082,Z6042,Z2082,Z2082⟩,⟨(R (R u57 Z2929 57) u61 61),Z7069,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u15 Z711 15),Z4322,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u14 Z1508 14),(R Z5401 u90 90),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2267,Z6558,Z2267,Z2267⟩,⟨(R u64 (R u63 Z3265 63) 64),Z7195,(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3579,Z7412,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1041 53),(R Z4556 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1822 4),Z5578,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u116 Z2598 116),Z6830,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u15 Z290 15),Z3775,Z7646,(R u15 Z290 15)⟩,⟨(R u87 Z1178 87),(R Z5077 u90 90),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2004,(R Z5777 u106 106),Z2004,Z2004⟩,⟨(R u53 Z2758 53),Z6961,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z544 u79 79),Z4161,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1381,(R Z5315 u90 90),Z1381,Z1381⟩,⟨(R Z2157 u46 46),Z6157,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2950 57),Z7096,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z729 15),Z4374,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5429,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u110 (R u109 Z2323 109) 110),Z6715,(R u110 (R u109 Z2323 109) 110),(R u110 (R u109 Z2323 109) 110)⟩,⟨Z3333,Z7245,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3633,Z7446,(R u4 Z158 4)⟩,⟨Z1090,Z4597,Z1090,Z1090⟩,⟨(R u53 Z1874 53),Z5676,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2665,Z6871,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z353 4),Z3830,Z7733,(R u4 Z353 4)⟩,⟨(R u96 (R u87 Z1217 87) 96),Z5100,(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z2026,Z5811,Z2026,Z2026⟩,⟨Z2805,Z7003,Z2805,Z2805⟩⟩,⟨⟨(R u68 Z581 68),Z4184,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1415 u32 32),(R Z5352 u90 90),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2217,Z6282,Z2217,Z2217⟩,⟨(R u63 (R u57 Z3010 57) 63),Z7129,(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨Z859,Z4404,Z859,Z859⟩,⟨(R u96 Z1653 96),Z5479,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u15 Z2410 15),Z6739,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3412,Z7293,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,Z7337,(R u65 Z21 65)⟩,⟨Z941,Z4487,Z941,Z941⟩,⟨Z1729,Z5530,Z1729,Z1729⟩,⟨(R u64 Z2473 64),Z6769,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u1 Z186 1),Z3686,Z7502,(R u1 Z186 1)⟩,⟨Z1119,Z4666,Z1119,Z1119⟩,⟨(R Z1949 u46 46),(R Z5715 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u116 Z2717 116),Z6909,(R u116 Z2717 116),(R u116 Z2717 116)⟩⟩,⟨⟨(R u65 Z424 65),Z3880,Z7800,(R u65 Z424 65)⟩,⟨Z1299,Z5144,Z1299,Z1299⟩,⟨Z2066,Z5866,Z2066,Z2066⟩,⟨Z2901,Z7054,Z2901,Z2901⟩⟩,⟨⟨(R u14 Z664 14),(R Z4296 u90 90),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1481,(R (R Z5377 u90 90) u106 106),Z1481,Z1481⟩,⟨Z2242,Z6493,Z2242,Z2242⟩,⟨Z3094,Z7179,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3548,Z7367,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z999 68),Z4529,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1791,Z5555,Z1791,Z1791⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6796,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u14 Z242 14),Z3724,Z7588,(R u14 Z242 14)⟩,⟨(R u87 Z1163 87),Z4712,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u110 Z1970 110),(R Z5755 u106 106),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u117 Z2742 117),Z6934,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4133,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1353,Z5174,Z1353,Z1353⟩,⟨(R u57 Z2093 57),Z6106,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2934 121),Z7073,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z715 15),Z4344,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1518,(R Z5408 u90 90),Z1518,Z1518⟩,⟨Z2275,Z6602,Z2275,Z2275⟩,⟨(R u64 (R u63 Z3270 63) 64),Z7205,(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3585,Z7423,(R u4 Z144 4)⟩,⟨(R u117 Z1058 117),(R Z4565 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1833 4),Z5584,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u116 Z2602 116),Z6842,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u87 Z323 87),Z3783,Z7657,(R u87 Z323 87)⟩,⟨Z1182,(R Z5082 u90 90),Z1182,Z1182⟩,⟨Z2009,(R Z5784 u106 106),Z2009,Z2009⟩,⟨(R u53 Z2762 53),Z6979,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4167,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1387,(R Z5322 u90 90),Z1387,Z1387⟩,⟨(R Z2161 u46 46),Z6193,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2954 57),Z7107,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R Z4381 u106 106),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u96 (R u87 Z1584 87) 96),Z5451,(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,⟨(R u109 Z2334 109),Z6721,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3352,Z7251,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3641,Z7453,(R u68 Z162 68)⟩,⟨Z1099,Z4606,Z1099,Z1099⟩,⟨(R u117 Z1900 117),Z5689,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u116 Z2697 116),Z6886,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u68 Z367 68),Z3839,Z7742,(R u68 Z367 68)⟩,⟨(R u96 Z1223 96),Z5108,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2030,Z5839,Z2030,Z2030⟩,⟨(R u53 Z2809 53),Z7016,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4265 u90 90),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1425 96),(R Z5357 u90 90),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2223,Z6310,Z2223,Z2223⟩,⟨(R u57 Z3014 57),Z7134,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z879,Z4408,Z879,Z879⟩,⟨(R (R u96 Z1657 96) u128 128),Z5491,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6745,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3420,Z7297,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,Z7347,(R u65 Z25 65)⟩,⟨(R u87 Z954 87),Z4493,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1738,Z5538,Z1738,Z1738⟩,⟨(R u110 Z2482 110),Z6774,(R u110 Z2482 110),(R u110 Z2482 110)⟩⟩,⟨⟨(R u65 Z208 65),Z3696,Z7513,(R u65 Z208 65)⟩,⟨Z1123,Z4678,Z1123,Z1123⟩,⟨(R u110 Z1955 110),Z5723,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u53 Z2724 53),Z6914,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3884,Z7834,(R u65 Z431 65)⟩,⟨Z1310,(R Z5151 u106 106),Z1310,Z1310⟩,⟨Z2072,Z5970,Z2072,Z2072⟩,⟨(R u57 Z2917 57),Z7058,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),(R Z4300 u90 90),(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨(R Z1496 u125 125),(R Z5383 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2248,Z6533,Z2248,Z2248⟩,⟨(R (R Z3183 u46 46) u61 61),Z7183,(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3566,Z7385,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1008 68),Z4538,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1805,Z5567,Z1805,Z1805⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6809,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z264,Z3729,Z7609,Z264⟩,⟨(R u87 Z1167 87),Z4716,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z1984,(R Z5768 u106 106),Z1984,Z1984⟩,⟨(R u117 Z2748 117),Z6938,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z517,Z4142,Z517,Z517⟩,⟨Z1367,Z5179,Z1367,Z1367⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6126,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2942 121),Z7079,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z719 15),Z4354,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 Z1528 96),(R Z5415 u90 90),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2287,Z6630,Z2287,Z2287⟩,⟨(R u64 Z3278 64),Z7220,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3593,Z7431,(R u4 Z148 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z4573 u106 106),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u68 Z1853 68),(R Z5663 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2634 u52 52),Z6849,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u4 Z339 4),Z3789,Z7691,(R u4 Z339 4)⟩,⟨(R (R Z1206 u23 23) u32 32),(R Z5086 u90 90),(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,⟨Z2016,Z5799,Z2016,Z2016⟩,⟨(R u117 Z2782 117),Z6986,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4173,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1391,(R Z5328 u90 90),Z1391,Z1391⟩,⟨Z2196,Z6213,Z2196,Z2196⟩,⟨(R u121 Z2974 121),Z7115,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4388,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u96 Z1635 96),Z5462,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u110 (R u109 Z2377 109) 110),Z6731,(R u110 (R u109 Z2377 109) 110),(R u110 (R u109 Z2377 109) 110)⟩,⟨Z3359,Z7259,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3647,Z7458,(R u68 Z166 68)⟩,⟨Z1103,Z4614,Z1103,Z1103⟩,⟨(R u117 Z1909 117),Z5694,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u116 Z2701 116),Z6892,(R u116 Z2701 116),(R u116 Z2701 116)⟩⟩,⟨⟨(R u68 Z377 68),Z3859,Z7751,(R u68 Z377 68)⟩,⟨Z1235,Z5112,Z1235,Z1235⟩,⟨Z2042,Z5844,Z2042,Z2042⟩,⟨(R u117 Z2833 117),Z7037,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z599,(R (R Z4273 u90 90) u106 106),Z599,Z599⟩,⟨Z1430,(R Z5361 u90 90),Z1430,Z1430⟩,⟨Z2228,Z6326,Z2228,Z2228⟩,⟨(R u121 Z3029 121),Z7140,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z888,Z4414,Z888,Z888⟩,⟨(R u65 Z1689 65),Z5497,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2432,Z6751,Z2432,Z2432⟩,⟨Z3428,Z7301,Z3428,Z3428⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40580 ok40580)
