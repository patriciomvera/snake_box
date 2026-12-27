import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s34942 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506485) (lf 90117) (lf 90117)) (node (lf 125906229469349) (lf 139654083772500) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638012101) (lf 990899679556829196) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404873) (lf 17181671612) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1006739467) (lf 3318163) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511117) (lf 1022413882368851988) (lf 103915728511117) (lf 103915728511117)) (node (lf 64327135043605) (lf 1153018271562596372) (lf 64327135043605) (lf 64327135043605)) (lf 132506789224625)) (node (node (lf 12147925139) (lf 1035926877187244037) (lf 12147925139) (lf 12147925139)) (node (lf 103916265447589) (lf 140754334023716) (lf 103916265447589) (lf 103916265447589)) (node (lf 12765696389844703002650) (lf 846773497706709024) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 16443580601)) (node (node (lf 14832279693) (lf 139649520140332) (lf 14832279693) (lf 14832279693)) (node (lf 17114325179) (lf 1022439174357893188) (lf 17114325179) (lf 17114325179)) (node (lf 123709622460577) (lf 8191183127821809025072) (lf 123709622460577) (lf 123709622460577)) (lf 3211529))) (node (node (node (lf 1597575) (lf 3522881) (lf 1597575) (lf 1597575)) (node (lf 3288670247) (lf 1144052858447954010) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 140747554865166) (lf 44535388872717) (lf 44535388872717)) (node (lf 811083) (lf 8560226106682844512324) (lf 811083) (lf 811083))) (node (node (lf 9887797121270128132100) (lf 3211625) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11812552870) (lf 124807187447830) (lf 11812552870) (lf 11812552870)) (node (lf 65426780905495) (lf 1153040261795479572) (lf 65426780905495) (lf 65426780905495)) (lf 2023669)) (node (node (lf 5972893717) (lf 17046274055) (lf 5972893717) (lf 5972893717)) (node (lf 4228325399) (lf 1022421580829409328) (lf 4228325399) (lf 4228325399)) (node (lf 16980386013) (lf 1153025968949411872) (lf 16980386013) (lf 16980386013)) (lf 2072827)) (node (node (lf 14966546583) (lf 8412679166894570913844) (lf 14966546583) (lf 14966546583)) (node (lf 14161600707) (lf 124809335472216) (lf 14161600707) (lf 14161600707)) (node (lf 1859747) (lf 8560181059691454447664) (lf 1859747) (lf 1859747)) (lf 3326223))) (node (node (node (lf 122887) (lf 3342663) (lf 122887) (lf 122887)) (node (lf 12416589993) (lf 1022408384273760268) (lf 12416589993) (lf 12416589993)) (node (lf 62127843418185) (lf 140749836845070) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389533805) (lf 1153043564356943952) (lf 8389533805) (lf 8389533805))) (node (node (lf 3288604689) (lf 3359091) (lf 3288604689) (lf 3288604689)) (node (lf 16174686353) (lf 124809334964250) (lf 16174686353) (lf 16174686353)) (node (lf 122609976533143) (lf 990893083158052886) (lf 122609976533143) (lf 122609976533143)) (lf 8389566565)) (node (node (lf 50031738707979) (lf 139652607197191) (lf 50031738707979) (lf 50031738707979)) (node (lf 12416622761) (lf 120958627897400) (lf 12416622761) (lf 12416622761)) (node (lf 14967070935) (lf 990888686051000356) (lf 14967070935) (lf 14967070935)) (lf 9445872513900345000124)) (node (node (lf 15100813457) (lf 1008908577555513402) (lf 15100813457) (lf 15100813457)) (node (lf 1026930679425286276) (lf 140746883710988) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074085041039229124) (lf 1044938479991849016) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3293467))) (node (node (node (lf 79791760605869320014184452) (lf 3539285) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550758563) (lf 124806381305870) (lf 12550758563) (lf 12550758563)) (node (lf 1728595) (lf 140752387293198) (lf 1728595) (lf 1728595)) (lf 7584211047)) (node (node (lf 10403094675) (lf 3539325) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 1044959918857977888) (lf 12550824083) (lf 12550824083)) (node (lf 103971162662587912732344344) (lf 990888685379911706) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 2089207)) (node (node (lf 10805797013) (lf 139653412855910) (lf 10805797013) (lf 10805797013)) (node (lf 9224227824150619963546) (lf 124809066807384) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1585320401054597152) (lf 140752253648932) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 17249050849)) (node (node (lf 29140078338083) (lf 17046339660) (lf 29140078338083) (lf 29140078338083)) (node (lf 4899528773) (lf 1153009474932572172) (lf 4899528773) (lf 4899528773)) (node (lf 1108013067185963174) (lf 972881985733853246) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3211559)))) (node (node (node (node (lf 548871) (lf 3473719) (lf 548871) (lf 548871)) (node (lf 8412526037914533249156) (lf 1144034166481567830) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663051) (lf 1153035863212032012) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 990899682912272446) (lf 15638241481) (lf 15638241481))) (node (node (lf 2885902347) (lf 3440993) (lf 2885902347) (lf 2885902347)) (node (lf 130304812884109) (lf 1022424877485293588) (lf 130304812884109) (lf 130304812884109)) (node (lf 12544308434414017740820) (lf 936852086518841364) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1085497268139327664)) (node (node (lf 10256777027746147745798) (lf 139650056749063) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 134702591025301) (lf 1022424878693253158) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610379350171) (lf 846777895753285664) (lf 122610379350171) (lf 122610379350171)) (lf 17248755897)) (node (node (lf 990879889287708812) (lf 1144039661221216300) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 4228259873) (lf 1022435875957178438) (lf 4228259873) (lf 4228259873)) (node (lf 8302034753247350751392) (lf 882808892869345328) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3326217))) (node (node (node (lf 1335443) (lf 3490115) (lf 1335443) (lf 1335443)) (node (lf 3825541157) (lf 1144052858850607200) (lf 3825541157) (lf 3825541157)) (node (lf 12249124496039062568972) (lf 936836688792256526) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941731) (lf 1044956072983199812) (lf 1941731) (lf 1941731))) (node (node (lf 774698310208405636) (lf 3342697) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1450033) (lf 124809334931478) (lf 1450033) (lf 1450033)) (node (lf 103367511405016791359471638) (lf 846761402407534614) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2007219)) (node (node (lf 10268893333) (lf 125351037140999) (lf 10268893333) (lf 10268893333)) (node (lf 7986470951) (lf 124809335144496) (lf 7986470951) (lf 7986470951)) (node (lf 192420978090074) (lf 990906277968871456) (lf 192420978090074) (lf 192420978090074)) (lf 2072701)) (node (node (lf 122056529363094) (lf 8412724202890844700724) (lf 122056529363094) (lf 122056529363094)) (node (lf 46734412128323) (lf 140754334449752) (lf 46734412128323) (lf 46734412128323)) (node (lf 64328477483045) (lf 1153040263674527792) (lf 64328477483045) (lf 64328477483045)) (lf 3277077))) (node (node (node (lf 1237127) (lf 3457357) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 1022424876948422668) (lf 1400875) (lf 1400875)) (node (lf 62128917192721) (lf 14765490190) (lf 62128917192721) (lf 62128917192721)) (node (lf 7315693645) (lf 1153043564893814872) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456909) (lf 3506547) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 1022408385615937568) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 999902481436360726) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 7852564533)) (node (node (lf 1269899) (lf 1035951066443415557) (lf 1269899) (lf 1269899)) (node (lf 32439015923739) (lf 1044959920468590648) (lf 32439015923739) (lf 32439015923739)) (node (lf 17114587351) (lf 8560118002699601379364) (lf 17114587351) (lf 17114587351)) (lf 141304358756543)) (node (node (lf 2885984291) (lf 1144031965579231290) (lf 2885984291) (lf 2885984291)) (node (lf 12027664485213765386246) (lf 7674512144379207122956) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1892455) (lf 1153025970560024632) (lf 1892455) (lf 1892455)) (lf 3277089))) (node (node (node (lf 1646727) (lf 3211609) (lf 1646727) (lf 1646727)) (node (lf 26941055082509) (lf 124807723646990) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107586627) (lf 846759203250028564) (lf 6107586627) (lf 6107586627)) (lf 13577312605488510992464)) (node (node (lf 12013723795) (lf 1035922479140667397) (lf 12013723795) (lf 12013723795)) (node (lf 29140480991253) (lf 1022413883442593828) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691792317210304249880) (lf 120958896783386) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 17114783959)) (node (node (lf 12684845205) (lf 139654083960944) (lf 12684845205) (lf 12684845205)) (node (lf 139100906021045) (lf 127555966140515) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025212065) (lf 1153018272770555942) (lf 123710025212065) (lf 123710025212065)) (lf 3162371)) (node (node (lf 55528894308389) (lf 1035951066443415628) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436416069) (lf 7674638245168773726220) (lf 5436416069) (lf 5436416069)) (node (lf 1908841) (lf 140750643232836) (lf 1908841) (lf 1908841)) (lf 3309867)))) (node (node (node (node (lf 548899) (lf 3473723) (lf 548899) (lf 548899)) (node (lf 2751782947) (lf 1144039664039788630) (lf 2751782947) (lf 2751782947)) (node (lf 6107521035) (lf 1044956069225103372) (lf 6107521035) (lf 6107521035)) (node (lf 8855486620552901755048) (lf 1153040264614051902) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476885643) (lf 3375461) (lf 11476885643) (lf 11476885643)) (node (lf 8707709976289488486540) (lf 1044959918052671508) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48934106587159) (lf 140750106034196) (lf 48934106587159) (lf 48934106587159)) (lf 958547)) (node (node (lf 963853893275631750) (lf 139650460065850) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002857885867424759972) (lf 1044959919260631078) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610245066907) (lf 882808891795603488) (lf 122610245066907) (lf 122610245066907)) (lf 1153056760913395896)) (node (node (lf 990895282853150860) (lf 1144016572013559860) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 175926021586976) (lf 140752723689542) (lf 175926021586976) (lf 175926021586976)) (node (lf 9445746396616225063072) (lf 120958896963632) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3260685))) (node (node (node (lf 106501) (lf 3260741) (lf 106501) (lf 106501)) (node (lf 7046897705) (lf 1144046262183395430) (lf 7046897705) (lf 7046897705)) (node (lf 14966988999) (lf 140748628738062) (lf 14966988999) (lf 14966988999)) (node (lf 1859787) (lf 8560226107782356140102) (lf 1859787) (lf 1859787))) (node (node (lf 1187857) (lf 3457387) (lf 1187857) (lf 1187857)) (node (lf 7583703085) (lf 1022405086678351898) (lf 7583703085) (lf 7583703085)) (node (lf 122610110881991) (lf 1153009475603660822) (lf 122610110881991) (lf 122610110881991)) (lf 2023603)) (node (node (lf 12416393365) (lf 17046339591) (lf 12416393365) (lf 12416393365)) (node (lf 11437512784544570687510) (lf 140749300523056) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 15101321435) (lf 999920074293493792) (lf 15101321435) (lf 15101321435)) (lf 1711436586065756268)) (node (node (lf 122058542629014) (lf 1144037462734798900) (lf 122058542629014) (lf 122058542629014)) (node (lf 55530505183301) (lf 17181728988) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076773038304280612) (lf 1153043562209460272) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211543))) (node (node (node (lf 598023) (lf 3211601) (lf 598023) (lf 598023)) (node (lf 10994520700901422022666) (lf 1044959917515800588) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 15101206729) (lf 140750642249742) (lf 15101206729) (lf 15101206729)) (node (lf 7315497005) (lf 1153049062854688862) (lf 7315497005) (lf 7315497005))) (node (node (lf 14027202705) (lf 3187075) (lf 14027202705) (lf 14027202705)) (node (lf 3557187603) (lf 124807187529760) (lf 3557187603) (lf 3557187603)) (node (lf 9076798001593970114710) (lf 990900779739562006) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2007221)) (node (node (lf 12550627467) (lf 1035953265466703877) (lf 12550627467) (lf 12550627467)) (node (lf 11585104749883086422042) (lf 124807321976894) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1843297) (lf 120958896865316) (lf 1843297) (lf 1843297)) (lf 1148555360443547838)) (node (node (lf 11476967587) (lf 1144037463137452090) (lf 11476967587) (lf 11476967587)) (node (lf 14430052551) (lf 846759202713157644) (lf 14430052551) (lf 14430052551)) (node (lf 108203214782563847118798918) (lf 8191291218610912624696) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506467))) (node (node (node (lf 1646725) (lf 3342681) (lf 1646725) (lf 1646725)) (node (lf 11068532857727317475340) (lf 15235514382) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14430134419) (lf 6789122476433113088020) (lf 14430134419) (lf 14430134419)) (lf 13577312605488242360368)) (node (node (lf 7748434236364146507923) (lf 139649519812615) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363716797751741530132) (lf 138001327095844) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14564384921) (lf 1153040262198132762) (lf 14564384921) (lf 14564384921)) (lf 17249001657)) (node (node (lf 14832607387) (lf 139654889267324) (lf 14832607387) (lf 14832607387)) (node (lf 139100905971885) (lf 17181409403) (lf 139100905971885) (lf 139100905971885)) (node (lf 141302345490641) (lf 140750106181670) (lf 141302345490641) (lf 141302345490641)) (lf 3260675)) (node (node (lf 88255274414891845003001860) (lf 139654083772492) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047094345) (lf 990893082486964236) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243881) (lf 120960239239248) (lf 62129454243881) (lf 62129454243881)) (lf 3522861)))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 1144037465284935770) (lf 15503515811) (lf 15503515811)) (node (lf 14698504387) (lf 828743699054886926) (lf 14698504387) (lf 14698504387)) (node (lf 892971) (lf 990900782826569796) (lf 892971) (lf 892971))) (node (node (lf 42334217707533) (lf 3506533) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819243179) (lf 1022407285433204758) (lf 12819243179) (lf 12819243179)) (node (lf 48934106488855) (lf 1153030366190682132) (lf 48934106488855) (lf 48934106488855)) (lf 811091)) (node (node (lf 3825410071) (lf 123154362794060) (lf 3825410071) (lf 3825410071)) (node (lf 9002857885867424645268) (lf 103365904982064) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224362949183415074970) (lf 999902482107449376) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 2056315)) (node (node (lf 12819112087) (lf 1008905279020630068) (lf 12819112087) (lf 12819112087)) (node (lf 97322144410151951708749891) (lf 1022439175163199568) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 811043) (lf 990896383437815856) (lf 811043) (lf 811043)) (lf 3211535))) (node (node (node (lf 1155205) (lf 3211591) (lf 1155205) (lf 1155205)) (node (lf 15637749927) (lf 15235252347) (lf 15637749927) (lf 15637749927)) (node (lf 14899871942) (lf 120958090608654) (lf 14899871942) (lf 14899871942)) (node (lf 1663147) (lf 990910679236673616) (lf 1663147) (lf 1663147))) (node (node (lf 5435957263) (lf 3441009) (lf 5435957263) (lf 5435957263)) (node (lf 11879686313) (lf 124807187480602) (lf 11879686313) (lf 11879686313)) (node (lf 119311441649815) (lf 7969786155846221561878) (lf 119311441649815) (lf 119311441649815)) (lf 1859795)) (node (node (lf 14564139161) (lf 139652339130454) (lf 14564139161) (lf 14564139161)) (node (lf 466985) (lf 1022421581366280248) (lf 466985) (lf 466985)) (node (lf 1843423) (lf 1153049058693939232) (lf 1843423) (lf 1843423)) (lf 141304224653501)) (node (node (lf 1297089471455625232) (lf 1144052855897817140) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 97926681079912863791333380) (lf 140754334580840) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134705812644037) (lf 936852088934760504) (lf 134705812644037) (lf 134705812644037)) (lf 3162395))) (node (node (node (lf 598033) (lf 3375445) (lf 598033) (lf 598033)) (node (lf 11611234443) (lf 124804636262414) (lf 11611234443) (lf 11611234443)) (node (lf 16174948497) (lf 122060555403278) (lf 16174948497) (lf 16174948497)) (lf 16980484325)) (node (node (lf 1812111379) (lf 3416479) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 1022431475360464928) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348809) (lf 140752253534230) (lf 53332287348809) (lf 53332287348809)) (lf 2023543)) (node (node (lf 14698111123) (lf 139653278654564) (lf 14698111123) (lf 14698111123)) (node (lf 103916399648939) (lf 124807858847814) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332287299617) (lf 1153029267752779812) (lf 53332287299617) (lf 53332287299617)) (lf 17249067249)) (node (node (lf 12013887651) (lf 1144052856300470330) (lf 12013887651) (lf 12013887651)) (node (lf 15503777987) (lf 6493974566855176880140) (lf 15503777987) (lf 15503777987)) (node (lf 135805324288167) (lf 140752253812792) (lf 135805324288167) (lf 135805324288167)) (lf 3260709))) (node (node (node (lf 1384601) (lf 3473755) (lf 1384601) (lf 1384601)) (node (lf 103915460059277) (lf 17181925390) (lf 103915460059277) (lf 103915460059277)) (node (lf 48933972369477) (lf 7231862348601457147924) (lf 48933972369477) (lf 48933972369477)) (lf 141303419347121)) (node (node (lf 10182836929063844724740) (lf 98965106884660) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973740181) (lf 1022435873675477028) (lf 101716973740181) (lf 101716973740181)) (node (lf 1794139) (lf 6493992592248802672672) (lf 1794139) (lf 1794139)) (lf 17248985321)) (node (node (lf 12684894349) (lf 1144016571476688940) (lf 12684894349) (lf 12684894349)) (node (lf 1564735) (lf 1022425980218163268) (lf 1564735) (lf 1564735)) (node (lf 141302345474257) (lf 8560262118987189125158) (lf 141302345474257) (lf 141302345474257)) (lf 3514795)) (node (node (lf 125905692565667) (lf 1026943867054456916) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564270279) (lf 999902480765272076) (lf 14564270279) (lf 14564270279)) (node (lf 13282160193960348811304) (lf 999917877149286488) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3375413))))) (node (node (node (node (node (lf 548869) (lf 3522869) (lf 548869) (lf 548869)) (node (lf 125906229502117) (lf 139654889177172) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564335817) (lf 8560172032700990390284) (lf 14564335817) (lf 14564335817)) (node (lf 15638257865) (lf 1044957171957956702) (lf 15638257865) (lf 15638257865))) (node (node (lf 1812045835) (lf 3342687) (lf 1812045835) (lf 1812045835)) (node (lf 130304812916909) (lf 1022418280415428628) (lf 130304812916909) (lf 130304812916909)) (node (lf 12544308436063486623812) (lf 7674674278363839266836) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 141303419117745)) (node (node (lf 12147957909) (lf 1080962875676033076) (lf 12147957909) (lf 12147957909)) (node (lf 103916265447573) (lf 1022413883576811558) (lf 103916265447573) (lf 103916265447573)) (node (lf 12765696389844702937114) (lf 7674638256163890004000) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 16443449529)) (node (node (lf 14832607381) (lf 1144031964639707180) (lf 14832607381) (lf 14832607381)) (node (lf 2089151) (lf 1044959921273897028) (lf 2089151) (lf 2089151)) (node (lf 141302345441441) (lf 8560118009296671146032) (lf 141302345441441) (lf 141302345441441)) (lf 3227913))) (node (node (node (lf 1204363) (lf 3547567) (lf 1204363) (lf 1204363)) (node (lf 3825541159) (lf 1144039664710877280) (lf 3825541159) (lf 3825541159)) (node (lf 12249124497688531386436) (lf 120956614033422) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 811051) (lf 990910678431367236) (lf 811051) (lf 811051))) (node (node (lf 9887797121270329483268) (lf 3228009) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12752126122) (lf 1022424877619511318) (lf 12752126122) (lf 12752126122)) (node (lf 103367511432038939215151174) (lf 140752253517844) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2056437)) (node (node (lf 3825475609) (lf 17046757452) (lf 3825475609) (lf 3825475609)) (node (lf 7986470969) (lf 1022424879364341808) (lf 7986470969) (lf 7986470969)) (node (lf 138553499295962) (lf 990899680899006496) (lf 138553499295962) (lf 138553499295962)) (lf 2089211)) (node (node (lf 14966841499) (lf 8855401024664405458996) (lf 14966841499) (lf 14966841499)) (node (lf 14161633475) (lf 1022439175700070488) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 1153030368069730352) (lf 1876069) (lf 1876069)) (lf 3178773))) (node (node (node (lf 188423) (lf 3375437) (lf 188423) (lf 188423)) (node (lf 15637815465) (lf 1022418279878557708) (lf 15637815465) (lf 15637815465)) (node (lf 62128917192781) (lf 107764756545550) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194637) (lf 1153049061915164752) (lf 7584194637) (lf 7584194637))) (node (node (lf 5436088337) (lf 3391859) (lf 5436088337) (lf 5436088337)) (node (lf 132503030833321) (lf 1044959918455324698) (lf 132503030833321) (lf 132503030833321)) (node (lf 135804653068439) (lf 936852086653059094) (lf 135804653068439) (lf 135804653068439)) (lf 8389566549)) (node (node (lf 1270046982567772170) (lf 139652607565914) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12416622745) (lf 124809335210040) (lf 12416622745) (lf 12416622745)) (node (lf 17114587355) (lf 8560081973902582349860) (lf 17114587355) (lf 17114587355)) (lf 9445872513899808129212)) (node (node (lf 15100813465) (lf 139650459664442) (lf 15100813465) (lf 15100813465)) (node (lf 125357547602052) (lf 5903624713299868942348) (lf 125357547602052) (lf 125357547602052)) (node (lf 9003074085041039229092) (lf 140750106329144) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178785))) (node (node (node (lf 1187975) (lf 3424599) (lf 1187975) (lf 1187975)) (node (lf 12550758539) (lf 124806918242318) (lf 12550758539) (lf 12550758539)) (node (lf 5839167571) (lf 140753058463758) (lf 5839167571) (lf 5839167571)) (lf 1974385)) (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (node (lf 837768498751226002) (lf 140752723378208) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12691792317210438565912) (lf 1153018271965249562) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 2023655)) (node (node (lf 12684894363) (lf 139653412601863) (lf 12684894363) (lf 12684894363)) (node (lf 9224218816401005428890) (lf 14765490275) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025212121) (lf 6789194543922755797030) (lf 123710025212121) (lf 123710025212121)) (lf 141304224686305)) (node (node (lf 55528894275619) (lf 139652338729036) (lf 55528894275619) (lf 55528894275619)) (node (lf 5436416071) (lf 8191093036038052151308) (lf 5436416071) (lf 5436416071)) (node (lf 1044962122311188646) (lf 120959031279678) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3227943)))) (node (node (node (node (lf 155659) (lf 3359035) (lf 155659) (lf 155659)) (node (lf 8412526040113556504708) (lf 1144037465016500310) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5167996995) (lf 8191327223218675843084) (lf 5167996995) (lf 5167996995)) (node (lf 15638241449) (lf 1153029269497610302) (lf 15638241449) (lf 15638241449))) (node (node (lf 10403029131) (lf 3473761) (lf 10403029131) (lf 10403029131)) (node (lf 6936768500368374268044) (lf 1022431474555158548) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12544308436063486509076) (lf 972880883537870868) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 1153054011597390000)) (node (node (lf 10268893331) (lf 139650057429044) (lf 10268893331) (lf 10268893331)) (node (lf 103915996881045) (lf 1022425978204897318) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510733439179) (lf 990893083829141536) (lf 121510733439179) (lf 121510733439179)) (lf 15638143161)) (node (node (lf 990895282853200020) (lf 1144040760732860460) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 3825606689) (lf 124809335324742) (lf 3825606689) (lf 3825606689)) (node (lf 9445746397716005191840) (lf 891816092124102704) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3178765))) (node (node (node (lf 1597587) (lf 3178821) (lf 1597587) (lf 1597587)) (node (lf 7046766629) (lf 1144040764490956900) (lf 7046766629) (lf 7046766629)) (node (lf 12249124497688531337228) (lf 1044923081459761166) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056429) (lf 140752253911108) (lf 2056429) (lf 2056429))) (node (node (lf 1215980696489771014) (lf 3359083) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 3288703017) (lf 1022439171270885398) (lf 3288703017) (lf 3288703017)) (node (lf 122610110882003) (lf 6789122477532624715798) (lf 122610110882003) (lf 122610110882003)) (lf 2056439)) (node (node (lf 10805780631) (lf 126450682986501) (lf 10805780631) (lf 10805780631)) (node (lf 7986274327) (lf 1044959919931719728) (lf 7986274327) (lf 7986274327)) (node (lf 192420978090070) (lf 1153035864554209312) (lf 192420978090070) (lf 192420978090070)) (lf 1711436586065756268)) (node (node (lf 999903581619568790) (lf 8486511179185817124916) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 55530505150531) (lf 138003609256030) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731139018789) (lf 999920075367235632) (lf 57731139018789) (lf 57731139018789)) (lf 3293461))) (node (node (node (lf 1368199) (lf 3490125) (lf 1368199) (lf 1368199)) (node (lf 3959791659) (lf 1022431474018287628) (lf 3959791659) (lf 3959791659)) (node (lf 12396644407632368042000) (lf 17181409294) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7315693613) (lf 1044957174105440350) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940557) (lf 3539315) (lf 14026940557) (lf 14026940557)) (node (lf 434227) (lf 1022413883174158368) (lf 434227) (lf 434227)) (node (lf 9076798002144061571222) (lf 140750106050582) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 7852433461)) (node (node (lf 1532059) (lf 139653010202720) (lf 1532059) (lf 1532059)) (node (lf 11585104751532957909034) (lf 140752723574840) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1827031) (lf 1153022670682914852) (lf 1827031) (lf 1827031)) (lf 1153061709118619870)) (node (node (lf 3422904355) (lf 8265123232001670463546) (lf 3422904355) (lf 3422904355)) (node (lf 12027736542807803314182) (lf 990873291277369356) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 65428391796839) (lf 990899682509619256) (lf 65428391796839) (lf 65428391796839)) (lf 3326241))) (node (node (node (lf 1187973) (lf 3227993) (lf 1187973) (lf 1187973)) (node (lf 11068532859376786292772) (lf 124807857881102) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107586579) (lf 1153003977911222292) (lf 6107586579) (lf 6107586579)) (lf 13577312605488510992432)) (node (node (lf 14161207443) (lf 1080958476085460999) (lf 14161207443) (lf 14161207443)) (node (lf 31339638464533) (lf 1022418281489170468) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101272279) (lf 140750106083354) (lf 15101272279) (lf 15101272279)) (lf 16577781975)) (node (node (lf 14832328853) (lf 139654889177093) (lf 14832328853) (lf 14832328853)) (node (lf 12685107373) (lf 127558584074344) (lf 12685107373) (lf 12685107373)) (node (lf 123710025179345) (lf 990893084231794726) (lf 123710025179345) (lf 123710025179345)) (lf 3187075)) (node (node (lf 55528894341157) (lf 139653009899596) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286981) (lf 990888684440387596) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243941) (lf 120959568150598) (lf 62129454243941) (lf 62129454243941)) (lf 3375405)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6912548903) (lf 1144040763551432790) (lf 6912548903) (lf 6912548903)) (node (lf 1663171) (lf 140752253452300) (lf 1663171) (lf 1663171)) (node (lf 909421) (lf 140752253861950) (lf 909421) (lf 909421))) (node (node (lf 13624369291) (lf 3391845) (lf 13624369291) (lf 13624369291)) (node (lf 8707709974640019669132) (lf 140752723279892) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232775721031) (lf 1153025968144105492) (lf 52232775721031) (lf 52232775721031)) (lf 958515)) (node (node (lf 1253401) (lf 139650459451399) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759956) (lf 140752723427366) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224371956933029675210) (lf 936852087324147744) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1108019664322756792)) (node (node (lf 10805797015) (lf 1026919677798481972) (lf 10805797015) (lf 10805797015)) (node (lf 175925618933792) (lf 140754334302278) (lf 175925618933792) (lf 175925618933792)) (node (lf 827491) (lf 999902483181191216) (lf 827491) (lf 827491)) (lf 3293453))) (node (node (node (lf 172037) (lf 3293509) (lf 172037) (lf 172037)) (node (lf 11342766245) (lf 1144052859253260390) (lf 11342766245) (lf 11342766245)) (node (lf 122059750981830) (lf 103365904564238) (lf 122059750981830) (lf 122059750981830)) (node (lf 1859755) (lf 1153035867104346182) (lf 1859755) (lf 1859755))) (node (node (lf 1140973581) (lf 3285391) (lf 1140973581) (lf 1140973581)) (node (lf 7583703081) (lf 1022413882771505178) (lf 7583703081) (lf 7583703081)) (node (lf 135804653084887) (lf 990883187553255446) (lf 135804653084887) (lf 135804653084887)) (lf 2056419)) (node (node (lf 14563877013) (lf 17046757460) (lf 14563877013) (lf 14563877013)) (node (lf 1515577) (lf 140754334122032) (lf 1515577) (lf 1515577)) (node (lf 15101321431) (lf 1044956070567280672) (lf 15101321431) (lf 15101321431)) (lf 208915598835820)) (node (node (lf 1318945) (lf 1144039661758087220) (lf 1318945) (lf 1318945)) (node (lf 55531042054213) (lf 17181925596) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076771388835266596) (lf 1153049059767681072) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227927))) (node (node (node (lf 204805) (lf 3244369) (lf 204805) (lf 204805)) (node (lf 1417387) (lf 140752723214348) (lf 1417387) (lf 1417387)) (node (lf 16174948553) (lf 140750776483854) (lf 16174948553) (lf 16174948553)) (lf 16175177957)) (node (node (lf 936845490254913676) (lf 3219847) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 483379) (lf 1022421579755667488) (lf 483379) (lf 483379)) (node (lf 1777753) (lf 990906277297782806) (lf 1777753) (lf 1777753)) (lf 16980549861)) (node (node (lf 14698111115) (lf 1035953267681312868) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124557991190806554) (lf 107764756799556) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690018385) (lf 140750106165284) (lf 53332690018385) (lf 53332690018385)) (lf 17249067261)) (node (node (lf 12013838499) (lf 1144039662160740410) (lf 12013838499) (lf 12013838499)) (node (lf 15503794375) (lf 990874390789013516) (lf 15503794375) (lf 15503794375)) (node (lf 108203214782563847118798886) (lf 990910677626060856) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178789))) (node (node (node (lf 1253521) (lf 3359067) (lf 1253521) (lf 1253521)) (node (lf 97318390292645) (lf 124809468690446) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 7674566191972782178324) (lf 14698569923) (lf 14698569923)) (lf 13577312604388730732592)) (node (node (lf 1220629) (lf 139649520558124) (lf 1220629) (lf 1220629)) (node (lf 11363716796102272647188) (lf 1022424878559035428) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101272265) (lf 1044956070164627482) (lf 15101272265) (lf 15101272265)) (lf 16577798361)) (node (node (lf 10805747853) (lf 810742496027377708) (lf 10805747853) (lf 10805747853)) (node (lf 16980091061) (lf 17181925564) (lf 16980091061) (lf 16980091061)) (node (lf 123709890961617) (lf 990896382766727206) (lf 123709890961617) (lf 123709890961617)) (lf 3293443)) (node (node (lf 88255274414894044227608580) (lf 139654889177164) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7047159881) (lf 8191183108030599725068) (lf 7047159881) (lf 7047159881)) (node (lf 62129454227529) (lf 999913479102775376) (lf 62129454227529) (lf 62129454227529)) (lf 3211569)))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 1138823) (lf 1138823)) (node (lf 1035920284480454790) (lf 1144039664308224090) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698504331) (lf 140747420631054) (lf 14698504331) (lf 14698504331)) (node (lf 909411) (lf 8560181070686570725444) (lf 909411) (lf 909411))) (node (node (lf 9887652990688889487364) (lf 3539301) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819243175) (lf 1022408384944848918) (lf 12819243175) (lf 12819243175)) (node (lf 47834326425623) (lf 990906277163565076) (lf 47834326425623) (lf 47834326425623)) (lf 811059)) (node (node (lf 5972893719) (lf 126450682920965) (lf 5972893719) (lf 5972893719)) (node (lf 4228325427) (lf 124807187660848) (lf 4228325427) (lf 4228325427)) (node (lf 9224371956382669815962) (lf 1044938478381236256) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1024123)) (node (node (lf 14966595735) (lf 1026919677798547508) (lf 14966595735) (lf 14966595735)) (node (lf 13356277955) (lf 1044959922079203408) (lf 13356277955) (lf 13356277955)) (node (lf 1876195) (lf 1153025970023153712) (lf 1876195) (lf 1876195)) (lf 3244303))) (node (node (node (lf 1220741) (lf 3227975) (lf 1220741) (lf 1220741)) (node (lf 11879653541) (lf 124809066274904) (lf 11879653541) (lf 11879653541)) (node (lf 14899822790) (lf 140749299908622) (lf 14899822790) (lf 14899822790)) (node (lf 1126029664382959786) (lf 1153040265822011472) (lf 1126029664382959786) (lf 1126029664382959786))) (node (node (lf 2214731789) (lf 3457393) (lf 2214731789) (lf 2214731789)) (node (lf 11879686289) (lf 1022424877887946778) (lf 11879686289) (lf 11879686289)) (node (lf 135804250415255) (lf 990888685111476246) (lf 135804250415255) (lf 135804250415255)) (lf 1859763)) (node (node (lf 7969822190145161576596) (lf 1035947767908483077) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 466969) (lf 1022424879901212728) (lf 466969) (lf 466969)) (node (lf 17114603743) (lf 6789194542823244169252) (lf 17114603743) (lf 17114603743)) (lf 141304224522429)) (node (node (lf 1319065) (lf 981886979388571706) (lf 1319065) (lf 1319065)) (node (lf 97926681115941660810297348) (lf 720652908340822028) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 134705812644005) (lf 972880885953790008) (lf 134705812644005) (lf 134705812644005)) (lf 3195163))) (node (node (node (lf 335897) (lf 3424597) (lf 335897) (lf 335897)) (node (lf 1400995) (lf 124805307432974) (lf 1400995) (lf 1400995)) (node (lf 132506252353737) (lf 127558113624078) (lf 132506252353737) (lf 132506252353737)) (lf 15906676909)) (node (node (lf 5570207763) (lf 3441021) (lf 5570207763) (lf 5570207763)) (node (lf 12148170915) (lf 1022435873407041568) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348761) (lf 1153049058022850582) (lf 53332287348761) (lf 53332287348761)) (lf 7986798679)) (node (node (lf 12550627467) (lf 1080990361923141637) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648923) (lf 114361826566224) (lf 103916399648923) (lf 103916399648923)) (node (lf 1585320401457315920) (lf 990906278237306916) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 17249067233)) (node (node (lf 8338730055520019054755) (lf 125351037141068) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503909063) (lf 7674566187574735667212) (lf 15503909063) (lf 15503909063)) (node (lf 128108608413863) (lf 8560289150480558047288) (lf 128108608413863) (lf 128108608413863)) (lf 3309861))) (node (node (node (lf 1646745) (lf 3490139) (lf 1646745) (lf 1646745)) (node (lf 103915728511141) (lf 1022405086275698708) (lf 103915728511141) (lf 103915728511141)) (node (lf 46734814781461) (lf 6789194534027151147028) (lf 46734814781461) (lf 46734814781461)) (lf 132507057660081)) (node (node (lf 10182981044251920580612) (lf 1008905281637974068) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103915996995749) (lf 124809335046180) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232909905947) (lf 7969732118148251156512) (lf 52232909905947) (lf 52232909905947)) (lf 17248985305)) (node (node (lf 14832377997) (lf 1008900880974053420) (lf 14832377997) (lf 14832377997)) (node (lf 516155) (lf 1022431477776384068) (lf 516155) (lf 516155)) (node (lf 123709890896033) (lf 140752253665318) (lf 123709890896033) (lf 123709890896033)) (lf 3547567)) (node (node (lf 125906229436579) (lf 139653009899604) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638012103) (lf 140750105968652) (lf 15638012103) (lf 15638012103)) (node (lf 13282160193960214593576) (lf 1044953873423073368) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3391797))))) (node (node (node (node (node (lf 90119) (lf 3408183) (lf 90119) (lf 90119)) (node (lf 6641602578041397330052) (lf 8265123247394833252438) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638077641) (lf 1153030365653811212) (lf 15638077641) (lf 15638077641)) (node (lf 15638257833) (lf 140752388063326) (lf 15638257833) (lf 15638257833))) (node (node (lf 2885787659) (lf 3375457) (lf 2885787659) (lf 2885787659)) (node (lf 103915460010125) (lf 103364025933844) (lf 103915460010125) (lf 103915460010125)) (node (lf 12544182333624451366932) (lf 990893083023835156) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 1153054011597586640)) (node (node (lf 810731505810817156) (lf 139650056749061) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973625493) (lf 103365233893414) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696388194831515674) (lf 990888685782564896) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 17248887001)) (node (node (lf 14832607373) (lf 1144034163662995500) (lf 14832607373) (lf 14832607373)) (node (lf 4228325425) (lf 140752723673156) (lf 4228325425) (lf 4228325425)) (node (lf 141302345375905) (lf 1153022671488221232) (lf 141302345375905) (lf 141302345375905)) (lf 3260681))) (node (node (node (lf 1335435) (lf 3359043) (lf 1335435) (lf 1335435)) (node (lf 7046766631) (lf 1144040764222521440) (lf 7046766631) (lf 7046766631)) (node (lf 12248998395249496195084) (lf 140747823333390) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 614443) (lf 8191327254005001420868) (lf 614443) (lf 614443))) (node (node (lf 11610988683) (lf 3260777) (lf 11610988683) (lf 11610988683)) (node (lf 12752126118) (lf 1022425977131155478) (lf 12752126118) (lf 12752126118)) (node (lf 103366625961301253300994070) (lf 8560289130689348747284) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 2007267)) (node (node (lf 5972959257) (lf 117656804573268) (lf 5972959257) (lf 5972959257)) (node (lf 3825524759) (lf 1022431476434206768) (lf 3825524759) (lf 3825524759)) (node (lf 1826911) (lf 1153029267484344352) (lf 1826911) (lf 1826911)) (lf 2056411)) (node (node (lf 14966841495) (lf 1144031965176578100) (lf 14966841495) (lf 14966841495)) (node (lf 8338874188302428700867) (lf 1044959922616074328) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 59930430971973) (lf 990906279042613296) (lf 59930430971973) (lf 59930430971973)) (lf 3195157))) (node (node (node (lf 319495) (lf 3391821) (lf 319495) (lf 319495)) (node (lf 15637881001) (lf 103363489062924) (lf 15637881001) (lf 15637881001)) (node (lf 62127843418129) (lf 114361826410510) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584194605) (lf 999920078051590232) (lf 7584194605) (lf 7584194605))) (node (node (lf 5436219409) (lf 3424627) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833297) (lf 140752723329050) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804116066455) (lf 972880883672088598) (lf 135804116066455) (lf 135804116066455)) (lf 8389566517)) (node (node (lf 1270064574753816586) (lf 1026943867054456839) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 101716906541208) (lf 120958628094008) (lf 101716906541208) (lf 101716906541208)) (node (lf 1827035) (lf 1153018272636338212) (lf 1827035) (lf 1827035)) (lf 9335178535360133824700)) (node (node (lf 15100813457) (lf 8043744288718243676218) (lf 15100813457) (lf 15100813457)) (node (lf 125357748953220) (lf 6789068428839538032652) (lf 125357748953220) (lf 125357748953220)) (node (lf 9003056068993060733092) (lf 990896383974686776) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3211553))) (node (node (node (lf 1253511) (lf 3490135) (lf 1253511) (lf 1253511)) (node (lf 1417261) (lf 12617277454) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 5903633724897170210836) (lf 6107603027) (lf 6107603027)) (lf 62129856913489)) (node (node (lf 14161191059) (lf 8926167047) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 140754333990944) (lf 1482805) (lf 1482805)) (node (lf 12691760790363645214744) (lf 846777895350632474) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 2023639)) (node (node (lf 14832378011) (lf 139653412872294) (lf 14832378011) (lf 14832378011)) (node (lf 9224227823600260169882) (lf 15235514556) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123710025212113) (lf 846773498109362214) (lf 123710025212113) (lf 123710025212113)) (lf 17248952545)) (node (node (lf 29140078370853) (lf 139652607197260) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973286983) (lf 846773496364531724) (lf 5973286983) (lf 5973286983)) (node (lf 9076843046387410583718) (lf 140750240579646) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3260711)))) (node (node (node (node (lf 548875) (lf 3391803) (lf 548875) (lf 548875)) (node (lf 8412526040113757855876) (lf 8486529212276024311894) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6107537483) (lf 1153040261258608652) (lf 6107537483) (lf 6107537483)) (node (lf 16175145161) (lf 990906279982137406) (lf 16175145161) (lf 16175145161))) (node (node (lf 11476770955) (lf 3490145) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488486564) (lf 1022435872601735188) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1761367) (lf 120958896734228) (lf 1761367) (lf 1761367)) (lf 1153054011328954544)) (node (node (lf 14429659287) (lf 1008908580172857402) (lf 14429659287) (lf 14429659287)) (node (lf 134702322458773) (lf 1022431475763118118) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510733439131) (lf 1153022670414479392) (lf 121510733439131) (lf 121510733439131)) (lf 1153056760913527000)) (node (node (lf 990895282853200012) (lf 1144046258291081260) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 175926021652528) (lf 1022439174492110918) (lf 175926021652528) (lf 175926021652528)) (node (lf 9445746397716005126304) (lf 936852088397889584) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3195149))) (node (node (node (lf 1597603) (lf 3195205) (lf 1597603) (lf 1597603)) (node (lf 3825606697) (lf 1144046262049177700) (lf 3825606697) (lf 3825606697)) (node (lf 14027415751) (lf 140748226035726) (lf 14027415751) (lf 14027415751)) (node (lf 1941707) (lf 1153043563551637572) (lf 1941707) (lf 1941707))) (node (node (lf 148435143614470) (lf 3391851) (lf 148435143614470) (lf 148435143614470)) (node (lf 62125695672361) (lf 140752723296278) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441748167) (lf 846764700942467094) (lf 119311441748167) (lf 119311441748167)) (lf 2023651)) (node (node (lf 12416393367) (lf 17046339589) (lf 12416393367) (lf 12416393367)) (node (lf 11437260579666500304918) (lf 140749300326448) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 123710025195735) (lf 990910676015448096) (lf 123710025195735) (lf 123710025195735)) (lf 208915598884980)) (node (node (lf 122058542678170) (lf 8855446060660679245876) (lf 122058542678170) (lf 122058542678170)) (node (lf 55531042021443) (lf 127558113624163) (lf 55531042021443) (lf 55531042021443)) (node (lf 64328208785445) (lf 1044956071641022512) (lf 64328208785445) (lf 64328208785445)) (lf 3326229))) (node (node (node (lf 1630343) (lf 3539277) (lf 1630343) (lf 1630343)) (node (lf 3959775267) (lf 1022435872064864268) (lf 3959775267) (lf 3959775267)) (node (lf 12396716465226405969936) (lf 140750239547406) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8389501005) (lf 140752388325470) (lf 8389501005) (lf 8389501005))) (node (node (lf 11879587985) (lf 3252619) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 1022418281220735008) (lf 3959857203) (lf 3959857203)) (node (lf 9076770979996205891734) (lf 990896381692985366) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2072821)) (node (node (lf 1794203) (lf 139653009899527) (lf 1794203) (lf 1794203)) (node (lf 11585104751532957909018) (lf 140754334187576) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 17114587351) (lf 882808892064038948) (lf 17114587351) (lf 17114587351)) (lf 1153061709118619838)) (node (node (lf 87650737709102135901454371) (lf 8412697184591615311930) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 98531217821732469624815622) (lf 8191020978444014092300) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 65427989127239) (lf 990900782021263416) (lf 65427989127239) (lf 65427989127239)) (lf 3359011))) (node (node (node (lf 1253509) (lf 3277145) (lf 1253509) (lf 1253509)) (node (lf 90673421184014633310388236) (lf 124808529051662) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14698602707) (lf 846761402273316884) (lf 14698602707) (lf 14698602707)) (lf 111225344864161882050265136)) (node (node (lf 12013756563) (lf 139649519812613) (lf 12013756563) (lf 12013756563)) (node (lf 11363446580124630417428) (lf 103365099675684) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 123709622509721) (lf 990906277566218266) (lf 123709622509721) (lf 123709622509721)) (lf 17249001705)) (node (node (lf 12684845197) (lf 139654889250940) (lf 12684845197) (lf 12684845197)) (node (lf 16980091067) (lf 17181409379) (lf 16980091067) (lf 16980091067)) (node (lf 141302345490649) (lf 8560118003799113007142) (lf 141302345490649) (lf 141302345490649)) (lf 3195139)) (node (node (lf 88253503491431971867082756) (lf 139653278367820) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028805) (lf 1153018271025725452) (lf 7047028805) (lf 7047028805)) (node (lf 57731273498697) (lf 140750777450566) (lf 57731273498697) (lf 57731273498697)) (lf 3440941)))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 1138821) (lf 1138821)) (node (lf 10847144904496058220550) (lf 1144046261109653590) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1794251) (lf 8560289126291302236172) (lf 1794251) (lf 1794251)) (node (lf 893027) (lf 1153043563148984382) (lf 893027) (lf 893027))) (node (node (lf 909820593553113227) (lf 3424613) (lf 909820593553113227) (lf 909820593553113227)) (node (lf 8707709976289488437388) (lf 140754333892628) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 65427317923927) (lf 990899680093700116) (lf 65427317923927) (lf 65427317923927)) (lf 974947)) (node (node (lf 1677910037) (lf 139650460082234) (lf 1677910037) (lf 1677910037)) (node (lf 9002839869819446395028) (lf 140754334040102) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956933029675162) (lf 972880884343177248) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1153056760108089528)) (node (node (lf 12819112091) (lf 1035926877187440692) (lf 12819112091) (lf 12819112091)) (node (lf 1597507) (lf 1022435876628267088) (lf 1597507) (lf 1597507)) (node (lf 843875) (lf 1044938479454978096) (lf 843875) (lf 843875)) (lf 3326221))) (node (node (node (lf 303109) (lf 3342661) (lf 303109) (lf 303109)) (node (lf 11879653543) (lf 1144052859924349040) (lf 11879653543) (lf 11879653543)) (node (lf 13960298694) (lf 936845484885409806) (lf 13960298694) (lf 13960298694)) (node (lf 2056395) (lf 140752253927494) (lf 2056395) (lf 2056395))) (node (node (lf 2214731791) (lf 3375473) (lf 2214731791) (lf 2214731791)) (node (lf 7583703057) (lf 1022418280818081818) (lf 7583703057) (lf 7583703057)) (node (lf 122610110881943) (lf 1153012774138593302) (lf 122610110881943) (lf 122610110881943)) (lf 2056403)) (node (node (lf 12416458905) (lf 1026938371845161046) (lf 12416458905) (lf 12416458905)) (node (lf 466997) (lf 103366441852984) (lf 466997) (lf 466997)) (node (lf 15101321431) (lf 140752253616160) (lf 15101321431) (lf 15101321431)) (lf 141304224719037)) (node (node (lf 6509830169) (lf 1144040761269731380) (lf 6509830169) (lf 6509830169)) (node (lf 55531042086981) (lf 140752723886174) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132933) (lf 855787295641944120) (lf 130307766132933) (lf 130307766132933)) (lf 3277079))) (node (node (node (lf 204817) (lf 3260753) (lf 204817) (lf 204817)) (node (lf 11611234467) (lf 140754333827084) (lf 11611234467) (lf 11611234467)) (node (lf 16175079633) (lf 140751447654414) (lf 16175079633) (lf 16175079633)) (lf 16980517101)) (node (node (lf 1204243) (lf 3375485) (lf 1204243) (lf 1204243)) (node (lf 417827) (lf 1022424878290599968) (lf 417827) (lf 417827)) (node (lf 53332287348821) (lf 1153035863883120662) (lf 53332287348821) (lf 53332287348821)) (lf 16980549813)) (node (node (lf 14698373275) (lf 139653278638180) (lf 14698373275) (lf 14698373275)) (node (lf 105016045559987) (lf 124807724630084) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332690018337) (lf 7674728330355460833316) (lf 53332690018337) (lf 53332690018337)) (lf 141304359002353)) (node (node (lf 11476983971) (lf 1144040761672384570) (lf 11476983971) (lf 11476983971)) (node (lf 127008023060679) (lf 1153003977374351372) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563297027211302) (lf 999920075904106552) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3195173))) (node (node (node (lf 1384593) (lf 3391835) (lf 1384593) (lf 1384593)) (node (lf 103915728511147) (lf 127558583386126) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698569875) (lf 990879888884105236) (lf 14698569875) (lf 14698569875)) (lf 132507057856689)) (node (node (lf 46732801122323) (lf 98965106819124) (lf 46732801122323) (lf 46732801122323)) (node (lf 103916265447603) (lf 1022425978070679588) (lf 103916265447603) (lf 103916265447603)) (node (lf 15101272217) (lf 140752253567002) (lf 15101272217) (lf 15101272217)) (lf 16577798329)) (node (node (lf 12684894357) (lf 1144013272941756460) (lf 12684894357) (lf 12684894357)) (node (lf 16980091053) (lf 1022424880303865918) (lf 16980091053) (lf 16980091053)) (node (lf 141302345474265) (lf 1153029267886997542) (lf 141302345474265) (lf 141302345474265)) (lf 3326211)) (node (node (lf 125905424130211) (lf 139652338729044) (lf 125905424130211) (lf 125905424130211)) (node (lf 13490512069) (lf 882808890453426188) (lf 13490512069) (lf 13490512069)) (node (lf 62129454227497) (lf 140751448539216) (lf 62129454227497) (lf 62129454227497)) (lf 3244337)))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 1144040763819868250) (lf 1384489) (lf 1384489)) (node (lf 44535388921869) (lf 747680004065902606) (lf 44535388921869) (lf 44535388921869)) (node (lf 909387) (lf 1153030369411907652) (lf 909387) (lf 909387))) (node (node (lf 9887797105876965343236) (lf 3457383) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12819194023) (lf 1022418280549646358) (lf 12819194023) (lf 12819194023)) (node (lf 65427317907527) (lf 1153035863748902932) (lf 65427317907527) (lf 65427317907527)) (lf 679987)) (node (node (lf 2214797333) (lf 17046274053) (lf 2214797333) (lf 2214797333)) (node (lf 3825623063) (lf 103365905178672) (lf 3825623063) (lf 3825623063)) (node (lf 15101305051) (lf 140750106132512) (lf 15101305051) (lf 15101305051)) (lf 1007707)) (node (node (lf 14966841505) (lf 139650057011252) (lf 14966841505) (lf 14966841505)) (node (lf 13624713411) (lf 140752723771472) (lf 13624713411) (lf 13624713411)) (node (lf 1892579) (lf 990899681972748336) (lf 1892579) (lf 1892579)) (lf 3260687))) (node (node (node (lf 1351813) (lf 3260743) (lf 1351813) (lf 1351813)) (node (lf 12416524453) (lf 124803965108236) (lf 12416524453) (lf 12416524453)) (node (lf 1712209) (lf 103366441500686) (lf 1712209) (lf 1712209)) (node (lf 1941613) (lf 999920077514719312) (lf 1941613) (lf 1941613))) (node (node (lf 3288473613) (lf 3482023) (lf 3288473613) (lf 3288473613)) (node (lf 16174686381) (lf 1022431474957811738) (lf 16174686381) (lf 16174686381)) (node (lf 122609976631447) (lf 1153018271696814102) (lf 122609976631447) (lf 122609976631447)) (lf 1728691)) (node (node (lf 1269787) (lf 139652607197189) (lf 1269787) (lf 1269787)) (node (lf 3825639465) (lf 1022431476971077688) (lf 3825639465) (lf 3825639465)) (node (lf 14967070935) (lf 846773497975144484) (lf 14967070935) (lf 14967070935)) (lf 9445872513900345131228)) (node (node (lf 1319057) (lf 1008908577555447866) (lf 1319057) (lf 1319057)) (node (lf 109964384813188) (lf 936825693675831308) (lf 109964384813188) (lf 109964384813188)) (node (lf 128108474179749) (lf 120958897029176) (lf 128108474179749) (lf 128108474179749)) (lf 3244315))) (node (node (node (lf 598041) (lf 3473749) (lf 598041) (lf 598041)) (node (lf 1532075) (lf 124805575901198) (lf 1532075) (lf 1532075)) (node (lf 132506252353681) (lf 17181671438) (lf 132506252353681) (lf 132506252353681)) (lf 16980484269)) (node (node (lf 1812127763) (lf 3473789) (lf 1812127763) (lf 1812127763)) (node (lf 12148170899) (lf 124809335013408) (lf 12148170899) (lf 12148170899)) (node (lf 53332287332425) (lf 6493974574551758274586) (lf 53332287332425) (lf 53332287332425)) (lf 974951)) (node (node (lf 14698111115) (lf 1135033558256893957) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 124808529936464) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1585320401457315872) (lf 1153035864822644772) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 141304358904033)) (node (node (lf 1351717) (lf 131948912214092) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 990879888347234316) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805189808295) (lf 1153043562746331192) (lf 135805189808295) (lf 135805189808295)) (lf 3326245))) (node (node (node (lf 1646761) (lf 3539291) (lf 1646761) (lf 1646761)) (node (lf 97318390243469) (lf 1022407285298987028) (lf 97318390243469) (lf 97318390243469)) (node (lf 64327403610181) (lf 846773496901402644) (lf 64327403610181) (lf 64327403610181)) (lf 141303419314385)) (node (node (lf 83418980840614172431630340) (lf 1026919677798285319) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103915996995733) (lf 1044959919126413348) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232909840411) (lf 990882088712699936) (lf 52232909840411) (lf 52232909840411)) (lf 17248985273)) (node (node (lf 14832607393) (lf 1135001672419475500) (lf 14832607393) (lf 14832607393)) (node (lf 1564859) (lf 1022435875822960708) (lf 1564859) (lf 1564859)) (node (lf 141302345474209) (lf 846777896827027504) (lf 141302345474209) (lf 141302345474209)) (lf 3383707)) (node (node (lf 99517413531813) (lf 139653278367828) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399365) (lf 990896381021896716) (lf 14027399365) (lf 14027399365)) (node (lf 15638257893) (lf 140751985410136) (lf 15638257893) (lf 15638257893)) (lf 3424565))))) (node (node (node (node (node (lf 155655) (lf 3424567) (lf 155655) (lf 155655)) (node (lf 8412490009117514285188) (lf 8855419057754612645974) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638143177) (lf 990906276626694156) (lf 15638143177) (lf 15638143177)) (node (lf 16175145189) (lf 140753059151976) (lf 16175145189) (lf 16175145189))) (node (node (lf 1812062219) (lf 3408225) (lf 1812062219) (lf 1812062219)) (node (lf 130303739076749) (lf 124807187431444) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308436063486623764) (lf 8560117993903508357140) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1153054011597586608)) (node (node (lf 1237015) (lf 139650057412660) (lf 1237015) (lf 1237015)) (node (lf 134702591025317) (lf 124807187578918) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610379350227) (lf 1153018272367902752) (lf 122610379350227) (lf 122610379350227)) (lf 17248886969)) (node (node (lf 846764701211852940) (lf 1144037462197927980) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 4228325409) (lf 140754334285892) (lf 4228325409) (lf 4228325409)) (node (lf 9445746397716005191888) (lf 855787295105073200) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3293449))) (node (node (node (lf 1597579) (lf 3457347) (lf 1597579) (lf 1597579)) (node (lf 3288670245) (lf 1144046261780742240) (lf 3288670245) (lf 3288670245)) (node (lf 12249124497688531386380) (lf 792721498568917006) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 109412288176133264657432618) (lf 999920076709412932) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11611021453) (lf 3309929) (lf 11611021453) (lf 11611021453)) (node (lf 12752076966) (lf 1022435872735952918) (lf 12752076966) (lf 12752076966)) (node (lf 103367511432038939215151126) (lf 1153049057888632852) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2007251)) (node (node (lf 5973155865) (lf 123154362794068) (lf 5973155865) (lf 5973155865)) (node (lf 4228177943) (lf 1022435874480783408) (lf 4228177943) (lf 4228177943)) (node (lf 53332690034775) (lf 1153030366995988512) (lf 53332690034775) (lf 53332690034775)) (lf 2056379)) (node (node (lf 104464343318678) (lf 1144034164199866420) (lf 104464343318678) (lf 104464343318678)) (node (lf 1613893) (lf 140752723837016) (lf 1613893) (lf 1613893)) (node (lf 59930430971941) (lf 1153035865627951152) (lf 59930430971941) (lf 59930430971941)) (lf 3227925))) (node (node (node (lf 581639) (lf 3440973) (lf 581639) (lf 581639)) (node (lf 8560118009301034123428) (lf 124807187365900) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 62128917192777) (lf 118759872987150) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389501029) (lf 140752254074968) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805715085) (lf 3473779) (lf 10805715085) (lf 10805715085)) (node (lf 1080961228892078224) (lf 1022407286104293408) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 9076798002144061571270) (lf 120958896750614) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 7852564565)) (node (node (lf 1269907) (lf 1026943869403299936) (lf 1269907) (lf 1269907)) (node (lf 1531963) (lf 138003474743352) (lf 1531963) (lf 1531963)) (node (lf 17114587355) (lf 990893084097576996) (lf 17114587355) (lf 17114587355)) (lf 141304358953151)) (node (node (lf 2617548835) (lf 8855401027962940342330) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 7231790286609372577804) (lf 1630279) (lf 1630279)) (node (lf 9003074083391570215076) (lf 8560145035292481929272) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244321))) (node (node (node (lf 1384583) (lf 3178841) (lf 1384583) (lf 1384583)) (node (lf 24741897609229) (lf 15235252238) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 6789077440436839301140) (lf 6107619411) (lf 6107619411)) (lf 62129454063665)) (node (node (lf 10403111059) (lf 126452897726469) (lf 10403111059) (lf 10403111059)) (node (lf 31339638579221) (lf 1022408385884373028) (lf 31339638579221) (lf 31339638579221)) (node (lf 12691792317210438467608) (lf 936852086921494554) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 17114783975)) (node (node (lf 10403094669) (lf 139654083944560) (lf 10403094669) (lf 10403094669)) (node (lf 12685107381) (lf 122058407960670) (lf 12685107381) (lf 12685107381)) (node (lf 141302345490653) (lf 8560081975002093977638) (lf 141302345490653) (lf 141302345490653)) (lf 1157564759124345056)) (node (node (lf 55528357437477) (lf 1026943867054456908) (lf 55528357437477) (lf 55528357437477)) (node (lf 7047028807) (lf 7231916387398939181068) (lf 7047028807) (lf 7047028807)) (node (lf 1108012517094375590) (lf 120959433932868) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3326247)))) (node (node (node (node (lf 548883) (lf 3440955) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 8855464093750886432854) (lf 1368103) (lf 1368103)) (node (lf 6107521091) (lf 999920072951316492) (lf 6107521091) (lf 6107521091)) (node (lf 16175145129) (lf 1153035866567475262) (lf 16175145129) (lf 16175145129))) (node (node (lf 13624254603) (lf 3514795) (lf 13624254603) (lf 13624254603)) (node (lf 8707655931444491223180) (lf 124809334915092) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232775721043) (lf 999902481302142996) (lf 52232775721043) (lf 52232775721043)) (lf 958563)) (node (node (lf 14429642899) (lf 139650459451397) (lf 14429642899) (lf 14429642899)) (node (lf 6936804533563976614036) (lf 1022435873809694758) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610245066955) (lf 855787294031331360) (lf 122610245066955) (lf 122610245066955)) (lf 1153056760913526968)) (node (node (lf 990895282450497676) (lf 1144052855360946220) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 175926021652512) (lf 1044959921408114758) (lf 175926021652512) (lf 175926021652512)) (node (lf 9445746397715736690848) (lf 972880885416919088) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3244301))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 1144052859119042660) (lf 7046832169) (lf 7046832169)) (node (lf 14966989003) (lf 140748494503950) (lf 14966989003) (lf 14966989003)) (node (lf 1941675) (lf 1153049061109858372) (lf 1941675) (lf 1941675))) (node (node (lf 148435076464646) (lf 3441003) (lf 148435076464646) (lf 148435076464646)) (node (lf 3288702993) (lf 140754333909014) (lf 3288702993) (lf 3288702993)) (node (lf 119311441748119) (lf 990879889018322966) (lf 119311441748119) (lf 119311441748119)) (lf 2023635)) (node (node (lf 14563877015) (lf 17046741076) (lf 14563877015) (lf 14563877015)) (node (lf 11437512784544570687526) (lf 140752723509296) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 15101321435) (lf 1153040262600785952) (lf 15101321435) (lf 15101321435)) (lf 208915598884972)) (node (node (lf 122058542678166) (lf 9298167918430513791028) (lf 122058542678166) (lf 122058542678166)) (node (lf 46734412161093) (lf 127558584336488) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076773038304280644) (lf 140752253747248) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162391))) (node (node (node (lf 204807) (lf 3178833) (lf 204807) (lf 204807)) (node (lf 3959775243) (lf 124809334849548) (lf 3959775243) (lf 3959775243)) (node (lf 12396716473473078722576) (lf 120959432949774) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8389500973) (lf 140753059414120) (lf 8389500973) (lf 8389500973))) (node (node (lf 14027071633) (lf 3449251) (lf 14027071633) (lf 14027071633)) (node (lf 3557187619) (lf 103364831240224) (lf 3557187619) (lf 3557187619)) (node (lf 9076798002144061472918) (lf 990899680227917846) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2007269)) (node (node (lf 12550627475) (lf 139653010219104) (lf 12550627475) (lf 12550627475)) (node (lf 11585104751532957843482) (lf 104466221916222) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2089183) (lf 936852087592583204) (lf 2089183) (lf 2089183)) (lf 1153061709118423230)) (node (node (lf 11208532131) (lf 1144034164602519610) (lf 11208532131) (lf 11208532131)) (node (lf 12027736550504451858438) (lf 1153002877862707212) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 57731273252903) (lf 990906279579484216) (lf 57731273252903) (lf 57731273252903)) (lf 3457315))) (node (node (node (lf 1384581) (lf 3293529) (lf 1384581) (lf 1384581)) (node (lf 11068532859376786292748) (lf 124809065988110) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14430134467) (lf 6493974571253223391252) (lf 14430134467) (lf 14430134467)) (lf 13577312605488510795824)) (node (node (lf 14161240211) (lf 139649520541740) (lf 14161240211) (lf 14161240211)) (node (lf 11363716797751741530148) (lf 124807187562532) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14564384969) (lf 1153035864151556122) (lf 14564384969) (lf 14564384969)) (lf 17249001689)) (node (node (lf 14832328845) (lf 139654889177095) (lf 14832328845) (lf 14832328845)) (node (lf 12685058221) (lf 17181728956) (lf 12685058221) (lf 12685058221)) (node (lf 123710025179297) (lf 1044938478783889446) (lf 123710025179297) (lf 123710025179297)) (lf 3227907)) (node (node (lf 88255274378863047984037892) (lf 139653412601932) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973352521) (lf 846777894411108364) (lf 5973352521) (lf 5973352521)) (node (lf 62129454243913) (lf 972891881338503248) (lf 62129454243913) (lf 62129454243913)) (lf 3457325)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 15503532199) (lf 1144052858179518550) (lf 15503532199) (lf 15503532199)) (node (lf 1663115) (lf 1153049057351761932) (lf 1663115) (lf 1663115)) (node (lf 893003) (lf 7674737355146901635140) (lf 893003) (lf 893003))) (node (node (lf 1155085) (lf 3457381) (lf 1155085) (lf 1155085)) (node (lf 11879669927) (lf 1022405086409916438) (lf 11879669927) (lf 11879669927)) (node (lf 52232775720983) (lf 1153029266679037972) (lf 52232775720983) (lf 52232775720983)) (lf 974931)) (node (node (lf 2214797335) (lf 117656804573260) (lf 2214797335) (lf 2214797335)) (node (lf 9002857884217955877012) (lf 1022418282294476848) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956933029609626) (lf 120958896832544) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1153055660596461752)) (node (node (lf 14966595739) (lf 139650056945716) (lf 14966595739) (lf 14966595739)) (node (lf 4765294659) (lf 124809335406672) (lf 4765294659) (lf 4765294659)) (node (lf 811075) (lf 140750106263600) (lf 811075) (lf 811075)) (lf 3162383))) (node (node (node (lf 565253) (lf 3162439) (lf 565253) (lf 565253)) (node (lf 12416524455) (lf 16845865059) (lf 12416524455) (lf 12416524455)) (node (lf 14899871946) (lf 972874282441244686) (lf 14899871946) (lf 14899871946)) (node (lf 2056363) (lf 1153049061244076102) (lf 2056363) (lf 2056363))) (node (node (lf 3288473615) (lf 3408241) (lf 3288473615) (lf 3288473615)) (node (lf 11216124826914660876304) (lf 103364428587034) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135804250415303) (lf 846773497035620374) (lf 135804250415303) (lf 135804250415303)) (lf 2056371)) (node (node (lf 14563942553) (lf 1035945568885194757) (lf 14563942553) (lf 14563942553)) (node (lf 3825639465) (lf 124807187726392) (lf 3825639465) (lf 3825639465)) (node (lf 17114603743) (lf 1153043561135718432) (lf 17114603743) (lf 17114603743)) (lf 141304224653533)) (node (node (lf 6509830161) (lf 1144046258827952180) (lf 6509830161) (lf 6509830161)) (node (lf 97926090784102505085681668) (lf 140753059471464) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307766132901) (lf 882808893406216248) (lf 130307766132901) (lf 130307766132901)) (lf 3326231))) (node (node (node (lf 335889) (lf 3342673) (lf 335889) (lf 335889)) (node (lf 12550774955) (lf 124804502028302) (lf 12550774955) (lf 12550774955)) (node (lf 15101206673) (lf 140751984590862) (lf 15101206673) (lf 15101206673)) (lf 16175177901)) (node (node (lf 1543675923) (lf 3391869) (lf 1543675923) (lf 1543675923)) (node (lf 417811) (lf 1022425977802244128) (lf 417811) (lf 417811)) (node (lf 48934106603593) (lf 8560262110191096102934) (lf 48934106603593) (lf 48934106603593)) (lf 16443547829)) (node (node (lf 12550627475) (lf 139653278367751) (lf 12550627475) (lf 12550627475)) (node (lf 105016045559963) (lf 108864268427334) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332689952801) (lf 990899681167441956) (lf 53332689952801) (lf 53332689952801)) (lf 141304359002337)) (node (node (lf 12013854883) (lf 1144046259230605370) (lf 12013854883) (lf 12013854883)) (node (lf 14430036163) (lf 1153006176397639692) (lf 14430036163) (lf 14430036163)) (node (lf 135805324288199) (lf 1044956072177893432) (lf 135805324288199) (lf 135805324288199)) (lf 3227941))) (node (node (node (lf 1646737) (lf 3440987) (lf 1646737) (lf 1646737)) (node (lf 95119232770189) (lf 17181728782) (lf 95119232770189) (lf 95119232770189)) (node (lf 981902380672499858) (lf 1153009475469443092) (lf 981902380672499858) (lf 981902380672499858)) (lf 141303419347153)) (node (node (lf 46732801155093) (lf 98961684070407) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973740197) (lf 1022431475628900388) (lf 101716973740197) (lf 101716973740197)) (node (lf 1008925627905540248) (lf 1153049058291286042) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 16577667257)) (node (node (lf 14832378005) (lf 837764093791649836) (lf 14832378005) (lf 14832378005)) (node (lf 1135011022429913260) (lf 1044959920871243838) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 123709890961569) (lf 990906278371524646) (lf 123709890961569) (lf 123709890961569)) (lf 3416479)) (node (node (lf 99517413499043) (lf 139652607197268) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027399367) (lf 936852085981970444) (lf 14027399367) (lf 14027399367)) (node (lf 13282128667113555558440) (lf 120960776110168) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3309873)))) (node (node (node (node (lf 1335431) (lf 3473729) (lf 1335431) (lf 1335431)) (node (lf 2751782949) (lf 1144046261378089050) (lf 2751782949) (lf 2751782949)) (node (lf 42336231399437) (lf 891795194289242126) (lf 42336231399437) (lf 42336231399437)) (node (lf 909355) (lf 990906280384790596) (lf 909355) (lf 909355))) (node (node (lf 81000834017446539126980612) (lf 3178857) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 104465417191590) (lf 103364160151574) (lf 104465417191590) (lf 104465417191590)) (node (lf 52232641372183) (lf 8560262109091584475156) (lf 52232641372183) (lf 52232641372183)) (lf 111830139851395718072385586)) (node (node (lf 3825410069) (lf 17046741068) (lf 3825410069) (lf 3825410069)) (node (lf 4228325415) (lf 138001327194160) (lf 4228325415) (lf 4228325415)) (node (lf 16980353243) (lf 990896382364074016) (lf 16980353243) (lf 16980353243)) (lf 1007675)) (node (node (lf 12819062935) (lf 8043744285419708792884) (lf 12819062935) (lf 12819062935)) (node (lf 14161584323) (lf 140754334384208) (lf 14161584323) (lf 14161584323)) (node (lf 1859779) (lf 1153029268558086192) (lf 1859779) (lf 1859779)) (lf 3293455))) (node (node (node (lf 1613957) (lf 3293511) (lf 1613957) (lf 1613957)) (node (lf 15637749925) (lf 1022405085738827788) (lf 15637749925) (lf 15637749925)) (node (lf 53331750395977) (lf 120958627545102) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584194661) (lf 140752254009424) (lf 7584194661) (lf 7584194661))) (node (node (lf 5435957261) (lf 3506545) (lf 5435957261) (lf 5435957261)) (node (lf 16174686377) (lf 1022435873004388378) (lf 16174686377) (lf 16174686377)) (node (lf 118211661586583) (lf 846777895082197014) (lf 118211661586583) (lf 118211661586583)) (lf 9224480056518695862450)) (node (node (lf 50031738707987) (lf 139652607549530) (lf 50031738707987) (lf 50031738707987)) (node (lf 3825639449) (lf 1022435875017654328) (lf 3825639449) (lf 3825639449)) (node (lf 140202699612375) (lf 7231916400593078714404) (lf 140202699612375) (lf 140202699612375)) (lf 9445872513900345131196)) (node (node (lf 1843361) (lf 139650459598906) (lf 1843361) (lf 1843361)) (node (lf 1026930679425286276) (lf 120955674411020) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130307497435301) (lf 999902483718062136) (lf 130307497435301) (lf 130307497435301)) (lf 3277083))) (node (node (node (lf 598057) (lf 3490133) (lf 598057) (lf 598057)) (node (lf 1400971) (lf 124805710135310) (lf 1400971) (lf 1400971)) (node (lf 1080987069898621072) (lf 1044957166320730126) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 1135039063399366828)) (node (node (lf 10134659219) (lf 3506557) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 1022439171941974048) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332377) (lf 846773497304055834) (lf 53332287332377) (lf 53332287332377)) (lf 974935)) (node (node (lf 14698373275) (lf 139653412601861) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 118759873077336) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1585320401457250336) (lf 1044956070835716132) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 17249050865)) (node (node (lf 24741763391523) (lf 138546787287116) (lf 24741763391523) (lf 24741763391523)) (node (lf 1646665) (lf 8560009903114404757516) (lf 1646665) (lf 1646665)) (node (lf 1108013067185963206) (lf 882809993186279486) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3162407))) (node (node (node (lf 7379454317793767374980) (lf 3162463) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130304007577765) (lf 1022408384810631188) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933972254741) (lf 990888684977258516) (lf 48933972254741) (lf 48933972254741)) (lf 141303419314353)) (node (node (lf 10182981059645284720644) (lf 1026919680147488820) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 99517816152213) (lf 140752723410980) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765696389844703002698) (lf 1153011675298037792) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 16443580633)) (node (node (lf 12684796045) (lf 139649520074796) (lf 12684796045) (lf 12684796045)) (node (lf 17114325179) (lf 124809335308356) (lf 17114325179) (lf 17114325179)) (node (lf 141302345441489) (lf 990893084902883376) (lf 141302345441489) (lf 141302345441489)) (lf 3178761)) (node (node (lf 125905692598437) (lf 139653412601940) (lf 125905692598437) (lf 125905692598437)) (node (lf 14564270277) (lf 7674728317161321299980) (lf 14564270277) (lf 14564270277)) (node (lf 16175145191) (lf 122060556173406) (lf 16175145191) (lf 16175145191)) (lf 3473717))))))
set_option maxRecDepth 524288 in
private def p34942 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dd60dc8f750f653e467c780fb10d21e9646987a49ebf11747af4f8f87d613a27c6c06101363e2e7b987809f131a043858f8b019e2d347c48b329f171c2c340860f169a2ccc7c3807f026e3e261c58ae49f0f18dc7c14f4981ae0422578cb150c1e3dac35586370d462bc43458f490e223e0c7c38f5e9d973b2c3c64f8789ea3e1622e807e9f07012c1504807919e201a7a4cb1515e21a2c2ff860f1ed63d247c28f8300ca0d0c09a81311ece086c012872706ee1c9422a80a90a4606427c2caf11e9711643454f49962a2bc434585ff0c1e3d042d18f6b0c6e3d247c180cb05223d2c1474f838c6e3e0675782a09eff1b24462c8cf118a1a7a7a5c3010412007c7a547fb91b21fea7a4c63700ca3d9c10d81cf1e920a327bec8cd10d53dee3e18f7991a21e5a7bbc86b1eeb23343e34f678c6e0a82578cb150c1e3d047b586ab0d463d9c388872312e21c9c2d182c1057a01fc4c7834306ee08344dc81eb15e13d9e7af8b150d023d9a7b9c8d30f193dc61bb8b729edf04dc7b6c0cd00fd3d3631a84349773013421a4b159e823dac3438685162a00f401f8bb9160216ac5c34b1581a21a8c355870f04823d3403f8eaf0d661aac2f0804d0e4625945dc8b150b9e2e4a7b5c6ab0d4618343428f6988061c327b0c0cf00fd3d6605382909e833d045b94f4d8d561a8c38681390e1d3d067ac86a30d563d04387860d0e222d347a68f611ed213ac7af4f6989ee3d9e31a8bb30ac610da7b2c5511ebd3d8e3c688d30f613d86340838b16653d3635186ab1e823d343884f5f97661c942914f5d874e120a7adc06103de3d5e3ea87809ea30af41bb4f419ea21c2c3068f411ead3d66572817d17653d5e5d48f571766060c54a847f170e0f1601f83c49eaf1c8c4fe47858f0a03ec45987a89eab13a4767c0611d9e21b27a9c783119a214a7a8cf410d561a8c34386850e1a034420181390e4609047a747d7919a1f5a7a7c95512b201fa7a0c6b30e4e1a8c3038f410d0e170c13d83769e9b1c9427a852317653d2e22c807e9e932ecc7a3c185051d3d1629c858e9e8704e403f4f418d661aac36886070e1e0c042e14f3f84960d3a79ec2bd05453a5672f86c31d293cee11381ec9e73052c732c36b1cc93bee3918efa902b2054411887c9d0b3a144394f37849609340f64863919e218a79ac8bd0cc222c2799c13904823cc6068807e9e5f208c40a489d917a2272796c3db0bbd3cae443855c9e533a1c46a4e718e3e0dec7384f2788ce149c27f4f2581a2117c791c07d058d3c8646c88869e3f18c435c85189e3b100403f4f1b8e4e395c1b18e5905be0b8477a47b991a21ee278ccecf00c1395e393863904c2098c72b477d8efa1faa458c8b10c4d3c5e20a863a9e2b1ba43a54ef38e4e1af416f82e11de6146a788c7271e221452789c7270a3a055428b85150c723c4635e83648eef1ddc46b4f0f84ba18ea786c72704ba0dfc3a886b106c93c2e47188729e130e44446c8d711b2206a3bcc77911193c1e26a84a687031c9c1c087509e0b1c9c1be8364899f1c9c0af8eec8993133c35784c89e07105c209802e9e030f6c21d45d58b2a175277fc59d07b61bac2f34efd8c9a1cce36187329df70dfc3a648ab8efa22ac3134ef98a6a163a77bc62711aa238c455487b8ef221ea43ac8d910e93bd620d8ef3883200ba778c2b10cd53bbe2cf85a1005d3bb623685410a353bae46e8849917a2122774c66b1dcf235c46c88b68ed71dac3cb80aa9dcb0ac43374ee38e4e0df412e8ed49dc3166c36986590b853b7e12e837d05453b7612e82a29d6f166c32d8eb6915b22b43134edb8c4e21e445e88b09db313fc2138ed790e6238c4214ed582960d92769c87311c62352768c0df02093b3e4598784863300f411981cf04110c3e18786a906313b363d28ecb91a61f12764c46d0a293b1e07280e30d7d3b160028007028536ee16c835c85cf322c1738dba896712ac25986be9d8700ec098807e9d83176c1fd8eac9d7f1b5c1894ebd839e081a75dc6d106250efe2cd859f077d3ae611a823305193ade39382570c753ad609c84071d5d3ace12982a09d6300e414380a89d5b012c7564cf9845e08ac67c4eaf809608dc03f4ead843600b41ee4eab8cfa117a754c04d07f601fa753c5fd04113a9669c86671a553a8e14082c69d430d1474fc6d1062d3a760b98179062d1f5646987d49d3708cc02581cf04353a660068005000201841e4877f106f234441b4e978efa1cc646a87309d2b185c3984e938e421964369873e9d23101403f4e8f9d1e1cc446a877d101623041a586230d3d3a3e30a86190d3e0d2c746c8c5119e203a745c07309ed3a260ac815d005d3a1e471880a9d0b238c4424e559caa146a741c3d7005d399e2c986c90c96399a740c335071d39fe16c83169cfb21cc23283b50efa21642414e7b8a9606a273cc09703ba0a4a73bc51f029a1c842a284150a2d39d626a855a9ce7166c2e04e7185a60d2a730c7b3119a1e6a410c7251cc11dee3bd88209cdf0ffc3864e6d8e4a11b429e84150a2539ae392846d0a7a105428d4e698d8a193c395480d91b22032733c1eb0b65399612b83609cc71e5c468884e9cc31054236851a915b23644564e5f8e3a119427f4e5d87360fd436783c09cb7193c3974e598a321af41b14e578a3239562398475005d394e0398079058d) (ReplayFast.packedGroup 6 0x20f6459883c8edf23343b7483b919a228a417c8cd105d1f8e46687e28f6723343d947a7919a1e9a411c8cd1075200e41188028fe3208c3f847cf911e1f3a432c88f10c9217e447885e9097223c4254895917a22c21ccc8bd07311e2645e8788910722f445d47fd919e1ff242dc8cf10b522064678894902f205c4414835902e20d243fc817115121c640b887090af205c42b4841902e2102128c88104a120b644088a68fef22043fb47db91021f6a3b6c8d30ed920a6469882c8f77234c3dd476991a21da2413c8d110fd1f7e46887de8d3f232c34f482591921a7a3f4c8c70d3d1f46460869e8c4f22bc3134399904e0e623e7c82907311f36412839884a31fa412841cd8fa207323c4c7cf03991e1e3e681cc80c31e2403047818f0e01823bfc78100c11dd63bf806080271dd400947718ee2004a3b9c77300251dbe3b780128edb1db40094fdf876a19243638429012e0a4c7eec1dd0b650d2e38f834a86a71c7c1a9434d8e3e0d321a8c71f06a11cbe38d872e8a071c7428144ff8e3a13fa280c71d0a01141638e85048b63164c2d845b38b2616ca7dbc6571f6d2c063918b008d471c843514e658e4e399279cc7271e713cf61298f3c9e2b1c8c78a4ed180763b42776c7251dd93b263928ec89b771c9c6dd4ebd84663af2760c2391d813ac60658eb08437012c10d43dd809a0f723a6c7230e991d3e391874e8e971c8c3a547518e461d42103c03d040d145e39285168a2b1c9428a43658e4e0d9228dc7250a35144e39285128a331c9428c47418e421d020edc5a103b50e962cf83a48bcf16742f3411180920442054c0390151041601d81048b87166c2e145c58b3617122f2c59d0bc9178e2ce85e28bc316742f045df8b3a177a102c03d0409083601e820c841300f4104420b807a082a1dec03f07790f0e01f83c2878300fc1e0435d8e4e0d721afc72706bd0d86393836086c71c9c1b14e698e3639a22e3c59b0b8d1d1639087448e871c843a1473f8e421cfa39ec7210e793eee38d8fba9f4f00f47d34a958ca62a5276bc6571dad3c7e3928f1e877f00fc1df4e5d807e39723b4c76900253f6e2b784f69fb3018407c87a50f010e861ee859f07421afa7ebc6bf01e23f3a7eac63304c6098435f8fd388de11c40174fd19a3a37d42ac8dfc9f9f18cc7e74f8b824200dc7c54fcf8c6202547774fcd9aca35f41928cb69f9734747e4cdc30716365a7e3c1910316022c0544fc584a6032c1508e9b051d3f0e35286ad0e193f06367859b0b861c3c11e8fac9f7f1b3c303870c9f7b192c0f5826a9f771c745104f2d8dca16742ff8f2c9f7301342644fb7858a3d2a6eecddd071634da2e0c6cf1cde17027dac6e509961a9c38847179a4616ac67e47158e2a1a8438b4fb3882e02527b3c4f31ecd3ec6097812d0e213ebe35886a91f5b1c343878fab82720d127d4c4f109913e9e033801f04113c8630684530d093a5e38d8e9691af0ccc177480b9e42235a3bec77d10153e6e35384af0e211cc636086470e361cc27b2c6c10c8e1cae38d872a9a9716747cd4b018dc21d32578cb011dae352c3518af10e3600fc54a891112aa23bc32386c11d2e3d026a5cd4b1eca3bee3708efa9a970b9476b806d00de352c1bb83451f4d3b563ff87ef917a1fba6a5c6a304ba0df46a586b11da9352e01f8a951df6255477d8ed700da0b9403783451a953e9e01d803d1f4b354c64882eb1b85352e01e88ef066a07ac6a54fa3807600f47d0ca8715de0bac59b4f9f86ce00ec01e86d11cfd3d9601d803d120e1b447b24f9d8f72050a396c71b0e593e6e2ff86e30bc13e6613a863a9f2f11543454f958bfe1a1a74bce9710153e4e4708f918ef60e327c5c47f1f213dc625686be9eaf07ac7ab4f6b85c61afa7b2c2d906ce0c5a7abc64b0b261b2416583350b623d4e1778897912e22f43ff4f41849639c276bc039007a0af4129828e9d1b225446787ec97530b2c19a832e973f3a3434f4b93843e2c425c3cf8b00c1028e0308f8b01452cce1da8d58962b0af43434b018d4625b4578c6e107061d32572ce87103121ce43988e3110a156a557ced708452a562cd86cf0c0e170238cc36b05251a8e7a086a3162a1c8c48f896d0bd21c8c38c892e90d722f444b47198d82191c2c98719076a2a542d7476b80821daa056c04101591e0e466878300c11f2e42b81b9102e1f2a3cbc44f0f1b3d4c03046a38d461aac7b58b150c1e2c043458f4115e22ccc7b685ff0bd21c6435b866315ca1e34385879700fe04cc557868b057a21aa5a6c0611eae07b2557c6c10c8e164c18a81dd0b622a563958a55912a233c46d486b8e4e3dc23cbcb4d02462e7c06180c914aa29e4040804101561e5c46887c31eca06e23c6cb9f0d461aac7b68ae501861c445d483ef024a15642278853109e214446688d111a621ac3cb878d09d2139c2468aaf07ba0e6c5c38037076a11fc54a8bb30302295453c808101392abe5c9804709322abc096807f0192295453c808101553e26096807e9f0f3ddc2734f6d9ede3d7c38847af91a21eba7b3c4f500fd3d7e09a8f6c966718d45dc48c391b2230c34f4b019e822c547b58f5f0d561a8c7c487110d0217fc30785a316662ea47c3807f1d86044c1a18135025a2a545728aaf0066035c06080431ece086c18c802d16020f041138b8707d611fc3c2c78500c1)) (q (ReplayFast.packedGroup 6 0x458620083c4a2bf21ec46f872ea2bb2b941c6515b85620e328acc24b0695455e3588310a2ab080c32d828c9127224c45b515385ba040418951518d5e1c4a8a7c5cf1c9d418632d9060a29b03a407586f38dfe1bcc35f514b85d607b28a4c12d0e061bdc8a3c111228b03ac07486bea2870f248a0c8410f4144fe23f80d701f944f683386108f97030c3e5844aa2770b6c1a2513985be09841b151378b9e085289ac65b0b8544ce3e381b88fcf173c10a83cf10821f9a898c031017e1dd2897c5b5078144b62eb84b707b944ae1828104a25307a41dd51278dae171a892c8410f6d448e07982eb08fe0c544cd51178f021fdc15b4e498ab239223e9c225008a00d40e39117042a1f7c3e987750be607ba890d1030fa5447e1db88350f29404e202840300fa01ec809511d81a2117a88dc07d00f213da88cc8350f59434664e80d921a139463338e50a22f00d42f785eb1eb53ba63208ee8a22b0f9c3c151139d022234888c641221f1b14395510d8c5a18e4146510b8cba442636a8744a20f08a401a804302323c62882c4b109ed440e3ef8214a20303ec3d3879aa1ff03b435f50fd81ae03ea87dc1d3041143e62b984f6861b08fc0148ec7061a43de2dd8208a1eb03e4005809aa1e71eac0f650f18d9e170a877c82321db1e6c05550eb8fae43a63c7809aa1cf16f41e050e581b203ea871c7a501f5438606b90df81f61e8c3d788bc8f571f6c3d550dd8736436e47185fd0781434e04090d2a1b33dcc3cc50a981f242a408450d7810202aa869c0ab21a61e6286ac0dd028a04243d987bc8b7316e41e050d39ee60272868c083013605143dc878aa16b10542a2851a9d073f4c85a84c7021e3a0a867c23b04113ba6774872aa19b08f410350cb8596432619a82eea18f045c862d0bd01ba1e6c3d981089e3b00fc78e50c38b7a0f12860c4770d7d34566fc8def0aae345285fc0b7016a340a85ec087015542ee06180b9184d31e60198037006a31e285cc7db0f0142de3c0882d0bf542d67e984caa1671ac435e84caa16303c401748e387ea238a857c1c703d942b613e8206a157118c24350a98f4a1ec2853c7fd05e14296165905ea147097483750a184563c6284fc6c31fe142763249074a13709741b25099881a10a284bcf1910da139284ac6cd0e19424e326872ea1230cd41658330a11f197439f502989a640a2846c3a70b8d422e37583db0bbd42260f586c90b61421e361872ca10b1b5439f50838d9a1c42840c6190e5541fe1298290a0fb1b5c35f507b84a618ea83cc1eb05dd41de2328500a0eb0ed42d9507384060c5a838c36705b240ea837c3671b750d6e1ad86bea0db3c0c31d4ff38dae3fca835cfd506c541a636b8e728c43188427f50678dc6179a832c2cb0d8a417a831c2d906c5418610185c2a0bf165436e88c4a0bb098c1b0505b8d8a1cb282cc7a701f1415e3e888d4a0ab1e0c3cd5053820601fa783c4631e0d4146169834c8d3f200c34f504f80e6117a826c2d906253ffe1b58ffea0971e943bf50498406411e32d85c6a08b1b0c7af8ed311b1410e0aa8f1aa08319741ba8744a07f118c241503d85b21afa81dc25d06c51e363c6844ca0731b04395503783ee0a3281ac13500fd409e3719026a0671afc818c39f077940be373874aa05b1b2c462502b9046214a814c5e90e19409e2fe85dea04b074c102502390be237a810c72b203f3ca41a6501d8c921354363846320370ed480cc4830846405e424885c90cb219441250158a421cf22c3c5210b0d404e38686d1068940461db883500c1403e32c86d30e7940361fc83fb0e19170630485c0a0170974153500990f620927f4c6591fd1401e1da8ea2a00b1b3476c84070e21400e22b858ea00309143084fff84ae0d8a795c8cb1e553ff61b383629ff709041a24ff985460a9412d821a9fef08943c145039e7e140a7fac2cd069937766ee8db09cb3192472c4ea39d4623627f9c20306213fc6327872a919721d43bb88ca9fdf0ed426a84630d8e120a7f6c76d0f313fae3d787749fd31b4c7394fe78a421d027f2c62d0e793f8e20688ae9d0b3a142ae4fe18b5e3f162418f9b90be22627afc64d0e553d26769872c9e77193479d8f3f9da61caa79dc4671e6f103427f45378a6e1d2a793c23b04193b66366870e9d4f090c3084ea389063a5642d88769cb714b423685129cb30ed42d74e558dc21d2a471c39b07b923662068e5e814700c405148d38e3a3b62468c23d1d4d233e38d8e8e919b0aec7e248cb8e363a52464c7251ca917062cd85c0918f1c9c72c48c18d5e3e6a45ec0431e9122ee1208f5e916700d479b48b18e3e3cfa457c71d1e4d22a601a8f3a914f1c6c72d48a5825a0d12451c0c91d450d3e38f834e8b5f164c2d740f9806603e22e8c5950ba107be01a81ee83e300d40f841ed806a07b21dcc03707710ede01b83b6877700dc1dd409f8062027a050c0310141026e018809a813b00c404e41098086042207ec03301f902ae02080aa815f01040574215808a085207fc03301fd07ce01a81f281f700cc07d43cb808e0f2a1e6c04707990f2602383c8879f011c1e745d38b2a174a422c8d91089224e46c88928fa3238c3e847cd91c61f323c3c8e30f0d1dc64598770906322cc41847e591661f923ecc8b30fb11e464598790911f22cc452479d91661e7242ac8b310a9) (ReplayFast.packedGroup 6 0x18c4319809511fe3bba5dcc6311771240e0d9818711fe23e60a388f891ff18c4034804d00c6117c21a48fb8092039c47cc1491ddd23d62cd859f078647d431991f10d721aec352826502de02940c0827d062e3d6c90188f51dde481407848f58b36167c1e1806911f223fc48188fb11ea47ac8e05205950e04740248eef01aa03e43d487d9240a2e4c58390af15dd481635286bb062e166c2ce8ea70e0a10148f489b0a40718cc2ce85a124033ae410d4f5b84fa16742d08fa104821c1c10d827d04ca1a9435d83170d5a3d6c8f5807b00fa100c1a28712a3eb18cc8f886ad0d721aec2cd85a10d4a0a44146816f014a06048fa91a9238608247d3871300fa01e477784f723ff043c0784a6d816a29b28fac6bb0d4a0c4c199870723e947e68fc865d06ea1a943a2873f23fe0b9431986bb0b3616742cf816502f605dc1e1829323b60c4c38387091d362dac55c8a8716aa291c5838b6107da03640228225024203e43d48f190166299a8ffc63302f647f614990cf052147ee53d812115b547e61ba8ad0a3cb220c43c51e18b562bba5cdd1e117060fa45cd4b93a3ca2e4c57e4f5ba3b62dac5778a8716aa2c1c5ae91e523c204742d58045038e030c7ad51f7824a047454651f5a3b616742d08b6b16362cdc55c8a8716aa08bc060823d2352047406c83ed05ca03e43d48f19008a086c58351f38f5203ea8f8c03d00720a4a8f7c0bb23db020c04d50cf8b36168486751eb8af240328f4cb5d0ab22d828f3c3b516a94796115822515cd478e01b803515e547861f883ed16f52d360e38b4ca3bf47743bf50f58f061dfc3c787a521e947763d280fea3b700cc01b8a88a3730c148d44ba3808a010452f4b118cce445a581cb03165608845884b03845e08945814b9987f246e256fcb9915b62b7c2a98ad897332e8c5ca855517312e8e2ac855717452a2e5468559151547663da8108a3af1a0480051d581b23e2a8e9cb970cce2ca28e8c0bb0106026c765cecb037146a62cd85a123512cf674387f894872cf459d84211485473e2d58ad4a39b045c08451cb825a472635686b9099a10c426551c795ba2e5c2ac8ba0a38b0ed45c251c38b36168411f82089fc319241da8fe0a383110c1da8b7aa37f2e1423f8ba6a37b2b5423f8ada8a03149c2338500a37720b43c051b98b3a167c25883dca36f20341a551b5974e2e742ac8ae2a3670ff480651b18b3616744fe8a010bd627fa8d7c59b0b3a01a40338610a35b2d241c58b2aa3572b745a1838b16514036065845e9ed31ab435284051ed1057635686a5201905660ae81591ddd46a611e8208a34f1b242d582ee971b2b8c5a5838b165d2aae5c68ba309322aaa205c6490756102c214519f848a0d128cbc59b0b3a01ec03c8610a0c31d543a54ecf8da61d12572c37b1e822b941c84c4d8dae4182003c043000e3082617cecf09c123f631782a291ef075c17148e586324664410c65b1ce5014609784b90221001e626804718a6001c72e8c50800f469c60d919f008e314c47e84b918ae1304630848d189a0114618847f11ca001c47b8051232e168c18c8c2f0b560bac63187011881014602485550aa630b462a812b019e01fc757823318820bac617400788fe31842468007009e014417286d501fa1eb443884e10aa2155462e8c2d0a46059441051a7989a1b4476851a187360f028cfc04718a623f425c8c57098231842468c4d008a30c41ea83fb07ee0fd474d8c6318aa314461785530b56465c23f8c1b18ba3b440bb86d70b1e25128cbc009009e014427083bb106221b247ecc4d008a30c40238c531d82318c47e8c57233e01ec03e81110052037c8cb821aa33f23f462b804718a601146188ec118c6467c8d08110a33f31340238c53005600a406f83dd232f306c0238c530d421b4472e86cf232e3144617847f0b5624a247ec04718a601146188ec118c63134097811101be1b4472e87030d9e306c6288c41063230bc17585ab11f931360228c31008e314c53c8a77189a04bc25c83f9022200ac8a285dd07b931368cf8c2d008a30c40238c5323360114618804718a629e453b8c4d005600a4074821b234a01f41ee4c4d82560114618804718a629e453b8111234a06640eb8c4d043608d411b8c3b070a31028d1c415086d467e0238c5314f229dc8d191a5233e011c6298045233630c28d2c4bf098a1afa8d1c0451862468c0238c5303ae466c10d51a3846a08dc61d838b1881467e0228c31008e314c760919f234304b438a519f82223b040148715233b08dc10d519b8bb617743864ed182523b428ccc1cf0409465e1048319047e17821aec2df04c20d728cac5c7047e39ca8c9c6f10dfa1afa8c8c67b0c75463e02481b09de71af4779518d8c72098413188c8a3170ed48b35189847a08328c3c029041146162ff8684a30707ac34f45118d7a141c2888e5706c9460676985049de33fc47738ef0a2ff0b2c36f87d0a2fb0ac4597517b91ba220c3344ef38a36106c779517987b61bac2634f1b8a223c6a8bbc5e90cd1133e267815f0c720d928bac52d1d9145ce2f586611de145c611780bd01360adc7b987f2a2df187c1a5516d856209aa778c6451de1400e211843d0d0907060e090028d3f432c165869ea2d740c41de839b098d45a64358878a2cf16bc211916590962262737c3c5080239ba8b1c23f0419))) (q (q (ReplayFast.packedGroup 6 0x16dc65b83df21c6362c1868d8907d60fa46c78d8d025e12e491385d788ae13da2dbcc7d0bae362c1868d890b6e30cc08a83eb1b1e005c06a802b07d236341fd926f1d5244a43da879d0f6244b402c802300522c6c58f926b17ca3ac421690bd0c76337c13b80ef01da081483e8206a4d70204935526f87d2363402c8115019630cc5f2808124d61e64055526b80b23dcc3d2809d075e03ea75fc137019e489a2dbc5d71b160c346c483fb18fa045402180330612007401485b724d601cc05887750f061ebc3c7870b0b76340490880cf17ca3634619809f04ca081410382dd1d7d49ae08a804300660c2400b8ea922521ed49358f18a25304dc68081390b77035408391cd091a3b047e645b78bae362c1868d8918fa041c00b80291b1e11fc89485b70b76081493792711d5204ec83f927382f63642938c47f022a010c18480d501621e12937c11500860c2406a8785002e02c47548135245116ee89485bb18fa175c6c5830d1b12045402180330612008c00b82e505ba080c89f83130f523c640588ea9015204d45f280bb1a0144a62eb8d8b061a362463e8115008600cc184802904120b9416e913f0f523c6475d801701623aa401483430411175e63e802b21c6175c6c79261022a0354014839708fe49bc89f82e50412168c1dd9129105549be06a87a322531ebc90545d7805244a410482dd0bad49b600e8017016201fc935c13724533404902c0b5186544a608380290bfa086c3858fcca1c70f841868d888baf1c2c75d430d8056439a184c3091afa08c46ca82291a7a088c6b2821d00522c6c58f85d724de0c322ebc3091afa088c6b2821d0052086c1848d7d045234f41188d95005208742eb85fd0411234609b92108baf0c2416e8eba89cb139487188688613481465b802b0bae362c89482e505ba23441848c7d24d60c5c8738d8924da1c2c6c7430991a244a416e821d00522c6c58f80e5061248a435f8d6524df176410d526d8932017c02d913f08fe1eb443884e491a3175c10e80291b2a23441128d650dc6086a894c5d7043a00a48948d950456089469e8d6504124996813821aa25349ac2eb8d8b240a32dc02f821d005200ac58d8b1f0e16363c24c91290b46409c10d8d65043e34f48738d89072e499463e847f077620ac41b82130799499637a8ec6a253481465b821d005200ac58d8b1f041234f410f8d65043617242ec8ec718fa49941cb805f09320f3441c87a5105244a2935c5d700521a8438088d1843a36541128d650bbe086a2ebc21d0052175c6ca822b1a7a234436786d10411234610e80290bae36541128d6504361b8c1158d3d16362c7c763926d18fa087401485d71b2a08946b2821b0dc608ac69e8b1b163e0b9418380ef11a2337a82ccf79217a30ca468c05b00ae035461990592179175e9028cb700be016c10e8017005200ac58d8b1f0dea0fec380870b0bb63b1c6c78d6518fa087c69e90e71b1211fc93585fd11a2487c172913f0f461eb47bc88710bae1392935cd8f00be016c02b8023003a005c014802b16362c7c1ee848d1fa6139435f886701da30cc7bc926a8bb7176c10d526da49e49722ebc05700562c6c58f848d24be175c35f8c3301de49ae85e8cdea4d315642aa8d8d0862364a894c05f00b644fc23f9128a4cf10041de52659b12498e20083c0a4c3439c6c4525f87f60f7292bd2571b1d497610288210411495e3848d96a40b08749028d7d025a495c1a25205845234f41188d9516362c7c10e80290446359410d85d9228a1b4490252598e06451292bd25901d62c6c58f92571aca087c92e8d3ca4af04b492f8d9524b2037c074821d16362c7c2ec92571d41416682c879aa4bf49640758b1b163e08ac1188d3d1afa49763718306a4b3087401492591b2a089492a525996362c7c92c86d12289496e2ac8ecca4b3037c07486a10dea0c4a92bc0eb0052451418390f6a4ab086c6b2525388fe49461de8d88a49f0e6c926c3f50779492e1ff84f6a49305dc6c85247817e108404e524581060272915c85310a2208c7b9922b24870f8c1e44f75822e3dd40845241848a01fa91fc237068948f6316843aa47702cc21090d2a473020491bc0b3015548d630386530d0d48ce3ac8b00a4631c2c3828fcaa45f127c1e4522d847e3aa2915c00d013948a6111821f1afa0c1469e5115808e4452913c017003a01fa00ac015003601fa183c30705ee1afa912c3e30895488e1ce83c0a4431b9437183dc9d5710142bc8eaaa43f0bdc104521d820a0be418486bea437115c7b350e5823a4392047c08d011e18ea90cc403025e12d427b50e78802439a8ccc2332331485e03a807d0152009c1de478580661e1290ac03302420fbc3c25213872e173c1e5409f8102108404f52118072031c03f4f15880615fc22f45498a923c52885c3712215483e1cf83c2a41b11fc3d180faa417126408452098196023c054520781b20bac07c4f7783723ddc27052058b760c62745c0771d15480e10f81c703e147f6122823d0b85438608a90e0a3f320f478c800307913b360dc8ecd01f53a460688e90a3eb00dc1f58f18a3830ff41de50c796360e2c59b4a4b949615645264f5b89322af605a90c692072afc2ac8abc91ff18cc8fe48f5a3f2197435283750e7e1d4c3af87610c6647c43a2859b0b3e0f0c8fa88f50526433c481816b0202) (ReplayFast.packedGroup 6 0x37c65b811700860c2406a83f708060ff46c58d8f1b12482c8fa87b48007416400186f91b2a00ac08580e301ca16dc0f08d010186038466f80291866437c6c590bd0f36208c7d583caa1bf416401b8d890056493282cc02b0216038c07285b703c2340406180df196e045c0708cdf00860c2482c87749f1f0fe403f46f98056042c07180e50b6e078468080c301be32dc08b804306123e3c37c87749f1f00ac01b80351b12439c69e46f98216038466f81e11a02030c82c45b787be0fc41f18d950b6e362a2dcc0830062030c08b80430eea1dfc91887af0f723dcc0848145028647bc04e84671e82205479b45b796362c7c1f483ef1b12363c2dc912d0d7d0a5637b87031d8d0786924810ba45231f42db8d8f24b600ac085807724a5042e63e80d521be039c66f810b0b6e363c92d847f1b12364437c82951b2a0fcc1848f8f00663c643d480f905ca1dfc7b987750fbe04ac00e8017005200ac03f817b07ea2f946c58083013609941e182051a7a078489b92651ac9496e7c782951b2a16dc6c783f30df231f418480d524b31e14914c0411865042e7c782951b2a16dc6c786f918fa34040858d8d2452496c6c452298ab20354766855900660c2493a83f51b1644548994ecb9d960272906c7c50371042e86f80e7030e31f486f8f8f052a36542db8d8f07e61be418480d5003a005c06592591b1211fc3c280471b160fdc0854f8f8162437c00e80171f1e01fc09592289f1f175c7c78d8b052a36542db8d8f07e61be463e80d500520ff46c48397241a20dc9368fab079949b62db8d8f21be3e3c6c584931b2649a661980b5033634027c7c5b71b1e31f47c7847f249e36227c7c6f918fa035407d80b121be0a546ca85b71b1e0fcc37c801d002e1eb44388f8f1b120fd403f812b1a0249a42744f8fa4521eb443890df10ca364c05885b71b1e1be4095922707ee36342a98f8ea1bf0a546ca85b71b1e0fcc37c8c7d0612035465b804324da362423f878521be125c24c8d9310ca362a936ccb7052a36542db8d8f07e61be463e926f24d949d60159252a4e73c64938c86d09cd49be021830901aa00ac24b84991b26362c1fa886524e149b693682951b2a16dc6c786f924de31f2938d2530f0949be6c583f507e60354015925309c949b663e82951b2a1be42db8d8f196e010c1f98033061200a47d58c3324b2363405c83cf24c3210403052598056470292ac837079d3eae2e485cf24a9219621885d79b1a02e461945b7852a36542eb8d8d07e216dc68080c31f56134c37c8c7d00660c244328cb701ce337c6198041163b415485e4865818600cc18480d5163a2c6402187751e321e143d787a901f21b2c918810908c61b7c25182cb10c948c606185570086481678c87c90371175e63e85b71a023eac6c5802b07f21be414a8d9500660c2406a801d002e30cc02080b50bae01fc09c8d7d077a36241f68f190f520cd407c45d78bae15cc6c845d78bae32dc0658be5010202d4055879b0f663a2c24688bc8baf01cc1fc84b90bad3eae2db8d01240a3eaa908cd9721c71bec37791449f57011c18482951b2a0f9c37c8c7d00663c643d480d501f20b9419a8fab1af916de37c82951b2a31f4184801d002e04dc2db8d8d07e2438c65b80432462362c90883ff1b1249c40198309222a1e3c6c8817b02ca2f9466f8083248d48c68718cb700860a546ca85b71b1a0fc409b86f90612007400b83f92423484403f8be5016244c46198f7921ad3f6e1fc813709623f6a871c137003a005c8718d8b07f212e403f81c509ed438e14a8d950b6e363437c8c7d0056438c6c491b387fe0ef2871c04701ce337c1f88033061249cc5f290db810602fc5c39246a0fb445475fc79b21791be663e81150242047c65b8d8f09c635f22dbc4031d7d138e58d8b1f061b1bdc92c429598fa007418684e3023a048468082951b1d138e1868c7d0056138c2db801d0df1138e186801d09c6363c37cc2952461138e06a8c7d01f61eb4438802b20fa362420086f909d2138c1f2848d21b6362a37cd07d1b121004186926118fa0c2406a802b0aa21be490a8d8d2366181c1e046f98df20c3283ecc7d01aa03ec3d688710f520c34930830923ea3e3c37ccd91036e05ec680430d861a1be46cb430d98fa49bc5f2830d0b7702cc619430d861a035463e9261061200ac3c283df0b760fac92845bb98fa0c3493080d506121e141ef80fb0f461ebc0158d8f24a20f7c0158b1b163e0f841f48d8b1b1a44b475f91451a0232dc38585ba87630f7c2d183b111a30f046c4430d98fa00ac18685b79b1e11fc9338d88861b0c3469e8c7d16362c7c2db914d196d16de20380d50052041c08a870b0e0a35f417580f90f5249b47e68fcb0bb6441c75f8d8b07c6363214ac40711a10a2e145862f05290c3663e85b7196e0c340158b1b163e439c83e8d88861b31f42db8cb724de49848718d0102560c3418480d5003a005c3c280b100fe10146c69271817e49cc5f2526f8242047c6c7870b1af949860149270a1c700ac93085b7196e007400b90e324de3634202810b821601fa938c047008a362c2ed8d64a4df31f492d926f1b1d496e061811d01aa496a871cc7d0b6e32dc18690e2a4b711fc92d526f8b6e44a665b8b1b163e4532871c0b1023a0c2406a8b1b163e30cc020878520fb11fc8a68d8e861b)) (q (ReplayFast.packedGroup 6 0xd427a1c2411e8548ae11d827d058d48a611d8204a44b12ec088522191862014197521187de03143ba520d89260f222f2c6eb0bc941a61029069040d47d60e381eea3d7152c26451bb8dc6177a89bc3c9001a02aa894c68921ff18b421b50fd8802430a879c5bd041143b611881270f05437e32b86889cc700dc417878300120eda225c0b30102155c0558e630895416631c843a8ed71f0c005876a997f0e2c65f45b58b6a0f1281ec6e509a13a4606580a88127090c74840918126024431d4fcd819e117a7d5c7d524193d8616d802e9dcf00b41034ecf87364702758c64d081a108a6c5c12b1ec135963ac874a9a7b1c9c81e4c7d87061d32619c2db05ba3c0a58fc151029e3bba58ecee70cdd234635386af0e21230626486e51182131a432c0b50f3602b22ebc5950cc222aa2ddc6cd0e81138e32c8ece876318bc3a2430d83f2076a184c8dd10d616ca13bc259012903f60a287b90f4503b61f48397245d039608a90fc81c748ac91240af877a493c1ce843280072c6c58f80e3196e000c9088d8e8007038c65b80df18fa000c03e802b0762494c07280ed01c632dc06f8c7d061203540578d8b008e124c6c992690f0902be07680e3196e037c63e830901aa02bc92c40e98f5a21c427440af8bae00ac001807d01ca12342dd8be501c632dc1ee85c901da037c63e80e906120354011802916362c7c2168c3301fa3654057823d04663ac42ee80fb0c761a843d482770626223c10585a30bed02be0718cb701fa039c66f8087000603b406f8c7d01aa34f41868237015d0c36001807d0056039424692210bb903f60718cb701ce337c043800301da037c63e80d5047e091469e80af9afa0bac07e87a31ef202ba072c0ed01c632dc06f8c7d0066000c03e830901aa03946c583b109c6365411c823f048a0c346b28d3d1afa363c02282eb11a203f43d487ad1e3221c443284e11b26154c6cb8d8d1b2219f48f585bb17c9234600184e31b2a0c346c780e3196e037c7d58c7c8df33dcc92244e389c6363c0718cb701be31f4001807d0056494c2718d8f076203b40718cb701be31f406a84e489c717a40728d8b01c632dc06f8c7d000601f40158b1b163e138c25c8d7d07ba48848a285e11cba1b3c36882331b1234f42d582eb13410ec6001807d00560ec487f8d94876300ac0718cb700b203b406f8c7d01ce337c0018075061203540118239047e09146b28d3d1afa0bac1868d8f20b203f43d487910fb242bc9018265076249140548be4861b038c89440e581c632dc07480eb16362c7c18683e507ce0392186c0e3196e037c63e8003061a359411b8d7d046634f417580ed01ce337c03e83090056481c3d187a9106e1f641e48011072e1be40f8430d861a30ca37cc5a311a10c360718cb701ce337c043830d015e00448a1456f8f0643b2186c04701da038c65b80df18fa00cc0738cdf00060c2418683cf0b9e365411f82451a7a35f4175856f1e321ea4903456f81da038c65b80df18fa000c03a830901aa008c0598be5015203e413290f2861b038c65b80e719be021c02380df18fa00cc001807d01aa00ac41c876d072e4942076c0e3196e037c63e8b1b163e048408f8d8f061a35f2071cb1b163e038c08a8119023631f46be82951b1d038e0768d8f01c61bbc6cb40e38df2000c08380e304723f32071c0e3091a000c03e802b1b2a15bc2ee82331a7a2c74071848d01da363c37c8d950ade000c015807d0bba08cc86f8059226e337c69e83dd0b9235f41848b1b163e17dc45087a523763b1c9038c7ca3771be40768d8f020e1a9c35486fb01e249247e5513796362c7c07786fb1b2d44b68dd85f6a1bf00ac001807d1b2a437c87fc3ed24a1437e001802b00fa038c246856f0bba08cc69e803507ba17246ca804306121e0441685f7163b168c2d588d08adf1be4071848d000601f403c80ed1b1e362c24f8d93163a038c24f8d930df21234001807d00f203b46c786fb09ee15bc7e54b1d8e1e15b427b46f981da495a2eec5e107b903be07790fe81db038c246800300fa00ac24c8d8b07ba03b411b8245244217822dbc081163903b66be80e3092e364c24c8d8b0056000c03e848d086236341f78309008621942db8cdf01c231f40198f190f5203b407783dd020e2c6c58f8fcd0466177469e86bf05d644fc72e8d888b6f038c24b8d930932362c00184311b1a0fbc61988650086041c18490bd0f361e0c01a8d3d047a08cc7e640e381c634042db924918f916de2db8d8f0236035482c80fb0f461ebc37c505980063eae03e92748df316dc6c7811b01aa04222dbc5b71afa04640718d0101aa051c66f81090f6a1e7437c4b1d8166027237ccc33010e1be22dbc0e31a02035458d8b1f0b6e361c0ca8c33163a042408a829518f92c7666f80870f6a1e7437ccd9102f648dc5f245b7800608dc1938d6483c309dc31d410b872e490a071c0e319be038463e80ed01de03548e681170f6a00cc021800300fa0c240158b1b163e30cc05a83bd1e3236241f583ed01cb363c3798d9481c72af46194017806e0fa478c400383c2340408580e119be000c6c680e51b1e04cc0718c3301be32dc00e8017157a123490d84f681cb07846808c33016a000c6c6810b01be32dc08b80e119be010c184802b2382362401b83eb1639038e0f08d01186602d40018d8d0216) (q (ReplayFast.packedGroup 6 0x190c4358849112a3964332842282a71d6c4f9897112da4ad497f90f514423d9c517837b02a53d9e129836f20a5054e1b786d112e225b40a9833322a64c0493e415392e225b498182b905763d9c0a98a170e3e0b4c8db41538e4a1b44372846d22ea14b472d84cb02a64a1c26386311ec246928dbc6c70b2625c44b68463236d4c0e9819304a603106c20c8f61005e07dc18850f586de09944b8896d05ca094c87a8a2f20a7313410191550e0e182430582bb20a60c3a87ac40d08ca190c4b5896f0d8e0ed498092d110f221dc435884910b6396484c84230912120c2fa85f3088a048487a52d58eb60aa415892d50ace15e428e8521144227cc4c7864306de094c8aa8a2f0d8e0ed421b862d221a0a440ee809722ca16ca96ac7610eb60ac415492b525fe27cc4c7864306de094c8aa8a2f0d8e0ed496a8a21260a18b4983837b26054c1e158898f06de25c44b6833324fb14bc93e53058e4a25c44b68b44a6070dbc1299155145e1b1c3168e5b142e118c1b7825322aa28bc2c9897112da1c7c16991b78dbe46dc91052d586de4c0496892d510f20a2c424809721314c06232813d037e06340c5809701e6426480b8488a5ff1d844ec52fd81e6121a97dc3871a094be623f8d2ca5ef0dec8285165a2ca426297ac8270a554bce4c7915d25d70de497552f18906209642f8824a523225c2d95285829a14c428a507388da1afa7f9c36f0dae4124626820320e63fcc8fe84010516029c76151b7841e4a14948516f871a45bc40d8619236d22e645c866aa2df0e3440f881b110620348b7866a968b1054297928904b62d121a7c5050c4a0d3a977c84b10014bb61c58d1a902b205496852eb837e14c40a681aca2bb4574935435386a64b42974c6db11891dce3ed8772a50b0b6c94240e181c204121a9c71f10ee21f44628f2f0c460d4a973c3b50c7e1b1c2c98465081a141443c887710d6212442d88c50b5e108c24184890dbe17d41f8844525cb04849394edb881a3b6a942c25525094b2612992c8a5c70ac457252c98b36196c82492c925c14a8640d838c883b4a8420e866ea24f449c93385c2a5c341249338c4ca0e71b5c83952df86fa428a5f8cdcf08422fc25a0c0f303060bc45a087f8a5bb03240544edb9db64b4296dc1f705254b660b38305051546368c68ef306c5426e28a85170d7a18e41b14f9186fe426a440c3350d96190c2c983b51f2210a415a82b3108e220442d88c50b5e122424186df07e64b5e07b92729f230ed42148f9110994b560ee8203145e4b2e36383b525964b4623292d086c30df41b052d38dca132a7efc86b10923f7a968c40d0a09436604d90d924714b3e449866aa59b1f4444852cba2d216ca964c39d0c751fee19a90cb0ff60e32963c39d07850ec61d88362a58b17f4961c6e30bc14b060c880c91f8d4afe0fd802ea54b465495283bca57b0e741de4dbb86fa36ea95dc33505960e3440e87fd20be432c51981dd25731b3c2fe9027256f493c2e247fb8ff6206a95ac14b037e4ace1be929aa25b0fc489652b182660412957c5eb14654ab631f85eb22e6224c84452ab876a27ca941c243058d2d16941851296832d145a087d09e4701dc7914dd39ba6321423f8dcaa553119428252a781a20b1a1d1c3a308ed3c4678886390a2d4a968ca807d080208142e152a382960d82950c64504dd4a7e1bc814b253b06fc94dc539035946562e3919504093c1612e8f04a533195c34551578d42455a81bc255206d4a5e1bd89c29b7709746dd52958c3e39c2949c6470d8216c277ac6bd05ba3bd428d52918a621474944528f871e0cb40d9928d820e06a2945c38f065a0cbc36f8f74a5134a1c74485150a2e11d420d802ea50f11cc20c8512a50b07dc0ed52838d7218ea940c14b24ff0b647ff527da4fa1af4289527d8a2e144c3538473062207dc744527b8cae095c14651798dd645e2580c75b160149e60f5824b22d949de12992758cae18ea8bcc3db22f2179c21d847104323c0a821c51d2085140e2068502a4df14c4936c14d0a353e1638a85810d19116e22d8f84a4d70b348ac4e838a963a0a835c72720d5430e20190c2a4d3047493540e3817e038a272c12109c94876098921ca3f3011c8fc4ecd823a3b323f3c3e70fcd45262ce91489fab1c9c7ea43a1809a0e82469c40d11a543b61f990eca07f1b0c81f4f7581ba3dd22dcc0dd0b71499608b81b89e37141c78d4ea388ca3a8a803c6c7200d48de32a9236a41b0f949064d8b8092362a903c11f240d496e05c90bca4b302e4055521387da484a905c11b2415027e05c809ea4af045c8e85253823a03ea869c0b321a544fe08d913ea29708a48a541c18a72070286ec40121b91f362cb87cc839b16640e647898b321e223c3c5990f0d0e662cb83988f9f165c3e7522b819248aa912c12f244943ce11f90f28b6b10142da512f880a44ba87bc23f21ed487e11e921ea43315ac90c45db8472176a857c21f215d23fe31488fea25704c489550ad847642b285fc0b9217d42ee06290ba917b045445e48a38482228a003c041000d46861fa91a0a4a30ffc1df46e78dce1d42824c6d720911a8e31586a29d7b00f475e4f6185ba3d82926c7551d25492615e907e9f83181c7e0523786ea1d543a1523186ea1d0a6b2c6e11ac942160de81bb00fd0dc61b89084a45f493c2ef4815902a) (ReplayFast.packedGroup 6 0x2312908c6c3134a0b4c7b5c4631ed546de3b4878a8397072c75bc5311d6d072e8db875b0396273a780c4951189072e0a986c30c821cac46a8f0b236e072c1bc875b037e4a1c78051b7a53e072a8b7cd1f1afd45462d583b8a0df13d42758110a0771b3c8ca4ffd86f23ce27d5c6a722a13c4e16c8ffc927f0fc43c141cb8a721d6c0e5893f139e3ade28e8b47829a105428b493f968e24fc0e581530d861d6c75b851d1f553ade4c2888d25be40ea5a3cb47127e072c3ad89e4927f072c49f81530d861d6c320872b11c21dec78992df071a3adc81dc335134d3c4e15889851d6f0df4789493f8396054c36186410e5623843bd88db0ffa2374424886b0eb60dac5a3893f134e0cd4865838d03ba0aa4145910d1d6e025c50d8e59076a199c215493f927e250c1b582570da20b648378f6724fe286c72c85eb20ea17a450e81dd0dc617841888e7f05364b62780d2d1137d1e4e1f5927284a30cd444641cb8eb6072c4df82510396054c36186410e5623843bd875b071a0cd43c98367132d3b164c485eb131509460e581530d861904395875b05520ac44df88d511b61b0c38d825112fe11943fe825706d6432c16581dd20be443414689ef0cb627b42c987d10dbe3c044f1425184a21e4e0a5903b05b2265a0e5c1530d86190439588db10b611943fd88e10ef6235478588dd110621243ad855125a2072c1c68391175a048c0dc87c30f8e1ee441d8ec50f2619bc75886730cc20ed41d782310bed1e4e22083390f05072e36186410e56235446d846511ba2124435871b05620acc15a81cb1cb21e4c3fe916f13a6432c165905f03ba4ae44ea479385523b7a128c36b06ce25d20e5c40d1e164b4423286410d861c6c3338eb1084e0ed41d7808323da1e3c3c9883b0bee175c12881cb20bd45be4888915132225e47b389d2973f0ed45cf515b8d521ac4389509b8b12062c26992fc9f572d1c0aa909b12fe0d9c4468335132d3e6e96f89a69ef73ca47f84f6b8dbe233a7a3c33505e11f9694581b9042a1f943e44f35809601342f34ecb8c720a3a72dcfab03dd374e3dd8142968f0dac5a34d99881a109a68fd2fb1b3122367f8888d22b52eb622280bb0cde18742134b478a3a055484d4b4581562d067bd81b891031f0c0dc484f810602ec7654827870a0e2c68f480181b203e23fdc033006e122220ec52b104e213a0a9c7650eb6054c20e45c38b2a4ba220ec7611469054e3b081530eb626e420e875b13e61474510840d08ca15e42b392b525fe0b34365864312d625bc38f855106f60cd42e187fb25760e348b7822b145e207c40e85f30b260ed4424885b118a108c24184890dbe111496b45c388ca1b2c4f9871f05520ac44c78253100228bc32d85c30bfa28cc2ca86dd0d3e07747a3828c8b871b3c2e18e7303ba493c8138a330b2a1b7434f48018562263c12982a906f6103423282cd0d96190c4b5896f0e3e0ed421b88810c5a025c14781dd2522432a294c4150a5e145a20ec75b083a28844dc92b525fe0cd4294898f05624bca294c75b13720cd495a92ff06f6107451089f3059a1b2c321871f04ca14a43fd838d22de207c40e881b11061ff440682f11fea39c407b813d0c3e188c8ba866f142e111423186df0fa64882294c75b083a2884392897112da14a4517865b168914a63ad8a2113e6168c29492c7241e49ba20ed2b50eb64bfc4f989b9100228bc5a0898f056210725a0c75b256a4bfc4f989b9100228bc20684650cb61b3c4dc82cd0d9627cc38f837b066a4aec72d8b47074e39cc38287070bfa374c6de8a330dba2d025a3c9b9066a1b3c2cd8bad0dda1c1c3048b471b960ef48188edb805600b47b54bad8d9e38a42e18bad249e077434f90270dba28ca72dc6430bd2199c73985c3074e077421192ef2195388e21e842290030ed42068465059a1b2c4b5896f0e3e15441bd92e7066a220409e8097037e062407982f10912217c4004e1f84be096c01745298eb6288436385930c864ad497f85310a52189430e8e5a8a530ed43ad8a21256a4bfc2988e271db6388c36382b30c8625ac4b785511c3e396471488990e0e212c6e584230676484441385289c3f0dec16986430bd2199c2f584231c3e28cc4238843109a161437188071d0e1dec69185e125ee0e2c107813d251d3b6e2bf87051c3e199c7144e5b85a61c7c7388811101e22542048e5b0a26285c23088b98dbe23120a9d2b50eb64bfc96a81530ace15d42be85790a3a148451089f31172263c79a91b7131d22e63ad897112da4ad497f836f1ece0dec45c4ddf9f3616ca45cc9f3145e0ed4363864308ca1c7c1698edb0c3e49f445c8a330dc64b3c2f485e10bbe0a6c9278ddea59f1b1c32192cf1cb122e62f5905f117149f66c492c7086d3b6e363859308ca25c44b690531db61fa433086df146645e450b4edb8c86103423285930d8e0ed48298edb1156217409e8843173f122484c80f3012e061a0a9c76102a5197e38f82d31e821b7c5cf4153a5aa1d6c4f9815324fa4ad497f898f0cbe3cd6517841d8496190c79a8f410c3a20443f788830839197e392897112da168c32f8b44a50f04f494d527d8eb6288420692b525fe263c321927d145e3cd6125871f1e8220443f7826b03ba4ae451985951e6949f63ad92b525fe46de125871f20a643d64088f40a0a70ed43638593081a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b543a0533b8e3e092c3228894a0f71c8483d533988aa14e42c65337809206a299ad2dd082e10da1b8c65d06e14cce1f98782a24318e41504fe5838e44840f8460187b6134228bc421109d145628a85170d4e3f9213fc27304fe18ea1eac6010dd60f542ef53319da206a2978c593076a4bc2997c59905aa1f4284dc12902211b5e36b909aa64f0074993532d8cae1a1a74bce9706954cae3fe82eea6531904395532780ca0412992c2411d85415e2c990571ec90e961eb83a4a14f429c46d4a0588ca118c502532380ea3fe2310c8db11aa23147858620a6430a9411c8ff8a63f053497e531d829a39aa951c25322a93bce125909f1e520d2a267c25d06da4a8a0afc15f0a823bcc267531b9d1a3ef298cc2cd05e54c5e0f59089112e0bca59ec2cd049607ac1a88b3d05e544261b9910892f71914321897aa62b10dc31c82a2a6273a1c44853118daa0dcc39f530f88a601fa986c54503594c2e32b828ea6130b3482b910ea60f1a942cd8ebd062148de28f9236a60b02dc85e5303816a06e297fc51f22151ba637486bea5fb10542a285169d93150476452fb8eaa403a84dd0e921354bce1fe84328a27144c0b8851aa45f3a1c9355061a45e39ca801c649076a103432a90610a4a236443c886b1092400c72c52efa2c20f141fe8684a00717a480152eb9946391c23f8e2aa517191477246238e3e20343114f1f9e3e4a2c28c52e985920d2a973cdfd1bd211fc64852d787f6132296acd351bb20e2c6d74e1f8996132435a86b908e211bc0268e1ea57f055472b52bb8e920d92311c62311854a7e2318e8ea51711cc23a8e1f9c3e18ea93fc3fd078949f60d3874903513fae7f58108a4df153c3a84e859d0a41da83dc65d11ea41ea908c3ff078945e6441888aa2eb1b4c32c85c68dcf153c373512790ba120a1a9c46506a543a601f803d0b8d34f62cd8d3ca1374afc8934d3d9a7a0b64237906b224e05440fd8fd2a0871ba42a6900787061d427fac465200d00663b280189ed70ed45084ce5826204123f2c15520e11dce396852d90062382294c38b19c9054e060822f240900663b992eb00321d6c0a987730fca275c29689b70d861cb446a8e871fea04f428e85288a5b054c00c875b0fca14b43b94e8f8e360dec16986df1d1d14b64eb86c30e5a235474386d10e4a259c4b492f706f604f477a8a150dca14b4236851b03963d9e31886be9deb0b4c3618f6a8fcb1dcc3ad80190fca054a72dc3f324e51f964b389690d861c6c82181550a3a0dac1b39175131a26dc50a8ff108c63bd446d477380321d6c4f881530eb6006450f85510ee626dc72d89d706f61f9272dc15300321d6c3b989b7143e1b0c326872b11aa3c2c968813d11b6119438d8e5b06f239944c68ef58ffa0b2c865905f03ba07ac51892b91459396e0a980190eb61dcc4db8a1f0aa21f96361864d0e56235478592d111c21dec46d87fd11ba212420684650e363a0416583352196417c1c682f103ba28c406080f7257206e451687c5076a07ac7b991ef08511dce00c875b02a6287c361864d0e56235478592d1027a236429281bf0ee60de40d6477380321d6c0a986c3143e193439588d51e164b4409e907113ae3a1c31188d90a4a236c232896712d21c6c169905f118a28c436f8a1509d645e21d7c6e50da20b647ea8f1286930ebc93e41cb85b63bd200cceb703960dec0a986c30c82072c39588d51d0e49fc0e581530d86190439588d51d0e00643ad8e71049a1dcc97b834913ca119472d815303961b0c46786410e56235474392f70aa21b7436186410e5623843bd88db100e1ff419a8e81071a0bc415982b501ee1f9272dc75b132d22a607981888ee7072c0a9875b0d86190439588d51d0e006473889e50eb6054c0e5824b0da20b9436186410e56235478588db10b61c6c23285050ff60d2409f88cf0db2417c36f891f124625fc3b98f6713d91dce0e58349049e0934125861f02a61b0c320872b11c21dec46d880711ba220c435875b0aa224844f789e309d6396c38985e90b5e4a4c33583ad0ee622a272dc3330e0e0e342f082b5041e4a2a00cc1bf02a61b0c32081cb0e56235474392f7027a00641bc929a80331d6c0e5815300321b0c320872b11aa3a1c7a0927f11c21dec46d87fd11ba2124435855105a639c4126909b21d20cd48658e81071a0bc415982b501ee396a874c2d30d86190439588db0e36269c483890b24221194275853520be45e44da509b9cb20ed48748423066a199c1c640198eb6072c0a982e500321b0c320872b11aa3a1c93f88dd109221ac46d871b05a639c47a090e9130a49bc4c4846520be262c45cc5fd211500660e581530d86190439588d51d0e188c0a9875b0032099417281cb0d86190439588d51d0e49fc46e884910d6236c1698e71213643a445c4019a5c200640108f6691731b0c38d8a1b1422119445c50e9849e41d472c83b50bea22cc21484230fae1114874509b82a61b0c3ad864103961cac46e884911b6216c46a8e8725ee04f493f909b0af2159c129836f0da206fc3728439086e06a402683d7097e18b431a8631082e47c4948cf610d7d4a3e09291d0a1370dbc0df818d012e10a421383a7076a10f48248a1b0a72119484d527f8c4a39c293ec4410845170e23185c28c47188c34d834aa4df1b0c38d898305a639c423186df0c46) (ReplayFast.packedGroup 6 0x510e18a816902025042a20c6bb0d4a0ddc0ba8314a87f2ca457d8269149d2ba6114822d15d150f635686a50e2619f4388543b9eca237c3bc8560a8732ba42d58b22a86f16742cf84b907b950d657385ab1611472e2cd895912aa034412086ad0d761acc2ce86a507ee3d3c7a191cb07413e4e7c98f64a8672c7c1b15431830646aa8e7d1cf158d50be8f48ad0a85b1b6c80452afa55e28ba528cafd04d22942916c59b0b3a50b289ec23f245a101c89e542d936617ac4da5345a68a16ba80ac6290d4a4052a15c2cd05dd50a616687d0a55b166c2ce89ef13da4ab44cb5427950211fc59154258886434aa11caff165e09a452954218d5a1ae435d86b30d4a06640ca8fd6a83f18c421a541d8b361674a0dc07700ea1842a0cc443130d505e3308ef0a82b00645014ec58b36167476251ada35a2b82a09c527143550460bf8fcea81f199c597456d8d5a18c435d86b30b3a1a943878713281e1d9c279857f0ada0e84219540f8d5a1a94387871309d61d9aa06c0df1f9d431e8638ad0a817166c2d0827b281308ec10351d3a3a62ebaa03c1eb13194d6e12582cd07160e1c9ad8fbca80b1ab4352870ea807006450051e7a3ce27c276ac2cd0d92092c0f58fbd1daa0bbaa00cafb0b562dfa1e1c59b0b3e0f0a9b5cad514922aec05d811d26d54ffe8a980a51ddd4ff638884071d4d4fee2038610a7f31d9c590c01923612b4e59c8b2107162b4a9fbc59b0b3a01d422c8610a7eb00643b3509589d642529f9c62f0d0d4fc669a8e3f0aae39329f7cd351c8e156471f53eba7d636ba9f6c99d13fe260450092ad13f94fae70983891a694fa632d85fd21e1429e853872aa7c30c0c1a24d658c1a183c03f490d922a359448693e1009a10e42bf8e549acb4f8448a8d650aa24f9e031804d00d2117c21c503d809a0124236903ca7cb01349c853e380d2019427b53e18a720194034854b09ed10be316842f0d094f7e1fc840308654f7621b93cd08754f6e2ff91baa7b33f8c4e7522d807a48b29ebc049009a13427f6cfed01554f560a68eec968b02045a253d3871237929e8c42d0c753e3e0268f8ea79f19743a252f18d8e4bc2646cde7191a11fc6fb522185961b2c19a9220899f0df426748a9812e22a29e6c3f707b94ef616686c51d2d1a4e349872aa5231b44392863108364a427b3c7251ece146a972c47308ea18b49de502d88ca40b277bc59d0dd60f6c30086bf0bce451447b4eab882e10ea34dc0bf25c91a662c986471dee3d92347c6990d1e1a5434d88ce8857032c75544258856185c21253cb8c9a36629e4c8dd10d6422281cc64920714f1e32a9310a78b08fc103426185be09841b253c38ffa432a9e0c08b005d41ce3929072a77f1b4401e803b06293c4e0a58f129cff1b448a98101219a39fa9dec41b0dad3fce32d8ff2a77701145a6539b81b24e6a924c65724914ee61c58560a76f4edc72c503f876a3bf4811903ea76f295477e53b584e202f413550ab89aa42aa133c62504cd4ece2a390068ebb3d9446d885b11ba212423283b5208a3ac42a984828a6f1d7429b53ad88c64eb29d8c465076a12229d7c53908714eb626a8482a2cb0ed48b2909ca57f18fc1da840d11b2110c5574e75a57e120a405c80b1ce94eae333862508454ea6169905ea6af17ac9ab52bf837e4afa29dc53b200d2e7e2328b9ea50b1a9c94253a7882a146a9d2d28727414e8e3208732a7434b447698efca73f19d431d539d87ae13429cdc1b701f21e8c3d487b91e3200140a24f9d9f3a1e8a133c26708514e6646c916921394e5e219939587f20f72799c6530c0e48d47df85c10d0a3ccc3874f598cae3d629c9c0cd058d49062029240a6c71d849b15391882a10ea9c7c54f0e971b843a9874aa71b153c72a49d5a70e27529c5c14d21694e262a78d64a70f153c1c1875091870b2c36588c2a70b152c0df84550eca13ac2c75383826e01fc1fc840308714e060ee8ee0a6ff0f4421c47518dc21d425a6c21f16994df6366873ca6f70dac1b053799a4a34bc23f8c769b930e246e45377896e10e29bac0c9058d4d4672c83b522c94afe269847f26a1402638e8fe308ce40220aac1550a3e4afa9b9c7710f7e050a1b0c25d02960d829b8c8db0e554cae73481eb2656236a9b7d29314aa3d929b6c3eb07de3ac29b5cb8723dd4da606b87849ef73dec7a0515584a60af41b79154a6cf099488b536588ce3a3a9accee123321782840c80d0eee42047384fe5843e3f92983c6bb260d3c3e3938f0ea0eb1b1c83a515187da454278bc7251e2d4a1628e9284a13b1b1c84e4e598d8e396290fc545234542263259088918f074c90f41558a3e0db40aa83630d524d6446351238666448a7a9c64b211207ac7a95231823a1e12313d05f0c4d1456290814d0a621452462c65d2461185623286210e56185430b88c510ee397a5d6c0c117594d861b99360a6c7148480753618a421b5280bd01708514d7e232846314114d7632c90e8a6b71df41a553598c5a1d129abc6610cd14d5604390d4a6a70e9c2f48fe8a6a3108c21e858ea1530454854534f829a06a2854c0d721514d3629d8e54a03f407c39646018dd618029a5c2bd05411d0e2908742a693147c7365347841e0a829a2ca550e554d0e0ce82a6962b195c58a53418d323cda99fc4430c8619ba99ec64312f91d06086813a8dab)) (q (ReplayFast.packedGroup 6 0x2ee45c991e308f216b4074866313fa00645118a3914fa137c51d8a8d090211ec5d0873b145e421c2fd88db1142417c3ea82cb0bf1137e23f84df151e42dc0db817d14f529f651c8a8916fa04845bf90b7036e05f456a4a3987da0fcc5be45f98bf229f49018b0f08fe29fa2fccaf324062c222f6c47d0b5a2944a1a847915222b0c2f68a390b9e0f9c07486630bf12b0e09893e08bf31674528943517722e4c4ff87090bf22e9444f8af30fbe071c10a4a9186822b0c2d68a51286a2a4451c85cf0b3a2ee431480e904821a1c4ff86c707ce01145c991e308f20ccc4da875f0e120b2c5198ba515125004995818502e205f49b54ac38b5a11e40c19400952318a45dc80e904821a24343807d0b5a2944a1a84790b3a167c38485ed07ba0c0c76891c894a316742d0919c8bdb03a423c847d0e12476c2d686630b3a011411285ed13fe2e9400c8a8916fa28941f98121280217e443f817d00c206dc8e745ed81d211f43b2847d0d722ee407484790e1216b456185ed044a0ccc318862914a213e4289940102e205f48e78a9100f601f41fb83450d120b941b382a915ea2744514837b1f252bd68fb91db12064e6c5454a918b3a167c29e83dc94a3148ca004a3996f216ac57a447d88f22ee431480e90d0e502c34280d104821ab4809859b1f8604e47d88f4e88f32ee435686a514a21c342d68a9123722bf4074875f14a216b4331859b0b3a2d541f68a3915de2d8411585ab08f211f45158a2f0bf61cb436e88a111b623543ea905f265e0b2c0f84a9194a216b4548944515f92e962d58a7d95f211fc53e4afd8b3627f48f08b54952303a42cd85a1047a081c15e8629177203a434485a10b3608f410386330522032c8d48343007a2a445289444952324cc9874a518e1204e42d680e917721ab4314859d0b42167c35286850d0e1cfc809824101a2086c913801515e200bc7c789651626173c5c845ad97722edc3848bb917061aec2cd8ba523623b14528806900e201ec1a291e727c20c045488afd08fe27f450185ad06de26047bd89c323972c7c78251b1846e09047c0c63305412946074859d0b42086c5288633269529465dc8a5102624f845b54a51977216842cd820715fa2e945c180e9152211fc4fe8933125e26040f5899d068601fc1608a509d8b2ee45db8ac38ebe03a207fc6ad0d4a3eb2074c5a10b362b0c11e820711ea46a4172830517723b145c18a91176e1d9c3848551174a0fac090847f01d203fa762c5a10b362b0c11e820711ea46a418093f916dd2b0e31486a51f02472c56192ad23622c84384876711ea1d1476282b1288a2d542cd817715de2c6c56885ab277647a451152ad9586479e5dc8b6a95873e045dc91e70e7605c40c187670e1215445908b83174a2b0c8ea8a90a3cf3e045dc91e70ece2c845d751e797722ebc7c083730e12166c47a859d27da472c76282b123ce4ab4a258b292777090495351e7914605fca1351bda37a29ea8e5cf811772166c8e5876711ea479c57e944d280d479e2cd8a2d28023e048e587672362166c516873b23cd472ea018f809f632edc5c285ab15fd3e067c0859d0b42090410d8bb90c62166c5db8b8515fe2c4c2d58fc31456173c5c891cb173210da570d1cf15c13e065dc86ad0c66166c314859d176e2e1457f8b2f0b562554516866705623f0c5ce89890272404c4668f809773166c2ce82450e161c1c7d88bb9235e465c800941d1e3a10141a293bb28a20c14a2b86bb0d4a060474e8590a8af18cc3148293058e2e745c28a53284610844bf54518d4a1c1c31493bb0e7e09145dc91970b3646bca0e8f1d0e1617a435d8ea103ba46fc4fe936f140551165b08b5508fe2a1a9ddc2451772465c1a2859b0b3a400420291af283a3c74383870b06064eec4519444a7772ee48d7941d048a465c78e834506060c0417287070b361674800840507be1c2c2d0821b15fe51445ce8b2f23b603145d38b131526048415893baa84f509c5935451977246bca0e8245232e3c743858707237e2802a24ca9323aa2b12559d1d51565501e5169407136d50ce31986bb28652ee6a2491d717725142a2ac37b12215146a2a859b0b42512415e859d048a086c38394510e16167c93191bf0bd224bc4c089fd1aca3d5c1a1899ca8ab5124306824505823b0aa24c2450c6616742d0917d84360a827d8c7070b3a1684122821b0bd21ab4319859b0c521a94a24894b129e288c8be94511aca0d0c7d891c313623d5c4c382bd21620a32a28c63305820a828bed449283a0914513870728a2261c163917ca8a30914a24859d144a289c330859b1446168410d85e90c6623d4514945128a70aa415054518d823ba28ebc59b0b3a475aa24c59d0b42091410d9449289d475e20291d6a89f18cc15354498b3a1684122821b0c665124a2786810541513e383870b0c6246d40ce8436a8931c1c385859d0b42091410d86ad0c6218cc2cd9001202646d49a184369edb1c1c12286ad0b36167435290011eda5122989d089262649aaa26c37316d5512e5278b9708422dfa595c59b0b425022528c6290d122cac2cd85a100ea032c1038a50a89318a434487070d15511e5238b5508422d72a22cb9d14a62e14a2291bfa37e2a4a76bced711dd511621089e0956b2acc55a838b156142c635c86330d7618a42d0859f051e05fc052816d2161) (q (ReplayFast.packedGroup 6 0xf948e483c08fc32b845bd436386c6292457e8a6886c71e641b18b7515e22c8c43f83df00e22bd4120812d068a012458480450fc203cc01986bb0b3616848568af31d42071c10f88a3042a35945c185cf16f20fe41fb8b7d16f60484561877e95fb1e6491c487f95ea0904096804900fe066401c8ad514d2292443f90d695eb0324534923914912bc6319945295c30fbc5cd870b16f92b4e333870717052b0e35d859b0b421a9406180bf15aa29248568e9c922b089448a8b82953b12342ce859f092e127c5be939516f1255e02282250efd24563838b8480772a744ab803b0446011431886330b361684192831f15462dd402480df1dde24540cf809515aa29a455d90ad024621fc85e91e320a92a765c28a9d064a2a8a4abc91515aa0ccc530832515462a2457982eb038e1a9408f91db044601143568957170a2a743ba8b4d0fbe099410a82af1706173c5bc8ac307f21c4a561c59d0b3e0f74a1b848d09822df45c0855524e52a762cd859d07be2a342d68b82951b0f7c51c83e714fb50dc5bc4a618d761a94a058313219d28ee06b8fd892af21fc56a8a6901661f7248ac325063e2a8c0cc8b7490ff02d453447dd949217b60bc8b548b5b090c33f86108adb047407c44df9656099404d43c187422de21dfc0b501822982074c0e906f218cc1df852d05450efe074836386f2513a157c67f09bd07ce3308ee881d30d8c1df83c103e60abc2b682bd281603a435d86a506ee0c540b4817f02024efc2cd85ed1f9d0f0615781f3077e15b43148af1078115b607486ad0b36167435293fd0e1d14b62ce85a1046a086a1e0c3c1009615b2157c3630a5a03a435d83670b5a0cd448582ae8b5b14b4074837d167115b6319837d054d14b62d6801903e60aa41df859b0ada2674501852d13f915b61b181f3077e1f742b6836f09bd1f763b285ad86c607cc1df80e90d76166c3b38f51057a17b49df85ac8bdb25644b8891511e61b047bd45ada81616b2296c3351f2507ce1df836301d218cc35d8f830a5a2d240f98a8d0bda0a84074859d1d3616a48d69441033242c22b6c0e90ad917b629686331f061aec07482af96920f020f9c0e90a5a17b41df83630d5a166c31486a50bd22bd40f9871309a629f43b38689087a0abc1b389b3287626c21e0c6bb23950abe0f9837d15a507ce1b183bf0a5a03a41e08ac316a20abc0f986331f060cec59c8a9d02ea2b32157c5e901d21ab43528b2123c507ce07483c116a22b0c2f48af50d5a166c35281f315fa2c5c118871324a250e459183ed27f2255c3318765216e06dc51141f38bd203a435686a50e2649440ba85e90b3633e45708acb158e2b544ab83ed0fba07cc15882af216d1f763ee87d510fe1dfc15a85fa878317a407486ad0c66166c314859d0d4a26cc1bb922d136e1c4c344840314760f025a4d3bf120d2bf61c580c1045e06cc0748afd16922cec1f68b5112120ddc916936696a303a435d86a515860c525a4c6ad0bd21a94590d2510e252bf60749430953b03a408b811d153a2a0c06f819f00765042569c1b301d22b4a561c6330b3a28ea2f6c6330b3a17b451dce9b054117b61b183bf0a5a26e44b686331f0616b607486bb0d4a510a296c3bf06c603a42cd85a105ca14b42f68a2f13b20dac10585ad131d17b651d86ad158603a4352852d0e260b2c19a8b390bda3d9446d87fd234e494459d45ed8b3617b257ac0e928092b0e2f48a3a95234f247b24a8d8c660a7c2d48b768a5b14b451d43c18c66166c314859f051e06141e094008a5b03a419a8b4b01d20cd458b85e9077e2a3435686a50ece1c4c331833505ca0d1c1df836306ee099416580e90b36494459d8a910d9614b49558a2e8a5b0fb411783350596420440d838f01820adc3fa883b0a5a17ea548ca0313fa14b67b2852d234d2a360748a3b037e2e3453ec765164128ee19a863301d22d242d482a09143092c74b43bf86c60dcc1b183bf01d22d2c074873b16851dce3af86868bdb0df44e944dfa83a4a0a1dfc3630b3a0efc26f83351369137e31486a50e7a23d42cd833506da137a1dfc3630e7603a4356859b066a26cc80283bf132e47144ce45a98b3a168411c821a86c717b45a885a906c61dcc35286290e7e23d407486330d76166c26f8311260e2cac15044df932225d44d98f410ebe20444db888322e50d8e0748b3709be0d8c19a88a08b5303a459b84df0b5228ec7d19432947703a41b18b3709be2286483943286c71aec3198363166e137c9df8b1e8b531dcc2d48aa101d22cdc26f859b033e066455c90c715a2299c043829b016a2c1c055879b0fae22844d989b91322433c3608aef1ef642ba450c6bb0b36168435293bf06220c4c856940c8b531dcc0748b370c661aec2cd86290b3a16843528325160e086c74d82391d720c445778b6b12ea26cc4dc89910b523dea3b9c0e9066a2cda26fc0490096137a2fcc6bb277e1a949ff45ed8b3a25844b280e90d76166c2d086a5166e2d4419a89b506220c4c74d8b07064a2a8406f819f0332431c8568fce8b5b0cd40f58aea89bf2a841928b0688fb01ec03e834488f3068c15340e9878603a2184c3091ec903a623c80e9060246a2074c47901d22ee4199859b0c5217b423e80f306062b0c4d9824105961a1c3af8a2f0d8a1dcc178447d88fa1c2423e859b0bda1674515895714a2) (ReplayFast.packedGroup 6 0x298e369935c94bf0dd452d4a5d8ec2425252dc2530cba47c252cc15705c23c1252bd14b0f571eac9034a3d8c92462a4fcc03b074e46fa4a9c953077e27e451e818515a128f61df8adc93f3254c0bd817916c9254e4a980b313f2299c0be8a7093f3254c05983bf14b5254e52783bf147e05f452343bf817602d451e83bf14d914b602c8057105a17da1dfc0b513f20efc2d0859b215a297401c8631087614b490c80390b420efc2cd90ad016a29744fc852d009229ac01d8aa314ea16ac02c80b10d761a94537895314b2297c11a8a5100fe298c094912314ad296601d83970b56484c41c87d51052480c1dd82e508fe3b4452b4953877e02d422989531146299a4a9c3bf15462aaa296c0b514d600ec1df8aa314ea16ac0d986ad0d72166c2ce8a590a5a01a42018a6f099a126450685cf14be0a6c47c81a68a5b02d452c803b077e2a8c53a85ab0b3616744a98a6f2392126450685cf0a5a297a4a9c0b514b200ec2d583bf0162166c2ce852d14be173c4a98f43064a298a4fcc3bf016a1ab435c831307ee10c453889f9099615cc806868314ed27e605a83bf00762a8c53a85a10b3642b452e85ab07ee10c45388a73286e29bc2aa8a6f007627e423f818114ad27e62cd89f90af23f0a551c40515452cae1cb83c896470f8c78c4b2187ce3c62588c59b0b422c0c8568b928df31be43bf4b0994a22b5257ac0d90f0918462cd859d0c212bce1228f1c8c2350f43084af18d924c5a570c38b167d2a9e0928117154d2b56023804516152b4e0918b3e95872d0485e4a6d818629b22d6c59b0b3a16b255dc2451d852aae35686a50e252a9608a93689547166c2ce86811d4d0f0e231848880770f0c01d4a9d976e503c5ce4a8d8d82191c9a24a8995562a24249849715492a265c4849f154d29f602480e70add29a61fc9436949304243db887109cd245605d8f748fbb1ab435c8049009a13322d4c40309ed0f06341911c807700ec5bf43138b3a167c9e6403b80762a240c18b5481ff3dcc8f6403b807603fc59d80f3045a08a45918a6115e500ee01d80ff1676047c1898aa301ae16a452487dd01f22a741e047dd81fe2cec2cd85a105ca0bac5798b55050a082a2d4c3131546035c021803b16f603fc59d811f01e600cc2cd85a1017e0f0407c82e505d62bcc53091c304162c8c5c18b9b14f90f0602180ff1676047c01987a91e322e6c19285a916110c4e07f8b3b0fba1ea41898af3240e0f0455d456f8b42167c01c93c0862700ec5bd89150ade03fc59d811f14d21f743d480f30d761a9454682e5062603e406c8af115752a3607f80f314c22c8c0208b3b023e00cc2cd85a12386082c5c18a7d84ca2c423eec03b153a00cc01d8b7b0ade03fc59d811f1e320104534456f87be0fbc1f18a7d16f900ee07f8b3b023e03cc35d86a50fba2aec06c803b05ca0c5407c8a610f462c8c7bc930514d100ee534803b15aa1f7455d80d901fe2cec08f856f01f228e63d18f790bdb02d485e403b81fe2cec2f6803b0a5a2c222f6ca3915e61f7455d80d901fe2cec08f856f01f21ea43c88b230bda292413487e094731f7455d80d901fe2cec08f856f01f21ea43c880f30b361684530820b164609943f08a49050a2d523f0c083017a026a2b7c7dd157603fc59d856f023e03cc01986ad0d721aec359859b0b421a941758af316aa00f453091c31f4e082c18c828516462e0c1328b09149202f402291ed0f1e1e0c5468fd68fbb1f745708ad48fbb03fc59d838707162dd4591829b00762c222b7c59b0b3a0874118822d17062c8c34084050c21137e324916687832bc45aa4363851e0dda07fcb5515e203fc1b18abb01b2137c3d2863101f2048408a8b7d154648642019437087503fe1b18f73157603fc524856f164609041e08ad5026a0b941a2456f817a15bc8f643c1957603fc52484df06c63dcc8f782650ade2c8c12080d1058e1a0c5c240ff957603643ee84df06c61e942f68ad5023a03e417291a915e60f0407f822704562c8c8eb8b828783137c02c83c10e162e0c5468ac30f6a1e7457a43c1819600e45be8a3907820f945c1812d16f2091475447dd808a294458440ff89be2aec06c83630f4a2b5408e80f905ca2d543ee8b230482475c451868301fd1f7656a811d157600cc06087830f362bd226fc03314a22c240228a9d09be2c8c11087dd15aa04745bd8ad30fc21e0c3cd91170ade2d54524816d15762bd685e8a6895a72b4c5c247dd89be2c8c1b18a9d1ee61f742b791ed15762b860b28b7e8adf166c2d0826504d2433457944df89be2b8456a44df94d22bd4524808106c629445848a9d008a1f847b98033023a137c579821f0add2bd65348a5116122a7402287e10066166c2d090ad15e6087c5aa816d1576021c0bc8ad5023a15ba2b6c0d90ad92bc60b88b7e95c32d540be8b7e953b2dec48ac0b914d10d8e52887b101e600cc584804506c62a8c08a891515861dfc54e8b7b017e2bc45244a9d86c62a8c06b8a9d0f62100c1fb8ae116f92bc635d859b0b4203140618b2315aa09048568179026a3a8254ec36315461ec406b86ad0d761acc2ce86a5153a2df48e483a115c3482c5bc4a9d86c62a8c3d88139117a123454e8b810ad613da561caa30b3a167c1ef87e107821c2c5c183e716f20f7443fc48d11790f061ef86ad0d761acc2ce86a516fa)))) (q (q (ReplayFast.packedGroup 6 0x14943a5895e9dd7246c0188035201624aa5c3c4650ff529563238f6514aa3baa49bc031006e246c3268937170e24ea5a8c84916a124de4958415123619340188035006e00cc361872b11ba236c43588490fde216c3fe85b3084a10a424483c312a210f4312869d126e09c4179853d11d22404219924f20913bae01a80370d8216ca5c3c40d0e5e3bac21448f9817a08845c387e0807300e447c4b1f80722c7a866c03928413db601c8f6c9acb00e46b250c980724a42842c03921093e3e01c8f8e9e6700e479950b180724e0a0aac03902a941b601c906ca15f00e48c6415f8072057a78fc0391e3d387e01c8e1e9a7b00e469e43af80720eba850c0392601425601c92c0a0f300e494441cb8072072a22dc03908b5362e01c8d8a986700e46194f6180723d827a1c0391e8541d601c921a9d1300e474440938072024a47dc03911f5056601c81588a2300e42884f1b80723c6a741c0391d0541ae01c906a9fa700e47e94fd580723f527e3c0391f8d3f5e01c8fd69f9f00e47e74f6f80723dba45dc0391175395e01c8e569e0700e47814eef80723bba464c03911913abe01c8eae9d6b00e475a402f807200ba03fc03900fd415e5f58da50842367282acbfb04d2354a374c7230dd1414e0e7827d215a41a4329922a9e6300e42018f308ebb1b1c3ae46158e3618527d1c6c71f452eb63218bac9647011c591502d8e3a40b22fcc36f0bf11a6638d869884cf18641334e7f805239fa826c6c526553e7e3608f9e95e3192c5784e9d808e3a725dcc54b177118462028610a08f1b14a1550358d8e4ec2808c64926a1402e3249164a00b1924965400d822a0032595c3e11655400e20b809496f30fe45bc446f8a8a4e4203bc07727ed0e9623783a49fcf1b448264fe18da2454a188c6d106213f6636890f69f6304c409987149f471d548014f9f8e36415a310c71d0c412cf63648b3c9f2719148b64f8586de4b6268fc71d20a5209e4138d1e9cc71d947c247e7844a1f9a5aac039080e090c7b74b41a4b2155c5a0400d81ae03e2002c4211cc61e3c04e8005001a2d521cfc39f24c53e2613e808b25b92c8e0618b22811b032c96e9209058e02348c84f8788422e927bfc11501ae127c70691d89eeb34741c38dc29ea71ddc4068f3f859a443c30c834a9e771b343a24ee9a08a24ca76bc62d0869133635086a709992f765ee8d290842348a762d00f0e0a3fa2761c8d922d2396275cc0391d361b8c2ff8b1523323af43688f3294af071c52b43158da20c52755c6fd0de24512754c03924813a9e24f8f749d3b0f9c18b46f980621be270dc0b5158538363ce883d226d38261cb83e10775372611e8305230e44aa6c4c3e9006e030c091877e9aab00c405987749a8310b48c84d0d80721abc38688d1048a40d267cc03901261a047294bfd86fa402a5dcc0390dd60f6c2f3843b1d5608647818fd3021e13425dbc6f10dfa03ba1e0c40307812e9605d924497370fa41f88e1a8ee700cc0188bc28b8b27f41668a6d049627f40f5864b0bd22e6c2e287ff0fde09ac93c82a9140219543b945c58b8a27f25cdc9fd0c96280c498910f04960b340f586c90c96237446d88d510d61fbc3fe8e871cce09ac9da942b05e60d441f6822d023e2bd2536c6c9049629b47a9838526252e365c68d21070a34325c6c38b1b912e1605b80bd177d0c5e01a90a085bb1b4416e83168917046c084409584be0252242c48b0d2212125c1c03900fe3d0c121870e970300e406880931e861c3a5bfd2c523324ae25bec6530c0e43c25bdc03900923e22056c0b901592de625c805100560f725bbce0d17fa10847044b758d863cfc9544b55806e10841f4901096a323743974b4d82e236ba5a4c2eb072514ee370853a9667119c2824aa58d9241e2537c6cd0ec23f9a531cf870371297e1b68a5b8caa1b343af873e92db0b2c2814967876a247a4b0c75f278d255608881a892971954537492f8e7615d43b3491f9cd2295473349118d823cea483c043154923be37185ff0e19171616586c92191140e2c98f7e86e31904397406f8c9a140a036c4210b6d00e69c3803880d705c4735403f8d864a7a01ecd2325f231d201cc03914c625541b88907125e297c47781eb00da23bc035803d00de1d7c1638967007e01c61588d4080db298c4aa890703d601b201fc96714c62554035803d007e01c4290891f08be252c1da84431aa901b65318955007a00fc599891e807324bc1b8890712da00e4036895503d6193c49786cb0e5623744359075123d01b648380390d9600f401f8a950d9e17144b385e90bfa505c4b0403980da01ac01e803f00de01c447780391e9e1b3c823403991de3b5c4b3911111aa3a1c46e88490c8200e401e833514b63e4c154828b06d6244448f8e71276e0ed49d54a5ba6f651521b8c92f06e2006452d896d0ece1b0c5a48ed694eb1c5c6994a5b8ebe259c531895500d600fc037837314b6247c47782c7076a0ac46c4437180d601bc0388a7512da0dc447793612622252c32a891f12ce0b1c22f82b10886369a53ac92f0d8629d44aa8b4911de00fc1b78de9076a247a5a4cf7b1f3e244259dc40920f5228632788a09673020405990d894eb00f401f8a63152a4ae4367896d12ce258487485c50cc2196c2f48ef111dd29ce3638fe094df1d7c9be4a6da6364222533c3b51ccd) (ReplayFast.packedGroup 6 0x19ca98bd3170ce5319e08e8c668e8f1c8c3a383550d7d4c5e06293169a9308bc113822d11ca35222eed25d005a073c2ee4c0385622ce25ffcc030cce2ffa976c0b108be2f62931c8e5190d3636931820b1ac7168435f48e5843a23946b14c87845208c46a14c7b98f6199c6434d6d871636326aad2ed1b2930766b68d5493d301140208c1c93cf27a44f34d479a8e08ac6eb5341809608d403f4e4981b2485271dce3b1c91477e01991dea657020492c4c35818630d2655c11f023a04546554015802a02a298dd425168942fe3b386e124dd340e6818e4307ce38ca681c3f107c638da614cd6d0f452fa636883410e252f665ec80bb01862fa25eccbd9017e340a5decf0308752eee5de8c29017e02e45dd4c2997b602cc6144bbd8176030c05a8bbc927f24fc3cd4c678246045c63350bb9b56155c6d24c35816a3152339d0bf217630d2338c23b04820c52309c6730c2619c298ccd851a0e0e1c6cd51e5a3ca3f8a98bc0b718514c4e02683f500fd4c3e5f98e9b1d3d48b6069807e983f010460f4c3d84d248b260ccbef167230f2590c04716412f165e290d3183139ce073811081470ac40514af58f4a3622418c65b076f1b3c7394009823a439457a87a9001220c41db487f808600cc3ba87af10fe13da984c6630ecd18ae391862b0e421d9c3828688a60f0dec4e750db87d2436a8cad25b22822caa892c0bf223f1dd46b6cf7924710bfe36882ff0d7d359e13e92dc9ac7359c6b1822f044235b26b1cd671ac608946c14d67844608c41168d669c134464704505d825e3e3a49fc231127d376e24c920b224a0f3a6e8d05d005d36066c08dd10cce376a007c02d2329002e7c5847f0016003c88f53058842313a980c3e31efd4bee71f8c13084238aa979c7530dc24bcc3a652f9845208b46a2400587d2001282ad0551b2d4bce3a9819d1ca91df61258f410efa3e4a96cc3fd08bd3be62758ef88d27092c327869306953cce3678f32a5af0e0c7fc52cb8c86220c424842326a619a27cac6e31f294b1609a80cf1d514b062cd865b0c7522b638e8443081a19bc45b8875268222b2939c3f3046249ca95cc1d104094ab692d914107953dde0928f76a55716f4463839f0d7d4a3e2ac928ea44721043ca427f880216f475e922304fd4a4606b91cca513126406b84e4a18304dc27b503b8e364c22014c59b0b8e40ec01481d321813a360f58fbd1d1a4272639c23903b52fce0eb821a87430e8490483dc8e7b18a439e4be3930a149c4c14bc99392149c4e74bc397c62f240618bc297c702fc05d8c72979b2f345f982eb17c527a62f589e8a507012c11c807ea4f3468497983c4904b118c41283c29cfb1b1c73e92d0a4c7074c105525188ae114403f524d8c5a492e026843aa48326c44d38527134948de36386cb136539267248e408b631b1c2d850098dbe402244bcaa5112e399a74ace9511b148b62d58988a44f125c5244cf799c633bc3338cf68b8b26744c085c51385486e372921aa443315491c8c089c77155c2aa8e3aa4374b5c38652198886275a909c6e3241d12161d38484a41f17f49ac5209805600b417150b78b560fb485b5203859626428f8cf0b1fc50ec636882d906d20ec28f4c6170d2213fa8f3c2db040d26269c38988a3c7119491051e1859a0d2a864c4192191476e37093b294db2014848435f859a29b20abc2e102ae0d7a8ecd09d1435475e4c6941912fd473e49189690886253a8e5c643088619ca8e2c465081a0ed484e93991f8a22642a9884b08453f161da8fc5213946c62908986a09f01ec82751ad847e091418a518d88b20b0476b868aa317077418a4ee58ca23b928afc64d22be3f8a8c3c1ad036206ec0884503859a140a8c2c30104090c3612a830ca30309a48f7517782360f9424c84e69493046c52451738ea6152288fd2470842447a8b6c0dd028945a62cd86cf0d7d40a676190291fe9459e32d90f0a2cb00cc08e80c10ee9454e099924a968b02cc5a2513784760c42891c6e30bfa1b3c3874f958d9a17fc7ca91851e6a3b64386840302722e02887c69d069943de8d0920f2422131a6e9cdd30f313d7e20691811ebd43a604b8188a1b3116421b50d79cc248e280bc08f01513bae12c80a51dab05247d94af1880a117a4afc5d91d35257636481eb26b63b54a158389245e1fe24adc6530c0e1a224a8c6ef11cd1d2e362874a9293181c342493ba2ee1c3249bc23d06891fee01b87fb1bcd24ae0188037081a190c80b8b869237170481849018a42252a474d1210869239e76392b08e9700d401993188dab0b34578415582aa257a176c65d1e7505561768901066a0552176c93712ba1d2c49d851f12361d4c36a4155926e25743a5893b0a3e246c271895111ce05544ea8035006e00cc16682ed0ffe21ac73390d711d218fc91b895a9237239c3a5893b126e25740aa89d50a3e00d401b803306e60dd448088e9059a092c4af833505da1ffc43587ef1cce3e4c4a892fb12b51d2e3a5891a8ff700c401b8033180205fc64a474b8e9624040188037081a2524214884710b63bac3fd86cb12551fee3fd892aa1af00d401b86c90b653bae232892a929324dc4ae86430c9219444ad895111d20dd4926895e8e9724dc4ae8031006e0dcc48d8eeb12a2138c29089490e9610942218a5b12b51d2e49b895d1256246c4218f0b11b2)) (q (ReplayFast.packedGroup 6 0x15344a8933d06160bf43fd8d470dd212bc256873d008e334239eccf317bd1cd63728735096e1cf463d47358e6a12dc3828c030dca474c39090248e7b1a9439e4c7b8e42497261cc6ff1871300e25b81d70cc6100c7e68dd100c6152c0d480df1f9e300a31ac6350875300e25d86631da21b441b98c03187f3b4425786d105fa2ecc35f4c398de60bf44734c038ece1c8c93e804901be3b442578fcf21752f9e2a58439097206a225bc4b7174b31746d78c0318252e167b18ba4896f075c64284b70b6f152c21c84b9036112de61f8c850c56152c38286fb03ae12340cc8439009a0fe425684b7249e3f5c1aa85b719c230e45f393b1170a10dc6198377210a099464d823323da35dc3c58c7b25e916de21c804d0c561bec0cc8fd70ea63b1465d90411b1a307c66990570b6d334e33182b123ad307e6ad8c1e997730cc21b4c9b9d9610da642cc3f0cc63c52100c20106ed31fe08a887e89a340c492784d0987f075c0c44c399c7a36ac3338e4a983f326c8548cd297d7069c25a81ac83af058c0eb4be797d632ec63f8be718712ffe6098ca318ba2f9c66c41d783ae4b525f3d0d711792e360cf88e5971a4c620ebc16303ad1c5e21c835b1ee1075e0b486e50df6075a1adc631086d075e0b687170e0a034c27884ef06b618ac0cf8c2b034619cc33181d7095a40c469983830cc635fc5f388e517fd2f9e5f38c1f17bf352463841d786ae068c9eb803900fe1afc0eb9209070635fa466c54b08710d6e38b87051abd091e393835a83af019c0a38149007200bc35f81d703a6091a38bc6ef0df63214201866308be018c38b84ad0706373238bc4030a9632140cf870521161bbc6d684d120620e0c82c84030cc6117c058900d0e0a067c3b387391fd230fc1508e9b119a0ac41c58bdf0e2e2622642c4030cc632126d6c6631b5a067c201848d08be032c6828beb197630e463f92391cc24a426e6c7670e420d5c0a380391afe076435f4dad88063216382908b2646117a2dbcbeb197630e463f85b71ec622f261fccc1187e32146eb8dcd1b4237526d2c08722d932ce190831f196536861f38f7e9aff0dcc3b347cb9b421f2a49fcd7f187231fc6d28dad008242f4019893e9c830e147094ca59c8239446d84c838c72076c7814c7b8cce509462d4c0f9c7a303c2108e2698bf31ec6414c15994a305462f811d2635178e2ef85e31d7a455a9cbca112826288a676c59f0b3a18c49cb4ce199c233b29d8cc070cce304215dc2bb057201fa8b3d059177a075c1504cf38246045c6604ce199c2199c6794995823a32124c9c9930bd6265213bc41704ed07fe0ff9166a45b459c0ff828524593c560678f14a75718fc3228988a7371b3439f539183f2171a8bdc0b9018a30ea410d17b10414e0e7178421182d4dae2eb89d4963b190458e93289adb0ffc818921123661b3c6b64c6b823a045c635536987da0f9c70e45bfa57216fc31d5367827213da9aec40320194d6e05a80bb1781385e03a834498e32c8c9028e1718e14c5e98b8db28c2b1b0c30a4cdb8d4a1aec35c8fd699ab336c65e866719a94c5e6b485cf1b4519ce33993169adf088c6b753598d9a423a9a9c70f1d8e48729a8c5231f590b8e62e90d31825076647b82e303b20a829a5c06717054d165f68c170cce3022653cc81194e199c64e533d826646cc1e29031005645a417e81049f5b3eb471f525d8d9a40961b988e69f5b36bc3338e4e9c631afc38782f51f59160e370858318f9356e6ad8e3119353a967528d0685f70bec8124dd18806117a2c1c3831ba2160c6c0854f035d374633187531ba215fc92e4dd18b06153c39181a91ba210e453490e2a5831054291525d870642fa2c1c5830a9e3b6e8608e8b1db542ee17e86be9a93352485d4d7799a6373c1928d768117022c05451e78a12148a6e8d25d035133460218cd09a030e146804d1ba3ce3aea632cc651a35055e1ae81571ba1479e8f3830e81e31aec35c80f0a4c70954464509b81be426a92ec12f022145ee87d92c0a2f33aec18786bb03c145be0a68522983f010c60f4e179646385c90250fb87fe4af25f3c03700622f9a6d0c3e307e236826c0c12f1ce535261c58d811a92373a7cccce12176386c61c4d83a2de209c1c48dc49abf357c6994d498aae2c8a69dc2831f312ffe5ff8d491a7608ac6c14d5f904e357c6e74d339a6634a23a3c7470d763d9c1ab87508e8f1d1c3a850cf87162fba5cccb99283d2e6e5cd8d129ddf08d45f94d558c5218cc1494c679aaa3702632cd010cce344a615cc6718c92f7e5ef8b3918550a1e2c985951455078614381e09d9718b47654edb80fa01a48584e1787da0f9c70b4c7b823a31ea6dcd1790cdd31ee0918c7a9abf357c8b74c83823a048c6414d5f8cce357a6a7cdb919120bac6a74e3185d6373a710c1890502062a6e3c6410c8a4cf26b1c64122f64442655d0cf047609ec81286be978f00cc01b8031178d2f6e92e90fb1ac52f665ec8bda98e338c41f08e20983f011c60f4c659956319408c8c709abf0e241c58dc697ff35249314be797fe2f9a5ecc0c117b12f6e5ec80c5017a2f6a2f3c4b10bcd351e6a382290462357a6b5c321064e35aa078c0f11ddd35b62cf8eda9a6734143338d3293d3010c4f44b9b9ada36e21eec4370872104c1ee4b23818606e43e387c90f062c8c5cd46738182) (q (ReplayFast.packedGroup 6 0x11645be820109de2a548d98021210a13c438286e50c5648b40eb42fb89a601ac1a687050a461c249088f2d0ac210f417d8a2113ca286c84383b511be36746e58779277115862a5912885f711947dd843d170a1b0c84388dd11b6237c424885b0ef2121c2b080f303662efc5e28bc106de0bec1668bc6978b19345e24bc7a0be27ba5e0cbbf01e6421c46e8849178226244f6864f178b4e846cc813d21d12f06361875d1ef625fa5dfc9bf0eba274a5c2c465145e27cc363840d076a192480c420183fe08021a6c06b09e213bc372854b170a0d343438657249a0ddc03f86d106821c3a5c2d0d90c5a3d2a1a6c34d12e2359254eca2914321b0c23289eb0c9a1cac46d885b09060e9c1da8a95144527a61a0807e93cf13c42a58f4b0d0e4cdc6b2415f8a8240f40af49c18bfa20c2035cedf014601ac9a4837506e627024e5cb7f146101ae0358993946a3eec5008a1f08ca264a4e0c0a31402028c2a6c9d7143e26344db84650a9a203c7a0454d8d961c7c2a649938d86275c843860f91b615364b48bb9275228c2222c64713110d36303860f0bd235947a793b7124501ae0358e6c85f7265c4d389b3076a3ac20ebcb7d0d9e2a5417d90328147028c54e835a8147152c0518b8506ea2704382908b0e7639b438487210dca4974366837306da2a74154848d08721c5c21b804d097212b492782c90c724cd46558ec51dde4eac15389e906f215340d980cd02c642c410e89cb03ae11042228443177e0e4440d834d13262f4c08a8bca93274c142108c291b9632549038d5683af075c1f8899313ce11245df833f178a04546604bbf978e1e0c3cd80ad18462efc86d8c4e93970e4440f881b11062034337861f0cc24ba44ea454d8a9a2eec6158c1f1396303c60a8993179a4c6c62c49cb8aae06e497a87c28a9b32bc63a8cfd0a9a342a4e0c66301462e141ba86e50d9a13bc54e89bd0a9610dc5f3862d02e24df24dece53019a4d2c9c9434d90ea20341a689bd13964b444e04b85978205b40b88169153a2e125e0ca9d17ce05f40bc8a9d17ce05d45c2c8cd0972198c2468bff20861d9a5c0c46d0a252a7633180a30806447252bc2990c7514fe37284f11701075e62d90d31821028e33181d701461ae43188a570e761d9c291853f0a2529a6024810f1f9d295e0eb80a314ae2a742018663201a05f45348171091a2b145298ae317aa2ab2534c0a30c6212d4534843a94af075c0b8866303ae028c8cb8407283a4a0c2cd913d0e16060c0c28b4b16262bfc5628a932846295a051c1d702fa028a43fc3e325591dce0438b4081471dcc08784b9096a12bc02480a30dfe1b9431a91670d7d1f2e1cb83e107991dce0eb86e982e239ea339c5570371091e75e836f0631028e0eb817d0145038e45e8e0d0f69028e64286e503ae198c37484af096a12e40518ea51ba201d431a806b0d9a38c2051c66309de075c051900d0dd212e46428183091a374405880e3048d01ae0358522848f19cc1238bed1b46367c3b98c3a8ce7305c71b8e2f0ee6318a123cbc726d208bc1238673023a2f3c64b8c1b0ee72cac04090ee8ce7001c3c18e990eea1e6c41b80ab16563142123c00719323014629811d1839038e25c84b50c6a12bc372921121f61b3c8b4870f05ea19cc1238d6c8147321437484b5194a12e40eb818309de12340c28d03194e0474019934517b2028c3b980e31b4e368c2ab8047037248143e185f124a91dce7218e372706155c1de81b9072a1f0c41b924281c708bc3338e33222a1e3c158838923de383c0cf8cf68147340c653811d268a2f6407180a31b4e155c3e540e39c8638dc2ab80e2814708bc3338e33008e028a374c1d702e2075c642818309e213bc24686e91962198c752900d0ee6337463788bd0f6a1e7497690bd184d1dce5f080bd0ee631dc69c88bd022a08bc3da887f16420fb4693924f1a491ba6642866309de1ba48068b848dd3075c374818526892e162468b8517812f5665d8c5e97832f545eb80dd239a1ed43ce85ed17812e162468b85184a317c6714c25891a32ec1588b39184932ee06e91cd0f623dcc15891ee970b32f41588b3918411ba6752848d19ee2e1466a811701ba04243d88f730dd247ba5c2ccd5022e245406e810908862e12642d0431909326e06e91cc990f39ac2914c8583ae1cec9844c7b8106435262fcabd1875001605f80049683030c5a04c3f823a2d1261cc2d32405300e32a8f9497bf012c75c4b9986ce39fa1adcb9906b52ece1168c8694bb087c8fa457f847a46121e0c57f0781182e3728a5c83ff182c0ff43a588260e925cfc649173d2e961b38d3c9703100c5c0493f8a963bda37cc0bb0df11fee36290a68e7b1c9478f47358da24282374c2b11b4d12de21c8717086e013461941d783ae1c243858fad0cc6100c80684b68ce7152c0d484b9087512de0eb87091749075e25b817903ae4b522a6c2eb2151075e25b817f0a9a12dc0bc81d70e0a19cc6998c5f0dd23e62339c4b702fe1c1425a854d096e05e40eb8c2b0ce634cc670893f0dd30e2c6eb86671b9d1536331935d096f12dc0ba854d1762075c76487350a9a300c69a8bd926a212dc3728407187e33cc37484d127e206e43e28f73182633d497d92448dd31b942558bb31871153625b8175096e1c1439a8c031a662f648e986630c561d9c37d84ef0dca) (ReplayFast.packedGroup 6 0x34a67708fe9040a00b41de4d278842249a686c0a30b05056e37284c90d42132c026921b1a19055e0ab815b005d34961128b209a331b9427590829a2b1b94366939b00d61c42685c62f0d15330687f868a996708c46b74c759ad632cc660499598ea048c4ca4c759a16047c63a4cf789961a8435e906a99ab088488b42899a2a33dc66a427984f20a2431d4d13805e3f4c9ce46a18d421a9c2654d0f80762a3c56091d517413426086834497c30a044518be126e9340e1178e5a89e313c4277807e9a0300644ce4cfd87de139a67bc5550aa6344a679c12118d133a61fb8fcc891f123c780474f8a9e42fc3a7427b96fa09ec91a4ce190ea3f8a66ecdb90abd300e3af8c0299ab37cc2ac8d18839b21ec0e6462188ce149c3104c0798121cec60349498ca62522669cb7d1435331e367860910620ffc389496d803227da3b1c6df12d9003e367800e8c0b1d8ca0143b184b60ec2301c6d1198d0f4e1e98603237503ae07583a2842f085c30292c299a34b1c93c4cc793d21c4265dc12d228d177611e85dc869f443c1a74cb18d621c42657ccab152a181c01683bd08fa1c52037c6c500dd32ae3038b7d182a1c52653cdfd1996125c70248fd8d8e28f2343c8fd0d0d3296362903a99330b248c54c978d96188a642c1dd18ef4f0c46d4c6f857a4a621b8c87b11be0dc262fcf2f11c20dc262dc8a5035131667ba8de4984b309468c41598d721ab435d81591ecd3146189843a985718b43424c298d621c3a613c6a70d5e1c3a217c42f086930966df838b1b25146661480e48a23144428c4c23845a08bc6e04c1f8736439a60bc47d209e385c22f4c15847a0812608c68325b1303e95393bb17c3090c389402997c2303a007c00f00512f8671d8be0981f38ec6974c0583a250225f5c3fd2579178e8cc85e297cf100494147398e7219e43b34be59e761d9a578c0d10d022bc25f0cd370aa634aa07ec0d901fa200213ecd6704fa00949144bd99a1e34046844bd7a7a6365a5ead0cf17c914a62948cde97a71c9420a926324e92f3e24983e509cd2f361648eba978f1c5438886cf22c12f0632d9390970b1014806499b9c8e336424c8e34915b391c66c8e3509322ffa3bbc25b0545082641882088e8b1b14361899c8bc74ae415044e38196022a222c6c30d821b144cd43c38c9e11121d8c21905410bb63bb85e3263e0f0c1768a5b09c6286451389fb144627ac4c382b1076a1d141d8813d25a2401443c884904ce347a3a2c98714462f344d843c389c60bb452d8a0b13a2286451389fb144627ac4c3824b0562347c36383b51b2221741e180f3212918f62c9871f059a4b3473345e386c21ddc2718b850bc6273c5e489c913a6270c26a8ff5137d178e2718bcf17a61b44885874514b618f42f18a1113ea28544f192bf0a4a2f022f1c527178e260450089e10496110c1588bc1115a37c46c88661086233e49dd85e313fd2f4e2718bd31422269468b895d1e7619744c14bd3978e138c17685c4979f27dc5e38a088c470b343114bcd83d636447938d508a071c7c2814bcb89aa3fd25e3c4d51bed251ea0d8af08eef4c7c4a34693901a1ddc34949e9868627a25e2d15b06212f066fb8d170aaa37fa5dfc6a70d5e1c3254ecbbf153a15542ab8e38977f34b469885531a512e3e6b2870c970b37dc68b85550a8a37fa5c1c22b216d2e0612a802e953b38f42ac8e4493cf34d472385551c9926f61178f18928f0d844a34973810e42f406e8dd2928f251c7008df71a2e1d9c2ac85551be237fc34184311b2237ac62483891bc6068c0d28ce91eb6331a4a3ca2913a2282c50c846713f61b0c747492785d609a44b94717a6ee1c5a413c8271b06342a48cc6770c751a1e9908686921b101c20186888dd300ec1f683e1171d16de4938947076a24622a6c03b006e254c5548043023203747f5406b80d6410c07444b7809a10e21acc2e106b241b2131c3871c2501ae25b86e509e201ac2a683671ff60dac0a5890d019a05d4374826124522df42a5918f242235941d282630e1e1a0c2db426384c21a9c354836504c647fc01749939c6a453c6bd490d896e052c1be8bea8dd30df425b454d896e0db42a6462b8ea63bea2a6d043096e0dac0358767096e0df437284ef02963c1435489bd17d512de821806b0a9a12dc27886e509de1b343af86e9009218aa374c54d096e252c0be86e88c570b045c14561857e0b0403f44b78a9a01ac27884ef096e24cc50189c305862604453853f91aa3a1c7a044b780d6153425b868309e20afc1608f8f119912de27784f100d615347a8836f0dca12dc36882c1170625c447986c31ef512de37286d10d46243429f854b096d0b0e16182c500fd15360518a010ac20dd49a480a306e615322b0c06b0c5613bc2a0903d09e21b9415d846d0ac20dda315c0a3132515868648b8080d7410c03543578e5e47a4396406b9dbe01aa100c6dd25e1075e0d78357035101ae03581d712961d7c32a817102fa279a0ebc06b03ae4c747dd89fb13ee280c4e189e121262354743820106de0d367a089808403280c4f0909311be1de446a8e8711b63cb44ff8933138613c42698377133a195c36282cd0402437c21e855b25ee13ec82f41d7a63a075a17dcd9d0716372a100c7051e9635920ebc06b09a62a741a6806b09e213bc17d8b7d152a08048d9802100fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5bc2a687070ade23d439d875f02ce4eec2b8cb1b0076166c5238aef187a2daa2b7c01500ee18c42d0859f0a46479c9258e888a9b153403bc077031601dc5d8800b0ae215bc56e45718d5a1a943418be1031115be03b8bb10e0e16840c48d33077e00ec1d3859b17422a3c5608baf07d611fc06c8d31280224a491840778ade23d431486a500ee1cfc38381670016296c0c38015201a01f482786bb1d4101de2b7800b0d5a1a9439d870d048a3da42b8807716f606a22b8c56f0e7623d42d0857f030a002c35686a50e1a2a8c5978571048a2a4c7b48b0d0d6601dc2188b7b01d2336c025803b006e2b9c5d1877f0f4a27e40728aac8ae30efc56580bd147d15be00a85708a132a0401d436394f600ea005c015157e002c8e383631afe00ec2cd85b70ade03545508ba086c7343c005c363002a002c8da8adf0a1234f4a17400b86c624940b7800a924b05c41b1c363285e0d8c8da80150e7615c62b885228bf30d9c45245718d724e2a22eca4b147d0d8e55983630e0e15c455f8b0d007600dca05818514810d8e6b58ab2853f1d2414f416780760e9c31485a1047a41a2011c3bf15b2031456540158d76008c00a81671556184403c823f06c603840b4831086c7059c55580230c2208fc0338aa30d4a1ab438885790ec2005431986bb0c5246b458f845d14fa0d8c0c8445d82ce2aac01186110d4a1ab43888579047208742a88953239234dc18980e91269059e00a80230d5a1a9422e8169237215c40b38aa31aaa3f0c3b28c0e8ae318cc2fc445d802a18cc22e819f14a20a9a22ec45d004600542b88924926b2c345694925a3920c4c54483fb0071245e319862923520d8a22ec63300461ab4352870d154618a449a8917032229341478f690b361674800845d202a005453f892506ed24d601186ad0d4a1c347b4859b0b3a400422e8aa30c52005431984e302da0a348e189259f0627a248bc015004615e42a6c17116dd0fee01d859b122e24941da8934802b008c35685a10b3e1a941fd80150e222aac308857900ce2d940bf854d0202400c017454d8c2208fc2a6401587f6008c00a85710af229a40c68303266129a600a80230af20fec3c9c17f16c9005601183fb02621ab42cd859d0d4a1c347b482452002117422d8b7b002a06a42b2818d0b5b0c0c99340158d5a1a943868245154646e409886330c5205fc146801487f7008c1fd8aab0c2208e45518f80802b032c7b4801487f7008c356859b0c52167435285ad031215e41fd45ad80461ab431986a50b5a1d942bc818b17c217e652882a08b5b008c356859b0c52167435283fb8e1a3da45518f97200103a65c4803a8047008c35286ad0f261c443b280e8843f355415790c681d32aac8d7803880471a9435687930e222aac3b291af01d21aec2cd85a100460c449e285f91fc23f3a011cab101d2154456887931556470c558863301d21a9435687110eca50748cb8acd157e1544314859d0b420604768810512a6008c06a80a9218e16b490083fb15aa2b4c5638a9916b206e43e187af1536482c10f8af88f272afc2a8859d0b422c5c8dc8b110f2605ac5dd85890b221c1c8ce8b9517262e8c564479381d22c5c8dc8b110aa216742d0818d152e1c1c2b38ad1020246745348aa70f2529a6534909a8f272e4c4a98d370f262a240268fce952f2c4458b91b90aa216742d0858f233a2e545538d371626254c35686a50e1a2afc01d80370b3a167c78c879310da123492f920515b62a5c8bb8ad695a33b445538ad095372c2c9058b0e95332a6410f8a9a95a300ec1d38ad1288e291c4278ab896232c5c55f85510b3a16840c085890b221c1c8ce8b1117462d745cac53521352d764a98ac9954e2b4a563cac7043e2b22589caff043e2c4a593cad1024a2d8258bc0e90aa22c5c005cabf00762d845ae8a4700162a1a58bcb0d157e15442ce85a1162e2ac453e8953233a2c4469b816f15a52a867c58a8e920f254c01d83a716d62a1c5778aa1191a08ac4834ab181d215445594a7b95b629ec8ea8ab0962f1c1c2c8816f0aa21c1c01d9449174d2ace01d8b61150e475455c4a81964e2acc540454d9da21532575c1011f9d2ba658b8ae9044e2baa3c9cabf007600dc3c94aa7954e34e2569c03b006e481456e4acd959a2b4c56d4a6b808e01045354a4d8b3616848e1836f27891e4e3c98a4d15b52afe01d83e907d62e52074cd6f0eb603a253fc367163e019c032834494832afc5288b931482011453f8adb1ab63d52586d1f723f52afe01d83bf17862b6c56c800b147d29fe2ce85a1233a2904022803b006e35da520c03b14822c3c586800b14fd293601d80370efe1e4c7b98b95157e3e1c5264d7f80762e845cb8a8f0016293a6bbd1f7240935be2c881830b2215446b5c1851acf00ec5d383eb00762e9c5ce8a930016294a6afc6ad0d66229466d4d5b80760e9c8de4d4980760e9c5d391bf173a2cbc5498121018a2b9c8ef4b9182ba0f7c01d83a7174e46fc5c88a9325122ab269ec73b0a4515364a9803b0b3a167c5d08ac115f62d0c55483eb0452441c06e87b50a9a482c246925f17152b36093812515992c5e5748b169a732b6c08d8a969a6f01140218a9a9a670a142bf4d3194a22c0a573c22704422b9a696c06900c6117a695c3e3079640ac227401b804a006c011825920d92e261f083eb1711) (ReplayFast.packedGroup 6 0x66c6284009800a05d40048015000a05f401d83a72816166c0bc8ba1175e2e5c5278a8f2802108423f89da802b00140ba80090d4a1ab400a8711000a19fc5f08243019a07cc03b86b302ba1d9c8038039043f066c66d4015800a05d400480050d4a1c1c06686ad026a2e3c45182432726058c1b78d5e801300140ba8009000a1ab435287130c521a2448b817d002a18cc147803b02c62e845948b9723a62b045478a4f287e02f469888eb08fe39220aec1bf00090026002817502ba002435d8a4d062907ce0be800482bb002400291c302fa05d400a86330c520a3c01d8b2916862bec5cb8a4f1a4e2a3a00ac1790009002655f80050b3a16847b6870702ba2c2400482e506060c048ce8d488013091438380051eda18cc31491a902ea05e40be828f26fa0ddc2fc8b90800b001400a800907820d6c002406b8ae6321a011c70916dd0026002801500121c24863401596de0026035859d0b3e00140059395004629aca05800902fe0054384870507821ba40b4803b15ba2e5c5a18d47149e2b0409184210df103a688d82c680d700242ce859f000a002c9ca802314d6502c01d8037002a1c24382806b1d16446c03b8add15f626545d783bf1706198c686876680ef23d44a582c680d7008c00a800507821c1438480090b3a167c005939514d6502c2a8803b006e0e9c56e8b97132a351c59140238012001400a8709235500565d8800983060022005c4eb00d5002600280090ae601ac0c28171080615cc03b40098012001435686310d721a94005870f0aea1cec0b881f30016001435686a500121c3c2ba80150a8e34f200ac009002a1ab4352800b0e1e00142ba806b0e7618c435c876702e203a40f9818502e2008a074c6bb14c20c5431983651ea1008e9f186ad0d66069466d4015800a1ab4352800900161c3c2ba873b0c621ae42cd8171002a008c12380e903e7146c29140e98c660a7a011c6ad0d4a0024005870f002a00142ba8629030a05c4344873b0d7218cc35d8315051e0ddc01187470a450056314800b0d12001435686a5001224bc387400b80120014382801502e2002a00ac59b0c521674530823f0d164fea005c009000a1c142ce859f001601ac9ca8a6b002901de35686b309ee4f8c0978cda802b00ec5718b9d15fe2a4c5628b4b04522bd4903400b800a1c142b1818500762b8c5ce8bb514ee294c1f48421089500260b88005001215cc201806b26cd0026002870b122e1c242ce859f001201ac9ca8b09030a29445c9803b006e2b8c5ce8a93158a294c08e90da80130014275856319d900160048b65001605ac002400b80162aac03b8009002a471c55190c6802b002c0048aab0d763aec8e180050d4a1ab4388816f043d002603b800500162aac00a81710012471a03bc005002a00ec2cd85b70071001600a800b15560014004c59d0b360022002c00516ca01dc00291c700162b3428b4077800a471c0bf8d0e801350f44a3400580ee002c55586a50d5a1c44157800b000a002403b818115561a9435687110cfe46bc57588fe80ef002400590c68013060c002c00b15561a943568711000a002421581868013002c863800b15561a943568711055e1a94356800b0e222aac33f82a90d763aec8e18fa10bd2005447a942f0b3616744d489ab133226b44d786c703e500160058aab0d4a1ab438886330c521cec0028611287a2a8c215823f051e0022011c6330d760ddc95d87668013002c35286ad0e222aac35d91ad002a0ddc7c88766800b1a94356800b0e221cec55580150d721aec2918f67030a2934002854301d100160058acd0076008c574800908ba01dc56c8d5b000901de01d83a700ee2a2c481854d148610849038b250f521e448c0400980160d8c2848023157e00ec1d38ab507162a0c59f8a4308fe0022074c67f0ecd01de5748abf00760e9c5458903001211fc57094268017002c03b816916ca002c0b580778ade1e4c0c6856f00ee002c8dc813106063b4408291c901aa0c4c58488f90e0e03a4553895317422bec5d78aa917160c5c3da920a91f315bc5d847938ade1e4c005456f801601dc0c18181237235542b7870711f115be0058077030246e40c186ad0d4a1c345518a510add23e62b8857f84821a0c953456f807600dc5b08ab9164e291c5778b1b160e0fac134804511f101de005807702d22d94005816b00ef002c03b856f238e06341818ed1154e145e01d8add172e2b0428b8a4e8adf002c2b78183285d15be00a80770ade002c01d859b0b6e2bac568456f8306002a03bc0770ade2b7203bcabf001646e400a803b006e166c1df80770e0e15bc8e38ba115f62ebc092822b0b562514902456f8302002a2a6caf90ab22bda03bc00b03022ec2005c54d15ba15bc2a6807700162c3400a88fb03221534586800b00ee15bc1df8707007600dc1d386ad0d721acc2cd859d0b421a9453e91c906262c240748907047a2f6c85682e5233a2c0c2bf4907802a002c03b854d0ade2c3447d8a7d23920c4c0748707120d23ee47d894b1a5a00e247dc70702da245c1df88fa922f00ec1d386ad0d721acc2cd86a5047a0c045ed48fb94fe1c1c47d89170d0644741ef83f716122bec5278baf14e208ac60e48fb807600dc2ce85a105ca467447d8b93239234dc18980e90aff1dfc3d2803b17422a3c89f8aa88adf2ec42a6c0770016)) (q (ReplayFast.packedGroup 6 0x6ae06985d30ac609dc0d58a5920dd09de29d851d01a6174c27a84f309d6158c3f0864104ee12a44e189f526ca1cbc36286c111aa26744fe8e871e82260415d836f254512a627582770c82134c38d86c326be205c48989bf1392243c20686df26524e8481f88db11aa04f44e981a910b6218c997810720de120c25480d507520f1c9b9902701124daa40bc37b05a61b0c32088a1007e278c4c1872f119e236c36c86dd10b6284c241852b1ed51f8627589d714021f7601f8a1481a719b427980d309ea15823cacbfb187e3242069c7650cda15cc27a868d1aca1c2c7e5818501a51d5e81891688357052c1be81aa8a6f1b8429b466d8ba6189e3b287568bab0cd482645d38a76006a0e0c5950c4d006e00d81c10a3a148451041c18a42006c51a85211146006c28e8fbb282a14e40e0858f087a11442e986dd0dbe28cc5dc8a168ba7276416989f3081a280c232837b0ba626e43658c97066a0d4c4028331027a4a322e9c2d313e6190c501860313d21aac3718715146617a42ca85d310221fa47a086c7131e4b2451745d38cc2165444e88832676174c336898f041e0aa475943fb923645a200dc51d0036287c00d851d114609de32089cf13ca27dc4b686c306f60b4c84093291dea3bcc74b88b711ba28244c2861f0c4a212477c843d084619a41d383b50bd209da00dc01b07f6500a295c6cf0bfa196c83043fb8036159c2bc88a3003219044e1872f11aa3a1c738861f04923d044c0837b1e160d3c09e88dd113a1a3c0d493af078e493c29583fb07b604341e889ff05761b749a385d48a570b4c23386df1f3e32944fe90491339006e00d88a313ae28044f884650d861934822837b05a61cac29288cf114223742c786dd131a212421e8a311d620e9c1da89c114590b5e16b93728037148428e88a30c823eec2a888e708ca1b0c00d89bf0e5e3a3c16988db13c6417c5dc89ee80371b0c232904526524e8429288dd0b1e212421e8eb1076a10f499488dd10923ac41d393cb11aa3a1c46d8551003630e482f87dd1d1e3dec738861f163a1f8429588170f291f764e987dd13a9006e21e932911aa3a1c46e88830c821b4400d837b05a639c4467861f0db224ea00dc43d13a641244bc82b10c2617a40e084510035239e32089c313c20dec39782d311ba235442488831e163a1c1a78f41027e2604473836f133a0cd43fd9113175a3b32473cd1d1bfa04945d68ecd23a232440c08bfa9147052c95942779062286a052c0a504ed223e37190288fbb27045bf479386d625fa3abc4551e891d1e48a8bec801f1c8432c800e8e77190c328898c83eb181c5be8cab0e2a07d423e8d28803727a438a4005800a006a37cc005273d09e600282788de7001465d46e9800a2f4a17fc00505fd1afe00289188d77001493a46b9800a464a1acc00506b11ace0028a568d5b001469d45bf800a16fa352c00526a51a2e002914683c300140f0427f800a09fa33fc0052555193e00290168c7b0014473463b800a2542319c005176d18c60028eaa8c5300146a0408d800a0232308c00527a1181600290728bf3001483645b7800a3c3a048c005012116a60028f168b43001493b408f800a023a077c00501dd167e00290e2860f0014183459d800a487214ac0050529166e00291908aef00148d24571800a45122b7c0052299153600286f28a87001476344b3800a12ca28dc0050c75145e00286be8a23193c326897e8a130e5c1e6441d883a113a22ecc4d04061c1c187444b911e49c2217c027005a1064464415786ba055a215c00505b2464c7f343fb803227d21dfc41504ee23221b1c6a919610d6e21784388627144478843018d9218f2147c28f1a290abe3ab8604853f0344608403989de00e2147c7611a3109ce1398c04848f0104892421f8d8e2e7a0f9c6d11749059e0928a6282bb00cc86d4159806a2e0a07ec6c7238903c611a905280ef06cc633403b87ca376a01cc6a12435008e3638fc4802b03442018f428013020c07e4005800a008c5b24005802a002c004806900720012011c633000a00540048577009601a435686b921824d0c9eb40158012013402480050fba0fec544863300964d0a004c077000a00ec0678633002a04dc201817702f600249a090cd054d0026011800502ee00242d086bb1d76166c0bd88ff0416005407887050ae103c60048b6e804700240118015800a00ec0b2817702f6005201dc03b00ef00245b2403b8012001407886330d761a940b2817702f600ec0ae8ebb11fe433403b815902ce296c9c98235054d059e00285770a4505760028577001218a435287090e7e057201dc00502f605dc31986bb0b3618a42d0829100463aec105803a81e300245b280f115561a9435687110012001435d817702f63aec47f82af00121aec078800502ee3aec0bd8aab238600ee35d8ebb11fe00ec1d38b1b150e2bbc5239447124e2cda078c00916ca001400486a501e215f40b2817702f6059c120807702b2148c47a8a5b2725059e00280f102f6002438386330c520a440b3857081e3001400486290d4a1cfc078816502ee05ec0aec07702b2148a078c0050aa205dc0bd8d66801300140048137001603c42c085a881e30024005800502f2058c0ba8ced00ef1ab4359821e807306fc8604009800a00240bc803902ea005635686310c6616847d980f11d06) (q (ReplayFast.packedGroup 6 0x29e46168281065616b460d428180ce4d6c0608c3500b20a04046432b8092308408b8033063a31040268c53009630c40248c2100ca019c1a282e5001a42a43d484991a4a315c3858c62864f382407d431d809601244a3430b860a46620acc397006e011c1158061106a45442218158860701147fb42fda28642f20e3c7b70f5e21c43e1895309cd016661d805919c62d346cb416385fa145a03ac00b09ed016609e89991a0e2cc459685ed0f361e643d387b30f76058c1078075197a069c08b8c9b06f21b7c02c8c8121ca20048f18da480b3071c6c289991a0e17b43cc8f7302c6365c18192f91a8a01d465e879b0f660c7464d86df027a069c1bc81a90a4a037408b87bb010e02d40208e1b1b4a050c19a846700b10c0e185919904ca0a148f78bec80b312343eb8059006a22cc3c1834b09b2203c6d4886322a6128c1f08d9e80eb0c9c4cc8d070bda320408e879b0f4e2004172816300ea22946c292071a8a0c648918e9a82c7266468385ed0f361e9c04380751ad20c9c640811d10020b940b18cbd114a0cd46c241639332341c640811d0f361e9c40087990f76036487286cb028a11945988b2d0656058c34f41c7838e0c0c6cb43278b92365a0e3c13100ea0d120b1c7990f761e6c3d389991a0e2cc45968c81023a03648728801240e050c0a2846511860dec9504075838e01d467181631b2d071e03a8ce3038e0ccc5a68fca80eb01d40e38333043a26646838123064e2fb44d68db11a0e02ec0418031000e30ec5a08da724721e6c3cc8fcb0f0636bc0c18ecf1902367c06c9268935b36bc4cc8d07064e2fb401881c7024601d41998007187626bc61d8d071f96060c640843121a630fc21f8da6864f071c4cc8d07135a36ba03ac9db064e338c6d181c7043a01e403a806700fa27e45f68c3b017600c40918a411b4e28fc83e8db294830f8c1234a3f80b2359422f49ad836626b24fccdaf0366071c4d6c333030a3f2a193cdaf064e368c0b789ad13b7266468349ad97da276c6d881a31359276e65e849f187648e43cd87b3252205ac64049ad8366071c19988e4864f071c19989991719071e0e38daf030a365a0e3cd851332341c11e8d45006a01d403e80791d5e35a402282451b662fb40e389ad064e36c461d89af07e20f9c6d384311b4526be05d821d223d0c9e6c282451b660c9c1f683e71b3e368c1cd807d07790c9e10e8d85048a36cc03a807d00f23abc6b48045047a351401a89991a0e2fb405d83271b52071c4d6837900b23c643bf87a90f7e3dcc6d789af19c6067c0b58cbd18fe32024d7cbed010647bc82a8183190203642b6915d028526b6683805d022e049408e8cbd1b5232040cf80df19c6426c028848d1b464c5c4d69223079d0c9e09283f30aaa48120e3c21d00ea01f403c8eaf048a08f46a28d69038e00d44cc8d0717da366c1938c3a935b2fb48f790550b93060c6d74327817635a40228db3010202ac3cd87e3042a0c9c2e49317197a2de46d489ab824a4cca460c6e50e22397446049999b2e05f46d7497d895e167202cc0591b5d1016202928280b301640df8d068ee708c459040598366016465e804918761dcc67189ab12fa369c2b9866c92fb06045f68059197a3b440c1808712fa158c6d88b4102462ce44cc8d8492fb10f45f681b300b232f402485511b52174c092928f0d1a213c4be9054935730ec3b98ce3016a1544640811d15851dce02c8cbd02e2067c5eb4747823a1dca02cc1bf1b5e26ac6d385731b5215946d884971a0e045c2a887471902035c94887af0f8606e402c8a488e8f05ac0c0874719c526ae0df8d070186045c2a889ab17da06e43e18f79247230ea4d5c1bf1a0e36bc2a889ab02de338a4d5c0c324ca1f0c7bc875518752666182905492fb108487e8d9e8eab45ec85e4537866a30620a7c2e1029e3ffa288c6550eaa4c42069c97d01a62a541d3853708ca1b0c3b289990a2232bc26984831353216c9b8499981a6181c3b28b14932b194c3b28fc081a714dc3b289951246034a4cac5370d861d9432690451dfa237446d8849132a2564069c1bf01a64ce24cac85b0a4a103423283b51cea40d24bec5370d861c6c9c2876514124d7c4f289a70c9a1cac46d897d214a28724bec6c313ca193439588db1286269c38d86e31e661d8c50d497785363f2a256c64d088a1caa255c9231266250c7618958886712b423684ab001613ac219862d0e7e148c0058e0092a701640dc4951a3763a6a123c031048d179e00586e11d263b6412193fb0536179a4a3cc31064a30824a2c4eb0b05179e2f3902e927719b42c549358eb231f2497c66d0b1124a60248fb8924f103468f82491fbd249692784d109de132234dc8db10b62374424886b08ca193436183b5213a396481a8eb12132120c11583f10d35246e275891692332f944624917a70e27ea483c37b0719240e1ba8a5a91ff1b9430246e79d26423c4c441ad856225fc1c18b0111fe04f4158897f07060aa4331854f262a1b9c96b81ad00fa3f3247fc2b112fe0e0c15488ff1dba25da47fc8ff05624e3c4bf48ff85620dec4be8dc70e5e3ca482848fb88da432477648f98ec24d8247acb3b09fd23ae1b68a6e91cf4e1c4f148cf8296153c78648a3887a487a450c52713c9205e7a484fe8fc33fc41588f088a3b09645c044a98172383213bcd0b0541) (ReplayFast.packedGroup 6 0x3cc4e083b714621c1438382e70b8511762a889ad143d109622e904901e612121cfc3b510d6212484e8e79084908062a889ad13b614944d783750cba1c8450f8a0113e21c7420684650d9a4d643728eeb0402134c2a984ed04aa0e7c4928bc1145a19247ef80fd10f207749688293027a05ec0d4439f84aa1b94500846513e21034086839f178228b436383b50c92137c7ef80fd0bd221740ee871309120a34120913b01e63a821cfc6e521ee45ac1cf847d198d080677586e513e22804100857112a643dc0ff839f1a12331c8b592bd0b6e35b24a9c3a513ba00ba100ceeb0dca27c4500892513ba13b44a987050e120a440a78fe1076e28c461c82011459277612a8bc1145a1b1c1da8fdf224d276e50f8527142926be2a88918935b147c48cc3750cba24624cdc75326b12666371852a92fb27844be938f13bd25f6394897d0cc61ba24c9c14d11f525f64f0938913b925c61b48dba92d31b4416c84d11e252596685895927e50f6e9c389f685230f6c1484579825e248a2bac1dd1f25159e2b385790afa15d425140a78a86339200ec01d014d22ce00e88b2800b007400245c9803a1722251c01d094524be00e892e9277007449d4157803a055a47dc01d11f5147600e851c8ba700742e9466d803a19b200dc01d003506ae00e81aa885f007421743bf803a0efa00ac01d0029180e00e860292b3007496244f1803a13c24a9c01d1a25253e00e8cf6862700741894947803a4c924a2c01d171d250e00e89e885db00741764359803a0d622b0c01d0ac10b0e00e82c28577007415d493f803a320a49cc01d177924ce00e9250925300745794923803a3cc2485c01d177123ce00e8b5491d3007467c48cd803a3aa2464c01d157522ee00e8d64916b0074864480b803a42123a6c01d25c91d2600e90b08bf300742fc473d803a42ba36bc01d0dad1cd600e873c83e700740f943af803a0eba300c01d0e69179600e8ff28b5b007483c41cb803a072a22dc01d08b5160e00e8c328acb00747b0454f803a3d0a2a6c01d20e9024e00e80928a7b007478d452f803a3c72276c01d1d05136e00e8fd289a300747ea44b7803a3dba255c01d11750a0600e8e5680ff00747814071803a2322017c01d005d01a600e807e80cf1b7c30040659fc6110c439404b89b606d42ae40498c7e4d5a00fc94b02fa296a00ec01d09da012c00f894f003a0a040248069249a01944a18d2d124619f43af897122be24e437284d112660edc3ae895880cb4f94025c01d003e12dc3af8971129e248c2a2854b0e9a250a00fc01d0eb61d6414093e70e92012a00ec01d269a007a031cd71064a370a025c04b00ce0a941538253254d007e00e801f0a424d8480788c5121625647d388f303d62404479806300ce25a41638070803f0a0400e80650ad6159429a801f127101964b8806512660074024854d0352250c09e93a1124501960df801c809b19242d6401da71a0072010c28d030a3b2a00fc04d0092266a00ec94f003a24cc00f84ab1271007e00e801f009233640258d7b0042391c38583251bb10086269854b1251007e026804b0bca264c4b2401d803a148c00e8943129e0a0421e804d0096008403489231a5a0ef4499840d0caa4c4400f8959246e0ed480e8a3d1aea387449c85cf1dfe259200ec065003a008403493e50a7a12dc29789710caa147c98883bd12664f8c08292ea8a5f0a0449193e50a7a24e4292894f087a24cc4058efc896f34b414044ab89aa4f8c72342818a9e160c2558969116a094c132852f0502013476b84b70b5214948e789231286190c59c88d3119a119c49c452f8b0612ac2a788e90a5e0134491893312861bac82248e991d214844b848e992d222d44628970916b018c03382c711e60ac402c452f8a5e12da2a7c54f096d12ae02684ab0dd7149421c44ab8b06013421a841506b617a4303938d0955007e988801f00423a4c36983752549160e25b85830dd6151429289431dd2248a3a6d15f12711bae3ac85830e521ba2300d1110d8a0b2c31045838c021bac3a9896909da1d4c4a787530b05179e45a933e8b0712dc2a2804d0b06250c33088cd1272248c8f2804d0096179c99f46eb8c021ba427687668c031d7c3ac89708bcf0aa447444ed8eb613b22c1c04d0096419c4b2454d809206fc9a744ed803224ca219c6630dc21d4c97983110e9a25142c18d0d0bce3f2a188c6e10ea6420a148c4ed0dd63cd484582910c021bfc38288b91cde10ec31a83a5082e15bc2a688b3005e0b7c49f4291a116101c77f82390dd63cd498e894700fe1c1445c870b001612bc35e86b50d4e123421980d1019648f482c8291051e3af429183110c7a2ffa4a3c4af1f5110ce353843289db422c77f82390dd63cd42769251087119e633c851a91870dec8ae46e98a761ba2053c36f014e27a475d8c3322f12086382882091671b447b085168f6717ac47e475188863b923a7c24b18be0d2a374c3830e9d170e36585c28bdb44340b68eca800b195c39280050dd1172620a814d0a8a23222d6c465081a406a2c4c36d0e85128e2e9858886bb01647938cfe811f023c80141578a960df452c835d02ae0f5c5de437f86fe1d421cfd049189a1004382916a8413082460a439787f2158c882432b8b7a0e7c17f431d81be0444912897c8503312c140817d18b90a06625831d1882)))) (q (q (ReplayFast.packedGroup 6 0x10342908d01037e0ae429288d91fea21e426988491c46164215cc58b0b1a134c21e804c8527092c16683b514ce3a3444b8891070a48ba13bc46504960b341a8881310f61412109c9b10886265a077c56901dd080e22c8942840322ec22c918d1d8209da0fbc60300f62512077c5630cd9007632e837501de442400e818103ee040415c41f784aa4b6a00ec37501de007418781f71fc20ae200ec72101de197498882db03ee080c463801d1dd6136c35c401d8632197407791090a424bfc00e820113c622844f54201840203bc97f831905b6080c32e91090a4200749cb863f25020774109829307b6149c4fa4293a6be03f401184d51411084e2c9891713a2282c502909d0d8e1c7c36f82d32599007600e865d01de4bfc884852106320b6c0ee8203084a0e7c109855b110e21d4445886b05250b761ed8fe313e90a4e07782db0406231c0ee865d26220c6497f87210de21ae423082dd1e6e476200ec65d040203bc97f91090a420c641ba82db03ba080c212839f0426156c44588830e420d0c4f6801d0c7e4d5c4f74213873e197410080ef25fe4c44884852106320dd416d81dd0406109438482930da20b9439084430892111c38386f10686247449089ed0d16007498789ef0bd6335c6bc8c9f001a0454109904a803b0f4c00e82bb20fd0ede3638ddf09050e7e32e820101de4bfc884852106320b6c0ee8203084a0e7c1db4425922e27ac50c939914450e7e221839e876f03bc32e91090a424bfc18c82db0406231c98882010e421bc435c8461084a27ac1db8643143210345578f36884b03bc101831925fe08041cf82dd09aa282495f8a1085bb080432180ef03ee4bfc36883750e420b741ed43b7922e27ac1da8a22873f25f426a89e285bb3cdc4698f0b012e22142af81b3090a0ae216dc0ef06ea3a7c16e82db05710a4e077837503fa0a4c1a0830e852703bc32e910903fa0dd40c0825305250e760c08e9e86330dd44cd42b980fe41ea077d37b01dd06ee48b8a23200a27aa077c375133606ec1ba80ef0a4223149e7928512d903be0dd82010cc6246428f89a70572286c1ba8e930da6080433189190a3e28644f2825308860f6c390907b11ea16dc0fc807f01de282426a88211bdd03be24686e501de15c42a18ce71986322407b935518890ae612982010cc6246428f83db134e1b2c50c89e508860dd432e839f10ba3fbc504907b081228f41db85e9211628720ddc20106ea19749ac8761133606ec15c897d133a27f42c986c913f6270c166840d063240244fa431993860b344fd8443091a242c94b89ff066a198436e839d0ffe202417890e106610ae60dd837513364d643b084f9040248dc15c89b1132e26cc2068443257e0edc920890b13690ae61ba899b037648dc32e825304020ae421289bf13a6190c221839f01fa14ac40f885d0552117215cc1bb06ea197412982b9051a0c6415042b98cba0dd410093590ec23cec4cd81bb05720b3491b84650e3a0aa429b89ed066a241c40e876320be18c64738623921627ba29bc2a90402198c1ba82650886188c04b8b39188a305c29b46238886190c20684271086212c74388bf252a4cfa15cc2cd246e1194129871d04ca288c4f58593124e0ed4206885d10f21fa424184890a0a236436c8495027a149450590f70a560ae431182931a9a05ec17581a91a1236da311ca23076a077480586099672310a295c25320fe0a3404b81dd201506ee1ba899b26b21d843a181bb084a26c41ba93590ec2266c36584650cba1c7430482a9059a0cd41bd838d103a206c82f86230a5628920ddc74308ca0dd432e899b0e3a06ec4df8997059a1b2c30482a9066a0dec1c6881d1036417c31189ef0a571b64295460984a60a3415089991d3506ee10084430c861d0c23281ff06ea197479d825313364d643b0907b11ea18243188293037607e403f463189f2025c0bd816f11a6149492081a918b64dfc08682bb173518261ba93590ec241ec47a82010886190c206846504a6197479d899b09f2198c39086cb0b6e07740fc807f0376025c915817b084e234c5cd88470a4a0ccc37887070c621ff4a158fe9124a2f220ddc37526b21d84366907b11ea08042218643081a1974390907f03763fa41d3924f0846210c78586eb11b106ee30486ed057606ec24248f58402198c1ba865d11e91d0e1ba865d04a6266c9ac87610402198c4ce907b082e1d0c47acbeb1fd22bc45c2907e8e870dd44cd93590ec227ec100897d0886190c206865d1e76198c13285b7188a07e459c842717ee210c915817b1e162e6c7f186f10e1213b44fa45b786ea197479d93591dc20a4c38381811a9d12162a180ef030d117622192bf009a40d42aa8b48884b0dd432e899b1386274400c8742876f17ac51e439d910621243218427073a19ba07fc0ff10d10e7604b82a920fd0b9e16587e884030dd4537820112064e3c51342598d4210c4266420192060dd44cd8a0108ba080423288f5073a0b9c22e820106ea27c443c865d081a3fd47ef84d304b2095437284ec873b0b9c22e820113e23fd426a8a1485cf1174100839d05ce3a544f8439d942a1b94516852b1462165422e8a2d040227c446c887726f6275c16986dd205a26dc82492e1073a41ea173c45d04020dd44f88a2d26b2135432e8425136e236443b84d50e3a1b2c75190ab074e) (ReplayFast.packedGroup 6 0xc489880610f72215c227866703da3a32147c9d912de0b341808897092a49ca052c5a3011217141da8649081a007c0e486c911da23c414780a5131d0a3e04481c9003e168c2e2820b0d921b343b08521120226340df85eb0572262c292888e8417082c4c3828f059e13e44c18be317950b3e36685e90dca422c4c585eb131a296c3af82af80161c32105c64903d603f414989d081130224105428f9302263c3ae8986843f192439593a111ba236c09e884910b6087a105c1c912fe2784232801f0bd21b242c9871d041627cc52f89f10bd627bc8c186df2116278a105c97f039207ac364820a8113072436480891302133c50181eb041731dc7344089803e072404488ed11e209e44c7820b11e223b41da8649081a1b242d192d1200a39f443c887703d20fcc424885b0852108c18c80bf0efe3dcc04d808514be347ca03420b8112072400f88ed11e209e44c7836d0c92168c09e913904160a3c07e91b11aa10a3e47688f104f2263c1b683b508ca192420685e90d92168c2c9871d051e10a4423884310b63c2c81a848311b20ba4292902d091e1b644c190f70c16379c5fa898702f61554688428f91da23c413c898f06da0ed4324840d0d92168c2c9871d051e013421188471086216c785903511b20ba4292902d091e1b644c190f70c110a3e04181e9068e1b241f880bf01361e3c3c587830f720cfc07b831910c2200c17882d1028509e61da8649081a1b24052c72b2742237446d886b1092216c84e84291d620c640f4808307e202fc7c6408983921b240f58a671136200c865401f8112007c31f81c90d92029444888d5211225fc0a8c01d0e5627ca052c089039209e44df89e108ca1b242d185930e3a0b2c8bf87d113c61b744f783d31dfe0f141d2828f029e0864017815101490a3e7ab897e84f3278423286c90b261c7416687d10dbe1b743184089803e072436485930e3a1034044846512560ed48088ec31cb228f453988911132110c785885f25a240d404180f5276e09e424984950f9e1f4416682cf26e625344b788eb122509e604481c9003e11947618a730d92103451e844307de396444c885f0632079e27392f510cd022600f81c90b46034c0f389ff011227d43308a030cc6358c21e844313f6246c29981bf094502263308a03125a24c4206863f0d92164c23386db26de2a347af8f9f194a1a640f183ab05a202249b941e78b46034c501871d121627d423391110ec6236a00fc1c90d92007c4be864903ce280c548872b11ba21ac94985af03ba078c0f483ab12fa1cac46a8e871e16236c3fe88dd109228044c08657125a24c415e826d1386094c985828d012e05e40c293cb087a437c637827906f21c1c4134279859a47841a7824f027e1dc43b687a90fe609e468280c5056d09e69298d8905e109b61b5927a83cf007c2d180d3899e00742e2401f803e079c4f881c909f209b406989f284db27c432a82af1206162413c401f83ce27c40e489eb04da134c26a89e3003e11fc54689f3003a297c13cc97f06be26fa00fc1c90dca007c36484f9051e27cc2918a9112fe191c39588dd11aa21ac785854b1dd616c472f8dff175613b40ee84090d5a09e412a930a851f007452f897f0daa26fa136c1e713e2007c4f5891d124211940e486c904da27cc7b2936f151a3cac46588db03d20ecc443885b0ab6121c06180f70f1909b648e892108ca1b2400e897f0c9607ac84483b71122226444d83b3075a3c2c3bc885f0fe213fc2438625082203dc07a855d0ab6030c226878d10a621443b78f73059e1e1c923822104d9007e4f581c90b46149429389e319a20b6c187801d12fe07ac3af8a5f003e25744df401f803a195452d801f051e002c8c48cfa861f27ac4f9852713c61194364871d1eca236c79690a513dd0b6e4f5852713c61194364871d09a6155479689ef05b627cc7b290a511b50b6e3af894b14b6007c0c1937883cf11940e486c90b261c7420690111d8639645398a3d112222641f785531e16217c96890350632020c07a81e710da1efc27384952852050a109c2af0b0d07b6125814283cf02fc42a844e8393168c4cb8909120a267420683b5246e11941098551061e14940e490111cb229cc51e80bf1122226426983ef087a3c2c42f92d1206a0c6404188010f5221543c88f190136087413281e7041a113c132821d0cc60ab425193931a86458469f41c9932e084c4ce81c90b4648dc46e86491dfa0b6c4dc41c98bd2267432483b5081a21ac424909d0846426411580bf07e207b4042826721d607220f6c99d076a19244249099081a108c05f843d0aa2168c91b89051212347c4db879703da26e44d4831988ca0ed481a812109050c3e324899d076a1034482890911b23b0c7fa939910f221dc43d85e904560fcc424885b11be108c84c9035087a02fc090877f0faa072468f89b703da3d944dc41ed855e195434241c98392099c0f64213933a265c4d8821309a6135418789a50a4a1b9476192bf0bd226dc82289b90d9a1d7c3864213932e26c423285a3246e0134539843d042617a43ae89b7137219543af8684861f265c4ce89b10b4648dc1da840d09a613544d286e5061e154c3ae84df137217a4366908b0e1a26d43af85eb136d0c3e2d189b1133a13544d286e521ee265c1da84f91c4e4afc29189b70ebe38b216dc99d076a)) (q (ReplayFast.packedGroup 6 0x8c36483b5003e02240378085091203d45c3801d0c92103400d85e90b261c7404d804d007a422c16586e30bbe285c1e3917f0ec61b7c448884310ee1fa484e909925a20e640f1808326e50136044806f00460724232804d25a204f47ff86b105921aa446c86c9076a007c042848309a62e1c1b585e90b46456c386875d1eca3e7c23e8495078a087c34d8de70afa253204dc1c90d92008c00f808900de02145c3801d04ca28cc4b182788133119401181c90d920ed400f808900de0214244836b04ae007420685930e3a17ac36e809910d63f7c84e865705d228d481688db20710266364859305cd02161b5801d076a192423285e90d92164c38e885d10b2216c43588491e16236c84e909925a2077404b813d05163ffc73282c90d621f4414d85e10dba3bf4519406f80460724044801d0036276400f890f04ca244c13c404d8b4621ec46f84ac8047022400f81c9004616ac2d2801d13e61b2407f4023803626fc044801f03921b24011885b11b60544323809880471b2400e89f30c8e0c2400e89f30c8e0dac23286c9091203d424182570e4e247449082650bd2164c27c81e305d21cac46d902d0db20134204841100461e2c35d80a113e217ac4f785df249e379c5fa852302f606aa026c01d13e6191c39588d51e16236c1b584d308ca168c2c9871d09f24aa427f813d0a4a123c73289e321ee253c6f381990356148a011c40f08221da200dc089003e072436480230b4e006c46a81510036235442c8843003e008c2d581c903d2169c01a82cd0112099436485a3081a12b404e846521320c642418423017e0fcc01e877f1ee647b404d8085102900f600e896e8037007c01185ab0392078c2d38035011209942d18f0b014a103400d8931007a0274256806f1e6e237409f814108d203da01ec01b1262072400f80890046029474385ab03c6169c01a82cd04ca1b242d185930e3a013401e87d108d211ac27d809d081a0b34256835111ba093c07bc8490ede108c214878f017e026a01ec931081a3c2c34b809d095a141446e813f02822124211842907e202fc01e91ec809b006c49881c9003e022401180a5081a3c2c2d581e30b4e00d416682650d92168c2c9871d08ce02743e884ad093a141446e87cd027e0504424876f084610a43c780bf23d9006e0e4801f0112008c052840d1e1616ac0f185a7006a0b3413286c90b46164c38e846511b24b443e8813f028207b400d849d092a1f34026848310ba216c42488db213212b405f91ed12de46da00dc1ed0392007c0448023014a3c2c9688141027e0b3436485930e3a11943e8840d0b56078c2d3803504ca168c00d804d09060fc442e885b1092236c84c84ad017e47b44b7803d8f1e208c3b787cd0b9a0f3a00dc1c9003e0b3401185a70b5602240528f0b11b21b242c9871d08ca1f440f686d925a20504292840d04ca17a42d184f909a603dc2118847109a212442d877b11ba40d425680f305d6285c87b801b0a4628a46468555007a422c0bc8393255e45c4600401b837e4e1400d9415057103de00f83f303920b3436481e701ee0c64093886110060bc20f3c55303cd07b600e8088814b007416686c90b261c744f084650fa21b644908e870b56078c2d380350b4613e44f9872b11b6216c244848301ee03d41f980a50c4a103c2088351002613f443886df13c6139c2a5855121ee148c71340a5859a1c74232872b11b63c2c2f48e5f091e278c38e90a5211627ba011c1c901121b240118619014a00744f980ff98ee1caa052c0a51e16008c126824f0c4a18640e482cd0112099436485a301fe24c4496809d095a237446d886b0ffa16cc17982ef0756047c0f680db81b6036428241ed8ee247ca07fc5930e3a11941da80fd200a427480593990fa20edc44c84951096217c2118319017e03fc67e40238b46008c232897d041623540f6420b804611944be8649125a24c4235846903920b3436485a31d0e02749de872b06a2236c0a087fd208e0bcc08f80fb0f461da418f87868047072416686c90b261c7405280230fa1029604485a311222354052909d03db12b404e40a58e62026600e89f28047072416680890d923a1c011801d13e6191c1a5872b11b60c8c3fe904680471b6400f85a30b261c7420686491156172c04c809d076a03f484e900b2732008c44c83f3092a212c21180bf0cca107204ec0d314050266324840d03923c2c166801f0bd21b242d184ad0a0a295446e88db027e050443587fd213a16cc17982ef126227fc1d5811f01f617843d1820f0f121da2044c01f03921b242d185930e3a02242e284650132248448e897f137e192c0f582cd049607b413b8fbd276a09c4117820b014a027407b878f05e62cf43ff87f9027e21ac74387d10b6649ac1d6876f06521e1a13bc2cd03d6119436482768417092c16681eb0c96119436487830f1e082c13882778fda1fac3fe85031d0e0bbc191926a84270eb43b4420b814a02720f6c46507e60fb41db40a58106104413b40998b4602242e28465003e072436485930e3a103432483b50416154405281eb12ce299c80593990046224444c803101321494269884b10be108c18c843d051e0b3c0f6843d1226084c125866511550b3e2fa821283db299c44c885f206a03d436483190c9210341da884b084611940f5802307e6402c04c90050106) (q (ReplayFast.packedGroup 6 0x4bc02e8e73156e2b3c0278e1b14c90176567800116a6165424684b916ae0f8428488370f860172056c00116a60f842ca850910462b3c4328a6480bb013c13c400182a22c640008b670336069410a8ace8003049c0008b5b00ba2d7c2a983ef009e165c9068493106e219c273405d82a22c6451b812f00ba2b3c0568ab701b62a1418e8276815b00045ad859701ce3604028848d14ca2d5c92191410159036e02e8acf01b62992093d24f16ad036e0008b5b02a22c643a3824280bb00045ad85990b2e16540c98ab714ca21fc020808716ae02b4028879901aa037c3b68033150900060a88b1907fa00045af8127159e362c0c9821d156e299405b808701561e6c41187d70fc6036c5828237046608e459a8aed16d2087c02e909b1509049e0008b5f025e28dc1388ecf02a22c64060800116be165425d8b6d0e121c145b48c230bbe0554093400187fa09fc000803300622a145228129019601a2000c00116d20fcc0a88b19045e07c456780c1051e2d5c2188b670aaa013c5328041240900060f88acf02a22c6451b828b00022c140ea8b5704420a3c1168227166a2bb40e78fd912be19fa110ca370b2a00cc01a815504422a1457685d9005a0cac879428f808e030402785970b2a1dd441b83cd0926090e5b381a50429088601a824283ab0e6c89781d480030884000428b82a22c640f88acf0182013c51b805f07ca2d5c1cd8431225e2d9c2aa81d5160a036c3ef888083ab176c0ea861084ff054458c81f1159e09fc5b4824504ed09fe10e83f300022c1411b827787162cd2000c0c1009e0004532421587122d3a000c0450b32165410a87df0fc61dd43cd80010155082e043876883e30ff46c580cf03262adc10e812b02a22c642cc859514ca02dc85e879b0fc620ec10a8b05046e2f9c59a820b16d105460a883fd01a2095c59a81f1159e04ac9a08b05063e06645a742718222167c5b641f182a2095c59a81f121362a1413b8b5f0af2360410e823b156e09c4576427782a2095c0d98b6309a619b4578829f0e2907c60a88257166a091c5af81f10aa20a7c5b64247825e15e4049821d04762da41238aec84af090412b41f182a20ff40f8848d04ee0a2c1f9827f16d10a2e02784e684ff2a14027805f07ca2d5c60f8aed043e1f543e28279a606299213bc4d302a20ff40f88a85091a21bc43387db105a20dc1058b6904ee017c1f2827884ef2a140d985970b2a09dc1e6805704f32d5c10f839b0487439c57641f1891a03440278129128e024c0348b3516d2087411d8aed048e2d7c1f9844b041505460f8824302a212345678b5b16be15641f780c304ef2d7c0b38ace82a32994020909b150a00cc0f88acf16b6090c5af855907de030c0a88b35009e44cc0278a3721da1e0c5b4822904462bb413f8b04848707c45678151166a2d6c51b812f07fe09dc5b482430a5e29940648a4504f215bc08842798b2e123425c8b57265645049214277825e030c02785990b2e08c41f8827715da08ec03480c914ca2914020803122620204093876901aa044213bc231006a049c6c0909b156e2a14138c7ab043d07c60a88b350b2a164c0f88b5f07fe23cc25b814116d232cc11d8b0515da091c84d8a8505d63f92123c0350b2a164c02e81270a5a20fa0f8c0cd0256054459a85990b2a07c49a08069160a08741218b690416440c44f41f18b2e10041fa8b6916ae082c44f8837241a066c5b3415196b6165c2ca812d0482091c4948b7b26262da41ff8b5703e22b3c0c98151156d07c61208b7b07be16642cb85950b2609c4542909b091a3b441e682e5060a20e457687d5045607c2138cb5f16b61564061804704822dec1ef804f0b2e16540198271148a0f2c69588370cc61dd4115922b15d909c65af8b5b0ab230fc532424796b6013c06680c9159e2994522827716be0fbc138824684ef0204096804f146e165c2ca8b4116ce068425a8ab7022221fc0158b5722924e52138c05f019229145328081019a2b3c5ad855904e230fc5424271946e165c2ca909b091a3b4436882f90aee2d5c1e6914124b1095e1fe80d116f508d61f581ec843f16642c982eb03e1082e2ca859304620fcc2fb41ed8b2e164c23f83ba83d302e453241e7966a078e3858b688393100c87c415190fe29920a0c235096d049e25c8b57008e013c02e83e724c104661c38b348227030c0608b5b163208d4491405d8b2e165424684b916ae0f9c1e6405ba1e600b487340558442089458c88f316d1014e0618672809f013c5678117153e04745428123166a04945af8113146e0c72027c04f03262a7c08a81611509013e02a805d0b2e2adc0278b35024e047c08c8b5f150a2a7c84d848d0972299417e8b56809f2adc07a8a8502422d7c06c8053009e16642cb805b113e1da40438a6480b71c2c5b4805d00b603fe2ca85930bed03de2cc859305ca0c140f88aec81eb05dc5b140db8b32165410a40a58ce20b1a050c01b13f9026e19f81b5071d026685c81f08113030c8fc408581ba489a037c475005d01364e9900f13b100f615e82532615007e485898a8037008c4be801b1386022400f81c90596133c5018649081a24c436483350ff640e446e88db11aa238442487fd1e161dec17791a701b607740f4842908460fc405f803d1402199c9188392807b025c12b86570e31008e04c81c908ca) (ReplayFast.packedGroup 6 0x198c827403b847612da009c4030b024302000c001153e010454280d7009e2d7c0098b530b2a00ec093404f94ca165c2cc8001153e010454280d700ae010c0278a450102027a027c05100262d4c8e08027009e0ff41e28e910cb62fac51b81e121e1013e028801316a63a4413280cb00822a140008a9f21862bb402787d90f5200341758b3502722332027c041150a16642c98a5d22962c1475a8b348083004c5a9805107fa01740998041148a032c8e083c500d200ac90b92b100aa3132020c01316a6017409980510082013c58c809316d20f9c7678b56809f01040098b53009e2da41f38126809f01ac3cf804e80d701ac0098b5300ba015c02883fd00022a7c02185990b2e1f6c02a80cf159e2994040804f0f361dbc06a92b101ee09da027d23914c90106035805d00ae000454f8043009e01b458c80bd0f0220b404c804116d1026603580fe80db0174099801316a601441fe8001153e00540689341015901ae0098b5300ba04cc028821d12462c64116822f044e2cd45b48aed0b7a372202ec05100262d4c0008a9f16be01ac5b18ecf16ae0f9402e817710822b3c3db8c9b00d901ae0288001153e125c24c8b6708622d5a028c05100af00cc01880571509014604c8b5b00022a7c5328051150a035c0358081148a05bc5b1409996b6000454f8ab701ba2994043806b8172000454f80430b32165c7f6405d8b2e165424c83cc8027165c2c9801300d62d7c1f5823507722a1404c805c813f1db457e4099802601ac5af8235150a2d8c0bb8acf00022a7c0b58ab701ba165401d8b57086229945b38497157901ae04f8b5b0806026456781370b023f3427b8b6314b60594035409981322cd43848b6c8133027c5ad838b01322c6204fc013006e000454f8043009e165c2ca859307d20ee42108b63148a027c59a817b159e030c5b6870516d208c4896409f8b2e164c00983e9077210845228b63013e05ec567409f83c6030c2cb859300260fa41dc8421148a00dc1d38001153e010c02785950bd244b4112822f04562c1458c80f115d902661e08b6c80db05ac55b405d96b6108402bca4503022d8a020c70516d9004e41588351ef21eb400983df07d60fa41f68b5f16b62da40208a8500aa032c5329239148901560008a9f02662324072404180022a7c00683350e162cd2009c041159e000454f801316be015c542813300aa0304061811316322d6c58280150131015601b883500262d7c0008a9f0086013c030805d00aa2c6202ec001153e010c0278835006e018410e801316be015c542813312462d6c532801316be015c5428133105e1e3c4158837006e01745ab80f5019201b4522405d8b2e16541e54057806e20d40098b5f105620dc0008a9f0086013c2cc85970b2a035c3b4805700c201545328b1901022914064805d166a153c1fc83cb16ad01760008a9f04460c84582829b169d015e0208acf106a1eb441987db00022a7c02b80c10176030c58c8a4516b600540068b3505ca087c13e8aec80ab08b411781e68027010456788350f5a000454f8013150a035c23f9252802700dc4158013156e01460b58b628027000454f80430b32165c0094041905600dc02e804116be11fc0288a848083036c417878f106a20ac01b8001153e010c02785990b2e039c5ad8041016203340638061163229945228055045a089c04f8081160a2cd457682650ed20c2c06b8a848083039c5ad813701b620ac41b803700022a7c07a8b5701da01045b340f5906a000454f8043009e3e3c10e81e900c1039e09b883301b620b40008a9f0b2a164c067840300d208742fb8b6912b2039694180ac81b7000454f83eb07d20fb45af8b5b16d204dc067840512b202b65828099864a2cd202ec8350f5a000454f805d01ca2a1202ec82b006e01460008a9f008616642cb817302c2291455b808301ba1da2020c001153e010c2cc8597032e2adc009ca6501ba082a000c001150a03d4028400180a2064c55b812b00022d4c01b85990b2e03645328041010e1da43b6882b0f3208d45af8b630026072492d8b5a802700045a98597006e01440c98ab701b229940208599010e1da4415823516be004c4208595091a12e43e58b5680a300045a980370b32165c5678099150a01445b381a114ca2adc02080b5010e03643b6879921790146028805d159e28dc2aa8b5f16da04bc2cf811080a30264542805d159e00045a98595091a043c0568b670aae15545ad8b5f16da01445ab804707c2142441b83c10e0a2c645b4822f22c902b604c8a8500022d4c0278593096a06842608b5f156e2d5c23f80d9064d0266567800116a6165484d848d01322d9c25a81a109822d7c5328ab716ae0fac05a850910463afa04cd09b091a037c02e8acf00022d4c01b804f146e16542ab855516b62d7c5b68b6300a248942578b570b3a3b443828181008e0f842848b3505fe291441b8247176602ec3ba405d81322adc0cf8b4f00ba2a1484d80db091a02b45ab405d94ca00045a9805d16be0fac567804f03da20a43e29302813300045a9805d16be0fac5678099150a11fc0f6911921c9026604c8a6481b7426c5678a371da21b442bb82f90231026684d848d00022d4c02e8b5f07d62b3c01b804f146e16642cb8593008202d476882e50da20bf45ab84c5097e15dc17f82f915da2cd4114809880bb))))) (q (q (q (ReplayFast.packedGroup 6 0xc464880071996010c118806d07ce02b2023ce0102de2fec7028165008e37b47678de902de2fec68e80bb080607249b38dc300aa381c02bc38b15e2016202acdc3006232440038ccb00860fb4118806c808f347405d80071996100c0188c9101ae0454019849f239a1ed49b38dc31f961dcc5788e068063015402b803101de3802018cd1d00ae1494031804719d638040c08bfb011237f47e8809f000e332c0188499015b10c46f64031810602ec01880071996045c0218c9b21aa1ec43da84f91ee63c648f782650556148c6cb8a5b1e49022604180bb0062001c66580dd1bfa045c0218917109e495c48a81b90922135c04487c3240a37a43dc841f075205140a1876909fe092c169821103be0732044cdfd000e332c246849900a637b2031c05700c6158c70040638266001c6658d1d022e018c700816b030233ac5fd80bb122a06e424687c522a607247b98de91f0e37d2031ce011a3a02040998057000e332c08b8b73072e37b403184f722a607241ef84071bd237d470381591aa602246e1838b070e365c6f28325053635c2031cd1d000e332c0b58ceb00ae04cc1cb8ded022e123464d87b5030220f45fd808321aa13e42918e9324222cac6f440579a3a001c6658e0500ae15442ab85551bea38046fe840302d604cc27b8ceb091a2af462540579a3a381402b8e01000e332c08b804302d633ac0c08bfb006202ec48a81b91d4e12343e387c91bda018c3c180071996010c5b980611c0e08c418b8dc31aa6022614a912a80c7018470383ed07e237a47678df480c3001c665870b1d82018a02ec3251bca25dc6b84057800e329c6fe8d1d000e332c08b81c7193633ac023c16b1c01001e023909b011232440038d1d00ba37f4092806100ae312c981876b1d99022600380878102347202ec061008e001c02e8d1c80c3011c0038d1d015a01847024057808e001c68e80ad1c0a015c030c5570aaa37d47008dfd025e072202bc0071a3a015c6fe804700bb360406a80e480af001c68e812509a6011c0568e0521364b9c0298ded07ca124c5e7886710da20dc42a83cf07920e548e0805d1be9014e4718e5d21ba466c961404796e6011c02b8ded098a12fc030805325ce3b4406f86d10b3a1c42029c0ad1c0a001c68e80471bfa1554029891680c3021c02bc0071a3a011c6fe8125015a38142aa848d07ca139c433883716560f246f4839500ae12340238dfd07ca001c68e8125015a38142aa84e710ce20dc1e783c9072a2cac6f4886d10aa01760618089089e17c49338e06808f12e46f684af0976014c24680071a3a02b4702805d01aa02c42ab8df51c02020402383e707c2381c6f486ff0b6a1cfc291814d274d011e09780071a3a011c703870b01263f22023c403008e04bc0038d1d16e601846e1831d002a324402c822f22ca3a647bc80ab189501861188047000e3474030838b1082365c1e780d12682173c6b840b1800e347405880e599d6386c62540b1800e34746258e0102d605bc3ca405d96e600cc01a80b11921014e0038d1d00ba324408e80ad01da163c25c8ded1bea12340038d1d015a381402987c3106e042c072924280bb03b46fa80ad000e163c25c8ded07c6011c25784bb1a3a030c2c6855116e6037c2ce8ed10302370c17f8bfb01aa354c018805c81db001c05680c71275035609780071a3a2dcc091811d1b860c7464840c78ae6380202bd1c11be9004606183ef02cd001e0c98ceb002237f40568e05000e312c02a8c910066048470080571bea039c64880d91bfa048407d87a7018e03545fd40e7a5ce2fac927843a81ab1e6c91c4087a49e37b202bc55307de02e485e817b0f361e845fd878310ae2ce410e844f04ca0ab433193931b2d00460df80e70806362c0c98ceb01aa12e4246812b0332379402b8c4b010e033c2018ded01da016405b80ab00221e6c1f387a71c0e256411f8dc3240e354a076c2412682370c18f8d70802300cc6258087043a011c05582fd0f3600443c1811f1b86091411b8e070fce35c2073c19319d6035425c8ded091a37d41f18c4b0172465417e80e59bd20e548d940db82f62fea06ac0ad1db5031e0bd8e00815b066c05640bda49e4b9a056cd1d010202f40638dfd1fa2027c05681a1034a33ac6f2812d024a001c62583891b2e090412b80d101262dec6f48e0707ee00dc85e879b060626ac6b8822b12a2354a063c1a119d604bc68e8c4b018e324408e80d9015a06946f283891b2e00546fa925b0f361e9c07c82e51ff502f605e8d1d034233ac6258e1b023a426c64840c7a13602f668e8081091a12d426084c31bfa37b4092804707ca02f46488033018e370c06d80d5185e1384434833d23b9036e6fe83e5008e347409285511fa23f2c6e18c91006637f457880d11c0e08c43c09097105a4b9c93f92d90b46198c2fd40d5978e4b9a063c0bd192212d46fe84c11bda0f9468e848d010206840d28ceb1bca059c06c83891fa2365c12b92e709c902f626184bd16e6037c2ce80ac8163354c17f8ed0815b069462c409f87ca15546f684311c0902662e9858a810302d4625406d9a3a370c09180330efe1e940978ccb001a0cd46e1406b80d615ac6fa83f10e16381a035c13909ee12c43858ded07ce381a02ec2292409015e648805582ee3802028cdf51c02013c0b28cea809f1e7492d8c4a8083) (ReplayFast.packedGroup 6 0x134792900f02e206140c181950373110c4df4195980e32746779221010603646e941818ea6099417282b102eb01647298ffb086505760ae8d8c82df00740268a5b0ebe181c54a81f50016446c1ff8d28809317ac72c88930091059e00e898082cb133c4e1415985620e4a026c761269a14840b2816702b2119447c84f926c61d84394937d0cba042c00d923711d606fc0268a110a72162c2c6854d0cbe085c143416ba70a02ca0b3d3850ec202ca0b2c8f926c6034a0b1cbf11b9505768c49163184d05663b0851511d6273c9b18a1b0ec200749b081bf130a269c0f5895d1202287c158835c82ab07e418686a92269054612f802e829f103423286c316ea1cac09e88dd11b6212442d84271152121a0a0c5590aae389491d8c0a82634e343a986e8825b1b9447d412b97b236d41c48d7c825300644be41278e121632091c6d102c500ce034834507be0b94019411f8da20bd428b4119843200ba071c16901c5044e08081868217262400d898482133f8c293887280c707ac03140ff821e24e415184b9098a097c27640b389d602ca07ec115006503e66568cbf196d03de12091368067010c0198a3a81eb05d400340f1943e006c51640ef8eae0f12076c96d27ea0282073c5670ecd03963718e9a81c705ac17640e18a1a148a06fc13101c1036e2e9859081af006c4f640d5837e189a063c2c3265902f69c2876509ea13cc2b185730ac21a342ff83dc817306ac2c640b3837e02c629a8098815b15cc2bd85d2813f0ddc00340919b3a372c1c58d22811f032c46640898d5230a2043c6d103ed0086316802081031b94492407d8e4e10aa036c6b706b101ae048808e80c7192407e4061829e2e6202fc4b30e2d01762df820c80b71bec31d4055828e05240174053945e006c510405186c61aa435888f30e1d011e63a8046809f1aac35a84ca808f35cc63a8ccd064a3712018c6e500161c42006c5650629001e0038087000e38040bd8bfb0166312a003c00d1bfa001c66580311922035c0238c4b009e3f44700805109aa05ec5fd90d7091501460038ccb0062324406b811501f6003402787a9008e01447e8404f989600346fe8007199600c4648804f00a637b424c80e280a700340038ccb006232442188ca701ce4382027c047001a37f40188c91000e332c26c84dd21c1011e0068dfd009e37b41f280311922011c0038ccb01ae2922027c00d0062011c05e8007199600c48708c90808f00346fe8007199600c464880d70086329c24c8ded008e013c90a84311be9013e0038ccb0062324406b8115008e03ec3d68871001a37f402f84e8808f00346fe8007199612646f6848d0062014c973400d800e332c0188c9101ae04545b88001002e15440238d1d0102013c76681b90f861f143d787a5117a003423186cb05960cdc8bf8dc30ff21c2c177822b1c0d013e00b80471a3a02042a88007199600c464881150066010c902804f018e37d2027c017008e34740408551000e332c0188c91022a0f8c1f88ded1c0e06e43e187af117a12340304047837e005e0038ccb009e381402e8ceb002e011c6fa80311922035c08a805b1a3a03ec87087a30f52127c7bc8ded07f201546e183251ae205043aa8c4a80bb00c464880071996011c6fa8017009e381402d8d1d189602e49808ded07f206546f280d7022a03ec3d4832100aa370a02dc0d70186155c766404f809e016c68e801700623244625805d19d6068c68e8017006232440038ccb1bca2f5c7ba870b1c0e08ac6a98f890a322fea02eca3921c9016e02d8017000e332c0188c9101ae0454625819719d6440485e404f809e016c00b80471bea001c66580311922035c08a80430f0a0f8c7ed8dec80b7011c6fa80b91895013e0238df51a3a030c00b8007199600c464880d7008648c41f183f107d237b47038de90962437200bc0471bea001c665803119220454021801700fa0f7c1ff83f9080e37a46f68e0708f61204700805b117a1284027805d02ca33ac0bd8bfb02ba08ac1128d5312a235c202ec0471a3a381c6f68de91bea001c665803119220454019804316e2000402e8d7112a2354c115815918e1017608a8033008608944ab8c710f4a056434f800c80b7381c6fa8007199600c4648811500661ec43da87a5009e349474e87731ae2354c6e181cf001a0b94104404f818602fc06d8d1c802f011c6fa8007199600c464880d7022a013c860848d02121ed402a8017215101560038ccb0062324408a8033008612ac38580591c0e03141f889bc802f0b940038ccb0062324408a80330086370c7d2803b00b203141168f19002e0fc46f4805b1c0d013e700804f19d634740b78bfb00aa01747ba81a31bc901760238df5000e332c0188c9101ae045409c936700d60e5c2468ded02121ed42548c4a80ab011c6fa8031192238142ab8c3f1895013e0188c91008e37d40038ccb01ae045402a848d0212013c3da4055a6ce001c6658d1d1b860e1c02e4047800e332c0188c910806011c6758055189602d485e8abd0f3612343d3856d066a4d9c6e14055808e33ac7008007199600c464880d7022a34740bd8bfb0026123408487b50f3a312c05990bc808f011c8b78e00808f011c2468007199600c464880d7022a16ec0b78bfb1896435c0844047808e065c20184f726ce01547038af11f9501566e18d1d0102)) (q (ReplayFast.packedGroup 6 0x268a057c6e10ea63e8c0b78549134101de074816f136d018e001800100c61b2c232871d00ee4e3c52f8c0302de274c5158f41214a203a03bc6cb00be119438e800f1cee4e3c0788a15039e42944078f4113ae0db40ab405f80be01dc158801b01d2071c26789d280ef0ac4331801d0ea605d202fc05f0cb2198c026801d05621d4c9cd80591a1a394c7fd831080bf0004001805f0422133c4c8405f85621b4c32c8651081a119405287ff103e217443c8f370d960cd4865839303ba15547ae85c68003000c328804d081a119438e800f003a1b34000938f00be1b9410486cb041619640b7920f0596289c51285950cc2429436e81c10d3e211c0ee908d04cd017e0268a0a8003000c007938f009a0dcc52d8651081a1c745138a0b00be27441258f410002204444a8d1f0cc2288c45c8a2480bf0134372837314b6289c1d7813d25a221e4424805f144606ec68f83b504cd017e32c81f2800701340698003001e45cc4734003825601dc00788e7137e265c4b0800309a6007402689f1035a0dcc2a5805f1e4a07a4144858301ee4e4a02fcd930aaa4b8a001c00f11ce01dc4cb896113e204ac4df8373003a06b400386cd0a96065439b805f0006363c38282911b2a27bc2f589ed1dc23fa40fd924f1271017e007804d11ce152c4f88373003a1c840fb8f2503d201ac057858300be4b749718def0282311a0cac373003a44246c8862d03d104ae00788e700ee18ac4cb80ef82960eba03bc4cf05ca003c473801d00ee03bc9c78a5b0ebe002c0fa80d681df03bc9c789f081df00740d681c681a74e3c4f54077a71e26fa007c0ef00ee034c9c3812b05ca006c007412b85ca04ac9c7816f13d904ae9c78c03001e1c747f1887705ca05bc5158a5f13a60b342e189fc81a701dc17280ef001e4e3c0958195039a28b403280d2839b03bc00781951fc621dc03b84670e3a1d8a0cac0ef00ee4e3c09582e501ae003a095c12b13e2065426789be832b00740f0897e8257003c7f1887710f2007439d840d05ca119c38e80a502561b2c85281ce82570074007840d0e763f8c43c8a01014b1fbc42482e5003a110c96584230c3e19841d39213131615d48ba407780ee03bc00780a502de03e69c380e9803626ca052c0ef032a01dc007938f132e01944db4077a70e01da032c4d50a4e019203bc373091a01340528e8b2236296c6e8807721820ffc1fc84071fd203a43848ed7262103a61b9801d1a3605dc76b910880ef0654246804d014a3a2c1b98a5b1ba203a488d80ef001e135429381f10e121c1403b855d18ca221c67089f080ef04ac077800f0a4e30940d2801d009a065410e91d701f2068c39080770a520fc410a81cd07160aac39b85b90c9e2fba10ac3f1034614a400e87211b2235f439b82310b72193c5ea41f186e64c447e5862d0686044e7c78434814b0dcc52d80ef032a135405290a3043a07c41bd8de0814b0dcc52d80ef032a0294089821d087a3f42089c0ef001e149c0ca84d506e608546fc80a50346296c2338737022608741b08216843b003c26a84670a4e00742ad888b110e220c43a8f37115e25fc4f8861d2515085e00e804d23ae07c47a088131b1e21ec1588f3713e107c690c89be82270dcc00784d50a4e007402687210d660d84035840908264b744578187022621dc43e8f0b01e61b5c42d8f2f110a42ac2ad86c723ae3d044e940a581de003c293819509aa08540bb837314b606f40d98467003a15747428889110e218c43a880d1e6e22bc4bf89f10c2e18741588cdd0dbe3d0422484a7137e041c16c80a503e108561b98df6832b0654077420da70e26720cac00f003a25f42678fe310fa3cbc9c3834d1385003e0ca800f003a39dc3af8753143e26144f28a1b08860f6c7f7901d10ba1874441928a832b4e3c0078e77041a06544d3420d86e6001a0cace771436279400e8985009a0b940f58195143e110c15880591e4a3c9c6ae41959cee00744c282e51436297c4e782930b89003e00e8e770b4608341a3800f05ca08549c7898502de0652007c48d041a0d1c0078215803a39dc3af8753143e26144f2821184960ac4738877d102207744418ee10bd2472a007c659003a39dc3909311134e1b84007420d899e39dc9c389ce839f05bc0e78a3083f3111c2f9866881df07e49c780ef041739dc0268a190036288a077d38f03f203bc104c04d136103be026891702de073c07784cf13a1073e00e921281df1b2c246804d1cee281400e871f059a261c512824b0b2a1b6c3f48a270c8a073a007c00f0b8203bc90483bc83f34e3c026801d130e39dc0fc848d06e6245c502897113a200041048a230d8e197a104c04d003a261c4b889d1049625ec87a81cf809a00744c382b10fde220c7c993810bd217f40e7866a83f301341b98a5b144d07de00e8f2281d3007402680e883e330dc4b98cb882572f6409583870716361a074ce8b01d107b628588b483d30134792843683cf384470a85551a41078e097868a839f198451241cd9a2e0e2c6de4195a71e06540e6900f1d26147c0be8171039e078615881c683bf19842eb85e683ab0ccc01841cf9d26196416686cd04ca0b9450089f1143e2dfc3658a31039e2854018854b23fa316a0e7c595285907369c781cd00b20ac451641cd832a0aa40e3c335118506569c7826513ae0ac4003805913a6) (q (ReplayFast.packedGroup 6 0x39a405340b7814e1b14165833521962a940ee8cd281270b2c7a3408f86de195c8aa8fdf1435021601a8e4680b706fc860801302e605840bb83f922a64bf47a68435082e104c04286ef0df6016c45985430745021697d82e280e3198c0b2800680df1c9c0a581e3035100de0998922806b00d40d9854b13cd00d601a8d350022041c01b80cd0a96056a01bc0110236123402c803712b238fc2a980c51c9a065c62e90c519e900de00881071f6a37640ce8e40806b004408386e5091a1c5438686d1099a1a8472e8d35032e00d408d80431c9e38ac62e8cf500b20fcc01b80b701ba08bc7f54035826a3fea008c01100e23364086810f1a6a00d46ec810504c6336424681a5033e2304042403580e234d4723812500223364086848d126e48fc7fd919f1ac235ec02c8e4f006a01140608d0313ce06949f5401180e21b9466c810d0da21c347238d35024a00440378093019601646098c5d0712384c0d289e71689004669a8e47091a4fbc0088e3e80e33364087810d0336064c038848d1c8e393467a8c5d1c7e154c92d879b01ea3df4651812119f901c6372848d019e01bc08280710d4e1b3c26391a1010b391c67a8ca301b238ac97583eb09c901c638889590e1901be368860320261c42035c0d91f3a2002031c6bd08ee3b9c74f40098a8a0022026c4530405002602686fd0de21c940a681cb0c0a1bcc00481a880bf1c9403788b2806701f429e873c801300cc0048639009a05340be81770a8a072c74f81d104be01c2019c0090c7218bc0a68734801300245a3804d0de200cc28788b4806714c42a38165033a1c9433c82a28013013437881ed00be018c02686f103da15f401986f1009a07b402f800924d9017e39291db0cf20002019c7250d7e04c40b240098e0e1bf4378804d02fa1c940bb846d0de61434384834106860b9427c880b037a05ec1ef806b011e017c05f8009010a37ec6458def045e0314019400998d232a40048bd0810b125c04290a918d902fe6c78cdf010a32da02fc05f0aa602fc6c7405f9bde017c66140bf80d603142a98dfb198a322c1178032811f33245fc8e03191e364c6f980bf045e03f2026c08f009a053435e8f0480ef1c6c832404d8dfa1bc40478725009a1ae41aa815f0de6053403b817d034d000600080e681c3000407040ed800203b2029c00100a5060600093f482eb0004960416f800250520b3c0011f750596000876682bb00044b74157800228ba0a8c00112d505060008a028257000451441158002285a085c00113b103de0008a3281d300044f940d3800228d2057c001131d029e0008a20814b00041bb409f800226e204ec0010a45023e0a690b500021bc40268377011e142c000872527660272047c001013e11cc026837708ea147435e86fd0de21c94053814d0b5a023c0c4828503b608dc62d408f8002027c02685ad08e60ddc23a851d0d7a04d4047409f800201341bb87250a8e14c428785a10ecd02762d080e6811f24dc91f81da80ef0a04130831306ca106420d802f85c200ba026d1db00021bf43788725014e01340738767029a06fc0c5406b80d6331408a8c8a80d7046c6794063833a0a8a02fc5530236125c6738c7b17ed013690f814d0cee1054392851b216a11d4239825b02a101269248b15011e31ba00ec11d1c35003e000809e80071b94005808680034e3c026801d000239dc4c2800f1306059c3668003001613bc52d897f23ae2634206854b0522262c3d989890dce1c147f4924f257a10ea001c001003a39dc001896102de042a001c01d0002003c4c1801f0002007400789830dca059c001804d131a475c73b898512fe103439087b31312196403580e9005a13b2001c01d12fe1cec4c68e77130a1034026898708ca1c740858975241e1b2c16580a51316165436e87e88003003c000938f0006059473b804d122e0f6c4fa897d009225845004049881a1944125871f0562077c48589fe8007003c000938f02ca092c38f872913ea0274372816f140219141588e7707b6013448b801d12fa483c20681df13fd0006000800f099e000c3af8e770caa4c440b792ef14b601244cf8549134d0126366804900be0a4c1af88e70bd21b94157405f9cee4e3c50d40498d9a007473b8721137627144e683b50dca07ac0ae8d58800700040078e770006281c73b9173143d000e1588001099e003c73b8003138a45cc4e7400380020124007805f1cee000c3a991730302001c1b9899e8007110c73b8a090006084450d405f9cee239c8b989e4809339dc026938f1431000e0248a1d211617a4967861d11f90006001800100be018c03b80af0dca25840698a3101ee4b7c4eb40f78e3a119439082d31e82203c82f854b0d8e28b432c806b01d200ac01683d7127103a645984710dad034e15880d312d227541258f410422204468f8a2a81a7110c328840d0e3a19843d981df0cde092412588b710ea21149688427084604f404b83a701a60da483140d38e42274c8ba83a5200607ec26d88b2815f1944206871d001e284c1b98a5b142a0ac40ef824904963c4c4e4407780c6017c368800100061034232800f0ea61b8428893110cb2395429284ff205221e44419173141a283c330875080c7017c96f8c030006000400793871216272450a824b1e8220441088d1f1421017e02f8003001e018c03b80af22e6) (ReplayFast.packedGroup 6 0x5740a88f410efa2b944088e8710921fbc441881904de0e3405d833b045203a49028441028219bc30e810481e3035c1c180ae81af0e0c06b83790562190439788e10ef6235474388dd11061b444c0811d02b24bdc3618e711dea001c4c3813d0c3e18944c186e5025a00c4051870d007a0ccc2f48465102e0e3c2ab866881af0e0c1bc86d101ae260408e93a3000e23843bd838d1dea0ccc018898281af0de4169874e81831b0c9d19023215501ae208806a81373a1c738824d049e187c30c9081116e206c40282d306f61c6c19a8e810136024c865874b071a030406c8227028a1ef43e087bf0f4e1f5c3fb80fb03de0adc07881f921aa3c64022832c8033035c00c40cd819a00620b0c161003101b60368018809b013400c4125824a0062090c1210031039e0738018823b198c08e404980920062001c00300310266331809884f7259400c40018cc6000206dc66301b5035606a8018818f031c00c40bd817a0062076c66301d902b633180ac810f021c00c4201840200620c0c663030109e64ad8018800b001400c4277a70a0062138c6f9003109b613d801884cf198c674426392920062130c35b0031095e615801884a323bc00c42478d0e0062122c663182d090e2b080188473243400c42358cc64b62119cbdf003108c63148018845f2df400c422da7e60062115c663277508961ea8018844722ec00c4221a7b6006210fcb15003108769248018842f4ce400c4215a2aa0062109c5a10031084622d8018841748d400c42098b360062101cf2d003107ee7db801883ef2a5400c41f5a46600620f9cf21003107c66a5801883db1a8c00c41eb9e7a00620f4c60700310596331816483cb17fc00c41e3858200620f0c7590031077e3b2801883b71a0400c41d18cfa00620e7c6770031073632b80188397194c00c41c78c1a00620e2c66308bd070e3318e5283830af400c41bb8d0600620d6c4590031067e2298018832b115400c41938d1200620bdc685003105de3468018805f0b7c017416f8d8a09420b3c545077d04c63ad8d0081634e1405840218c720082069c75b02dd006600c9387140102ce2328076803300640988a1f01a604c40b387dd0165059e23281310166034c361871b0c1e1cb200cd1db01a602cc3ee80190aa211b42a0841502cd02ce09880b281e3118c8bf40b3816604f406986c30e5a236c0bb89d701a61b0c38d9071143e26dc0788465214a4dec4e541118222069a059c0b323b605de09b89d6816702cc0988a1e8167034c9d086c301661cb446a8f0b20ee14941bf89f08167034c00c86c30e5a23547858501138e410c4eb401982ee14ec06992b50032275c01f80b3142905de0988a2681a704c4069402393ea28240118a10816313ac058417382ae02bc0f5809e81af0d8496f814b1e0a0df413086b104ba2964393926f256a17e476f86750e720afc7d7406da6f6035c0a58f050d6214941c0837d04c24b7c164836100da29640bd817702e505ee292848d230d05de12e8a590e4e17e476f854b0cf643fa06bc13706c24b7c0a58f0506fa098403686b101ad05ce4d289830baa284206bc37d01ae0f6c91980a081af24d401e904501ad04de0a58f050d7a42d2036c65300d9033e1ab83da802f06fc00b80cf1ba21c2400b8403019e04dc757801512ca0a8200bc70902e6002c00b417382e61c2400b817902fa0b8a0b9c70921820ffc00b817902fa4bea066c0cf019a33020b0c7651bb201641c58d350386071445d8e6281c70584071405f84b6097c02f416782ca144c003415fa38210bc04e415982b214ec08e92b50a7605644bc89810d8602cc94f898282b306fc3b281ab2671049e04e82ec824b114c9bf4121858a3d62031cfe70682018a08ec181130100d604e80348237049c497410f813a2ce460941058c860d2207acf29114d039e36786a3152a2df43038fbf07fe1c3c4ca9031060d03760c4818d02460412062c40d06e22cca05fd387137d02de843897c811f1c4c004870c807b029c1ed908711ba235474380a70d8602fc05b89cf007a269c7bd8e71130a0924312808f13c902fe05380b7139e00f44d383db0d860604003836f1ef6261205bcf9b007b02dc4c2803d06d602fc0628006817f02fc05380b7130a00f44f2864d0d8a1cac46d88e10ffa1dec19a90cb071a0774154826c817f02dc4c28ffd007b037450e80a7139e0b3405f86190d8a00f49839021143e4444470877b11b6201c3fe824d049e187c05b8985127a250419a90cb0126444c1c681dd01b2047415a82b327d2286c07387d3065e0cb436f90d481cf358c54683e922ca084c91840dd814e273c16680bf0c321b1401e93072042287c88888e10ef6236c40387fd11ba2274127861f016e059c19a90cb0126444c85286dd071a0cc408e832f056a435424d87d30ba103164b68164807b02dc4c280c5066a029c36280bf0c321cac46d87fd11ba21244e78f5310360b348108663049a093c05b8985127a25041c6838f208e0bc4060822703ba036415b803d16fa1fd404b8a1b0ede102c4f240c586f23cf205fc9cf1ce2029c3628f2f11c21cb205bc0bf11b61ff413282cb066a2a9450d80b7014e287c88888e10ef62374441898505621b14172893d12820cd4865809302b2079408e8b7f143a1984a0b8b1d0bde030c902933f13c902de05b8984817f)))) (q (q (ReplayFast.packedGroup 6 0x21605c90a280cb019408a8039009e050426a846327161a9c357808f0bd207a4539815680cb04540428039022a013c0538fe31e16221443e877b1e5e21dc431880708ce149c2a880990aba10fc06181b3016e045c03240b7894a129c1e386db044203da032c10b0072019404e82ed06de3d040574065822a05440ae810b013e0dec36f83351e822ea466a838c807300e4032408589aa050201cd31d270e00e42a88165016e021205dc04f088615440088e3f020e47ac2a5826713cd02162a8809d010902de05b8039270e15440b240b780ca00e42a880a3000d02660278109014d01969c3811500ca053401c855101f501960278039270e029c032814080734e1c0958039027a03a429c9387022a1b7c085837b05a63adc05381bf009e05040698353016e026406d86cb02ae13d427981ff05763acc04f899917e6179201cd387021604ac0df837b017e034c01c8539035100e60b581150dbe3adc053814108ca0b4c0df871f009e041c0d280990072134c279802b25e20ef40ab80ef013e412405d40ef992e29b205fd387017d03a6069816a817f4a7409540b78d8e0d4a027c04f270e03a2027c04f1d6e046405f806d270e03bc0b280b681df046405f87e5009d02de08c80bf270e001c0288792809f02dc077804f023202fc9c3836706d6265c4bf816f003103be08c80bf270e0de48518f3912fe01b40948050816f4e1c08c80bf016e0de48518f3912fe01b40b28050816f4e1c05b88e10ef6047447380ef132e0cd41c682a902323b7c05f40ef823203bc05f411da70e27ac4f28119123a248446a8f0b0a0222bc2078411023a0b5416b411d8dbe4e1c4f589e50a4e18544be4119823204744738121263a0272072c36f01c9048647393870e3639b44f2897d0d86421c23288db05a6417c311411d825225f40b5803f11cd046e7949158823300fc4be40e584a607340e0828d03fa40dc09084f122fa1b4411281f103ca250c072408981120c52072c71301ca2f12088c6d10e4a041637981a881fb0d8c38a831503d209cc13840ed92163bba071c22b11d21c52070c23f18e503460c4818b050a3a42067c1cf21fd032e1da8422815b08040e38242810307047594075814a3f1a037c1891c424b7202ac87711b6421c067404f8252001a01cd06f127500be0278039017200bc1b78006807300e409a802f1ff648fc1be8eb3001d00e6017804f007202b42c5801508a2115c4a1858b027248fc38186f7016201bc75980da807306a4017805500ea279c48b804f1caa00e406580d101c2020497580df1f0a02e2070c91705da05a4975924f115900e60e282350072038c975407fa716027203ac045035101562018139005e06a403a8e01008b053404e4043808a010c65a404f86fa00bc02781db12b206a402a8eb303da08cc2f6821280ab00bc0278959035206b40cf88c903b60654271804d014a07b437a8701028e06440ec80e10a2d013e017819f043e013c0268055095604d413d923f054101565df938b25a602949c68195024d013e0d6819f02720054757822d054100be384802f0c6e1c8c027863500aa059407e83f70de21bf40048707023203b202ac3f70376013415082371d5a202c62d83d904320152017c02f00fe233c0b2814b023901fe0178105022200bc37886fd0e0e1d6c22880fd023a18cc0a4807f053a046c82c411d8b0a06a208cd2b7249e1772088c02f0e121bf438384c902224adc11e810501fa493c49988310386178a088c02f00120414076c75b01fa03b40b2407f82ca03f422886f10dfa1c1c03f843b074217841ec811880ff059407e86f10dfa0024383807f02220a842bf815501d9044647b8110805f1bc438486fd00121c1c0dd81cf009a067c0d6802f0a3644842168eaf046e177c264813518b62fcc31981118746145a017c02f033e01340e786f10e121bf4383863902220a7421d8e1f02374b0c1d04111822206ba017c25d0dfa1c2437881cf023606b40cf81bb03c2077c28d8417082600bc28b811d026a06a40eb80e105d9047675782a0823742cc26484d10c2104460d6819f026a3abc0dd82a4820b4e1c0b240fd88a2115c4a140f1825626c44c3891f1445014613282b100b2070c7fd800f06fa29641b0814b1e0a1aa40e1803100a2044206dc00f017214ec0df80f10216036c1bd8e0f001e02e4085837b015a384a078c00f017206ac7098d3527d60e1c6ec822b0a72046a06dc00f017206fc21e80db09ea4a6c29c8e73035d035e4e19297130202e4158869310360e440d986410e5e23547439287116102e607880d707060de4368837d0172059407e89791386001c36181d5111903f61be8383017203c438d80d706f20b944bc89c313922744361909f0dbe118c44687e111ba236c46a80c106660ce43f7886301e603f430f861b1f2632643e840fd836e030436182b11de22c741f8855701fa3c1a05cc37d01ae0e0c08280f1037e3adc08e843d0a7202e208ec0d7070603c41be81bf0a7224ec05f84d3035619044e1814f139d04160c089c281e3035c1c1837d0215035e1c180d701760594078805905360414095844301d1041605786451e822044441866f0c2619842f492c301ed03c61c180d701e103ee2a291a3271610542378eed04ce010423a895481e30ac405740bb81e20ac4078824b0c8a154406b838306f2) (ReplayFast.packedGroup 6 0x47bc2b6814304ca0b941a3800e805b0ed4027402b8e4a072c3a6851a80434e1c0959387000200644e89387122e1b0c015802100020394047402ba70e000400c89d100564e1c0954021a70e04ac9c3800100322744010802ba70e245c01f8a0a80434e1c0008019025627444d8874506f6008411781dd21961fe43fe8e8711b63cfa010d38702561d1400089171446006c323803d029a4f54764804f1dfa0ed407888dd038200844358fdc804f094404381e3264500160a68545000900960e681fb03e6088c0634017a6da425a009d0931da63cda006c017001a10542a293df09ee4304097934e801b005c0008015013a003400981cd1dd608e427b90c1026600940fb822f04f243ec92780d1104e068c21d4025802e00340008013039a08e4860809d009e012c00a921102ae0ed40484013801a005c04e911b0002012c012802703ee09e48d9924f22a6004c015802d044224e40c481a31ff1009e057809d009e48440138157076a30046ce82691aad009e1038ebd04b60a82012c00d002e02740278e8b2236000402580150152009c012825f23660a840fb8ebd043607941e990c102ae0ed417d8a74801b005c745911b000200340e08037015215e482e8417086900de745911b00020704054808b004e105c01b829b03e24e5421a808d037607b201bc1b1034e3f6c0098434801b005c04e8001002a014400681f7045e0ffc87d91b3249e454c01d8027086a10ec03781bb034608cc023400d8002005c04e8051002a01140068297008d00360228001002e0274745911b0086014401c8015054e3af40068013006e076c0dd808900e900361538ebd1daa005c908809d009e00e4745911b002a058c5bb800d00b60e1c5ee405b832e1d22006c0150362069c02d8fdb031e10d4052841300190146745911b025e15e482e8223086a3d3421c826101d6167c0d0819b0dde0372022c0172236010c14c8ed5008a15e400080170086446c14c9211013a013c0258045002600dc0ed81bb00de07b40d1823100a20ed40ab4051989e32546678d231c52386471380b51b410116000829b03e20a6404e804509ee43041ee813308f201ba022c2990536027401c8001038e0fe413084351e9a10e43778479033a063403780a502020e8c09140438002070200bc001017a077c0df8216802b1c240218051002e04e400080450e1600540bb8043017a1bdc04e8067048207b41a2811f0a0e0442033c00103da1c0c37b80170e16061c3528507020901460c2800680870004385801502ee090412b80670272013c97d80c902250056033800103da1c0c37b8139002e1c2c20181c9002a13dc02c855104220d0411b823d1c9e38ac69a86f30c7a010a022c0010272005c3858067008a100c0e4801509ee01642a88211068208dc11e8e4f1c5634d46c080df0087010c63c83ed18d6054a022c0670002014405e804480cf1bdc000813907fe13dc073921080a3013c97d816d000d012e1c181f48073000400c402989e6035200fc3fb03ed000600f937b000200e200fd387005206040009387015e012c085801f00a1012e0008347007101067f1804e8053000400ed387028100460838010800301049c3803d270e190400e8551037e013c39788dd109200a4246804b00ce0dbc0038001030213ac6248d171bee02d49b68f7680cf013c95a81bf270e02e49d280d680974e1c95a8029009e06fc033804b06f24e9494b4067826205aa025c02912164e1c320804f0e5e23547438f0b11b64ad40df804b069e04fc36286410e5e236c3fe88dd110621242a8809322262eb405881811d99012e4e180b313a900a69c38641009e1cbc46a8e8711b6201c29c92b5037e00a4062813d253606a41bc8107213601ac038806700961a548484067a70e019c4c8407186de02e2035c0070002062a033d387007e2672025c4670c821cbc46a871b0d8a45fa014c539256a06fc4e48f4105a64bdc738837b02b204f412481ab0352041c84d818b1c420dbc15089a5041e0cd4196401fa502021200ec01f270e01c40b2801d26f60d9c771805112ea019c76f8bfd01da260a00ed38702ca00a403880510c82007c39788d51e162374424801d0082013c0dc93d92796272459c80a30a96315c04c8c610aaa30b2014c641003e1cbc46f877911aa3c2c00e938700e20104172836f138600a45e489c920ee397c025806b018100a69c3816512f20ac402c80710146152c04c80e30051007e00e9387003e4b7c4e8401fa70e0594028801f26f6261a00fd38713a200769c3807102ca010400f8051016e02ec0c2816d02f205fc62e8cf51a6a007465140bb821e027462e40b7803e02dc9c3804f0c821cbc46e884902ca0144221915f2796269459c833518aa091462040b7a70e059403880410146152c04c809d13cd02660be80ba803f4e1c038864106de1cbc46d809913021b0c232871b26ca0b4c82f801f13050266320853f0e5d023e7bd89868083476c0a692fd1d6e01c40be804106de02e40a6930c8083228c75b91db00e205940478265029a13e404c82b5263e05f40c28183008233bc8688c0880833adc0b2814d082a01049ea81670a8a4e2c0e4825502be1a9c35e86af016e02fc386871101c2229401740bf9c22382c0f38c9308fe245a05bc14d06f24c3204cc05904ea0a0c2d4408f9d6e04dc00791db02c9)) (q (ReplayFast.packedGroup 6 0xc0068021210e236c42d86c3007e42ac9d680f3074e07dc004814b25020d9c030807d0066018a004c0010042003484388db10b61b0c9d683a703ee016c7f7804e800b001c001803b000a000400680091eca229c023821500890026000800d00121b04023821500160112004c00111aa3a1c006800b008a0734940836f00864d94738803d04921c94004851b1fc21802005c00111aa3a1c0068f4100da010a002c001001a02c410682cb066a002c86581dd045e0284023803d154a0014022400b841a00343fe88db20b5001e000800d00064c7401e854b0022134c384800b0026001c05880a1041a1cb4642822e800f0004001800d263a00f42a5801109a61c2400580130dca25a402180a505a6001c072804480270004101800d0e361b0c843846511b6216c2418487074e03cc0fb8013009601dc82f8bcd01f1004e00680210eba013a007c0671e82024a001c001003a000a003c0f522b1000e001800100420034003800b007a013c8af800f003e014421e8262801f3d9446a8f0b002d000e01080070006391c0be8171030606146978cf1194230340db803701061e640558c568007001c01c800f007a000c0098021001a00f47b288d51e16013c01580178eba02a2009c001001a0dec16980170026009200bc3c31312046c3974003800e003c001805a801f00040e581e904c609b40f98715035a250c00740038036008400680071eca23547858027005a06dc2aa81b5036623843bd88dd10920234047836f013e000c155804f1fc61d7400b40038002001c02c838d03c60ccc0018022805b00041bc838900b207ac0f1800f00060104049402780023d94470877b0d8200b41bc81eb001e1b4401382510db21b9412380930552188418d8392805b23843bd88d51e16001c1c78e81066601ac368804f00623f8c049402b89a600d4010402380021c5405681030276008c47281a51bb9008e000871503da008407e8af102ea4fba00ec0050072003c000938b08e61abc35e8545029a4bf420a93d5000a1c948d1805f27ba082401583b10542172475e8095030a0e72008c00100264c74372809d003a004401184cb099242cc23883d1037a088c0348fab047a08dc49f80cf1c3d008e000801d024a004c0cc82430169004601080b30022056a00ec021263a02744f380010026080c3728021001a39b454e803d033e06b40e8804f22d601a432681f717d2028407c801b0e661194025807711b5004e00e931d009e000400e86e50042027401680130a4a279c54e81d1021a0964389802f035d004e000801d0dca00b4006802307b6015400987fd0d221a7402480a1041a08bc36781e903ba235c38940498686040c3a04023807a4114006401f8002008400f800d1d620e9c0fb80230076011c29389108047103432690450196028a00fc00d1086212478588dd1dfa02a200ec00100f60034027864d003a07dc1d392bd249e007c01e8435081a10f45a88422803f000403d81f720624e2a00ec01d0042007c027800d00120d0c01e915f0045007e006804f0c9a0074010801f1f56012439988d51e164e2c01e8fe30eba0142024c04f0042003401d915f271600f200fc0010bd20744006864d0e5e2354785801f243e02a200fc00d276e01448af921f00790076010801f003a00b402493ef1a6a015c6ec4049803a234403f402d80f201ec405401d803e01e400e807b0686000400684450dea1c040f281ed0042013c326801907421cac23788d5007a47c4011401f977e1c547d883430002087c09a8073001a01fc0368074803b00040f6822f03ee07a4131821f0e2a2fac026805c801b000401681cb009208bc0fb81e900a607b400f817b04160ff4121823b003a4af4006805d06861c5200fc00103da07a4367822f03961b9400f870f03a60bdc8fe820480a700040248085007202247a0880f0ffa00b411781dd00a601bc86586cb0039014e000802d0396012401c808501123d0440887ef045e0774125804f0ca209ac15481e9032610f402986e5109207dc1d38993084610340384053800200e40ef802100ca003400e4049805a2664000802d045e3a6c040402d805a021c0298001000900b600080872502007401680d30042039405b402d81320074043836f005a01c4000821f043a013c2f48097202100b60008087250207b400e8089005a1ac435e88b5042500b60008099010e00b436382d30e3e0dbc368859311fe022c36f882501e63aec1a18048810f02640428593010e022c00e86c708c6197c00080b8810f1b940578099010a0074363808712d20222043c01d0dca1c7c7a082d3101e021c4c98070810f0004232905f010d02be000809900de1b24057808521961fe47438f410173006404440b7801a0192043c203010d02d63bb80fe8167000406689e681634e1c3a24065a70e0192011d387004502be9c38172807b4e1c01e4053a70e014a050d3870141006e9c3801a81534e1c16e40a7a70e30e2052d387252d028e9c39396813f4e1c4bc4099a70e055a049d387139102469c389a4811f4e1c489408da70e243a045d387022902269c3810a810f4e1c07b4085a70e02ba038d387014d01be9c3809e80d74e1c4c84067a70e260a02dd38713a501469c38a1080974e1c5154047a70e27f2022d3871301010e9c389c280774e1c4fa4037810603647b987a50f76) (q (ReplayFast.packedGroup 2 0xc00c8001001a008484388db0ffa216c46a86c30e36029c004803f08c64eb40358763074e07dc02d40098002003401080910126432c1bd868f1ef6407c0ee809b045e006c028400380020034002908711aa3a1c46e8007000600e4049800f05a60dec1a581cd042a0dbc124862500a23f7c02740038002) (ReplayFast.packedGroup 1 0x800304ee000c00080070052001400a80bd04860582003c00309ea0016001800101a9000e0008005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34942 : (runProg 6 (evenMask 217) (s34942,get4 s34942 0) p34942).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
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
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 51] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h30 h32 h46 h63 h64 h78 h79 h87 h91 h96 h102 h103 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u71 := (R u103 (R u87 (R u79 Z327 79) 87) 103)
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u117 (R u103 (R u87 Z2848 87) 103) 117)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34942 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3569,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z905,(R (R Z5785 u63 63) u106 106),Z905,Z905⟩,⟨(R u68 Z1860 68),(R Z6859 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2698,(R (R (R Z7765 u30 30) u46 46) u64 64),Z2698,Z2698⟩⟩,⟨⟨(R u1 Z176 1),Z3756,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1116,Z6122,Z1116,Z1116⟩,⟨Z2156,(R Z7117 u64 64),Z2156,Z2156⟩,Z2904⟩,⟨⟨(R u78 Z472 78),Z4293,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1325,(R Z6400 u64 64),Z1325,Z1325⟩,⟨(R Z2318 u46 46),(R Z7424 u30 30),(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u78 Z696 78),(R (R Z5156 u63 63) u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u79 Z1595 79),Z6618,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2498,Z7640,Z2498,Z2498⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3619,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z976 4),(R Z5837 u63 63),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1937,(R (R Z6916 u64 64) u71 71),Z1937,Z1937⟩,⟨(R u53 Z2731 53),Z7806,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z253 u14 14),Z3794,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R (R u87 (R Z1178 u71 71) 87) u119 119),(R Z6194 u30 30),(R (R u87 (R Z1178 u71 71) 87) u119 119),(R (R u87 (R Z1178 u71 71) 87) u119 119)⟩,⟨Z2209,(R Z7166 u64 64),Z2209,Z2209⟩,(R u121 Z2930 121)⟩,⟨⟨(R u4 Z561 4),(R (R Z4511 u63 63) u102 102),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u27 Z1347 27),Z6458,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R u78 Z2390 78),(R Z7460 u64 64),(R u78 Z2390 78),(R u78 Z2390 78)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u79 Z744 79),Z5384,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u65 Z1700 65),(R Z6674 u46 46),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7671,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3390⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3651,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),Z5978,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2042,(R (R Z6991 u64 64) u71 71),Z2042,Z2042⟩,⟨(R u53 Z2755 53),(R Z7841 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3833,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u87 Z1218 87),(R Z6278 u46 46),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2233,(R Z7244 u46 46),Z2233,Z2233⟩,(R u57 Z2951 57)⟩,⟨⟨Z619,(R Z4647 u63 63),Z619,Z619⟩,⟨(R u124 Z1435 124),(R Z6517 u46 46),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u79 Z2440 79),(R Z7508 u46 46),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3207⟩,⟨⟨(R u79 Z793 79),(R Z5544 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1762 u106 106),(R (R Z6730 u64 64) u71 71),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2607,(R Z7695 u30 30),Z2607,Z2607⟩,Z3447⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3715,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1067 117),(R Z6054 u71 71),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2083,(R (R Z7035 u64 64) u71 71),Z2083,Z2083⟩,(R u53 Z2807 53)⟩,⟨⟨(R u65 Z418 65),Z3879,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),Z6342,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2264,(R Z7339 u46 46),Z2264,Z2264⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u78 Z679 78),(R Z4706 u63 63),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1497,(R Z6550 u30 30),Z1497,Z1497⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z7563 u46 46) u64 64),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,(R u124 Z3302 124)⟩,⟨⟨Z869,(R (R (R Z5671 u63 63) u102 102) u106 106),Z869,Z869⟩,⟨(R u4 Z1822 4),(R Z6792 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2661 u119 119),(R Z7736 u30 30),(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3577,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z914,(R Z5795 u63 63),Z914,Z914⟩,⟨Z1871,(R Z6873 u64 64),Z1871,Z1871⟩,⟨(R u124 Z2706 124),(R Z7772 u46 46),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u1 Z192 1),Z3760,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1122,Z6138,Z1122,Z1122⟩,⟨(R Z2161 u46 46),(R Z7131 u30 30),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R Z2908 u119 119)⟩,⟨⟨(R Z515 u15 15),(R Z4311 u63 63),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1330,Z6418,Z1330,Z1330⟩,⟨Z2325,(R Z7434 u30 30),Z2325,Z2325⟩,(R u124 Z3097 124)⟩,⟨⟨(R u78 Z700 78),(R Z5182 u63 63),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u32 Z1614 32),Z6634,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2502,(R Z7644 u30 30),Z2502,Z2502⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3629,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z984 4),(R Z5852 u63 63),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1949 u46 46),(R Z6940 u71 71),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2738 117),(R Z7813 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z277 u102 102),Z3800,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1182,(R Z6218 u46 46),Z1182,Z1182⟩,⟨Z2213,(R Z7178 u30 30),Z2213,Z2213⟩,(R u121 Z2934 121)⟩,⟨⟨(R u68 Z574 68),(R Z4567 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u27 Z1359 27),(R Z6478 u46 46),(R u27 Z1359 27),(R u27 Z1359 27)⟩,⟨(R (R (R Z2425 u15 15) u39 39) u63 63),(R Z7475 u46 46),(R (R (R Z2425 u15 15) u39 39) u63 63),(R (R (R Z2425 u15 15) u39 39) u63 63)⟩,Z3158⟩,⟨⟨(R u79 (R Z753 u71 71) 79),Z5397,(R u79 (R Z753 u71 71) 79),(R u79 (R Z753 u71 71) 79)⟩,⟨Z1717,(R Z6688 u64 64),Z1717,Z1717⟩,⟨Z2575,(R Z7681 u64 64),Z2575,Z2575⟩,Z3417⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3675,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1023,Z5998,Z1023,Z1023⟩,⟨Z2050,(R (R (R Z6997 u30 30) u46 46) u71 71),Z2050,Z2050⟩,⟨(R u53 Z2759 53),(R Z7847 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3840,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1235,Z6298,Z1235,Z1235⟩,⟨Z2237,(R Z7254 u30 30),Z2237,Z2237⟩,(R u57 Z2955 57)⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4653,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1464,Z6526,Z1464,Z1464⟩,⟨(R u103 Z2444 103),Z7520,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3247⟩,⟨⟨(R u1 Z817 1),(R Z5558 u63 63),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1787 u39 39),Z6742,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2613,(R Z7704 u64 64),Z2613,Z2613⟩,Z3472⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3726,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1088,(R Z6070 u71 71),Z1088,Z1088⟩,⟨(R u57 Z2100 57),(R Z7043 u30 30),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R Z2880 u64 64)⟩,⟨⟨(R u65 Z427 65),Z4169,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1296,Z6354,Z1296,Z1296⟩,⟨(R Z2268 u60 60),(R (R Z7358 u30 30) u46 46),(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u78 Z684 78),(R Z4720 u63 63),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1533,(R Z6561 u30 30),Z1533,Z1533⟩,⟨Z2484,(R Z7577 u64 64),Z2484,Z2484⟩,Z3317⟩,⟨⟨Z879,(R Z5688 u102 102),Z879,Z879⟩,⟨(R u4 Z1831 4),Z6823,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2666,(R (R Z7747 u30 30) u64 64),Z2666,Z2666⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3594,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z919 27),(R Z5806 u63 63),(R u27 Z919 27),(R u27 Z919 27)⟩,⟨(R u53 Z1891 53),(R Z6879 u46 46),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2715,(R Z7790 u64 64),Z2715,Z2715⟩⟩,⟨⟨(R u65 Z218 65),Z3775,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1126,Z6162,Z1126,Z1126⟩,⟨Z2193,(R (R Z7136 u30 30) u64 64),Z2193,Z2193⟩,(R u57 Z2917 57)⟩,⟨⟨(R Z543 u91 91),(R Z4418 u63 63),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1336,Z6442,Z1336,Z1336⟩,⟨Z2334,(R Z7445 u30 30),Z2334,Z2334⟩,(R u124 Z3101 124)⟩,⟨⟨(R u78 Z704 78),(R Z5339 u63 63),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z6650 u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2506,(R (R Z7648 u30 30) u46 46),Z2506,Z2506⟩,Z3376⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3637,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),(R Z5865 u63 63),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2008 103),(R (R Z6970 u64 64) u71 71),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2747 117),Z7821,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z334,Z3806,Z334,Z334⟩,⟨(R u32 Z1197 32),Z6234,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2220,(R Z7201 u64 64),Z2220,Z2220⟩,(R u121 Z2938 121)⟩,⟨⟨(R u68 Z586 68),(R (R Z4587 u63 63) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u27 Z1364 27),(R Z6491 u64 64),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u79 Z2431 79),(R Z7483 u46 46),(R u79 Z2431 79),(R u79 Z2431 79)⟩,(R (R Z3183 u30 30) u46 46)⟩,⟨⟨(R u79 (R Z757 u71 71) 79),(R Z5402 u63 63),(R u79 (R Z757 u71 71) 79),(R u79 (R Z757 u71 71) 79)⟩,⟨Z1724,(R (R Z6698 u46 46) u64 64),Z1724,Z1724⟩,⟨Z2582,(R Z7686 u64 64),Z2582,Z2582⟩,Z3424⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3690,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z1044 u23 23),Z6022,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u103 Z2061 103),(R (R Z7015 u64 64) u71 71),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2763 53),(R Z7852 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3866,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1245 57),(R Z6310 u30 30),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2241,(R Z7274 u46 46),Z2241,Z2241⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R u78 Z633 78),Z4673,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1472 u30 30),(R Z6534 u30 30),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2454,(R (R Z7527 u30 30) u46 46),Z2454,Z2454⟩,(R Z3263 u119 119)⟩,⟨⟨(R u65 Z843 65),(R Z5571 u63 63),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z1796 103),(R Z6754 u30 30),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2634,Z7720,Z2634,Z2634⟩,Z3485⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3732,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1101 u30 30),(R (R Z6086 u46 46) u71 71),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2125 121),Z7071,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z2884 u64 64)⟩,⟨⟨Z436,(R Z4187 u63 63),Z436,Z436⟩,⟨(R Z1311 u30 30),(R Z6364 u30 30),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u124 Z2278 124),(R Z7391 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u124 Z3085 124)⟩,⟨⟨(R u78 Z688 78),(R Z4732 u63 63),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1544,(R (R Z6567 u30 30) u64 64),Z1544,Z1544⟩,⟨Z2488,(R (R Z7596 u30 30) u64 64),Z2488,Z2488⟩,Z3323⟩,⟨⟨Z888,(R (R Z5704 u63 63) u102 102),Z888,Z888⟩,⟨(R u4 Z1837 4),(R Z6835 u46 46),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2673,(R (R Z7755 u30 30) u46 46),Z2673,Z2673⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z956 87),(R Z5822 u63 63),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u117 Z1914 117),(R Z6890 u71 71),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2725 53),(R Z7799 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z244,Z3782,Z244,Z244⟩,⟨(R u87 Z1157 87),Z6178,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2198,(R Z7157 u64 64),Z2198,Z2198⟩,(R u57 Z2926 57)⟩,⟨⟨(R u4 Z554 4),(R Z4488 u102 102),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1340,(R Z6453 u30 30),Z1340,Z1340⟩,⟨Z2346,(R Z7450 u30 30),Z2346,Z2346⟩,Z3105⟩,⟨⟨(R u79 Z737 79),(R Z5375 u106 106),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1680,Z6662,Z1680,Z1680⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7656 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3384⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3644,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),(R Z5915 u30 30),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R u103 (R Z2028 u71 71) 103) u119 119),(R (R Z6978 u46 46) u71 71),(R (R u103 (R Z2028 u71 71) 103) u119 119),(R (R u103 (R Z2028 u71 71) 103) u119 119)⟩,⟨(R u117 Z2751 117),(R Z7833 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3828,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u87 Z1209 87),(R Z6254 u30 30),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2224,Z7233,Z2224,Z2224⟩,(R u121 Z2942 121)⟩,⟨⟨(R u68 Z592 68),(R Z4620 u63 63),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 (R u27 Z1399 27) 32),Z6498,(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,⟨(R u103 (R u79 Z2436 79) 103),(R Z7488 u64 64),(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,Z3199⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z5417 u63 63),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1735,(R Z6712 u64 64),Z1735,Z1735⟩,⟨Z2600,(R Z7691 u30 30),Z2600,Z2600⟩,Z3441⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3707,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1059 117),(R Z6034 u71 71),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z2066 103),(R (R Z7031 u46 46) u71 71),(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u117 Z2784 117)⟩,⟨⟨(R u1 Z392 1),Z3875,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),Z6326,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2247,(R (R Z7289 u46 46) u64 64),Z2247,Z2247⟩,Z2999⟩,⟨⟨(R u79 Z638 79),(R Z4692 u63 63),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1478,(R Z6542 u30 30),Z1478,Z1478⟩,⟨Z2472,(R Z7545 u64 64),Z2472,Z2472⟩,(R u124 Z3295 124)⟩,⟨⟨(R u65 Z854 65),(R Z5586 u63 63),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u103 Z1803 103),Z6781,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2648,(R (R Z7729 u46 46) u64 64),Z2648,Z2648⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3738,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1110,(R (R Z6100 u64 64) u71 71),Z1110,Z1110⟩,⟨Z2138,Z7087,Z2138,Z2138⟩,Z2900⟩,⟨⟨(R Z461 u14 14),(R Z4276 u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1317,Z6382,Z1317,Z1317⟩,⟨Z2295,Z7399,Z2295,Z2295⟩,(R u124 Z3089 124)⟩,⟨⟨(R u78 Z692 78),(R Z5114 u63 63),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1553,Z6602,Z1553,Z1553⟩,⟨Z2494,Z7625,Z2494,Z2494⟩,Z3337⟩,⟨⟨Z897,(R Z5768 u106 106),Z897,Z897⟩,⟨(R u68 Z1853 68),(R Z6845 u30 30),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2691 u60 60),(R Z7760 u30 30),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3570,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z908,(R (R Z5788 u63 63) u106 106),Z908,Z908⟩,⟨(R u68 Z1862 68),Z6861,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u124 Z2700 124),(R Z7766 u30 30),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u1 Z180 1),Z3757,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1117,Z6126,Z1117,Z1117⟩,⟨(R Z2157 u46 46),Z7122,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z2905⟩,⟨⟨(R u78 Z478 78),Z4300,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1326,Z6402,Z1326,Z1326⟩,⟨(R Z2319 u46 46),Z7428,(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u78 Z697 78),(R Z5164 u63 63),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u87 (R u79 Z1599 79) 87),Z6622,(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨Z2499,Z7641,Z2499,Z2499⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z978 4),(R Z5842 u63 63),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1945 u46 46),(R (R Z6928 u46 46) u71 71),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2732 53),(R Z7808 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3795,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R (R u87 (R Z1179 u71 71) 87) u119 119),Z6202,(R (R u87 (R Z1179 u71 71) 87) u119 119),(R (R u87 (R Z1179 u71 71) 87) u119 119)⟩,⟨Z2210,(R (R Z7169 u46 46) u64 64),Z2210,Z2210⟩,(R u121 Z2931 121)⟩,⟨⟨(R u4 Z563 4),(R (R Z4512 u63 63) u102 102),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u27 Z1348 27),Z6462,(R u27 Z1348 27),(R u27 Z1348 27)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z7464 u46 46),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u79 Z747 79),Z5386,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u65 Z1703 65),Z6678,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,(R Z7672 u64 64),Z2560,Z2560⟩,Z3412⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3671,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),Z5986,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2044,(R (R Z6993 u30 30) u71 71),Z2044,Z2044⟩,⟨(R u53 Z2756 53),(R Z7842 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3835,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1221,Z6286,Z1221,Z1221⟩,⟨Z2234,(R Z7251 u30 30),Z2234,Z2234⟩,(R u57 Z2952 57)⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4648 u63 63),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u124 Z1436 124),(R Z6518 u46 46),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u103 Z2441 103),Z7510,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3208⟩,⟨⟨(R u78 Z797 78),(R (R Z5550 u63 63) u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6733,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2608,(R (R Z7696 u30 30) u64 64),Z2608,Z2608⟩,Z3469⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3719,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1069 117),(R Z6058 u71 71),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2086 57),(R (R Z7036 u64 64) u71 71),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2859⟩,⟨⟨(R u65 Z421 65),Z3881,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1282 u91 91),(R Z6346 u64 64),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2265 u60 60),(R Z7342 u64 64),(R Z2265 u60 60),(R Z2265 u60 60)⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u78 Z681 78),(R Z4707 u63 63),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1498,(R (R Z6553 u30 30) u46 46),Z1498,Z1498⟩,⟨Z2481,Z7567,Z2481,Z2481⟩,Z3304⟩,⟨⟨Z873,(R (R Z5679 u63 63) u102 102),Z873,Z873⟩,⟨(R u4 Z1825 4),Z6803,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2662 u119 119),(R (R Z7737 u30 30) u46 46),(R Z2662 u119 119),(R Z2662 u119 119)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z915,(R Z5801 u63 63),Z915,Z915⟩,⟨(R u53 Z1877 53),Z6875,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u124 Z2707 124),(R Z7775 u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u65 Z206 65),Z3761,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1123,Z6146,Z1123,Z1123⟩,⟨(R Z2162 u46 46),(R Z7132 u30 30),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R Z2909 u119 119)⟩,⟨⟨(R u79 Z520 79),(R Z4312 u63 63),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1331,Z6422,Z1331,Z1331⟩,⟨Z2326,(R Z7440 u46 46),Z2326,Z2326⟩,(R u124 Z3098 124)⟩,⟨⟨(R u78 Z701 78),(R Z5186 u63 63),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u32 Z1623 32),(R Z6638 u46 46),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2503,(R Z7645 u30 30),Z2503,Z2503⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z986 4),(R Z5856 u63 63),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1950 u46 46),(R Z6944 u71 71),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2739 117),(R (R Z7814 u46 46) u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3801,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u32 Z1193 32),Z6222,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2216,Z7191,Z2216,Z2216⟩,(R u121 Z2935 121)⟩,⟨⟨(R u68 Z577 68),(R Z4569 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u27 Z1361 27),Z6486,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R (R (R Z2426 u15 15) u39 39) u63 63),(R Z7478 u64 64),(R (R (R Z2426 u15 15) u39 39) u63 63),(R (R (R Z2426 u15 15) u39 39) u63 63)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u79 Z754 79),Z5398,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1718,(R Z6692 u46 46),Z1718,Z1718⟩,⟨Z2576,(R Z7682 u46 46),Z2576,Z2576⟩,Z3418⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3677,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),Z6006,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2052 u39 39),(R (R (R Z7000 u30 30) u64 64) u71 71),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2760 53),(R Z7849 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3841,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z6302,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2238,(R (R Z7256 u30 30) u64 64),Z2238,Z2238⟩,(R u57 Z2956 57)⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z4670 u63 63),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R Z1469 u30 30),(R Z6530 u64 64),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u103 (R u79 Z2445 79) 103),(R Z7521 u64 64),(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,(R Z3258 u119 119)⟩,⟨⟨(R u1 Z828 1),Z5559,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1788 u39 39),(R Z6744 u46 46),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2618,(R Z7708 u46 46),Z2618,Z2618⟩,Z3475⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3727,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1098 u30 30),(R Z6074 u71 71),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2102 57),(R Z7052 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R Z2881 u64 64)⟩,⟨⟨(R u65 Z428 65),Z4175,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1302,Z6358,Z1302,Z1302⟩,⟨(R u124 Z2274 124),(R (R Z7361 u30 30) u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u78 Z685 78),(R Z4729 u63 63),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u78 Z1534 78),(R Z6562 u30 30),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2485,(R Z7584 u46 46),Z2485,Z2485⟩,Z3318⟩,⟨⟨Z882,(R (R Z5692 u63 63) u102 102),Z882,Z882⟩,⟨(R u4 Z1833 4),(R Z6825 u46 46),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2667,(R (R Z7750 u30 30) u46 46),Z2667,Z2667⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u27 Z926 27),(R Z5810 u63 63),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R Z6880 u46 46) u64 64),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2721 53),(R (R Z7793 u46 46) u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3776,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1127,(R Z6166 u64 64),Z1127,Z1127⟩,⟨Z2194,(R Z7144 u64 64),Z2194,Z2194⟩,(R u57 Z2918 57)⟩,⟨⟨Z546,(R Z4419 u63 63),Z546,Z546⟩,⟨Z1337,(R Z6446 u64 64),Z1337,Z1337⟩,⟨Z2342,(R Z7447 u30 30),Z2342,Z2342⟩,(R u124 Z3102 124)⟩,⟨⟨(R u79 Z732 79),(R Z5357 u102 102),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z6652 u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7649 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3378⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3639,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),(R Z5868 u63 63),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R u103 Z2024 103) u119 119),(R (R Z6972 u30 30) u71 71),(R (R u103 Z2024 103) u119 119),(R (R u103 Z2024 103) u119 119)⟩,⟨(R u117 Z2748 117),(R Z7822 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3823,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1200 32),Z6246,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2221,(R Z7223 u46 46),Z2221,Z2221⟩,(R u121 Z2939 121)⟩,⟨⟨(R u68 Z587 68),(R (R Z4588 u63 63) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1394,(R Z6492 u64 64),Z1394,Z1394⟩,⟨(R u103 Z2432 103),(R Z7484 u46 46),(R u103 Z2432 103),(R u103 Z2432 103)⟩,(R (R (R Z3184 u30 30) u46 46) u64 64)⟩,⟨⟨Z758,(R Z5407 u63 63),Z758,Z758⟩,⟨Z1726,(R (R Z6700 u46 46) u64 64),Z1726,Z1726⟩,⟨Z2585,(R Z7687 u64 64),Z2585,Z2585⟩,Z3425⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3691,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z6026 u64 64),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u103 Z2062 103),(R (R Z7021 u64 64) u71 71),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u117 Z2780 117)⟩,⟨⟨(R Z384 u71 71),Z3868,(R Z384 u71 71),(R Z384 u71 71)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z6314,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2242,(R Z7279 u46 46),Z2242,Z2242⟩,(R u121 Z2977 121)⟩,⟨⟨(R u78 Z634 78),Z4676,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1473,(R Z6537 u30 30),Z1473,Z1473⟩,⟨Z2459,(R (R Z7530 u30 30) u64 64),Z2459,Z2459⟩,(R u124 Z3291 124)⟩,⟨⟨(R u65 Z845 65),(R Z5576 u63 63),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 Z1797 103),(R Z6760 u46 46),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2635,(R Z7723 u46 46),Z2635,Z2635⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3733,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1103,(R Z6090 u71 71),Z1103,Z1103⟩,⟨(R u121 Z2126 121),Z7076,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z2885 u64 64)⟩,⟨⟨Z440,(R Z4188 u63 63),Z440,Z440⟩,⟨(R Z1313 u30 30),Z6370,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u124 Z2285 124),(R Z7393 u46 46),(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u124 Z3086 124)⟩,⟨⟨(R u78 Z689 78),(R Z5076 u102 102),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u78 Z1545 78),(R (R Z6568 u30 30) u64 64),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2491,(R Z7601 u46 46),Z2491,Z2491⟩,Z3325⟩,⟨⟨Z890,(R (R Z5707 u63 63) u102 102),Z890,Z890⟩,⟨(R u4 Z1838 4),Z6836,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2678,(R Z7756 u30 30),Z2678,Z2678⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z967 u91 91),(R Z5827 u63 63),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1917 117),(R (R Z6900 u64 64) u71 71),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2726 53),Z7801,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3783,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u87 Z1160 87),Z6182,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2204,(R Z7159 u46 46),Z2204,Z2204⟩,(R u57 Z2927 57)⟩,⟨⟨(R u4 Z555 4),(R Z4493 u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u27 Z1342 27),(R Z6454 u30 30),(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨Z2347,(R Z7451 u30 30),Z2347,Z2347⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u79 Z738 79),(R Z5376 u106 106),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u65 Z1689 65),Z6666,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7659 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3385⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3645,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1008 68),Z5935,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R u103 (R Z2029 u71 71) 103) u119 119),(R (R Z6981 u64 64) u71 71),(R (R u103 (R Z2029 u71 71) 103) u119 119),(R (R u103 (R Z2029 u71 71) 103) u119 119)⟩,⟨(R (R u117 Z2752 117) u119 119),(R Z7836 u64 64),(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩⟩,⟨⟨(R u4 Z345 4),Z3829,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u87 Z1211 87),Z6262,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2225,(R Z7234 u46 46),Z2225,Z2225⟩,(R u121 Z2943 121)⟩,⟨⟨Z595,Z4629,Z595,Z595⟩,⟨(R u32 (R u27 Z1400 27) 32),Z6502,(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨(R u79 Z2437 79),Z7501,(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3200⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R Z5524 u102 102),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1736,(R Z6716 u71 71),Z1736,Z1736⟩,⟨Z2601,(R Z7692 u30 30),Z2601,Z2601⟩,Z3443⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3710,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z6042 u71 71),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2073,(R (R Z7032 u46 46) u71 71),Z2073,Z2073⟩,(R u117 Z2786 117)⟩,⟨⟨(R u1 Z396 1),Z3876,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1270 121),Z6330,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2249,(R Z7292 u64 64),Z2249,Z2249⟩,(R u57 Z3013 57)⟩,⟨⟨(R u79 Z639 79),Z4693,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1479,(R Z6545 u30 30),Z1479,Z1479⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7553 u46 46),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,(R u124 Z3296 124)⟩,⟨⟨Z859,(R (R Z5666 u102 102) u106 106),Z859,Z859⟩,⟨(R u103 Z1808 103),Z6787,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2649,Z7730,Z2649,Z2649⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3739,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1113,Z6110,Z1113,Z1113⟩,⟨Z2145,Z7107,Z2145,Z2145⟩,Z2901⟩,⟨⟨(R Z462 u14 14),Z4288,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1319,(R Z6386 u46 46),Z1319,Z1319⟩,⟨Z2308,Z7406,Z2308,Z2308⟩,(R u124 Z3090 124)⟩,⟨⟨(R u78 Z693 78),(R Z5131 u102 102),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 (R u27 Z1554 27) 32),Z6606,(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨Z2495,(R (R Z7629 u46 46) u64 64),Z2495,Z2495⟩,Z3339⟩,⟨⟨Z899,(R (R Z5773 u63 63) u106 106),Z899,Z899⟩,⟨(R u68 Z1854 68),(R (R Z6847 u30 30) u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2692 u60 60),(R Z7761 u30 30),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3574,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z911,Z5789,Z911,Z911⟩,⟨(R u68 Z1863 68),(R Z6868 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u124 Z2701 124),(R (R Z7767 u30 30) u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u1 Z181 1),Z3758,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1119,(R Z6129 u30 30),Z1119,Z1119⟩,⟨(R Z2158 u46 46),(R Z7124 u46 46),(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R Z2906 u119 119)⟩,⟨⟨(R Z490 u106 106),(R Z4309 u63 63),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1328,(R Z6409 u30 30),Z1328,Z1328⟩,⟨(R Z2320 u46 46),(R Z7430 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R u124 Z3095 124)⟩,⟨⟨(R u78 Z698 78),(R Z5171 u63 63),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u32 Z1611 32),(R Z6626 u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2500,(R Z7642 u64 64),Z2500,Z2500⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3621,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z980 4),(R Z5846 u63 63),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1946 u46 46),(R (R Z6931 u64 64) u71 71),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2735 53),Z7809,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3797,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R (R u87 (R Z1180 u71 71) 87) u119 119),Z6206,(R (R u87 (R Z1180 u71 71) 87) u119 119),(R (R u87 (R Z1180 u71 71) 87) u119 119)⟩,⟨Z2211,Z7170,Z2211,Z2211⟩,(R u121 Z2932 121)⟩,⟨⟨(R u4 Z564 4),(R Z4556 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u27 Z1349 27),Z6470,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2401,(R Z7467 u64 64),Z2401,Z2401⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u79 Z750 79),(R Z5389 u63 63),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1706,Z6682,Z1706,Z1706⟩,⟨Z2572,(R Z7674 u46 46),Z2572,Z2572⟩,Z3413⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3672,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5989 u30 30),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2046,(R (R Z6995 u30 30) u71 71),Z2046,Z2046⟩,⟨(R u53 Z2757 53),(R Z7843 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3837,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1224,(R Z6290 u64 64),Z1224,Z1224⟩,⟨Z2235,(R Z7252 u30 30),Z2235,Z2235⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4651,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z6519 u46 46),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u103 (R u79 Z2442 79) 103),(R Z7511 u64 64),(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,Z3209⟩,⟨⟨(R u78 Z799 78),Z5551,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R (R Z1764 u102 102) u106 106),Z6737,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2610,(R Z7701 u46 46),Z2610,Z2610⟩,Z3470⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3722,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1076,(R (R Z6061 u30 30) u71 71),Z1076,Z1076⟩,⟨(R u57 Z2089 57),Z7038,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2865⟩,⟨⟨(R u65 Z422 65),(R Z3935 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,(R Z6348 u64 64),Z1288,Z1288⟩,⟨(R Z2266 u60 60),(R Z7343 u30 30),(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u78 Z682 78),(R Z4708 u63 63),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1499,(R (R Z6554 u30 30) u46 46),Z1499,Z1499⟩,⟨Z2482,(R Z7568 u30 30),Z2482,Z2482⟩,(R u124 Z3307 124)⟩,⟨⟨Z875,(R (R Z5686 u63 63) u102 102),Z875,Z875⟩,⟨(R u4 Z1827 4),(R Z6819 u30 30),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2663,(R (R Z7740 u30 30) u64 64),Z2663,Z2663⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3591,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z916,Z5802,Z916,Z916⟩,⟨(R u53 Z1879 53),(R Z6877 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u124 Z2709 124),(R Z7783 u46 46),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u65 Z207 65),Z3762,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1124,Z6150,Z1124,Z1124⟩,⟨Z2189,(R (R Z7133 u30 30) u46 46),Z2189,Z2189⟩,(R Z2910 u119 119)⟩,⟨⟨(R u79 Z526 79),Z4396,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1334,Z6426,Z1334,Z1334⟩,⟨Z2328,(R Z7443 u64 64),Z2328,Z2328⟩,(R u124 Z3099 124)⟩,⟨⟨(R u78 Z702 78),(R Z5189 u63 63),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z6642,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2504,(R Z7646 u30 30),Z2504,Z2504⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3633,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z987 4),(R Z5859 u63 63),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2004 103),(R (R Z6945 u64 64) u71 71),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2740 117),(R Z7816 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R (R Z306 u15 15) u23 23) u39 39),Z3803,(R (R (R Z306 u15 15) u23 23) u39 39),(R (R (R Z306 u15 15) u23 23) u39 39)⟩,⟨Z1195,(R Z6230 u64 64),Z1195,Z1195⟩,⟨Z2217,(R Z7192 u30 30),Z2217,Z2217⟩,(R u121 Z2936 121)⟩,⟨⟨(R u68 Z580 68),(R (R Z4585 u63 63) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u27 Z1362 27),(R Z6489 u64 64),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2428,(R Z7479 u46 46),Z2428,Z2428⟩,(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,⟨⟨(R u79 (R Z755 u71 71) 79),Z5399,(R u79 (R Z755 u71 71) 79),(R u79 (R Z755 u71 71) 79)⟩,⟨Z1720,(R Z6693 u46 46),Z1720,Z1720⟩,⟨Z2580,(R Z7683 u46 46),Z2580,Z2580⟩,Z3420⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3679,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1041 53),Z6010,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2053 u39 39),(R (R Z7008 u64 64) u71 71),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u53 Z2761 53),(R (R Z7850 u46 46) u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3854,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1242 57),Z6306,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2239,(R Z7261 u46 46),Z2239,Z2239⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z4671 u63 63),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R Z1470 u30 30),(R Z6532 u64 64),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u79 Z2446 79),(R Z7523 u30 30),(R u79 Z2446 79),(R u79 Z2446 79)⟩,(R Z3259 u119 119)⟩,⟨⟨Z833,Z5560,Z833,Z833⟩,⟨Z1789,Z6745,Z1789,Z1789⟩,⟨Z2621,(R Z7714 u46 46),Z2621,Z2621⟩,Z3477⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3729,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1099,(R Z6078 u71 71),Z1099,Z1099⟩,⟨(R u121 Z2121 121),(R Z7058 u30 30),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z2882⟩,⟨⟨(R u65 Z430 65),(R Z4185 u63 63),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1309 u30 30),(R Z6361 u30 30),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2275,(R Z7384 u46 46),Z2275,Z2275⟩,(R u124 Z3083 124)⟩,⟨⟨(R u78 Z686 78),(R Z4730 u63 63),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u78 Z1536 78),(R (R Z6565 u30 30) u64 64),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2486,Z7586,Z2486,Z2486⟩,Z3319⟩,⟨⟨Z885,(R (R Z5697 u63 63) u102 102),Z885,Z885⟩,⟨(R u4 Z1834 4),(R Z6828 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2669,(R (R Z7753 u30 30) u64 64),Z2669,Z2669⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z940 u23 23),(R Z5813 u63 63),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6881,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2722 53),(R Z7795 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z225 u71 71),Z3778,(R Z225 u71 71),(R Z225 u71 71)⟩,⟨Z1128,(R Z6168 u64 64),Z1128,Z1128⟩,⟨Z2195,(R Z7148 u46 46),Z2195,Z2195⟩,(R u57 Z2920 57)⟩,⟨⟨(R u4 Z548 4),(R Z4420 u63 63),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1338,(R Z6448 u64 64),Z1338,Z1338⟩,⟨Z2344,(R Z7448 u30 30),Z2344,Z2344⟩,(R u124 Z3103 124)⟩,⟨⟨(R u79 Z734 79),(R Z5358 u102 102),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1659,Z6654,Z1659,Z1659⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7650 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3380⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3641,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5871 u63 63),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R u103 (R Z2026 u71 71) 103) u119 119),(R Z6976 u71 71),(R (R u103 (R Z2026 u71 71) 103) u119 119),(R (R u103 (R Z2026 u71 71) 103) u119 119)⟩,⟨(R u117 Z2749 117),(R (R Z7829 u46 46) u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3826,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1202 32),Z6250,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2222,(R Z7226 u64 64),Z2222,Z2222⟩,(R u121 Z2940 121)⟩,⟨⟨(R u68 Z589 68),Z4600,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 (R u27 Z1395 27) 32),(R Z6493 u30 30),(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨(R u79 Z2434 79),(R (R Z7485 u46 46) u64 64),(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3197⟩,⟨⟨(R u32 Z777 32),(R Z5411 u63 63),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1729,(R Z6706 u64 64),Z1729,Z1729⟩,⟨Z2598,(R Z7688 u30 30),Z2598,Z2598⟩,Z3427⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3692,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1056 117),(R Z6028 u64 64),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z2064 103),(R (R Z7026 u64 64) u71 71),(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u117 Z2781 117)⟩,⟨⟨Z387,Z3873,Z387,Z387⟩,⟨(R u57 (R u27 Z1250 27) 57),Z6318,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2243,(R Z7282 u64 64),Z2243,Z2243⟩,(R u121 Z2979 121)⟩,⟨⟨(R u78 Z635 78),(R Z4690 u63 63),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1474,(R Z6538 u30 30),Z1474,Z1474⟩,⟨Z2461,Z7540,Z2461,Z2461⟩,Z3292⟩,⟨⟨(R u65 Z849 65),(R Z5580 u63 63),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1799,(R Z6763 u64 64),Z1799,Z1799⟩,⟨Z2639,(R Z7727 u46 46),Z2639,Z2639⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3735,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1104,(R Z6094 u71 71),Z1104,Z1104⟩,⟨(R u121 Z2128 121),(R Z7078 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z2898⟩,⟨⟨Z450,(R Z4268 u102 102),Z450,Z450⟩,⟨Z1315,Z6374,Z1315,Z1315⟩,⟨(R u124 Z2287 124),(R (R Z7394 u46 46) u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u78 Z690 78),(R Z5087 u63 63),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u78 Z1546 78),Z6570,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2492,(R Z7611 u64 64),Z2492,Z2492⟩,Z3327⟩,⟨⟨Z894,(R (R Z5760 u63 63) u106 106),Z894,Z894⟩,⟨(R u68 Z1848 68),(R Z6840 u30 30),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2679,(R (R Z7758 u30 30) u64 64),Z2679,Z2679⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,(R Z5831 u63 63),Z970,Z970⟩,⟨Z1928,(R Z6904 u71 71),Z1928,Z1928⟩,⟨(R u53 Z2728 53),(R Z7802 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3789,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u87 Z1166 87),Z6190,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2206,(R Z7162 u64 64),Z2206,Z2206⟩,(R u57 Z2928 57)⟩,⟨⟨(R u4 Z557 4),(R (R Z4509 u63 63) u102 102),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u27 Z1344 27),(R Z6455 u30 30),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨(R u78 Z2378 78),(R (R Z7452 u30 30) u64 64),(R u78 Z2378 78),(R u78 Z2378 78)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u79 Z741 79),(R (R Z5381 u63 63) u106 106),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u65 Z1692 65),(R Z6670 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7663 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3386⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3647,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5954 u71 71),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2030,(R (R Z6982 u30 30) u71 71),Z2030,Z2030⟩,⟨Z2753,(R Z7837 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z346 4),Z3830,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u87 Z1212 87),Z6270,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2228,(R Z7237 u64 64),Z2228,Z2228⟩,(R u121 Z2944 121)⟩,⟨⟨Z599,(R Z4645 u63 63),Z599,Z599⟩,⟨(R u32 Z1405 32),Z6510,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u103 Z2438 103),(R Z7502 u30 30),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3205⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z5525 u102 102),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z6725 u71 71),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2602,(R (R Z7693 u30 30) u46 46),Z2602,Z2602⟩,Z3445⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3712,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z6046 u71 71),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2076,(R (R (R Z7033 u46 46) u64 64) u71 71),Z2076,Z2076⟩,(R u117 Z2788 117)⟩,⟨⟨(R u1 Z398 1),Z3877,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),(R Z6334 u46 46),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2253,Z7295,Z2253,Z2253⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u79 Z640 79),Z4701,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1495,(R Z6546 u30 30),Z1495,Z1495⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7556 u64 64),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3298⟩,⟨⟨Z864,(R (R Z5668 u102 102) u106 106),Z864,Z864⟩,⟨Z1815,(R Z6789 u46 46),Z1815,Z1815⟩,⟨Z2659,(R Z7731 u64 64),Z2659,Z2659⟩,Z3496⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3741,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1114,Z6114,Z1114,Z1114⟩,⟨Z2150,(R Z7108 u30 30),Z2150,Z2150⟩,Z2902⟩,⟨⟨Z464,Z4291,Z464,Z464⟩,⟨Z1320,Z6394,Z1320,Z1320⟩,⟨Z2310,(R Z7407 u46 46),Z2310,Z2310⟩,(R u124 Z3091 124)⟩,⟨⟨(R u78 Z694 78),(R Z5136 u102 102),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u87 (R u79 Z1593 79) 87),Z6610,(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨Z2496,(R Z7633 u30 30),Z2496,Z2496⟩,Z3341⟩,⟨⟨Z901,(R (R Z5778 u63 63) u106 106),Z901,Z901⟩,⟨(R u68 Z1857 68),(R Z6852 u46 46),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u124 Z2694 124),(R (R Z7762 u30 30) u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z913,Z5792,Z913,Z913⟩,⟨(R u68 Z1864 68),(R Z6870 u46 46),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u124 Z2703 124),(R (R Z7768 u30 30) u64 64),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u1 Z186 1),Z3759,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1121,(R Z6130 u30 30),Z1121,Z1121⟩,⟨(R Z2159 u46 46),Z7126,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R Z2907 u119 119)⟩,⟨⟨Z493,(R Z4310 u63 63),Z493,Z493⟩,⟨Z1329,(R Z6410 u30 30),Z1329,Z1329⟩,⟨Z2322,(R Z7433 u64 64),Z2322,Z2322⟩,(R u124 Z3096 124)⟩,⟨⟨(R u78 Z699 78),(R Z5177 u63 63),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1612 32),(R Z6628 u64 64),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2501,(R Z7643 u30 30),Z2501,Z2501⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3627,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z982 4),(R Z5849 u63 63),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1948 u46 46),(R Z6934 u71 71),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2736 53),(R Z7812 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3799,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R (R u87 (R Z1181 u71 71) 87) u119 119),Z6214,(R (R u87 (R Z1181 u71 71) 87) u119 119),(R (R u87 (R Z1181 u71 71) 87) u119 119)⟩,⟨Z2212,(R Z7172 u64 64),Z2212,Z2212⟩,(R u121 Z2933 121)⟩,⟨⟨(R u4 Z566 4),(R Z4564 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u27 Z1358 27),Z6474,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2402,(R Z7473 u64 64),Z2402,Z2402⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u79 (R Z752 u71 71) 79),(R Z5396 u63 63),(R u79 (R Z752 u71 71) 79),(R u79 (R Z752 u71 71) 79)⟩,⟨Z1712,(R Z6686 u64 64),Z1712,Z1712⟩,⟨Z2573,(R Z7677 u64 64),Z2573,Z2573⟩,Z3415⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3674,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1018,(R Z5990 u30 30),Z1018,Z1018⟩,⟨Z2047,(R (R Z6996 u30 30) u71 71),Z2047,Z2047⟩,⟨(R u53 Z2758 53),(R (R Z7845 u46 46) u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3839,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1234 u96 96),Z6294,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2236,(R (R Z7253 u30 30) u46 46),Z2236,Z2236⟩,(R u57 Z2954 57)⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4652,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1447,(R Z6520 u46 46),Z1447,Z1447⟩,⟨(R u79 Z2443 79),(R Z7518 u46 46),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3244⟩,⟨⟨(R u1 Z814 1),Z5555,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,Z6740,Z1765,Z1765⟩,⟨Z2611,Z7703,Z2611,Z2611⟩,Z3471⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3725,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1082,(R (R Z6062 u30 30) u71 71),Z1082,Z1082⟩,⟨(R u57 Z2095 57),Z7042,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2878⟩,⟨⟨(R u65 Z424 65),Z3954,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1291,Z6350,Z1291,Z1291⟩,⟨(R Z2267 u60 60),(R Z7356 u30 30),(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u78 Z683 78),(R Z4718 u63 63),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1532 78),(R Z6557 u30 30),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2483,Z7576,Z2483,Z2483⟩,(R Z3314 u96 96)⟩,⟨⟨Z877,(R Z5687 u102 102),Z877,Z877⟩,⟨(R u4 Z1828 4),Z6821,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2665 u119 119),(R (R Z7744 u30 30) u46 46),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3593,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,Z5803,Z917,Z917⟩,⟨(R u53 Z1888 53),(R Z6878 u46 46),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u124 Z2710 124),(R Z7786 u64 64),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u65 Z208 65),Z3763,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1125,(R Z6154 u46 46),Z1125,Z1125⟩,⟨Z2190,(R Z7134 u30 30),Z2190,Z2190⟩,(R u57 Z2916 57)⟩,⟨⟨(R u79 Z532 79),(R Z4417 u63 63),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1335,Z6430,Z1335,Z1335⟩,⟨Z2332,(R Z7444 u30 30),Z2332,Z2332⟩,(R u124 Z3100 124)⟩,⟨⟨(R u78 Z703 78),(R Z5192 u63 63),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z6646,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2505,(R Z7647 u30 30),Z2505,Z2505⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z989 4),(R Z5862 u63 63),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2005 103),(R (R Z6958 u64 64) u71 71),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2741 117),(R Z7817 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R (R Z307 u15 15) u23 23) u39 39),Z3805,(R (R (R Z307 u15 15) u23 23) u39 39),(R (R (R Z307 u15 15) u23 23) u39 39)⟩,⟨(R u32 Z1196 32),(R Z6232 u64 64),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2219,(R Z7198 u46 46),Z2219,Z2219⟩,(R u121 Z2937 121)⟩,⟨⟨(R u68 Z581 68),(R (R Z4586 u63 63) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u27 Z1363 27),(R Z6490 u64 64),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u103 Z2429 103),(R Z7482 u64 64),(R u103 Z2429 103),(R u103 Z2429 103)⟩,(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,⟨⟨(R u79 (R Z756 u71 71) 79),Z5401,(R u79 (R Z756 u71 71) 79),(R u79 (R Z756 u71 71) 79)⟩,⟨Z1723,(R Z6694 u46 46),Z1723,Z1723⟩,⟨Z2581,(R (R Z7684 u46 46) u64 64),Z2581,Z2581⟩,Z3422⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3689,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1043 53),(R Z6014 u46 46),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z2055 u39 39),(R (R Z7012 u46 46) u71 71),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2762 53),(R (R Z7851 u46 46) u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3861,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1244 57),(R Z6309 u30 30),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2240,(R Z7268 u46 46),Z2240,Z2240⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R u78 Z631 78),(R Z4672 u63 63),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1471 u30 30),(R Z6533 u30 30),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u103 (R u79 Z2447 79) 103),(R Z7525 u30 30),(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,(R Z3261 u119 119)⟩,⟨⟨(R u65 Z840 65),(R Z5565 u63 63),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1790 u39 39),(R Z6747 u64 64),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2623,(R Z7719 u46 46),Z2623,Z2623⟩,Z3483⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3730,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1100 u30 30),(R Z6082 u71 71),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2123 121),Z7070,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z2883 u64 64)⟩,⟨⟨(R u65 Z431 65),(R Z4186 u63 63),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1310 u30 30),(R Z6362 u30 30),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u124 Z2276 124),(R Z7387 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u124 Z3084 124)⟩,⟨⟨(R u78 Z687 78),(R Z4731 u63 63),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u78 Z1543 78),(R (R Z6566 u30 30) u64 64),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2487,(R Z7595 u30 30),Z2487,Z2487⟩,Z3321⟩,⟨⟨Z887,(R (R Z5701 u63 63) u102 102),Z887,Z887⟩,⟨(R u4 Z1836 4),(R Z6829 u30 30),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2672,(R Z7754 u30 30),Z2672,Z2672⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z950 87),(R Z5816 u63 63),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6883 u64 64),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2724 53),Z7797,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z228,Z3780,Z228,Z228⟩,⟨(R u87 Z1156 87),Z6174,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2196,(R Z7151 u64 64),Z2196,Z2196⟩,(R u57 Z2921 57)⟩,⟨⟨(R u4 Z551 4),(R Z4480 u102 102),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1339,Z6450,Z1339,Z1339⟩,⟨Z2345,(R (R Z7449 u30 30) u46 46),Z2345,Z2345⟩,(R u124 Z3104 124)⟩,⟨⟨(R u79 Z735 79),(R (R Z5362 u63 63) u102 102),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u1 Z1663 1),(R Z6658 u46 46),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7651 u30 30) u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3382⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3642,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5914 u30 30),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R u103 (R Z2027 u71 71) 103) u119 119),(R Z6977 u71 71),(R (R u103 (R Z2027 u71 71) 103) u119 119),(R (R u103 (R Z2027 u71 71) 103) u119 119)⟩,⟨(R u117 Z2750 117),(R Z7832 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3827,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1205 u23 23),(R Z6253 u30 30),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2223,(R Z7228 u30 30),Z2223,Z2223⟩,(R u121 Z2941 121)⟩,⟨⟨(R u68 Z590 68),Z4601,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u27 Z1396 27),(R Z6494 u30 30),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u103 Z2435 103),(R Z7487 u64 64),(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3198⟩,⟨⟨(R u32 Z778 32),(R Z5414 u63 63),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1734,(R Z6710 u64 64),Z1734,Z1734⟩,⟨Z2599,(R Z7689 u30 30),Z2599,Z2599⟩,Z3430⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3696,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1058 117),(R Z6030 u71 71),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 Z2065 103),(R (R Z7030 u64 64) u71 71),(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u117 Z2783 117)⟩,⟨⟨(R u1 Z389 1),Z3874,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z6322,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z2244,Z7285,Z2244,Z2244⟩,(R u121 Z2981 121)⟩,⟨⟨(R u79 Z637 79),(R Z4691 u63 63),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1476,(R Z6541 u30 30),Z1476,Z1476⟩,⟨Z2463,(R Z7542 u46 46),Z2463,Z2463⟩,Z3293⟩,⟨⟨(R u65 Z851 65),(R Z5583 u63 63),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z1802 103),(R Z6778 u64 64),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2647,(R Z7728 u46 46),Z2647,Z2647⟩,Z3491⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3737,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1108,(R (R Z6098 u64 64) u71 71),Z1108,Z1108⟩,⟨(R Z2131 u106 106),(R Z7081 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z2899⟩,⟨⟨Z456,(R Z4275 u106 106),Z456,Z456⟩,⟨Z1316,Z6378,Z1316,Z1316⟩,⟨(R Z2290 u106 106),(R Z7397 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u124 Z3088 124)⟩,⟨⟨(R u78 Z691 78),(R Z5103 u102 102),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1548 u96 96),Z6594,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2493,(R Z7619 u46 46),Z2493,Z2493⟩,Z3331⟩,⟨⟨Z895,(R (R Z5767 u63 63) u106 106),Z895,Z895⟩,⟨(R u68 Z1851 68),(R Z6842 u30 30),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2690 u60 60),(R (R Z7759 u30 30) u46 46),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3617,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z973 4),(R Z5834 u63 63),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1931,(R Z6910 u71 71),Z1931,Z1931⟩,⟨(R u53 Z2729 53),(R Z7804 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z251,Z3793,Z251,Z251⟩,⟨(R (R u87 Z1177 87) u119 119),(R Z6193 u30 30),(R (R u87 Z1177 87) u119 119),(R (R u87 Z1177 87) u119 119)⟩,⟨Z2207,Z7165,Z2207,Z2207⟩,(R u57 Z2929 57)⟩,⟨⟨(R u4 Z560 4),(R (R Z4510 u63 63) u102 102),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u27 Z1346 27),(R Z6456 u30 30),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R u78 Z2384 78),(R Z7457 u46 46),(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u79 Z743 79),Z5382,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u65 Z1694 65),(R Z6672 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7666 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3388⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3649,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),Z5970,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2041,(R (R Z6988 u46 46) u71 71),Z2041,Z2041⟩,⟨(R u53 Z2754 53),(R (R Z7839 u46 46) u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3831,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u87 Z1215 87),Z6274,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2230,(R Z7238 u30 30),Z2230,Z2230⟩,(R u121 Z2945 121)⟩,⟨⟨Z618,(R Z4646 u63 63),Z618,Z618⟩,⟨(R u32 Z1406 32),Z6514,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2439,Z7504,Z2439,Z2439⟩,Z3206⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R (R Z5531 u63 63) u102 102),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R Z1761 u102 102),(R (R Z6727 u46 46) u71 71),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2605,(R Z7694 u30 30),Z2605,Z2605⟩,Z3446⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3713,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z6050 u71 71),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R Z2082 u102 102),(R Z7034 u71 71),(R Z2082 u102 102),(R Z2082 u102 102)⟩,(R Z2805 u102 102)⟩,⟨⟨(R u65 Z415 65),Z3878,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),Z6338,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2255,(R Z7333 u30 30),Z2255,Z2255⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u79 Z641 79),(R Z4705 u63 63),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1496,(R Z6549 u30 30),Z1496,Z1496⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7562 u46 46),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,(R u124 Z3301 124)⟩,⟨⟨Z865,(R (R Z5670 u102 102) u106 106),Z865,Z865⟩,⟨Z1818,Z6791,Z1818,Z1818⟩,⟨(R Z2660 u119 119),(R Z7733 u30 30),(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3750,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1115,Z6118,Z1115,Z1115⟩,⟨Z2151,(R Z7114 u46 46),Z2151,Z2151⟩,Z2903⟩,⟨⟨(R Z466 u14 14),Z4292,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1322,(R Z6398 u64 64),Z1322,Z1322⟩,⟨(R Z2316 u46 46),(R Z7410 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R u124 Z3092 124)⟩,⟨⟨(R u78 Z695 78),(R (R Z5137 u63 63) u102 102),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u87 Z1594 87),(R Z6614 u46 46),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2497,(R Z7639 u46 46),Z2497,Z2497⟩,Z3351⟩,⟨⟨Z903,(R (R Z5782 u63 63) u106 106),Z903,Z903⟩,⟨(R u68 Z1859 68),Z6857,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u124 Z2697 124),(R (R Z7763 u30 30) u46 46),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3568⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34942 ok34942)
