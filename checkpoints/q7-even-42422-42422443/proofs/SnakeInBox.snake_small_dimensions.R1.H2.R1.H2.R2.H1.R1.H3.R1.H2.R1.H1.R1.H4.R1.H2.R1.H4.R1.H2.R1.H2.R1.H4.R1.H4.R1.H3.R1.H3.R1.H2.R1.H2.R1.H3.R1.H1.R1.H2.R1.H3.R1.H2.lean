import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s28489 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3342681) (lf 548869) (lf 548869)) (node (lf 30239724216359) (lf 9371756733043346669614) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638143177) (lf 1022435875957178438) (lf 15638143177) (lf 15638143177)) (node (lf 2056431) (lf 1153024871048380472) (lf 2056431) (lf 2056431))) (node (node (lf 1646745) (lf 783720902088310828) (lf 1646745) (lf 1646745)) (node (lf 130304007577765) (lf 9298185936127558189114) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 7674566188674247294990) (lf 1712209) (lf 1712209)) (lf 974965)) (node (node (lf 7674638256168252850316) (lf 442375) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101716973740197) (lf 1022405085873045518) (lf 101716973740197) (lf 101716973740197)) (node (lf 189121973256216) (lf 855774099220496406) (lf 189121973256216) (lf 189121973256216)) (lf 14020088513050675216444)) (node (node (lf 14832377997) (lf 1135032459349426276) (lf 14832377997) (lf 14832377997)) (node (lf 4094107697) (lf 1022424878559035428) (lf 4094107697) (lf 4094107697)) (node (lf 107598678076773038304280644) (lf 1153042461624074272) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195173))) (node (node (node (lf 1204359) (lf 3211625) (lf 1204359) (lf 1204359)) (node (lf 3288670247) (lf 1135006070465806388) (lf 3288670247) (lf 3288670247)) (node (lf 42336231399437) (lf 140754334580840) (lf 42336231399437) (lf 42336231399437)) (node (lf 2072813) (lf 7969885255928744820796) (lf 2072813) (lf 2072813))) (node (node (lf 9887797105876965343236) (lf 1135001673023848492) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318524510375) (lf 9371927887421373104206) (lf 97318524510375) (lf 97318524510375)) (node (lf 1794259) (lf 855787292823355406) (lf 1794259) (lf 1794259)) (lf 1859795)) (node (node (lf 47830836387863) (lf 1035930177937129530) (lf 47830836387863) (lf 47830836387863)) (node (lf 11511025036863824265240) (lf 124805307432980) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224371956933029675210) (lf 999903580947988502) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 140203773386943)) (node (node (lf 105014166282391) (lf 10603642910) (lf 105014166282391) (lf 105014166282391)) (node (lf 55530505183301) (lf 1044959919260631078) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777095) (lf 140750240383012) (lf 131407277777095) (lf 131407277777095)) (lf 3457327))) (node (node (node (lf 1613957) (lf 3219847) (lf 1613957) (lf 1613957)) (node (lf 12416589993) (lf 139650057355316) (lf 12416589993) (lf 12416589993)) (node (lf 8117504253868195217548) (lf 855780695619272716) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958119) (lf 140750643249220) (lf 1958119) (lf 1958119))) (node (node (lf 96216999387275) (lf 11678048302) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715651726) (lf 125358956118106) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1761367) (lf 8560289127390813863950) (lf 1761367) (lf 1761367)) (lf 2023639)) (node (node (lf 2214797335) (lf 13825531982) (lf 2214797335) (lf 2214797335)) (node (lf 9224227824150620029098) (lf 1022408384944848918) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909938719) (lf 855774099891585056) (lf 52232909938719) (lf 52232909938719)) (lf 3260681)) (node (node (lf 2214846489) (lf 125354929586206) (lf 2214846489) (lf 2214846489)) (node (lf 98531217821732469624815622) (lf 124807321944120) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1621353597059530792) (lf 140750240399398) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3391803))) (node (node (node (lf 598041) (lf 783713205641134110) (lf 598041) (lf 598041)) (node (lf 6862972516324592599178) (lf 15301640246) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912858267791) (lf 720654007852498958) (lf 114912858267791) (lf 114912858267791)) (node (lf 17248919785) (lf 7969930297422576746566) (lf 17248919785) (lf 17248919785))) (node (node (lf 2214731789) (lf 12080021511) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 1022399588180606988) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631447) (lf 140750105313300) (lf 122609976631447) (lf 122609976631447)) (lf 140753998905528)) (node (node (lf 1302667) (lf 1026940570734198874) (lf 1302667) (lf 1302667)) (node (lf 16980091067) (lf 1022420480244023328) (lf 16980091067) (lf 16980091067)) (node (lf 140202699514015) (lf 8191201133424225517600) (lf 140202699514015) (lf 140202699514015)) (lf 3293461)) (node (node (lf 88253503491431971867082756) (lf 9371783753541599313964) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028807) (lf 140754334220348) (lf 7047028807) (lf 7047028807)) (node (lf 1007725) (lf 990896383438061616) (lf 1007725) (lf 1007725)) (lf 3260743)))) (node (node (node (node (lf 548871) (lf 3473755) (lf 548871) (lf 548871)) (node (lf 88859811120682653817520134) (lf 112161863598126) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107553867) (lf 140752723689542) (lf 6107553867) (lf 6107553867)) (node (lf 1859755) (lf 140750240546872) (lf 1859755) (lf 1859755))) (node (node (lf 1006739467) (lf 837764097751072812) (lf 1006739467) (lf 1006739467)) (node (lf 103915460010125) (lf 117661435084876) (lf 103915460010125) (lf 103915460010125)) (node (lf 1513254010252492816) (lf 1153009475066789902) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 974931)) (node (node (lf 5570207763) (lf 138547391594550) (lf 5570207763) (lf 5570207763)) (node (lf 103366442524850) (lf 1022418280012775438) (lf 103366442524850) (lf 103366442524850)) (node (lf 14564384921) (lf 6936768487716607623190) (lf 14564384921) (lf 14564384921)) (lf 1153060609606910140)) (node (node (lf 1302559) (lf 1135033558861054054) (lf 1302559) (lf 1302559)) (node (lf 175925887434800) (lf 140754334023716) (lf 175925887434800) (lf 175925887434800)) (node (lf 130307766132901) (lf 855775199671664676) (lf 130307766132901) (lf 130307766132901)) (lf 3162407))) (node (node (node (lf 1335435) (lf 3359083) (lf 1335435) (lf 1335435)) (node (lf 3825541157) (lf 9371783757939645825076) (lf 3825541157) (lf 3825541157)) (node (lf 51132458639373) (lf 8190993956846249820172) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676941) (lf 8117504244514963456060) (lf 15906676941) (lf 15906676941))) (node (node (lf 11610988683) (lf 1144008872412823596) (lf 11610988683) (lf 11610988683)) (node (lf 97318524477583) (lf 8486529207877977800782) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134467) (lf 999903580411117582) (lf 14430134467) (lf 14430134467)) (lf 8389566565)) (node (node (lf 84023517438318590189256710) (lf 1144016568994218042) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1531963) (lf 124806918242324) (lf 1531963) (lf 1531963)) (node (lf 191323345494092) (lf 8117459187627968741398) (lf 191323345494092) (lf 191323345494092)) (lf 2105599)) (node (node (lf 10671546511) (lf 112160789856286) (lf 10671546511) (lf 10671546511)) (node (lf 13490495683) (lf 1022420481317765168) (lf 13490495683) (lf 13490495683)) (node (lf 128108608413863) (lf 855785095410679846) (lf 128108608413863) (lf 128108608413863)) (lf 3375413))) (node (node (node (lf 319495) (lf 3441021) (lf 319495) (lf 319495)) (node (lf 3154485291) (lf 9371981916323250487348) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898083468) (lf 1153022669072302092) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718439) (lf 999913479236993104) (lf 17114718439) (lf 17114718439))) (node (node (lf 113811198697611) (lf 1135002772669693998) (lf 113811198697611) (lf 113811198697611)) (node (lf 3288719405) (lf 9372081016405773746266) (lf 3288719405) (lf 3288719405)) (node (lf 52232641372183) (lf 972859988789870612) (lf 52232641372183) (lf 52232641372183)) (lf 17249001705)) (node (node (lf 3825410069) (lf 1135020364855738446) (lf 3825410069) (lf 3825410069)) (node (lf 8389107771) (lf 1022424877619511318) (lf 8389107771) (lf 8389107771)) (node (lf 69825364418639) (lf 8191102054232423186464) (lf 69825364418639) (lf 69825364418639)) (lf 3195149)) (node (node (lf 88521290481808) (lf 9298194927933650157598) (lf 88521290481808) (lf 88521290481808)) (node (lf 118211393151171) (lf 1044959920468590648) (lf 118211393151171) (lf 118211393151171)) (node (lf 1908967) (lf 1153035864956862502) (lf 1908967) (lf 1908967)) (lf 3522875))) (node (node (node (lf 1187975) (lf 837756401169678366) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 1144052852273938486) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609439695047) (lf 6789077437138304417806) (lf 122609439695047) (lf 122609439695047)) (node (lf 17248919729) (lf 8560262136579375169606) (lf 17248919729) (lf 17248919729))) (node (node (lf 5436088337) (lf 1035926879268028468) (lf 5436088337) (lf 5436088337)) (node (lf 12148170899) (lf 1022413881831981068) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068439) (lf 140751447654420) (lf 135804653068439) (lf 135804653068439)) (lf 1024123)) (node (node (lf 1794195) (lf 15301910628) (lf 1794195) (lf 1794195)) (node (lf 16980091053) (lf 1022425977802244128) (lf 16980091053) (lf 16980091053)) (node (lf 1144036915530023070) (lf 891817190561988640) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3227927)) (node (node (lf 88255274414894044227608580) (lf 117659287601196) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5973352521) (lf 124809469476958) (lf 5973352521) (lf 5973352521)) (node (lf 1007727) (lf 7674728336952530599984) (lf 1007727) (lf 1007727)) (lf 3211601)))) (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (node (lf 127005338427555) (lf 119858445107246) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758980235) (lf 1044959922079203408) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023323630321834) (lf 882809993186279484) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624254603) (lf 963864887183458348) (lf 13624254603) (lf 13624254603)) (node (lf 8707655931444491223180) (lf 138552156323916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027448521) (lf 6936723447322287325198) (lf 14027448521) (lf 14027448521)) (lf 111830139851395718072385586)) (node (node (lf 1466515) (lf 918836587491065914) (lf 1466515) (lf 1466515)) (node (lf 31339772698647) (lf 1022425976594284558) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696389844770185298) (lf 8191183113528157863958) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 2089087)) (node (node (lf 52228882882575) (lf 1144052852743716988) (lf 52228882882575) (lf 52228882882575)) (node (lf 13356277955) (lf 1130506871703568422) (lf 13356277955) (lf 13356277955)) (node (lf 1062977070778040484) (lf 1153018272636338212) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3309863))) (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (node (lf 7046897705) (lf 117659824472116) (lf 7046897705) (lf 7046897705)) (node (lf 112713566560397) (lf 1153003977374351372) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906480301) (lf 8191327249606954909756) (lf 15906480301) (lf 15906480301))) (node (node (lf 13758734477) (lf 837765197128482862) (lf 13758734477) (lf 13758734477)) (node (lf 105015105904807) (lf 9298140915524447191126) (lf 105015105904807) (lf 105015105904807)) (node (lf 14564352197) (lf 8191246159524894654478) (lf 14564352197) (lf 14564352197)) (lf 8523800679)) (node (node (lf 118208171532435) (lf 1026932874152804428) (lf 118208171532435) (lf 118208171532435)) (node (lf 11585104750433446281258) (lf 124807857881108) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 14832853197) (lf 8191291199919214952470) (lf 14832853197) (lf 14832853197)) (lf 3449251)) (node (node (lf 14966579343) (lf 9298086841542593069086) (lf 14966579343) (lf 14966579343)) (node (lf 13758963909) (lf 1022435874480783408) (lf 13758963909) (lf 13758963909)) (node (lf 9076870068535266394278) (lf 1153022670817132582) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522869))) (node (node (node (lf 1368199) (lf 3359103) (lf 1368199) (lf 1368199)) (node (lf 11611234467) (lf 12482723894) (lf 11611234467) (lf 11611234467)) (node (lf 52232238784527) (lf 990896381022142476) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114718383) (lf 1044956072580546652) (lf 17114718383) (lf 17114718383))) (node (node (lf 7600842263877932630150) (lf 98965106638900) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11879702701) (lf 139653412798566) (lf 11879702701) (lf 11879702701)) (node (lf 122610110882003) (lf 972865486348091412) (lf 122610110882003) (lf 122610110882003)) (lf 16577798329)) (node (node (lf 5973155865) (lf 1026938371845161046) (lf 5973155865) (lf 5973155865)) (node (lf 4094074925) (lf 1022439171270885398) (lf 4094074925) (lf 4094074925)) (node (lf 122610245099727) (lf 8191147090228696973344) (lf 122610245099727) (lf 122610245099727)) (lf 3326221)) (node (node (lf 11476967587) (lf 98967589650476) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 138001461510204) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908965) (lf 8191183127821809025072) (lf 1908965) (lf 1908965)) (lf 3522881))) (node (node (node (lf 1187973) (lf 981871589245796382) (lf 1187973) (lf 1187973)) (node (lf 90673421238059478307651620) (lf 9298086856935755857978) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122609439662223) (lf 8117243010447808053262) (lf 122609439662223) (lf 122609439662223)) (node (lf 15638077617) (lf 1153043563685855302) (lf 15638077617) (lf 15638077617))) (node (node (lf 11879456911) (lf 1144013270325116980) (lf 11879456911) (lf 11879456911)) (node (lf 1482805) (lf 1022431474018287628) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 6936696430122569564182) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2072827)) (node (node (lf 981886983952547978) (lf 16912523388) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 140200551866527) (lf 1022439171941974048) (lf 140200551866527) (lf 140200551866527)) (node (lf 843875) (lf 999903581619077152) (lf 843875) (lf 843875)) (lf 3408159)) (node (node (lf 99517413531813) (lf 126455380754476) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399367) (lf 1022425980218163268) (lf 14027399367) (lf 14027399367)) (node (lf 614443) (lf 1153035865627951152) (lf 614443) (lf 614443)) (lf 3408215)))) (node (node (node (node (lf 1204357) (lf 3408231) (lf 1204357) (lf 1204357)) (node (lf 1035923583082487942) (lf 139649654702126) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14698504387) (lf 140754334482524) (lf 14698504387) (lf 14698504387)) (node (lf 8389501005) (lf 999903583498125372) (lf 8389501005) (lf 8389501005))) (node (node (lf 1400971) (lf 11543830572) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 9298122896727891165262) (lf 1433647) (lf 1433647)) (node (lf 941365585509941392) (lf 8191147080333092323342) (lf 941365585509941392) (lf 941365585509941392)) (lf 2023603)) (node (node (lf 10182836929063844724740) (lf 12483354682) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11437512780695877238806) (lf 1044959917650018318) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967087323) (lf 7969840199041750106134) (lf 14967087323) (lf 14967087323)) (lf 1720444884832075870)) (node (node (lf 10805829775) (lf 9297933719155262193694) (lf 10805829775) (lf 10805829775)) (node (lf 14161600707) (lf 1022425978204897318) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 855787294299750436) (lf 57731273252903) (lf 57731273252903)) (lf 3457325))) (node (node (node (lf 303109) (lf 3539315) (lf 303109) (lf 303109)) (node (lf 15637749927) (lf 9298140896832749518900) (lf 15637749927) (lf 15637749927)) (node (lf 130306155323533) (lf 1153009474932572172) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449927727) (lf 1153042463503122492) (lf 7449927727) (lf 7449927727))) (node (node (lf 81604190059559036492267526) (lf 927837189810274350) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403384938639) (lf 138552827412566) (lf 131403384938639) (lf 131403384938639)) (node (lf 14765719762) (lf 1153035863346249742) (lf 14765719762) (lf 14765719762)) (lf 7986798647)) (node (node (lf 963857191877664902) (lf 1144026464598868044) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 105015911276715) (lf 17181728788) (lf 105015911276715) (lf 105015911276715)) (node (lf 16980353229) (lf 1153042460952985622) (lf 16980353229) (lf 16980353229)) (lf 3383707)) (node (node (lf 122608365592727) (lf 9298122870339612098590) (lf 122608365592727) (lf 122608365592727)) (node (lf 1630279) (lf 140749300326448) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1153024869840420902) (lf 1908841) (lf 1908841)) (lf 3522871))) (node (node (node (lf 598023) (lf 3473791) (lf 598023) (lf 598023)) (node (lf 12550791339) (lf 1135020364117164086) (lf 12550791339) (lf 12550791339)) (node (lf 122609573945547) (lf 1153035863212032012) (lf 122609573945547) (lf 122609573945547)) (node (lf 16040927409) (lf 1153030369411907652) (lf 16040927409) (lf 16040927409))) (node (node (lf 1140973581) (lf 927840488345157684) (lf 1140973581) (lf 1140973581)) (node (lf 11879686289) (lf 9372081023002843512934) (lf 11879686289) (lf 11879686289)) (node (lf 122610110881943) (lf 140749836845076) (lf 122610110881943) (lf 122610110881943)) (lf 17248755897)) (node (node (lf 12416458905) (lf 1144031962022789206) (lf 12416458905) (lf 12416458905)) (node (lf 103916399665325) (lf 1022407286104293408) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202699612319) (lf 1153022670414479392) (lf 140202699612319) (lf 140202699612319)) (lf 3178773)) (node (node (lf 12013887651) (lf 11543167020) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 1022431477239513148) (lf 1646665) (lf 1646665)) (node (lf 1908937) (lf 8191201142220318539824) (lf 1908937) (lf 1908937)) (lf 3342661))) (node (node (node (lf 1253521) (lf 1035914784774340638) (lf 1253521) (lf 1253521)) (node (lf 97318390292621) (lf 125356808634426) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781587041621250719886) (lf 6493974567954688507918) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1071986469257216176) (lf 8191345279398627213400) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 14026940557) (lf 112159112134710) (lf 14026940557) (lf 14026940557)) (node (lf 33538661720085) (lf 140752723214348) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777753) (lf 8191075027137100775446) (lf 1777753) (lf 1777753)) (lf 2072701)) (node (node (lf 1548429) (lf 17046741118) (lf 1548429) (lf 1548429)) (node (lf 139650796044446) (lf 1022408385884373028) (lf 139650796044446) (lf 139650796044446)) (node (lf 1859747) (lf 1153030366995988512) (lf 1859747) (lf 1859747)) (lf 3244321)) (node (node (lf 8412526037914533249156) (lf 9298194935630231552044) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270277) (lf 1044959921273897028) (lf 14564270277) (lf 14564270277)) (node (lf 2056429) (lf 1153043562209460272) (lf 2056429) (lf 2056429)) (lf 3211609))))) (node (node (node (node (node (lf 90119) (lf 3359067) (lf 90119) (lf 90119)) (node (lf 56628540203047) (lf 11677384750) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 1022438074980466758) (lf 1663051) (lf 1663051)) (node (lf 1958091) (lf 936853188446388280) (lf 1958091) (lf 1958091))) (node (node (lf 1646761) (lf 810742499852582956) (lf 1646761) (lf 1646761)) (node (lf 103915728511117) (lf 9371972912422530613306) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535523156041) (lf 8117288046444081840142) (lf 44535523156041) (lf 44535523156041)) (lf 958547)) (node (node (lf 1204243) (lf 1105974) (lf 1204243) (lf 1204243)) (node (lf 103915996995749) (lf 1022407284896333838) (lf 103915996995749) (lf 103915996995749)) (node (lf 1777879) (lf 8191093041535610290198) (lf 1777879) (lf 1777879)) (lf 14020088513050138345532)) (node (node (lf 14832607393) (lf 1135032459483644004) (lf 14832607393) (lf 14832607393)) (node (lf 4094107681) (lf 1022431475628900388) (lf 4094107681) (lf 4094107681)) (node (lf 107598678076773038304280612) (lf 8560289137286418513952) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227941))) (node (node (node (lf 1335431) (lf 3228009) (lf 1335431) (lf 1335431)) (node (lf 3825541159) (lf 102266661453876) (lf 3825541159) (lf 3825541159)) (node (lf 51132727140421) (lf 5903597691702104670220) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941709) (lf 8191246184813662093372) (lf 1941709) (lf 1941709))) (node (node (lf 81000834017446539126980612) (lf 1135001672419213319) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015240155307) (lf 125358150811726) (lf 105015240155307) (lf 105015240155307)) (node (lf 1728707) (lf 8191201123528620867598) (lf 1728707) (lf 1728707)) (lf 1859763)) (node (node (lf 30238650327059) (lf 1135009369605242938) (lf 30238650327059) (lf 30238650327059)) (node (lf 12416622761) (lf 124805575901204) (lf 12416622761) (lf 12416622761)) (node (lf 1810525) (lf 140750240268310) (lf 1810525) (lf 1810525)) (lf 9445881521099734106334)) (node (node (lf 105014166282383) (lf 1134993975837900830) (lf 105014166282383) (lf 105014166282383)) (node (lf 11953832472922519257092) (lf 140752723427366) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407277777063) (lf 1153035864822644772) (lf 131407277777063) (lf 131407277777063)) (lf 3522863))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 15637815465) (lf 9298185932829023305780) (lf 15637815465) (lf 15637815465)) (node (lf 8707800064226900869260) (lf 8191147079233580695564) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2089199) (lf 990900782424096838) (lf 2089199) (lf 2089199))) (node (node (lf 96217938927759) (lf 1026916381478387758) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959783715618958) (lf 126458467762266) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232775721031) (lf 1153043559927758862) (lf 52232775721031) (lf 52232775721031)) (lf 17114783975)) (node (node (lf 3825410071) (lf 1026933973664432206) (lf 3825410071) (lf 3825410071)) (node (lf 1548349) (lf 1022413882503069718) (lf 1548349) (lf 1548349)) (node (lf 69825364451407) (lf 8191093047033168429088) (lf 69825364451407) (lf 69825364451407)) (lf 3293449)) (node (node (lf 1297054836638023696) (lf 126454441230366) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 98531217821735768226848774) (lf 1022424879901212728) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1621353596925313064) (lf 1153029267886997542) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3440955))) (node (node (node (lf 598057) (lf 810734803271188510) (lf 598057) (lf 598057)) (node (lf 1417261) (lf 15435874358) (lf 1417261) (lf 1417261)) (node (lf 131406606508239) (lf 999877188910219278) (lf 131406606508239) (lf 131406606508239)) (node (lf 15906709713) (lf 8560226107782356140102) (lf 15906709713) (lf 15906709713))) (node (node (lf 3288473613) (lf 12080701492) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 1022405085738827788) (lf 3959873587) (lf 3959873587)) (node (lf 118211661586583) (lf 120959030493204) (lf 118211661586583) (lf 118211661586583)) (lf 135255501242552)) (node (node (lf 1532063) (lf 1026940570868416602) (lf 1532063) (lf 1532063)) (node (lf 12685058221) (lf 124807321747488) (lf 12685058221) (lf 12685058221)) (node (lf 1144036915530088654) (lf 8560136014899087638560) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3326229)) (node (node (lf 88255274378863047984037892) (lf 112161729380396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416069) (lf 124807724646468) (lf 5436416069) (lf 5436416069)) (node (lf 893003) (lf 999903582692818992) (lf 893003) (lf 893003)) (lf 3342663)))) (node (node (node (node (lf 155659) (lf 3490139) (lf 155659) (lf 155659)) (node (lf 88859811120685952419553286) (lf 113261375242286) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13893214411) (lf 140754334302278) (lf 13893214411) (lf 13893214411)) (node (lf 2056395) (lf 8191246182614638837816) (lf 2056395) (lf 2056395))) (node (node (lf 9597722763) (lf 918828890909671468) (lf 9597722763) (lf 9597722763)) (node (lf 130303739076749) (lf 119860458373196) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513254010118275088) (lf 855774098683625486) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 974899)) (node (node (lf 1237139) (lf 138547525812278) (lf 1237139) (lf 1237139)) (node (lf 101167217918116) (lf 1022420479036063758) (lf 101167217918116) (lf 101167217918116)) (node (lf 1777865) (lf 855780696290361366) (lf 1777865) (lf 1777865)) (lf 1153060609606779068)) (node (node (lf 18144022421519) (lf 1135033558995271782) (lf 18144022421519) (lf 18144022421519)) (node (lf 175925887434784) (lf 1022413883576811558) (lf 175925887434784) (lf 175925887434784)) (node (lf 128108474179749) (lf 1153012775078117412) (lf 128108474179749) (lf 128108474179749)) (lf 3211559))) (node (node (node (lf 1597579) (lf 3391851) (lf 1597579) (lf 1597579)) (node (lf 7046766629) (lf 112162266251316) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082885) (lf 1152999579327774732) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676909) (lf 8191291220809935880252) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552835723) (lf 810743599364210734) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015240155279) (lf 9298194954321929224270) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 140750240202766) (lf 14430134419) (lf 14430134419)) (lf 8389566517)) (node (node (lf 84023517546404981246148614) (lf 981896878013235276) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11585104750433446281258) (lf 124807186710548) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 14832853197) (lf 8191246163922941165590) (lf 14832853197) (lf 14832853197)) (lf 2105597)) (node (node (lf 12819095703) (lf 7896134291938117009438) (lf 12819095703) (lf 12819095703)) (node (lf 13758931139) (lf 1022424879364341808) (lf 13758931139) (lf 13758931139)) (node (lf 131407143297191) (lf 7231952430489609371686) (lf 131407143297191) (lf 131407143297191)) (lf 3391797))) (node (node (node (lf 581639) (lf 3473789) (lf 581639) (lf 581639)) (node (lf 3959791659) (lf 9372080995515052818484) (lf 3959791659) (lf 3959791659)) (node (lf 1695823) (lf 855787292689137676) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 140751448555600) (lf 16040911055) (lf 16040911055))) (node (node (lf 113811198828687) (lf 1144009971790233646) (lf 113811198828687) (lf 113811198828687)) (node (lf 3288703017) (lf 138553766936676) (lf 3288703017) (lf 3288703017)) (node (lf 103367511432038939215151174) (lf 999881586956746772) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17249001689)) (node (node (lf 5972893717) (lf 1144027564110495822) (lf 5972893717) (lf 5972893717)) (node (lf 33539064504365) (lf 1022425977131155478) (lf 33539064504365) (lf 33539064504365)) (node (lf 52232641437727) (lf 1153012774809681952) (lf 52232641437727) (lf 52232641437727)) (lf 3244301)) (node (node (lf 1335331) (lf 95669054717996) (lf 1335331) (lf 1335331)) (node (lf 127007486173379) (lf 140752723574840) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638257865) (lf 8191345251910836518950) (lf 15638257865) (lf 15638257865)) (lf 3350935))) (node (node (node (lf 1253511) (lf 918821194462494750) (lf 1253511) (lf 1253511)) (node (lf 33538393350157) (lf 112162668904506) (lf 33538393350157) (lf 33538393350157)) (node (lf 113813078204559) (lf 6936651389728249266190) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906513073) (lf 1153040265150922822) (lf 15906513073) (lf 15906513073))) (node (node (lf 5436219409) (lf 1035926879402246196) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 1022418279878557708) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 140751984590868) (lf 135804116066455) (lf 135804116066455)) (lf 1040507)) (node (node (lf 1532043) (lf 15301927012) (lf 1532043) (lf 1532043)) (node (lf 1135011022429913260) (lf 1022431475360464928) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1144036915261587614) (lf 936853186835775520) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3277079)) (node (node (lf 99517413499043) (lf 9298122878036193493036) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047094345) (lf 138003609010270) (lf 7047094345) (lf 7047094345)) (node (lf 909387) (lf 1153029268558086192) (lf 909387) (lf 909387)) (lf 3244369)))) (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (node (lf 783718705347707014) (lf 125356003328046) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13893198019) (lf 140754334384208) (lf 13893198019) (lf 13893198019)) (node (lf 8389501029) (lf 891817192441036860) (lf 8389501029) (lf 8389501029))) (node (node (lf 1171595) (lf 981879285827190828) (lf 1171595) (lf 1171595)) (node (lf 8707709976289488486540) (lf 139651667968076) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448465) (lf 1153012773601722382) (lf 14027448465) (lf 14027448465)) (lf 2056439)) (node (node (lf 1728659) (lf 927843786880041018) (lf 1728659) (lf 1728659)) (node (lf 11437233557518980268054) (lf 1022431474152505358) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 12765696389844770185290) (lf 1153022669743390742) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 14093884496544902529118)) (node (node (lf 1288081172622204950) (lf 1144052852877934716) (lf 1288081172622204950) (lf 1288081172622204950)) (node (lf 13624713411) (lf 124807321796646) (lf 13624713411) (lf 13624713411)) (node (lf 1044961022799544484) (lf 7305739405685070168100) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3326247))) (node (node (node (lf 7158066364012550996100) (lf 3359091) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 9298122882434240004148) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301381) (lf 855771899526119436) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 8560262131081817030716) (lf 1957999) (lf 1957999))) (node (node (lf 7527046280383705464964) (lf 837765197262700590) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 96218744414351) (lf 9371927891819419615318) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832787653) (lf 1153030365788028942) (lf 14832787653) (lf 14832787653)) (lf 8523800663)) (node (node (lf 711652314142883974) (lf 1026932871938015239) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1414197357163462698) (lf 124808529051668) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 16980353229) (lf 1153035863883120662) (lf 16980353229) (lf 16980353229)) (lf 3482023)) (node (node (lf 14966841503) (lf 9371873817837565493278) (lf 14966841503) (lf 14966841503)) (node (lf 15369576645) (lf 1022438073504071728) (lf 15369576645) (lf 15369576645)) (node (lf 8781695141208057757862) (lf 855787294433968166) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3408183))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 12550774955) (lf 1026922976333217846) (lf 12550774955) (lf 12550774955)) (node (lf 52232104501263) (lf 8191237151226128269324) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040714415) (lf 140752388079710) (lf 16040714415) (lf 16040714415))) (node (node (lf 7600842271574581174406) (lf 837768495663366196) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11879702697) (lf 139654889193596) (lf 11879702697) (lf 11879702697)) (node (lf 119311441748167) (lf 999887084514967572) (lf 119311441748167) (lf 119311441748167)) (lf 16577667257)) (node (node (lf 10805780631) (lf 1035945570965700694) (lf 10805780631) (lf 10805780631)) (node (lf 8389107765) (lf 1130525562327777302) (lf 8389107765) (lf 8389107765)) (node (lf 140202699612375) (lf 1153018272367902752) (lf 140202699612375) (lf 140202699612375)) (lf 3162383)) (node (node (lf 12013838499) (lf 8412526040109193527340) (lf 12013838499) (lf 12013838499)) (node (lf 8486466154191170060422) (lf 1022424880169648188) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241481) (lf 1153022671488221232) (lf 15638241481) (lf 15638241481)) (lf 3547567))) (node (node (node (lf 1253509) (lf 10604290078) (lf 1253509) (lf 1253509)) (node (lf 90673421238059478307651596) (lf 117660227125306) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131405532684431) (lf 8191029986742780477454) (lf 131405532684431) (lf 131405532684431)) (node (lf 17248690353) (lf 8560262142076933308496) (lf 17248690353) (lf 17248690353))) (node (node (lf 14026940559) (lf 1144013270459334708) (lf 14026940559) (lf 14026940559)) (node (lf 33538930286629) (lf 1022435872064864268) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076770979996205891734) (lf 855771900197208086) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2089211)) (node (node (lf 1319053) (lf 16912449543) (lf 1319053) (lf 1319053)) (node (lf 140200551768223) (lf 1044959918857977888) (lf 140200551768223) (lf 140200551768223)) (node (lf 1876195) (lf 1044939577892864032) (lf 1876195) (lf 1876195)) (lf 3522847)) (node (node (lf 125906229502117) (lf 138550008840236) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564270279) (lf 1022431477776384068) (lf 14564270279) (lf 14564270279)) (node (lf 109412288176133264657432618) (lf 1153040263674527792) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3424615) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 9371972905825460846638) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698504331) (lf 1044959923018727518) (lf 14698504331) (lf 14698504331)) (node (lf 8389500973) (lf 1044939579771912252) (lf 8389500973) (lf 8389500973))) (node (node (lf 1663115) (lf 1026915281966759980) (lf 1663115) (lf 1663115)) (node (lf 26941189316623) (lf 9371909873022863589454) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728595) (lf 1153018271159943182) (lf 1728595) (lf 1728595)) (lf 2056419)) (node (node (lf 1243022085866012676) (lf 1026922978548154426) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1515577) (lf 140752723230734) (lf 1515577) (lf 1515577)) (node (lf 14832853195) (lf 8191201127926667378710) (lf 14832853195) (lf 14832853195)) (lf 14093884496544902529118)) (node (node (lf 12819112095) (lf 95668115193886) (lf 12819112095) (lf 12819112095)) (node (lf 14161633475) (lf 1022431475763118118) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 8117414159328276348964) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522861))) (node (node (node (lf 565253) (lf 3252619) (lf 565253) (lf 565253)) (node (lf 11879653541) (lf 125356405981236) (lf 11879653541) (lf 11879653541)) (node (lf 121509793800333) (lf 855774098549407756) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735119) (lf 8560289152679581302844) (lf 8523735119) (lf 8523735119))) (node (node (lf 81605370651179753903570950) (lf 963865986695086126) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 7010555477762724118670) (lf 139652339056726) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14497235140) (lf 1153040261392826382) (lf 14497235140) (lf 14497235140)) (lf 7986667575)) (node (node (lf 963857191810515078) (lf 963883579015348302) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819325107) (lf 17181925396) (lf 12819325107) (lf 12819325107)) (node (lf 1826911) (lf 8560289131788860375062) (lf 1826911) (lf 1826911)) (lf 3178761)) (node (node (lf 122608365592719) (lf 9371909846634584522782) (lf 122608365592719) (lf 122608365592719)) (node (lf 56630687948871) (lf 140752723509296) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273498697) (lf 882809991709884454) (lf 57731273498697) (lf 57731273498697)) (lf 3178809))) (node (node (node (lf 335889) (lf 3506559) (lf 335889) (lf 335889)) (node (lf 11745452171) (lf 14362001462) (lf 11745452171) (lf 11745452171)) (node (lf 114912858300559) (lf 1153040261258608652) (lf 114912858300559) (lf 114912858300559)) (node (lf 17248936145) (lf 8191291225207982391364) (lf 17248936145) (lf 17248936145))) (node (node (lf 2214731791) (lf 981883683739484212) (lf 2214731791) (lf 2214731791)) (node (lf 797232803100295312) (lf 124805308178464) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 135804250415303) (lf 104466221596692) (lf 135804250415303) (lf 135804250415303)) (lf 15638143161)) (node (node (lf 14563942553) (lf 1144031962157006934) (lf 14563942553) (lf 14563942553)) (node (lf 12685107381) (lf 1022408385615937568) (lf 12685107381) (lf 12685107381)) (node (lf 140202699579599) (lf 855787294031314976) (lf 140202699579599) (lf 140202699579599)) (lf 3195157)) (node (node (lf 8338730055520019054755) (lf 102266124582956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899528773) (lf 1044959920737026108) (lf 4899528773) (lf 4899528773)) (node (lf 1908905) (lf 1153024870511509552) (lf 1908905) (lf 1908905)) (lf 3162439))) (node (node (node (lf 1384593) (lf 1134993976576671774) (lf 1384593) (lf 1384593)) (node (lf 95119232770189) (lf 126456320278586) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297806) (lf 6789122473134578204686) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153052362329948336) (lf 1153042465382170712) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 11879587985) (lf 113258757996598) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025198314593337380) (lf 140754333827084) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1549287205854838808) (lf 8560009908611962896406) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 68727329235005)) (node (node (lf 1810573) (lf 17046683655) (lf 1810573) (lf 1810573)) (node (lf 1144019321196232862) (lf 1022418281489170468) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1876069) (lf 8191291205416773091360) (lf 1876069) (lf 1876069)) (lf 3277089)) (node (node (lf 8412526040113556504708) (lf 9371981911925203976236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638012101) (lf 140752723673156) (lf 15638012101) (lf 15638012101)) (node (lf 1941707) (lf 1153049059767681072) (lf 1941707) (lf 1941707)) (lf 3227993))))) (node (node (node (node (node (lf 155655) (lf 3391835) (lf 155655) (lf 155655)) (node (lf 88858040197222780681601030) (lf 102266258800686) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5302231115) (lf 1022439174492110918) (lf 5302231115) (lf 5302231115)) (node (lf 1958059) (lf 990896383974932536) (lf 1958059) (lf 1958059))) (node (node (lf 7379454317793767374980) (lf 94566925910060) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130304812916909) (lf 9298194943326812946490) (lf 130304812916909) (lf 130304812916909)) (node (lf 12396576851988690042896) (lf 8191075022739054264334) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 958515)) (node (node (lf 1543675923) (lf 125353251864630) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447589) (lf 1022408384407977998) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564384921) (lf 8191102048734865047574) (lf 14564384921) (lf 14564384921)) (lf 114852565098911132447113276)) (node (node (lf 14832607373) (lf 1144039658604183652) (lf 14832607373) (lf 14832607373)) (node (lf 4094042145) (lf 1044959919126413348) (lf 4094042145) (lf 4094042145)) (node (lf 107598678076771388835266596) (lf 1153043561135718432) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3260709))) (node (node (node (lf 1597575) (lf 3260777) (lf 1597575) (lf 1597575)) (node (lf 7046766631) (lf 8412553066105004310580) (lf 7046766631) (lf 7046766631)) (node (lf 44535388872717) (lf 6936615359831718608908) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941677) (lf 8560181066288524214332) (lf 1941677) (lf 1941677))) (node (node (lf 9887797121270128132100) (lf 1135001673158066220) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 97318524510351) (lf 138552290541646) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728659) (lf 1153024868229808142) (lf 1728659) (lf 1728659)) (lf 1728691)) (node (node (lf 47832447049751) (lf 1135009369739460666) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416622745) (lf 124805710135316) (lf 12416622745) (lf 12416622745)) (node (lf 68725718605901) (lf 7969876227838769135638) (lf 68725718605901) (lf 68725718605901)) (lf 9445881521099734106302)) (node (node (lf 122606352326799) (lf 102265185058846) (lf 122606352326799) (lf 122606352326799)) (node (lf 97926681079912863791333380) (lf 140754334040102) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288199) (lf 8191147093527231856678) (lf 135805324288199) (lf 135805324288199)) (lf 3244337))) (node (node (node (lf 122887) (lf 3391869) (lf 122887) (lf 122887)) (node (lf 15637881001) (lf 9371972909123995729972) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898132620) (lf 1153018271025725452) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958095) (lf 999907981678854214) (lf 1958095) (lf 1958095))) (node (node (lf 113810124972175) (lf 1035923580733145134) (lf 113810124972175) (lf 113810124972175)) (node (lf 8781505959233624260750) (lf 138553095848026) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232775720983) (lf 1153049057485979662) (lf 52232775720983) (lf 52232775720983)) (lf 17114783959)) (node (node (lf 5972893719) (lf 1026933973798649934) (lf 5972893719) (lf 5972893719)) (node (lf 4094124085) (lf 1022418280549646358) (lf 4094124085) (lf 4094124085)) (node (lf 52232909873183) (lf 1153011675298037792) (lf 52232909873183) (lf 52232909873183)) (lf 3326217)) (node (node (lf 10805829785) (lf 138549069316126) (lf 10805829785) (lf 10805829785)) (node (lf 127007486189767) (lf 1022425979412856888) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257893) (lf 8191246172719034187814) (lf 15638257893) (lf 15638257893)) (lf 3473723))) (node (node (node (lf 79791760605869320014184452) (lf 810734803405406238) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538124898317) (lf 16912449590) (lf 33538124898317) (lf 33538124898317)) (node (lf 122609573945487) (lf 140747017977870) (lf 122609573945487) (lf 122609573945487)) (node (lf 15906709681) (lf 1153035867104346182) (lf 15906709681) (lf 15906709681))) (node (node (lf 5435957261) (lf 1026919680013271092) (lf 5435957261) (lf 5435957261)) (node (lf 12550840499) (lf 1022407284762116108) (lf 12550840499) (lf 12550840499)) (node (lf 135804653068487) (lf 122058542137364) (lf 135804653068487) (lf 135804653068487)) (lf 140753059381432)) (node (node (lf 1794207) (lf 1135026961925505114) (lf 1794207) (lf 1794207)) (node (lf 139100905971885) (lf 138001461280800) (lf 139100905971885) (lf 139100905971885)) (node (lf 1004422578034032798) (lf 1153024869437767712) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3162391)) (node (node (lf 88255274414891845003001860) (lf 113261241024556) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286981) (lf 124808529952848) (lf 5973286981) (lf 5973286981)) (node (lf 892971) (lf 1044939578966605872) (lf 892971) (lf 892971)) (lf 3440975)))) (node (node (node (node (lf 286731) (lf 3539291) (lf 286731) (lf 286731)) (node (lf 127004935774371) (lf 117659421818926) (lf 127004935774371) (lf 127004935774371)) (node (lf 13758980291) (lf 1022435876628267088) (lf 13758980291) (lf 13758980291)) (node (lf 2056363) (lf 8191345261806441168952) (lf 2056363) (lf 2056363))) (node (node (lf 1155211) (lf 918828887084204039) (lf 1155211) (lf 1155211)) (node (lf 6936768500368374268044) (lf 125358016593996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448525) (lf 8191093037137563779086) (lf 14027448525) (lf 14027448525)) (lf 811059)) (node (node (lf 12013723795) (lf 139646903238710) (lf 12013723795) (lf 12013723795)) (node (lf 103366241173668) (lf 124807321600014) (lf 103366241173668) (lf 103366241173668)) (node (lf 1777817) (lf 8191147084731138834454) (lf 1777817) (lf 1777817)) (lf 9445872513899808129212)) (node (node (lf 52229017165847) (lf 1144040758115811430) (lf 52229017165847) (lf 52229017165847)) (node (lf 175925887369248) (lf 1022418281623388198) (lf 175925887369248) (lf 175925887369248)) (node (lf 130307497435301) (lf 855780697229885476) (lf 130307497435301) (lf 130307497435301)) (lf 3227943))) (node (node (node (lf 1335443) (lf 3457387) (lf 1335443) (lf 1335443)) (node (lf 3825606697) (lf 113261777895476) (lf 3825606697) (lf 3825606697)) (node (lf 121510062301387) (lf 882782497342128140) (lf 121510062301387) (lf 121510062301387)) (node (lf 16980484301) (lf 1153035866433257532) (lf 16980484301) (lf 16980484301))) (node (node (lf 11611021453) (lf 95666437537838) (lf 11611021453) (lf 11611021453)) (node (lf 131404458762415) (lf 9372081009808703979598) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698569923) (lf 7969876223440722624526) (lf 14698569923) (lf 14698569923)) (lf 7852564533)) (node (node (lf 84023517546408279848181766) (lf 13691297868) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1414197357230645298) (lf 15235268628) (lf 1414197357230645298) (lf 1414197357230645298)) (node (lf 16980353243) (lf 1153030366324899862) (lf 16980353243) (lf 16980353243)) (lf 3227907)) (node (node (lf 14966579351) (lf 8043708244528061857822) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 1022425978875985968) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805189808295) (lf 8191183122324250886182) (lf 135805189808295) (lf 135805189808295)) (lf 3424565))) (node (node (node (lf 1171591) (lf 3506557) (lf 1171591) (lf 1171591)) (node (lf 3959808043) (lf 927843783054671926) (lf 3959808043) (lf 3959808043)) (node (lf 52232238784583) (lf 8191201122429109239820) (lf 52232238784583) (lf 52232238784583)) (node (lf 16040911023) (lf 999917877283504216) (lf 16040911023) (lf 16040911023))) (node (node (lf 6420178585566483398790) (lf 1144009971924451374) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3288702993) (lf 139653278580836) (lf 3288702993) (lf 3288702993)) (node (lf 103367511432038939215151126) (lf 846764694902669332) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17249001657)) (node (node (lf 3825475609) (lf 14362386518) (lf 3825475609) (lf 3825475609)) (node (lf 68723570860085) (lf 1022431474689376278) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364418591) (lf 6936768493214165762080) (lf 69825364418591) (lf 69825364418591)) (lf 3260685)) (node (node (lf 2617548835) (lf 9371729710346070769708) (lf 2617548835) (lf 2617548835)) (node (lf 127008023109831) (lf 140754334187576) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257865) (lf 1153042462026727462) (lf 15638257865) (lf 15638257865)) (lf 3375425))) (node (node (node (lf 1384583) (lf 927828393717252126) (lf 1384583) (lf 1384583)) (node (lf 33538124849165) (lf 8043708259921224646714) (lf 33538124849165) (lf 33538124849165)) (node (lf 122609439694991) (lf 855766402102116366) (lf 122609439694991) (lf 122609439694991)) (node (lf 17248886993) (lf 8191345269503022563398) (lf 17248886993) (lf 17248886993))) (node (node (lf 9731956877) (lf 1135006071070359604) (lf 9731956877) (lf 9731956877)) (node (lf 12550824083) (lf 1022424876948422668) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571270) (lf 6493974572352735019030) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1007707)) (node (node (lf 1794187) (lf 15436128358) (lf 1794187) (lf 1794187)) (node (lf 105015911243935) (lf 1022435873407041568) (lf 105015911243935) (lf 105015911243935)) (node (lf 9371950412022486253726) (lf 972881983854805024) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3293463)) (node (node (lf 125905692565667) (lf 119858310889516) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047159881) (lf 127558584090728) (lf 7047159881) (lf 7047159881)) (node (lf 909355) (lf 8191246178216592326704) (lf 909355) (lf 909355)) (lf 3260753)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 126455514972206) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698537163) (lf 1044959922616074328) (lf 14698537163) (lf 14698537163)) (node (lf 7315693645) (lf 936853188714823740) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476787339) (lf 11543814188) (lf 11476787339) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 8043744299713359953998) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027432137) (lf 6936768483318561112078) (lf 14027432137) (lf 14027432137)) (lf 2023651)) (node (node (lf 10182836929063844724740) (lf 981886982274367546) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11437512781245968695334) (lf 1022438071222370318) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 12765696388745191374922) (lf 855787293360226326) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 1720444884832141422)) (node (node (lf 1288081172555022350) (lf 6862963501421172195358) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 14161584323) (lf 138001461329958) (lf 14161584323) (lf 14161584323)) (node (lf 1062975421309026468) (lf 8191183121224739258404) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3375405))) (node (node (node (lf 106501) (lf 3391859) (lf 106501) (lf 106501)) (node (lf 11879653543) (lf 119858847760436) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323589) (lf 7674566187574735667212) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735143) (lf 1153040264479834172) (lf 8523735143) (lf 8523735143))) (node (node (lf 1171471) (lf 918829990421299246) (lf 1171471) (lf 1171471)) (node (lf 105015105904783) (lf 125358687682646) (lf 105015105904783) (lf 105015105904783)) (node (lf 14832836805) (lf 7969930266636251168782) (lf 14832836805) (lf 14832836805)) (lf 8523800631)) (node (node (lf 7895918115861830975622) (lf 1035940071326973957) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819341499) (lf 124809065988116) (lf 12819341499) (lf 12819341499)) (node (lf 1810637) (lf 8117540252421261557782) (lf 1810637) (lf 1810637)) (lf 3514795)) (node (node (lf 105014031999119) (lf 8043744273325080887326) (lf 105014031999119) (lf 105014031999119)) (node (lf 15369609413) (lf 1022439173015715888) (lf 15369609413) (lf 15369609413)) (node (lf 9076843046387410583718) (lf 7969840207837843128358) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424567))) (node (node (node (lf 204807) (lf 3408255) (lf 204807) (lf 204807)) (node (lf 11611234443) (lf 13690830902) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644900102929465414) (lf 1153030365653811212) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17248936169) (lf 140753059168360) (lf 17248936169) (lf 17248936169))) (node (node (lf 7600842271574514024582) (lf 837768495797583924) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11879702673) (lf 9371981942711529554020) (lf 11879702673) (lf 11879702673)) (node (lf 122610110881991) (lf 140748226035732) (lf 122610110881991) (lf 122610110881991)) (lf 17248887001)) (node (node (lf 12416393367) (lf 1035945571099918422) (lf 12416393367) (lf 12416393367)) (node (lf 8389107757) (lf 1044959918186889238) (lf 8389107757) (lf 8389107757)) (node (lf 122610245099679) (lf 855785095008026656) (lf 122610245099679) (lf 122610245099679)) (lf 3211535)) (node (node (lf 11476983971) (lf 9297969755648862617644) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489772093574) (lf 1022425979681292348) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15638241449) (lf 855787295105056816) (lf 15638241449) (lf 15638241449)) (lf 3227973))) (node (node (node (lf 1384581) (lf 10604306462) (lf 1384581) (lf 1384581)) (node (lf 97318390292645) (lf 9298122885732774887482) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125297862) (lf 8559964868217642598414) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153052362330144976) (lf 8191345275000580702288) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 10805715085) (lf 102263507337270) (lf 10805715085) (lf 10805715085)) (node (lf 33538930286613) (lf 1022439170599796748) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061472918) (lf 7969714098252183502870) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2056411)) (node (node (lf 1548449) (lf 16912539772) (lf 1548449) (lf 1548449)) (node (lf 105015844126878) (lf 140752723378208) (lf 105015844126878) (lf 105015844126878)) (node (lf 1892579) (lf 140750240350240) (lf 1892579) (lf 1892579)) (lf 3178785)) (node (node (lf 6641602578041397330052) (lf 139649520484396) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638012103) (lf 1022435875822960708) (lf 15638012103) (lf 15638012103)) (node (lf 1958125) (lf 8191345257408394657840) (lf 1958125) (lf 1958125)) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3457383) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 9372080992216517935150) (lf 1384489) (lf 1384489)) (node (lf 8043708269824413548682) (lf 140754334498910) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315497005) (lf 140750240579644) (lf 7315497005) (lf 7315497005))) (node (node (lf 1155085) (lf 1026915279751708679) (lf 1155085) (lf 1155085)) (node (lf 11142328842871013457958) (lf 119860592590926) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 6107619411) (lf 8191183109130111352846) (lf 6107619411) (lf 6107619411)) (lf 2056403)) (node (node (lf 1243022086067363844) (lf 1026922978682372154) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 3825655861) (lf 140754333843470) (lf 3825655861) (lf 3825655861)) (node (lf 14967070931) (lf 1153024868766679062) (lf 14967070931) (lf 14967070931)) (lf 141304358756543)) (node (node (lf 14966595743) (lf 9297942726354516951070) (lf 14966595743) (lf 14966595743)) (node (lf 8338874188302428700867) (lf 1022435873809694758) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 8191201135623248773156) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359023))) (node (node (node (lf 1155205) (lf 3449251) (lf 1155205) (lf 1155205)) (node (lf 12416524453) (lf 126455917625396) (lf 12416524453) (lf 12416524453)) (node (lf 130305886822541) (lf 8191093036038052151308) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735087) (lf 1153043563014766652) (lf 8523735087) (lf 8523735087))) (node (node (lf 81605370723237347941498886) (lf 981880385204600878) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959783715651750) (lf 9298194958719975735382) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14765670596) (lf 8191345238716696985614) (lf 14765670596) (lf 14765670596)) (lf 2089207)) (node (node (lf 1253401) (lf 981897977524863054) (lf 1253401) (lf 1253401)) (node (lf 12819325099) (lf 1022405086409916438) (lf 12819325099) (lf 12819325099)) (node (lf 52232909938767) (lf 1153043560464629782) (lf 52232909938767) (lf 52232909938767)) (lf 3211529)) (node (node (lf 8191210140627843072142) (lf 119857371365406) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 98530627489893313900199942) (lf 140754334122032) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1621353597059760168) (lf 990896382766972966) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3277113))) (node (node (node (lf 598033) (lf 3539327) (lf 598033) (lf 598033)) (node (lf 12550758563) (lf 1035945568885194806) (lf 12550758563) (lf 12550758563)) (node (lf 122609573945543) (lf 8191345237617185357836) (lf 122609573945543) (lf 122609573945543)) (node (lf 17248936113) (lf 1153040265016705092) (lf 17248936113) (lf 17248936113))) (node (node (lf 3288473615) (lf 981883683873701940) (lf 3288473615) (lf 3288473615)) (node (lf 1466419) (lf 1022395190134030348) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 972880879511109652) (lf 119311441649815) (lf 119311441649815)) (lf 140753999036632)) (node (node (lf 14564139161) (lf 14630821978) (lf 14564139161) (lf 14564139161)) (node (lf 139100906021045) (lf 1022413883174158368) (lf 139100906021045) (lf 139100906021045)) (node (lf 122609976598687) (lf 7969840204539308245024) (lf 122609976598687) (lf 122609976598687)) (lf 3227925)) (node (node (lf 1351717) (lf 8412553061706957799468) (lf 1351717) (lf 1351717)) (node (lf 5436416071) (lf 1130531062436134972) (lf 5436416071) (lf 5436416071)) (node (lf 909421) (lf 936853187909517360) (lf 909421) (lf 909421)) (lf 3211591))) (node (node (node (lf 1646737) (lf 1144001175697211422) (lf 1646737) (lf 1646737)) (node (lf 103915728511141) (lf 138550948364346) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781650092566125265038) (lf 6936696425724523053070) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153052362061512880) (lf 1153043565162250332) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 14027071633) (lf 119855827861558) (lf 14027071633) (lf 14027071633)) (node (lf 93091568025198314593337364) (lf 124804099375118) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1549287205854838808) (lf 1153009475603660822) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 14020088513050675347548)) (node (node (lf 1810621) (lf 17046757502) (lf 1810621) (lf 1810621)) (node (lf 139650795946142) (lf 1022420480512458788) (lf 139650795946142) (lf 139650795946142)) (node (lf 64328477483045) (lf 1153035864554209312) (lf 64328477483045) (lf 64328477483045)) (lf 3326241)) (node (node (lf 8412526040113757855876) (lf 9372080991117006307372) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14564335817) (lf 140754334285892) (lf 14564335817) (lf 14564335817)) (node (lf 1941675) (lf 855787295641927736) (lf 1941675) (lf 1941675)) (lf 3277145))))) (node (node (node (node (node (lf 286727) (lf 3440987) (lf 286727) (lf 286727)) (node (lf 88859811084653856798556166) (lf 9371783754641110941742) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107537483) (lf 1044959921408114758) (lf 6107537483) (lf 6107537483)) (node (lf 1859787) (lf 999903583229689912) (lf 1859787) (lf 1859787))) (node (node (lf 1138699) (lf 837764097616855084) (lf 1138699) (lf 1138699)) (node (lf 130304007577741) (lf 9372080998813587701818) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396576851988690042896) (lf 8560009904213916385294) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 974947)) (node (node (lf 3422724115) (lf 126452763508790) (lf 3422724115) (lf 3422724115)) (node (lf 846777897163571364) (lf 1022413881966198798) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14564384969) (lf 1153012774138593302) (lf 14564384969) (lf 14564384969)) (lf 1153060609606910172)) (node (node (lf 120958896832652) (lf 1144039658738401380) (lf 120958896832652) (lf 120958896832652)) (node (lf 3825606689) (lf 140752723410980) (lf 3825606689) (lf 3825606689)) (node (lf 130307766132933) (lf 6789149506826970382372) (lf 130307766132933) (lf 130307766132933)) (lf 3309861))) (node (node (node (lf 1204363) (lf 3309929) (lf 1204363) (lf 1204363)) (node (lf 3288670245) (lf 9297996781644673400884) (lf 3288670245) (lf 3288670245)) (node (lf 51132727140365) (lf 7674485122781442850828) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980484325) (lf 1153030368875036732) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887797121270329483268) (lf 1144008872278605868) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 105015240155303) (lf 139651802185806) (lf 105015240155303) (lf 105015240155303)) (node (lf 14698602707) (lf 990896381156360206) (lf 14698602707) (lf 14698602707)) (lf 1126035161941164210)) (node (node (lf 84022336846697872777953286) (lf 1144016568860000314) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716906541208) (lf 124806381305876) (lf 101716906541208) (lf 101716906541208)) (node (lf 191321265094732) (lf 8191237156723686408214) (lf 191321265094732) (lf 191321265094732)) (lf 9408965512754617893054)) (node (node (lf 122608365609119) (lf 9297996769550045495326) (lf 122608365609119) (lf 122608365609119)) (node (lf 11953940559313576148996) (lf 1022418282294476848) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 135805324288167) (lf 1153018272770555942) (lf 135805324288167) (lf 135805324288167)) (lf 3309873))) (node (node (node (lf 188423) (lf 3416479) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 9298194940028278063156) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 855785093665849356) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958063) (lf 140750777466950) (lf 1958063) (lf 1958063))) (node (node (lf 113811198713999) (lf 1035923580867362862) (lf 113811198713999) (lf 113811198713999)) (node (lf 1450033) (lf 139652607492186) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 720658405899026452) (lf 48934106488855) (lf 48934106488855)) (lf 16577781975)) (node (node (lf 2214797333) (lf 1035941173053407310) (lf 2214797333) (lf 2214797333)) (node (lf 4094124077) (lf 1022420479572934678) (lf 4094124077) (lf 4094124077)) (node (lf 69825364451359) (lf 855775199403229216) (lf 69825364451359) (lf 69825364451359)) (lf 3178765)) (node (node (lf 10805829777) (lf 139648580960286) (lf 10805829777) (lf 10805829777)) (node (lf 127008023060679) (lf 1022431476971077688) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257893) (lf 1153030367398641702) (lf 15638257893) (lf 15638257893)) (lf 3506491))) (node (node (node (lf 1106053) (lf 86870478733342) (lf 1106053) (lf 1106053)) (node (lf 33538393350181) (lf 17046683702) (lf 33538393350181) (lf 33538393350181)) (node (lf 131405666967695) (lf 6493929531958414721038) (lf 131405666967695) (lf 131405666967695)) (node (lf 17248919761) (lf 8117540278809540624454) (lf 17248919761) (lf 17248919761))) (node (node (lf 3288604689) (lf 1026919680147488820) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 1022408384273760268) (lf 12148170915) (lf 12148170915)) (node (lf 122609976533143) (lf 17181425684) (lf 122609976533143) (lf 122609976533143)) (lf 2056315)) (node (node (lf 1532051) (lf 1144034161180262490) (lf 1532051) (lf 1532051)) (node (lf 16980091061) (lf 1022424878290599968) (lf 16980091061) (lf 16980091061)) (node (lf 1144036915530088606) (lf 882809991307231264) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3211543)) (node (node (lf 88255274414894044026257412) (lf 9298086849239174463532) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7047028805) (lf 138003474792540) (lf 7047028805) (lf 7047028805)) (node (lf 909411) (lf 140750240481328) (lf 909411) (lf 909411)) (lf 3178833)))) (node (node (node (node (lf 548875) (lf 3342685) (lf 548875) (lf 548875)) (node (lf 127005338443943) (lf 9298122879135705120814) (lf 127005338443943) (lf 127005338443943)) (node (lf 14698520779) (lf 1022439175163199568) (lf 14698520779) (lf 14698520779)) (node (lf 1663147) (lf 1153043562746331192) (lf 1663147) (lf 1663147))) (node (node (lf 11476770955) (lf 927836090164428844) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488486564) (lf 126457528238156) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858316945) (lf 1153011674090078222) (lf 114912858316945) (lf 114912858316945)) (lf 679987)) (node (node (lf 14161207443) (lf 139647037456438) (lf 14161207443) (lf 14161207443)) (node (lf 103366442524836) (lf 1022424877082640398) (lf 103366442524836) (lf 103366442524836)) (node (lf 104576584825608357357961290) (lf 1153018271696814102) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1139548160517701820)) (node (node (lf 52229017165839) (lf 1144040758250029158) (lf 52229017165839) (lf 52229017165839)) (node (lf 4765294659) (lf 1022420480646676518) (lf 4765294659) (lf 4765294659)) (node (lf 1062977070778040516) (lf 8191147092427720228900) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3260711))) (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 7046832169) (lf 8486430114392524308532) (lf 7046832169) (lf 7046832169)) (node (lf 114912724082829) (lf 8191029985643268849676) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484269) (lf 8117540273311982485564) (lf 16980484269) (lf 16980484269))) (node (node (lf 13758505101) (lf 95666571755566) (lf 13758505101) (lf 13758505101)) (node (lf 131403519221903) (lf 119861129461846) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832836819) (lf 1153029266276384782) (lf 14832836819) (lf 14832836819)) (lf 2023543)) (node (node (lf 118208171548823) (lf 13691314252) (lf 118208171548823) (lf 118208171548823)) (node (lf 1414197357230645290) (lf 124807723646996) (lf 1414197357230645290) (lf 1414197357230645290)) (node (lf 1810651) (lf 7969930271034297679894) (lf 1810651) (lf 1810651)) (lf 3416479)) (node (node (lf 12819095695) (lf 113260301500446) (lf 12819095695) (lf 12819095695)) (node (lf 15369543875) (lf 1022431476434206768) (lf 15369543875) (lf 15369543875)) (node (lf 9076870068535266394310) (lf 8560118003799113007142) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473717))) (node (node (node (lf 1237127) (lf 3539325) (lf 1237127) (lf 1237127)) (node (lf 11745468587) (lf 963872580610506806) (lf 11745468587) (lf 11745468587)) (node (lf 44535523106831) (lf 1153024868095590412) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718415) (lf 999920076306759772) (lf 17114718415) (lf 17114718415))) (node (node (lf 7600770206283894702214) (lf 98964972421172) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11215841098488869093392) (lf 138553901154406) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038939215052822) (lf 104464342319124) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16577798361)) (node (node (lf 5972959257) (lf 14362402902) (lf 5972959257) (lf 5972959257)) (node (lf 68723570860077) (lf 1022435872735952918) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364353055) (lf 855780696961450016) (lf 69825364353055) (lf 69825364353055)) (lf 3293453)) (node (node (lf 11208532131) (lf 6862999537914772619308) (lf 11208532131) (lf 11208532131)) (node (lf 7896134315035445444742) (lf 124807321976892) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257833) (lf 855785096081768496) (lf 15638257833) (lf 15638257833)) (lf 3408193))) (node (node (node (lf 1646727) (lf 963857190736281630) (lf 1646727) (lf 1646727)) (node (lf 59926403915789) (lf 113262180548666) (lf 59926403915789) (lf 59926403915789)) (node (lf 131406606491847) (lf 7305586271203111387150) (lf 131406606491847) (lf 131406606491847)) (node (lf 17248886961) (lf 1153042464174211142) (lf 17248886961) (lf 17248886961))) (node (node (lf 10805715087) (lf 1135006071204577332) (lf 10805715087) (lf 10805715087)) (node (lf 837768498751226002) (lf 1022425976460066828) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8191327264458147414166) (lf 6789122477532624715798) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1007675)) (node (node (lf 1794235) (lf 15436144742) (lf 1794235) (lf 1794235)) (node (lf 140200551866543) (lf 1022438072430329888) (lf 140200551866543) (lf 140200551866543)) (node (lf 827491) (lf 990896382364319776) (lf 827491) (lf 827491)) (lf 3326231)) (node (node (lf 125906229436579) (lf 125355869110316) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490512069) (lf 17181925566) (lf 13490512069) (lf 13490512069)) (node (lf 811051) (lf 1153030368069730352) (lf 811051) (lf 811051)) (lf 3342673)))) (node (node (node (node (lf 1138821) (lf 3457381) (lf 1138821) (lf 1138821)) (node (lf 1035920284480454790) (lf 138550143057966) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893197963) (lf 140754334449752) (lf 13893197963) (lf 13893197963)) (node (lf 7315693613) (lf 972881985733853244) (lf 7315693613) (lf 7315693613))) (node (node (lf 13624270987) (lf 11543085063) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 117661569302606) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027432081) (lf 855780695753490446) (lf 14027432081) (lf 14027432081)) (lf 2023635)) (node (node (lf 1243006692703223812) (lf 12483338298) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11437512781245968695318) (lf 1022439170734014478) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 12765696389844703002698) (lf 7305757412386998288406) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 1720444884832141406)) (node (node (lf 10805829783) (lf 94568603549726) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 1022424878693253158) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 1153022670682914852) (lf 1892455) (lf 1892455)) (lf 3440941))) (node (node (node (lf 172037) (lf 3424627) (lf 172037) (lf 172037)) (node (lf 12416524455) (lf 8412697181293080428596) (lf 12416524455) (lf 12416524455)) (node (lf 114912724033677) (lf 8191075021639542636556) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927759) (lf 8191345264005464424508) (lf 7449927759) (lf 7449927759))) (node (node (lf 43433863667727) (lf 927837189676056622) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015105872015) (lf 126458199326806) (lf 105015105872015) (lf 105015105872015)) (node (lf 120960776290500) (lf 8191291195521168441358) (lf 120960776290500) (lf 120960776290500)) (lf 7986798679)) (node (node (lf 963853893275631750) (lf 1035940073541779532) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12685107371) (lf 127558583386132) (lf 12685107371) (lf 12685107371)) (node (lf 2072797) (lf 8191345243114743496726) (lf 2072797) (lf 2072797)) (lf 3547567)) (node (node (lf 122606218043535) (lf 117658348077086) (lf 122606218043535) (lf 122606218043535)) (node (lf 8412634141899923931268) (lf 1044959919931719728) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870067985174806694) (lf 8117414160427787976742) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473719))) (node (node (node (lf 335879) (lf 3441023) (lf 335879) (lf 335879)) (node (lf 11745452195) (lf 13825065014) (lf 11745452195) (lf 11745452195)) (node (lf 114912858300615) (lf 8191291194421656813580) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040927441) (lf 7674737355146901635140) (lf 16040927441) (lf 16040927441))) (node (node (lf 1187857) (lf 918833288956182580) (lf 1187857) (lf 1187857)) (node (lf 11879686313) (lf 9372081021903331885156) (lf 11879686313) (lf 11879686313)) (node (lf 135804653084887) (lf 140749299908628) (lf 135804653084887) (lf 135804653084887)) (lf 17248886969)) (node (node (lf 14563877015) (lf 1135024762902249558) (lf 14563877015) (lf 14563877015)) (node (lf 68723570810925) (lf 140754333909014) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202699612367) (lf 8191183119025716002848) (lf 140202699612367) (lf 140202699612367)) (lf 3244303)) (node (node (lf 12013854883) (lf 9371756731943835041836) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489704943750) (lf 1130512370738184252) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241481) (lf 8117414165925346115632) (lf 15638241481) (lf 15638241481)) (lf 3260741))) (node (node (node (lf 1646725) (lf 1026907585519583262) (lf 1646725) (lf 1646725)) (node (lf 103915728511147) (lf 119859250413626) (lf 103915728511147) (lf 103915728511147)) (node (lf 8191291231262545068174) (lf 1153003977508569102) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153052362330144944) (lf 1153043564356943952) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 11879456909) (lf 102263641554998) (lf 11879456909) (lf 11879456909)) (node (lf 31339638464533) (lf 1044959917515800588) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 8117288050842128351254) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056379)) (node (node (lf 1810593) (lf 17046683653) (lf 1810593) (lf 1810593)) (node (lf 139650796044462) (lf 140754333990944) (lf 139650796044462) (lf 139650796044462)) (node (lf 1859779) (lf 8191246169420499304480) (lf 1859779) (lf 1859779)) (lf 3211553)) (node (node (lf 8412490009117514285188) (lf 9298185928430976794668) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027399365) (lf 1022438074846249028) (lf 14027399365) (lf 14027399365)) (node (lf 1941731) (lf 1153042462697816112) (lf 1941731) (lf 1941731)) (lf 3178841)))) (node (node (node (node (lf 1138823) (lf 3539303) (lf 1138823) (lf 1138823)) (node (lf 2751782949) (lf 12080037940) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 140753059471464) (lf 1679437) (lf 1679437)) (node (lf 1941733) (lf 1153029269363392572) (lf 1941733) (lf 1941733))) (node (node (lf 9887652990688889487364) (lf 1035922481221517356) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11142328842871013457934) (lf 9298140911126400680014) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1761491) (lf 1153022669206519822) (lf 1761491) (lf 1761491)) (lf 2056371)) (node (node (lf 1237015) (lf 1035930177802911802) (lf 1237015) (lf 1237015)) (node (lf 3825639465) (lf 124804636262420) (lf 3825639465) (lf 3825639465)) (node (lf 14967070923) (lf 990896381693231126) (lf 14967070923) (lf 14967070923)) (lf 140204310257855)) (node (node (lf 88521357582479) (lf 98966650126366) (lf 88521357582479) (lf 88521357582479)) (node (lf 1613893) (lf 1130525563401519142) (lf 1613893) (lf 1613893)) (node (lf 108203214782563297027211302) (lf 1153024869706203172) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440943))) (node (node (node (lf 1351813) (lf 3187075) (lf 1351813) (lf 1351813)) (node (lf 15637749925) (lf 138550545711156) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132676) (lf 1153011673955860492) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449731119) (lf 1153049060572987452) (lf 7449731119) (lf 7449731119))) (node (node (lf 81605370723245044590043142) (lf 11678031918) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 8781442908838841073806) (lf 9372081014206750490710) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14765719748) (lf 1153042460416114702) (lf 14765719748) (lf 14765719748)) (lf 2023655)) (node (node (lf 1677910037) (lf 13825515598) (lf 1677910037) (lf 1677910037)) (node (lf 12550824107) (lf 1022407285433204758) (lf 12550824107) (lf 12550824107)) (node (lf 69825364451415) (lf 1153049058022850582) (lf 69825364451415) (lf 69825364451415)) (lf 3227913)) (node (node (lf 1318945) (lf 9371927861033094037534) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 1022420481854636088) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282128667113555558440) (lf 999903582021730342) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359035))) (node (node (node (lf 335897) (lf 774706006386376734) (lf 335897) (lf 335897)) (node (lf 12550758539) (lf 14630469686) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967751) (lf 675618010907705358) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040730801) (lf 8191345268403510935620) (lf 16040730801) (lf 16040730801))) (node (node (lf 5435957263) (lf 12080685108) (lf 5435957263) (lf 5435957263)) (node (lf 3691421747) (lf 124803965157388) (lf 3691421747) (lf 3691421747)) (node (lf 122609976631495) (lf 990895278289027092) (lf 122609976631495) (lf 122609976631495)) (lf 140753999036600)) (node (node (lf 1302675) (lf 14630838362) (lf 1302675) (lf 1302675)) (node (lf 12685107373) (lf 1022418281220735008) (lf 12685107373) (lf 12685107373)) (node (lf 140202699579551) (lf 8117414157129253093408) (lf 140202699579551) (lf 140202699579551)) (lf 3277077)) (node (node (lf 55528894341157) (lf 9297996777246626889772) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286983) (lf 140752723607612) (lf 5973286983) (lf 5973286983)) (node (lf 893027) (lf 972881984928546864) (lf 893027) (lf 893027)) (lf 3227975))) (node (node (node (lf 1384601) (lf 1144001175831429150) (lf 1384601) (lf 1384601)) (node (lf 97318390243469) (lf 139650460008506) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092016033906830) (lf 855771899660337166) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153051262549885104) (lf 1153049062720471132) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 14027202705) (lf 1089590) (lf 14027202705) (lf 14027202705)) (node (lf 103916265447603) (lf 1022399588314824718) (lf 103916265447603) (lf 103916265447603)) (node (lf 1549287205854838808) (lf 6789140491931134230550) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 14020088513050675347516)) (node (node (lf 12684894349) (lf 1035953267547095140) (lf 12684894349) (lf 12684894349)) (node (lf 1144019321196232862) (lf 1130506871569350692) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 57731139018789) (lf 8191345248612301635616) (lf 57731139018789) (lf 57731139018789)) (lf 3178789)) (node (node (lf 1368103) (lf 98967723868206) (lf 1368103) (lf 1368103)) (node (lf 15638077641) (lf 1022431477910601798) (lf 15638077641) (lf 15638077641)) (node (lf 1958115) (lf 8191201146618365050936) (lf 1958115) (lf 1958115)) (lf 3293529))))))
set_option maxRecDepth 524288 in
private def p28489 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdac1e9830b006207da7dfc671070e2ef2551caa31f693ef634982831f7714343704fa38d260a0c370850d0d260a0c36f8f990de61bdc5e685d90bb63e9c1c38bbd1f462fba7dcc5031f6f158c60e496192c625840424fb592d225ac0424fb384061bcc37b837704322e527d8ce970f652a8e37a86f30926125c5518acd151a3cd4560428385061b6c0be8fb08e831d0408b882f0ebd3c1e0328f070ff93ec634e84b89f573eac39f4faf87d2053c280848b1f5b1fec7d5c83b0fd53ea616c8084904301943a0882f0ffa14023c0cc130c16010401e844317fa2bec212893085071a4c30086770cea1b7412080ff07fa05746108fa904c60a0c13e8afb171200d41158fab0b862084420878103d20bc41934fab87c20f9c6058bfd00a601040424fa984821bdc1b582db05e20c1459d8b8904563ea45f742c58c1a18047718085009a0b127d4c03705321bcc37b837905560a9c0c48b1d174a07347d481e515f61e040bf884116ee1ddc06d814703853ea602280350112036405c81e50eae1e0e41d87829f4f26144c380849f331a6c30086f70ba23e6433b859104fa0daa7d2c0f301093e8e16a83769f431f341c44f9f90b23e247bd4f9d82ba0212405c6b30a7e1274288880b10261f1c42d832f0bda1c6a7cdc54315313e6634d86930ba21b7c18285909f2f0b4432382c09f270cbc7c985169f2b09440194f3b8de6194479d4f938f921f4c4064e918de23a427c8c0fb03911fce41e87f29f1f057412080ff01093e363e987c89f171edc7c4c83110393e1e164829e9f0b0f342d74f8390a21efc195c6eb0e2a1a2c1954f819d7a210a78ac6ef1e293b3e3778e85065a17c4767459f8ae2167a7bfc6b10c6a1c4a7bec0f1019d3dee1dd859a9ef30eac0194f77891a11e27bac3fb01093dce1b086f70a6e18843874f719e0e01927b7c49d099920b631186748be720b42f94f6d8c861c8a7b5c6251ed310547a24f678c8e0af27b2c6c50e45211637486b30e2d1cbe39788449e4b1bb420386191e493d8e35487398e72210c37f4f6184b218427afc6a509713d6e3188f5a9ebb094c1af8f5b81620a4a7acc85310053d5e37587189eab14dc3854f538c761c621c6c38d1ea3211442387ce9e9f1ad438b4f4d8dd2214442a87390e5e210c40285130a22178c34186fc9e97042c09d4f2f89463cba27ac24305b513be27a869709dd3d2631e8f478dd61ad438a4f458c8a18427a1c417082600ca7a0c7a11e7f1bac35886350e293cf62ba864b079a1b1c2db4f2788163c9a79dc36f0e493ce611c82330b213cde2ba8579042920a62f9884310a620a239ac73510153cd630c85250a861bac79986fd10861ce440188511d553cce2a184090c761bac34086830e263ae42874411908e2012206c411081a00ca75cceb910093cc604d839b1e5f044c0194f1b9e36215a796c5770af200ca795c6b30a921c4a794c49f09e53c9e3188ee69e4b2154397880510a21ce442185250dfa1a0c2874f238dd61c52790c0b508f13c7e2b9862b1dcd1e8e05882908f433c4442847378e6e1e8a399c6eb0e651cc6375871b10ae1cc43da88550e5e1f0412682e30f420cac78ec38106291e7e3cf8f1b907a206a78cc24d0539167e1dd859e8e67092439947a18e363c3414e47338e36216439987a105920a7278bc0b105293c56171832a8e271bac3894f1390063c4642988429e1f20c43d04f0d8f4220c442c4f0b8426193410b4f0980a2084c3268ed29e0f20bc3a04f0587220f42781c03f0466073c0fc4f018076052c08e4eff80a208d415382129dfb1d6c42087769df70b941a044d78d321a9427644d189a2135c3534ef98b520fd42724ef78aea16ac3084ef5839e07da779c053072e102c1e74ef18ae615dc1db4eef9ad20f846b94eed9dce184437a81709dd708d4119828e9dd311a41cb83ce9dcf1bdc12986109dcb00f414584390165139602884e49dc7014411b80849dc3147c3084edf881e1842272c21700620f4a26fc4e509be1a9a76ec05307ea021276dc30d064d3b660ba830c9daf21043c04ed384663b4a76ac15903913b4e02881cf042d1f6e41f87da9da31ba47688513065a200c342873910861c12768c6e90f7e1f1c39c87351086202c28885130d06178c3824ecf8d1e1452766c17b05293b2e37586b50e353b261ff80849d8f3b0c3828ec590861ce43df8833065617bc3484ec38bbe1794348832b1d8320dc41e87c29d7f194c23f4ebd90a61efa75dc6eb05c61ad41998e990e293ae639788549d6f384462584251c293ad606582c09d1b15bc35686171d193ace18e838a9d630b941864e8f8de20da47474eaf8ae6163a756c2c704e53aae375863b08121c4c344850e8fa31cdc3e84ea987f21b720c9c12503253a9e38185e506553a961d680329d471bd42538551082a1482750c1f31d3f15cc1da85949d3b1aac30d83570dfd3a6e3758e9a9d2b1bac74a873910863a2c3e0872f10aa3a6e38b87190d02177437f4e8b865a1a147454e9990aa3a5e42387c09d2b1bac3df8851065a1a2c38b4e9385c20caa748c5370e0d3a3e29b870e9d1b077c2c24e8b865e179437f4e898dd6200c40287390e5e210c42a86fd0bba1c4a3f3c753107e1f9a743c6eb0c7a092438a882b8be62154423882a9d0b1bb41974e83859218f41c487150f9b1f34740c85310a1) (ReplayFast.packedGroup 6 0x2f34300867b10820b445eb4b958d52184c2b7830b061207741a185830dfe2d5e40a883d1091210637b836b10812cee3a9883f0eea070a420c38317c11fee6098693174a2ddc0748c1707d2053c244875b8fd620ec3fd85008adb1a4c54088d50bb61804538867b12762e942e4844b18262ddc0748c1d0dc2305c1f4814f0eb60f545ee8c0b01e2012c226808502aa2cec5ab856d17291d6e6098c1707d2112c34e8693098213fc3fd87f9107621043f5875b091630645ee84f301e205540424c19883e0f44782802b17fa10942118afb183203dc059818504fe2f845c48b3b05f23c0260ecc131842142404280f1163a2f7422884d518393086609844b0dea1bcc1ea8c0b089a3eda5f7c2a704292e9649088ef0dc12e5608284c709fe04a43fb8765907e1d922b6c6f50de61bdc0c4856d06f22faa477c15911dd24ee300860b009a014c23c8b950db62e945ee893a906b211c41a869097bb304c605844f163924ee34e804f00a61a4c279893b182e131c6054ba5809e2d5a5cac04f12062d5c5ca831117992e560288ba4957f113c263893a94e30a0c16288d50b722a0453886a90c2615bc373869d097612e41cf85230b02205441e88490df91d063a0806495631fe4556c8410eb52a8e2928a92953f019404f8a758e921cf2538c6710db629c407e8bcd14ea2ef2538c6db0ce2176c5384a858a4a24ba538cbcd177a29c4042815b14eb0e1c5bb4a718c0201343068051057e013c5e68bbd16ae2c745d28311053622ba534c1050251296652c8aa70a7a2aea52cc53f0a862a5a3c0cac70e372a742a48aae858b23542ed8a810d261804162867b0f021b844ba871b14b21a4c37086f50de6124c7dc471b8d261b8438d849314b31434042471b8d261b84281871a948f055c0994a3395a62b1429f8ab894430b841718a20924b0c5c42b87c1907a1ed23c0c8d50db61804162867b0b92176c1418a81148e1e04035815517ae249410b80310f8215ec34e848d14651f065eb892517de0adc3e04a478c020b1433d849301e601a446a86db0b92176c54087c197de1bcc34e86930c1a180437b8bd706f20afc10b803107a2291c27687c0948f1bd4379869d0d2606e4279856294670edc25d47818c1a18040428ee3009a0afc3c04837907a20dc34847ab908e1eaa4fcc83b0ff527ae3ba89e7907e1d4a4eec7fb10761de2492c6f30d3a1a4c30686010dee0afc15e83790376032c27887c1983a1c6e37a86f30e362b24556853d157d1c6e38d8f9b15611c6e29f8549153d0b1646a85c90bb616e41418a810de61a4c37b8671124a1b8453482c500f20c940aa871b05a22e5238dc57b05b607f43e08bef05561c6a3e0c6f706d627e454289dd148d1c6e2b786e70d3a1a4c30586010dee1c6c4f587c113cd1c6e358863509e61c6c27849eb8d6218d423d84790e3714ec1dc871b1e36166a4f3c6f706d629d451989eb13bb0d1455147c18d6218d44ee871b10b221544188847103a1f047bd8a7113ce296454cc24b068e3c524eec54915490b162ed85c90d261b8453486710b7215bc37a86e70d3a182c3008bd705aa0b140428edd0556013c4c584f308f218d435889dd1532255a5ebc6f30dee2e561bb8bee8f031bcc37b8377131623243c0890a97233dec5bfcf890f8929a65bf86f3143a2b644c98fb314d12dfe37989930dee2a1c2bd82d505a202144fe8325068e0dac0fe8a4b1547077c5bf49258de624945694a998e363e7c4a44a258fd21d26420874893bb14ec4ee853f0a86255c54c808501e211ea4eec53b12ca2ac4042854901e211ec54f49258dea2b1446a86710b92176c540860b0c022b3c2868975010a03c4492853b0a8611ec552492592ea021416a8a1705b227cc35886350e66080c532492182b623be07d808491ab0a0c540869b0d26180433b86750dbe2a8c12080ff11de24840428ee300a616c446a898a91df23bc490c03f008230845c4857f17f923be07f86930dbe09041638aa3010a3b8c300869b0d2616c402986a90c261b7c18d86e70dee2354490834907123d4437f48d598422e942cc8c0a8f03080c5ca428395021a6c3498601050628943c085d10cee19d42c786df0b22090407f8041010a3b8c47786f717c20d541a98349111207cc46a48ef8c021a6c34985b100a61bdc4c5892513ba0d1c1a288a503e623ba4eecbdd172216645eb4781950218043c089dd0482176c33b4a818d2618042ec867513ef0ff436e49dd944a0a0c30686010dee277433d8f99150226044c1808501f20a4c4fb4f998dee2f845de8349070a247448d8b7701fa02124eeca2505061bdc7cc8be106aa0d244ee891d12363ea27ccca2505061bdc54089811306021416c89f793ee0d1c5f04781944a0a0c34986df0bb617645f08bcd07060e045bb8bbd0ce21e02521c0ad0525289614186930dee2a8c5f08a250dc22f340ad838316ed28962e88325144a2a041a28a42944b0c942e8835306922892551c6930dba057436f42838d260a0c3708fa31546056c5bb4aa39f461a4c14186df0bb2176c7cc8acb16ee2a8c3c0c60b0c0219ec609878101f6021476e804d181611e458e844f12893e8e34982830dbe3e643008bcd1f463ef47df867b0f021a4c37086df0bb617642e486f50de6140c560896b156a021429f8c1d0ac61a7c30586010dee01a407882d908f2)) (q (ReplayFast.packedGroup 6 0x1df414187191006019c3df891b1136092c48286b51e2a1f243e9885d1e7e1c544bf863b0aea172435f85b11e02250c33a85af0542115c77b47bf92e2019c21688150e3201043be86130d52218c40186e90c261aa437f884310a61efc01f80411842368442885c91b85218e40a88030dd21bfc42188530f7e01043be8c2110a215d435f8f9a90a3200c6c4889f1532247a033c0410efa01cc038807500ee019c7da480386aa0d24443406792e215bc21688150e320a0c40186bd17120dcc7b6864711fe019c30482a31f3619dc2dc88db0aae154c48b889512da24fc4a68a990d7218dc5c8406792e210b440a8719050601043be806710a2200c35e8f6d17120dcc439864710c61a8c6d5861090c723fc01f830b0636225446d8553122e2534171886315311ed63da87c291b7006400b817090c71f0c35d81250f6b20f43da831690071ba4020877d124e2614453890d0692184c354880290a31ba447288d31106184c3548349119e200e39c8a988e33305c4b8842d00ce256460e825916fe1ba4020877d11ca1aa430986ff1086214c428880302c633fc0b788630bd6236c2a3871899ff058c0b7886311b6151c38b86890a2d256635e8f3a80cf0bc4216881512e20d4c033895906d62f7a4acc0670d2a15d44b883530d560bc4216881500821df403980751e760c9c7b1406792e20d4c178842d102a01cc03a806706d60c9c7d1479990621e62033c97106a61aac178842d102a01043be807300ea0c9c03389590d7a1afc6dd8f4092b301cc1788075064e01043be89591f3e24124acc42d1e7625c440a8dba80cf0d4c355881500821df41b6836f1f561afc3608f41003201cc0338133007e370448688a710fa256418e81df024a33fa7d5c3530d562054020877d1f363d8e7b18f41930a3d0444d4f639b823d8a7cdc6470b9216c41538f009b831aac3098353184200fc44f8dc11f353e8e01f8d9f19c20bdc7004f63807e24344538dc1863a077c6cb4dbb8c260d4c355803f008225e46108da11b86077c2e4889e885b10b403380751e6e15d45d188bf11fe080c4b64b7f807a00fc1a183551f320a54441481d807e2cac5be82f7177d10b64b880410efa0a0c2168b7f103a1c44033801b00ea084c1bb8f831b8236ec46188b1118a184c3548349184136ee6dd8349123e080c47a4dbb8c7a1ba46c486b504061c544bf88510c263d8a538c6450ced20765bf80410efa019c00d807504263e0c03380750036084c40e88c3118a22ac30986a91f320d0c610481d8dd200fc40e88e9120e0b947cc86b506160d0c1ac831b1d06227a40ec63d0d623cfc42c8831103a29c47cc83431b7529c647288cf040629c27ccc03f1d6136ee79f885910622074358863d1b12080c5388db906b623926c4c9050d523e6a5bfcfa300ce01d400d82131f0601043be8f9900ce01d400d8213007e010448688cb130a26341bb89270ade18e435c82031b7636241a4824d0afe3c545bf859c9f4700fc40b88de983b00fc40b88f0885b25c4020877d00ce006c03a82131f0610b460e8fa28f9b1f341c54fa38e2201cc1788075064e0ddc35583531f363e7e18e8e08983b01cc1788075064e019c03a801b04261aac1a98f9f118630744624f9f86a61aac3748f9b0d6a0c747008e831b62080c1af889e9f3724144838c1d8c263082216c06700ea006c1098f8300821df40398071050610b460e86bd1eda2e240d381c8983b01cc1788075064e019c00d8213121a232c4c28b77931a0b7c18e856f0c721ae41018b77062a16e43dc859d0fa6207a216c06700ea006c1098f8300e60bc41938283085a3e644868377119630744c64f998d7a3db45c481b306e93b061268f148e031ba43804e93849a3a4a216c07500821df403882830ea60b6c76086bd1eda190c5c4867b066a00f400b801d030e146419e861108b210b420e4ec19d8226127c1c5c90d7e2bea13bc2770c213d0630d8c2112fd3c460ff82c705393c062e486410ced3b06038807505b600fc46588a70592077c6c84e55893a14fc2884e418dfe3c447c14dc39caa15fc7204daf8a7e1c4a6d5c019002e147c0b84da98a3205c239cc7390f7d362e42787d1071130863748f410dfd1ebe0ef87ae8f2f077c3cb4c1d84060c746d44c199f16304a3a9c03d007e1d4a60bc03f102f0b941ad830c8f5f185c2b786ad06a20b7c18e858305f6205c41887ae902b00f401f82d1049e0a423cbc6ad0ade185c164824906a2160c1388815107a1e5a49dc2c91275304e16f831d0629302e302867a97fb1a9425d4bdd9e1e1f125ebcec10d211e76429879c979b087c5d04a7580ca29d40534ba586be248a3a9c2530ea52e56038807505b52e26321872496ef00fc0208d871b5e15fc6d54afb8c8216c2540c55f1ed929c62b7803f0082362c2ce857f1b8524ee124829c91ab128429784bc8efb15cc3be481b903620f43f2477d8ba2163a3a9c35f05290a0e141803d0082182c3be8443007a01043a9892c8efb0a0c01e803f11aa183433882910ce21df2420c50309d91df644a803d007e1df23fdc831102d1df65de8b8904d22bea3a9cc1317fa109457d473f808a20fc3a980ba8dcf20ec39f80648adb1fbc0e187cb0ef90b162448fab00c90a0e2b68693150223542ed860114e219ec14182c512762e942dc86e70d3e2ddc3fd86db172a) (ReplayFast.packedGroup 6 0x94c77d500784ba097c797500583d60a3a2dac6bf0b693f262078fc8a0071aac74450018d8619243914fff8c6202c42224ffd8c360d5437f4e899d12143c2f185eb0dfa1e843894ff79d02143c2f587128b6b171c2d785b50bea193479c8ff704253fee25084b69ff31e8437f4ff7839e16427fac391079d14ae29584a1076a12f27bcc2e71ef212f27f9c6ff1f020cb27f8c49f096d030612d80c1058135e66be8d79089e32227f7c23904253fb6208850e9fd70e8c3ec80648baf14d421f458f8bae163a7f4c83510a93f9e04980cc9fcb042c7f1c15502653f861208326900b102424e880510313f7e12c83409fbb3f642894fdb812603526ddcdbb1bf13f6678987049faf10547eac4a11fa714bc2904fd181263df27e7c093019d3f3635e87229f97103c29585209f9314ac25085209f8f186437e4ec38c523b0a7e2c6190a4a3e4c78986fc9f83193c7b24fbf8a7218b43864faf8c5a14e43834f93893a14947bdc4070a1d3d3e204850e9e2f042c0994ec7880e144a761c3b51d5d3aae30987049d4f1af4749c64f0e451f963f287f309953a2e07880d288ef180c23b4e8387220f4a72ac04b1f8129d601a8a7497df1bbc7c94a818dd23b1a534c6e91d4d25b60268fbe90171bbc40545e18bc23b0a477c6e91d15236e3758e828b1f15cc2c7485381d23eba41fc6b71ef51cce31e8732907b150c755483b8dea236a41cc6ef1d2520ce0238a6890631bcc540482f80a22fba413c24111dd20963758e5490471b044b648138c623c5a408c6eb1e9d0cbe377832e8b0315bc2c0459b8ae2166a0f3c03903cd078e01c81e283cb00e40f241e1807207821d2c03b07490e8e01d83a2874f00ec1d340a3806a028a052c0350149027e01a809e814300d405040a7806a029a095c047025504a60238128825b011c0964127808e049a08cc037023102e602280b8817b011405e40bb808a02ea05fc045017d081e02482068413012410442058092081208ec037023907a601c81e884170124105411b806e046a08bc037022d0efe02583be8783012c1e043bd80960ef21e1c04b07851c5e37587168b3b15c42ce474390a61d0a3ebc82f0fad1e3e417878e8f0b20bc3c2474d905e1d32407c82f10491fb641787ec8fc320bc3f04015907600523efc83b10451f5641d87d48f1b20ec3c6476990761da23aec83b0eb91f4e41d87de8f731f4c3dc47b18fa61ec23cdc7d30f351dce3e987728feb204c3fa45f3906217ca3d6c83d0f591f2e3e5880e8fb31f2c3ec48018f9620023f7c7cb0fdd1f8e3e587e28f4f2044413479190221e9a3c4c8110f211e1e40887868e8b20fc3c4469190721a423a1c8330d2101963a280648e7b1d0c032473b8e7a0192396c73b00c9005639680149f87151c196868f0dd60cbc2f8868b0bda1c4c423c855100b211c40285169ea71bac7a943338dde0cca196c6ef06590cc637783308dfb1ba437e47058dd21c12381c6e90e05144e37685128a2f1bb428b450f8dda143a288c6ed0a21145637685148b0715bc2c145858ade16127b1c0531ec53e0e0298f829d5301347544a47809e291a216c6f308592e263798b889efb01347be4afb8aea2bea48fc48d123d214631188509ebb18c47ae42838de20a0a7cbc24f1f2d3db63798f6c9ecb1bcc7b24f0984663c22785c0511e153d563788f549e7315cc79c4f0580a63c127a5c04f1e953cae31d8f2a9df71bdc77d4ee980a63ba277ac2331de93be611c8ef89dcb03e4772421380a2084a10ac0510429085e02882168437014410d43d380a60f4a1ebc05307ad0f4602983d0879f014c1e743d580a60f52392c6f30e491c8e37987228e4f1bcc393421980a208620fbc03f03ed148637a85208e171bc438541db8af2076a1cec5770739034602680d081ab013406a45b78aea16da09ac04f026904de02781368277013c09d4139809e04e2069c04d01a5033602680cc819f013406740b3807a02ca099c04f026516462b985908b2715cc2c945b58aea16d22d9c5750b6516c62ba85b08b5f15d42d741f5807e07d20fec03f03f907e601f81f883f700fc0fd43b780820eda1a0c6f706813a763748e9c8b2b15cc2ca470f8de21c3a386c6f10e191c2637887088e0f1bc43834f85809a3e12564c6e91591218e01f88628efb187c3be4f3780a23cda778c0411de130fe1358267187d3f061ee82c49f7f033404a8fbd812e184208ac065022a2ab439e4fb98622343a7dbc3d30aee0e643534fb38c12097c12e86a71f5712a425580329f47359470083871bb53e7e017802708393e6e0c3808d0165364e18e87af03be364c2cc8d869f0b03cc22d8ea89f07115c7b1c39707a13d0634a86dc9d53025c0674e41809a014415f4e0f8ba21b72138c61703be09c26e1cac50a8e2712564c6ed0dd62b226e0c6c10c8a15d42e48f849b77383c1c38d849b572a942a48ab88b1f3aa42c74da18d82140c3704d8984a60d7c0b9829299ff140c2774c1d893e12ea5c8caa50a862b125bfc15702aa1b824b6c50909e5250e34c89278dba1b7c0ae8326923f1914205847a91b71284353486380da008c0fc48518c8a123433d48158c8a176424886748e731ba439c48038ae218e435c82030b391f2631e87bf8dd2390238cc6a90c261bfe37486fe8e2b15d47c1442d8d7a2e22033c42d102a191c4b886e90082))) (q (q (ReplayFast.packedGroup 6 0x431c6b683d916c62d9487381f70b2e16a41318d4721c21a9c2578d6f0852436486a50e1874235043c3c30306021e1a86fc053047e333c01f90c71ada018402e8b6316ca12c42c583910d4e04740e9875f03ee00cc3a68263010e027a7bac3a11a8208fc8638d6d16c62d947ba8d670962162c35381d303f13dd61d08d41047e023c01f8edd199e0f8c6b580f318fe1e2c0fc81f504c602248638d6d011e018402e83d9013e1d2c3a3875d13ce045c0828cf309ba04d40c480bb0896171c1ea478b81120e846a090c71ada017403183d916c62d9401881cb039e074c6a386a7053612bc2698d6f07a610a42cb80a10f16081a3c3cd5b070235521d0c3a1199d1d3e030805d00c607843c387610e9e1e0e08c800b013d0e86870878304d2023c87290d9074235a41ed8d671eea013c0268cf318fe041404490daa1b3018402e800d002243621d0c78321c2023c029826921ca3dd46b390c71ada01841d0875f21bd0e8602e80630e9a1e1405383a103c543960308063047209146a38d55039a0bdc08e85bd03c14386134806100ba018c1ec8d731dde0f9c6b38391199e43843a5809f014e002c006841f022e0edc3af857b0f0a078a870d0c71ada333c04780610eba045c081810519e6137409b478384d243846b98eef07d60f9c6b58d6701e631fc0448391218e35b41ec90db0f06333c082857b19e60edc26e848f1fe943868728d6707c635ac0798c7f01124382873c4930a060f52872c26921c2002c0448c7f01e635ac871d0c71ada018402e84b5199e35bc08b84270ebe1d3405350e184d2431c6b6806100ba333c04f874b0eba437e08e82f70db635523c1c05d00c6436c00881e30f0643763a5809ea1b7018402e8ccf21b3027c86bd07b022d435602e80630536022410380a30f171d243c550d388ba139c1e750d1a1a2333a047c08f1ada431e1f48d6b07da431a868c2f7217d433e0c890cd90661d9e3b38aad022d432e00580a0a17f018403181e50b7a04727bec7450efd16f63c38760811f05746aa815719e614142de8d6b07c6359c1ee8d691d060fac6b985a91a8e0c4485f864b0b2e0f641e585a5199e0414035807300fe01840318b6316ca17141db84b1096a102c31186a7088a18440ec808f00660ba40fc8d41022e07343ac874504111e2604487888b7b42fc225850502ae33cc667810500f201741ec8b6316ca3df46b98eef07ce1174230845f08ae359c6b88c7f07223a0c0c8859721860edc2bd85bd0eae02ec0438089186602cc864c62b0c2209ec2c845bd80c61f7c2de50c3999e018402e841f086e30cc044811720f6028285fc505217e35ac8618d6707ce431e7be8d72a18b04648408128a187141485f8d6b07b23fd47be8eeea18301e424c50bf87b20f741f18d691fea359a85ec2e900653df63368d748f1302ec85f87548edb1b546ba448387b2112c5b18b6507ba120c1f483eb1ad235b46b980531e0a0e441e785a50982134c26e84d519e635c42288c7f0d4e1db4020806100ba3f6c04981110312034401980f101da074c6a78c331a8209a4051874b0ed243023b6cb6516c60f746b483e91ada0f641c883cf09a60fac6b98f050b4a1a9c26e8cf3098216842d480530082018403182990126044401981cb04ae42f415e87891efa1db40c490c19066333a85fc749014142f61ec83dd07d635a46b98f050b2e16a41038d46a177022c07680ce86573a0475e832aa1731bbc34385f30f8a216419546878d0e1a3485bcf23216b3a6419850b3847607e2858c309061a08f40fb50af85be0c7417d50ad81f63b52855c7570ed204a27bac0411ee9289e513834713a9277e1a8834513bd42a604580b2a14f0ddc0658378a14b3e0454c50a38a7e2b02850c5dd1e45427e3458330a13b18f412687bea1370fa4608509998022e742cc8c14a12f1cf43d385c2890f15b424350959f5613c2849c6990d4a13c2741c3ef1d0542460e681e0a11f09fc0fb508d855603c416d49cf86aa0d241a989cea11714d425c50898c361c0a843c217057d421607780d2a1070464840caad0ecd41fe31e8712a0fb096482944cd824a133283dc74d0ebd41e61708345065941d67b89074a0ef049435d9070a0eb1ff427e50738c321c0a838c31d05be0c5a14fc249053d41be129835f068141b642d884d1eae1c5c2ee86810df941ae0928316a0d3192c36383cd0b5d419e2f88332a0cb0d3441c50638c7a3d5a830c5e50e09417e1278292a0bb093c160505b81c2029a82cc1df05f5415e328836f0e4d41560f9830ca0a70d6c77d4eb386a63aca825c2e3209541467a18610a09f1bf43d08716a08f1aac30d9046a09b05f41a04fd98c323f62825c80d0e6a3e3442d83330bda3b2a824c1f30b213e2e35c820310063e2c18a504786ae1c12822cf4d0e2d410e125834f1e290a7e05b863f053d1d0e3a18842a083183c1494f6f824a1aec7b7503f85c60cb281ec157027140ee3d88690a073102c2b25037846e086281ac07d076d40ce2f88516a0630b241c4502f893e12e2816cf130a2540ae2638e6ca0530eac25b50278162061a812c2e50611408e2a78f52a0431e84422501f82a604ca80ec1f30c56165280dc34704960cba80cc6530c21405e19a8378a02b094c1a0501385ca1a9a808c73510b61c5a807c6130d521bf2806c5390e1d402e04a80d4a013) (ReplayFast.packedGroup 6 0x45c459582f3164545c617a82f716f945be115822516f145b61f583e717e52f562cc8bd4a2cf459c39d516b81c203a457851698dce1cec3a58783955a1e0a8b3caad0239459601b803b165d458e0249161808a2c128afc08b01a145768ae8bb704422e828aec22f044a2e2a8a7c3f3229d44de2b98579226d456e0a08128a2b3012c0238b4aa2af031423d51558ae615e411f81f8a2a7119485d515185b219ea778cfaf1de1453e2ba857709aa0f4a39ec29b0e79306635c8803040630628a6c43322970fdc1db514985ae091433b5147970a2cdc17b8bc8a28b2f241c38bb6a2872dec2bf8bc2a283080c5c9513f81f2126289ec5d90ce944ee2a489aea273153c54b5137847a07e289ac6ad0afe0bea38dc71114b21c6a899cb5f16b20bdc590513196ea2f2c1c38bbaa25f0b4433b512d82da05a401950c38a7e29ca09bc04718ee2c7458d804b009232cc64981370b5216b436e86df09ba430a895c1d705dd13ae3158eae826f0124649804b19662c7458d84eb042e00b40eb84e3225604da275c04b1966020c03f84eb197613741e9802f026d13ae0248c93046e08e427c86e489c7138c27586a6a257020403f84e4a25308dc10b5127839e07d2892c2eb04ba0d027f7c5b71fde16ba891c595047e3aba890c631052931366268d9d04d2376288fc0f701fe110a88ec6cd0d4d446e3119119892e03d4222511781de3f9a3b0c66b0cbe18422e0c5c10f4e1d8288ac49d0a2d444e11e81fca1ef1c547809111046a43da888c6410b9219d2887c1b30ad144362ba86c72211442e25d843b09710d76310835d0e11442624f86a69fb33e4c2928fd8a0773fe4389467f83be40ea33ec67f0bea19f241fc571107d441e7898514a20b0f3483490ff09ee16dc5238239005a084a881c1550271440625384eca1ff0f3436384ec9b5f1acc6d750fd8e5e1bfa85ec25104aa42f287dcf8d10ba3c8a87cc23b05b543de07f82daa1eb3c8c2f68330a1e7190c7b2503ba15e0b7c81d50f1847e07f2877c69709461b74876c3fb076d43ae1258330a1d30ed43be50e7839e084a750c6311d4143962078419076d438e0f9862b051d43860ad90df81fa072286dce811e45436614b829303d6095401950d5894214bc25c50d18d2e1b8a867c6ab069a1bfa73fc5991cfd41263159048a193176c0338084a18f0bdc0f050c382aa1b4c85fc137021f043c08686a6a153055c26e81348893041408c4441889217ec220448781d2121a7bac3db071e045c3b683a29ddf16641034edd8c5616423c9c0e90ef21fac0e184850312112c85d45878b32081c1e187e30f2510d62c38435076d35a60708035008e04143a047d98bfa183c22246578cc6195c30844db87f6188c26d447d8fc61dba23bc47708f91e4602580471a551cf639e8791059d1d463ec875093ef0ffc4fb4d67824e00441024d4787ea0f523c5c69709711db63ec87628b77042c523458d87c21b9a241c5fb0c1e0a3a1d0c62f0e1d030621784390c21023e25886a680c30174030808f218e35b40608d4f074203fc07880f71ad631fc61983dd07c602246b48d67090612d46678d6f0f16109c050874b0e8e1d744f381170176040c0828189026a33ca1d0c0c11a9e0e846b383e707c635cc3388d6a874303046a7808f00820e846b583dd07d635a46b982431db90e860608d4f0ce23bbc2c6841f0182353c1ec8041011e014c042823b1a8208d46a381cd048235541d08c331ae6018402e8063199e0bdc85f811d0b761d643af87450e9a081c0508299010e022463f85a588c203422c6c0c11a9e0f64020808f00a6021411d8d41046a351c0e682411aaa0e441db857b21a1136e2c383b68183030461983a1218e1db46b644d381da42a21d0c3d916c62d946b98eef07d60f9c6b58d6701f210dc1c883b70932117c22b90c9066f023405940c18742350401f82c7011e0f64060802d0042040c19b823f010a134c63f80f31ad60f8c6b3858b21c6098c0fb44d380420f6401f808f047e0214081802f013a02d408084d31ad20f6c6b3858b21860eda269c4a5199e0f645b18b650f16134a088c1110d4d134e11f802d005e0f4c2d285c70d4e0ba40fc43378182040c013802d005e333c1d08d41007e431c6b6808f00c201741ec8b6316ca35cc77783eb07ce35ac6b381170eb2279c2698c7f01121e2c86190db1d063fd41db826304d6192c22584570b1a356c05e861105320cdc13044d3804e0084079846101a202147fa8f050c9a083c26d85b081830e846a082c7218e35b41ec84d31ae63bbc1f583e71ad6359c06082331eea31fc2308ff51e0a136c57d4f759a8e35cc1f38d671dde333c047806100ba0f64044878b05363fd422580bd0eae04dc3ae8cf30f0f041408b40c19dde35cc1f38d6707220fac6b58053199e00fc04783d916c62d9404280f318fe1e1c1db858d0f163a0c7fa864b08ae18440e886bf006616c406082128f17431c6b680610982135426e8d7119e60414867478781e631fc66790c71ada0f6424790c31fea041426e8cf289a70e846a0823f218e35b45b18b6509a635a41ed8d670962162c36786a703a61e1c0fc44d3a18e35b436783a11a82431c6b683d916c62d947ba82f121be359c3c584d321c21a9a269c0530d4a134c2e38fb68f170e846a0823f011e00fc76e83e31ad603cc63f878b199e)) (q (ReplayFast.packedGroup 6 0x49be01580ce9d4b07bc75251238b2a448c0fa526d8a9a2112935c5470e2d36be6d7849d0a7e3fb67f68854a4d3189433d5267849a0b8c1018315053a3c3c3db4f118c8219e47888afaa00b0944802526584b23bea062c0c508ed498e32382d10c4a19dc14785b903ba160a930c6b51d023af479185ed1e291a2e38c88431d7a3a0435486131fe60cbc34585ed1e45160e30986a90b0512b625684190a41497e20780b10c62111a816c4070a4a40b4807525d83d6076a92dc37d02c60dda92bd2570dfd09c61a882c9049209c292cc349049a1c6492bcf811e2949561a486ff10863af435a8f150bda3fe2929c8430bda4942923c24f0c4a18425f7c5471eae1c5c2f685eb0d122fba890c6ff0f431e8440850b38c62448485982929fbb101c2928fdc8f371e6c4274ff99ff23c8a832d0cf1f024192875c2e1069643aa864c5d9219120ae375882a93bb053c4ee487f828221fa000c04b000146360a3918ca1df12c4877458787c2161a402c54510093ece37b8fb29f6f014c7db47318c7a1cc287dc6b521f5485e2a69216a187430c53b41938a9a064a6b4c1411ad11a1e2f38686a4730b8c8755233829248e2916c3f7246546a606f91a8a34b0f9c8d245a38472168a8bec21f22f945263129148a457051c08b478981b21e22777c2251ddd431e11490c6a097151c825443587fe10d28f7c3f5245946ce11e91b2a3570fec8d55191847247ba848c21f2121457e0d89190907f18dc41f50d387e2434a847c23b211d20ce09f883290631b14418482f846a20ba873c0ed248d403611990e6826f011409b4ff581da457a316c62d20193e0e1f78ff48bf30fc47c142838bf20a0a784c1cf1e113c161f78f049deb00fc77a50fba1f63c52415c57110563cfa64ec18b031a327290fc2e924553e560b3840c875b02c42b9840f088e18440b4816d075a3e5282fc2d120bd071e35e921e838b071c0e28084a4a33af4198524f8a86144a926c5dd0bca42da7cec2411f39492e11d81f4a4930fc422e83d4a48f022c85d86530199491675781f68ea3018c02d80a70ea20e92921c0f308ca49060d88fcea47f191433c923d8bf611ea0a8c1510dcd1f563128678874700ec3ea86e700120e8a91dc0f11fcd48e617b811c8e7f070c8c6877500161cfa91bc41f093148d62fa8605051d48ce02080f9086e0214918c025076d481607c92049d93090c764522f81360264308522d8b42117c1e8522b85ce00ca3a7c2690e9d48a601881f6a44f03fc24c522581e61262911c64508164886311861086330b8c18c8fb10661487e3948f6ca0271bdc809521d8ca20dcc392521b9dce2ace0b581671e592a86311840b123e2a6e15289bf81e225b24ddc6970dc126ce1f883d085870b0c4dd89b30a7a26fa161c2c31536151455942c38a96150455042bb8586181415d52198c4e1c3a90bc1930ee6217476552159e5a0e4435382eb0065484e42587fb0b0948460778fcea41f129c2a985209d77093475d520d8c8216ba905c19d0a411d9e0828766a41304fc3c352078c3e1642902c4370165044e03f807b039104460898110a407109c900c08924013a7e3148e9ea403036405051ff83363b5213dc27b0c2147f60cc90baa3f7073410251f987e602128a9c1b722a547de1f88461079d47d623881a521751dee7b8877b038547ce365810e852f10048f9428d851a17f414b447d8eee070a1e0c47d078147ce0ad91a08b47168c3238214a3e3131c27d51ef8b52085a8f6c3f507a547ae0ad80ef034a07228f4c4370931479e082813f0eba045a8f2c0e5084a02828f1c197026547860a3818d10fd477e1ee83bca3b709140424c95a3b632528eec15b23b703bc0e4517f82b607223b3c13f0ece45fa8ecc237064d475e0ce81c8a3ab022406c80baa3a7056c07e8189039147462e891cf8c3e19da8e6c10f0269472e0ae8ee2885b1ca421651c987e60f3a43fc105231921f643f887d0109471e3ae811ca38b012c2c651c38032008404251c183a60bba8dfc017003e02128dec3010d4d46b60d691ac8f071d243c151bb885202828dcc3fd01fa12628dbc393076d46d636086bf07a546ce18081f8a36306348ad51af8c9616c28d6c4d9207946ae2c583b6a35311440c780baa24f08cc8934741806e1d028d3c03702960fa43a051a5871e16641df51a3835e3f9a8a8c62522a1468601e80f50109467e22d84670c21467632787269f830d1441c4fa18ab63f02235c6b5063a3e84791436586ca0e82157c46b08e61842152c2a5055e18428cdc1ad0271024607c842f012202ca8ccc3f50b523d8a4eec1c313ba13ea8cbc14b022e2ac427d4ea988da3aa21ebc3d507ae01f401580d0a32b11c41e75193843e07340f2519188e23f3a3f0c49f0a0612ea000c7e11ee200041de518f8932188c223518d83863bf408b518b87de11c47fa4ec981fe3b228c4c03b07ca3dc28c3d187179d2ea68c48ba9070e2efa8c4c383070a2e9a8c3c383178146160498f2ca2df45bc5ed42f385e62dec5df82f916513a3e06d8b128c5f18bc7475183884a0394053518185ea052408c517f820a049a8b7c383179145b61c18b28979b45b45fc83e318212e168b78bcd170945f617c9090a2f7053c0a38b34a2f303b48bbc08b019945d601f803d052945ce2b98579216545c607580dd162514ce29983b685e7) (ReplayFast.packedGroup 6 0x49e69179278a0f741ec90453538216476e049817087ff0ffc8ed4d3d9986062c69e5351882a3afa9a7c5611d4d175e30f840b076a12342eb4e918c423a429a6c1d905dd359e24f850309e129366b38a4c854308d40ea82a10425359e8348a4e8ed31da43c68d66937f03c44df864501a542f609c81330d82043a82ac3f9008201340788f9c8cff0d4433f50478816123421f4f958c62094c1af881301620ed40f68f95088d0bee823835703be0bec4245019a53641ba756c35b204920b6246864510592d5e12c90188b07160c5ab900e813b0274756429586c6407414a9055075e42f29a5c1050e814d161a49344a51f4a3c54c50e3849e0b441b190e28be7101c2f9534986ce4caa9a3c49d0bc1486629b9218a68b3a5c3978f150bca1bfa7aac3671ea9452616b91489ec31bdc7b04dfd8dea37f295fc61f257d4ace31192b2a367074c8d9521580a6485214ac62b06c640740f9829520aa0ebc054921ea687188c33b43a186d20e829a0c5c51d854cfe0a38740a67b0ff424c533b891a11d299cc23f061d4bb630d92eca66f075410d5335854e4a0a953c627254d3afe0658ebea18b04148625333849a0cc298ac6c726294cc60ff93168d0f1f04343532f96ae1bf2996c2d10fa94cae29b92d6a6530e441db50679d2e1044833512f8c4a191c89753278c8a11e295fc641257d41463229050a0cf419c28b5325876e12f2991c4071d0d4c861fc84bc953b4c4c2a18a9ca63f134c677841708f54c5e32993169f873c142794bef9f863a645f7531d849e191c16882bca6373e3442e87c70e6a127429f87130bd6145a98cc647057d4c5e06582bea62b0f3427b53138c76150c38952c985c64b22988c24f057d0a0613a82810c2116ce32085b2a61f3e0c2d9530d9f12200a1e3c5cb0d8e19041e385ae9d7718f475d530b816e153c654530984a60b6a983d24d1ff14c1620a8520a6070b7c51a53018c4a19da850d0a106614bb61a7904321433e043824eb98c824bb22efd0a10bbe179c75c86fca5ff180c15f42fb8f5a0bea91ac62324694bf64ed8e9d14451d0e2b78743201d48d6020803d088d452611e923522914bee087813aa0c33a5c397906106614bb630f92eca5f30ffc24c52f782ca1b1c1e690ff0b7613da97ac239043142863748835106e215442490a0a16f18f412690b6a5e70d9c38752f1906e201c28752ef9c32356c0c78ca0a5db171433b528d88124a32975c1771d454ba63028292a5cf187c75752e58c4a0a42850d0a10df94b8e31282928f930d3c125861b0f914b8629f89b6a4bf14c492f52df85c21d0c86752dd830e02340b852db81de033a931c24f24c540c630e903086070c0c35352d982fa148285cc03f061940c631d840521713d4630d92549a173d448184c979a9e342c0c58c96853f0b2414f52d78c421c3a15dc0cb05754b562a68aaea59f4b3c511835314f94b4e1a98a64a5a319142468678a593493492a468d8dde3a5c34648258a7e4044412513b8196247a89cc63d1e45436e86d854d2275436e89c89b69e9f18f49684eb9a1b6210a54eceb91e9d1a1e3e1885721e917be2f786868a8b4b242a2854f0a8e2a722a2cac70a8a2a9a968c63b14154b3e1a48345147d4b36652818f1ac94b2e9658a3f06a227ca965c35306aa2742964c9c7137a150c4d74f618c8e3d82963c61b06aa3fe2923c647248d4a0e11a82da895713c4277869d0d4212ac254805325054b161a389f29d27155c7494f658aa63d92961c35513b54b0671e8ca503223472346c68d10694afe2e28678a57b0b2450152bb86c63d6a941d2830c214ae6311848d24f54ade172835b255140c61aa9030a56b329c68f818b1add4ace246840b08854ac633984429eb70b441278f5aa55f12342058ffea55b0d8c129921b102607ac7ca52ab8c322a32841c105027e420a954c36f1fbd4a9e020803f0b294a9632883730e4d4a8e0e7829084e7186c7fe82c9049209cc42547b18f62213a950c64706f94a7e34e86a124454a763ae87eaa537058c1be4ec581ce08bc3bd45e186921ba417186bb0bc23b1437f5299a43e1a9a346c5ef0d1a0cc294bc5b906361b8a94ac3e9090d4a1e94380a0a0d71aec83552938d7e16ba948c6990dc54a3e7c08ffca51b18fc2f9528b863a0bf22dbc05100a616da944c60f05211e3e102878f0ed508560418214a50f28942424b3b967602ea942c3871add420e84181269dfb3bf40e1479f8ae21e7a941c25b04ae00ca940c6ef05c62a6435d8bd6865f0934197525d86c602c43ec8f5a9b0715c431b85f284e71e64139479f8d6e20da2cec29d0f3e167267dc2e724b92016402883e990f360c643819119f54976128925ca4ff17ec3078294a4fb00fc01e828ca4f7102c2225279822205c293bc0af0881269e4d38347133141f62b7867ea0130db483e4edf8bf619e26fec6231dbd33de3638afa99e301fc03c82da99df03dc0594c9d83d60a5263ecc7d19e206446b04c838726107263dcc8319ee06446bf4c6b98f6346c0c78c6a98f706340c58ca298d331a46ab8cef032231ea634cc9d1a22063c6344c61998e334c0c88c6098cf0d64804443d831e319a218c431087a18426e7c6c109e135566fe8dcf070a35522d8c6bf0b6149d60c380f71f353a963148eaf1d4a1642939c36d24c949c6027804d0379135e26b8a4709ed)))) (q (q (q (ReplayFast.packedGroup 6 0x2e3a4c7ca7b0406281a299c08101060c9a219c4330a66020404193ef064d14ce219898f0d4215cc2bb8ef10a661b6425c50998d460d9c186443388662b4a551cba317fd1ebe5518b6888671ebc2ff85f70866426436c8674a13315cc2bb898f08660fe41db897d00821ebc2ff85f7092e3e7436c86768867263c2b9857708660fbc7a0c3b70a6a3c1e35084b8930b26141f683eb1819261684d8c14886710cc2ba8ad0886727dc3d786a1213210cc25c83df009625f44fb87af130a2e144c785ff0d4617dc6018679174609047a080811db6060c551814f01d214044bb8f069e8301042b98577076e209c20f88531545300e2b9857722992e8e608859917352a8e5ad859916e510ce4c787af0bfe1a842b985f70aee2a8c0418241076e10cc33c4aa38f5e25f44c780410d4215cc2bb90d515460edc20f8ba3086710cc25c4ba38bfe17dc33c8bff104e214c5b44aa3930a263c351808107622a8c601817d1db5261634a86a3131e3d041fc869b0aea140c7db898513ee1ebc60f8ba3181216645684f41930a1ebc7a04bd5a1160eda4c2c23d0db215e42b981f70c5e44dc0ee898f073e0c944c28bd515a6484e30986a92426403a5eac6a10a4612e24c2c5790ae608f40fb862f226e0c144c789f70f5e15d44c38ad515ae4f644c283ef17aa2f6a8a0c3e707da2fd24fbc5750af244a24c7c6a1279e263c3d785f70bfe19dc13e867501fe090434a89f70ae64fa40ae91411f4d263e4c793e8a7d723c41aa834927d5263e3d785ff0bee1b644c783fd0ce9263e0ae93f90f5e17fc2fb85750af215dc36c86750cee1c2412080ff042e470c8df8067006618fc4c78ba30b3230229fcc7af183e4fde36c93e8a7b317dc30491750bfe021416c87d527b20a3a466c90f131e080c4664bd597aa2e3a8a0cc1f17f615fc5c347af8dae15d42bc8245042e16e430485730bee45044bc897d159a299c9fb8e71064a455452087af13ea0b449ef828ea7ef17fc30485f705aa0afc079867aa7eb068c76a5141a4b615d42bc8245042e2b4450c914114cd4fce2b9857927794fc6576842717e54fbe31786a30ae615e41b390b0a7db442c1db53eb8bfe181c2fb8a2911e6486c4eb53e98d4212ea9f3c523030d4f965518ad2a7c72b8c5ae826916b14f7e30485f702f20a425e5d3df07062f243378bcaa7c31a8c185836aa7bf2f6c3378bdea7bb4f6c1c38bad0b322e2a9edcb8d0b322f129ecc03f0c1217dc14981f101f2021221bc437076d4f5e35084bc9f5315cc2bc803f04763ea40fb53d58aea15dc26e83d2a7a703ec9e24b7996f215fc5cb4a838ae62b324c2c573130e26142ff86070bee0d2490d8a82a7a3019c9e7c6d90975362e6c587188f373ff43cd8270a79b3f0450c53cb95ae077c4fe4aa395462b1a997d32f0b014f260768084a78f060421f53c5834207229e1c2391e6d4dde2ba857726ed4f06351830aa77f2ea45b08b5f07022d7213ec5730af209f49dec23b03ed4eee35093b987f212e29dbc00b245546160859184a76b17f430286769f4b0ff47d24d459a8a30e41348d52a76737c46d1826918b148f62fa923ca763140c36e4e7786921c0a738c5d90bb60212736ce75197a113c7364e659972114c7324cc39cee39c42278cc296771b142538b3aa74310549d04f778c8a014c026840b1eed1b0e1dd8a7a8c93192436185b6a3f319142fd84590ce93e1e1f983fd08e93c762e492929e3309247c34c138d6a304a59dc04f00a613da2efc2df0bbd135e34c84d6903f022459d4737870a387231fc05323f1167e31f82e30d76080c2cf8819103e3a5c39b87b91d823c7478c53af86520dd297bc4a725ed466e0aa919aa75b14d40c34bdd8c722f729d5c34f04964ea631e87bea6371acc98d482b8c6a092c30e882aa74f14fc74453a58a4a3f1a9d1c4a10a5e4d5a9d0c64f08fd4e7e29f849d2636419c19985ed90aa17b4389539d8d0a1bfa94cc1250631167e35b859e88371bd4303841b25314e6e34b851d0e454e661b3870aa72f127494048298ade184c4148718a4ab1aa492a5395849642d61a787bf8f7e4e5434290b4a72b3c8c34087bea1eb216c3e382e30d6a43d29c9c6150d521494382480d8e6a216c4068f8d213d2f76760820317ba0a729c8d00d042608dc183538f847e07da9c6cca11ab6062c68a538b9a3a062c6525389875e12f22cfc6370b3d4e1e24e93858a7e1acc744524f8812493a9c1c08d00654e068088512a6ff092c1a383308e731ce4198468f8d1e1a24341834924a7493498392530dfd4df601f830aa2af123c8ab537b9f024cca00ac75d002a015408c533b88164cea9bcceeb04311dce64f8d13031635620cac517101a1dcc0ca4fef8c823fba9bbc3f507a1417e312905ea6eb074413052278cea489c33b53739bd615fc6c85211833248429b8c64508e929b61a48a6c9fef3d647fb536f879211d29b6cf2510214dae79f8a7aa13f3d5c38b85ed213d4a962ac92a4a51b093494653698f0a1ef25ebc6eb05c62f5c78a4f938a823e4a9b3c3cb1fdd4d9635a92c89a17342c7fe536386924272882c64b22094d863328610a6bf188c7b04cf199e23e429aec5d10cf94d6e32186bd0b1d4d661f983d2a6af10542ab8520a6ab1b04371525f8756497a7c7c72b1d21163e30f85d123a2383c2c786751f1e1b7a521c6251485) (ReplayFast.packedGroup 6 0xf4c260812b062220745cb4011939a2fcc4c68bc3029200dc02787df13ae1d7c09687bb161e011439d87491dae1cf45c082f70232040c00881e10f462bb4900826d27e21dfc5e947a38af215dc01e93828e7b27345f9812d006e1f7c4c68bc302921eec58780450e761d244eb875f009e1a8c2bc8577007e1cf417883090232040c019808d15da1e8c900473d931a09f45d580451786052401b85730af23c0c0fd8b9704c61cf23ddc04f0f762e0401f91848f77275c3af87bb175627345f9812d0fbe013c4c68bc3029200dc17b8119000a00448c2873b007a3b5c576826903c11eee027898d1786052413e8b8105ee046408187bb230904b64c68bc30292035c07580df01ca03a45d58b0f15da2d9c096808b033e2e5c15480cc93af27345f9878513ae1a6e07580df0d362eac5878b9713f708d44f0c2a91e6d275e4e68bf30fbe26345e18149006e1a547b8804b17e2275c1f983f50dc5275e01b89cd17e61f7c4c68bc302923dc40258bf1000a15d42bb83d327aa13048cb8bf48fbf0f641f483dd0fbe2fd24e6c9cd08662d9a4e6c98d17860e1c5fd8673175526369fb8bfa91e72ab490448a7845e47123dec089013d10ce35084328f7701cc0d481328f474fc43bfc17d17ed1a6e5f985730af203ac06f80e501d22eac5878aed16ce05fc84787a317a62e04131917c886705dc25e4321833e0722104c0f1040f0aac8d141a38092089439d412d81f604b41888b490efe2f8a096c20708661ef45fc8b81039a088c18d86950aea15dc0d180830dc61a6c7c8832103121eec3b28745041216645f883d327aa13040968b488347081c5c081cd01f6068c14c822305b6098c34d832126d207823dec31b0d2a056c3714207844601242b98579211e45cc57682f106421ef45fd80350cde19cc5f98bcd01ca3dc2102c00d013d068e18d827d040a0c445a48b2f170207340a49165044601240d18bfb114e1cb403287451002081c3378bf90b322fc447983f30a022fd2479c5750aee0f4c9ea84c120ea2fd2453c8a70cde2fe2453c3d922820f843efd3d517e11dfe0a993c4840b2cbc0a482231702073417b82050e8a1eec1904115820a045234dc2f122e626345c044338cde2fea0d1c7df170207344538bab0d36068c5b3874508662d240a993d317c5068e479877f0fbe2e040e681a304c6431c59741a38d362d9c0d18be2931b0bdc59741a383460aac678469b81d21a6a479cb0f01be1a6e34d8bf28fbf1f7c5d588a781ce038c1c08b6715da05fc5e947df863609f6351827d061245ca3d1c6070bee4f1c269469b8ce62fea2bec26d212110ce111831104090b3e0b08f2c857b299c2be82cf057a0c7434d42bd8ae626342be88a7057a0b3c3d182d104fa0b1c1a1843307122dec3e7869b159a1cbc38c93ca8f470b1c1a18a1b143a362c18e835b14010b3e2be82bd114e26342b987a3059d1ec6354928e8f4709f421993c0859f0b1c1a1836b05a2286c50e8a01063a362a15ec8a70afa17fc30488f3057a1ec416783790f4606bc15f47a3886615d476993df27c10af615e82cf859e15f434dc35b14810af62be88a711e60b3c3d185b908661a542ff86090bee15d42bb8a4906d61b8c33c83fd0d363b4c15f82bd214e0de41e881a327ba1eba3d1c4330d460c2c30485ff0aea3b4c15f82bd035e0de2167c8a70afa10cc2b9857905e20b3c3d18ad7150e0d7c0fd914d13f91e8e3d187df08660c745e447a38d2a1f7c21986e30bfe17dc33c83fd0d560b7c304857d068615cc2bb831d15061c6442487ad215e44d40ee81df17860edc3d189f48fbf23cc2dc87b113ae0cd42be47b18bfe182415e881d17d90b3e19482f1114e15f41b582cf13991e9629a84988d3718242b985f70aee0a440c280b1076e4f5a167c32908660c745d385b905e2229c2be836b04c618242ff8343131a1a54351869b0ae617dc2ba85770dc619e41fe85031f6e1e9435582cf17860edc0588ad105223b4c9ed47a5886615d456c93db1da64f7a167c3e7045e0c7416f93450f9e0e2c07382cf0f4a1f7c2e187190f6244d24ebc2f1114e15f41b589cd863a10cc5e4915527bd264612590a091e726342be88f313220d6c4e68573143610cc2bc81fb229a28024c8c8f306be15f2479c98d114e28742b98a1b0d5215f42198377140e2f0418e8a01251e0d8c4e648a78a6e17dc383c72b0e0d20762ba85790472085a2bec8a7179e15f42fb872b0e1115f62198bbf11e615f44c8881d15652646219898f177e23cc4788ab28afb15f45a381ab06f115f64c88433177e182435185730bee15d42bc8311171e085c76982391dd60c1c5be8bdb13ae29145258a290afa4a3a4c8c433063a2efa479c04f00a2426a453c4330ae627ec453886305e623ca453c9fb132218bc45388f113ae0d1c5598a28914f0d441a288a7156627824c8d3cf1322292c1a28ab3150d4f3e1a993ea95ab2d045aa8599169527ee219898f8d460c224c6c5750af20a6410d898d06ee2e4c101898f15aa2f3c1a4834715b218bc4fd4ad58aea15e414c821b131a0ddc5c9820308662f0418e8a4915aa0d9c56c4ad58aea15e414c821b131a0ddc5c9857304062b5492c898ea29b0c740ef8b7a931b15d42bc8299043610cc4c68b8d17260df419a819b171e0e0c5ad498d853215d44668203131a2aca84dcb470622)) (q (ReplayFast.packedGroup 6 0x9f40a48b5d01c629d205ec013017a2dd2052cb210ae615dc1db841f15c6010440e875f0e9a1e1405380a501c600345ae90c720aa2d7a40ecb21009a48248c28b3c8fc710dc1fb86710eaa2b8c5ae80e30ae615dc1db841f0db62c845af8149014e1d2c3ae811d05e2455489947558ae615e4131938f27c519de1db82bd8c0e17dc88c40bd802201042ba875507f202f415e85031d0619da3d1c4611e0902f615e86db096a1c6c1fc80fd1de2056c05e85f7091a4324027804d00a22bfc5848b05062223ea3aac0110eaa1e7e1fd879e8eab1d543c4479f8d4215cc2bb8bd48f1317dc2ff86748eab1e2400840bd817a1d543c4c6a1180612e23aac0bd01fa056c0e480bd008215d42258f0507ee03f433b86db02b60624738804f009a014457f8afd16121d54582467781fa1a542ff85f70cee065c34dcf9d0dbd065e2ba804d00a22c4458c8b050b3225ba05ec44b0c0e17dc05e84b50e3611148fe8b1a817b15cc2bb8f4100de01f404081a08027004400980bd0022065c34d42bd8bee15cc2bb83f9076e181c25a81730889065e00886070d42300c07e84b902b6065c90581c8832f1a8460184b9032e112c3c4853b038e0af23c4c6a1180612e407e815b0392066c0ce8be88eab0c443b342cf827e43120d0c041020f041c0e4419781fa056c0cb81c88237112c2a240bd8aea112c7828b69089e114c5b58b710ae615dc1fb83b7083e10dc57192010e961d7460186a1164212e490491ad1679004e00886a10ae615d42bb8013017a2da478283ef076e107c08d843708ba2b8c5b8878903222cf49ea908a823715cc2bb83ef076e15d47418f05016a17fc30386a108f6453c2738b3d2216107c57192010e96479c59040bd802215cc2bb80bd07ee10dc1db841f02362bbc3c4818901fa06845a5815303910686900874b0eba4824598411b81fa300c02080530eaa041e0af82ce817b1a6c00840138022004c08380bd023630441f083b903422f923a3c5ff0bee19e20d0cb330c0e17fc05a84790d4615d42bc81a1105e2a8c3a38bc704fa2e0c18582f7145d1d1e07d91fe8343304402280b5175e45c4117879f0e8e30340a587270e822d3408181a11fc51d1e0ac86070ae617dc2bb83f9096a1d1a3cfcc11045e181c2b985f70aee0a241fc84b502b61d1e1db84450e4e03d49e28b4c85131a54371411b8d4215cc2bb83f7180603f41db841f02361e240c482888e4f04fc9a5411b816a10dc60183b90d2a17fc30386a10236482c0cb819d033611fc57a87270579046e60180fd0ea902f605e80d901ba1d1c21b867115d102f62b9857707f60edc20f80bd0e961d5c9008747180603f421b867115d2046c05f81890eab1a84144c1c902a3056c25c411b85320a6c9e18ae6817b15cc2bb83fb076e107c05e81890f121d1c21b866d15f102f63ae85730d4218242fb8579051202f400580890e8e300c21b817509722b7c14986db02364e3c17940bd82a215cc2bb83fb076e107c34a80bd0eaa1d24050874701fa19b43bfced51f7607223a3c17315e10a2633887df0efd05462b9857707f60edc14c93c302a22e6c14d8baf04861f7c30385f7088a03d47ff82da82a30a649e184370ce2054401a8ae705362ba20a8c28901fa0a649e1804517160efc5c6822d02a245fc5ce43bf81fa3b52144c0fd008a0a6c33882891daa2e9a144c22302a245fc5d8415187be0542083c5730aee2dac1fb8437076e2b8c20f80350112036405087890e961d1c0c489e7017a0a6408393c316b60a6c3388b5c820f1d743e9804516e60f845909209167a041c5af814904621b9a083c9f716e60f841dc87af0786130488140138f4600441448b6f0902181c1dc85ff016a11e43ef85730aea15e42bb8535076e020c00981071551004e2b985770022120430383b90bfe02d423c82890f462dbc29a83b701062c8429b84b50fbe2dcc5b68adb01be01142ba857900262aac083c2170f5d004e0a5803707ba1aa48079213109208ac8d380650026042408387e3077e1e7c8ef47df8ae615dc1fd87bb8a6a0eda3d1c01109021a6e0b981770d350a261dc848107ba004429182890eff05cc34d471b8d4215cc2bb871a8d37181c2b985f70aee11149dd83b685130a2406f8ae30112109c94342898a46181c2ff80b5090211e402085f70af215dc34d8179167a1c3c14489490f4644b40af89b103222dc45b1877f16e90a2634d8b3d1642181c2ff80b5090211e406f85790aee2dd4144912d0f761494904929d09090a2630385ff016a11e42ba80510512251c36a87ae8f7705e45b0893d156629b23bfc71d0ad11c6e9dc83b689ef184c3548c20886f15cc2bb83f7086d0af615e86950d4215d478284f70e351cf63548613265d1a6e027810b0f450f6635085730aee0fec9f6428996d62db405a85ff0c0e013c0298289167a11e455f8b688023004459742898d2a1a84027805309e507865618a8f0a4a2b3a096c1b709e50046008898d178608b41148bab04fa2e02008c9cd17e626345e1814900222d2408281e115da0a2408c875f025a1e1434d4289931a2f0c2b9857905e20bdc17a8b8117a60a240fd41e180222d2408289cd17e626345e181490bfe17dc072812d02320bc417b8b8104fa455433c412d820a011c5f9898d1786052401b85750aee1d643af87651ee20f645e683dd17e2) (ReplayFast.packedGroup 6 0x1d2c3ae81970026051c08e82f122e612d438d80370bee181c02f84450ce630245c3822b2389065e00880010bee12d438d860700be1114083c575020d02962fb8011000212d438d860700be11142ba81a3032e02945778107891a3c12052c1a3032e041c0098147002200042fb84b50e36181c02f84450ce2107c02092010142021c001800b0e820a248f080a5009e042c79640a58aea02943d18afe8513000400882891622453c58b42898aea1e8c9218c048347004400085f7096a1c6c303805f088a19c420f801300822bdc9008b19009a490c8c28c1b23c22d520cbc04b0026051c01b85f70022000425a871b0c0e017c22280ff083e0fe402083e1020e1c9c39d8741155a002c08e80a105e22b848b9804f15ca3e749198aea820f17dc0088001096a1c6c303805f088a03fc1fc8041046208ac112810715d6472c5734107802200042fb84b50e36181c02f84450ce2107c009920120b6098c9f98b8513f62c0a02fc17901ee15e42b9908f002210dc00083f9002601042ff86070d460c3402f810720aa3e740cb804f00a2014c23c81a305122d2c57f8b3f168e113c17c88d88513004c0088001096a1c6c20f8105241246343af876303161e143e58b1516062c14585917d06aa14a20d1c013032e2c4c5a68185831621fa0a8c3dd1ee104661f08f70820f00440098437020e03a408c41078022017c00981470af215cc84782f3023a2ab43ae84370aea461c4178119020e16e45e54119978e0e0c5ec4107802645bc0088001020e12d438d841f07d6068c0a8879322c1017e008800101ee0fe400980411656017c0278f9d22d9017e0098b2b163e45b400981410022000421b8b33096a03dc38d841f07f2010482a8f9d15fa014c0c58b3107ba0462000cf0700221f7c144800100be305411289f71739017e000828900be27dc2b9857922ba423c5c2405f8002061411282890026017c4fb828880bf121402f805b043a15cc2bc8b2522ba2b9c5c28b41226e07dc17882630f061ddc0e1818b160a08245c9448580be016c10e85730af227dc5928ae7170a44dc0fb82f104c61e0c3bb81c3087706247f241858002017c02d821d051200447838c03130a004c30485730bee15e459b8677226e07dc178830504c6061457b82930f061ddc3fc81c303122fb421d9103098213fa21dcb550316082458c418580260a240008677226e0c145ed85730af2423c1c28bb68003000478387af0002004c0088f07180626148bd8b35181a03a4144879f078600dc39d8aad182a30048e287791ad248ac0e18b4f020606247f1406580161d02000c28900223c1c60189850f3e004c000841f00ca06141e1814f090a20820c2c17b1e0d01962b9857700220edc0378c03002601042ff86070bee15d407480e7032e45ac5d784d313f6061429b921b15462f6453d8349159d00060088f0718061e7c0098575000203a4073819722d62ebc21d89fb15462a3a000cf070022300c4c282890f3e00041e18013029e1d54373848500ca1fbc601848b16651b9e009814f002215d421d87bb16621de44fc86e709f60eec49a47bb88960044601801316662cc42278afd217606240e147559e0e0044601898505121e7c1e18013029e00dc03287ef20ea122c3aa475ba76e0282242c037006a2b7a1e1c9f707b10006009814f0022300c00083c30eaa1d6c2424755898200446018bff0986131c607919b16990f0e0088c0300261a8c2b9857901d2039c8b58baf0876423c0c28b3317060c345ec82f9145500060a784fb0fee1f6c00080e901ce065c5ff8baf078627ec5d1400189f61ff43aa800117fd1e7e008879f1e0d1ebe0bd8af28f3f15cc2bb83ef0f751d561f484851f5a13ea3a3c38715d51cf607380e115d119de4fb8b8487b3012c0248b988343087479b8b84832f03a474741518aea15e439d8b85230e20bc5d4411995fa2cc4599844f090d041e01b8039164502965aa83e11695028e1f080e30e4d004e05280a3002600440bb8151023201040cb8053020d05463508150832f065c08c81a0857b01ac0e441198ae615dc03e8676814b004400980a3014a1e7c1fd85770ae60edc25a815b057a07240cd8b0c814b028c07780a502b602f60cc81c8814b1e7c00840a3817a004c00886a11602029433786d70146300c3f184b88147004405e801316022c845af814916d600dc2b98577014a0fec1db841f0b721a845ae80eb045a1b543958b6d07b212e41f48ae30eaa148c39e8b5922aa0bc43a38b5b00921cec3a48aad0146002c08c4747a7860adc5b1473d8c121a8c2b985f703ba0bdc185829113aa1cf44e940a5903a1d1c05289fb0aea1e8c3d78c030d421a8c25c905522660c2c51e40a587ee10dc601881d16b21a849f180a509711d1e3a380f1040e2d8a40ecb730bfe17dc40e894704fa19e24a3cb73103a2dac2b98579047a44dc0fb82f1060a2c844a38b6d029626340bd803704c60fac30485f715c60a4c0728783034627845ad498d8c0e3ffc38d4947809a010430385730bee15dc1fc84b502ba0edc9e48444903b013402086a107ee300c079881d047a02140ae84b8903b15d43d18b6907c210dc57180350ae615e45af881d04c64fcc0fd8ef516ba0bc45ad80e31642052408e8aad034520765af82310aea1e8c5b483e1009615cc2bb83f7076e107c21b8ae31642))) (q (q (ReplayFast.packedGroup 6 0x3d5a3aac48511c91d4e00b803d008244e479188b50c764acc45b47478c7a245c126834906551cf631287528e4f0d4c7fc471b8c461894445470780821df438a897e8dcf00fc93e830f058e0c6c6c546778d6a0d2496446098c421c1a2d5c8111d021ea200bc017090d1636020877d130110ce023872687831afc2e486dc802f182447f80410fc2005c4a685ab0a46403c4b88433078224b42c6895d080e1274287873510b620422d5c0410fc2253400b86b5097e12f427c849b0942163433b87f110aa132c2d583b90c9a3c7233bc041097a1a9424d80170d6a15bc375867712e21aa438c883506860b7c85c88de8cef104402084bd0942257400b87e10b1a126c219892d080e145a304c0410fc223fc00b86e70c12005c02087e10ced1b9e3d080168cef05942c645ab802e007403b83d30b5614ec2c6810326a218264a6854d10e516362c6894c8b57204400b458d8a7e25722bfc715113d14b635a8bd68a5314fc7ec44ff83be160a243c969090b00fc02084458c3e16521e0c4a100820f02219c72b1f5d005e00b8978878709ac6c743c18a5a12f200bc01706e610b200bc01710e50ae602088d4856718647ee42af8d4a12f200cc6970979005e35e80170e523cea00bc04111aa006400b818902e10a2648d92a71245085630d8990820724fc2a4894c812f0b841a6930680b301642a3854f12790166436854310e1015604b8623012e1e4430f8215020634c40248d0500b2025c30f8ef51a0601546178425111a24cc134857f1a1a199469d41038092341402c80970c3e3bd46818055185e1e441f8866b0cc64ca46868d3b1a4e09a42bf889c80b3189404b4055812e18943c8804518e6040c7fa84611a6203b48bb81890896134c20f8055033233e202ac05500b2121a10acd27032f0fbc9944097808a31cc0248d050f222d4c5a8809701e203cc0cb82b30572031c30891990cf1065e0228c73012e03cc078807b009234143c882190b5616a433c4097808a31cc0248d050f222d4c5a88103012e0abc0ea82130f22012468281970b522d4c0228c730206025c2398461046a19e20cbc791009234140818b53008a31cc04b8b51266e0aba04bc0d1005600a404a80971dee08541e84103808a31cc0248d05056e348205ec19705ee0a2408180e500262dac0ad80d91626035c05e410381ae00041cf860707fa0f0408191b90a6a463a081c00107860a2407180d9160e040c5d6838f168601742258465176a13241de87dd155a482459343c38512036406b83c1078610ca21bc001073e15fc5bc914306222cfa219c6710d2a19cc36f43c387fa19cc58d815b048217dc0268f9d1f520c9c84c806687830a24071801316ba19cc5ba42f780020e7c9f4428980262b8c000839f0865004e0cb80e105122b8402e916b01b62b7400989fb15ce19c457b810315de1664000810315de0e3c9218adf15ea063426483c110650a260708197002645ac3388af701b62b744fd8ae702062bbc2cc8289009a4612144c0010ae615d401f897f0afe2b92103c4c50251040e2308102832f05ec00841078d6a0b8c9cf41038aea15dc4d940a5871e0ef202fc78f024d004e073873d002605ec5d940138a460046000839f27ad000600980a5028e00dc02f8011000212d438d841f032e10dc39e8207020e040c3bb877903462ba44538aee8207004c0088001096a065c21b805f0e7a02940a3871b083e070c0c482f7155a068c08b92090512040c7f18ae085ef004c0528147002200040cb843700be1cf408382070b7200dc17b89f722ba0f0c39d83e10db23022083c1970022000425a81070e350bde00980a5028e00440008197086e017c39e81c30312081c01b85750512140c741903d22b20bdc11883870e760f845d642f7814a017c0098ba7178a2d1411783e11ad10a2602f80130e8e2ba2103c013032e017c0df8207051219b48984289840e004c02f9144840f000436d86d9183d068e3a48aad0eb5065e2fb85ff00be19e402f80010bfe17dc36a867a814b00440008575014a140c74140a580262cc4052805f164e17dc2ff838716522ce436b8678814b004c02f8001164e029459b86db070e2ca2052c05f164e17fc3048575032e2ca44fb80a5164a03cc2cc82bf15fa0a6c50a419780be2c9c1c38012814b0f8402f801100022c9c117843715be004c25a804b01ce1c6c20f804102ba029457e804d1f4a08f4591826914ea05048c28b1e814b004400083f902ba01047718b250b322b7c25a805f164e1c6c20f85ff0c1215d405a920105360afc3a588c70f1a0214777823d039a2c8a02fc011000212d438d83f90082181c2fb805f088a03fc33880a5166e065c59881a30462089459491cb1649068e00980a5002200040d18b29029a017c56f80e1006a17dc25a871b0c0e11143388b3701fe107c8e2874b24022cb41038afc8347004c02f80110002029456f80e1006a0fe42fb84b50e36181c2228671166e03fc20f804120aa3e7457e804f0086014c9008b1f16621d2c0a0858c814b004400085f7096a1c6c303805f088a19c400986a30aea029407080db15ee2b743d189fb20aa2bbc573827d06162bac2cc8ae505ee28f2052c013028e004400083f90bee12d438d860700be111433880ff008202943a5875d023a482417891730346451c5aa804f1f39068e0088001014a) (ReplayFast.packedGroup 6 0x3f222a7c105027e3dd202cc0591282153c2c9856a8b3f189c9794593894e164a2cac16f1231164e029804f0a061b04279454f90ea153c2c9859f0b3616522cfc54f00d2007c02685a5196e3f244978427185202cc0bc816f0c5e328c48c834912e901662b4897d00b2257c4a084091ea62154208859e8b4b014c027818b1a56113c698459f92be014c0278517093a33fc4a7459b80d601a40e4459580a601346bd8c85089e35da2c9c053009a39b22c7cded1aee0e1c705458d905a2144121848d0c46191420592b9087e03dc1cf80011e4e3d8416d457f802e191c76986bf0b9244bc2c78ef48a931b3408742a182aa04cc09c84e9021d007631187830e2a15d41418f01222200741508ef30ec102567c280d3019e126404a864724410ffe00b83fe874f0e3c1ed83a68a2b063c0e1448788c2033a242c49f0d822102222c59b10361152210c5490a9e26d2164c6cd02210a2636093b084e735d41c38e08849303cc2d2407782aa42f203ac1ab1fc901ce0a9810b23c501c63e38f8d0e6a213c28a85e30e05019e7ac8ebd1d9d010600b80851f3a090c36f403f802e03fc764869a807b187c2e88590803b188c32084950b9619d200dc03b084a0f8c7f54017802e00fc020801b003a1114461401d8036005c01e86a90ade22b403988b1051210b403381c706ea18942af8559110222ec9cb88bc8037006c039801d00e2221a00dc01b00e301c4144401b803a0a240398017003601d421681c7042622141ba855f0ac215fc448859f111d0076242801704c62e54164803d06aa01cc00e891b1b1623d403a80170036084c1448073085a1ca40e3837503723ee46d3401d890a0924164803d06aa005c00d8075003a1c641098905090e1c1a00ec01d1086213c75e87d106620e2416e831b26f901ce60b801c80e31894033cf8f0e52019a01ecf8f12e100760388f8f003a23b43748017115600f447880410efa1ca42e488e500ce23a435486230c4a199431c88d711060924164835504e620a42108dea80e33e3c00e8071002e22ac01e88f10e52019c3128b9511060b246fd4071807a0074478801711563e3c01f80410b7201c4472872900ce18945ca888305924dca038c03f0082164a00ec0410fc21df401e801700e601c400d801d00ea01dc10983270e2a0f4c2c68595121a2ddc7d3459580ea3e3c39486bd00ce249c31285b900ea005c00d821300821df42ca87970e0e3064482459580ea005c00d8213110a30642bf458d80ea005c00d82130e2a01043be8f8f007a00fc46588c3115a23143948d9300ce189444045299bb631141368d90890f09345ee43698d5a416215cc37508590a2601e897884df109c6f4410385c242da01ec1030dfa0a2415c82490c7a0b241b4913910b23c3c14e84871e32098c00b8b95007a00fc020932b0e560d0c6c88cd71bd631145dc88db04de036404481491d0e108405091c70e95121e0ff87151312080c484436982061ad448486b10d6a0ae413180170c421cac87b890685130ae437e82c90c7a040c14486b106d218849538263002e2e5401f872b21ee36440ef897e86d326242c6871504e207fc3ca879d12750a2637e82b906a2040c89c885910aa1e6474b827110720a247b9858c85730ae4081932b114249f431282c700ce45d4337867306d2094c4914369a6561bf431e8103002e006c01f807506d223b4187821312120c6c38a86b524ce26221b4c6fd049a18f408182e1068a3f0485b87c50d5e1ac47878f1113110ae637e863d02060d0c15c88a106d2093487d890886d3040c5d242b986d20d9c441862106861bf400b872b21ee227c79f88551d2e20e41b0888685230d243ad4103890a1b9c24385950206005c020871b115622041ab82b9117a14a4148471b8b2a1b9c38d889b11060d4c38c88431d023d24442471b8dce121c38d87551d3a210c7408f4912091c6e1aa82490c7a040c37587191052212c42187fb1d023d2413984211d1a233a373c595002e121460b86e71102230c45886a91ea222b2373c5950206121460b86190c7a1b9c44d891b049242d2373c5950206305c30c86a90dce4d8c44346e78d5215bc30c87c911ea0ae435a93231229165601f85950dce0d6475846e78b2a010480e86250206186400b871b0dce22c448d863d0d523fe435a88f48dcf040c30c83630082407400b91750dce091c9d488c28e371be401f8041068642e418786a527a1165608186190dfa121c9b186250b2a0d0c8ba825306a6234a2cac4870dfa040c30c86ff10861cf43a344878d521aac3aa42918fc222ea081c1030b2a1c6c24388d7111612144988613002e22d431e803d007e4194488825305220d4c163846b11f1121e24388948dfb005c45f44878dfa184c24346fd91be00f401f86ab0f1a1d4c42a872f0dfa1bfc291834324fe48d23c6c03d00824acc35986b10fc2007403b83cf12a61e0e3208f1c8b2b040c00b803f00821c6c2ca8783116a24c444586a90c261e341a18359213a24423c6cf990dce0d244884783807e010438d86f9007a22541b1927d24fe4ac4033475b849a4ea2081c103007e205c48b861b069e092c9d48017007a010445a92b30f7e18ec45b410391be121400b86ab06ae040c4618ffd03be21243d690af1159040e355848502061e6c49841038c7a00f402092b31d3a210c74087e10206)) (q (ReplayFast.packedGroup 6 0x3af48198e8491071ca444143ff82b203f41ff434b8696092c1708e9d24a2210a102c61b2755005e026801683d31b4c8d9808e83cf11243af874d0f0a07a40f3805b0409251e30385ff08f124fe01b9168927b162c91491aa927703bc0d2919508e249ba49ac0f907ee47a2499c0f3009a05741ff46e98dd24b7a313c2e1068a1aac31341d783ae085a498c9d9024a27a247ccfb711f20f4a488c91113d924b6506853f1421248e4dd84ba92431ad435886b314b9245e170891692370fa42804905920a271c55d8541158d1ed617186b50f6a40fa48bc2df14a124560e981fa922314fc4f4490d8bf617d4026805308fd24263f081970909241e51a853f1461241648292d5137924162a392e0878731341e1826704da310a1e1c3c3187923fe3608d66862b1ad418a478194b21e0247cc02f00620bba47ac2b51f0a1842478c6ab069a4d92476c2e703ed194e06a80d3005201ec109441b8ca63ad220cc419083523a60bb8d52896f1a9c25b839f0001239603c8326906b0b7c376849d024a20d43d9907091bf07dc18348d791ae084a46cc3a90a1612ea46bc23704721b7a469c6b506920b8c467d261249a232e4218e768e0f124c16a80c70b4b169433d45df8a6e177c3838ad2918f1aa47e247078a4614dc29a849b096614bc56485df0e0e232c4678a9314fe2b3430c83490ade1aa44638849106e0b8c53348cf952629fc30c8349118e210c75e88cf148240744fa8a9914cd233e1a486ab05c22a02465c5df0a5e2b1c29a8a93080e14dc56986190936148c4659107118d232e4be835306aa29041ac89f4918f1c0c56947078bbe127c55d86bb14ce177e46588c70a5e12cc24f849b0a6a148c3838a3114b61aac35a85de8e0f1acc3be88d30d521c1c9c2930314bd232e467849f1196231c259849b0a6a14bc291877d11a61aa480788431d0244e446b93a714bd235e9368753102214fc8618a11201226f2469cac1151a428c7928716919f231c259849f0a6a14bc5448aaf119e1df455a48cf89361aa445648cb8d6a1acc52d48c78a6e14d4297849f0936148c55c86b3117e404400a48c58b8a4b9a461c411002922fe29f8ac4802b2b147bd8a9080134c8425c4007848208f414640038012001c0028003002a437245ec10523011da601a80e31ee1179e077915e888f05141ef91f081730d34223405f8bd6179c978400d84421da43ab80b90016003402f41a7834e3e4211dc23b060d22ee35f85c70dbd22de1f884612449132e27c84ca916b172452648b181c24632456c407274a149488345a78b4e3b4a455c40b223e03c474184788be71bb42f948a78ba219d2450c4071b5d227e35e86e0913b1744824489b9862316c2638c54912b08f4193489186923c8c42a8e970e5e1c043428a68911f20fc78d8f2a911b00c40e88431076d222e18890828fcb45f417c87850ebe112222ac6b7077618dc29e8409093a1f9422a4017802e3e92443c0171565221600b8e708837005c20d41c5802e071231fc0170c7d220e00b935a9103005c7ca4295802e0a52439c01720a112ae00b84aa90db005c9564841802e3a9241cc01724e920be00b921e9053005c7ce43ad802e0eb2413c0172429207600b912c9037005c86c4817802e401a3f7c01721291f9e00b8faa8fc7005c7bc47df802e3eca3eec0171f351f2600b8f308f7f005c41347bb802e3d0a206c01708191ebe00b8f2e8f47005c7714033802e00ca042c01701091e8600b862521b109be214826e857b05d415e80f501f603f4077819b0f3a1e841be837920be0cf475882bf1dea4afc76947a183361e7415e80fb01fa03bc034807b00fa1ca433e91510cf617242fe81770f423ac476c837505ce421a3d0c0170f3a1ca433d86230cfa4d6c9c7803105ce0edc18486db097d0af60cd8175057a1e8439486bd1daa1b7a3d0c19b02ea0de476a9024857b005c0cd82bd1ce20c940ad8309204a1a641bc87290dc10af60cd82bc8f3f313c1348d9e8f3b190c950409b813610723cdc0171566404a3cbc6a91d551a7e00b869f05da0bac12990508433086481b82390dc91e562b786ad05be20d2350c6a10d2e1a7497d4793802e2acc17286f706b23ab425c86d30d4d1e463f391d4802b00dc00a4151809605422bfc57f2019068e07081a28f1f1acc9cf44d78d4a135a3c6c6ed25190bee35582fa8e0f1aa438347558dee2d5a3a9c61324a91d2e07793f48e8f154497b47438816455a39ec5411edd112609f8448890f03cc24340a587b60292398c21f23f51c6e2ab93a080ab011c02a41998332445a389c55316751c1e37487428dfb191455046e78d8e441234dd2851bc1161e112858687471ad439840a1802e10041218920803746a44f58514801f10941d1874b0142000c007801a82a303a40a845e5934e0d241aa8994888f1cbc74b82e1219e17941984359802e0d640b58eb103d63cba055c62b076a3a7c0f684bd002e0ed42528f2f081a02ac22346278d66494a02cc04d00a6016423b86270ace105499346659a7232fc0c58d808c4f189c02c8ea312fa013402985a508ee14ec43a895f125e1914332852512ea1c3c1a1836117de2462332c66512de1ac431a84070e26215420885128ccb1b1c2db46279eee0162310c49f0a0612e22e5c053009e1b042818f288b4b17d42fd847880b301644be45938ad6) (q (ReplayFast.packedGroup 6 0x1786520849d0d56178453348c3a59e2e945d388c314e629fc53e8a77270e0d5435489db052a29e2461c349068e2ae45628ad313e612743598a9d0e2e2a9442a92af11852e965d58ba514f92eae1a48ab917532b14569810714c92e9e5cd834914652e961aa834913b6409c5974ba390fe33825cecaaf0c4e2b1a5cdd0c314fd2e660d58e1c970f196c5c34b978c4a3d125cac5fb0c0619ea5b9c645091a2dcc42847cd8f9a44e25c9c6c71fdd2e3e52b854314bd02560798094965f2cbc5354b8b8c8649a2048c091170f199c3084b859a5a34fc2cc8d069707065c95f8f0497031c5c42a8e970e5e2e045c180b912a627425c1ca3f21d627ca5c0d2fd14f92dee322847e96f310041fe867c96ef00041f383db180d010602080170cf52dce54d847896e30134029847696df39bc73f8dcc9057101c4154b6d85a60b540424b6b85ae0b640424b698c8a3b7c23a42718f3209c25b3c33503791bae37586b11fd23dfa061c647018641725b1ca7d142e3aec5324b5d90a21b545adc62325a12d661918084907b3ccc38088431eb23a0441e4b578c2627ba020c04d00812d560ad8f9096a7129c96c42a385460ab43084b4f98f62d3c69b818b19792c9618191c084270ac410941298eea1ddc3b28749219604a2590cb21164a34f25a4cea315b11a7e351869e8a2b036c28a400f81ca003a00dc0e90035207e0a3881e910314d44404b1398d631f210dd0370435000e070800291b3128c46c47078c8e1c1a2bfc0510afd10862a184208d170d243454ae383524d4a4d8c1af1625251e4a38b48927b0fac571412b827e04aa436c14713611f8e11f893c8c57191499d403f87fa00fa1d6c62b075918de35287e2888b18dc22240978d56025a40fc0e1103d209e37b88268c6318c44364b519a96341c0c58c92969f06340c78c70969b06f4938810b00651806300860b08fd09ce1398de69697153c6f54b498c0e17fc23d4b478c1e076c3dd4019a36a0e4400c4911922227d2211c4231cea31742128e5e95d72bac7034b43956a428c5664b4195262a2c29f8a88885305340a08d10884710a4629842318ad10a621384291cb52cfe6bf8d7b084e30da59dc0e901b632da59cc163166b05bc2b34b3381b60384612421ba01a086c173830696630cec1bc437f86760dfa597ca770a4a29f2596c40d03f92c9e0798fe6964b063c0c68c76889b11347328cc296471b6c49349d393a6321a590ccfd1b0a06446444b1f91ea25b2534c17d124d292e0d78fda887b292c534843d1a192c6e9c58d64963320bc1864b17832e46dc23c4b15805a085a56dc71f15b52c4e15b8fda961f036c0708c2a961b285c50885251411297652e8d7c960332e462c808916012c2e6ac8cfd0622352a584c8790406219a109c1d50425103e2079038960f12d42214b058c620a4a006c0dd00192c0e49789750a4a257a0ecd12b05de076415f47218e421842543c2ab1d15249e5178a8681e31a9c36f82ff124d01060788040960334cc674896918b12bfe2e7808495ef12849ab49d393a62bdc63a48ed9bb235340c68d0888fb068c23e440d91da0c221d5c40d07560e72476c8ed061d2bf6184830f0d4609ea0f5c1eb00652be60ad91d69403011c5004af7831a330257ac2e706151a6e0188212850b1a6c7024277850a09da579c6a91fe5251e8a78946895b12842568fc926492bc613c82870c212bbe2fd904095d317d497443f38f5e2ba21eac3f307a92bb6127900a95d7378c1c38d7095d34e240194ae7a38646fc0b8428b8ca20afa13dc28b04f52b962fd9288873b00cc3d7839c95c70f9c1f08e5695c335ac6ee83871c052b7e01b803b006a30b256ec23703ad28060258a0095b70cec3534ad9935226f429289c495af11ec1e9c47708260f4a0fdc91503f615e4353423580a208d40424abf9aa6326c0c58d0e956732ac6ba818b1a452aae07280d919712aa601b91669547024c0d78170949b03a452647bd98b21ef465c409fa306027c0448cae934f322461c8089134d02ce8df80b295431aa49a34a879aa6376c1c18dd2950712f40049231010929d66fc84c51a1d29b65368a7501ca037c6114a75986a03646404a6d81c203a406d8c2694d3062c0c68c9894bb32e40c58d32949b036c65c4a1d943a0c221fdc3f707f5292e63c8ced03223542524c1ef076d2916464890b1d76264a4d3cc3919aa25a467e43fb81f2269a1e8c3fb0722065c2e383d0945f0b1c7d18385070235624d9c1471365096e12d8fbd057d28a61ee8e68943b08f41864a1b898e465a503c1b123b5273602889cc94030114637412b820a04aa4fec3e108651d3e0e6874e93ef3e0c1e789eb873212f24f0c08912d1275e0a38efd0239274e0c7818b1a7527364178033039e0c324ddc18f0316332a4dac18b185d26ce0a5813f19e926c60a0814f1991269e8df92048233012c08c4995856e403209ad1f302690c860d58f4a82a7054c07783209323188c823498d9066420490449898de61bd42b349859aae35441c08d60930309fc677497f9b6208846e949798c22147c93c476d8eda0e9a26bc2ed09ad25c636384f2801b0a6c0064969a0f6027a228cc9b089e37ba226ccc308a21134659495d9856113c62a479f845208b46c8400f87c6003a294c529187e1e7a1d5c3ab0065254e1a7824b0c364e74198494d9eb2) (ReplayFast.packedGroup 6 0x1f84782848498070dc42164c019c62131c68d48e580f62392453c61f114d2fee26184c91a312dee026805316f513d627a86748dd715c437543c58c960f142e69292841b1afc2e7820d235d2fe634b84ba841f083c2e785b097ef15b437048ef82aa42fa038c68f00e223bc7898ece97eb388c71084c51a2d2fce1cb809a97bb13142618d288c5318a45ee4bf18c9616c25f6c6990dc12fa629986e4909b1cd4426907297cb1aac1594be38ba200f454d86e497bb0ed48914bd99c6a34742628e3c888b0eec222468785c61a1c18a4bd78e321bfc30d89ee97ab0b8c50f46e98d561ba25e9c6ab0d5228ea5e7c259261110fe301843e9797191c1689268978f1c645664b9d8e3229e24c2cb9d130903c636f832301e12d8e5b18ad2978b097417581da9787381c5e18d20960f446c3118b0697870c446df46038bf6180c33a4bc186122ee634c86de976f1a5c36f4bb5a3f24c9a4f5d3591d0627aa5cecb9d1bfe0e1c6ec4bb390da26cc6684bb1844608b46d34baf961e03646444bad965a46f40fe4bab872246aa54dc23d03e9175611f8b2c8ba717542e980848cd707449de43f59f0a19ac32f8a9a87a70f4c1fa923e88f717ec301867887a7191423d923f0b920f4a5d4c04b008a32c25d3c48d0c8a473c8a54ba5890e00ac8fb4b9d870a0e0c6e8481f831e207a5cdc6d10d4d2e0657487d496b317f43028678815f02bc6ad47378e6e379a5abce3d070a37e25a0c9bb18c52ce63d79029006526d661b89b5185129266548d21031635c2429d1b710a50fd61fa84769467436c55d89c70a962a9a50ec6132555254e4d289c7138a265c102899a922b34940c58cac920f39ec69c84c71cdd230e6468d030316350a446c197257e3a0a42dc105267d214e0cb8b7a908f0f8473040f981f20cda41bc9210e2d202e30d8b568f2317f415f40159e0e4b5c00a4755831632d20f6c1ed00791cce31a86af8c364e5200ad0d50029178674b872f12a516361a492c28adb0c945ac4307a5220c1a25bc6970db9125644286dc8697125c24a808483d70204860410384a200ca060c4a1097102be6aa83811a9d023637a8f6a802b005404680c1167202bc71b40c18182023400a8103069607ac2b18d7f070a20e46fa41eb967207aa1a5c91106aa28ca0f5c6f71cf239f46bf864508960e141c192cb1c9e37d470683250ce61b3412090bf1cea4c7c84680e907d2122462e8cbd169e1e42081c015011a040c3c085631afe0e147278df502c60b441be4103802a02340f581030acd07ae312869f202a112c0b189051cf239f46bf814f070a0e0c6fa8e0d0ce6082403a8e7516762d3c1f4856d0911040e312869f03664052060c41f011a005406087551c5e357c71b814f0ace158c0c4844b091a4a54714408d802a0234057c163120902360f58015011a2ce471e408d815e17840f5801502062a2c30c8aaf27ca02344f6816302ce05ac56c926d10aa1cbc38c8e9d158228d401e81ef07e502360468a350d56408437f4103a7ca14945448b39101502be00a80af0183040c3c040af802a07ac2c685e1002a07ac06086f706961ccc4f4861b015e43a40818a31156a158c54b86ab03be18ec6ce903b2226245487886af21a212da1a5c9f5069643a45208acd0d563a740ef88490f5a42bc5334733883e1ccc405cd611c62053c4298e2b0ce619b46ec8e3b045e0fb4422850110aa1ffc39787a70e32170a2f0c01515722b142f08a91080e2b4c29f86b3093a058c28b89c50e6a216c93545e1802a2b4c2f08ac48b1b16342b18e3c8bc32ae424e86b30a7e20dc4f985e1154a10244238f2a8df71aa481d40c18dee094c91187810ac635847188e3d083e214c71586730cb62e1c0608aee83d700540f586fb0eaa4f94405808d06a6241c5158a311f8a28d23aac015204e1d520f5c01515722b14569849d117e1acc4468a91080e07ac405d2cb097205ac25f87dd1d62128c3d7807d149107ae0f5880b154907ae80881ea911b2ae456986b3117e2b1424e8015106e1d5605792ca8bc3188c55c86b30c8a102c24689910eaa178450b4837a55e2a94406c4091017211c98947338206158a2f0d07f0c7a1ccc42c81ff1e1e1c5478c8e831e410ec60d98c6683d7094c37b8b970806145a081c6f72446205c25c40af85ca1e4c87484b92162058c0b584a3097e061c892879d076212e4417869d0f5e2234186408d89721a9425284a3030e0c3404681ea802b230c00a80af02062ae453e8ac510162b4a081c015015e230c0818a7314fe29dc5cd86b3093a3a247fb86a9108629e483990e914d5040e4618015015e040c55d8ac7093a299c038903e8207234c41b8a5e815f02bc55c8ba914f902be1a58103015e2cba1a5d3e5015f12e425f81870d4a0ec40578309143a0c94042410391863a5448284b902c21a9434587af061a07bc5a14015869600545398a7f14fa288c53b8b9b0d66127480140159186178455c8a3f158a2b4c359849d0a7e040c5c0880d142e3d6c00a45e1973a2d042f08aba96832e7441bc8d31d2a14fc52d434b91862b241a58a7314fe29f45118a77165e1acc24e86ab21d229e42b787191092245c41b434b86962ae451f8ac515a60b843c7434b973a14941a58e950f022d044c8868b076a2d0a1a5ca4127ca43a4566834b0e3227d44218f5b1d7a4f325cecb9d1469)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1072287cb7f128d11ae1ab836887133f8c948433185ba18dc37b891717aa288a17ec6c10b8e16d426a86dc815b15742aa855f0a76299c56380ad15a614dc31040ad8692127c28180ad148240fc35587c31f1a1eb442790af03ba00f425c8acd0a461e5a056caa7093e0d2420484b92116148c5498619015a1f1c7c68735109e181c28740ad893e422c25d82e312fa1b0454c8331266627d41238a1906c60a5416892e30c8e065c05689350faa13cc097888483c7171457d9127240d048e35a86ab05be0d4c18e838908d63ff438c86ff0bba3c8c492885710ba048c3d687c10fa242bc17e8c131d66089c0e681e30b7a48aa235c6b51092210c42787c11d021f448388811031a3aca1c4c31d06a61aac23583890bba43f43e7410d827604345af4b7d8d821a8a5bbc24d0d6e080c94c494d893a15044a64b758cba18425b9cc4718820e1c61942558c361bfa081c16924be09540814ad7828a041486649ab98160afa301c4010c063e1a210ce531aea0634691403b811200ea1d6c64515ad0b0e16183ad0586108429f854713552d86151867a96bf440c1844b418c4a19aa59ec56f0d5a017a59bc7bb26de00ca594c2e516524062595c54726d92ca61af8b2582f6417a58fcbcb162320d47c28f968aeb40642ba862504a60d7c80c8bed23663b323f3c6c10fce1e22578cbf517f63002353cbcf0d4d0eb621083ac95df03cc7e7400180022bba390c0010e41195e000865695b7000460f4ad5800230624c4c001131119a600086689563000460d48ef800223ba078c00101e12a560008bac944b00045cd43f580020fd24fdc00125f527360008b72937f000457849ad80022e1a046c0010119263e0008b9692f3000488e42a380020a8a048c001012125b60008b24928f00048e6491f80022c7a13bc00104ed23d600090be84f7000413d48eb800225e2181c001060504d6000813484b7000412d48e7800223d20f4c00103d101de00080768543000415042c980020b222a4c0010a9110c6000843091a300049af428180020a0204ac0010129232e00090bc917b00044df48ab800249e2439c00110e5221e0008f6090a70004917483b800237f241ac001248d20a600092228dfb000437e47898002404a3b0c001233d0a9600082a4822300040884709800246f2353c0010ec1138e00084e28d470004884410f8002043a047c001011d1a7e000896c8d2b000441d44df8002137a268c00109a119ae0008ee68c9b000477646118002184231bc0010d4d181e34187048bff080c5a840678692019a2fbce4d1a420fa42808ab1241117a68768be9076d15e6323932c8aef0ebc0fb45758d32383a2b9c3351625123e00086f315b510de469936a87b3187c33c43ad952a15344d6406780ce232a185c9cd19f50bde5a08c6085e70004172911d204900ee1f1803a84fb2ed423b4071869201c213acba70cf9090e48f885280831bd4020403f8a6a00fa10ac3491d29030e16880c2841f189434f41a18c9a083a05ec2750cd5017e35d8834808b123c45540438bd2017a020c531075900fe17486368077109407291e5144a122a009c0ff07fa20a2008c34f04290006008817713f62c4401f82f700821b540098051008a014c5bb80010076010c02780bd167a1cec556805300a2013c35185730aea09f418582f311a2239c475843715aa2f245ed88bd166d01160228231044a2e32022cbc904462e82009cb11008219cc4fd932b05ee010436a8001073e2f3401f8b1113f61f84285850d110e15d42bb9359008a09f417986a306162dac5b689cf16c22cac0d0801307b22aa2020c03f13f61a8c1848b1122e600fc02089fb05e6238a020c03f13f6263c17b850d162245cc34a803f0dbe090c33882f7080227ec2fb87090bfe22140208b6b16da035c4a393c326ee458c59482f3110e273c5b08b2b177e2df41ec8229155100fe4fd8b110d4615cc2bc8b5f061a423c0c38535162227ec12082f702ba1b6434a85ff0c0e1e241fe80ff007e005c99e863f08fe14ec2fb87090a5e15cc7da897512be40b4497478985ee1b6c36c878896bf2c4417b815d1fc12c4617b8b1113f61b649df4b1193f62c445ba4b2980020f6c1f18bfe93f705f400843d9828e05345944045808a27ec1ec4b1197760e145ef4a278aca0dc42b149df8ab20dd24e7c9cf13be289a022c04b008a2c425a2c27f21f12cf65a28b5f02862cf25a2c141029a2d12614cb95264d307e32c93609313262460f4c278c3e3bd2612c61f0c46136c8a5867c8b9b0fa42e64af5a6ea2bd41304bb18f5e12e2577c6f51dc125fe5d8897e8e431bdc19e872095d34af44ec41f995d20a345778f1f03f1308e30f9122983f159c7b4856a9837191430884590cf519a637b8bcf0cd2184257fcaff205d28a61f583e914513066959840b1d062dca60bc6430c8a15a260ac22502310a2614485c90d82127c3f085031f8530460d98340975f2c3c5d78c38981717f46054c0f8c8a48f433d4c0d87be0f9472c4c0983aa4a8a505ca0b1422150c50c4bb38ba63b0a4d9c227045a08846c344438c4611ec221486d90da26ca3f7c4ef00a61fba096c12d09d92bfe00884d0936726cc5d98145198d17361ef83e51cad14262e685b08a0f14242838084924b1ad44928f468b9b173457f4c07980e33340a58d5c980f053c0a38cdc980b) (ReplayFast.packedGroup 6 0x42a46fc84c11bde114c8ea87570fa6029427041858236311466b80e10309025666b811b188a03840d582c50346070c3bb87491bee006c6f983fd037e2ef40c382131a1e46b481e8df909ba326c23e8e91012a107c5a442138236311407084468237006c6f981ab023642ec0bd8cd708763a8c81e8d0f08de490c1098df888df006c6f981ab023605ec85d843b1d4640f46878cd7034637c4228c0e910fd10ee0d58cd7003637cc0d1843b1be203a48c681050b76343a21dc1ab177a046c0bd8df702f203b487381a30e6e1c2c48f843915b1046e00d8df30356326c237844b08a210ec6fc8453023637bc80090f307a91146237844b02f2376c00d8df3034606ac0b7816908a20ff489f80b11f7e1792228ccd71936036c00d8df3035637c422890a9030a343a237ccd71936036c16281a30e7d10ee66b801b1be646b468781051936036c21d401b99ae006c245851508de1cda245c0e10916311228ac1a30aaa01d428a455588de06fc493451590fe343a245c1ab0a2911be00d81ab091611bc28ac0db1936022c2aa448b988a0384237c4f9034606ac5de817d19ae21fc687878b0c42143a10cc5a108de351a00dc1ab043213046fc84c51a1e13e40df910314d2006a10cc4f90346006c16281bf035e122c687817d0431130e03a89268917068c28a41af8ede1d944008606835706ac64d81af1bcd111e0a085c7088d06b626189dc8357122c6a98de70356343c0d98df901b606b226ec0db02fa05e46fb8c45011246ec40f8deb0896114c26e8dee8aeb05548ec45159066335a274c04b043a3dc41ef83db1be6138625a8dea89bb0e4426e91c889ab053c1f6877a8917066c6f3446980e6343c0828cd6888f068c0e1443b83464632218c1771bed0ad686b9202845705cc6224213812605040d18105231a1e1c0708759188a1d940bc883309921cdc6f781af090d06b68f08cd6825311747c1401b9be6068c6fc801b1a1e131456b8cd68037335c08581bf00363d7c0948c9b087606b46229179217605e47ef8fd725b906b60d1801b1bee37cc0948c9b029e038423e841f084e37c45778fd71d222b62094c4bf1be637e40a781a301b614548c687750016279c05d844b08a637bc8178f82803737cc0a781a319ae084c64d80db10fe46340948d0f001637c40d6801b1bf1084e0d881a91bf2079e68784c515ad04a60b1812919ae05e46ed81610346275c17882f91b223b9438692ce825337dc6f9814f0346311407081c30eea1ddc4f387490426079c6fc8129193602248ea92012376112c229841f1bd637bc0cb8eb91e0904a63bc89f90352343c22384c51bde04a420f88b6842737cc0a781a31bee03840e187770e9237c41f4920313ba326c0d881a914e9079e0d98de6834706240df8213157e343c0c68df9248637c423480930aaa011c66b8105267e084c6878cd7020a0ad462281bf157e06346fc92431be211a40c480930aaa379c0d18df702fa08ac6fd922b0ebe1d8c2188801083e10946f581e7175612d46f784471be5079e1158dfb1bb608746228d910a520be410f81e71b4e15ec15b869b21d910c63f6848a845708ac1128d91132a369a0d1c2131a1e335c15a8c45037e2afc0c68df9248637c423481890126155421381a30fd2122a15ac2131a1e06346fc81bf157e379c0c48bbd01da439c8bc8ea922be0adc15a8cd71bde369c26a821f1b2209ec19b841f08622d2a26ac2131a1e06fc0c48abf19ae04140c68df9248637c423480930aaa011c99f446987d20f741f18df31bde37ac23884d51f05084e0c48469042637e40c78c9b1bce10ee0858fe3037e249c19a817d01822a8a109c4691be615d426084e71bde335c01b843b07be012c162821320e910ee07480e101b637c462291531935084e0c4857509c213a40858bbd043a10ec6e9897f04621e7c0e78dfb0c6e168c2f4833b042623ac4b685fb0b122a5413d92e28bd306fc13945cd87ee02522bac1891e95155606b80e9019e11946f8446982ae062478b42c5828e335a10cc92700ea1cda100d1791f0a20d4269409f95561ef4555809e827b058c168816b02de18940e9816704a60d7c09e906f224a1a941078033085a23645b5850d1ebe12ec2ba8c830cba193209ec81306be074c317816f02c61d54312879d0cd61b8422c82d106fa1c742ad8f4b08d21c7c29d8413089648ec16c82631106444424a877f0bd204f425f817b15be29b44d38b01043217fc162855504024b4a162c9a9137a270481689c4840328045a885cd0aaa0b141a98201142d17fe4cf89ff147a17fc50f481382c60b441be81d302de1d5437086250f3a19ac22c871d0cea10042868b6a895f12bc24746e182c61b823aac6250f3a19ac168837d01360e6c24786e185a2071c1be41d38a6a0d7c0b18f5d0162074c856818683a7074c1af81631eba02c429a818716aa1e2c37041d386be2204129881303a61d5439490188eab0d7c7ad45cd8b9a24541f187551a5d2206129835f0162220485947cf86fa1e7415f4797a56a0cf4573459d8d72167232cc659137d03de07b8b448c0f1dd427d805d0385171e47987768b7b3b4c0e78f0b252509162008085048a4ce22cec639040616722dacc93062231da2aacf4b16351076168824f0de620d435e8729243a10b40e386430cf6239c22c828b042e00c40148c090162)) (q (ReplayFast.packedGroup 6 0x4f431292e31b1205ec355835319be357c6eb80e7231a042445640a5932e268405289b70d7605bc4de849d013e267c1a886ed1ee62714355811b21d241f44e0411b938a1aac4de88ad1351029604f899f132e268418e82df02d605bc0b386f710ea2df428182eb02363dcc05289c515b20bec4e0411b8a6a2ce2052c033075e308a04fc875013e0d643cd87930d7a2ca204fc9a106b60b94186816b02ce21d404f81ef00660ebc3be409f85ca4d244e289c10d52265c1aa8ead063605bc37b8d0b17ae266c42192b71d02271c4088f3f120a44344e14095868a0d1c1a4899f132e0d944e2403998ca046c04a8039194a013c04f8ab3066a246204fc11b191200e465280a5013d046e01c81751949044e0c4859a812b00e46528175007232946448095014a027c63240a582f22c3a04fc04f18ee050401b8143193e014c65980511926013c63b806b00da0c9c1788449059e1d7c2638c1519761b6c6624095809e0ca401c8ca50286327c035806900da01bc58e818916422acc573851d064e0de417f86bd0c6d00e601c8c8902e630ac0a18c9f00a2324c0278c7700d631940898c8f012a22540278c7700a2324c6328113191e008c012806d00de2c7417884490ebe1d3404f81f7076e098c20f80a71556038c215801b0cbe0a0204fcc65009e31dc17884490ebe203c0288c930226323c0298cb30af6162c66282250b320f842df4095809e31dc0288c931856044c64780391912014c659802300da32bc1ed838f014a0bc4224809f0ebe098c13587d703ee006c2bd83a5084a025497340a5809e31dc0288c930226323c0528862813f014c6598caf07b6013c63b813f185611243ac875f0ec61f6c3a68801013e046c8f88cba8237014c659838f07b6013c63b813f020a050c64f805119263dd420f91b908960ef48d2811b1989044e13687e4814b32bc0278c77027e04140298cb30af61db408b403980a632cc0288c93004601b40898039191e07d443182630af605fc6158b0f18ca0294657838f034608941108751198a006c21280948347014c6598caf07b6013c6b48c76814b0144649858b198a0894052417f822600e4647806d004607d413f8385003502960298cb3009e31dc2c589fd198900e60278c770282014c6598051192601ac0368039043e05fc65781a318ca1f9405282630ebe0fec0a88cb883470144649804f034631da0bfc0511926013c63b817f034730ac13687e518c905fe63280511926013c63b8053196601ac034806d00de1f9413180b3083e153a089c05319660144649804f18ee01ac034806d00de31940898b0f01ce293400d81a3191e1f9413183fb02fe02ca0d1c0531966013c63b806b003e01b413f898107f605fe20f854f195d044e178804f18ee3194224875f0fae1d345568037028206fc1a18143193e014c65980511926008c0128137182a33140bf8c8f0602068c39d8221003606ac657811300a2324c110801b004601b40fb908f04c630ac338809e8357162c8d5908f2759068e0298cb3163a0f6c1ef8caf19761b3c047417f85e2013c63b8c6508921d7c3c280370282014c6598051192601ac0368137043e07342be81e502a23dc4615857b19720f6c9168cae8287014402785b51205046e26386db1975044e2bd83a6814b0be422440958ce232e200dc01b1aa610c400d8d5300e6343c04a80a51bf2064464d8cd7020a379c3a58dd303320adc6d38311028625fc14c8173188a484408b87590ec61d943a287cb0256082c26084c90a82165c6f785271d06118413740a5823637dc0bf801b1aa601cc68781ab022605d40b98cd7188a04fc08b875f0e9a029464d808901b20ad49008969237637c420f82630a5237ac86f83bf03d61f8c59683af04e9029600d8d530356335c0bf80a51bde01cc68791dd1be606161ef8a1a82ff006c2348d52814b006c6a9811b08d2006c6a9822b1bee006c6a985e71936335c00d8d5300e6343c09f8117056a1d7c6f8874d01fa0fc422e92372401025600d8d5300e6343c04a8df3028a11a466b81851bf2068c2638def023637dc0b985e7188a05fc05241a399ae006c6a980951be601cc56b8d0e830b335c04a8df30036354c03981e682ff006c6a980fd00e6343c26084c71bde0fc422e81291dd2463a04ac0951bee046e00d88e8814b37c415a8c9a812b006c6a9815b0356025486f8df0812b06ac43a801b1aa6056c0398d0f012a374c0528ddb023603d466b82f51116267c6d3830f048a0c2476982331e121a6431f85ae8237376c24085230356311421389a90fb23efc58289c5132e0d5c1a7899f204a2692052c01b02ea354a04ac01b1aa601cc68781ab012a05fc8ee8c4519ae11a464d813f0569025624081ab0036354c04a89a9084e311407a8ed4812b376c0d588750a46006c6a98bbd02e611043ec8faf160a27144cb834f0a520d5c4d286db03d2267c0b3816b1081006e0df811b014a4f9c6fb801b1be6335c04a8df10236311407082c5034612d46f5842508f9029666b80951be2046c62280e1058a068c0be8df7084e11f204ac01b1be6025466b83fd02363114070803503560b140d181bf014a326c026809301e6490c2438df91bde061468781050992456c3b584e9010a057453441858356006c2dd8df2814b025408d8c45003637cc0d581a3030a343c8d6903d0216) (ReplayFast.packedGroup 6 0x7e012806900de25f400f87a500420094748848d00a6013438d8fa11d4e14ec4a7897512be24bc463896a8043007c01084b50ef900e6590809e80431af4707401f86b2013401c806b00d201b4037801f1f421c4c3628941171220c404f80b711820dbc573401f8c9225bc012848100a6013c4a7801f12820eec696802109f2071c22a895f0ab20a5404f402180a6253c324896f003e25041dd804f1a5a01446e380250d6e1bcc0268039090239ac26280210b7219c441f844500362064201840905363a5c32b895f1182093c0b788991206410c48c40218d7a1b7200fc02500a6013438d895f003e3ddc542401f80a6013438d864f129e19244b780510042007c0278d391cde02cc5b784c90d9e39f49a7872508b2198c39081708167014c027890680b317142d94025804a09bc725805919ce014c72383dd009a00e406f80b30fd61222059c04f23ce348a02cc02504de014c02680391c96113c723403b8a4a3b42012c26f004a014c026853b0489009613782ef06ce00947488948804b09bc1ab805906ce0e343248025179618bc4c588c90406242a012c05304de0134226805906ce0e34321806b00d201b40128faf0c4619ec16d81a706e60d1443d402584de01641b3838d0c86229c035806900de01b40598025076e008c0fb826f00b20d9c1c6803b071e3a444c1438f871e3a44452438f9b46014c026844d00d601a403693b305b6069c0ef8373068a21947aa887a8077013401c8053089e257401d8e58871b09bc748899286cf0bbc02c826f00d601a4036806f06ce0e344a583a710f90e361b382ef04de190c4538941071a0e3c43b86a9275e2f2c433928f10bd0e3e0358069074d0e3632188a700a201341c7836f179626ac434891d11120b1c1a286a906aa09540df838c871f0d5c0298783009a00e40358069071e21841d3c1c906890e3e05b8b0886cf014c3c182ef04de0d9c32181c70ab20dc41b988a7071e23ec48988b924b225121c7c357071e29ec47b820311650e3e1a4896b0ade184c38c838f109623f43c688ae871f0b8c1a4861315e50d9e177805904de252c1b3864717960db445388a9121e24a43d8898686cf09bc1ab80530f0623321abc04d0072014c0288dc7089e37221a2c04d00a635e401c804f14ba062c2278d2c85df09bc02c8359009a014c993841504fa3ddc2e882ef1272259c4c385cb0d523f144ad42ef804a01bc7bb804d00a609bc13e85d1076e0d6437c9327082a19142d285b916e2156c9a78b0305de0d144378871118e21da177c06b034e09bc026804f00da1994177817d095e0cec4918edb03ba160c4b542cfa3263df4398405984de014c0268059048b113412240598e220d5c029878304de01ac034804d00da01bc02c827d264e174420184151d22172c167836710aa1cbc4ba8b031e4a403c4b043679efe1c5c3598954859f24dc4958a89059e3dfa1acce9112e90166388838f0a5e06cc02c43578b960d5a137c26f06b21ca41b343a580d601a48eb438f8b96158a1b3c0530f0614ec4be896f0d620d9c04f8163042a24621b3c97d0a76062402c85230a3241144af42ef8042007c6d4413d86c204f429b86f10042008c1778afe86b31cac4ba43578a6a3ddc02c81650ac50d167bb886a852b0494481426f8e5209141378409052a14f44be8f2b059f2154162c41122290a562e5894e84df257c297816500b104f631785370046009403783670b3e04f415790b0848b01340298477128108fe2b48f3d0acd08e631d86ae8213440c7f1810906f106e60dc82a0821f154c7e486c50dea140c34a88ff090a043c1c483d10a5e3fea115c6fd16b9031683484011e7a08e4363864b0b6e127c98a8157010a08ac23b80c5018e1b9a115c49f262a055c83486c70c9616dc2008f3d0472124c042421f8c563a0c29a8990842718dc0f482e726cd082e2b081c683d320bc31b41e7890605e457241e58c8620ea0e6c62505a24c440e7828e838735bc0b98c50835714d495741a387aa351c36e417f9f26149442641438f8a216484f413d8c5a48641db411b81ea0722084c6c5021d02969bd86fe813f3e3c04ac09f10ea025408d8109138202944cf829512a5046e04a89c7138a027c4d2811b13821d4c4d0411b938a046c4d486190c8e02544e3809f134a21d42e8877d075e04f44e185b113420844469881d15b104f631a86b10ae2027c4d2868f0d5e1ba44cb90e3133d046e04a89c710ea14d408489c11d3e3b0c1da85d7268208fc2dc89af1386223c4db8ff10a0a0d2c93b8bb2821302544e2809f134a1aa44e386771341025643a80951106270204ac9a10de6271404f89a50dde15ec30981091352046c29784a115ee002425e89af032e46dc2028095207e1f14216878306ea270c41a8d830496265a08dc10913522714052899f1342027c4d28349137a027c4d293931096210c3fd8ebd1d82266c54c899706c61ca49314109814a267c4d089c50a6a042409e811b0c4226da09ec09f0692269208dc56f013e269437786bb05c61aa44de849d0d223e34760899b25764a044cb4109938a1aa4309809f134a2684171864310ea20ec1238103132e0d3c39c40a59342271404f89a5014a1aac1a682e31fe5029643a86190c36184c4d48997138214d4055409f813e267c052862f138a05bc43a81d315b226a4129835f137a))) (q (q (ReplayFast.packedGroup 6 0x6a47f243d9831227721eace191a2a064465043d1855248ea150c2a11b410f363c48378853f408c786829e868f092c1a39030854f0a9c2d843bd81624c7478183aa876b1234322862309ea21421d5c2d1049e4b921d3c9fb207a1e2a1d0c547013d0c5e2e883d8821f1ca4087428b897243bc25f410f8d7a487404f810f1f4229cc3288fcd021e155c53b813d021e3e8432886bd1f9a0e8418b850d0a1609ec0dc867d0dbe4ed423291d905150c5e24e86ed0782227c53d831b0d6e29440928a2305be0c5c3d9879514f10e860878fa10d7a19441d386dd113e176419283a0874f043c7d086bd0ca20e96286850b074309ec0dc867d0dbe0bf624982968373072424980c70e0e3be44d541a38666020414d410f821e068c53d86510d7a1c9490e8fcd0de6107c2b282fd093e368428181b912e2065c3f041a38ca23f3435e8725243a1bcc2cb81a30aca127c6d08503037213cc78287e08347068c3288f6514e5068e35e921d0982165c35e86f313f6068c53783bb1a5a027c0928a50873b059404f410fa74629bc0b2809f021e29cc35e84a10a5e1bcc4fd8a51001204944fb87290f061b0c696438f893a14fc37540a984a23272037c02b004e02a4037438d8a8a15a44c2437388ae18421b3c0f3123d0d96216862506ea44bc2ed85c908390d86605832f27690d663218b4086af1aac30c8726818b0f34062421387d20fb4731413582ae04d2006c00d042507a600681e883a700340e94103801a040a1a5c00d166d0d1600687e6802700340094333801a2fda197c00d07fd0c560068bb085df003428442cf801a141a14ec00d0ba50a6e0068494852f00342b64015801a005214ac00d069509ee0068b6c84df00345b54245801a2d1a11fc00d1631086e006839c841f00341f941f5801a0eaa0f9c00d041d02ae00680aa83bf00343d040a1801a02820e4c00d110907160068418838700340e2413d801a220a089c00d10e503660068630817700344174041801a0102059c00d23410216006829680e3003440e406f801a206a036c00d102d00fe006803e80d700343ef4069801a1f2202cc00d0f7d014e00687ba80a300343d74033801a00ca027c00d010901361aa858313dd0096394835b05ca1bcc01286c50d45009617292a90c4610b41b886bd038e00743c4840f0436147437986bd038e1ca438a8565102a3edc4e64023831a31fa00fc63d053a0e0418a400d803e1c44012806b004600342918051009a013c029848d00b224640b7816305ca0d6c86f85690a8a01a47ae90b10cda3b0a034cb571b090166012800d00a2148c026804f00a60164034806d0ce201bc16d807111a22462038c523004a008c036842b248a0abc186835b123101be00680510a460134027805300d601a41b180b1030e07240b1891880b300340288523009a013c3118052809f01c4012404d91c6014448c8f7300a20034029804d123202c4012802304a60d7c7ae90b30ce20ed4275404d801a01440298f77003e1c44012806b00460134027806d03ea01640b7816321be15a42a2862900de22944c1887b03be230a037c6ab06a62f5c4218e81013e408c4a0405980a22462029c5951605014600f805100de02cc47190791f1a217479f896f0e22014c01180bb00b229145c9868b0c4e254205dc24f05a2191c72040b380de003429183a080df3e3c0374051801a148c012805100de01c69cc866725e501be00f800d00a601344ba82150a76226411c86af128218cc7eb847f08162c0a028c051001a007c10a868b0a76148c1b2806f16063a844b5405186c600342918365003e1c44028806f16063d6c522406f804a01a40378fc91fae1262028c00d074a0d8c2918365004a01ac034806d00de061c058913f1606118c22c86f50a3a435457e827b15061b6c76e400d80a2058c0b2801f001a257c0388918801b01440b2801f01660034028802500d201bc2ae8499027a18b2028c0bb001a14ec00f871100d601a4028806d00de03645738871047e21e47bf88551e9a104443d851306c2101c316886a81b314ec00f851902de21a410a860910f502ee0358069031207240c4800d003e1c44026804f017614640b78379256902ee0c4800d00d601a4036806f15ce02ec03680690312013c035804d00de1e5c37b801f0e2200942b48459135a199205dc1890a76007c3888051047e257c4b786b1208a4e044ba84070a7224ba006c04d009e003405d8b4f02fa07cc027801f00a6036427780b3929e02cc4af40d9803e03642a3895e81b3013c0268b21004a19cc36c89848177044c006c06b00d200340df81770176066c0e440bb80a6013402781c319c6393c68f8e43194e022406c8105027e132422990ab017507ce012806900de14c428d8b7b0931003604f8163123205940068537003e01c44b288d311f90036006801f12be3e3442e87c70e6a014498d924f129e250479e8f3f12dd003600f802500a2013402781f300e2091413782951b9634dc65e8d7f028200343398df4852b007c2a18941121a41e497988e284df4e6483c88e2848b007c35a82e3207e0ccc1a185f12702150c4a0890d0e1d01c605985cb00e107ce00f805120f2406c46e889306ca0d8c4b283490d16234c1978db712c60b3c0f98d9a81671acc412407180e2255a00fc97d0e52007a02cc05300a20162010c1650b25) (ReplayFast.packedGroup 6 0x4092119c563144e10b2114c2e50dee18dc51289790d7a4ed4608856a84330b9437b83fd02c60c24186815d002608f4027801709261b4c36d86d90c6e4ed42bf8efb0f3a0afc1be8fcd273613445134213848208ea08ac047006e0452106c1c90cf907e681a8336807f09bc934400182da1af434a86430c4600fc00041d58bea1e420e8ce4f0322329a0e6d12503f106de6fa8e37070238320d8c159112905ce0b9819c835f177c31b41a58d7e3b4a0cec25325c5063663089bb18be063417b419b8c460fe4200843e800305a40b7934d0001066630b86fa82af0b8c35a88ce82a31acc24e8ff710861c0c2ee85e31b5d04de01e831703a20a04925412b8d12413a094c36b139e0012093cc0d1cba0f6c73540d381a6191434f403b8c32101c01d4117a5760ef207ac647039903b61a4909e81d31bdc17940d1892e0342072c6b50d0d024632d809080df0d8c03740dd8df24b3a06dc2330b7903661ef821281af03640e940c5818a43fa068c0f5160d033637b88ca816710342e88bc08143142c286804e8117057c0b0803280c70ecc14e92e680bb1aec18c40578ab61bcc39482a1051100661548e8a801f1a4c34e84f0800b001468e8ce1027e04140078e350032015c6b2808b1c7a2f648d8818d035d015e0078e35000a347402b8bd9098e389c02e8ca5034a47d4031405d801e38d40028d1d00ae131c7138bd90982006402e805b19c204fc06f80dd1c5a376c92486710b2e1e1c2e08e3e80c700645f08c4f01ca038c71683f51bb5006600c8057801e38d40028d1d19c2041409f8be1232e045c4c683e907ca0fb41ef83ff0eb206247168e1f1c7e389c21a876523de04ac0ea8db9062238747008367065e2c6a00cc00f1c6a001468e8ce1020a04fc02384c117b2131c71381170ebe00648d3918901a238b200cc0051a3a3384082813f022e1d8c400800f1c6a018c280400f99c2001468e80191c5a003c02b8d650336387202bc18908a1003e0078e3d000a347402b8d65031a027a02bd1dd001e0014960809e801f006471680051a3a3384082813f001e015c0cc8173194a313c15a840480af003c00c8e2d000a34746708105027e00dc6b2805703122c6c91d8fdb003611c408b8e270ebe054411082271b7240346cf4057803238b46b280e90165003e00780ed01b6006471681b10142033406380571c39028600780db0142035a076c0db000a2c6c70e81b3013d036e05091eb194a067467080051a3a2d548bf801b01ea0b2c4f08c4e81af3594059c00517463472050c0191c5a03a40598d64801f006471680051a3a3384082813f008e036c05980a1001e1d02050c0b30032001468e8ce1020a04fc02380a10e8102ce00c8e2d01ae037c8bf81a519490286285850302b638b41ee80a107d60f8c7138e3f1c3e08647c18e8312761b6c2e788bb0b520afc05987d9162d036e00c8e2d19c2001468e80471aca03a442d887f07ba0f8c58d85031c4e462c70f400f87c6003a066c0051a3a359470e8b1b0412006c8d182b71b7208840c68e3d22be389c920844b01d2338409f80371ca9006606680190982001468e8ce123a62632066c019098233840028d1d131a35940028d1d163606349218e3c8033006406680fd15f103360028d1d19c23594066801300361b6c71f831f07ce036a066cce12486001458d8d1d0ece0ff4700892701da0c4407f8e3f1b72033411a40ed8ce2249a066ce011aca022c67080051a3a011c11880cd024e036e70f83e101d9006600c817b189e38f40028d1d19c204140bb8d65031a22c2066ce0119c2001468e804707ce08c409340199c7a001468e80191c4e13240944019819a0ff40ad80fd009e00644fb89eb08be083417781a111ad033667080051a3a35940c6887f01b60332094ce3d19c2001468e898d03124b045778fd71d4e2412076c1291c4d015e54382b700ae006a045c0e901b638b46528465011503460948e1e819b3294230808a800b2e6403980051c7a027c9668e1d0412130a045cbe101ce038406d8ddb189e32940458ff5085e10e41524057844236e2007c4b51c3d001603980052336055c71380051aca0344700814d235a38d4066813708e206dc8c58ba52176387c7168c4f01da015c007413782ae389c8d68e35019a3594068813701d9055e8d6815684470e1c00d41579c6a0f7c6b2804b000a03448cd80ed99c238d46b280371c020e1c6ed814f1042380411182291b72367c0e78eff1c39001607684d909ce389c6b280d11c02338471a83df1aca053c260800481db136471a84e71c4e0f7c6b284c101a20f647f240d181d2038406d8e2d189e454c65240cd87d20ffc8698e2c8117022c0768279019a0344124818908ca389c71e8157033e338468e84c91319055e0ab84d301da022c13c80d10492389c06681890036359407384651c7a119c98081ad1c6a24cc51741ad87be06b213cc4d30c4a134c1278be10ec244bc07692f882af134c5f08279050e1d841688ff4824f3594700814d006e1cec556872d0eca055c68e8105089234746b28e01029a249c18e8e1d024e082458d4409a40e452a202c1771c710ffe1ef83e51c4e0e4470f40a187d60fa471f80a11c690fee0188576863f08bc073843283ab0e448f78435232216a40ea85f90c21001601b84fb232e1fe43fe8005155a3dc418f811c87e7)) (q (ReplayFast.packedGroup 6 0x2ff2130c253021e4b8c0bd81eb8c4200520e9c2d91485043e0b982d1215a2d545f6901881bb00241a18729085a037415e803881bb071c29d813d015200241a98a35076a2f4c0e98a2b1f8a015c51840a982de00261a4834301ba02a42c6889d021e07ac37a84a10a5e12f400490e5095a059429d816d0c4a20d4502906310b21fec53c852f094212f41cf800921aa184c35485850b0207742dc8621061e0c342b5898902ba1b64173826114e107ae1a48a7703d614d406e858d113a0b6c185853b12110c2e260810f069214d45358f351e4a20447bf88b514f50b6e2c6834903d614d408780dd113a430c16d41eb821e03742c6889d01520d241a18621218607ac16d92af1eb6158c92d8e4e85b729ac792881114a6106452741eb8692043c31090c30b1a0f7c53992af0d6612744068a6e821f02a41a48a7e81530d541a489db03d60d240548a6b021e0ae2058c4a3094a0c2c02840a98c4a190c0f586f301ba0d0c0588535015212e49d68b5521c249720f5c42d0366071a054c0b10152214c02841a788ae2fca07fc1670de603fc24c80830d4e1af432186730e4a0dc47b681eb034e3cec16d933d026610740e9845902de15a424c85650d7a0fc4794442b83e202820a8c53f02a110960028d150e3a346a195c3490c7a0cac44888430d021c021a6c2d10c8e2f2c36487d4817302e442a834d213e3e0474d418b9a8234040c58c8a8657093431e832a88231af482b41f58b8a104205dc2e905ce02ec1c881f481e70d7c63380070399036651480f301b239ca20ec35b00710db61b686f700ed106620c86b30e2e1304861854d0739106617b88550e5e21643fd8a6b0c2a13043548fc7274a1c64291834314ee128486a86f5097a14341328a51073e065c47a86370b0a16043c1816503ba16e453d89a5061e049413f8add17091046320861f25ce16448068cf7261d1036297920e880b1b8c13f86dc8803035c1568f5c87ff0b7c94543fd87fa34d45ee8d3687fb0ff473c84c91ccd0ff65ee902a807f190c01f436786ce0bfa1fdc16f07c5008e0c88022841b096480541c9841a07247f086e487f34a6c82942fd80da3bea016c49105f900a6014802d061509f613e89db06aa0bda13ec34904f907867c781e087ef3e3c5b143e59f1e273a1f1cf8f259d0f7e7c78b2e87bb3e3c58643db9f1e4f921decf8f117d0ed67c792ca87633e3c6e143839f1e2e421b5cf8f15910d9e7c78daa86bb3e3c51043419f1e2b2a19bcf8f141d0c967c78ac486473e3c4b9431f9f1e2992188cf8f147d0c267c78ace85ff3e3c56942f79f1e29f2179cf8f15710bbe7c78a9085db3e3c55242c79f1e285a15acf8f15790a967c788a2853b3e3c1b5429b9f1e28e214acf8f13a90a4e7c789f28517239429984988513038c54f4287912a47640ed428185da00ca13fc6d921a90986137827b04c103ce1f583ed108d005e0798017053509f67c792c4845b08b41138d9482533e3c094426d9f1e2b4c7c7854d1571099e13e826d1882099c61d426d84da09ac6c6427d9b3237541348c4a84f31c5c42a872f20e642244f140458c46191402240f78da603da022c851008a0ed20cac56f0d761ab433f40af815e35540ca83871ba909d65ba829284cb1a643698308842729042a68a3083f7084c0fd4249a4723a6440842418ae218d42f9423d8c8e2d82109d11321e22eda0eac0a10971068e25d819d8bbe12fa033c52500cd066e0878374832b0c6c1a18383015d049e1c98032823b48ec0ce41158c8e19e43ea8c2703a9037e59d8d7b01be321207bc2ff0c6d00ee1a4803a817b05e41a04057838e157c02b40b58caa19843084095827e045201cc219007219f459182e50dee2df41728219007219f404a86d10611025617282190072058c0b780bd0cf6188c934867d0b924d742dc835d0dee18dc0d1849b0516148c2ef817b25523f34080853b016a025400280f7023a0654288812710122954547930d141106561aa8ac4824f101c0ca812515d2006a08ec355157103de49889e313da101c0ca40bd843200e46058efb02c61e72026cb13013d00e617280392552190c18482130432013416d82970c4a44f2026c0390c860b949548309017a3bec7e6848f2736009410c88a721de1af4186900d0e2a01d4104837101ee0774163835d05e21bdc03e82d9030e148c24f84af04663edc36e844b0b7229b40028127023a01344dc89a3133a26644e4889b04ca167208ec86d14ba12243f5875d13f2047448d8cea817b0cf4216403985ca0c3410c80391df6181445380bc80730b94186830904321bdc19e820900ea08f40cd803909be30448178519221e305c414847904fa090420991ab17f1090637b82e509be3ca201cc2e500720c220cdc2e506120574186821902d609040c3827f01ee33bc0cd827a84830b9418486f70da606ba11ec33d05ca0c2411e803982c601d41048038847b304459a423b8dee3e14079888701a508d6394889e84330864114c3252049086610c83232049086617286f716fa086411480ff0ce6013c14d83f717f108a611481c7052a086417286f7204a058c86f801502f6067475885df144a25e425d93b507f60fdc77d8275184a1e74913422985ca1bdc11a804f07ee12443be82330a3a18dc35e856b24e630441d882db04ba08a446f4235892603fc119851d0452) (ReplayFast.packedGroup 6 0x1cd47bd40959e7e215c3e087ad00121ad435582df20e20ffc1c7898c8113429483940878a46234a03bc31b09f2227a03ac535015501ce2a68193242e1dc42f582c480973f4c0b84049962631a417a818c804f4bd481b86de80330124013804b00aa006403b8653056e2faa00cc0270096012432980270096012400c8055056e01cc575404983520152013c04b00aa01d4013819f2109009e0248055011201246a4804b00ea3a2c06a8da5004e012402a8fe3010d01d6024805500ea02260da8dbe80e701cc96d4075809236fc02480550556369403a8d4901120e1c1b68dac8113012403a8d49055636940248b9f00aa0e1c0848dac810f0e1c6d6407582a60152039c027203d012e7eb805515c601cc025820900ea018619a89848097018402a81a91fae042c571804b08e642a4043817d06b623843c58089233a25ea044c323013e048c48040878126042c0d4912506963d2a025c055035201cc024804b1b8a0fcc1e8858e80c301540d480730092012c2308b271b8a0aa415b83f315d5011e24e8194806b05bc482400b91de0f9447c8e1b19b634546258dd5008e028c709400781520a4a002c0fd01dd000e00580af000601841c280e717a2312c0028035008e02241318007039a1b6470b814f0d9a1b5c13f8e1b022208bc1f68289010e05c40c484d48113002c0308385000a02bc04486d91c2d02260578003001601841c28047189600d400280e7029e1b5c70d822f07da022413390970af6444a044c03507da053c04440478092011c6d985751a290226149889700be062476240619baa000c05783b501e60f8a001c0af0006006c36b800300c237545c08b5920a609f2030c0030016375400d80af0db2377c13f806118820384004842d005a022426080951bc60f642b4409587060bfa044c5630f02378a030c003003602bc36b86d91bca0fb46ef4003801602bc1c28005000634540a58141008e0e140028c4b17a2039c17880610602022466d822f059608842248e1b1b661d7c2d3874d0c6e029c336841f1d6e0e548d540619896099c6cc822700c1000e0058385000a312c0578145012a099c0998cdb01ce0bc40a3800300c104ce0aa830d05d21b5c0998e1b02c20f841f3823f1c260e447084095815e002c1c28005028a0c0404a814b0111051611781448297052c33686d91c360fb470b414b9c2a0fac0a2c6d71c3502261c28088812b2f4402580491c2636cc27181cf225216b4477408981ce0bc466d814715510186178893f19b5002e0578b6500c230cc6a78d5b006a09ac07180091aea1b3436b86d91ae635b4117800b054a09e40448cf311de130483a814b199d022607180948017353c6ad8d75015e1b5c6b9822f0db235b413f8c3301c609ac01a806116ca001c0ef8cf3008e05141448769010e002c044876b18fe0b2404a81cd02e2281c0c482071ae1025603082f1012a333a0efc28d015e1b345b28549052a1c2447784a903bd0a560578155000e0c9a13cc26b00120f9414a91251536350417c8cce81f7002414940ef81f603bc60741d18c1e4bfa0bfc0090009043e246810e824f074468f40a98152278a06ec71913dd01c6427885d1d35017e012809f00be27d40048071093e1b04281878921aa276c5f789ec80e327d44e8812313b1017e01289f50012027c4f4926d10aa1cbc38c89ef0a9a1acc02f89e304f2186405486ff0d561df401e89d1075e07bc038405f93d23b0c29593410b7227b44f885d7100a2792012c05701ba027c00489e902fe278c09389db004a274435589d9167a017c4f78571268227c2093c0dd001225344218719027a27ba087c6f3038e1ca42168623081e08f206ec9ed01ba05bc15c8009021e129c2a986c508223f2c4ec89db13c60b8c30c840d038a27443558ff2821f043c4f18001038d043e087872912b1043e04f89d91262186435e89e90012276c171852f27461a547a589e50a96109414e82e7055e01c41d78af313dd03760b289ec815314944f640699456149451a400981ba002408782e500d202a46338401203102a61a183550012037408782e501521bdc0939265057a00e45be82e50dee3ab44bc86d902e7068c2598014824f276417283f904ba097c1a2939112220cf412f825d068a0b9437b81631e96159c5e18e5305fa25e2034c009021e0b9406e80a90dee0d0c093926524e609640b382bd007205cc312883505a24014034417381ba0d544ec89f501520d5435a89e313da14941d09044824f002408782e501ba02a41aa834307f2406412e825f27220d1438a891113ea20dc4f180a906aa3c944f6410f8012058c1da810f01ba00241a1825303a6049c8bf8ed502e60b66168866f04eb4a4480c41278c4a00240b38253021e037405486f70686049c36c86d504ea0b442bc838d047603d408942758012037480c8009021e049c36c834304a6074c06e8b31015e0b5c0504127801218940b38253021e037437b834305b20054592901902d605ec1758bfd024e09d216cc0090152037408782d905b60d0c82f817b0c4101a6089806912f20e3216dc16704a61bdc80c816b05d6424c1c484d700660e5c05a42d984a6189437b89890ad209860f98b7c821f0d0c1da800901ba043c16c825303a6028413042d985ae4524493426182d6094c0b386f704c20b5c168901905d6250c0198adb0726)))) (q (q (q (ReplayFast.packedGroup 6 0x40e380570ac9029e18f813d14c2071c2ad853b003a000405340bb8b921e0c22e867c814f00243548a5514b63f6452f404594be2b0c022829b01c2160c51b404585be0c747c58a10803b071c2b0855b0e521bcc00e882d10a2102c08780450cb2029a054c0a900ee082c7d0842d06520dd40878ea70a761af4749831f027a298435480bb0566295205dc329069e0d944ec40a984163e84216832906ea043c753853b151200ec17940998372176413d4077893a082c04f8ea70a760b8c83387b30fe241ac03b873c8047008c52440178b921c54888867d0c4a4cd2000c6bd027a071c00080170c86071c04c851f0ab20354312816902da19342ab8aed0de6098c297816f0176154c46a809f0e520304287926926021b6c49a8773044602a206ac017013214bc0e3816f0ab2027c2ab855301aa061c3ee90bb00f204e41fd938d0e3a04a206ac01702de0a7205dc0bb053a20e205dc277137e061a05ac29d0fb902660e385590aa614bc39480c123ba2d54025d0e102ea01aa00dc09f030e42ec589401791aa12840e286f30c6e02ec0cb809905ce0bc432180170c2218940258adb016a4e3c5c4832121aa1b6c187817502f2176c3c18217003626cc06a82231b62344c6248d9719b21d3c6b440d5961635144ec404b8e52012a04cc553220212d4907404b82da12843218b890e4614642ac86f30c6e0ba4173878900660ea41ba82bd17720a5c07882d5033e061a00bc6f3094218dc05d82e905ce190c2fe809900660ea400b87291d26489a00bc4a1013217f43c480170e52190c39189df1711005e25086f30c6e0b9c17481c50f124a9441a809f00964e3c86a91ad0db60c3c0ba81790daa176c216850d047a0a8c00b87730446351405440bb817602640f240d39d0611d431591b6817f065c9b840b38d4a1a5c24f8fb68127199c11d408f9f0a2e52045c53b120a4c145194023804631b40c78cf2806b027c4828567149100b61af872904a6022c01692e302f607ac016808b02de00d439486d90a06159c4c2402d84a6074c0b386f70cde0b5c016808f1e960e245be408f859e40f2016c2d704a6074c05082d10c4a1bdc45e808b02de05ac394809f011e1b3404986a505d60dfc0f9814b029e00b2049c08b0e521bdc4bc85df03d5023e168866f0e5209d2045c25303a61ca43128d891daa45fc16c403586be1ca437b808b011e42ec1308034811f417c08e408b8e52022c085862504a61bdc0b7854503e6044c06a9018811714ec39488ff0069021631286f701a608ec5e5406b8cfa17242ed935d0db62e546058b7922fe0214068817713d6074c99380b30baa01ac0e3856502de04a2035c56b146612b41e18007036d00e62b58fdb012626c45e5901700d600e419d81fd011e076c10d406b81263f540b8405b9fa21b645759017130901660a484291aad00b60c4856b14662922009ca7f14ce4a3c4fa400b80d6027c0b1800b00d6027c1058645214e0ddc0098671005a4c44141857f03ce20d2016c00b00d6027c1058013065e19c48538645091a03e40168377053a0a0c368815f030e07640d74013801601ac04f820b06ee0a648538491225e004c016805b00b205641b091d9262d016e25b8dcf053a0f94248848d089603e460384bb0782090c1d78e83081215ec5f18af101b6072c045805b1ac6389471d8b330359016e1f684fd0ffe1fdc3d389e70b86016c11280bf1921022e6da8e210b0e38ca009c4930922057400987a3276a4c5a035c02d0312002c1df8b210312002c753837906fa09641418645091a0fd422d820123a2263c889806b0d82405c01a818907860502035c18900163a9c246828304020efc80b8b310c6e177c0c3400f866a0862005c6d900161bdc30686f3001e0de485383770c020fc43399317046e13941e582110115013e5e2805080171b3436c866d0e52123432d86730cce013c0058377214e18440e8841308ae08dc06d85af03ae10240ce86368017013c248802d0cce196c39486cd0db21b5c307800b06f20ddc1588ebf09562fc447c400b801600b402786670cb61ca436686d904fe0b2442988ab037a1184277814c809f1b34027833f01e9013e36c86cd0cb6199c027802d0e5209fc3b08611082e104c0a5863700d605640b9809f120a177c00a9017149105ce5b3817280d7104c20b814b050e0142027d09309de01ac1b9400b892612440ac87a3077e19cc15d804f043a1b5c5f8802d0362123439486cd0db209fc0d488ff11f2073c0e6818303020a3400541cf837e0c6c1ed83dd12420f8c3e641cd9b7a0ff47218e510b322ada0d4c163077d05369a686370bbe005414e8251062905260a6814919a5067e9a1867d260203e20c2c1dd007a2b32082c105030906562e290488207040c41d41938dea2c4441a834d038906468f68e831d5d05561be82ad054d054e7ed930a829f1fbc27983c90ad102762468b5b013a49ea0a5c2eb0501051e52a8a5f0a4a0c7a0a2c2dd05f64a5c27f4109864a0c7c17981090621050602f82928267301409d4111a05a28ea084cb3d068103f60048be481eb01b431b40f38312376468488ed03223252077c6450c05039e0048c2081c301a418840b186c602c206ac25701e902be00484f681570d6c11440638102018a00cc019175102a65d789a6801b192c00640a78c462b52051c52520da) (ReplayFast.packedGroup 6 0x177c19a80148037002c002801b0466071c0d18f830f06027c7a58023008a08347e88fdb00f63d9c10b80390971006e00580050466071c0d18f8305861a846728e4d1a420414722400b800a005c00d81a3004e005c002800b0036159c01a86f7211612e40238049083a0d6c074404782d6011a024c6450c1e04dc05f4047807241340b3869900a6209c9b8403984ba0bac8264035804e005c002800b003624142b3809f0d4a01b494f85df017a01dc59f81c11e9633942fb8e48804f005c002800b0036159c013837d018e0b541e94027802e0014005801b0ace009c756837d006a434402384bb1d062da41558476806b19142e485d10bb243c41d680d301920adc02784ba804f005c002800b0036159c01386d7008e1bdc1be82591052001401c8034808f0df40aa8715056e0f4a01cc6cd002e018c29988d903460d6c1e681f90966061a01ac645075a0aac18b8b6901a602cc25d40278c8a001420e88a7078214cc06981a28037071c394842d027a256411a841d0782444c81b804a8017001400b86f70922124c00581c70d7a1ca4216813d12b208d422c83330dba0f0488990370cae2f1412f83390295002e04f80050ace006c01386730ce21b94881800b0045009e00d89050ace009c01a800b00c100d632286f706fa27ec09c813b04b20afc35f807f1629009e7a58034803724142b38005012608ec33186e52206002c7294005802e006c002842d02c61434285903d0ace241401c8035008e009c0498e52808f09ec07840278dee08ac26980770c8a0c5c023842302fa000a002c16300361bdc00287290d961b5436c81350ace08ac013815b007343847c891dd07a5009e4828567013e005c37b833b066a18dc2ef802716262d3c756814c804f01dc049820909a62da44468422800b006c00b86f7000a107401c80490ace117435e813d12b21e0c01381fb00972f140b58051091d012600d8039038e241424880050a1a40f402a800b1b7500e600d86450072071c077850d06fa026402540478c8a065c3c180d28073006c00b8567003a00e40bd84d302d633bc05d89eb185100e62b38005095e0cd40c340058036056c87080050ace3e448ee80bb185219f48f68399091d001600d800522fd006e0b1801b0466011c0e386f702ce0cf40248a872422292c7e78aef056e023c33e935d00f61c543678d470071012619e8335038e40f4285850d013e012420e8b1300aa10f41be8647057e47641c08c6880ab09ec1be404b84f619f2024cf9121c201aa023c23302c640f4286801b013e011c0118f910095011e0b1903d0466006c04f9211084101167e78034803708cc37b8163026a1b6436a809f002e1434756801b008a3e448bf90e123ba11ec068817502ee0f540a68126808b1ca43c0805b0069006e36c850b0a1a1ca43c082330dee058c09a86d50d96005c00d8343008a0164023850b0dee04d402a86d90daa1ca404f806d094612c42ef83cf030e016c0488c6913a6063406f8049046224f455440458a1a1b5436587291f2245fc08d90e108f6034403b80450962177c21140458dee011a00dc6f7008a006c023cb310c6d006e25885df0036046c8708443084601da00dc3350035011604f827b19e23a2c2b9403f86d62b1c5668a67157627d40238a40805b29041888a3101ea28d200bc02d038e1bdc3948163002e0a847a54017810a00b40e3864301ae0d64129835f03a61bdc394814f01fe189489e803f015619d42dc813d12b210b400b937900ee058c35e81670136289c12281dd008a18dc20181c70a76126c28b8809100e3e243e08111013e029c83b80fd066e200c15a4111813e071c29d813d0222042204dc55b1ec6026c1cd8822810b00b40e381f300ae08ca016c16304a60d7c0e9809f02b21a640f98569010a00b45988fcf17da1dfc7f28022810b094c1af81d302ce291c8bf802d013e094c1af81d3010a055c1be802282b3056480c4173882a15445a94171a1d63ec483b415fa11601da0aed33101c905460b18a04818328644788a0280ef0bbc03b80c1152504761b1811c80ef295403b8c0314d6015c544813d00022a2c5508a8c80ef00040e380570aca027c5448729085a04f45458a8d00ee2cf45358a2b057a107207fc45901fd053e3128b8b26022ac497c40c185de053c0a8805f0c36027c00480c10dee29540918a2b02de0b94545854700e244845be87b90d0a3ab4544831b20d50566016815785a20d7c37b88350906094c0e98b1f010a15fc3e741518182053c1af82ef005a05fa0a7c1630183295453582ef018223c451540c194aa29ac17780c1069e1784124815710aa053a060c2ef11a60bbc00487110a46188454486b505de4d9487a86830d521fd40608007113a2a32060c621018212840b284f9013e022c266414f8a460bbc3108a8924da14fc1ce8a8a81db01c442a8f8d01d90476127862505a20a3c0f8900500de074c36082cf023a085c98e931906f206ec0da87ee823b0f1c38a85c9052e04720a6c0e106a2001a0a5c0510c6d05260f7920682533a049308f491409047637181a5060d044e13281e8805300c4014410185aa0402087cabb05e6296c0ab8a728217187c1db40f181e2027a07cc3b105fd03d6004815081c71e0c2e486bf0772132c2024065806e038c032828881e348ec01140d5906a11b47cb40a7814e)) (q (ReplayFast.packedGroup 6 0x14bc31040038002005c00d8009013e0dec0018fdb0c4205f428c817725dd000e000809f02de4bac751855102e60dec977817b2476000a00fc01702ca005c0b78001003e18e400d8017004a29fc0008009013e2aec5bb8a66804b000420a86450dea1ac4057852f0942022c0b68169042a29e430f8611004a288c2eb835700ed009629790d5113a083c0a486db15e9007e000801b0012005c00e809f146615ac00f802502de0dec70c815306c627941028a6e804b000404f856b0036005c0b7837b02a629bc54b86271459007e000801d013e15ac5198597002e2aec55380b70776007c0b7837a803f39141eb8ca8803b059400b401b802e006c0b782f680370ca400083f6802f000400d8017000a007417f82c7004a0c2418f820305c618f41268f3f21f6216442b8f0f0f82007a012c00105fe37041c1871503fe0e8c18f401d8002007450c802b004a299c0fa9259159900960008a1900120092015c001143200246e0802595a2000412680ad11fe299c08f82030d720c6200ec01d004a18d40158f4e804b000400e8a11093e140c0178a0b004a3d5a017c6af139606ac50183dd11a500ae6e08a14803b002412682910c7a43ec00a401b8002005c00d8a7f05ee002424f850314a204a4421908b00ee0f7c839401b82c6001200bc005003a006c01580fb0012005c17b402b800a002c00e81630047430c5398a7705ee211401180f4803b0014005801d000200ac01a8291065600c430c86130a4600bc03b92af0f0202e48748a3a806b2834508892d01ea21141ee885521d21cbc38c8a12806318f4148824d0c2643ec017889d14c100be30c807721d2202a015c2f3077a0b1c359907f049a215474b8f15063d007600482f3077a0b1c18f83a303fe0072013c7150611006e00581510c7a009c00d8325155e29dc30d86b31ff2236c355802e804f098c0b1827c803b1c5410183088037002c0a8863d003600740b182f6803b03d40b18a728037002c0b190c314e60bdc1ef86b321d2066453c400b80022b1c55d849d05fe0024005801714fe299c35d82e300360f6c540800105fe1aac3548a41113a2b3200dc00115760bfc8748aa11599002e0008ac7001614ec52c8001158e006403b840707b60bfc4fa8abb093a002488390888033191489d821f0e861c542e4928316b5002e00082ff13ea2b1c55d849d02c629fc00590e9159a15bc354928114cd002e0008ac71576127417f800900ee0f6c00c40058002006c4828567003a005c002800b004e25ec17f8ac712ee2aec4fa8009005629043558fd900ee43a401f402b8012027c1ad80ab043204347158d1b1c623e4407980eb07d204841658820804f000400d801d001606fc00b8905013e009c0158aaf13da0024936807110aa1f44397838b1d3a00be18d8ead146900ae000801b004e007400581bf120a027c015800900e21f441c5831b1d5a28c40918a5a8057006c013801d002e027c01583b5028203d4936852510aa01dc39790e917a60952015c001004e00740058567120a0d6c00482bd1c31009e00e800b064a0bcc0df809f00e60c7a00ec01d004e0c9417982f7020e0c7a013c001003a241404f8027155e29dc93686270012215451a872f0bc21c640a0889d1581009e10a8a7324da03d4004802390aa0f7c39790e9173900760008905013e0bfc5638abb14fe002401d894d00ee210c8748bc68037027c281801b00460c7c528801d14bd008e000849f0d821e240138a67063e005452f8a1f00ee051c2a380a30d5604aa00dc49f0d82027c00d80230dee005c3c48b7d02820ed419882eb004e01dc015902f0a4600bc2a38b2b06220d0418e85ab06d100be00082ff14820514566402b807a174454d9354804f14d431040238002027c360849f0036008c53f82f70a8e2044012cf2502bd008e000809f0d82127c00d802305fe03e4825908b097201dc2918ec68047027c360849f0036007624f908b00ee1864033401b80022b1c1928123146a1e2425c808714ed000602b8000803341cc7898f7a802b1864309861b00ee298403a89d8801f17144628f832419000621681c70366071c29d813d0e52000404f8565014e007403b800f002a0d940cd827d01522abc1928ac113da1aec0928a1d0d5215bc1258a992502017497687c50f86126c0ff85230ff61fcc25c84bd0e2a13e41cf8ac3099e16642c0401580020af4005400f827a003c00a800f038e00042b2801d00ee029c04f853b027a04245e98a1d0a4a00243828fd9109229cc55a8a310f5a005c18e82df08d6009200ac0a7013e00045578a35158229dc83b836f002e1edc508827113d9003e05381c70002159404f8729065202a41b28aaf13da05c451a400b800a002c119801b002a12e40bd800b046600140e382c3003600541be80231f061e0c845802b04b21bdc013816b1906006400789ad0cae0a2c3724019838e0df4443861f013e0cd419d886d211600643ce8101009a00bc01884db076e03640408083006a19a420e81c8806b26d40c68115087a0f0c76d822d00c900be443861f066a0cec00b90b1076900ae09980cd005e3e7c040810b110d009e005802700fa3f3a013c01b002e00140058233038e0b0c00a879d150e1bdc01185cd062e422c1db802b0062033c03d807903ee0cec19a8edb1309008e00d800b0466001425d8015838e) (ReplayFast.packedGroup 5 0x7e0d98ebe801f174401e861f05623b4c06d8f391dee1afc34e862103aa124c0074017802e069c06d40178c1e182c12d93171905001e0b28003000e4c740ff80170066058c01583e30016007c01180e1028e0c740724007807600cc0b1802b07c6001c87481650016007c0168023005e2f4c33b89d8800f00ec0b28006807700cc0b1852f003a002a003c03302c600ac1f1800b003e00b40178006806718840b2849f0a061b0400181630a4614d403b803300620b441278f97083604b445b8b830fc100ce00085350056140c0b182ff14fe299c52086ab015a4a3c24288ff183a27d40cb8391026205840f6803280570004001816302ca00ac281849f023a1884845827d0a4601dc01882ff14fe299c01cc08913e900c601882f7064a0a4c1a3882b05da3704184403184fa41cc4218e81006200e453b8a51107a10dc6e08a6e8073234c399823914ae00d66e08a628063276c46989d88057059400181630016007400f802b04fa00b4011802f000e2764874875313dd00be000800302c6002c0118733005e14ec3c080cb227607840d087830e2a0f141e58211038605845a6402f8c36050c3998239049609243cc8a57028e298c31185c9013900b600682f7063e0924149402b8c4a0b44127836301864c740378eeb0162075200fc001003a000c00f86b30042003417b831f1c9e1c5c5f382e30ac6215406a8e9726fe0a4a00ec5230a6a007c03b86b3003a17ac010800d064a1c5c24e8fec804303d453b88d314bd007e00082f30012043a00ec8a1064a224453b401b862201a4016401780ea045a009c0010a5e4ae4010400d80020bcc29d83bd1fae0d9a001c01702ca007400f801b002e000c006816f14f500360008ad10c7a002412690fb14c5000e000801d0036002400b802b02de29fc1268003001a2b34354861324ae299a006c0010c8206540208a4100ee1aac17086190149000e35f800d0006078a006c001002e006c00e816f00562b3435480128007000400b816f0dea14bc25081c502da000c290800d0ad500ae04f863d005600bc02f829f006205bc537874714e500c6936854d0d66215c96387f30d06038a017c00902de00bc53c81951446048c528402f8d52184c38c8ff910861acc7408a7320461d1c537402b8c8200243ad82050c32017c0818076803b000400f801b002e286450a802b140a00bc4ff801d013e00d401889ca806b000450c86af0bc23d3c42a874724da2832018c19514261d4c501402f80020302015c16f002d007e00b801f005605bc502402b8002007c00d8a19015e284c35886350e66025c4e5889d13fd007e00b8165002e05bc001801e804b))) (q (q (ReplayFast.packedGroup 4 0x4417f8a7f0016299c004811d00710046003800f00ee05940b180010a46000c00e811d0061001e000800f0bbe148c03b816502c606241f18017000e004453b82f70046294430c86ab0d6a025479a904f14f629bc29d80c48023001c0b18165002e245c1f1800f0a4601dc0c4801b064a0c7c00886ad003e0d04149803d0c3a43ac12591270f8a0904013401180220ffc3d48ebd0659007e001824f05a20c7435a8683153a057417640118d6a00444c6853f093a010c34688551d95004618e87b4800f00040018163000e059400b891707c6003c2ef852300ee0bfc53f800b14ce140c05686190d56418485086c1063a13b447f80110f66091c60e811f036a04bc4fa83ef062609bc0ff93188037186405c86ab0c4e23c45c780e7006a296a00bc00114820c445118a1f00d2234a007c0010006003c12782d102ca058c310800b002e0f8c011801b122e007c31388f114b5007e179878f0649005e312836300de00a414781d308560c52007c16502c609f400786210016008c01680770d1e005c3a981470042296a00bc0011686028c560400f8006058c01e877d0ba20ecc00782d305aa070c05087dd097202d418290d0801f000c0038647062e059430f803d0efa174400b800f0e2a0ebc0b1827d0c42002c0c8802d0046000400f87810429) (ReplayFast.packedGroup 3 0x3dc13940118002022c37a809f0d9609fc1818b7315d60a14213856b15c211940c58269192d003e000850b0a1a09ec178864704ca336c0898d151c32375401b8391027e11242b582cb059a384c3af83a502321b5470d400d800e0094002400b80020c7416f8369030a42ba003c0070a6a18840b1800f07c6001c87481650016008c006868f17a617bc33b801514b6287c35986e8801b0c9418f831106ba0d04179800d0d6a15bc356849d0d1a17b4296400f800e43a429a800302ca058c95d862104fa002c0118011005a003c0764011800214ec00c8780801f1cbc2f080dc800f0004001816502c601dc0078523000e)) (q (ReplayFast.packedGroup 2 0xeac1bc82c1011a42ea009c0010022003c0068007013e048c1098013042a288a009c00702de0012008c001001e0034003809f05fe09b4179831f062241dc3e088571021003e0008007000a000c0b78379001a1bd429784a121aa0e9c045819302da143428584bd04fa050413d800f02f205d400980770022) (q (ReplayFast.packedGroup 1 0xc5338a5b143e189c0b78a50800700040088009001e00340038005013e000c323801314822aec35590770f661eac00590af00be07740b782d1049e) (ReplayFast.packedGroup 0 0x1000e0014006800f0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28489 : (runProg 6 (evenMask 217) (s28489,get4 s28489 0) p28489).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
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
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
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
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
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
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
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
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h31 h32 h48 h64 h74 h77 h78 h91 h96 h106 h112 h120 h124
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s28489 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3732,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z922,Z5207,Z922,Z922⟩,⟨(R u68 Z1864 68),Z6634,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2743 117),(R Z7696 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z172 68),Z4122,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1115,Z5575,Z1115,Z1115⟩,⟨Z2030,Z6940,Z2030,Z2030⟩,(R u57 Z2914 57)⟩,⟨⟨Z384,(R (R (R Z4343 u48 48) u91 91) u112 112),Z384,Z384⟩,⟨Z1316,Z6042,Z1316,Z1316⟩,⟨(R (R (R Z2268 u42 42) u48 48) u60 60),(R Z7206 u31 31),(R (R (R Z2268 u42 42) u48 48) u60 60),(R (R (R Z2268 u42 42) u48 48) u60 60)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u78 Z693 78),Z4686,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 Z1617 32),Z6370,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2581,(R Z7485 u64 64),Z2581,Z2581⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3794,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),(R Z5325 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1931,(R Z6712 u64 64),Z1931,Z1931⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7749,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R Z250 u14 14),Z4182,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1156,Z5731,Z1156,Z1156⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6992 u31 31),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u121 Z2942 121)⟩,⟨⟨Z500,Z4404,Z500,Z500⟩,⟨(R Z1418 u60 60),(R Z6110 u74 74),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2342,(R Z7262 u31 31),Z2342,Z2342⟩,Z3257⟩,⟨⟨Z737,(R (R (R Z4959 u48 48) u91 91) u112 112),Z737,Z737⟩,⟨Z1724,Z6442,Z1724,Z1724⟩,⟨Z2645,(R (R Z7538 u31 31) u64 64),Z2645,Z2645⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3868,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z5402 u48 48) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1972,(R Z6820 u31 31),Z1972,Z1972⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R Z7775 u31 31) u64 64),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z310,(R (R Z4228 u48 48) u112 112),Z310,Z310⟩,⟨Z1179,(R (R Z5817 u48 48) u112 112),Z1179,Z1179⟩,⟨Z2189,Z7034,Z2189,Z2189⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u4 Z551 4),(R (R Z4528 u48 48) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1495,Z6182,Z1495,Z1495⟩,⟨Z2414,(R Z7402 u31 31),Z2414,Z2414⟩,Z3355⟩,⟨⟨(R u32 Z764 32),(R (R Z5036 u48 48) u112 112),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1789,(R Z6498 u31 31),Z1789,Z1789⟩,⟨(R (R Z2691 u56 56) u60 60),(R (R Z7604 u31 31) u64 64),(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4056,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1070,(R (R (R Z5488 u48 48) u91 91) u112 112),Z1070,Z1070⟩,⟨Z2010,(R Z6886 u74 74),Z2010,Z2010⟩,⟨(R u120 Z2896 120),Z7818,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4287 u48 48) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1242 57),Z5962,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2228,(R (R Z7136 u64 64) u74 74),Z2228,Z2228⟩,(R u124 (R Z3101 u122 122) 124)⟩,⟨⟨(R u78 (R u77 Z627 77) 78),Z4626,(R u78 (R u77 Z627 77) 78),(R u78 (R u77 Z627 77) 78)⟩,⟨(R u78 Z1536 78),Z6310,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2447,Z7450,Z2447,Z2447⟩,Z3418⟩,⟨⟨Z885,Z5114,Z885,Z885⟩,⟨(R u4 Z1828 4),(R Z6568 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2723 53),(R Z7656 u31 31),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3738,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z941,(R (R Z5251 u48 48) u112 112),Z941,Z941⟩,⟨(R u53 Z1885 53),(R Z6650 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2748 117),(R (R Z7704 u31 31) u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4136,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1119,(R (R Z5673 u48 48) u112 112),Z1119,Z1119⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z6945 u64 64),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u1 Z396 1),(R Z4362 u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1337 u74 74) u122 122),Z6058,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R u124 Z2278 124),Z7228,(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R Z3206 u122 122)⟩,⟨⟨Z705,Z4702,Z705,Z705⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z6400 u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2599,(R Z7492 u31 31),Z2599,Z2599⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3801,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z984 4),Z5339,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1942,Z6728,Z1942,Z1942⟩,⟨(R u117 Z2785 117),Z7755,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z262 78),Z4188,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1161,Z5738,Z1161,Z1161⟩,⟨(R u121 Z2123 121),(R Z7006 u31 31),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2951 57)⟩,⟨⟨Z515,Z4420,Z515,Z515⟩,⟨Z1447,(R Z6126 u74 74),Z1447,Z1447⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z7274,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨(R u77 Z742 77),(R (R Z4995 u48 48) u112 112),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R u106 Z1740 106),Z6454,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2649,(R Z7579 u31 31),Z2649,Z2649⟩,Z3563⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3876,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1027 53),Z5411,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1976,(R Z6838 u64 64),Z1976,Z1976⟩,⟨(R u117 Z2843 117),(R Z7784 u31 31),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z323,Z4248,Z323,Z323⟩,⟨(R u32 Z1184 32),Z5837,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2207,(R Z7048 u74 74),Z2207,Z2207⟩,(R u124 Z3083 124)⟩,⟨⟨(R u4 Z560 4),Z4548,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1504 32),Z6202,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2418,Z7420,Z2418,Z2418⟩,Z3373⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z5049,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1802,Z6526,Z1802,Z1802⟩,⟨(R u124 (R u120 Z2697 120) 124),(R Z7622 u64 64),(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4068,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1088,(R Z5508 u91 91),Z1088,Z1088⟩,⟨Z2014,Z6906,Z2014,Z2014⟩,⟨(R u120 Z2900 120),Z7825,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u4 Z352 4),Z4294,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1271 121),Z5982,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2234,(R (R Z7162 u64 64) u74 74),Z2234,Z2234⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u78 (R u77 Z632 77) 78),(R (R Z4650 u48 48) u112 112),(R u78 (R u77 Z632 77) 78),(R u78 (R u77 Z632 77) 78)⟩,⟨(R u78 Z1546 78),Z6322,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2451 u112 112),(R Z7454 u31 31),(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3425⟩,⟨⟨Z890,(R (R Z5158 u48 48) u112 112),Z890,Z890⟩,⟨(R u4 Z1836 4),(R Z6590 u31 31),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2727 53),Z7661,(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z956,(R (R Z5285 u48 48) u112 112),Z956,Z956⟩,⟨(R u117 Z1907 117),Z6666,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2752 117),(R Z7733 u31 31),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4154,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1125,(R (R Z5691 u48 48) u112 112),Z1125,Z1125⟩,⟨(R u120 Z2062 120),Z6961,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z4374,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1349,Z6074,Z1349,Z1349⟩,⟨(R Z2318 u13 13),Z7245,(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3211⟩,⟨⟨Z723,Z4730,Z723,Z723⟩,⟨(R u65 Z1689 65),Z6412,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2608 u122 122),(R Z7511 u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),(R (R Z5383 u48 48) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1957,(R Z6763 u64 64),Z1957,Z1957⟩,⟨(R u117 Z2789 117),Z7760,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z274 78),Z4198,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1166,Z5794,Z1166,Z1166⟩,⟨(R u106 Z2164 106),Z7019,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u57 Z3010 57)⟩,⟨⟨Z532,Z4490,Z532,Z532⟩,⟨(R Z1472 u13 13),(R Z6142 u74 74),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u78 Z2383 78),Z7280,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3333⟩,⟨⟨(R u77 Z746 77),Z5010,(R u77 Z746 77),(R u77 Z746 77)⟩,⟨(R u106 Z1749 106),Z6474,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2661,(R Z7587 u64 64),Z2661,Z2661⟩,Z3570⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3880,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z5424 u48 48) u91 91) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1986,(R Z6852 u31 31),Z1986,Z1986⟩,⟨(R u117 Z2847 117),(R Z7792 u31 31),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z330,(R Z4256 u91 91),Z330,Z330⟩,⟨(R u120 Z1212 120),(R (R Z5846 u48 48) u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2216,(R Z7077 u74 74),Z2216,Z2216⟩,(R u124 Z3087 124)⟩,⟨⟨(R u4 Z566 4),Z4600,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1511 32),Z6222,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2438,Z7431,Z2438,Z2438⟩,Z3380⟩,⟨⟨(R u65 Z843 65),(R (R Z5081 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,(R Z6536 u31 31),Z1814,Z1814⟩,⟨(R u124 (R u120 Z2703 120) 124),Z7640,(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩,Z3619⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4092,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1098,Z5540,Z1098,Z1098⟩,⟨Z2021,Z6913,Z2021,Z2021⟩,⟨(R u120 Z2904 120),(R Z7831 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u68 Z366 68),Z4310,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1288,Z6006,Z1288,Z1288⟩,⟨Z2238,Z7192,Z2238,Z2238⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u77 Z651 77),(R (R Z4666 u48 48) u112 112),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨Z1595,Z6338,Z1595,Z1595⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7458 u31 31),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3462⟩,⟨⟨Z901,(R (R Z5173 u48 48) u112 112),Z901,Z901⟩,⟨(R u68 Z1851 68),Z6602,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2735 53),(R Z7677 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3786,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z968 u91 91),(R (R Z5297 u48 48) u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1914 117),(R Z6700 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2761 53),(R Z7738 u31 31),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R (R Z4164 u48 48) u112 112),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1129,Z5723,Z1129,Z1129⟩,⟨(R Z2078 u112 112),Z6979,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z464 u42 42),(R (R Z4396 u48 48) u112 112),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1367 u31 31),Z6094,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u77 Z2325 77),Z7252,(R u77 Z2325 77),(R u77 Z2325 77)⟩,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨(R u77 Z733 77),Z4919,(R u77 Z733 77),(R u77 Z733 77)⟩,⟨(R u65 Z1700 65),Z6422,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,(R Z7522 u31 31),Z2623,Z2623⟩,Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3841,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1006 68),Z5395,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1966,(R Z6792 u64 64),Z1966,Z1966⟩,⟨(R u53 Z2819 53),(R Z7765 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z302,Z4212,Z302,Z302⟩,⟨Z1174,(R (R Z5800 u48 48) u112 112),Z1174,Z1174⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u122 122),(R Z7026 u64 64),(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R u106 (R Z2185 u74 74) 106) u122 122)⟩,(R u57 Z3014 57)⟩,⟨⟨(R Z544 u91 91),Z4512,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1484,(R (R Z6166 u64 64) u74 74),Z1484,Z1484⟩,⟨(R u78 Z2394 78),(R Z7289 u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3341⟩,⟨⟨Z750,Z5027,Z750,Z750⟩,⟨Z1765,(R Z6489 u64 64),Z1765,Z1765⟩,⟨Z2666,(R Z7596 u64 64),Z2666,Z2666⟩,Z3579⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3884,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1064 117),(R Z5462 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2005,(R Z6873 u64 64),Z2005,Z2005⟩,⟨(R u120 Z2892 120),(R Z7802 u64 64),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u4 Z335 4),Z4272,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u120 Z1224 120),Z5868,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2222,(R (R Z7127 u64 64) u74 74),Z2222,Z2222⟩,(R u124 Z3097 124)⟩,⟨⟨(R u68 Z589 68),Z4618,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1531,Z6294,Z1531,Z1531⟩,⟨Z2443,(R Z7443 u64 64),Z2443,Z2443⟩,Z3412⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5095 u48 48) u91 91) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,Z6546,Z1818,Z1818⟩,⟨(R u124 (R u120 Z2709 120) 124),Z7649,(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4104,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1105,(R (R Z5566 u48 48) u112 112),Z1105,Z1105⟩,⟨Z2026,Z6934,Z2026,Z2026⟩,⟨(R u120 Z2908 120),Z7843,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4322 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1305,(R Z6026 u64 64),Z1305,Z1305⟩,⟨Z2242,Z7199,Z2242,Z2242⟩,Z3158⟩,⟨⟨(R u78 (R u77 Z686 77) 78),(R (R Z4670 u48 48) u112 112),(R u78 (R u77 Z686 77) 78),(R u78 (R u77 Z686 77) 78)⟩,⟨(R (R Z1602 u91 91) u96 96),Z6350,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7473 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3471⟩,⟨⟨Z914,Z5185,Z914,Z914⟩,⟨(R u68 Z1859 68),Z6622,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2739 117),(R Z7686 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3733,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z935,(R (R (R Z5215 u48 48) u91 91) u112 112),Z935,Z935⟩,⟨Z1871,Z6638,Z1871,Z1871⟩,⟨(R u117 Z2744 117),(R Z7699 u31 31),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z173 68),Z4126,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1116,Z5576,Z1116,Z1116⟩,⟨Z2031,Z6942,Z2031,Z2031⟩,(R u57 Z2917 57)⟩,⟨⟨Z387,(R (R (R Z4344 u48 48) u91 91) u112 112),Z387,Z387⟩,⟨Z1319,Z6046,Z1319,Z1319⟩,⟨(R u124 (R u106 Z2271 106) 124),Z7212,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u78 Z694 78),Z4688,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u32 Z1618 32),Z6378,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2582,Z7486,Z2582,Z2582⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3795,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z978 4),(R (R Z5333 u48 48) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1935,Z6716,Z1935,Z1935⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7751,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z251,Z4183,Z251,Z251⟩,⟨Z1157,(R (R Z5732 u48 48) u112 112),Z1157,Z1157⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6998,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u121 Z2943 121)⟩,⟨⟨Z505,Z4414,Z505,Z505⟩,⟨(R u124 Z1435 124),(R Z6114 u74 74),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2348,(R (R Z7264 u31 31) u64 64),Z2348,Z2348⟩,Z3258⟩,⟨⟨Z739,(R Z4964 u91 91),Z739,Z739⟩,⟨(R Z1734 u42 42),(R Z6446 u64 64),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2646,(R Z7556 u64 64),Z2646,Z2646⟩,Z3543⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨(R u68 Z1015 68),Z5406,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1973,Z6826,Z1973,Z1973⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7778 u31 31),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z315,Z4230,Z315,Z315⟩,⟨Z1180,(R (R Z5818 u48 48) u112 112),Z1180,Z1180⟩,⟨Z2194,(R Z7035 u64 64),Z2194,Z2194⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z554 4),Z4530,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1500,Z6186,Z1500,Z1500⟩,⟨Z2415,Z7408,Z2415,Z2415⟩,Z3357⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R Z5037 u48 48) u112 112),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1790,Z6502,Z1790,Z1790⟩,⟨(R (R Z2692 u56 56) u60 60),(R Z7611 u64 64),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,Z3593⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4058,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1076,(R (R (R Z5489 u48 48) u91 91) u112 112),Z1076,Z1076⟩,⟨Z2011,(R Z6898 u74 74),Z2011,Z2011⟩,⟨(R u120 Z2897 120),Z7821,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4288 u48 48) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1248 57),Z5970,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2230,(R (R Z7141 u31 31) u74 74),Z2230,Z2230⟩,(R u124 (R Z3102 u122 122) 124)⟩,⟨⟨(R u78 (R u77 Z628 77) 78),Z4628,(R u78 (R u77 Z628 77) 78),(R u78 (R u77 Z628 77) 78)⟩,⟨(R u78 Z1543 78),(R Z6314 u31 31),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2448 u112 112),Z7451,(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3420⟩,⟨⟨Z887,(R (R Z5131 u48 48) u112 112),Z887,Z887⟩,⟨(R u4 Z1831 4),(R Z6570 u31 31),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2724 53),(R Z7657 u31 31),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z942,(R (R Z5261 u48 48) u112 112),Z942,Z942⟩,⟨(R u117 Z1900 117),(R Z6652 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2749 117),Z7715,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4142,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1121,(R (R Z5680 u48 48) u112 112),Z1121,Z1121⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z6950 u31 31),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z4364 u91 91),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R (R Z1338 u74 74) u122 122),Z6062,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R u124 (R u106 Z2282 106) 124),(R Z7229 u31 31),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,(R Z3207 u122 122)⟩,⟨⟨Z710,Z4704,Z710,Z710⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z6402,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2602,(R Z7500 u64 64),Z2602,Z2602⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3803,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z986 4),(R (R Z5356 u48 48) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1951,(R Z6730 u64 64),Z1951,Z1951⟩,⟨(R u117 Z2786 117),Z7756,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z264,Z4190,Z264,Z264⟩,⟨Z1163,Z5745,Z1163,Z1163⟩,⟨(R u121 Z2125 121),(R (R Z7008 u31 31) u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2953 57)⟩,⟨⟨Z517,Z4484,Z517,Z517⟩,⟨(R Z1469 u31 31),(R Z6130 u74 74),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u106 Z2379 106),Z7275,(R u106 Z2379 106),(R u106 Z2379 106)⟩,(R u124 (R u120 Z3301 120) 124)⟩,⟨⟨(R u77 Z743 77),Z5003,(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R u106 Z1743 106),Z6462,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2658,Z7580,Z2658,Z2658⟩,Z3564⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3877,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1032 53),Z5417,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1977,(R Z6839 u31 31),Z1977,Z1977⟩,⟨(R u117 Z2844 117),(R (R Z7786 u31 31) u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z327,Z4250,Z327,Z327⟩,⟨(R u32 Z1193 32),(R (R Z5841 u48 48) u112 112),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2210,(R Z7050 u74 74),Z2210,Z2210⟩,(R u124 Z3084 124)⟩,⟨⟨(R u4 Z561 4),Z4552,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1505,Z6206,Z1505,Z1505⟩,⟨Z2419,(R Z7422 u64 64),Z2419,Z2419⟩,Z3375⟩,⟨⟨Z811,(R (R Z5066 u48 48) u112 112),Z811,Z811⟩,⟨Z1803,(R Z6530 u64 64),Z1803,Z1803⟩,⟨(R u120 Z2698 120),Z7627,(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4076,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1090,(R (R Z5525 u48 48) u112 112),Z1090,Z1090⟩,⟨Z2016,Z6907,Z2016,Z2016⟩,⟨(R u120 Z2901 120),(R Z7826 u64 64),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u4 Z353 4),Z4296,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1279 121),Z5986,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,(R (R Z7166 u64 64) u74 74),Z2235,Z2235⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u78 (R u77 Z633 77) 78),(R (R Z4652 u48 48) u112 112),(R u78 (R u77 Z633 77) 78),(R u78 (R u77 Z633 77) 78)⟩,⟨(R Z1548 u96 96),Z6326,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2452 u112 112),(R Z7455 u31 31),(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3427⟩,⟨⟨Z895,Z5163,Z895,Z895⟩,⟨(R u4 Z1837 4),(R Z6592 u31 31),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2728 53),(R Z7666 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z964 u91 91),(R (R Z5292 u48 48) u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1909 117),(R Z6672 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2758 53),(R Z7734 u31 31),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z4160,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1126,(R (R Z5692 u48 48) u112 112),Z1126,Z1126⟩,⟨(R u120 Z2066 120),(R Z6970 u64 64),(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4380,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R Z1362 u31 31),Z6078,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R Z2319 u13 13),(R Z7247 u64 64),(R Z2319 u13 13),(R Z2319 u13 13)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z728 u13 13) u31 31),Z4732,(R (R Z728 u13 13) u31 31),(R (R Z728 u13 13) u31 31)⟩,⟨(R u65 Z1692 65),(R Z6414 u31 31),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2610 u122 122),Z7515,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3833,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z999 68),Z5388,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1961,(R Z6784 u31 31),Z1961,Z1961⟩,⟨Z2806,Z7761,Z2806,Z2806⟩⟩,⟨⟨Z277,Z4200,Z277,Z277⟩,⟨Z1167,Z5795,Z1167,Z1167⟩,⟨(R u106 Z2167 106),(R Z7021 u64 64),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u57 Z3011 57)⟩,⟨⟨(R Z540 u91 91),Z4491,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R Z1473 u13 13) u31 31),(R Z6146 u74 74),(R (R Z1473 u13 13) u31 31),(R (R Z1473 u13 13) u31 31)⟩,⟨(R u106 Z2391 106),(R Z7282 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3335⟩,⟨⟨(R u77 Z747 77),Z5011,(R u77 Z747 77),(R u77 Z747 77)⟩,⟨(R u106 Z1752 106),Z6478,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2662,(R Z7588 u31 31),Z2662,Z2662⟩,Z3574⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3881,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1058 117),(R Z5425 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1995,Z6860,Z1995,Z1995⟩,⟨(R u117 Z2848 117),(R (R Z7795 u31 31) u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z332,Z4258,Z332,Z332⟩,⟨(R u120 Z1215 120),(R (R Z5852 u48 48) u112 112),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2217,(R Z7079 u74 74),Z2217,Z2217⟩,(R u124 Z3088 124)⟩,⟨⟨(R u68 Z577 68),Z4602,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1513 32),Z6224,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2439,(R Z7433 u64 64),Z2439,Z2439⟩,Z3382⟩,⟨⟨(R u65 Z845 65),Z5082,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1815,Z6538,Z1815,Z1815⟩,⟨(R u120 Z2704 120),(R Z7642 u64 64),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4094 u48 48) u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1100,(R (R Z5552 u48 48) u112 112),Z1100,Z1100⟩,⟨Z2022,Z6914,Z2022,Z2022⟩,⟨(R u120 Z2905 120),Z7835,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u68 Z367 68),Z4312,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1299,Z6010,Z1299,Z1299⟩,⟨Z2239,(R Z7193 u31 31),Z2239,Z2239⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u78 (R u77 Z680 77) 78),(R (R Z4667 u48 48) u112 112),(R u78 (R u77 Z680 77) 78),(R u78 (R u77 Z680 77) 78)⟩,⟨Z1599,Z6342,Z1599,Z1599⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7459 u31 31),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3467⟩,⟨⟨Z908,(R (R Z5176 u48 48) u112 112),Z908,Z908⟩,⟨(R u68 Z1853 68),Z6606,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2736 53),(R Z7681 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3787,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z969 u91 91),Z5302,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1917 117),Z6702,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2762 53),(R Z7739 u31 31),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z4166,(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1135,Z5724,Z1135,Z1135⟩,⟨Z2083,(R Z6981 u64 64),Z2083,Z2083⟩,(R u121 Z2939 121)⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4398,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1394,(R Z6098 u64 64),Z1394,Z1394⟩,⟨(R u77 Z2330 77),Z7254,(R u77 Z2330 77),(R u77 Z2330 77)⟩,(R Z3237 u31 31)⟩,⟨⟨(R u77 Z734 77),(R (R Z4930 u48 48) u112 112),(R u77 Z734 77),(R u77 Z734 77)⟩,⟨(R u65 Z1703 65),Z6426,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,Z7527,Z2634,Z2634⟩,Z3534⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3854,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5397 u48 48) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1968,(R Z6797 u31 31),Z1968,Z1968⟩,⟨(R u53 Z2820 53),Z7766,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z303,Z4218,Z303,Z303⟩,⟨Z1176,(R (R Z5801 u48 48) u112 112),Z1176,Z1176⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),(R Z7030 u64 64),(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,(R u57 Z3015 57)⟩,⟨⟨(R Z545 u91 91),Z4520,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u77 Z1485 77),(R (R Z6168 u64 64) u74 74),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2401,Z7290,Z2401,Z2401⟩,Z3351⟩,⟨⟨Z751,Z5028,Z751,Z751⟩,⟨Z1782,(R Z6490 u64 64),Z1782,Z1782⟩,⟨Z2669,(R Z7597 u31 31),Z2669,Z2669⟩,Z3581⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3885,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1065 117),(R (R (R Z5474 u48 48) u91 91) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2007,(R Z6877 u64 64),Z2007,Z2007⟩,⟨(R u120 Z2893 120),Z7805,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u4 Z339 4),Z4282,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1229 u96 96),Z5895,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2223,(R (R Z7128 u31 31) u74 74),Z2223,Z2223⟩,(R u124 Z3098 124)⟩,⟨⟨(R u68 Z590 68),Z4620,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u78 Z1532 78),Z6298,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2444,(R Z7444 u31 31),Z2444,Z2444⟩,Z3413⟩,⟨⟨Z859,(R (R Z5108 u48 48) u112 112),Z859,Z859⟩,⟨(R u4 Z1822 4),Z6562,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 (R u120 Z2710 120) 124),(R Z7651 u64 64),(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4116,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1108,(R (R Z5567 u48 48) u112 112),Z1108,Z1108⟩,⟨Z2027,Z6935,Z2027,Z2027⟩,⟨(R u120 Z2909 120),(R Z7845 u64 64),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4328 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1310,(R Z6028 u64 64),Z1310,Z1310⟩,⟨(R (R Z2264 u42 42) u48 48),Z7200,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3177⟩,⟨⟨(R u78 (R u77 Z687 77) 78),(R (R Z4671 u48 48) u112 112),(R u78 (R u77 Z687 77) 78),(R u78 (R u77 Z687 77) 78)⟩,⟨(R Z1603 u96 96),Z6358,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2560,Z7476,Z2560,Z2560⟩,Z3472⟩,⟨⟨Z915,Z5186,Z915,Z915⟩,⟨(R u68 Z1860 68),(R Z6626 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2740 117),(R Z7687 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3735,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z938,(R (R Z5228 u48 48) u112 112),Z938,Z938⟩,⟨(R u53 Z1874 53),Z6642,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2745 117),(R Z7701 u31 31),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4130 u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1117,Z5579,Z1117,Z1117⟩,⟨(R Z2052 u48 48),Z6943,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u1 Z389 1),(R Z4346 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1325,Z6050,Z1325,Z1325⟩,⟨(R u106 Z2272 106),Z7224,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3183⟩,⟨⟨(R u78 Z698 78),Z4690,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u32 Z1620 32),Z6394,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2585,(R Z7487 u64 64),Z2585,Z2585⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3797,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z980 4),Z5334,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1937,Z6721,Z1937,Z1937⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7752,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R Z253 u14 14),Z4184,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1158,(R (R Z5736 u48 48) u112 112),Z1158,Z1158⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7000 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u121 Z2944 121)⟩,⟨⟨Z512,Z4416,Z512,Z512⟩,⟨(R u124 Z1436 124),(R Z6118 u74 74),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2356,Z7267,Z2356,Z2356⟩,Z3259⟩,⟨⟨Z740,(R (R Z4972 u48 48) u112 112),Z740,Z740⟩,⟨Z1735,(R Z6448 u64 64),Z1735,Z1735⟩,⟨Z2647,Z7575,Z2647,Z2647⟩,Z3547⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3874,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1016 68),Z5407,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1974,(R Z6828 u64 64),Z1974,Z1974⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7779 u31 31),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z316,Z4234,Z316,Z316⟩,⟨Z1181,(R (R Z5821 u48 48) u112 112),Z1181,Z1181⟩,⟨Z2196,(R Z7036 u64 64),Z2196,Z2196⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z555 4),Z4532,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1501 32),Z6190,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2416,(R Z7410 u64 64),Z2416,Z2416⟩,Z3359⟩,⟨⟨(R u78 Z785 78),(R (R Z5040 u48 48) u112 112),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1797,Z6506,Z1797,Z1797⟩,⟨(R u120 Z2693 120),Z7615,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3594⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4060,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1084,(R (R (R Z5492 u48 48) u91 91) u112 112),Z1084,Z1084⟩,⟨Z2012,(R (R Z6900 u64 64) u74 74),Z2012,Z2012⟩,⟨(R u120 Z2898 120),(R Z7822 u64 64),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u4 Z347 4),Z4290,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1268 121),Z5974,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2232,(R (R Z7142 u31 31) u74 74),Z2232,Z2232⟩,(R u124 (R Z3104 u122 122) 124)⟩,⟨⟨(R u78 (R u77 Z629 77) 78),Z4644,(R u78 (R u77 Z629 77) 78),(R u78 (R u77 Z629 77) 78)⟩,⟨Z1544,(R Z6316 u31 31),Z1544,Z1544⟩,⟨(R Z2449 u112 112),(R Z7452 u64 64),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3422⟩,⟨⟨Z888,(R (R Z5141 u48 48) u112 112),Z888,Z888⟩,⟨(R u4 Z1833 4),(R Z6578 u31 31),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2725 53),(R Z7658 u31 31),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3741,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z947,(R (R Z5278 u48 48) u112 112),Z947,Z947⟩,⟨(R u117 Z1903 117),Z6654,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2750 117),Z7727,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z4143,(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1123,(R (R Z5687 u48 48) u112 112),Z1123,Z1123⟩,⟨(R u120 Z2059 120),Z6956,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z427 65),(R Z4366 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1339 u74 74) u122 122),(R Z6066 u31 31),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R u124 (R u106 Z2284 106) 124),Z7235,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,Z3208⟩,⟨⟨Z712,Z4706,Z712,Z712⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z6406,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2605,(R Z7503 u31 31),Z2605,Z2605⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z987 4),(R (R Z5366 u48 48) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1952,(R Z6740 u74 74),Z1952,Z1952⟩,⟨(R u117 Z2787 117),(R Z7758 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4194 u91 91),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1164,Z5752,Z1164,Z1164⟩,⟨(R u121 Z2126 121),Z7011,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2955 57)⟩,⟨⟨Z518,(R (R Z4486 u48 48) u112 112),Z518,Z518⟩,⟨(R (R Z1470 u13 13) u31 31),(R (R Z6134 u31 31) u74 74),(R (R Z1470 u13 13) u31 31),(R (R Z1470 u13 13) u31 31)⟩,⟨(R u106 Z2380 106),(R Z7277 u64 64),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3321⟩,⟨⟨(R u77 Z744 77),Z5004,(R u77 Z744 77),(R u77 Z744 77)⟩,⟨Z1744,Z6466,Z1744,Z1744⟩,⟨Z2659,Z7585,Z2659,Z2659⟩,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3878,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5420 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1982,Z6845,Z1982,Z1982⟩,⟨(R u117 Z2845 117),(R Z7788 u31 31),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z328,Z4252,Z328,Z328⟩,⟨(R u32 Z1196 32),(R (R Z5842 u48 48) u112 112),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2212,(R Z7072 u74 74),Z2212,Z2212⟩,(R u124 Z3085 124)⟩,⟨⟨(R u4 Z563 4),(R (R Z4594 u48 48) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1507,Z6210,Z1507,Z1507⟩,⟨Z2420,Z7424,Z2420,Z2420⟩,Z3376⟩,⟨⟨(R u1 Z814 1),Z5072,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1808,(R Z6532 u64 64),Z1808,Z1808⟩,⟨(R u124 Z2700 124),(R Z7629 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3614⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4080,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1093,Z5534,Z1093,Z1093⟩,⟨Z2018,(R Z6908 u31 31),Z2018,Z2018⟩,⟨(R u120 Z2902 120),Z7827,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u68 Z361 68),Z4306,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1280 121),Z5998,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2236,Z7190,Z2236,Z2236⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 (R u77 Z634 77) 78),(R (R Z4654 u48 48) u112 112),(R u78 (R u77 Z634 77) 78),(R u78 (R u77 Z634 77) 78)⟩,⟨Z1593,Z6330,Z1593,Z1593⟩,⟨Z2453,(R Z7456 u31 31),Z2453,Z2453⟩,Z3428⟩,⟨⟨Z897,(R (R Z5165 u48 48) u112 112),Z897,Z897⟩,⟨(R u4 Z1838 4),(R Z6594 u31 31),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2729 53),Z7670,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z966,(R (R Z5293 u48 48) u112 112),Z966,Z966⟩,⟨(R u117 Z1911 117),Z6682,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2759 53),(R Z7735 u31 31),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4162 u48 48) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1127,Z5717,Z1127,Z1127⟩,⟨(R u120 Z2068 120),Z6972,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z461 u14 14),Z4390,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1363 u31 31),Z6086,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R Z2320 u13 13),(R Z7248 u31 31),(R Z2320 u13 13),(R Z2320 u13 13)⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R (R Z731 u13 13) u31 31),Z4907,(R (R Z731 u13 13) u31 31),(R (R Z731 u13 13) u31 31)⟩,⟨(R u65 Z1694 65),(R Z6416 u31 31),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2611 u122 122),Z7519,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3527⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3835,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z5390 u48 48) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1962,Z6787,Z1962,Z1962⟩,⟨(R u53 Z2817 53),(R Z7762 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z281,Z4206,Z281,Z281⟩,⟨Z1169,(R (R Z5796 u48 48) u112 112),Z1169,Z1169⟩,⟨(R u106 Z2173 106),Z7022,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u57 Z3012 57)⟩,⟨⟨Z541,Z4493,Z541,Z541⟩,⟨(R u77 Z1476 77),(R Z6150 u74 74),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z7283,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,Z3337⟩,⟨⟨Z748,Z5021,Z748,Z748⟩,⟨(R u106 Z1755 106),Z6482,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2663,Z7592,Z2663,Z2663⟩,Z3575⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3882,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1059 117),(R (R (R Z5447 u48 48) u91 91) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1998,(R Z6868 u64 64),Z1998,Z1998⟩,⟨(R u120 Z2890 120),(R (R Z7796 u31 31) u64 64),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z333,Z4260,Z333,Z333⟩,⟨(R u120 Z1218 120),Z5856,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2220,(R (R Z7081 u64 64) u74 74),Z2220,Z2220⟩,(R u124 Z3095 124)⟩,⟨⟨(R u68 Z580 68),Z4604,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1515 32),Z6226,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2440,(R Z7435 u31 31),Z2440,Z2440⟩,Z3384⟩,⟨⟨(R u65 Z849 65),Z5086,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1816,Z6542,Z1816,Z1816⟩,⟨(R u120 Z2705 120),(R Z7643 u31 31),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4096 u48 48) u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1103,Z5557,Z1103,Z1103⟩,⟨Z2024,Z6915,Z2024,Z2024⟩,⟨(R u120 Z2906 120),Z7837,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4314 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1300,Z6018,Z1300,Z1300⟩,⟨Z2240,Z7197,Z2240,Z2240⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u78 (R u77 Z681 77) 78),(R (R Z4668 u48 48) u112 112),(R u78 (R u77 Z681 77) 78),(R u78 (R u77 Z681 77) 78)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z6346 u64 64),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7460 u31 31) u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3469⟩,⟨⟨Z911,(R (R Z5177 u48 48) u112 112),Z911,Z911⟩,⟨(R u68 Z1854 68),Z6610,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2737 117),Z7682,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3789,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z970,Z5312,Z970,Z970⟩,⟨Z1919,(R Z6708 u64 64),Z1919,Z1919⟩,⟨(R u53 Z2763 53),(R (R Z7740 u31 31) u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z228,Z4167,Z228,Z228⟩,⟨(R Z1151 u31 31),(R (R Z5725 u48 48) u112 112),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u57 Z2095 57),Z6989,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4400,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u32 Z1395 32),(R Z6100 u64 64),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u77 Z2334 77),(R Z7256 u64 64),(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3247⟩,⟨⟨(R u77 Z735 77),Z4935,(R u77 Z735 77),(R u77 Z735 77)⟩,⟨Z1706,Z6430,Z1706,Z1706⟩,⟨Z2635,Z7528,Z2635,Z2635⟩,Z3536⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3861,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z5398 u48 48) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1969,Z6803,Z1969,Z1969⟩,⟨(R u53 Z2821 53),(R Z7767 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z304,Z4222,Z304,Z304⟩,⟨Z1177,Z5809,Z1177,Z1177⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),Z7031,(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z546,Z4524,Z546,Z546⟩,⟨(R u77 Z1487 77),Z6174,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2412,(R Z7291 u64 64),Z2412,Z2412⟩,Z3352⟩,⟨⟨Z756,(R (R Z5029 u48 48) u112 112),Z756,Z756⟩,⟨Z1787,(R Z6492 u64 64),Z1787,Z1787⟩,⟨(R (R Z2688 u56 56) u60 60),(R Z7601 u31 31),(R (R Z2688 u56 56) u60 60),(R (R Z2688 u56 56) u60 60)⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3886,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),(R Z5476 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2008,Z6878,Z2008,Z2008⟩,⟨(R u120 Z2894 120),(R Z7811 u64 64),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u4 Z340 4),Z4284,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1235,Z5954,Z1235,Z1235⟩,⟨Z2224,(R Z7132 u74 74),Z2224,Z2224⟩,(R u124 (R Z3099 u122 122) 124)⟩,⟨⟨(R u68 Z592 68),(R (R Z4622 u48 48) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1533,Z6302,Z1533,Z1533⟩,⟨Z2445,Z7448,Z2445,Z2445⟩,Z3415⟩,⟨⟨Z864,Z5109,Z864,Z864⟩,⟨(R u4 Z1825 4),Z6564,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2721 53),(R Z7654 u31 31),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4118,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1113,(R (R Z5570 u48 48) u112 112),Z1113,Z1113⟩,⟨Z2028,Z6936,Z2028,Z2028⟩,⟨(R u120 Z2910 120),(R Z7850 u64 64),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4340 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1311,(R Z6030 u74 74),Z1311,Z1311⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z7201 u64 64),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u78 (R u77 Z688 77) 78),(R (R Z4672 u48 48) u112 112),(R u78 (R u77 Z688 77) 78),(R u78 (R u77 Z688 77) 78)⟩,⟨(R (R Z1604 u91 91) u96 96),Z6362,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2575,(R Z7478 u64 64),Z2575,Z2575⟩,Z3475⟩,⟨⟨Z916,Z5192,Z916,Z916⟩,⟨(R u68 Z1862 68),(R Z6628 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2741 117),(R Z7688 u31 31),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3737,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z940,Z5234,Z940,Z940⟩,⟨(R u53 Z1879 53),Z6646,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2747 117),(R Z7702 u31 31),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z175,Z4134,Z175,Z175⟩,⟨Z1118,Z5586,Z1118,Z1118⟩,⟨(R Z2053 u56 56),Z6944,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u1 Z395 1),(R Z4350 u91 91),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1336 u122 122),Z6054,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u124 Z2276 124),(R Z7226 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R Z3205 u122 122)⟩,⟨⟨(R u78 (R Z704 u74 74) 78),Z4692,(R u78 (R Z704 u74 74) 78),(R u78 (R Z704 u74 74) 78)⟩,⟨(R u32 Z1623 32),(R Z6398 u64 64),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2598,Z7490,Z2598,Z2598⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3799,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z982 4),Z5338,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1939,Z6725,Z1939,Z1939⟩,⟨(R u117 Z2784 117),(R Z7753 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4186,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1160,(R (R Z5737 u48 48) u112 112),Z1160,Z1160⟩,⟨(R u121 Z2121 121),(R Z7005 u31 31),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z514,Z4418,Z514,Z514⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z6122 u74 74),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z7269,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,Z3263⟩,⟨⟨Z741,Z4977,Z741,Z741⟩,⟨(R Z1736 u42 42),Z6450,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2648,(R Z7577 u64 64),Z2648,Z2648⟩,Z3550⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3875,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1023,Z5410,Z1023,Z1023⟩,⟨Z1975,(R Z6830 u31 31),Z1975,Z1975⟩,⟨(R u120 (R u117 Z2836 117) 120),(R (R Z7781 u31 31) u64 64),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z317,Z4236,Z317,Z317⟩,⟨Z1182,(R (R Z5822 u48 48) u112 112),Z1182,Z1182⟩,⟨Z2198,(R Z7038 u74 74),Z2198,Z2198⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z557 4),Z4536,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1502 32),Z6194,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2417,(R Z7414 u31 31),Z2417,Z2417⟩,Z3372⟩,⟨⟨(R u78 Z786 78),(R (R Z5041 u48 48) u112 112),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1799,Z6510,Z1799,Z1799⟩,⟨(R u124 Z2694 124),(R Z7617 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4064 u91 91),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1087,(R (R (R Z5493 u48 48) u91 91) u112 112),Z1087,Z1087⟩,⟨Z2013,Z6905,Z2013,Z2013⟩,⟨(R u120 Z2899 120),Z7823,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u4 Z351 4),Z4292,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1270 121),Z5978,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2233,(R (R (R Z7144 u31 31) u64 64) u74 74),Z2233,Z2233⟩,Z3105⟩,⟨⟨(R u78 (R u77 Z631 77) 78),Z4648,(R u78 (R u77 Z631 77) 78),(R u78 (R u77 Z631 77) 78)⟩,⟨(R u78 Z1545 78),Z6318,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2450 u112 112),(R Z7453 u31 31),(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3424⟩,⟨⟨Z889,Z5146,Z889,Z889⟩,⟨(R u4 Z1834 4),(R Z6588 u31 31),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2726 53),(R (R Z7659 u31 31) u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3749,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z950,Z5283,Z950,Z950⟩,⟨(R u117 Z1905 117),Z6662,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2751 117),(R Z7731 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4146,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1124,(R (R Z5688 u48 48) u112 112),Z1124,Z1124⟩,⟨Z2060,(R Z6958 u64 64),Z2060,Z2060⟩,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z428 65),(R Z4368 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1340 u74 74) u122 122),Z6070,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨Z2316,(R Z7237 u64 64),Z2316,Z2316⟩,(R Z3209 u122 122)⟩,⟨⟨Z714,Z4708,Z714,Z714⟩,⟨(R u1 Z1663 1),Z6410,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2607 u122 122),Z7509,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z989 4),Z5368,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1954,Z6761,Z1954,Z1954⟩,⟨(R u117 Z2788 117),Z7759,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4196 u91 91),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1165,(R (R Z5789 u48 48) u112 112),Z1165,Z1165⟩,⟨(R u106 Z2163 106),(R Z7015 u64 64),(R u106 Z2163 106),(R u106 Z2163 106)⟩,Z2999⟩,⟨⟨Z526,(R (R Z4488 u48 48) u112 112),Z526,Z526⟩,⟨(R (R Z1471 u13 13) u31 31),(R Z6138 u74 74),(R (R Z1471 u13 13) u31 31),(R (R Z1471 u13 13) u31 31)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z7278,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,Z3331⟩,⟨⟨(R u77 Z745 77),(R (R Z5005 u48 48) u112 112),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R u106 Z1746 106),Z6470,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2660,Z7586,Z2660,Z2660⟩,Z3568⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3879,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1053 117),(R Z5422 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1984,(R Z6847 u64 64),Z1984,Z1984⟩,⟨(R u117 Z2846 117),(R Z7791 u31 31),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z329,(R Z4254 u91 91),Z329,Z329⟩,⟨(R Z1205 u56 56),(R (R Z5845 u48 48) u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2214,(R (R Z7073 u31 31) u74 74),Z2214,Z2214⟩,(R u124 Z3086 124)⟩,⟨⟨(R u4 Z564 4),(R (R Z4596 u48 48) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1509,Z6214,Z1509,Z1509⟩,⟨Z2421,(R Z7425 u31 31),Z2421,Z2421⟩,Z3378⟩,⟨⟨(R u65 Z840 65),Z5074,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1813,(R Z6534 u31 31),Z1813,Z1813⟩,⟨(R u124 Z2701 124),(R Z7634 u31 31),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3615⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4088,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1095,(R (R Z5535 u48 48) u112 112),Z1095,Z1095⟩,⟨Z2020,Z6910,Z2020,Z2020⟩,⟨(R u120 Z2903 120),(R Z7829 u64 64),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u68 Z365 68),Z4308,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1282 u91 91),Z6002,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2237,Z7191,Z2237,Z2237⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 (R u77 Z635 77) 78),(R (R Z4656 u48 48) u112 112),(R u78 (R u77 Z635 77) 78),(R u78 (R u77 Z635 77) 78)⟩,⟨Z1594,Z6334,Z1594,Z1594⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7457 u31 31),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3430⟩,⟨⟨Z899,(R (R Z5172 u48 48) u112 112),Z899,Z899⟩,⟨(R u68 Z1848 68),(R (R Z6600 u31 31) u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2732 53),(R Z7672 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3780,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z967 u91 91),(R (R Z5296 u48 48) u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1913 117),(R Z6688 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2760 53),(R Z7736 u31 31),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4163 u48 48) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1128,(R (R Z5718 u48 48) u112 112),Z1128,Z1128⟩,⟨(R u120 Z2072 120),(R Z6973 u31 31),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u121 Z2937 121)⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4394 u48 48) u112 112),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1364 u31 31),Z6090,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2321 u13 13),Z7250,(R Z2321 u13 13),(R Z2321 u13 13)⟩,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨(R u77 Z732 77),(R (R Z4914 u48 48) u112 112),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R u65 Z1698 65),Z6418,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,(R Z7521 u64 64),Z2613,Z2613⟩,Z3530⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3837,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1004 68),Z5391,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1963,Z6790,Z1963,Z1963⟩,⟨(R u53 Z2818 53),Z7763,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z301,Z4210,Z301,Z301⟩,⟨Z1172,(R (R Z5797 u48 48) u112 112),Z1172,Z1172⟩,⟨(R (R u106 Z2183 106) u122 122),Z7024,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,(R u57 Z3013 57)⟩,⟨⟨(R Z543 u91 91),Z4496,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u77 Z1481 77),(R Z6162 u74 74),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z7287,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,Z3339⟩,⟨⟨Z749,(R (R Z5022 u48 48) u112 112),Z749,Z749⟩,⟨Z1761,Z6486,Z1761,Z1761⟩,⟨Z2665,Z7593,Z2665,Z2665⟩,Z3577⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3883,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z5457 u48 48) u91 91) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2004,Z6871,Z2004,Z2004⟩,⟨(R u120 Z2891 120),Z7797,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z334,Z4266,Z334,Z334⟩,⟨(R u120 Z1221 120),Z5862,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2221,(R (R Z7117 u64 64) u74 74),Z2221,Z2221⟩,(R u124 Z3096 124)⟩,⟨⟨(R u68 Z581 68),Z4616,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1518,(R Z6232 u64 64),Z1518,Z1518⟩,⟨Z2441,Z7441,Z2441,Z2441⟩,Z3385⟩,⟨⟨(R u65 Z851 65),Z5087,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1817,Z6544,Z1817,Z1817⟩,⟨(R u124 Z2706 124),Z7648,(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4100,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1104,(R (R Z5559 u48 48) u112 112),Z1104,Z1104⟩,⟨Z2025,(R Z6916 u64 64),Z2025,Z2025⟩,⟨(R u120 Z2907 120),(R Z7841 u64 64),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4316 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1302,Z6022,Z1302,Z1302⟩,⟨Z2241,Z7198,Z2241,Z2241⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 (R u77 Z682 77) 78),(R (R Z4669 u48 48) u112 112),(R u78 (R u77 Z682 77) 78),(R u78 (R u77 Z682 77) 78)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z6348 u64 64),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7471,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3470⟩,⟨⟨Z913,Z5181,Z913,Z913⟩,⟨(R u68 Z1857 68),Z6614,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2738 117),(R Z7684 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3792,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),(R (R (R Z5320 u48 48) u91 91) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1924,(R Z6710 u64 64),Z1924,Z1924⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7747 u64 64),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R Z249 u14 14),Z4170,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1153 u31 31),Z5730,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6991 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u121 Z2941 121)⟩,⟨⟨Z493,Z4402,Z493,Z493⟩,⟨(R u32 Z1405 32),(R Z6102 u74 74),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u77 Z2336 77),(R Z7261 u31 31),(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3256⟩,⟨⟨Z736,(R (R Z4945 u48 48) u112 112),Z736,Z736⟩,⟨Z1712,Z6440,Z1712,Z1712⟩,⟨Z2639,(R Z7530 u64 64),Z2639,Z2639⟩,Z3539⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3866,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z5401 u48 48) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1971,(R Z6805 u64 64),Z1971,Z1971⟩,⟨(R u53 Z2822 53),(R Z7768 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z306,(R (R Z4226 u48 48) u112 112),Z306,Z306⟩,⟨Z1178,Z5816,Z1178,Z1178⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),(R Z7033 u64 64),(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u4 Z548 4),(R (R Z4526 u48 48) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u77 Z1490 77),Z6178,(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨Z2413,(R Z7292 u64 64),Z2413,Z2413⟩,Z3353⟩,⟨⟨Z758,Z5035,Z758,Z758⟩,⟨Z1788,Z6494,Z1788,Z1788⟩,⟨(R Z2689 u56 56),(R Z7602 u31 31),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4052,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z5481 u48 48) u91 91) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2009,(R Z6884 u74 74),Z2009,Z2009⟩,⟨(R u120 Z2895 120),Z7812,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4286 u48 48) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1239 57),(R Z5958 u74 74),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2226,(R Z7133 u74 74),Z2226,Z2226⟩,(R u124 (R Z3100 u122 122) 124)⟩,⟨⟨(R u78 (R u77 Z626 77) 78),(R (R Z4624 u48 48) u112 112),(R u78 (R u77 Z626 77) 78),(R u78 (R u77 Z626 77) 78)⟩,⟨(R u78 Z1534 78),Z6306,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2446,Z7449,Z2446,Z2446⟩,Z3417⟩,⟨⟨Z882,Z5113,Z882,Z882⟩,⟨(R u4 Z1827 4),(R Z6566 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2722 53),(R Z7655 u31 31),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4120,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1114,(R (R Z5571 u48 48) u112 112),Z1114,Z1114⟩,⟨Z2029,(R Z6937 u31 31),Z2029,Z2029⟩,⟨(R u120 Z2911 120),(R Z7851 u64 64),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4342 u48 48) u91 91) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1315,Z6034,Z1315,Z1315⟩,⟨(R (R Z2267 u48 48) u60 60),Z7204,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u78 Z692 78),Z4674,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1605 u91 91),Z6364,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2576,Z7483,Z2576,Z2576⟩,Z3488⟩,⟨⟨Z917,(R (R Z5201 u48 48) u112 112),Z917,Z917⟩,⟨(R u68 Z1863 68),Z6630,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2742 117),Z7694,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3730⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28489 ok28489)
