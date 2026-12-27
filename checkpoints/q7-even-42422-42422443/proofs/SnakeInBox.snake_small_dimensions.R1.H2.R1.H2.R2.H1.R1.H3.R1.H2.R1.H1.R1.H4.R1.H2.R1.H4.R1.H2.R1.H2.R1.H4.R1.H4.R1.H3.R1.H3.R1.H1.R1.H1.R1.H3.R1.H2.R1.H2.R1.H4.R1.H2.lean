import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s24243 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 783720902088310828) (lf 155653) (lf 155653)) (node (lf 15637749925) (lf 1144016568389681206) (lf 15637749925) (lf 15637749925)) (node (lf 130306155323533) (lf 9298194966416557129828) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523751535) (lf 1153018271696814102) (lf 8523751535) (lf 8523751535))) (node (node (lf 7379454317793767374980) (lf 112159246712908) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959783715618958) (lf 8265105217603160948794) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311307530389) (lf 1022431474689376278) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523800631) (lf 7674638259462424887334) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161240211) (lf 138547391594616) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648923) (lf 9298167931624653324364) (lf 103916399648923) (lf 103916399648923)) (node (lf 1024091) (lf 1022424880169648188) (lf 1024091) (lf 1024091)) (lf 3211535)) (node (node (lf 12819112087) (lf 1026915281094344748) (lf 12819112087) (lf 12819112087)) (node (lf 117111747289283) (lf 1026937271326900308) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805189808295) (lf 8560136003903971360780) (lf 135805189808295) (lf 135805189808295)) (lf 3424597))) (node (node (node (lf 1597575) (lf 954858787440328750) (lf 1597575) (lf 1597575)) (node (lf 12550758539) (lf 1144031961552699446) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967751) (lf 1022398488668962828) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577312605488510992464) (lf 6936768489915630878746) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 112711552835723) (lf 1035944471454072916) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318457376912) (lf 1008908578629353530) (lf 97318457376912) (lf 97318457376912)) (node (lf 12618104419557713788998) (lf 1022408385615937568) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1007707) (lf 8560118009296671146032) (lf 1007707) (lf 1007707))) (node (node (lf 2214797333) (lf 1144008871808253996) (lf 2214797333) (lf 2214797333)) (node (lf 1024061) (lf 954876378753957966) (lf 1024061) (lf 1024061)) (node (lf 2089185) (lf 140752723689542) (lf 2089185) (lf 2089185)) (lf 3178789)) (node (node (lf 270353) (lf 7527109347266800336942) (lf 270353) (lf 270353)) (node (lf 127008023109831) (lf 1144031961552732246) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608659625) (lf 1153012773601722382) (lf 128108608659625) (lf 128108608659625)) (lf 3457381))) (node (node (node (lf 1613957) (lf 123154362794038) (lf 1613957) (lf 1613957)) (node (lf 103915728511141) (lf 8053981238) (lf 103915728511141) (lf 103915728511141)) (node (lf 101553310987325458780586000) (lf 1022405085873045518) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007251) (lf 6936714450018637217824) (lf 2007251) (lf 2007251))) (node (node (lf 1187857) (lf 125353251864666) (lf 1187857) (lf 1187857)) (node (lf 16443187365) (lf 7896134317226884448332) (lf 16443187365) (lf 16443187365)) (node (lf 53332287348821) (lf 1022431475628900388) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884496544902529086) (lf 8560136028093227171896) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1269787) (lf 918828889500385324) (lf 1269787) (lf 1269787)) (node (lf 69823216705583) (lf 8486511193479468286030) (lf 69823216705583) (lf 69823216705583)) (node (lf 17248821409) (lf 6936642381429482881036) (lf 17248821409) (lf 17248821409)) (lf 3424567)) (node (node (lf 125905692598437) (lf 954858784554647598) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047159881) (lf 1035951066443415642) (lf 7047159881) (lf 7047159881)) (node (lf 109412288176133264657432618) (lf 6936669407425293664276) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3539313))) (node (node (node (lf 598057) (lf 102263641997370) (lf 598057) (lf 598057)) (node (lf 34637904994343) (lf 927843783860142138) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107619411) (lf 1022420479438716948) (lf 6107619411) (lf 6107619411)) (node (lf 8389566565) (lf 7969840204539308245024) (lf 8389566565) (lf 8389566565))) (node (node (lf 11879456909) (lf 125353252028516) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730989123407757334) (lf 8412679180088710447180) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1008925627905638600) (lf 1022424879364341808) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 17249042656) (lf 7674728344649111994430) (lf 17249042656) (lf 17249042656))) (node (node (lf 2214764557) (lf 8265105209906579554348) (lf 2214764557) (lf 2214764557)) (node (lf 3825606689) (lf 9298122900026426048596) (lf 3825606689) (lf 3825606689)) (node (lf 130307766132933) (lf 7674566187574735667212) (lf 130307766132933) (lf 130307766132933)) (lf 3473729)) (node (node (lf 2751782949) (lf 95665565597742) (lf 2751782949) (lf 2751782949)) (node (lf 13758980291) (lf 1144052852273938522) (lf 13758980291) (lf 13758980291)) (node (lf 7584194661) (lf 7231952420594004721684) (lf 7584194661) (lf 7584194661)) (lf 3506557)))) (node (node (node (node (lf 286731) (lf 918828890909671468) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 113255738097718) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 1135032458745413732) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927759) (lf 1153024868766679062) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403029131) (lf 1026933973664432206) (lf 10403029131) (lf 10403029131)) (node (lf 62125695688749) (lf 963872582892437562) (lf 62125695688749) (lf 62125695688749)) (node (lf 134704738771093) (lf 1022405086678351898) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114783975) (lf 7674674288259443916838) (lf 17114783975) (lf 17114783975))) (node (node (lf 14295408787) (lf 7527055302971760164908) (lf 14295408787) (lf 14295408787)) (node (lf 9224227824150619963546) (lf 1026932873280389196) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389402701) (lf 140754334220348) (lf 8389402701) (lf 8389402701)) (lf 3195157)) (node (node (lf 1564833) (lf 9371981911925203976236) (lf 1564833) (lf 1564833)) (node (lf 125907840344261) (lf 1035944470581657684) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870067985174806694) (lf 1153025967607234572) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211609))) (node (node (node (lf 1335443) (lf 1026916381478387758) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 139646433181750) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405666967695) (lf 1022407284762116108) (lf 131405666967695) (lf 131405666967695)) (node (lf 974965) (lf 1153018271965249562) (lf 974965) (lf 974965))) (node (node (lf 7527046280383705464964) (lf 1135023663256404052) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3691405347) (lf 8486529196882861523002) (lf 3691405347) (lf 3691405347)) (node (lf 16577667287) (lf 1022421579755667488) (lf 16577667287) (lf 16577667287)) (node (lf 2056379) (lf 8560136023695180660784) (lf 2056379) (lf 2056379))) (node (node (lf 5972959257) (lf 837764094731173932) (lf 5972959257) (lf 5972959257)) (node (lf 139100906021037) (lf 8265105228598277226574) (lf 139100906021037) (lf 139100906021037)) (node (lf 2089167) (lf 1044959922616074328) (lf 2089167) (lf 2089167)) (lf 3162407)) (node (node (lf 2617548835) (lf 8264979110216524578862) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489772093574) (lf 9298167937122211463254) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1049465172316979368) (lf 7010609502809062080526) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3457383))) (node (node (node (lf 319495) (lf 9060614198) (lf 319495) (lf 319495)) (node (lf 130304812916909) (lf 1144052852273938486) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912858316945) (lf 1022425976594284558) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023603) (lf 7674638256163890004000) (lf 2023603) (lf 2023603))) (node (node (lf 5435957263) (lf 1026943869403299936) (lf 5435957263) (lf 5435957263)) (node (lf 1098981675520901284) (lf 927853681478058060) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 66526426882121) (lf 1022418281623388198) (lf 66526426882121) (lf 66526426882121)) (node (lf 17249067247) (lf 1153025970560024632) (lf 17249067247) (lf 17249067247))) (node (node (lf 12550627467) (lf 7896134299634698403884) (lf 12550627467) (lf 12550627467)) (node (lf 17114325179) (lf 9371954909019137376334) (lf 17114325179) (lf 17114325179)) (node (lf 141302345375905) (lf 5903651734897633214476) (lf 141302345375905) (lf 141302345375905)) (lf 3277113)) (node (node (lf 56628540203047) (lf 963865983809404974) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012103) (lf 1144037459110920282) (lf 15638012103) (lf 15638012103)) (node (lf 1941707) (lf 6789122476433113088020) (lf 1941707) (lf 1941707)) (lf 3375481))) (node (node (node (lf 1384583) (lf 1135009369605242938) (lf 1384583) (lf 1384583)) (node (lf 91277957943850287122169894) (lf 927843785873408058) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134467) (lf 1022435872601735188) (lf 14430134467) (lf 14430134467)) (node (lf 16980549845) (lf 1153025968949411872) (lf 16980549845) (lf 16980549845))) (node (node (lf 14027202705) (lf 1144039658604183652) (lf 14027202705) (lf 14027202705)) (node (lf 3825655833) (lf 9298122895628379537484) (lf 3825655833) (lf 3825655833)) (node (lf 1008925627905540248) (lf 140749300326448) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3514795) (lf 1153040264614051902) (lf 3514795) (lf 3514795))) (node (node (lf 270349) (lf 1008900880974168108) (lf 270349) (lf 270349)) (node (lf 1441184869865881632) (lf 116555749474388) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 8707908163813707907236) (lf 7010510422517748121612) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3195205)) (node (node (lf 3288670245) (lf 1144009971320422446) (lf 3288670245) (lf 3288670245)) (node (lf 927853687049044106) (lf 9298185957018279116896) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8389501029) (lf 7674692292762348781588) (lf 8389501029) (lf 8389501029)) (lf 3408255)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567060602924) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 116554273030198) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 1135033558257041510) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 1153035863883120662) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 963886877416013908) (lf 11476787339) (lf 11476787339)) (node (lf 7583703085) (lf 1026922976333479994) (lf 7583703085) (lf 7583703085)) (node (lf 1098997070630109332) (lf 1022420479841370138) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 66527500640313) (lf 1153024869840420902) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10256777027746147745798) (lf 8412499018511429255212) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4094124077) (lf 1135019264605814860) (lf 4094124077) (lf 4094124077)) (node (lf 696397) (lf 1022425980218163268) (lf 696397) (lf 696397)) (lf 3326229)) (node (node (lf 1269903) (lf 1144008871808794668) (lf 1269903) (lf 1269903)) (node (lf 8412670170696942895236) (lf 1144030862041284692) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273498665) (lf 6493920524759159963662) (lf 57731273498665) (lf 57731273498665)) (lf 3440987))) (node (node (node (lf 1089541) (lf 1135002772535476270) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307651596) (lf 1135030259721961526) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8781587041621250719886) (lf 1022420478901846028) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974947) (lf 7010609509406131847194) (lf 974947) (lf 974947))) (node (node (lf 43433863553039) (lf 1144030862645379156) (lf 43433863553039) (lf 43433863553039)) (node (lf 12550824099) (lf 9298194943326812946490) (lf 12550824099) (lf 12550824099)) (node (lf 14430134423) (lf 1022435873407041568) (lf 14430134423) (lf 14430134423)) (node (lf 141304224653501) (lf 1153029268558086192) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12416393367) (lf 837764096207568940) (lf 12416393367) (lf 12416393367)) (node (lf 4228341815) (lf 963883578008715342) (lf 4228341815) (lf 4228341815)) (node (lf 6510288929) (lf 6936615359831718608908) (lf 6510288929) (lf 6510288929)) (lf 3309863)) (node (node (lf 12013854883) (lf 9297996778346138517550) (lf 12013854883) (lf 12013854883)) (node (lf 5436416071) (lf 9298194958719975735382) (lf 5436416071) (lf 5436416071)) (node (lf 1007725) (lf 1153030365788028942) (lf 1007725) (lf 1007725)) (lf 3391851))) (node (node (node (lf 1368199) (lf 139647037456438) (lf 1368199) (lf 1368199)) (node (lf 130304812884109) (lf 918836584605384762) (lf 130304812884109) (lf 130304812884109)) (node (lf 8265082710607389065360) (lf 140752723230734) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1859795) (lf 6936804522011184791584) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 123153356161031) (lf 3288604689) (lf 3288604689)) (node (lf 1098981675520786580) (lf 954875277229064268) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 103972048106303450790821912) (lf 1022425978204897318) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 17114718399) (lf 1153049060304551992) (lf 17114718399) (lf 17114718399))) (node (node (lf 4093911067) (lf 9298086849239174463532) (lf 4093911067) (lf 4093911067)) (node (lf 4228358193) (lf 1144027563506466894) (lf 4228358193) (lf 4228358193)) (node (lf 1876195) (lf 7674539165976971395084) (lf 1876195) (lf 1876195)) (lf 3440955)) (node (node (lf 88859811120685952419553286) (lf 1026916379263713326) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564335817) (lf 1135032458745249882) (lf 14564335817) (lf 14564335817)) (node (lf 1958059) (lf 1153009475469443092) (lf 1958059) (lf 1958059)) (lf 3539321))) (node (node (node (lf 1384581) (lf 963882479369502796) (lf 1384581) (lf 1384581)) (node (lf 97318524477583) (lf 954865381624414266) (lf 97318524477583) (lf 97318524477583)) (node (lf 48933972369477) (lf 1022405086409916438) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007253) (lf 1153040262600785952) (lf 2007253) (lf 2007253))) (node (node (lf 10134659219) (lf 126451891093509) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 112157702963276) (lf 1531963) (lf 1531963)) (node (lf 6510305357) (lf 1022421581366280248) (lf 6510305357) (lf 6510305357)) (node (lf 3211529) (lf 1153040265150922822) (lf 3211529) (lf 3211529))) (node (node (lf 499733) (lf 1135001672419590188) (lf 499733) (lf 499733)) (node (lf 13624713411) (lf 8412724220483030745172) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 7969786150348663422988) (lf 57731273252903) (lf 57731273252903)) (lf 3260743)) (node (node (lf 7046832169) (lf 954865381221548086) (lf 7046832169) (lf 7046832169)) (node (lf 5436448837) (lf 9371981940512506298464) (lf 5436448837) (lf 5436448837)) (node (lf 7315497005) (lf 1153025968144105492) (lf 7315497005) (lf 7315497005)) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 95666571755566) (lf 1597573) (lf 1597573)) (node (lf 11745452195) (lf 117653784674358) (lf 11745452195) (lf 11745452195)) (node (lf 12322920481182758551566) (lf 139646433427568) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17114718383) (lf 7010483408616565243930) (lf 17114718383) (lf 17114718383))) (node (node (lf 7453250302387237781643) (lf 1008922871206674439) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 797232803100295312) (lf 1135009369000984634) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1761367) (lf 1022435873004388378) (lf 1761367) (lf 1761367)) (node (lf 13872496543862660726840) (lf 1153035864956862502) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1677910037) (lf 918828887084285996) (lf 1677910037) (lf 1677910037)) (node (lf 68723570860077) (lf 7896161339924160348238) (lf 68723570860077) (lf 68723570860077)) (node (lf 17114603735) (lf 140752723673156) (lf 17114603735) (lf 17114603735)) (lf 3277079)) (node (node (lf 1564815) (lf 95665028251694) (lf 1564815) (lf 1564815)) (node (lf 98530627489893313900199942) (lf 1008923970718351446) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738633) (lf 6493947546356924235790) (lf 66527500738633) (lf 66527500738633)) (lf 3318163))) (node (node (node (lf 565253) (lf 112159112134710) (lf 565253) (lf 565253)) (node (lf 103915728511147) (lf 1144039658134208566) (lf 103915728511147) (lf 103915728511147)) (node (lf 62128917192783) (lf 1022435872064864268) (lf 62128917192783) (lf 62128917192783)) (node (lf 679987) (lf 7969849208440028119066) (lf 679987) (lf 679987))) (node (node (lf 9961593105863866925062) (lf 117656804786262) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12685041813) (lf 1144016568390123578) (lf 12685041813) (lf 12685041813)) (node (lf 16577650839) (lf 1022408385884373028) (lf 16577650839) (lf 16577650839)) (node (lf 1153060609606910140) (lf 1153040263674527792) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14563877013) (lf 7600977387255553949740) (lf 14563877013) (lf 14563877013)) (node (lf 8523341879) (lf 113257214591054) (lf 8523341879) (lf 8523341879)) (node (lf 17248821465) (lf 5682263784414951669772) (lf 17248821465) (lf 17248821465)) (lf 3457327)) (node (node (lf 88255274378863047984037892) (lf 8265060175009817395246) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973286981) (lf 1135024762164019286) (lf 5973286981) (lf 5973286981)) (node (lf 909355) (lf 6789077440436839301140) (lf 909355) (lf 909355)) (lf 3408241))) (node (node (node (lf 598023) (lf 1008908580038639674) (lf 598023) (lf 598023)) (node (lf 8707709976289488486540) (lf 918836586618650682) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1008921229187940496) (lf 1022405086275698708) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007157) (lf 8560118000500578123808) (lf 2007157) (lf 2007157))) (node (node (lf 10805715087) (lf 1035953267681312868) (lf 10805715087) (lf 10805715087)) (node (lf 34638307680279) (lf 954875279242330188) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311441764553) (lf 140752723427366) (lf 119311441764553) (lf 119311441764553)) (node (lf 17249059068) (lf 7969930291925018607676) (lf 17249059068) (lf 17249059068))) (node (node (lf 221205) (lf 8412670155297269645356) (lf 221205) (lf 221205)) (node (lf 4228259873) (lf 8412679184486756958292) (lf 4228259873) (lf 4228259873)) (node (lf 1876069) (lf 6789122472035066576908) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 1035920284480454790) (lf 1144009971320176686) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302231115) (lf 138546787516506) (lf 5302231115) (lf 5302231115)) (node (lf 2056363) (lf 7969786154746709934100) (lf 2056363) (lf 2056363)) (lf 3391869))) (node (node (node (lf 1646737) (lf 1026932874287022156) (lf 1646737) (lf 1646737)) (node (lf 7010555477762724118670) (lf 954865383637680186) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48933972254741) (lf 1022418280549646358) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147479) (lf 7674692301558441803812) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403111059) (lf 1144040758250029158) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124558541550600218) (lf 8412724216084984234060) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389353557) (lf 1044959920468590648) (lf 8389353557) (lf 8389353557)) (lf 3326217)) (node (node (lf 10805797007) (lf 1008900882584829996) (lf 10805797007) (lf 10805797007)) (node (lf 1613893) (lf 9298167936022699835476) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 7010591487311040937996) (lf 131407277777095) (lf 131407277777095)) (lf 3178833)) (node (node (lf 12416524455) (lf 1035930175722176566) (lf 12416524455) (lf 12416524455)) (node (lf 114912724082829) (lf 1135030259722158176) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484301) (lf 1153049057888632852) (lf 16980484301) (lf 16980484301)) (lf 125353386082309))))) (node (node (node (node (node (lf 548869) (lf 783720902222528556) (lf 548869) (lf 548869)) (node (lf 12416589993) (lf 112156226453558) (lf 12416589993) (lf 12416589993)) (node (lf 130305886822541) (lf 9371981942711529554020) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211023) (lf 7674674279463350894614) (lf 7584211023) (lf 7584211023))) (node (node (lf 1006739467) (lf 1135019265209892940) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 8412679170193105797178) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 117112149942421) (lf 1022435872735952918) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798679) (lf 8560081975002093977638) (lf 7986798679) (lf 7986798679))) (node (node (lf 7748434236364146507923) (lf 139646903238776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399583387) (lf 9371954907919625748556) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510256205) (lf 1022425979681292348) (lf 6510256205) (lf 6510256205)) (lf 3244303)) (node (node (lf 1319063) (lf 9298185928430976794668) (lf 1319063) (lf 1319063)) (node (lf 125907840311491) (lf 9298185950421209350228) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394310) (lf 1153024868095590412) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359063))) (node (node (node (lf 1204363) (lf 963865986829303854) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 123151745499190) (lf 1417261) (lf 1417261)) (node (lf 114912858267791) (lf 1022399588180606988) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510992432) (lf 7010555466210603302938) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 112711552868493) (lf 116557158940756) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318323159184) (lf 1008908579166224442) (lf 97318323159184) (lf 97318323159184)) (node (lf 12618104419557713788950) (lf 1022413883174158368) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1007675) (lf 1153022671488221232) (lf 1007675) (lf 1007675))) (node (node (lf 3825410069) (lf 7527109346167288709164) (lf 3825410069) (lf 3825410069)) (node (lf 8389107757) (lf 9298113889528636407886) (lf 8389107757) (lf 8389107757)) (node (lf 17114521807) (lf 1022435876628267088) (lf 17114521807) (lf 17114521807)) (lf 3195173)) (node (node (lf 794657) (lf 7600896323561772761134) (lf 794657) (lf 794657)) (node (lf 7896134315035445444742) (lf 8412724221582542372950) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108541542600) (lf 6936768483318561112078) (lf 128108541542600) (lf 128108541542600)) (lf 3359079))) (node (node (node (lf 1105927) (lf 125353251864630) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 138546787516470) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901283135817486237712) (lf 1022413881966198798) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007219) (lf 6789194540624220913696) (lf 2007219) (lf 2007219))) (node (node (lf 1140973581) (lf 8926396506) (lf 1140973581) (lf 1140973581)) (node (lf 16443187349) (lf 927853679464792140) (lf 16443187349) (lf 16443187349)) (node (lf 66526426882133) (lf 1044959919126413348) (lf 66526426882133) (lf 66526426882133)) (node (lf 1720444884832141374) (lf 1153024871048380472) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 6107127827) (lf 918828890037256236) (lf 6107127827) (lf 6107127827)) (node (lf 69823216672815) (lf 1008919573745631310) (lf 69823216672815) (lf 69823216672815)) (node (lf 141302345441489) (lf 1153002877862707212) (lf 141302345441489) (lf 141302345441489)) (lf 3473719)) (node (node (lf 15369347237) (lf 8265096203806836424750) (lf 15369347237) (lf 15369347237)) (node (lf 13490512069) (lf 123152819290202) (lf 13490512069) (lf 13490512069)) (node (lf 1958125) (lf 8559982885914686996500) (lf 1958125) (lf 1958125)) (lf 3359091))) (node (node (node (lf 79791760605869320014184452) (lf 102262634921989) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941189316623) (lf 8265069188806141919290) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430150867) (lf 1022424877485293588) (lf 14430150867) (lf 14430150867)) (node (lf 8389566549) (lf 8560136014899087638560) (lf 8389566549) (lf 8389566549))) (node (node (lf 14026940557) (lf 125352379449351) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730988573316399126) (lf 8486466156383682871372) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8265118743802991411352) (lf 1022425978875985968) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3195139) (lf 1153030369009254462) (lf 3195139) (lf 3195139))) (node (node (lf 4093911061) (lf 963864886311043116) (lf 4093911061) (lf 4093911061)) (node (lf 1441185969646010416) (lf 9371909876321398472788) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 128108474179749) (lf 8560009903114404757516) (lf 128108474179749) (lf 128108474179749)) (lf 3522881)) (node (node (lf 3288670247) (lf 1135002771931398190) (lf 3288670247) (lf 3288670247)) (node (lf 13758980235) (lf 8486529217773582450784) (lf 13758980235) (lf 13758980235)) (node (lf 8389533805) (lf 7674674278363839266836) (lf 8389533805) (lf 8389533805)) (lf 3539325)))) (node (node (node (node (lf 548875) (lf 954857687928700972) (lf 548875) (lf 548875)) (node (lf 3154485291) (lf 1008919572671742006) (lf 3154485291) (lf 3154485291)) (node (lf 1062963875027697804) (lf 1144039658134372452) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7449927727) (lf 7674701301061115166742) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476770955) (lf 113258624057422) (lf 11476770955) (lf 11476770955)) (node (lf 3288719377) (lf 9298122885732774887482) (lf 3288719377) (lf 3288719377)) (node (lf 134704470204565) (lf 1022407285701640218) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783959) (lf 8560118003799113007142) (lf 17114783959) (lf 17114783959))) (node (node (lf 14295441557) (lf 7600842279266732589100) (lf 14295441557) (lf 14295441557)) (node (lf 9224218816401005428890) (lf 1035940071998275660) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 794701) (lf 1022424880303865918) (lf 794701) (lf 794701)) (lf 3227925)) (node (node (lf 12819062935) (lf 94566053969964) (lf 12819062935) (lf 12819062935)) (node (lf 125908377247941) (lf 9371981933915436531796) (lf 125908377247941) (lf 125908377247941)) (node (lf 1908841) (lf 1153035863212032012) (lf 1908841) (lf 1908841)) (lf 3277145))) (node (node (node (lf 1597587) (lf 95666438012974) (lf 1597587) (lf 1597587)) (node (lf 33538393350157) (lf 1035951066443415606) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893198023) (lf 1022408384273760268) (lf 13893198023) (lf 13893198023)) (node (lf 958563) (lf 6936804518712649908250) (lf 958563) (lf 958563))) (node (node (lf 918828891447050372) (lf 1144030862041055237) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1532083) (lf 9371972912422530613306) (lf 1532083) (lf 1532083)) (node (lf 14564384919) (lf 1022424878290599968) (lf 14564384919) (lf 14564384919)) (node (lf 2072701) (lf 1153024870511509552) (lf 2072701) (lf 2072701))) (node (node (lf 5973155865) (lf 8264979109117012951084) (lf 5973155865) (lf 5973155865)) (node (lf 16980091053) (lf 8412679181188222074958) (lf 16980091053) (lf 16980091053)) (node (lf 139653010866382) (lf 140752723837016) (lf 139653010866382) (lf 139653010866382)) (lf 3211559)) (node (node (lf 11208532131) (lf 8412553062806469427246) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 8486529212276024311894) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108541313192) (lf 1153024868229808142) (lf 128108541313192) (lf 128108541313192)) (lf 3539303))) (node (node (node (lf 581639) (lf 8926462006) (lf 581639) (lf 581639)) (node (lf 130304007577741) (lf 7600977394952135344186) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085556937) (lf 1022431474152505358) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056419) (lf 7969786161343779700768) (lf 2056419) (lf 2056419))) (node (node (lf 2214731789) (lf 1035951068658057312) (lf 2214731789) (lf 2214731789)) (node (lf 1098981675520901268) (lf 9298086866831360507980) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 66526963769429) (lf 1022420480646676518) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249067199) (lf 1153029269094957112) (lf 17249067199) (lf 17249067199))) (node (node (lf 102264984453258) (lf 927836087278747692) (lf 102264984453258) (lf 102264984453258)) (node (lf 17114325167) (lf 113257751642190) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214162190496) (lf 6493947545257412608012) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3309881)) (node (node (lf 88858040197222780681601030) (lf 8265105211006091182126) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399365) (lf 1035953265466703962) (lf 14027399365) (lf 14027399365)) (node (lf 1941675) (lf 6936696429023057936404) (lf 1941675) (lf 1941675)) (lf 3408249))) (node (node (node (lf 1646727) (lf 1144016568860000314) (lf 1646727) (lf 1646727)) (node (lf 91277957943850287122169870) (lf 9298086856935755857978) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134419) (lf 1044959918052671508) (lf 14430134419) (lf 14430134419)) (node (lf 2072821) (lf 7674728328156437577760) (lf 2072821) (lf 2072821))) (node (node (lf 1204243) (lf 1144039658738401380) (lf 1204243) (lf 1204243)) (node (lf 8120639543) (lf 9371909871923351961676) (lf 8120639543) (lf 8120639543)) (node (lf 1008925627771322520) (lf 140752723509296) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3547567) (lf 1153049060707205182) (lf 3547567) (lf 3547567))) (node (node (lf 499745) (lf 1026915279752085548) (lf 499745) (lf 499745)) (node (lf 1597507) (lf 116556286345300) (lf 1597507) (lf 1597507)) (node (lf 9003056068993060733092) (lf 6936768482219049484300) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3260741)) (node (node (lf 3825541157) (lf 9372080992216517935150) (lf 3825541157) (lf 3825541157)) (node (lf 1679437) (lf 9371972933313251541088) (lf 1679437) (lf 1679437)) (node (lf 7315693613) (lf 1153024868632461332) (lf 7315693613) (lf 7315693613)) (lf 3441023)))) (node (node (node (node (lf 1138821) (lf 94566926450732) (lf 1138821) (lf 1138821)) (node (lf 11611234467) (lf 1008922871206674486) (lf 11611234467) (lf 11611234467)) (node (lf 44535523139599) (lf 1144040757646000230) (lf 44535523139599) (lf 44535523139599)) (node (lf 17114718439) (lf 6493974574551758274586) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624270987) (lf 963886877550231636) (lf 13624270987) (lf 13624270987)) (node (lf 7583703081) (lf 1035930175722438714) (lf 7583703081) (lf 7583703081)) (node (lf 9002984002601856041108) (lf 1022424877887946778) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13872496543863466164312) (lf 7674701309857208188966) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 84023517546404981246148614) (lf 9297942734051098345516) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 499771) (lf 1144026463994773580) (lf 499771) (lf 499771)) (node (lf 1024085) (lf 1022431477776384068) (lf 1024085) (lf 1024085)) (lf 3162391)) (node (node (lf 1564827) (lf 9372080991117006307372) (lf 1564827) (lf 1564827)) (node (lf 8412670172895966150788) (lf 1135023662652391508) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642343) (lf 7969660050658608447502) (lf 66528037642343) (lf 66528037642343)) (lf 3473755))) (node (node (node (lf 106501) (lf 1144009971790233646) (lf 106501) (lf 106501)) (node (lf 90673421238057828838834188) (lf 1144037459110920246) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1712209) (lf 1022424876948422668) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 7674692296060883664922) (lf 974931) (lf 974931))) (node (node (lf 9961448974183116652550) (lf 117656804606038) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12550824083) (lf 9371981919621785370682) (lf 12550824083) (lf 12550824083)) (node (lf 118211661586583) (lf 1044959918857977888) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609606975724) (lf 1153030368069730352) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14563877015) (lf 837764096744439852) (lf 14563877015) (lf 14563877015)) (node (lf 4228341807) (lf 9298122896727891165262) (lf 4228341807) (lf 4228341807)) (node (lf 6510223393) (lf 7010402336126691033100) (lf 6510223393) (lf 6510223393)) (lf 3375405)) (node (node (lf 8338730055520019054755) (lf 9371783754641110941742) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286983) (lf 117655798153302) (lf 5973286983) (lf 5973286983)) (node (lf 893003) (lf 1153035863346249742) (lf 893003) (lf 893003)) (lf 3457387))) (node (node (node (lf 1630343) (lf 918836587491065914) (lf 1630343) (lf 1630343)) (node (lf 6936768500368374268044) (lf 8265060181606887161914) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 941365585509941392) (lf 140754333843470) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1859763) (lf 7010591498306157215776) (lf 1859763) (lf 1859763))) (node (node (lf 5436088337) (lf 1135030259721961477) (lf 5436088337) (lf 5436088337)) (node (lf 34638441930791) (lf 8265096220299510841420) (lf 34638441930791) (lf 34638441930791)) (node (lf 103972048137830297584074776) (lf 1022431475763118118) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 9445881521099734106302) (lf 7674701321951836094524) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 270363) (lf 7896161321232462676012) (lf 270363) (lf 270363)) (node (lf 4228358177) (lf 9372081009808703979598) (lf 4228358177) (lf 4228358177)) (node (lf 1892579) (lf 8559982881516640485388) (lf 1892579) (lf 1892579)) (lf 3473723)) (node (node (lf 127005338427555) (lf 95665028546606) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638077641) (lf 1144039658134208602) (lf 15638077641) (lf 15638077641)) (node (lf 1859787) (lf 6789194534027151147028) (lf 1859787) (lf 1859787)) (lf 3187075))) (node (node (node (lf 1646725) (lf 963882479503720524) (lf 1646725) (lf 1646725)) (node (lf 131403519221927) (lf 8265096210403906191418) (lf 131403519221927) (lf 131403519221927)) (node (lf 48933972369429) (lf 1022407285433204758) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023543) (lf 1153049058693939232) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 126452897874022) (lf 10403094675) (lf 10403094675)) (node (lf 34638710399003) (lf 112158239834188) (lf 34638710399003) (lf 34638710399003)) (node (lf 8389402715) (lf 1022424879901212728) (lf 8389402715) (lf 8389402715)) (node (lf 3227913) (lf 1153040265822011472) (lf 3227913) (lf 3227913))) (node (node (lf 499725) (lf 1144008871808548908) (lf 499725) (lf 499725)) (node (lf 13624729795) (lf 8486511196778003169364) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 8560081960708442816524) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3293511)) (node (node (lf 7046897705) (lf 102260621656118) (lf 7046897705) (lf 7046897705)) (node (lf 44535388872717) (lf 123153356292192) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484325) (lf 1153035863748902932) (lf 16980484325) (lf 16980484325)) (lf 9060139013)))) (node (node (node (node (lf 1138823) (lf 837765197128482862) (lf 1138823) (lf 1138823)) (node (lf 12550791339) (lf 1008923970718318646) (lf 12550791339) (lf 12550791339)) (node (lf 114912858300615) (lf 1144052852273938544) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040714415) (lf 8560009910810986151962) (lf 16040714415) (lf 16040714415))) (node (node (lf 1155085) (lf 1008922873824018516) (lf 1155085) (lf 1155085)) (node (lf 97318457409704) (lf 1144016568389943354) (lf 97318457409704) (lf 97318457409704)) (node (lf 48934106587159) (lf 1044959918455324698) (lf 48934106587159) (lf 48934106587159)) (node (lf 13872496542763149099064) (lf 6936804530807277813808) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 2214797335) (lf 94564040228908) (lf 2214797335) (lf 2214797335)) (node (lf 8389107771) (lf 954876376740692046) (lf 8389107771) (lf 8389107771)) (node (lf 1843415) (lf 1022431477910601798) (lf 1843415) (lf 1843415)) (lf 3293463)) (node (node (lf 855771900466610318) (lf 95665565122606) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 98531217785703672605851654) (lf 117655261102166) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738601) (lf 7969687072256372719630) (lf 66527500738601) (lf 66527500738601)) (lf 3514795))) (node (node (node (lf 1155205) (lf 116557158711350) (lf 1155205) (lf 1155205)) (node (lf 97318390292621) (lf 126451354222646) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843434513) (lf 1044959917515800588) (lf 62127843434513) (lf 62127843434513)) (node (lf 111830139851395718072385586) (lf 1153025968546758682) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11745222795) (lf 117656670634070) (lf 11745222795) (lf 11745222795)) (node (lf 12685090981) (lf 1135009369001230394) (lf 12685090981) (lf 12685090981)) (node (lf 135804116066455) (lf 1022418281489170468) (lf 135804116066455) (lf 135804116066455)) (node (lf 1139548161054703804) (lf 1153049059767681072) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12416458905) (lf 918828888023990316) (lf 12416458905) (lf 12416458905)) (node (lf 8523341871) (lf 113257751461966) (lf 8523341871) (lf 8523341871)) (node (lf 15101272225) (lf 5903624713299868942348) (lf 15101272225) (lf 15101272225)) (lf 3522863)) (node (node (lf 10773348921001831055364) (lf 927837186790375470) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7047028805) (lf 1144031961552978006) (lf 7047028805) (lf 7047028805)) (node (lf 811083) (lf 5903651739295679725588) (lf 811083) (lf 811083)) (lf 3441009))) (node (node (node (lf 204817) (lf 1008908580172857402) (lf 204817) (lf 204817)) (node (lf 8707709974640019669132) (lf 9371864826031473524794) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 1022407285298987028) (lf 1728595) (lf 1728595)) (node (lf 8389599349) (lf 1153022670414479392) (lf 8389599349) (lf 8389599349))) (node (node (lf 11879456911) (lf 125353251962980) (lf 11879456911) (lf 11879456911)) (node (lf 34638307581975) (lf 9298113888429124780108) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441764505) (lf 1022418282294476848) (lf 119311441764505) (lf 119311441764505)) (node (lf 141304291885280) (lf 1153035866433257532) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 4093861901) (lf 954857687056285740) (lf 4093861901) (lf 4093861901)) (node (lf 4094107697) (lf 8486466160781729382484) (lf 4094107697) (lf 4094107697)) (node (lf 57731139018789) (lf 6936696424625011425292) (lf 57731139018789) (lf 57731139018789)) (lf 3375425)) (node (node (lf 1035923583082487942) (lf 1008901981559586862) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6107537483) (lf 139646433362010) (lf 6107537483) (lf 6107537483)) (node (lf 1663147) (lf 8560081965106489327636) (lf 1663147) (lf 1663147)) (lf 3416479))) (node (node (node (lf 1384601) (lf 1035940073541779532) (lf 1384601) (lf 1384601)) (node (lf 8781505959783715651750) (lf 9298113878533520130106) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5704818709) (lf 1022420479572934678) (lf 5704818709) (lf 5704818709)) (node (lf 8121147447) (lf 1153024869706203172) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 138547391594608) (lf 12013723795) (lf 12013723795)) (node (lf 94905178115550791936065562) (lf 8486511192379956658252) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 745557) (lf 140752723574840) (lf 745557) (lf 745557)) (lf 3195149)) (node (node (lf 12819112091) (lf 9298167914032467279916) (lf 12819112091) (lf 12819112091)) (node (lf 55531042086981) (lf 9371954912317672259668) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777063) (lf 1153022669072302092) (lf 131407277777063) (lf 131407277777063)) (lf 3211601)) (node (node (lf 15637749927) (lf 102262098051126) (lf 15637749927) (lf 15637749927)) (node (lf 112713566560397) (lf 1144037459111116896) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484269) (lf 7674593214670058078230) (lf 16980484269) (lf 16980484269)) (lf 126452897726469))))) (node (node (node (node (node (lf 155655) (lf 94566925910060) (lf 155655) (lf 155655)) (node (lf 15637815465) (lf 1008918473160097846) (lf 15637815465) (lf 15637815465)) (node (lf 1062963875027697860) (lf 125352379547748) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7584210991) (lf 1153022669743390742) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812062219) (lf 954876379626373198) (lf 1812062219) (lf 1812062219)) (node (lf 1450033) (lf 8486466146488078221370) (lf 1450033) (lf 1450033)) (node (lf 134704738771141) (lf 1044959918186889238) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986798647) (lf 1153018272770555942) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 1144052852877934716) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 8486529206778466173004) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389402709) (lf 1022431477239513148) (lf 8389402709) (lf 8389402709)) (lf 3260687)) (node (node (lf 12819112079) (lf 9371972904725949218860) (lf 12819112079) (lf 12819112079)) (node (lf 125908377182403) (lf 9371972926716181774420) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870068535266394278) (lf 7674701295563557027852) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424599))) (node (node (node (lf 1335435) (lf 95666437832750) (lf 1335435) (lf 1335435)) (node (lf 26941055131685) (lf 7516930102) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 1022401787203895308) (lf 16040730831) (lf 16040730831)) (node (lf 111225344864161882050265136) (lf 7674638252865355120666) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 774698310208405636) (lf 116557159006292) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466419) (lf 9298167921729048674362) (lf 1466419) (lf 1466419)) (node (lf 14564384979) (lf 1022418281220735008) (lf 14564384979) (lf 14564384979)) (node (lf 2072827) (lf 7010609521500759752752) (lf 2072827) (lf 2072827))) (node (node (lf 5972893717) (lf 7600896322462261133356) (lf 5972893717) (lf 5972893717)) (node (lf 12685107373) (lf 9371900865823608832078) (lf 12685107373) (lf 12685107373)) (node (lf 1761487) (lf 1044959922079203408) (lf 1761487) (lf 1761487)) (lf 3227941)) (node (node (lf 123156108083344) (lf 7822257252446690033710) (lf 123156108083344) (lf 123156108083344)) (node (lf 8486430125394151096454) (lf 8486511197877514797142) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108541542568) (lf 1153018271159943182) (lf 128108541542568) (lf 128108541542568)) (lf 3408231))) (node (node (node (lf 122887) (lf 126452763508790) (lf 122887) (lf 122887)) (node (lf 130304007577765) (lf 139646433361974) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553901350691461164236816) (lf 1022418280012775438) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2023651) (lf 6936768493214165762080) (lf 2023651) (lf 2023651))) (node (node (lf 2214731791) (lf 8926462042) (lf 2214731791) (lf 2214731791)) (node (lf 12684927125) (lf 8265069198701746569292) (lf 12684927125) (lf 12684927125)) (node (lf 53332287348809) (lf 140752723410980) (lf 53332287348809) (lf 53332287348809)) (node (lf 1720444884832075838) (lf 7674701319752812838968) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 6107389979) (lf 9298077842039919706156) (lf 6107389979) (lf 6107389979)) (node (lf 12819325103) (lf 1008919574282502222) (lf 12819325103) (lf 12819325103)) (node (lf 123709622460577) (lf 6936651388628737638412) (lf 123709622460577) (lf 123709622460577)) (lf 3522871)) (node (node (lf 8412490009117514285188) (lf 9298113871936450363438) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027399367) (lf 123153356161114) (lf 14027399367) (lf 14027399367)) (node (lf 1941731) (lf 1153006176934510612) (lf 1941731) (lf 1941731)) (lf 3424627))) (node (node (node (lf 1187975) (lf 102263507845178) (lf 1187975) (lf 1187975)) (node (lf 34637904994319) (lf 8486430117691059191866) (lf 34637904994319) (lf 34637904994319)) (node (lf 14295916739) (lf 1022425976996937748) (lf 14295916739) (lf 14295916739)) (node (lf 7852564565) (lf 1153024869437767712) (lf 7852564565) (lf 7852564565))) (node (node (lf 11879587985) (lf 125353386246244) (lf 11879587985) (lf 11879587985)) (node (lf 1515577) (lf 963882477960216652) (lf 1515577) (lf 1515577)) (node (lf 1008925627905638552) (lf 1022431476434206768) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3326211) (lf 7969930293024530235454) (lf 3326211) (lf 3326211))) (node (node (lf 270357) (lf 9298122878036193493036) (lf 270357) (lf 270357)) (node (lf 1441185969646010400) (lf 1008922871206723668) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 9003074085041039229124) (lf 1153009474932572172) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3547567)) (node (node (lf 3825541159) (lf 1144009971320356910) (lf 3825541159) (lf 3825541159)) (node (lf 13893198019) (lf 1026943867859796064) (lf 13893198019) (lf 13893198019)) (node (lf 7584194637) (lf 1153022669609173012) (lf 7584194637) (lf 7584194637)) (lf 3359103)))) (node (node (node (node (lf 286739) (lf 1026915281966759980) (lf 286739) (lf 286739)) (node (lf 3959791659) (lf 1135020364117164086) (lf 3959791659) (lf 3959791659)) (node (lf 1062962225558880396) (lf 9372081021903331885156) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523735119) (lf 1153025968278323222) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624254603) (lf 113258758275150) (lf 13624254603) (lf 13624254603)) (node (lf 7583703087) (lf 9371909862027747311674) (lf 7583703087) (lf 7583703087)) (node (lf 1098997070630109380) (lf 1022413882771505178) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16577781975) (lf 1153022670817132582) (lf 16577781975) (lf 16577781975))) (node (node (lf 954846693886673028) (lf 783720899202629676) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227823600260169882) (lf 1035940072535146572) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1024097) (lf 1044959920871243838) (lf 1024097) (lf 1024097)) (lf 3277077)) (node (node (lf 1269911) (lf 1135001672419770412) (lf 1269911) (lf 1269911)) (node (lf 7822338331541218279556) (lf 116556286525524) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129454243941) (lf 1153040261258608652) (lf 62129454243941) (lf 62129454243941)) (lf 3342681))) (node (node (node (lf 1597603) (lf 95666572230702) (lf 1597603) (lf 1597603)) (node (lf 90671650296583557193433100) (lf 123152819290166) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13893197967) (lf 1022413881831981068) (lf 13893197967) (lf 13893197967)) (node (lf 958547) (lf 7010591495007622332442) (lf 958547) (lf 958547))) (node (node (lf 918828891648401540) (lf 1144030862511161428) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1466531) (lf 1035930176393625658) (lf 1466531) (lf 1466531)) (node (lf 119311441649815) (lf 1022425977802244128) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088513050675347516) (lf 8560145030894435418160) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10268893333) (lf 8412553061706957799468) (lf 10268893333) (lf 10268893333)) (node (lf 138551150198956) (lf 8486466157483194499150) (lf 138551150198956) (lf 138551150198956)) (node (lf 1843297) (lf 140753059471464) (lf 1843297) (lf 1843297)) (lf 3227943)) (node (node (lf 11476967587) (lf 837765195719196718) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 1026938370838528086) (lf 1646665) (lf 1646665)) (node (lf 128108407095464) (lf 1153025967741452302) (lf 128108407095464) (lf 128108407095464)) (lf 3342697))) (node (node (node (lf 1171591) (lf 138547391594550) (lf 1171591) (lf 1171591)) (node (lf 103915460010125) (lf 7822338323837052616762) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085556881) (lf 1022435872199081998) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056403) (lf 8560081971703559094304) (lf 2056403) (lf 2056403))) (node (node (lf 3288473613) (lf 123153356161029) (lf 3288473613) (lf 3288473613)) (node (lf 1098979476094877844) (lf 9371873843126332932172) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 66526426865737) (lf 1022421580158320678) (lf 66526426865737) (lf 66526426865737)) (node (lf 17114783983) (lf 1153035866164822072) (lf 17114783983) (lf 17114783983))) (node (node (lf 2214813717) (lf 8265069181109560524844) (lf 2214813717) (lf 2214813717)) (node (lf 139650796044462) (lf 1135020364117442638) (lf 139650796044462) (lf 139650796044462)) (node (lf 827491) (lf 6789095450437302304780) (lf 827491) (lf 827491)) (lf 3359035)) (node (node (lf 88859811084653856798556166) (lf 9298122879135705120814) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270277) (lf 125351842578522) (lf 14564270277) (lf 14564270277)) (node (lf 1958115) (lf 7674566191972782178324) (lf 1958115) (lf 1958115)) (lf 3424633))) (node (node (node (lf 1187973) (lf 927853682484691020) (lf 1187973) (lf 1187973)) (node (lf 97318524510351) (lf 9371873833230728282170) (lf 97318524510351) (lf 97318524510351)) (node (lf 963886882651390098) (lf 140752723279892) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16443547861) (lf 1153030366995988512) (lf 16443547861) (lf 16443547861))) (node (node (lf 1543675923) (lf 126452763590758) (lf 1543675923) (lf 1543675923)) (node (lf 11511308765289750265880) (lf 1008918473160212556) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12765696388194831515674) (lf 140754334122032) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3383707) (lf 8560262135479863541828) (lf 3383707) (lf 3383707))) (node (node (lf 4093812749) (lf 94565516918828) (lf 4093812749) (lf 4093812749)) (node (lf 4765294659) (lf 1135023662652145748) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 7010555458514021908492) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342661)) (node (node (lf 7046766629) (lf 918836583665713206) (lf 7046766629) (lf 7046766629)) (node (lf 44535388921869) (lf 1035951067114553440) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389501005) (lf 7674701299961603538964) (lf 8389501005) (lf 8389501005)) (lf 3473791)))) (node (node (node (node (lf 1204357) (lf 1144008871808172037) (lf 1204357) (lf 1204357)) (node (lf 12550774955) (lf 1135023662652096566) (lf 12550774955) (lf 12550774955)) (node (lf 44535523106831) (lf 9372081023002843512934) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911055) (lf 6789122479731647971354) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 1008922871206674437) (lf 11476885643) (lf 11476885643)) (node (lf 91882494582086001678942224) (lf 102262098313274) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1098995421161226388) (lf 1022425977399590938) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13872496543863466164280) (lf 1153025969352065062) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10256777044238889312262) (lf 9371729710346070769708) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 8389107771) (lf 1135019264605880396) (lf 8389107771) (lf 8389107771)) (node (lf 1024077) (lf 1022435875822960708) (lf 1024077) (lf 1024077)) (lf 3211543)) (node (node (lf 12819030159) (lf 837765192095285294) (lf 12819030159) (lf 12819030159)) (node (lf 1630279) (lf 1144030862041350228) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 1153002877996924942) (lf 66527500754985) (lf 66527500754985)) (lf 3490139))) (node (node (node (lf 172037) (lf 1144009971924451374) (lf 172037) (lf 172037)) (node (lf 90673421238059478307602444) (lf 125352379449398) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 53331750412365) (lf 1022425976460066828) (lf 53331750412365) (lf 53331750412365)) (node (lf 974899) (lf 1153024869035114522) (lf 974899) (lf 974899))) (node (node (lf 9961593089371192508422) (lf 1026938369496236039) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12685090995) (lf 102262635364410) (lf 12685090995) (lf 12685090995)) (node (lf 16577650887) (lf 140752723378208) (lf 16577650887) (lf 16577650887)) (node (lf 9445872513900345131196) (lf 7969930285327948841008) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10805780629) (lf 9297996777246626889772) (lf 10805780629) (lf 10805780629)) (node (lf 8523341883) (lf 1008919572671840334) (lf 8523341883) (lf 8523341883)) (node (lf 53332287299617) (lf 7969633027961332547596) (lf 53332287299617) (lf 53332287299617)) (lf 3391789)) (node (node (lf 1351717) (lf 7600977388355065577518) (lf 1351717) (lf 1351717)) (node (lf 7047028807) (lf 1135024762163953750) (lf 7047028807) (lf 7047028807)) (node (lf 892971) (lf 1153040261392826382) (lf 892971) (lf 892971)) (lf 3285391))) (node (node (node (lf 139271) (lf 954865384510095418) (lf 139271) (lf 139271)) (node (lf 8707709976289488486564) (lf 8486421110491804434490) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1008921229322190992) (lf 1022399588717477908) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1728691) (lf 7674674284960909033504) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 1135030259721961479) (lf 5436219409) (lf 5436219409)) (node (lf 34638441930775) (lf 8412670172889455689804) (lf 34638441930775) (lf 34638441930775)) (node (lf 103972048137830297449857048) (lf 1022435873809694758) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 141304359002337) (lf 1153029269363392572) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1812111373) (lf 954857685043019820) (lf 1812111373) (lf 1812111373)) (node (lf 4228325425) (lf 963886874530332756) (lf 4228325425) (lf 4228325425)) (node (lf 1859779) (lf 1153006176397639692) (lf 1859779) (lf 1859779)) (lf 3506491)) (node (node (lf 783718705347707014) (lf 95665565417518) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638143177) (lf 126451354222682) (lf 15638143177) (lf 15638143177)) (node (lf 1859755) (lf 7010555462912068419604) (lf 1859755) (lf 1859755)) (lf 3219847))) (node (node (node (lf 1253521) (lf 112159112249420) (lf 1253521) (lf 1253521)) (node (lf 105015240155279) (lf 8486457139288823463994) (lf 105015240155279) (lf 105015240155279)) (node (lf 5973385285) (lf 1022408384944848918) (lf 5973385285) (lf 5973385285)) (node (lf 8523817079) (lf 6936768495413189017636) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013707411) (lf 1135033558995271782) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665770) (lf 1135019264605634636) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 794715) (lf 1022425979412856888) (lf 794715) (lf 794715)) (lf 3260681)) (node (node (lf 10478020867438598586380) (lf 8412724198492798189612) (lf 10478020867438598586380) (lf 10478020867438598586380)) (node (lf 14161600707) (lf 1008922872280514644) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 1153018271025725452) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342663)) (node (node (lf 11342766245) (lf 1008908577555300406) (lf 11342766245) (lf 11342766245)) (node (lf 5436448781) (lf 1135030259722092640) (lf 5436448781) (lf 5436448781)) (node (lf 15906676941) (lf 8560262109091584475156) (lf 15906676941) (lf 15906676941)) (lf 102263507337223)))) (node (node (node (node (lf 1204359) (lf 918829990421299246) (lf 1204359) (lf 1204359)) (node (lf 11745452171) (lf 117655797940278) (lf 11745452171) (lf 11745452171)) (node (lf 114912858300559) (lf 1144052852273938552) (lf 114912858300559) (lf 114912858300559)) (node (lf 1144045712428351662) (lf 1153009475872096282) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 5167751181) (lf 1026937272199315540) (lf 5167751181) (lf 5167751181)) (node (lf 797232803100295312) (lf 8412724206189379584058) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48934106488855) (lf 140754333941786) (lf 48934106488855) (lf 48934106488855)) (node (lf 1024123) (lf 7010591507102250238000) (lf 1024123) (lf 1024123))) (node (node (lf 3825410071) (lf 1008900880973873196) (lf 3825410071) (lf 3825410071)) (node (lf 499757) (lf 8265096221399022469198) (lf 499757) (lf 499757)) (node (lf 17114603727) (lf 1022435875957178438) (lf 17114603727) (lf 17114603727)) (lf 3326231)) (node (node (lf 1318945) (lf 1135002771930923054) (lf 1318945) (lf 1318945)) (node (lf 98531217821732469624815622) (lf 117655797973078) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642313) (lf 1153009475066789902) (lf 66528037642313) (lf 66528037642313)) (lf 3391845))) (node (node (node (lf 1220741) (lf 117656804573238) (lf 1220741) (lf 1220741)) (node (lf 95119232770189) (lf 126451891093558) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192781) (lf 1022399588314824718) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023669) (lf 1153035864151556122) (lf 2023669) (lf 2023669))) (node (node (lf 13892968591) (lf 1135024762163740677) (lf 13892968591) (lf 13892968591)) (node (lf 12685090965) (lf 1144016568390189114) (lf 12685090965) (lf 12685090965)) (node (lf 9076770979996205891734) (lf 1022420480512458788) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089087) (lf 7010609525898806263864) (lf 2089087) (lf 2089087))) (node (node (lf 14563942553) (lf 8265060173910305767468) (lf 14563942553) (lf 14563942553)) (node (lf 34638576148527) (lf 1135020364117262414) (lf 34638576148527) (lf 34638576148527)) (node (lf 17248821457) (lf 6493920523659648335884) (lf 17248821457) (lf 17248821457)) (lf 3309873)) (node (node (lf 11611185315) (lf 8265069182209072152622) (lf 11611185315) (lf 11611185315)) (node (lf 5973352521) (lf 9372081014206750490710) (lf 5973352521) (lf 5973352521)) (node (lf 811051) (lf 6493947549655459119124) (lf 811051) (lf 811051)) (lf 3457393))) (node (node (node (lf 335889) (lf 1026922978548154426) (lf 335889) (lf 335889)) (node (lf 8707709976289488437388) (lf 7822347331036307374138) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839167571) (lf 1022413882368851988) (lf 5839167571) (lf 5839167571)) (node (lf 8121131109) (lf 7010609512704666730528) (lf 8121131109) (lf 8121131109))) (node (node (lf 14026940559) (lf 125353386180708) (lf 14026940559) (lf 14026940559)) (node (lf 93696104730989123407855654) (lf 963882476483821644) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622493385) (lf 1022420481317765168) (lf 123709622493385) (lf 123709622493385)) (node (lf 141304291885280) (lf 1153040264479834172) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 221197) (lf 9371900847131911159852) (lf 221197) (lf 221197)) (node (lf 4094107681) (lf 963886876006727764) (lf 4094107681) (lf 4094107681)) (node (lf 107598678076773038304280644) (lf 7010483400919983849484) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408193)) (node (node (lf 1035923583015338118) (lf 9298167915131978907694) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107553867) (lf 138546787582042) (lf 6107553867) (lf 6107553867)) (node (lf 9224444023323630321834) (lf 1153018271562596372) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3441021))) (node (node (node (lf 1646745) (lf 112159112429644) (lf 1646745) (lf 1646745)) (node (lf 8781442908838841073806) (lf 9371900854828492554298) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 102762974708232082422267924) (lf 1022424877619511318) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523800679) (lf 1153025969217847332) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161207443) (lf 139646433361925) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124557991190806554) (lf 1008918474234003532) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389353549) (lf 140754334187576) (lf 8389353549) (lf 8389353549)) (lf 3244301)) (node (node (lf 1319067) (lf 9371954890327439704108) (lf 1319067) (lf 1319067)) (node (lf 97926090784102505085681668) (lf 8486529211176512684116) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608413863) (lf 7010609501709550452748) (lf 128108608413863) (lf 128108608413863)) (lf 3244369)) (node (node (lf 11879653541) (lf 102262634922038) (lf 11879653541) (lf 11879653541)) (node (lf 130306155323589) (lf 9372081019704308629600) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906480301) (lf 1153012774138593302) (lf 15906480301) (lf 15906480301)) (lf 9060614149))))) (node (node (node (node (node (lf 155659) (lf 837764097616855084) (lf 155659) (lf 155659)) (node (lf 15637881001) (lf 1026932871938015286) (lf 15637881001) (lf 15637881001)) (node (lf 936861435992506508) (lf 1144039658134306916) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523735143) (lf 7010609507207108591638) (lf 8523735143) (lf 8523735143))) (node (node (lf 9597722763) (lf 963883579015348302) (lf 9597722763) (lf 9597722763)) (node (lf 3288719405) (lf 963872582355566650) (lf 3288719405) (lf 3288719405)) (node (lf 119311307415701) (lf 140752723296278) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986667575) (lf 7010591501604692099110) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981044251920580612) (lf 6862972516317008347180) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227824150620029082) (lf 1026932872743518284) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 794709) (lf 140752723607612) (lf 794709) (lf 794709)) (lf 3326223)) (node (node (lf 1319055) (lf 1035922479812231212) (lf 1319055) (lf 1319055)) (node (lf 117111747322053) (lf 1035944470044786772) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076843046387410583718) (lf 7969849200743446724620) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178841))) (node (node (node (lf 1597579) (lf 1008901983103090734) (lf 1597579) (lf 1597579)) (node (lf 33538393350181) (lf 138546787336246) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027448463) (lf 1022405085738827788) (lf 14027448463) (lf 14027448463)) (node (lf 13577312605488510795824) (lf 7969786158045244817434) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 918813498284261508) (lf 116556286296071) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959873587) (lf 9371954898024021098554) (lf 3959873587) (lf 3959873587)) (node (lf 14564384967) (lf 1022420480244023328) (lf 14564384967) (lf 14564384967)) (node (lf 2089211) (lf 7674692308155511570480) (lf 2089211) (lf 2089211))) (node (node (lf 3825475609) (lf 7896044227642150830124) (lf 3825475609) (lf 3825475609)) (node (lf 16980091067) (lf 963883575995449422) (lf 16980091067) (lf 16980091067)) (node (lf 2089175) (lf 140752723771472) (lf 2089175) (lf 2089175)) (lf 3309861)) (node (node (lf 1335331) (lf 837765194242801710) (lf 1335331) (lf 1335331)) (node (lf 8486466154191170060422) (lf 1008923971792142422) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1049465172316979368) (lf 1153022669206519822) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3424615))) (node (node (node (lf 188423) (lf 8926396470) (lf 188423) (lf 188423)) (node (lf 103915728511117) (lf 139646433427510) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085573325) (lf 1022424877082640398) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023635) (lf 7010555469509138186272) (lf 2023635) (lf 2023635))) (node (node (lf 3288473615) (lf 138547525812314) (lf 3288473615) (lf 3288473615)) (node (lf 846777896962130068) (lf 8412643151291691417676) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 66526963769431) (lf 1022413883576811558) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249067255) (lf 8560145035292481929272) (lf 17249067255) (lf 17249067255))) (node (node (lf 12550627475) (lf 9371864818334892130348) (lf 12550627475) (lf 12550627475)) (node (lf 140200551866543) (lf 9298167932724164952142) (lf 140200551866543) (lf 140200551866543)) (node (lf 141302345441441) (lf 7010438364923710062604) (lf 141302345441441) (lf 141302345441441)) (lf 3178809)) (node (node (lf 1368103) (lf 9371900848231422787630) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 1135030259721961562) (lf 14564270279) (lf 14564270279)) (node (lf 2056429) (lf 6493974571253223391252) (lf 2056429) (lf 2056429)) (lf 3252619))) (node (node (node (lf 1253511) (lf 102262634921991) (lf 1253511) (lf 1253511)) (node (lf 34637770711055) (lf 927843785336537146) (lf 34637770711055) (lf 34637770711055)) (node (lf 14295916691) (lf 1022431474555158548) (lf 14295916691) (lf 14295916691)) (node (lf 16980549861) (lf 7674701306558673305632) (lf 16980549861) (lf 16980549861))) (node (node (lf 14027071633) (lf 1135032459349426276) (lf 14027071633) (lf 14027071633)) (node (lf 3825655849) (lf 963882478497087564) (lf 3825655849) (lf 3825655849)) (node (lf 977398781112287384) (lf 1044959919931719728) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3416479) (lf 1153035866567475262) (lf 3416479) (lf 3416479))) (node (node (lf 4093911053) (lf 9371909854331165917228) (lf 4093911053) (lf 4093911053)) (node (lf 1441185969645944864) (lf 1026937269984641108) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 9003074085041039229092) (lf 7674584201973245181964) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178821)) (node (node (lf 7046766631) (lf 1135002771931463726) (lf 7046766631) (lf 7046766631)) (node (lf 13893197963) (lf 1026943868396666976) (lf 13893197963) (lf 13893197963)) (node (lf 7584194605) (lf 7010609506107596963860) (lf 7584194605) (lf 7584194605)) (lf 3383707)))) (node (node (node (node (lf 548883) (lf 94566926385196) (lf 548883) (lf 548883)) (node (lf 3959808043) (lf 1144027563506122806) (lf 3959808043) (lf 3959808043)) (node (lf 1062963875027648652) (lf 1144040757645934694) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8523735087) (lf 1153030366324899862) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403045515) (lf 113258624122958) (lf 10403045515) (lf 10403045515)) (node (lf 3288702993) (lf 1008908577555562554) (lf 3288702993) (lf 3288702993)) (node (lf 972894631594852500) (lf 1022418280818081818) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 139654554501334) (lf 7010609516003201613862) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 10256632912558071889926) (lf 8264925065921484406828) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1548349) (lf 112158240014412) (lf 1548349) (lf 1548349)) (node (lf 8389304397) (lf 140754334236734) (lf 8389304397) (lf 8389304397)) (lf 3293461)) (node (node (lf 12819062927) (lf 1144008871808729132) (lf 12819062927) (lf 12819062927)) (node (lf 8412634141899923931268) (lf 1135023662652325972) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755045) (lf 1153049057351761932) (lf 66527500755045) (lf 66527500755045)) (lf 3391835))) (node (node (node (lf 7158066364012550996100) (lf 95666438078510) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651620) (lf 123153356161078) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893165199) (lf 1022418279878557708) (lf 13893165199) (lf 13893165199)) (node (lf 958515) (lf 1153022670011826202) (lf 958515) (lf 958515))) (node (node (lf 1171471) (lf 1144030862041055239) (lf 1171471) (lf 1171471)) (node (lf 1466515) (lf 1035930176930496570) (lf 1466515) (lf 1466515)) (node (lf 14430134471) (lf 1022431475360464928) (lf 14430134471) (lf 14430134471)) (node (lf 141304224719037) (lf 1153025970023153712) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10805780631) (lf 8486340038001930223660) (lf 10805780631) (lf 10805780631)) (node (lf 1564735) (lf 963883577471844430) (lf 1564735) (lf 1564735)) (node (lf 6510288977) (lf 6493893502061884063756) (lf 6510288977) (lf 6510288977)) (lf 3260711)) (node (node (lf 11476983971) (lf 837765196256067630) (lf 11476983971) (lf 11476983971)) (node (lf 4899528773) (lf 9298185951520720978006) (lf 4899528773) (lf 4899528773)) (node (lf 893027) (lf 1153029266276384782) (lf 893027) (lf 893027)) (lf 3359083))) (node (node (node (lf 1237127) (lf 139646903238710) (lf 1237127) (lf 1237127)) (node (lf 130303739076749) (lf 7896125300132025040954) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229322191048) (lf 1044959917650018318) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056371) (lf 1153018272367902752) (lf 2056371) (lf 2056371))) (node (node (lf 5435957261) (lf 123154228772960) (lf 5435957261) (lf 5435957261)) (node (lf 1098981675118133396) (lf 7896161338824648720460) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 103971162662587912732344344) (lf 1022424878693253158) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114783935) (lf 1153040264211398712) (lf 17114783935) (lf 17114783935))) (node (node (lf 2214813709) (lf 927836088755142700) (lf 2214813709) (lf 2214813709)) (node (lf 4228358201) (lf 1144027563506401358) (lf 4228358201) (lf 4228358201)) (node (lf 843875) (lf 6936669403027247153164) (lf 843875) (lf 843875)) (lf 3391803)) (node (node (lf 88859811120682653817520134) (lf 1008901980485795886) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638012101) (lf 125352379449434) (lf 15638012101) (lf 15638012101)) (node (lf 1958091) (lf 8560009907512451268628) (lf 1958091) (lf 1958091)) (lf 3449251))) (node (node (node (lf 1253509) (lf 954875280114745420) (lf 1253509) (lf 1253509)) (node (lf 105015240155303) (lf 7896161328929044070458) (lf 105015240155303) (lf 105015240155303)) (node (lf 1744981) (lf 1022401787874983958) (lf 1744981) (lf 1744981)) (node (lf 2007269) (lf 1153035864554209312) (lf 2007269) (lf 2007269))) (node (node (lf 1812127763) (lf 126452897808486) (lf 1812127763) (lf 1812127763)) (node (lf 12416516248) (lf 1026932871938129996) (lf 12416516248) (lf 12416516248)) (node (lf 6510305365) (lf 1022420481854636088) (lf 6510305365) (lf 6510305365)) (node (lf 3178761) (lf 1153035867104346182) (lf 3178761) (lf 3178761))) (node (node (lf 172045) (lf 94566053789740) (lf 172045) (lf 172045)) (node (lf 13356277955) (lf 1144030862041104468) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 7674638245168773726220) (lf 1892455) (lf 1892455)) (lf 3162439)) (node (node (lf 3825606697) (lf 927843783054671926) (lf 3825606697) (lf 3825606697)) (node (lf 5167996941) (lf 9298194964217533874272) (lf 5167996941) (lf 5167996941)) (node (lf 8389500973) (lf 7969849205141493235732) (lf 8389500973) (lf 8389500973)) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 95666437537838) (lf 1335429) (lf 1335429)) (node (lf 11611234443) (lf 1144030862041055286) (lf 11611234443) (lf 11611234443)) (node (lf 12322920481182758551622) (lf 138546787582064) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16040911023) (lf 6936696432321592819738) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 1008922873689800788) (lf 13624369291) (lf 13624369291)) (node (lf 97318524526761) (lf 102262635184186) (lf 97318524526761) (lf 97318524526761)) (node (lf 1098997070629994644) (lf 1022431474957811738) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 13872496543863466033208) (lf 1153030367398641702) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 963853893275631750) (lf 837764092583657516) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094124077) (lf 9372081008709192351820) (lf 4094124077) (lf 4094124077)) (node (lf 15101255887) (lf 1044959921273897028) (lf 15101255887) (lf 15101255887)) (lf 3227927)) (node (node (lf 1237135) (lf 1008901980485500974) (lf 1237135) (lf 1237135)) (node (lf 56630687948871) (lf 9372081013107238862932) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642341) (lf 1153003977508569102) (lf 66528037642341) (lf 66528037642341)) (lf 3539291))) (node (node (node (lf 303109) (lf 102263507337270) (lf 303109) (lf 303109)) (node (lf 97318390292645) (lf 1135032458745249846) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843434573) (lf 1022431474018287628) (lf 62127843434573) (lf 62127843434573)) (node (lf 811059) (lf 7674701303260138422298) (lf 811059) (lf 811059))) (node (node (lf 81605370723237347941498886) (lf 1026938371845161046) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12416606357) (lf 1135009369001164858) (lf 12416606357) (lf 12416606357)) (node (lf 14430036119) (lf 140754333990944) (lf 14430036119) (lf 14430036119)) (node (lf 1153060609606975676) (lf 1153035865627951152) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12416393365) (lf 9371783753541599313964) (lf 12416393365) (lf 12416393365)) (node (lf 4228309039) (lf 1026933971449757774) (lf 4228309039) (lf 4228309039)) (node (lf 15101272273) (lf 1152999579327774732) (lf 15101272273) (lf 15101272273)) (lf 3457325)) (node (node (lf 10773096719422698307588) (lf 7896125293534955274286) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5436416069) (lf 1144031961552912470) (lf 5436416069) (lf 5436416069)) (node (lf 909387) (lf 1153049057485979662) (lf 909387) (lf 909387)) (lf 3375473))) (node (node (node (lf 204807) (lf 102263507599418) (lf 204807) (lf 204807)) (node (lf 8707655931444491223180) (lf 918836586081779770) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008921229322158224) (lf 1022401787740766228) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 9224480056518695862450) (lf 7969822190140798730272) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9731956877) (lf 1135030260460388448) (lf 9731956877) (lf 9731956877)) (node (lf 31339772698647) (lf 8486457149184428113996) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509781) (lf 1044959919260631078) (lf 123709622509781) (lf 123709622509781)) (node (lf 141304291885280) (lf 1153030368875036732) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 4093861909) (lf 8265096202707324796972) (lf 4093861909) (lf 4093861909)) (node (lf 4228325409) (lf 8265105231896812109908) (lf 4228325409) (lf 4228325409)) (node (lf 1859747) (lf 6493974566855176880140) (lf 1859747) (lf 1859747)) (lf 3522875)) (node (node (lf 8486285992611741450374) (lf 1135002771931217966) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 8053981274) (lf 1663051) (lf 1663051)) (node (lf 2056395) (lf 7674638249566820237332) (lf 2056395) (lf 2056395)) (lf 3375485))) (node (node (node (lf 1384593) (lf 1026932874152804428) (lf 1384593) (lf 1384593)) (node (lf 131403519221903) (lf 954865383100809274) (lf 131403519221903) (lf 131403519221903)) (node (lf 5973385237) (lf 1022413882503069718) (lf 5973385237) (lf 5973385237)) (node (lf 8121147495) (lf 1153018272636338212) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 1144040758115811430) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665754) (lf 1144026463994593356) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6107603021) (lf 1022435875017654328) (lf 6107603021) (lf 6107603021)) (lf 3293449)) (node (node (lf 10805797015) (lf 1008900882047959084) (lf 10805797015) (lf 10805797015)) (node (lf 8338874188302428700867) (lf 1008922872817385556) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563297027211302) (lf 6936804511016068513804) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457359)) (node (node (lf 11879653543) (lf 1026922976333217846) (lf 11879653543) (lf 11879653543)) (node (lf 5167947789) (lf 1144037459111051360) (lf 5167947789) (lf 5167947789)) (node (lf 15906676909) (lf 1153040261795479572) (lf 15906676909) (lf 15906676909)) (lf 113258757996549)))) (node (node (node (node (lf 1335431) (lf 927837189810274350) (lf 1335431) (lf 1335431)) (node (lf 12550758563) (lf 1135024762163740726) (lf 12550758563) (lf 12550758563)) (node (lf 14027448519) (lf 1022395190134030348) (lf 14027448519) (lf 14027448519)) (node (lf 62129454063665) (lf 6789194537325686030362) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81000834017446539126980612) (lf 1026937269984591879) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318457409680) (lf 8486511182484352008250) (lf 97318457409680) (lf 97318457409680)) (node (lf 65426915254295) (lf 1022407286104293408) (lf 65426915254295) (lf 65426915254295)) (node (lf 1040507) (lf 7674674293757002055728) (lf 1040507) (lf 1040507))) (node (node (lf 5972893719) (lf 1026915279751790636) (lf 5972893719) (lf 5972893719)) (node (lf 8389107757) (lf 954876378217087054) (lf 8389107757) (lf 8389107757)) (node (lf 1843407) (lf 1044959921408114758) (lf 1843407) (lf 1843407)) (lf 3490077)) (node (node (lf 6509830169) (lf 1144009971319881774) (lf 6509830169) (lf 6509830169)) (node (lf 127008023060679) (lf 1135024762163773526) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807456308923179341512744) (lf 1153011674090078222) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3424613))) (node (node (node (lf 1351813) (lf 8926216246) (lf 1351813) (lf 1351813)) (node (lf 103915460059277) (lf 1144040757645852726) (lf 103915460059277) (lf 103915460059277)) (node (lf 62128917192721) (lf 1022401787338113038) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007267) (lf 1153049058291286042) (lf 2007267) (lf 2007267))) (node (node (lf 7600842263877932630150) (lf 123154362794074) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416491669) (lf 9372080998813587701818) (lf 12416491669) (lf 12416491669)) (node (lf 1777753) (lf 1022424878559035428) (lf 1777753) (lf 1777753)) (node (lf 1720444884832141422) (lf 7674692312553558081592) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 14564139161) (lf 8412634126500250615852) (lf 14564139161) (lf 14564139161)) (node (lf 69823216705591) (lf 8412724217184495861838) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101206689) (lf 6789068428839538032652) (lf 15101206689) (lf 15101206689)) (lf 3408183)) (node (node (lf 15369281699) (lf 9298086850338686091310) (lf 15369281699) (lf 15369281699)) (node (lf 7047094345) (lf 1026943867054456922) (lf 7047094345) (lf 7047094345)) (node (lf 614443) (lf 6789095454835348815892) (lf 614443) (lf 614443)) (lf 3482023))) (node (node (node (lf 598033) (lf 102263507779642) (lf 598033) (lf 598033)) (node (lf 1433647) (lf 7896134307331279798330) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 1022418280415428628) (lf 6107603027) (lf 6107603027)) (node (lf 8121131093) (lf 7674692299359418548256) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805715085) (lf 125352379449349) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407855638) (lf 8265105227498765598796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622493337) (lf 1022421580829409328) (lf 123709622493337) (lf 123709622493337)) (node (lf 17249059040) (lf 1153049060572987452) (lf 17249059040) (lf 17249059040))) (node (node (lf 499739) (lf 963864884297777196) (lf 499739) (lf 499739)) (node (lf 4094042145) (lf 963886876543598676) (lf 4094042145) (lf 4094042145)) (node (lf 107598678076773038304280612) (lf 7231844329804901122060) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440961)) (node (node (lf 1384489) (lf 9371954891426951331886) (lf 1384489) (lf 1384489)) (node (lf 13893214411) (lf 139646433427546) (lf 13893214411) (lf 13893214411)) (node (lf 1941613) (lf 7010591491709087449108) (lf 1941613) (lf 1941613)) (lf 3473789))) (node (node (node (lf 1646761) (lf 112159112495180) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715651726) (lf 963872580879171642) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311307530437) (lf 1022425977131155478) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800663) (lf 6789194543922755797030) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013756563) (lf 139646903238768) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559963) (lf 1008918474770874444) (lf 105016045559963) (lf 105016045559963)) (node (lf 745549) (lf 1022421581634715708) (lf 745549) (lf 745549)) (lf 3162383)) (node (node (lf 10805764239) (lf 1026915280557473836) (lf 10805764239) (lf 10805764239)) (node (lf 97926681115943860034904068) (lf 1026937270790029396) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407143297191) (lf 7674692288364302270476) (lf 131407143297191) (lf 131407143297191)) (lf 3342673)) (node (node (lf 12416524453) (lf 1135009369000722486) (lf 12416524453) (lf 12416524453)) (node (lf 114912724033677) (lf 1035953266674679908) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211047) (lf 6936768487716607623190) (lf 7584211047) (lf 7584211047)) (lf 8926461959))))))
set_option maxRecDepth 524288 in
private def p24243 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d5e3ab87650fe23d423c7c7e90fb61e3c27642f58d460bd217ec6a305f90bde35182f685f71a8c17d44ed8d4213b22afc54d0abd106e029841a84e707dc13946f583ea1bd279ec0511e79029607080a49deb1a9477a42d180a60b427a6c61b1e993f763068f589e731aa479c442b80a610aa799c1f51e653cd60fd8f3483ab01440ea41d980a207620eec05103b90e9e02983a68757014c1d543a580a60e921d1c05307450ea602983a88da71a9c36941db80a2076a0e2c03f03890c36354830c8d6f1a9435b40ab807602aa053c03b014d06ce2ab81b286ef15541bb410d807a043205fc04d017d16262a98588822f013c08b40a9807602a2056c03b0159159e2a885668ad715442b545878aa6161a2c2c5530b09160e2a98582871f01041c7438d80820e321c9c04107250e460208390860b1aa418243078d520c1a184c6a906110c2e354830a8ad315442b4456d8aa215b235cc6a50d711ad635286b48d671a943594fcd8d3a3f323d7c0510f5d3cc60208f309fb7024c2ee498d931a0a341488912931b278c143898c9fb30e9c2aa83750cad3f5e32b81031fa13f562ea8221043e195c234c46908d600ba7e9ce651db614d476e4fd18baa174c04c8f5a9ceb181c2ba441b88360dcc1d24e419cea0d647204fcf809a014413e4fcd8d421a7c5f04fcb9b5a098c74a4fc5827a069256dcfc515b613ec57a4fc982fa152a7e2c51109fe2db2305c54f0c161a147e24fc7841e3f0e1a08fc29f8b07242ba4fc38c1e1d3634e874c9f8319842f486ad8d3a1ab239bc7bf0e6d3efe0aa8c889f7b384c6e381551aad3be677c83649d0f07247434f3f841e3e023a6c6ad1e7e1d323bbc7bf0eed3eee3f1876306c5185634e86150d593ee610683111f013c4e789863a9f6f078466b4fb59e1e1d6a3d0c7bf0f411bfe02287d30dfe02d2379c7c70de6018a7cccf9900c53e760318f9d036d3ece33085e90a9a0b3416581b5061e157c3568d0f8f3e1f3c3ee426f86ae343a0ebc26f03ad3ec63c387138fa61c4a7d7c7a90f253eb620a849d110d208e131849d10451c263ea870899db33f47d68cec9f5313cc7d44fad86c232da7d5cb650a1e2bb27d4c4fd09f22b4a7d3c0ed02213e967d28fa7160213dc5bc4fa789de13c456d4fa5978e2bd42818b6c8e831f3c3a047c58f9e1f1431d4fa38fa61bfa37dc7d50df53e8607280809f3f039c0404f9d8e461bc27cdc4d50af7018c2bd878a9f331bcc3e3877c9f2f1aa41964f95809a0a0a392c7c70e4923ae47488eb01013e4e77c83629f2304fc0404f8f823a04ac251449785f23e24276448f891e190424b4f8d86ea0dbc2464f8b80fa115a77ec6a70c323bf27c4c7570eca1e5a7c3c6a70d12184c3694f858d460cfc7b34f418d4a3d023c2c7cf0f091e56300867f0f293d0e3b287568f531efc3d447e58d460cfc7a1426b850e09aa3a6c7e50e9a1b0634f86c10c6a0bd27c1cf0f0fad3e0635183311e853dfe07484591efb01fc15145778a9e15da7bdc3970ae53de629b848c9eef0c7c14383669eeb15ec0314f73840216aa3a5c7990e951f6623084a28f67180435f45c18f661702373c6e70fb13dc621b86269edf086c2ee4f6d871610127b5c6430caa1242362c69f0d893da63ec87db0eb93d9e34086c289cb19a424844e189c201f4272429f88ca119c017429b853e01dc14d4f658c1e1a7c34083430d810f961f383e5005d185639d869f0cfa181c36043a18aa618541d0868d0b113bf61a386d28f5f154c2ab81d68f2b3bf435f46ed8dda1ebc2e046e98dd21e527b1c7db0f1d0f861f183e1005d115622a878e9ec30a443114f5f8cd2135c2484f5d8f4e1faa7adc5550aae00ba7acc67f0d7d3d5e3ec87db0f713d5677b87b69ea718047a8c69f0d813d3e2a886670be6159a7a6c0bd04360d1413f4f4b843609fa39dcf3f0fc91bae375873a9e930d6c16e47a78f9e1e9a7a3c20f04d13d16105828904d11ec63d885c08aef0e5c2bb4f43854e0bd235fc69f0d7d3d0633486b29e7f1f9c3eb47398f7e1ce279ec1d50c2e076237ac05103aa185c78b457b8f6a1bd2168c36f074909ce028857b04e6075a163c2c70c860b4279dc0e5034903de02881f704de0752052c03b048e029207ac0f701ea195a79cc2ab0609129625284a90cad3cde01e813701013cd62be83c91e5515fe2a9857f0bb93cce0d581c49e6315442aa838e9e5f32b41d88cae885710ac1b983a29e5b18541ef85dc9e5701440ec802d074d12be25a84af0cad3ca61e2841f08ad3c9e02983c901013c96739861f1cdd3c8e12382a29e43154c35386890cad3c7e1268f189e3b3c640538f1b8bfa095278cc03b01491c8e3ea8722802f014400b4f1783ea01440d581d8802f076400b80808edf1f4c3b7444b8896020278ac6a50be6199c35a45bd8fae1bb43a687c305ea16f431d45af8b5e16d431d82f51e271f143e787509e2301d42714f0f8fce1d3222ac6e70fd1113e227807908a93c062f88f009e1b0aac16745658aa21592785c7170f8e1c0a784c7f106ce1d8e375876287070e0c0174f0783863c162a8838b0ad93c0e3f4874f8fb61d3a780c09d04651aee35286ba9dff1a7c307820b0d823bf62e087e90f631f6c3d84efb850e183c19d83630d823be63ad8ef78fce1f9277ac6690d75169603a807b0545168e2d1807f0b49) (q (ReplayFast.packedGroup 6 0x16247f18582a21315b41008564936b10f421c89b48abb19742ae510781be102a882c0e51f89408619c879f05d640843f551038d023d42880c327212543fe2a9868d208143f619386b8a083118c82050fb89da1ba43f78fdca1f31cec35f47bd8a9e1ef287bcff71eae3d82733ce491cce0d5472a50f58b2e1a4a796c5531e593c163368f04a1e70ce47a850f18d2a43be3c687baa1db0a441174f618bce3d821f7c3ef04611bb63768732a1d7180419a8630a1d30bac1988fb921cf3ed41b14f078bfa3c1a872d0d10fd9438e1c585f50ada0b1424a50e1858a123a86fc5e30a020c84356865b13a943761558f0d059204dc08650db838617dc12a479b8f361ee2839d0730fd543662cb855f21aa1a5286bc46309d115762cb855ca1ab1e6c3e550d39dee3d42868c7990c45433e1c58494a04f17dc81350338d5240ca866c0f52185432e08b80fd81fa03ec32b50a987be186c85447078e7a1c1a864c5610dc9431e23c90c581da041a207c5c30b9e1022203c40f0b92101a861c135021943062b881cca17f17dc2b345618e26043a1fec56107fa0e3a85ec5cb0bb6102a85dc029004a052a398c66f0ad91c7639e871c8de311e41b6837c852b1bc43988294a1730cec1998337140142c685885aaa16f03a422c50b581c6115a859c07f216301ec2744bb380f62eca857c10f001a072a856c13b034942ae09e90a512c701e40d2495b8b86173c205495392b6132c263895292b7256c2608962a15317f481b50a78a5a0692388c7590e21429609e84e8a14704fc17750a180fe01dc22b46ff810a1bfa84fc0e5054201ec0d2509d81be3f1284dc3b50de5426603f82a0a12f0da431187990ec142562fd90938cd61aea848c3f908021772242c1eb006e011c08e8f7488ff081c81e430188fe121432b40ff81fe0224180814aa11f158c1c8508d81fe195a0fac1f503a9422e243810ca11301dc2d4508781e60432842c41f096e0e8a841c089014d420637b8720a0ff115c83ec07509d11b0677b8f0f0d8141ee3ae875b0e9e3bdc36046318d4618c42e087530fda1b02318c6310c6e3d4483ccf0305e941de0ff81c4a0eb3dd403187190e7a044c0078398a0e71e3434a507188c211745b6506f8c761f22687cd0f0ab918d631a82f4a0db021405a506b877a3492834c137059d419e68e8cd50ae234a2832c07d00fe0bba82fc07720bd418e09882eea0c3040c017505f80ea0bba82ec07d05dd1f361e187cca0b71e343f55059835206da82bc243038941560138f18a0a73ba476783551d71414610a8308a09f037c056504d81ae02b2825c60f1ea1412621a8ae4a08f07b47ba5045868e086c77e8649061924c6189831d12612ece03a82a088db0dd42364b5da08a2d742658bb2a08b131c2608b8ca087299c21a8a56a08319c432b503f80ea043281ec3d50b5940ee2df82fca073084413f50378422177281ac1c3059d40ce1558fd51e7140c617586969e8b19bc7a2502f9faa0c2a816c66f0ac940ae043802ea05317bc191822ea04f070c2b35025839209a27aecf5d0c150c1e15583068f9f18443e750238b161612783c66d1e0d40863c68696a03f1bcc381501d8bb6096280dc2a705ed40661438362a02f118c248501582760bba809c3810919404603a8458a01f0aac165500d8386402e2fb856ca01301d42755007864e1aea802c311041a0be2801c78d0ea1400610a83049fff0aac32b4ffd842a3ce27fdc08b1e313fe60de82549fef17bc18f86ac9feb162c1ca85829fe712fc349473b8e761ab27f8c36f07453fbe3568f8305ed3fb63098689078e0f542c14feb8c261a242c485831fd307ec2d64fe788c612327f2c38f091939b67378e6d082a36727f1c1fb03a93f861be875900c51e0e3c187c8871317d41c485649fbf086c1414f238be63c8a7d9c6e70f953e9e10385a69ef71bc439481ca9edb09fc140821903b13d9e10d83049e8b070c16447018dc61c02791c6670ac93c762fa8f6c9df717d4336838b0ac939d62fc86b48fcf17e435947db894e13a23eac6670be61aca3e9c2050b4d1f3e10585c08f9b0dbc1d347c789861a4a3e1c69d1f65125e35184968f2b1a7c3ca45b180763c722d7c5b10b5d1efe34f8efa8f7b1a0c7bd47b58a9e39d23d6c0471f4d075e02881d68f4718147a2479f8d3e3d9a3cec0e11e450be635182f88abb15342ae45738a9e15ca0dcc037037106ee01b81ba836f00dc0db437d80720df204fc033013d044e02381128223011c0884115808e0452087c047021d041e01a81068167011405940b7808a02da05ac045016902e602280b8839b01240e641cf8092073a0e5c04903950dfe01c837e83a301240e8439b80960e6a1cec04b07390e6602583988d871a7c36145758a9e15d239ac7db0e691e6e3ed879c8c771f9c31d47838fce1e8a3b8c7e70f051dae3da876a8e5f1ed439747058f6a1c123b2c7b50ee11cb63e3872c8e2f1f1c38b470b8f8e1c2a3a2c7650e891c7e3cd871e8b831efc2e047998f7e1ef23c6c7cf0f991e063e787808edb1f3c3cf47598eb21db23bfc7590f591dd63ac878c8ed31d643bf473d8eb21dd2398c7990e791ca63cc87308e4f1e6439346e38faa1b8a37cc7d50ed11bde3e987288c771f0c31d40638df2018a378c6f700c51bbe37880628dcb1bbc03140118dca0042371c6e30021) (ReplayFast.packedGroup 6 0x4048464f058bea3c123ffc07b0ffd46c62fa8566847b08f42ee51af8352072a8d6d091014d46ae0a78e20a353007400a813907a202028d3c3c7010146960429170a3473a9416a8e9aa3430ffc053425d827a13aa129c2530b96097238ec1130e3a0e728cfc46f020d431e08c90c69e173c2c087519d827a10a28cdc56f03b10b0616084cea33315f40ec5197879e0e428cac0df1e31464e1b783c3071946461ff845089c70f34271518f840e02028c6c74b0e35462e1e383a2a3130fc41be5187810e035c053518581e2045a8c1ce4502d235aa84dc04b2135460600a801d010145fe009801b010145f607a810ca2f70dc41c7517987a2107c25383a2a2ef012c1b68fe0a2eb022c04685dca11f0f3c847517384ce02ca8b8c415016945be1b685710735422e079908aa2db19a435b509581ae3c62214c03b01be020220ec41d085217727d5c3d10a8611627d4c65b0d591b0619a820d0d813e96195909495b72b6c7d28fab0a0a14245684adb9f523e9213bcadb0a26140428a8ad084db09b413b85dca2d712740884f8b8452027a11ac0751f1508b611685b5046906de0d487290e4e06dc14381ca839f1ca40e75047806e047c02383c1208d3c4603c8f10837707840d481baa2d301d403c84e680071d947ba80030731459e048826d017d45961e1842f1fe1458e01c83b91ee9458604280b2a2af455c0b381511849095612a825b01c2029a8afc49d190945760478f5aa2b7031462551598c3e32ba5bec59316f9451608c80ed021d2b662a9914515b20dec5878b0d8b1a2c328a2c5970b1e2c2c1bd8b869f3b3e7468b83b71a493ede8a28fb7198531a6094812118d1455e648814f1861455601f803b04b5337666e8cef06be336a66ec35d06c233728a9c07d12c5454606a80c7189504b609680f10219453e0c38282a29b037c0d2514b994a329c1ad8ca2a0bb154c2a8820720ba16a28a4c5fb0656451e31f86baa0d341a4177514583da079c65c5143807200dc65f4f9d877e0eec6894b5f83523e725accb5916bd450601a803918c544fe00d8065014d44f609b913b84060bba89cc087017d44de89b8ce703c6335a89bc1f103ce331a88ac3c7222944d6655814d192544ce632849d18a944c60ac8c88971315243594b8196d6051453c4ad98aa2154c5c68ad7970216345c44ad595b22b5c2c78ad4a25f0444896cfb1099d2f965f2912d17c52f962c7859317c944b62cb8beca257101401180a6a253156c65551278096011c63f512588f631a25adc16518d12d662a8855316b6163c5ac51238c8a19442a98555097a448620f83a499f734b4695869119f5447e1ea85a8a23b15442a985a2a2371b2c36f51198a6614c469151179a3211e46954f318aa215541c8910f1e6144562a98555094e0e9a842c2d718e1229e01e88a6a0ff14a429383d120fd418e031875906fd409e27a8a949f6b0f2c07183ff08b13e862a88553170a2e442c68b8a85ef1fa43a782f6984305940b48c2091c70cd44714f359976156c67948b582a622d2795c0e308a136de37b86e498a732d467d836119d5238e19c89f4916b326c0b2816918d630ec453c0f301123d6a44fc5510aa601f403d85a68fff01dc0d24789866228ba3b5c0e908ad12ee33386ba89670cc47dc839f9f6a0d9a15bc6010cea3d4207dc66f204d001602380051b2d03de2bd84ce80b3170c2e5827e80af17dc2b24005809636c425b80491b42012c6d8800501f604c40998f2b1b4e36d42be86911b6d001607b846f000a015c07d810b00b236540d8c7890e12041a07dc0fb01ee19c40248da1009636c46298c510361016607b846f00ae016409781331b3a36d484284d481f703ec0258db1078e0f0c03e80f70ce2124c2318467022d03ee03e80f70ce2012c6d88c5318a203c407d8da7056e0e7a07dc0f7009636c41e3807f00fa01e433880fa88db0dbc1c840f7809636c425b80f685831dac3c540f7809236840258db11e6a36dc2368db501ee01f403f83c3022e36bc0788d9508f2229c34882ef1b4d03de2368db5009636c40248da11e6a36dc07b8117025a04c46ca8da70d2211dc45340f781ee00ac0788d950cde0e446d78479114e227c348855b1b4e0b046cf446d809636c409983c709cd03de0248da1009636c46298c5101ee04cc25683c70363045c01580fd0b020e9a07dc0491b42012c6d88c5318a203ec0ec802903620e7e259811681f736d40248da1009636c40278c5318a215f42c08db701fa1a4408b87ff073e020207bc0f71b3a04bc6da80491b42012c6d8804f18a6314407d857d0b0236dc07e8117073e06046d6846d202a369c1aa86911b4a1ffc7d040fb809236840258db118a6314425d802b005203ec0ec84b300fe0e9a25dc12f009236840258db118a6314408b84b3030206c46d681d908db07dc0fc8da506aa369a07bc0491b42012c6d88c5318a203dc25988b50b0203f42368656896712cc25d865681ef01246d088e3036203dc8318da681ef0d841ab8da501ee36b2471c1f703f236941b08da6916b36d40248da1009636c43e68daf1e2e3cd46cf856b1b6e156c44f88b50986238a795c07d00f63caa889c1f903b14446078812d022d42160258db10a5a14d46d983c5210a12dc015811700ea3ca2887c6690fcd44360708f188b0f07dc1028586a2170ac410f83049fc7))) (q (ReplayFast.packedGroup 6 0x4a1e155830c8acb162c1bc8564a50b0aac90e4f839f063fda941c69308e21572905c20d052240149059228a50301440298588a4ff176c12b527d83961cbe3978718a4f725b414389d2a4f319bc7ff5277828208241865275843206ca6dbc5f70ad10b861908fa885530b7c17082a9009236dc0e65233828a0c4c93a438d8a420e349195275a4e22922918c6a3054e3ee43438f12871b14841c69230a4e7051417cc333041e0be2938c33120351f1e32f87c6a447488c7b045bf8b7e0be291ec65f247949be044814aa4db008c086526b86b60d8473147c78cf21f1a934c1010295499e03d85aca4cb1cdc11852398bc2165c310522f886e18821c6c521071a48ba916c20d0622401414887531e1e1cdc3ad922902d20d9a1c6c38d0a4248e4874922c8b7716ec3e252398a4248e4931c4fb153549862d2913aa4bf0514514524d82a60d921c6c521249909560e1838d004e095292ec58b23e9408e30986890f47181439c87990f46408c7b042698e721e6413486232047071c81150e7841e0a3487382f484270ab4109444d8c261a242c2421384261132874c29121d1496e01f803b04a5435690790d50ab90fb61f68626871b403407d83cf071940d633790348c6f18dc2e045f1813a17c4118525980f601d414c40a981c202a291cc5212471495e0b88ca686e30dc41f45255826e421a929c21505560c941854ffd864a3ff2928cd791bbe0554716524f87ba13b27b8c6031ee115d60e4857498230d1c90a43838cde0e0a201c59718210fee1fd84030bb949367d286d8a1b3178486c4e9d865208542fd830b0c861aea729cebd1d3a0d7c729425b84aa022412d479b8bc2165c2ae879b0c4548e691c86d8a497038405652458b86173c2025239864e19ac91c51c3864e0aac33591c3061536f66de81652489159e3028622870717d42b283830acd46ae8d58e44a4930d1490a52479c26056c6ab51aba35635aa922cdbd02b2384a6decdbd02a6371a91ec67909861a5a48ad23d122a263a91cd1e52471490e07191bca48310cc203523f840a0a8a91ec291050e279291dc5931805025e04b8089081548e628884fb15ed48de12c918704f148d607482a2a46713ec5ef523189f62f6a917c4fb145148b627d8972922b0a3448a46ed813a1bb27cac32709751e0e0288f948aeb19dc2ff85930aea1e0c34a522b8b163d82914c5e70461489e203840b00820f82912c4fb144d488e8778692a4430bbc1664383837e0e0a90fc3392205487610d83450619486e04480aaa4331974907900320353fe61098ff8a42f162c311521584363ce2872c28d21c9484e33091c721de483a8e3c597238d48462f486610abd483e2cb91f4a41b17ac14382312417053c1b351c78c0a471a8fac67b23e9482601f8071007a01bc17782c6a0d341a4164444d837a06ca225c44d0895481e872867506b648162cb9203a0e60ada872c6010bc20adc2cb90e4a4030c541078fc11f063e028ffc3c907453c26307828d1e121b12376c28904161bb411850f1a1e2188a39dc73b1ea12df62cb8b7ca3df0c4c8f74003808e000a817c6a9205d47de2f191f6a16f081485b51d98a6e1f6a160c3b9058106de0f581b6a2ef0ebc8bb508d823a4232810c67520413f563548fd49fb3014c7ec47578d021d5a8ebc3c123b13d5e2f18f56a38f178c8e346c186221b028dbc675236d438e33790e2a1630f548584fe38c263f8a881c601220547161e091d6825f013c09751a5819246927c5c0cd1f1545c60649170a2df0eec8b7516b823e45aa378c3b30de143060f390c0a36303848d843fd87a60ff2210c3c90841466619391c481430f8c050508b8272422a82cc1fb2331415e0f090588abb17842ae47bd8c121ef23dac1fd20ad19f633e87b48f5b04643d641d783ee075a3cec2030f3942560439094a3fb04d4843516781b6459a002c045000911b61e1846ca273035c89c500d8cde40328fdc5f91de93fc61e18ff088370f1420d46f583561bd2168c3c305a13cce01f8f32a3f3186c05e82828eaf0cfc3ab87e49fc71a247f151cb855e472a8fbc73b220547d61758694a3e70cac35c51f1a3662d928f7c335028a1d5c17c51ed87aa13aa7c8c2031f2146c60fe824305453e7e1e98f9e858704dc161917c87230e348d88390a3d7038c05651e98cda15aa8f3c3d109cd47962fc86baa0eb0f1420f83a88907120c2458656800741d400180010e32044a8f1c029022d4786023811f0de540b681681c4a3bf01fc03c82a28373079c2ad81a90371477606d80bf22ce3f6a8edc61b086147660f9812b0de5475e095869109a9475607091bca16f42dc78285aca3a7039c0d251d19fd6168a8e7c0e71f89473609c84ea812b025c04a85dc8af3039c22c44218af210841d251a181c646828e5c2ad005d3e7e10285ac83eb06ac0fa412f825e3e7a160c2c106f93ffe3548ffea39318641a586d2a1d30c4487443e5855a0abc1f24f5785223fdc7ab8626a38f0a34311507d878a0e92785d06d01de3c2a140c07920f909e614085d104f112ee2f984baa38b3ce433591c38b961aea8e0c7e90e9e406a8dad1b5080946fe2aa8551072146f60448f18a36713d48d951bb96ca46e62898bc6a36f196c87c40a18142085e10b8098a36b17f478c8406a367140427d8b78a31b3dd43c584d2a11b0bb48c6810e8203) (q (ReplayFast.packedGroup 6 0x3e145fb90e912f908ce00086df23e5000612a8f850466132417188151f0a0c4c296800117c10b8e29682e30cb64bb2171c3130b750b7e32d800185d60cc4153901b0cf63e042da873f0eba1f2c17182df05ba0d941b191f50236078c0d083c1138e0002264c2550a5a08cc7c283130992188440ac65b17c1188612a852d04660c4c26486211f0a2f845e985b501f61f2c92e46219f0a2f849748bda89933e142dd865d0cb6303478384ff162d08ce7d2831311561aac7d288af0cba4bac31682eb0a5a0cc47c282a70cf649340a287530ea21d5478787370f321d043c686e90eb60b8c16f82dd06ca0d8c08d81a103c6259c310820d21d223f460388150b161a6426486ef09da1c8c2d98169037608ca40acf4f1df606d47808b128c4320544c78985176e1a64264806309da1da42d985b707b60f742208620976f162c77d900292cf3e144b390e9176e301c23190e309fe2c4a4b3c967130a118c871900389fe251a457c52d0b7622ae7c28bdb21d225ca2ddc2eb06620a9c80d86a30cf649340a287510eaa3c3c80187410f1a1ba43ad82e305be0b748fa836502360f040f381a1000211842dd4001a25e000407b425585d60cc47c2901b062609545bd81a306ca1d743a7924d16dd095680d8f850a5a22ac12a8b9691570c4c7c2901b115e22ac1758331054e19ec32d85b51f021cfc3ae87cb05be0b741b2836323ea046c0f181a1078203dc4e3c49b0b5d0956971866b1f0a406c18982eb06620a9c19585fb23ca2e445b790e7028a271c90c821104aa2e122dac3150b693e0e7c18fb8a5df131c81852ed9f0a306c8748992a5d73e1497590e9180e12ec60d52eb932612ec4c24f818cb640c43e585b58e9e1b9c7c085b50d594ba618a920f1f663f022b2c5510ac94b1e32992c68be30c742f850e58676439293cc55124f140de3529036a5cf151c88250c980924322972c0770b594b8e80d8f85172243a44ae44178b1e301a1b8c2a7082e3cfa049c09306e1488e3449222a5c310cc20552a989f62e7a2f9c5f32519114603a8450a01301e480450ef8b2e43d487786030872188280dd01b25514b3e3a79299841e0bd280dc52120353dc62f28f70a037406c7c2909389f6144c5f0501ba59e15d480d830f252e3e14967857520360c3c94c85f9212548e6301843924714b3e2908f8509f60e345ed90e923e625ca954c5750626406e265865f03464aa27c2d01b1f09493618992cea0371fc43b187e90e9e0cfc1758313249a406a96fc36f071d40ee3a78f6320754b762ba8b78a29f06248a74ff38cda3bec1c5858b1fe61232897c11f225d0b8e024804705c54b66338848d09220e1c96c503ba07613b296dc6a3041a179c2e0455d8aba43d41bc84bf091943d632e90f4958f10e421e8ac6a5b3042c04052d786f212528f9c5fb23e54b5630d9038a5a70bac16f52d19e861fc43aa86e908c23d442db84ec8f7b164c3de52cf828a406a966c14512d94b2e2658574a50718347a842458c1e4a0a11bc237048a1772941c60d137d436e14290daa3ef18048fb50fd8b86256c20683cb08ad437615582cf01e64372819c4eb09793fd694182b68eaf08343ab441783921d443a082dc87b30f643108ff5082d1f1e1938f390b9643f23d9c6750f651e0633583272065025604a814a85f70c5c10685e705f515962a985a31a5911f6261845d0cbe1e043c6847d0aca1f1a941c5970a9a19d434f865f0fda1fac3d0878d25061f122e8c5db04fd16ee2dd84ec84b3174412c467d8b1e19f27e1c319041a17bc7e14be38b2e2f8a964c6e11f0d4b1e31f85511e660b22962cedd1dbe1a4476152c38d16195a960c6c10e654096105828720494afe19d904aa5770c7495d45758a2215d2817c68d205d4af636f86b6a5770c844bd52978cd61ada2bac575252d4ae64878977050e276a95bc20320294ad6190831315494ace06f90aca20317e488052b19e0649c22bac57520454abe30085e30e7515d62ba86df254f17e495752a39f1213b23dfc31d0f7d46e619d89a8a13317bc18f873aa04711bc8d991b8a0330f3427549df8666277a7b7c1f7053127d635386191edd19de03c90988aeb144c35e92a30cbe11bc95392b3256246cc2fc90fd0cd627d435a82eb061e0cac49586771352406419b85750ec2408c54f46778c320d2c32f86d31f0e1a2c54f8a81098619da958cbc725622a3a959cbf515424ac62fc90fca54f13ec9588513254e2f1a958c4fb17854abe33586b2a55b3da41b25019935240644fa4eb58a663ad2487c291051a243a951c50725454aa61758331255240c2955c6cb03354aa63e8876306c930461938c10a5470e3437092a309f62f0c953ca2321d24a967d28968a007400c9385269812a49a2951c38d0dc213ec94a8a8ea5430bac516529fa0be42b294ec2eb13e94a661c6850725314a6e7e2813d00f213aa94cc511252f13ec5765003a00640c294ac3492331499e8f683d524cd4a4e1a38f66a0df1a8c153867b20de40c2911c6130b0540de2fd9149206d159e14685668cef17fc2c9867724454a462f9856ca51f0a343028626a51b010401f856ca06319ec818528b80ca00ba944c2eb140149962f78ff7050e082c93287dea0330cdc80c463786c238aa2f8c20b050e17c22ded175015516be18a869d06620a9c34385af0b7a1ab217dc63705f5) (ReplayFast.packedGroup 6 0xcc434381c90aee1e943d5874f0dd61d1479f8f491e8d262e2fd86ba92f32f5c27a88d0919b30642b388cc8cdf06f433748cd8b6e23345eb48d18b7216da3f7c60f0e991e7e33f92d08b731fbc55a8bd7028a234419a8501182e1e7c7a187f10b711e7e19a90050f3d233627f8b0f14aa140460b47ef919a1fbc1a2832724291fbe46887ef182e278452089791eca1fb45eb86a10326147c5a583dd1d3a262c3e78f95180925e63f79199182d23462908c188f3f3e944c545b98f3e290217ec46125a240ec17e87e90b723d42466cc170fdf14045eb478988c2493a341c3c5074d16de2db8bc48aef1a0c2bb43718d0a0dc22dbcb770b6e14045bf8bf88b6f16dc5fd850117f20cac4bc8b5f15fe2a8c2db8bfb066a05148028f430fe23d4c5f945bf866a19fc2308313028a13b496885be8b6f16dc4bc8501171d16de3f785b30b6e0f6c1ee878915fe2a8c46888cd17e628bc1488311041a3ee425987531e1e1cdc3cc875b21da08c47b0862706c6032c0f683bf08820ba47cc47ef95fe2a8c2808bf9168a2f9c3a987ee97cf1e6439b8aff15460c441068bf30bce4b6c8768f610a9a06d42c58f4f17cd2d165f986030a522d125bbc4fb16ed416e2a985510b511d363a6905b0c5e41e282dcf510c521d3281ac33f22053e062f186ac8fdf3ee451746358dd21fbc3cb8f43066a18d22c2c5890b0a0dcc8ff478995fe1e245514f7784020712158c2b1043e0c324e2c9c50fda1cdc7b4c169046127163078f77138a1d6c31490d295ff2f1457f8bfb069214048cc8bf895ff1af428084fb09fe2fe45bb8aff0c131b7c88745778c1215da7a2c5fb1e371b7c35c4f09864a494c15590351e8a3c1c92a4e57811200ba5c7cfa517f12dfe8fd84ff15fd2d7e3408a2e95af4b2c5fd84c117752abe1898321157d29ee2b3803f007a0b3250bc56700e200fc01e806f24410b0e2b382c905860b3a337c1bf1e66162456b85848acf2dfc3378567142e29d62908574942f141c2b34a15842a0c9478d46718346395a335c3151f01159e2b38671142a29c450a8b7f0cd62abc2f48671062a3ea45b48b7f155e1f743c68659241e3c2450ac5010cd719bc290866a8c7318e4276466b8cde149c335867116fe2abc2a68b7916c2131c2b38a7b0cb241c48378a1485c70c840d182e2938b3fdc7b48f768acf27142b386710a022da24e2c6710cd62e3c2b3cb7f155e19ac33886590bc2165c4e28a170ace29d43dd4a17938a2dfc55786710a02484c50849c5942e19bc33586710c7a27142908b5e942f2dfc55785970cde19ac338863d0a0217844e0834716be0c847fe851d1f82255458d87df0522180c868466fa1c219c4337866b172e416c5bf8aaf0cb20c847e087dd0f1a47d450b4aad8c062ab23e7c54d0f9d08962af82250c454386337866b2125435680d8a0ea15f176c202505b96fe2abc2cb866f0ce22e4482d84f917b541ce522901b1571416e337866b16fe2abc2cb8c1a9edf036c1388f6e8f3717a433a86010b2e3fa47e0879b06a2481a7f4c6010cea1f7c3ee87d70f321e3477b86230d2a0d5415b4b1f94e63e145094aad8b2e48ba542cfe90b1129962808b1a8cdf2a145328aaf0cde2dfc3388aad0bd20c848db4aad8c02183428f8b1e950b19bc532866b0ce246cc2868b6494cb144c337cb7f0cb2299433790212596146c5bf8aaf0cb2299419c866f2042130c33a82eb240a19ac5da4a658cd64894337cb7f0cde19ac3388659150a2e3c5328aaca0072a64789cf85144d3c263388a10981319d418a8c088f9f17ac3e74c099f821f5c77b83350d852e4e33a87b320b643d25c6c3390f3d266e4cd833f135d2e1e10587b08c6b1b1436185b90c692dfe5c386710a262dfa3f2c69f054e3c4c3f24b87970e19ac5ee4b878cd619c427d850117252dfe2808b6a96bf1b8477e4ab3871a1b82557c6710cde2acc5b38501155d2b5e1e482010b592ace2898aae873f40141888287073d2abe335866f0ce22e0c27d8bd08f3717842cb879a955b19d483987b28f37188c3cd87bb08ea1e3487a4a9f96fe2e342c78b8695272df456b4a85971e2e4c2cb8b8294eb1e348fa8a1494cb0bac50a49f98b26163460449c781ca0a8a4c7c4151c21259e1e9918e925f2d7c54f8aad0a42263c5598a930fda18043cc8967138e400c53a8aad23f627e47b0832b125d27e6557900314ea2ab42c5859713f1263e5af8a9f131e2a14290851f15663f745324f0185223dc2554c33b1e1127e677d8aa8931f27e44c74ab18cea1afa4fcca9313f2140455849f996be2a7c78089f909ae118c334848d155a0de4557865d21a9400e27d8a929e032a4c27d8a74976f1a04879498f955e2aa44e384bb061e149c5598aad131e1fc43b189f906720bac1b18fa5052224ba4c7c527156619d44c78f51067227e24e3c9c715612d7e27a8a9294ab1b543f349c78a022a4a4c7caad0c02149c559496789fe295247ed05b1eb122be0f08b5e91571c5c39690ae902b020c059475d848e4752310c3cd0082013406d8f908b770d6476444c98e1a041a171d2ad1f810b7e1c6857484ab02ac90d8221061508ce782838b21c10006175823300023e1418982550662068c1b2875d0e9e49342868be084ab3e1418982df17f908ce00082331f0a0c4c175833104aa068c1b2875d0e9e3ee4926897284ab)))) (q (q (ReplayFast.packedGroup 6 0x154451c8c030b16304c1878c15149217a47e087df0f3205d414288f7148905d660c855102f628e460a8a491806162c609830f1f821f7c3d09211036a1f8438f88510baa171412b809b0f8604144538325140231d492f817498eb05ec458819d24be43823e1c17b0aa228e460a8a491806162c45886530c7e1f0a60cc55102f628e460a8a491806162c49086610aa628fc7a48a44982b304c601891502f621442a888b10b9a175432985570c7e45244908f7712ba305466f8327059a0d3413e909504ea0614868815321d930568a4817b12420a445224c1382f6171431f86bb1492303e2808a289807154c0bd8a3f0aa228e46018c0b8b1e291a601c17b109e214468688b5031232ca0bdc17b106b15442a985a3181d1a162a985570c4b07dc0ec41c9839232920bdc17b0db115ce84a8cba882f17542e68fcf0ca2194c2a985570aaa3c5c162827d04f602ec0ca818f20c109d601e85570aaa023c079802e82f7300c41a8327229205ec2e685d30aa2154c2d1841705d634344f48c0b157a264460989790bd63ee434285ff05221d4c67387a90f3209d42b98625189e0e5420a843308622d42601c8b1223a105c67c4989832a040a4aecf4f247d24562a9855703f6076241ac83519fe257463d88b119de24540c58181032a306432985510aae18fc53d82c905961ed466e495d916233bc32985530c7e0b5c6658f1705912456027805112b923de2ff862291a331d4642857118fd20d631f88b10ca60b242a88557106a01a40e2914911a120d6329817b0baa20d418588f70d562aba47bc6530baa05ec41a830b0aa618fc45882c91e2e173418989b3157e452488b8c1904fa061413d483586420c4c458865314f620d48ae89b2906b22c43298a7b0c7e0b2c0798f5b011e154c1648f170b9a175413e8283222e45241a28abe83934214650417b8aa6155c12f81dd02f60d3466688b119e20bac48a417b82f6494c4c4825f053505ee2a9855704be077445881c91992333417f817b19960d7465041c984be154c41a81c911ee45724c4c25f0aa6330c41a81c911ee45742a985510392300c45885d50ca60c2c186830f198e336c64682d718ee060419283271946262460a814f21a5331e2a981c9050e494c4c44cc38aa6155c12f81dd199a331c2a9855704be07744588cc906c206246504bc5914e01948de495d98f60b5c66549159826291c0e489e89163417460786d919a62f14458890520ba17342ea91491a0e0e3493084171986339c48a827d212a30ec1148f5f12b9341e2a885c50aaa18fc7a087e70725334e83288b119a61b7c7984c6d98da346a5f3cbe71959334e82e86db181f34b420bcd550aa2154c4bc8417181d331666283c1077e348a662d06b1a5131b6692857119a5301e09d8f3a97cf32842b88cb2978b0afc0ff88b10ca218fc85182ef00fa2e2e24891be970b0eec1e08d14837732fc0dd8cce920b154c2ab911291f304fc177807f09d523461908904906b214447c81c9106922c62ab8551116207fc0e291490576154c78b803f20ba175432988d10dba34b46838cd9155e0c2c5c285711a42014c8ae4b8586423052468c8b103fe0afc328863f11a2428c24948d191a222c40ff82bf1f422f148518c6c91a3155c2a888b103fe07148a4905d0db234b2458c8d11aaa2344662905d1a2e2f9c60386d920ba401c2a98b8b0bfe15445c285e1115a22c417291491e8e22d484b5007863a0c848ac895c980f171431f8c070d761b646624c078ca218fc15e849497cf41745f382bd08f631aa5f3c6d90b8a451a468ccc50dbe15446038553181e23442c7897891a314b452285c50c7e23445f38001200e2ae26a1cfe91965331682e85511a5a3464662855b1a86301a8aec14702923d6a8acd149172d452e8bf8f18a11342240b0814f18ad2dfe1038b7ea253081482d51178aa2155c60250f398660fd468950f18aa2154c10383cf0b5131b688b8c6ca1db309c6518229193d438e036928aa1c3323464783611911434e3309264a1a3322c6468229184942267df8c58a0f301c403682989977336c65d8229185d41c6664857119e941be12b832ca0970ffc1c744ad8aa6155425683a6997332e42ad8ccea077121c74e4fbb9f763f027f4d129193d3e6621782d09ebf171477a86510c7e0af429c84909e9f15442a9807921113d262ff90f69aab154c6aa4f478522257274ec3cd237d35566a185970b1a304a6a1c5510aa648ec6054ceb8c3e33aa66ec0f11fa1306666e914a982f15442ab8241180b07f40e24bfb996645646514bf98ba619442a885c50aaa18fc1e583cd081612441c94bf3995630cc0a78c9297cf1b642b24bd781f245725e2c38d1f412e3e8048b8787a2115a5afcb5f0b6d2dfe1e9905a96ef118c7af4b5f8aea2dea5a5cb4b1c3a05746b24b4b82a605a46aa4aff95fe37440b48d4295ff059457f4b458a1a46cc2838b6c961f15d42db4aff82de359255ac5ef1f512ac619d828d1d5d2a8e2ba889694ab14cc2988ef294830a1c148882a945f183455849e180ce01ac27449c58c261a24940488d8cb6178c3008675111a27141a7835121e12716446865b0bc6180433a82b724061fb41ad90d0911b178c32d8fe91f51222e2f78b8684d7082c13547ab863e17bc19d904b050e082c4e246eb911a222c017461180a6469a2bbc611054e) (q (ReplayFast.packedGroup 6 0x1944246809918c6430c65584170c7e1944246809918c6430c37dc6fb19550a5631f8651091a0a5465586fb0c7e19442468295082e32aa14ac5c50ba6101404c8c6323fa430c13b8c930046452405582948e8f1914328804f00a612f2391c2db10311c7e026902a8df70264631816b02d23404619875d057a33841b08cf28def04e4341c3d109d1065634185b709ea0652341c5510aa6168c68b819509ea18962a8855317c912de2c78be8840b140410243b5a4da3c62102c4f509fe2c020cac09918c606541da88bf0132318c2e986510b8a18fc8118bc716ca14542468aed0272101420680e3114e081464943b58ba617141da84b7013610342ccc50b0a1a2bd225bc09918c618fc32883b5168a123409c85d30b8a30cc285850d118e2bd445384051926038c102c15304090ed604c8c63032b45241da8cab032a30cc5e2841782a6324a0cac195076b0264631813502fa069464980df052b05746194275973214345cf4205834a32aa0cac1691955062e09a91d28303013413a417f8aa61554341409f92c2027456f4099813e33cc04c8ce10e3e0264670809f19e606241aa8d0a8133027c67985530aae05fc6198161013232aa0bfc09f19e6154c2ab817f013302643128cce82ff32ac89a81630eba3402098c5570aaa00ec72b412183ee09c43d7409f813e0594655409f813e039c09d81a5020b152468c409f82621c8c08280350ca2194c2ab8555120a333c0248181032a33840f1809f195604841ac8d0b02fe098c623804d0316081401d8087131200ba102c18b013e2fca0c5c19519c224146678035009204c4391818103c6027c655812106b2342c0bf8263031e311a0bfcd13031605fc37987030ba6171414a8223040a30cc84a8c4722c2324c202921a813f027c2e985c5080a05640b78c93210630ca04fc19519c2241466781310e46060437d80df01b230cc6238205010643cc04f42058aa2155c111822920ee32fa0cac19502de30ca0cac79d0aae15443da8cbf120a333c09887231a02415c111910d0112055c64941819a2615442ab80d50192033c6708c4718661ed44588a39197d05fe1d681808263241401a8ccf009204c463e811902fe06543778205082e344a102c13118fa03b4102871507a20f141da8d14882f03540698ce1256e32aa102c13118fa1c5407686450ca6192c2a9863f040a34548918fd9076b45ac6884205826231f438a813f0f5a126429b84e8832b154c2aa83ad03022dfc68b83b5224234420c0c5510aa60812098c181026233820c0c1951a16105c0688180882f333c0f181951a16333c02480350aa2154c20b86ef075a1d1c7d38d16882f04840c0c181195508167d38f9c832b04c40ca8ce083770ce44cc419586b2060c655418b8aa2154c30f85a31a2d04c6098913a82ff079c88e8d16813302640c582d702fe31f20c5c195223a345c68c8691031505fe0c0817f1a16105c6234195832a345c2a88553147a0c1451a419581ca026412f82050541026668c8099024e04ac655818ba5ce345204cd11d1a2e1f0c04c859903ca01242a885570316305c88b87b51a02452461980330dca3dd437b874903a20bb42c78321146d062e0248cbf228606a47bd40998b3206ec01e81e50092174c2ea85510aae0b5c1698c7d1a16013c0788f5b147e06540c580991956311c64987b5024e12dc8b09143203d16662a88553075a34643e98d171f3a2e141da80e90a863ca468844b7818a065462341bb8b3232ac17281cb03760b5c63e8c63197e06a4091914103ca01243e182eb10a21b9403188af0dee1dd411181cd12ba345c2b88d11096e0f141e38d131a2a14d423b84d4896f154c2aa84b7074d21462a88553075a1d1c3e98d168e8f0eb45c283b5095a34422ccc2e5039628fc0dd41cb8ca618fc60b82ca8377318c091914103ca071c0248cbf0352072c39586f70e461d1c0dd82ed0f86447437285991a2d20d62a38d188f8707944ca8cbf035223dc670883510a232ac37b87c31476072a47bc0d1018e0d5447b48518e4221443a3805b03ca20d465582ed147f0b5c51dc2d318fa06046854a398446415a500c247053521464288995932a338406380cd06b6311c6198d01049a42524cac5510aae305c3da8d0118660d741a780c311ef32ac6858185188d21460e382eb197e06ec82b8223051e33844288d13019e30cc45880c9188d22c6043910c90a315442a98f9f1a2e163c2cb8a3a906b0d7406280cb1a02311c61987e1810e02923e1c1e505ae072a38fc361195515ce19c8994882f154c2ab825f04ce077466743058b1e16344bc417582ea1b6441a417b85b631e20bad14902f605d419788b10ca615442a9871f060a29ec193892f155624dc19b89b30f8615cc60b84168ae717542a985730d0a25748fc8cf920e20b4479a45738b9a17542b9827e8f871c7c8a48305064e05ec1758abc860b05ec0ba832f116217543298305066e26cc2e685d50ca618fc96382c9222e09ea38fc175066205ee41a86d90e3e45244ae87c30e3e452488b8175065e17342ea868502f6267c14188511162194c31f82cd212a09d461d815d19351f0e2a98a3f0aa2302c51c471f8aa628fc2a88a3902ea22c438f8c0b19f20d54673471f82ea0cbc2e685d5122a09ec4cf817b909e21440ba832f0baa194c85c915d061905d62a9817b147e) (ReplayFast.packedGroup 6 0x3e645f34175811e01342aa8557008232bc31080cf184e021c01780f118e240ec658852f0242036c0c086450ca21754329855304063cdc1e18cad17ce12f424e8ba50a4206640ba8ca9061a0cd449746218fa6327c0908ca1011e40ec6588181196632bc1df81ed006e013402085570aaa1de46138087005e03ac0788c71023e432416b913d1949023e6598caf077e316441a8c27019e21440478123024a32943108cb0811f1f4c64f8cb303da00dc0208fbf0242328402685570aaa023c5eb802f18e203ac86482db031e32a2428c83519661f4c2ea85510b8a154c5fd90ed04ae25fc1828986906b31640268041106a04644288c70906b01342aa85570082021c0178c59195e1f4c41a80d519460b3c428cbd722610b3e32886530c7e040c3ae82ce907b1d7492b4835a30e32cc3e98c9f03da00dc65783bf106a3dd43c586f30efa1bbc384804d0aaa155c0208087005e03ac62c83eb107a467c74e483d98b20efc32885510aa618fc65884910a5e11dc2228b7d09a920d632885510c7e012c0238cad18e20f0c23684ad09211f4e2e985c50f861f4c62c8097081605c484a824d194d20666528cb30d2220623e9c7d3194a32cc3e185510aae40ec658869110321ed460b8c2702e6329a40ccbfb12f11f4e15f82bb194e05c462c47c381060f2c8df83ff184e194431f84910f5f06043bcc15d19111896001862519691d261038f36810740ec0418c588c4b061c62845b9871e174c2e280e7220d105e31285b685a3349420a8d1e825f04d42dc40978ca215442aa863f0726025c1c740038132000c0978c89082e0ffc65780c902b2316481d8cb10a5e0ef43a483eb05a232b420a84410ef23e8c8d242d18192154c16884110df91d261ff8caf015e17342e985510aaa0e3c03c83c3015a10c465691490e91105e644815d184d04be0018099082e04ba385cd2d19d6349a221c067034904be05780410ba615442e285530aaa110c168870b025e01ac1d683cb079a2fe47e8840b01d603c41c989630a8214b423785c50ba6102c31f86b30f5e05746118c351872127489747af992a325c3a4c415020904be2e985510b8a15541c7840b01ce04bc2a28fc4825f17142e985510aaa0e3c20591bf08de1c2c2a9844305a2194402280af008218fc248812f00d2077c7e880eb01e21d2464c8c25192a31bc1d980330186047c372871322d51d26073815d184630d461c849d0766429c897412f8ca246fc31f84910b8a174c2a88555071e102c073846f0e16154c22182d1008204bc04091230e9201440af815d1862308c61a8c3918560af424e8c2f05ae20f23a4c0451932309464a8c6f076600cc0618173023e127464888b3057a0b1427a8c8f191607ac07b470b808219442a8855500fa01ec0338075027a1bfe8df92d9071d110e05785cd0ba615442aa844308620f2c073838f0dfe04f438546ff8ba617340578443086216e629f91d28887174c2a885c50aaa0f0c1c7841f0815105e04c8553082e0b4429287cc882f0264001844307fe16e468d8c95082e03241f5815918ca40ec68e83bd0a5e1bf622086ff0ef116e6001809901be16e429d8fc48df71bf459a8501168d16e62e983ff0b9a02bc218844301be1bec1f585b901920ec40c1870b034a14b4220877d0ef21c5c7d191a522e23264637800722d51c2e020865100fa01ec03392d9237d1bf628684f516791bee06f80ad2292041637d810515951bee27f85151679110e22185b987fe325c0ac8c67026a4534268c5411a4d110e2a9841105a2037c20a8c9502b2319481d8d1d0a5e110c88e8d1f0d22348467a85412159110e2db85411a41105e06f85510aaa0e4c1c780ad00fa0f3c1e68d1f1a3a105c0af8d03048e0af46718cf5034a187c34885b8882f194431f849087ff15442aa83cb209503e62a291ce816f013c07c8130810715442aa83cb071e0ffc05b4003800602642a8855501060f2c1c783ff02fa0a52041c17d0105025e1e684908107000c04c85d30aa217142a9855518b232bc0648083079a3a7488a818d071e11bc7978cad18e20fac205809702e2105408c80ed194e029420b877d0886168c5fd44178e16041a041c003015e02642e685d30ca2154431f8083086212442364083995e32c400180830132191432885510aa60b446568415082e04c407c84bd18e212745958b2d090a32cc2c78b30890b19442a885550c7e12448cb441780060a5662c80b782de309a001c0af013201042e685d30aa217142aa903b01e6000c0be8cb1195e020c7ad88a7012e309c1c7817307ea0f3c1e18ca7196610c465682bd082a32943488ac8810732bc65880af0b9a174c02780530e8e31c42188fad1959000e0798195207615442a9855507960e3c1ff800305a20fac041853f0a7a32d2041c04502fa32c46138cad0106030c0b98ca702fa0af4652812b076600cc237818d058a31c464f849d03d61214379878b0dfa13447c58691194642dc65940038aa215541e5838f07fe40ec208841f02fa32c46138cad0066020c0618173194e0af4652812b076601142a98557031a0b146388c9f093a07ac37980030e060b5c05b8ca104be07720cad1bf00fa0432082c501158502660828c930132065429d86fa820b04140a98caa820b026441a81948133065404c8c63052a105c0798c9302a6041465544178c7e))) (q (ReplayFast.packedGroup 6 0x41c67d8a3d143a419c24e81871891048e3428099088205fc0e48123030a445c8a48107190e0b5c66c41858aa2154c0c28c83190a234423683fe830b16342a041238d0a31140c281228b1b000c1bc855105ae334466b8cb9093a1a445d644418c8a194422084bc8a8333dc16b8cd489a3072c06180cf034232bc0c38c4a884f072c06784271a4e033c0d08caf019a4b9c6724427818210bc7e2842688db000c1bc855b19723cd416b8c72884f0f4421781cb018606840608c41084e115a217c1cb085e14dc06781a1195e151c693442f8396033c0d086450ca210bc25e851705761344657442f83960684217846d0b1a16442a0853f18e1164629f8cb08b1b000c1bc85718ba6171420645418a5a033406181a100b6017c00185510aa614fc6208ca3195a0264090836d093a2f9c1ce8ae317561dbc1bd8787099d11b621781cb019e000c1bc85d30b8a10246408d1b1a461274691800306f2194431f848d07ee11d4567442f8396030c06785530aaa05fc1d5842f1895072e0e58c350342309c88a8187183e032461b817f08830f1489141cb8342309c0e58187183d072e22081a1184e030406480c7186e30b429f81a50ca618fc09d81cb0599110661181a1184e11b424c849d187214ec2208c1f01921bdc61b446d88da30dc0648441183d11b60d08c2700060db4611805b00be110460f80c7185a026461d817d184a03bc08887190eca0e742b8858c888306840c38c2687ff1a445ff439388460aee2a9855520f902661e99128812f0db41cc4043a4fa043a001c44100864454001846d0132010c81d8c5d01a2025c1f585d30b8a31941ff840b18ce14cc1d88591088a1df41c9816b016e318462a811b06c2317c8788c6b03e2426c15d85408b2311b404c8043207631742a885530c3e168c63543ff8132010c81d83ff1842000a2c6c685185513561d88f7488db0264021903b000630841c9875d088205ac630444182ca000a1c9c099008640ec2208002808b15442ab91370f6a3eda021c0030346000c0b486510c7e02641c983cb237e12442378043000630e4094815302d630946188181057a307c6178045018a11b48948361185911b66178c390aa2154c61d83c10d2207cc7cd88f1060a237a1c9c04300060e4c0b48c388727000c23680d3013215442aa85c50086174c205838f07860f3c1d6839308de025c26a816902d630d4618804b058a1eba26ac00308da02642a885550b8a010c2e9840b071e0f0c1e783ad00fa01ac1c9846f012e010445a84d503e607b40b48c29057e30ba26ac4990b1a13540198621057e0b14617835d186116368c2912689ab04a406991191eea1e2c26a858d22ae0af43e9458d8b1a05a461a458d893a06340b48c2288db010c001808f82d230da021c00301320ffc02180d301a216346728087014a05ac68240438132194431f8043092246fc03c806b0aa211b488e83ff0006010445a808f0883054c0b28c56811f2d6c63486510c7e124466291190c8a15442a980b7237a12f48939149011e2d642898baf176222f42c8858f2319023e5ad81652265010e37f911d01320ffc00185cd0ba6023c0c09087016e229c23780530e8e44fc21883eb0086313c0bd82d1110d010e02980b70ef2331488c84410af6010c3b48775088a348c68d8c81093a133a021c0430aa2166c2c785950ff2018a2cdc0430aa2154c46c87fb0b36018a2bdc5510aa6165c2c988d88883014c05b8779198a44642bd87690eea13546918c4d1a3a1054220457b8ba61734029843100a2010c05b8779198a154c2bd913700c61fdc3fe87fb0e1e31b22bdc0b70ef215442ab87b50eba3edc031816b006e32f2047c08f00060af40cac1531031023e00181530006189488e809907fe331488c8c9b1932325c647808f02d607cc4bc8c910c3e0b146468c8b014a00dc0118087032a30fc23780450af6471240cc16b19211bfe04c80410ca215442aa807d00f6019c03a86fe8fa7054c04747c380d2416a3d7c621187630e461481290a6207b407b47798252046c6414725893a03da387c61f1886105467146258252049c67b4621806e00cc61445b98ca618fc166458d81a6456a2a0c035006e316a256cb730b1e2dc2242ca3d0b1a28d20bdcd2922be347a091ccc902f633c2083c5490dc1023e64c8c9b0d22323a001c0990c4a000c0838123011e194431f807d027a2e2a083c123020d06de2808adc82eb144c95441238aa2155403c85b8820f04d4047c5410349020e077912e8093227c0d240038006026432885510aaa18fc620808f079e465c0ba912921e201240418490809302640018c4102ea023c1e7905b194a328c0f78caf01aa316409180350aaa15448cb846f079e0e3c02680410ba617142ab81fb0402328464f8049090a32c42058087005e03ac083870d0e1e3dd40db8f2f05ae12b46384485897e12120bac5510aaa023c1e7838f232e013402085d30b8a155c0ba840b010e0424017408f8f86023a0bac3ff0f5e309a047ccb30fa6327c0f68037009a01042a98557195e0efc047903b196205d46518bfb10320354310872523c231c40788f5b010e43b488990571941188606a877d207632c4297844507d60fd48c38c2682eb023c81d8cb1195e32cc02680410aa6155c2aa8121194218840678c27010e00bc0788c7102ea329434882d7147a) (q (ReplayFast.packedGroup 6 0x48c00a80130295048e00b806f003201cc09181d7114a148427588970a4e0d2c4488f870a52131c45083a7040622120ebc1d7057614842db42bb94ea075e03780730a5a13ac0eb4203872e3bc20ebc1d7099601bc0388203106e0bbc1758ece8407406c277883e83af13bc4624123802e048c0eb886510960e344678203119e186437082bb0a4622ea15dc13111c219942a6845d0a0648c443f881307be40da101c88f00de01b4039852d09d6115c4bc843906621b2c01e80411dc23b9423c8dec83af005c09181d710be406c42341d7802e048c16f8017024601c4039850503ae16b42ac81ca83af005c091850500de01cc29684eb099600f402081cb0b2e37d423d8eec839f213480d88688397072c80d81cd90ba04c443441cb908604c442641238d96215441d88a500de00f401d807105d60cc41779250802f086c0c2834702464a1c1a3821b002e20ec039806f00e201b445282eb05de072409886d5114622742d681a5112e165c0d18e58839314843704123830a0d1c10d81230d56072400b86ab1565072655990448247061430c8347043601b401d801300320104039812306120c34822865315661b5435881c913ea09fc2168457080e0fa20e4c06d00e20ca41514123843606141a38017039607241948122839701c403782ef00e6213448082eb071a13ac0be92dd259619c200bc61900de01b403880731f0e005c0c882828393186403680710546064413f418f909e22b4481901b10d50616481884f142e0004155886a82ff00f402084d7091d04c633385f2824708442fd915481bb014402685db0b9e0a0a02dc0dd00b504861e192de820f051c159921c80bf02442ee405b878a108c22940559e7a40e40ea40498ace45f2008c4810912195a006c00d00b606840088c7101820122006c011001a000c1bc85d30b8a015402d81a1002231c40608fc50022321402d81a118e20034060800306f2194431f8c830882123423a817f016245248de8c6f16b2062c0ac913280b706840088c710a7e0044006800306f2174c2e280559902032402a8c3c8023004402d853f002203047e2800d020e030478c802300be004400183790ca215442ab863f091a430c0d2807b038a16e2083c01101823f1400183790c7e1944246914901632d1404cd1b32375017e008805b0a7e0304856405b8022003402d800306f2174c32885c50c7e101424a904f229209da02dc00d0182000c1bc85d30b8a016c895800306f2174c32985510b8a155c31f810700be1ed41648247080a492a02dc011026a0034060800306f2194431f805b020e430c02f8203215a123400183790ba6171426e840522fe029a02fd15118860324672405b8b8a174c0018379018244ac0064011801a068400183790ba617140088caf0192310402ac405230d00460d08121191203bc02f800d018219443298011003a008c0818f19030a01541e987490342003402f8121191203bc00880c100463c640c28c9f00aa2454650822300b607242b0872120ad01560d0800306f2350c001865106f2154431f85130a1a14045b38f79177d00460d08c89001a15442ab81071882031c0428ca30f6a026464f8685031e000c0d08cad06da32cc02a805d007232845f381a900221b8c39e872b22de02c40e64121801a068400183790aa2154c2ab8121195e048c098810700a2014c62080c719461ed404c8d4317ce2362091c1a1001a03cc0c88c41018e328c41e8c58824300340d085510aae048a02fc00d034215442ab805f024232bc091c0c901aa3104651810703021ed41674121801a030402f91bd2292068400183790ca2194c2a8863f024203cc62c849508f62e0c0b88ca7049a350c5bf82cc824306842a98131020e01ac028805311ea31045f380c72252328a02fc00d0342016c02e80c100060de42a885c50aae18fc64480ef0242017c0838c41018e328c3da8099193e350c09191490d761e7414d82a304be07dc65081c9021e1cbc8d741238132048c0c7c41f0575017e09081a119120034060800306f2008c78c914900be063c0e781cb223a350a0e7c0031962110423a817f16c21274656418f8342008c06081851e31017e328800d0242008c32981030342030478c91491912000c1bc863f08de12348d481cb00be0616126818480bf030400680a707d63c6407781a100b6017c0018379031e091c65180c718820e4c656836d06fa1d9c6a18b7f03f607242b041cb8aa22f4427a853717d1063e0d0818582be329a090c1a1191200342ea8653195e032406a8c411946048484a87e119424524653830b033232a416d82f313fd048e2a885530aae30040cd81d717cd041e01d85570aaa1c7a006c1cb001a03340618c430342061c651400d89a2109c220817f0396030c0d0800306f215442a98099020e003434292b718e231046588cb319422f9c65682db093a32a45d58fe9031e0afc844400d820e10bc0e580c3034203040068121215a3102006c10709a20264213844102fe068402d805f00ba000c09192b7196232845f38cad06da12741ce871d0ee600340e741238396030c0d08c71030e30f2083c4d10132109c220817f085e072c06181a10aa61a1409183ff020e320c6428c7911a206121ffc3ff1949041e083818b0b710ffe2a98cb119662f9c0c2c6911479041e88b91490d0a0264220817f0aa6) (ReplayFast.packedGroup 6 0x6940098185002a005c83c803d0346141c410880b06660a1c1cf81411b79005655188ce80270064037806d034a005c1959079064e0054009881b10b2201c0d18287029600ea0bfc33106e104c600b8a41051a200201dc03d00763ef2094c017041e083440040739b8e05bc6ab40198262006400b8829025201c4037806d00e623ac0e6803b11b605fc43b8257113a3d042fd851d053a203444484530512027421b8d6e84af04c400c88c102fe13dc43b417f803204c446081cd221e13ec44e4019839a005c00c882502fe207488784fb104105fe00b84ff1049006600c8129118a153429688cd0bc205fc27d88a482ff181446286a1039a443c7a0916d10fe17ec18783db0dda204a00cc01700da01c41508019051a0a1c12b880e803307340988129003201c403985ad06ca23fc0bf858f11da488c28e8519074505fe01e803b02fd0d962cb8eba839b04c4094801700da00f401d807100e61b5441988e9120623fc15085ad051a165c0bfcd7302de376a094c365026205fc1f4867508461fb43f487f10e6e1d3c3b1833b0252236c0e6885f04ae4824107880f061e483480241cd87fe0d92094c3e906ca05fc09490e5073a0ffc0e6439d82fe0fa4872833b0cea108c3f887630fd21d3c3f6873706ca04c412b9209073a2032211d2bf02fd0fa60bf83e91eca212a1f4c36507d221941ffc32724110fa64bc817f06ca1fb43f887630fd21d3c39b833b04ae4824409839d861e482a1b2c12911f605fc14683648727055471443658252240433a812911f605fc30790e5257e239c3f685670f320c8e01f8041251a15ac2ef9216861b0514412417f82fe005c09488311056180412b880106460c9c1864323802e04a44188257100220ac300817f0ace00f401f8f0d061b205c3ab881a84af005c036807106560a8492d417f8ace005c01e803f061e3c3440b881b1f0a20ba094c17f002e04a428988208253095c09485e3061a20dc18d82ba861b0d94094425782fe0c341ce812904ae0c8c1c9880506cb0a341b2439d8cb2198c33082f311390e4e09483230512082c18685e30c0200ec020836506763fdc18f8f57213218543ef84330ce62114207826886cb0c3409485e30c0200ec0208f650fda1e649208626864704a4186825702fe180400b8821102e200433186810672426212bc01700da00ec01f80710bfa08541508256861b144c0bf851510dd0aee1a0832282ff0c3401e803b0082123c167803d0082123c25f85150252180401f887f0cb605fc5c9858b23d221da094c12905750c8e10787ee85770c8c00b806d00e221f440782a10a26228c01f8f0511b619842b382bb002e20ac01d8253142a0c3c7e3885e8647144c00b803d007e159c451882b10fa3c1446d86611f86217c78682ab061e29ec143833b06450c6618c874c86470b947dd430986720a447c9921e85e700fc02085f50ad90b663008622839718047b0412989fa230a00bc01705b20ffc1848129039613e441f41298252072c19182f282530ffc17583ff0252072c00b8fc10fba1e3434f86750a9a196c34b82a90f8a0a9450b42a980de00f4020807108e611c41778de0851f2274421901b10b904a600b81cb07fe0bcc32d8ff70fc61d8c3ee878d0e820c7c2f7867504be00c41c9884705d60ce48fa9031071a18541b283c1025207c4147859f05521dfc02380628727005c0e583ff05e6196c7fb87d71dee180490f86c1074e20da179c1cb07fe196c00b803f00820bcc1c983e90f362234406858b0ad217d41ce43e98726203a1cec50f10110e4e179801703960ffc35586bd00de010403886d907260e742fe85f710fa236c1bd82ef108e0bac765439d8726005c0e5821107fe00ec01f825722aa0a14187839d11b63f043f18763071a211a1cec04120190e4e108801703960ffc32d8675007600fc02086010bc60e4c12b9155050a0c3c7c0873b0fbe1e64311858b0b2e15a419c884287270bcc00b81cb07fe196c2fe85f70f360bcc0e5850f10ed0bce1ff81cb05b2005c01f80411016228c446858b0b2e36dc44e41cb85b20fa417981cb002e4824193832b0726201a0e5c1cb04460e9c16f41cb873a072a1ffc2d907d3229427d88c4873b153416c8017073a22943329209064e0c3c432820d118a117c42586810fc90e76904839d0cba005c33a8327106e0bac19c920510bd0e7616c80171f0a20ec00b8a171f0a0a9419a8ff5108d072e09882d9113a2384904832703950c2641d8f85074e2152179c2d9115224041d381ce85b30bcc16c84ff07d2005a179c2d909fe231216cc30d007a00ec02082d905e621fa16cc30d002e00fc02082d9061221dc09891e91106162c43e865b0c0205fe33a803d0082123c0bf84bf10e223f434942d9861a00f401d804105e619742a680170cea0e7425f84d705b21f2487a887c85b321c400b869f1dee1dc443a84610fb21b0c31d82d910710fa641f8f8510ae0e9e1558a16873b00f4020848e87273e14402438d86720bac1b1430d8ace0612184c03d00760104179c48f059f14dc203418580de00f4020807305e5005e00b82cf03090bce24790d709290b3e29082ce85bf0cb490442cf80de00f402080730a4e13a424742bb8bbe17a42f1928d11b5080e01e80410929075e01e80410ace29ec0c7c6550929048e31e86470929005e00b818f002e))))) (q (q (q (ReplayFast.packedGroup 6 0xa3448646ff9f821984687466f85220a3448543cf8c8e2714337829e870b19241e7928109660dbc1c28a848123013404881ad053d1a7e34f8de28ddb014c1e180808dc703b408943759fe20e8c1ba84948457011c11546d5809a02fc93a829e8d470a4414688028d3f0d546f6469d8266045a34bc0391fc1036609e80d9034907c636586da812f10548d28707012d079e21686da8153090c05441e38d2e079c0f881e31d15079e34b8e7f03ce3a8234bc1e503e607bc74146939d1a078c751467ba4963c642fa91748ce32c3c5ba426392f210f421c8ac8800f098c00346659a5e36440aa8d988cc7062436946599b4a10547594393872635d232ac2eb061119061c0802e8c7b05cc6b2463b82b23742318c13b01ce080a18cc20d063118be30b90368c573d747b240b381de0ef404192cb016512363218655091918961b691888c47174c2e68430873710548d287070735188607183cb2321184607483d308a517de13891dc8ac706ac1398051079e158c799823707c245ea2f9c6350b7d0bf60a282fc817b186c05e45df9cd60fdc6b045cf8b8a1aca2ddc435129d16e621e85b88b23036c04041fb80a207ec04040bd817a3db2113c2270b2116e621b894c8b3f0764141459b80f201fc14e40318062410c55040318062294c21c8a4a8b3338a471e861f1c7d164673c82291afd16362e585c30f050d061a089df154d0d068dc8341067e265a2b4d17f2302052a2aac96b0aaa14044c1455592d616342aa892d0b220bfc2b385688b2325ac2c884fb12b116462c889830aaa24b415583270616172c77a45918a0225aa2aac555130a26047c2891e8b1b25fc4c085910b19165636f87c68b1b247c2aa89851f0a24b42c682eb0672260c36c91f71d920c3c93082ab1ece2ac448845918aaa261448f8f85233224b22c6c65b2332260a2c2c3371d0d15562aa896a8ad3479427f893e8ac34ac490f455f8ace0c9c95e45598cae12341bc80028aab140427d84f509fe260c4ac8975127e1b5488742c3a38240d20ffc2c30ace01ec0ff917d0595150632e876d0f1a157c34a81b505ca0b221f6c601041a0a4419a83110d82140c31887b707d9148e03e90108a1f0804103822e89ef4a0447944d3a2ea46b2102c20515da0fac28a84f68167047c2698fb10075010e19c8ef9171900263c987971e860bea003c1e311561c0c05980070012010a271c139090e138a282c1452009140e106860105224b0491444fd815602b4011903e89f30f2c22943a58666439a12dc5f7042a0c9492981c31e12096a0eec1db03ba01fc01683a489ef08141f48bc68027004c30844d5802640ba268c0130f010e0e00983828897004c22543e580260f92259c013239511e60098f9088e7004c45a4469802611a2238c0131fa911b60098fd688bf004c7e843e180260f8214fc013053d11760098f26805f004c017408180260202115c11f0e49089e11582271acd11064cd8343068227f2217c65125ae000a216c6a72585109e1408faa851f0474087404b80960a3a024c13900910bf633f82fc8847178455643ff8aea2c7a1f7c67b25a504a6326812887d313d42cc43db8b9e161204bc3af012d0f6618f8ab483c307848d743a7818620521cfc567201d0e762b38ffe8593159c16442cb8ace0b2a1ccc31724150bee35182fa86e3084491b436586624862191c5cf21f90c362b390dc85eb197486c42f38cba483a171c3d323b10b7e01c9176859b0c4425942a995b2000a152c33124990a3e06984d48517019c029804f00d618f4320866920650a262e185c90861095e31e8641097908be2b382cc8407004c4b34011827200440244017802e2f7427f8b14802f145400b400b8e0a1d9405a800b0731075e24381392031073e8f580a7049645d20e6c6a9055643fa0c2c0bd0c360d147ef41318cb6198c5b541298272120402440718bc219e426390ee80df180c3cc8777086e0f62036c5e704160a241174041804e00ac0a5403f807a39a41aa8e5a807b0d842dd403b823e0442018c43d086e298a00cc21b04f5005e2808af28027005c0098019105200ec4174019874e005c009881b102e0a9c0188019062a17a4330830d1fdd00ee00c8031074e005c009881b062a00fc0208731201a177c01d812900da3ea2018c3a7002e004c40d8331102d004e1d380130262004c1d38041007a201c806885d003248241878fc10fc61d8c3ee878d0e821f5c43286610a9a1fd434e8031142e20dc152867b05d64b4c16e91f5206218ec1b182e3023e078c1e0849b05520a2c07b4013874e0064037804100e20c541998013201a061450b82ef054a4a647a187e31f82075c14741858026010480688e1003248044254013874e004c16f403d874e00f41998131866e20da01ec03d050e006418f83a7026221747dd883705d62192098c03d04160a1c00c831f0bde01b47d48fc111c101b63eb87e31e1e1d8c17a8363054a0b9453d403d80da0ccc01e406d807e01042b3856b0b160bcc105828700320c7c2f783a70d3a217c4298605064643dc3dc862b0e6a0fbc445403d803200f40368f83108d01b600c865b12f100f601f80410ace15ac2c5828700320c7c302832321ee1ee431792ce8077005c5208131101d00661d380131202159c50b81cf0caa080c45440158bb61022009d209003201bc03685670656) (q (ReplayFast.packedGroup 6 0xf3e2b385cd0d4e13a41e6840f0c860f3a2b5c61f1dd51476034864086eb039c06f895a800f3adc74c8ecd1c2236cc063811d000d0b4e16d82d71d9101ee7068dfd05a6381202bc05700460dd428e8f150d7217ec03d9169054615aa28ec37504ed12166b081731cbd078e0f1863d1cc90dd6290805700460dce8b682048473102c2cc8151029a37aa02bc02306e6015c03d916904ee47cc151405786e61c2c1ba85290a4204e42748fed0e3a0a04244848700461a9c3d78677057a091c1248057239218641a586b30c8a44447e282390bee121471f8d8f029e39ca1b9c37500461a9c28e87d506e6168c88e8689002114761ba813906e60f54273911d090e122424083d507d216ac10086a700220fa436785a32212402c2e5842686e7008c38583730a3a16621b9c37500461c2c1b9818702721c74398437386ea008c888870b21660a041b947219aea363c30f8d8a86e7143c35380111f8a1b3c0cd4239a1661ebc33b8249047218641a5828306e6066c0ec813323c5169e2d38ddc8cc705343b643758046198c270853b0e420dd2331c02306ea198c390c54315fd198e29d86630c3219da1bac37504ee0dd401187d50ad7008c385807b207a1664270851d8a761c921bac0230ad619a43ea86b30b86198c390870b0046147426e837523a21cc2390c56b0cd2008c35985c30cc61f5438585ad0e61198e39083cd0246198a398c5990e4b054c20547218a764292385c3d10a6e1a7629184e88b4f37e430f8df28ad714841024543848e492a287c5530aa2447c38544b3804e00948c58fe2885f0cb493c839d0556154c385850f0b4d109e943832c88173c9472743cfa196066a1c2c16502d6054c6e04359a30605ac0b98d56804714a40114255823a203200ac5cb0029008e011880a80bf0aac12a40238a72017c3f786cb05023c6401191bd212a3f1434e819a8603078c3fe815f02e635220f1c16b1001017e02f81e3090e150c20341e38a72017c1408b870ace1a9c37085f9080e102c1e6838107c613a403384b30d8e10ba02fc53900bd049e1898321063a24d2049c16b02d235fa02fc05f012604e414090b300261c749118487084e159c3f787650dc21ebc3e990a30e4a1c843fd40938fde1ebc2b3805f02721c7424382c50ad60af41408fc5057213a403590b30026488c0848481084e11bc35386c70cae155c34d8bfb03b2449c0f1812680bf14e402f407380e605a40b28d3c81231404383405f80be42ac3b4405f8f061b2436386cb215642cc21385670fde1b843d786b1064e1fd402f90a306b1017e858871d0b5a04cc3c186c90d96159c353819b00be125439880911fb60f3a02fc6cb03361b2436386a701260c0402f83848a87150c37b480f9fe20e2c7f547c78b8a174c202476786aa3912320c3e10c820dda217c42f0f8d1cbe25982ca86a70d4c39787671c99203616b800688e711cc659480b8a721382404c139210d01ee03f807a900f01ac03384e68ef30ab4117407b80f6139a226cfed089a488a3b9cd4d02c236fa008c2b900210fa615c8f20840b0fa4102476f994e057c64447658a8e42aa3a6cdd702ae3892392c7650ee51a6e0c6819708bd049e227800d08e61c944028f35024e1a6a392c00d186e33043bc874c8807100c2868724889b11341d1802d03a912163b787210f021212402cac7167e2b1c21b8af88eaf1d5c0b58ec090070224079814a900305a40a98d4e8ffb356c0ae8e168ff71fec0b4816b1b011fee6b181731cc51fe68da80a68fef172480e42598b8609623b4c7f70ed205c40b98d3a8fef05ac0b281691a811da66ad816f1b9515fe2cb859316090d666de857f0c3e0d64733457f8afe05940a98dc28aff15fc3b443739fda0dca049c09325551fbe7d287ee8feb1a9c93447ef8a721b823f2c3c707511f1e18084068cef2ecc33b84e88f6f068c39243fb87f6048a397c7c70e5d1a6e001816907e21eda2bfc1591c350dce353844d24460dcc2bf43598c3e0d841ac8ec48d3317f420546298d3218a434d47e38c3e354a3f0c27904fe01442ed8219043a0dda3edc66d217d093e8d18dfe847b093c11e47c98b9249fa131c2630b6d0dde017829f06ed0d4e1a98e668edf1c9420185970b2613cc5e543538f923b141a98ebe8edb1dbc3b6440393f2100c60047d987aa3dca3e9cf2307aa1dd2213c543084d1f261ab835d1da51f1e1ac83611d8d16b61ea85ad23a201ec3c347c5a14248d23d7c5a50f5d1ede2ad8c288f5f0a047be84e88f3b350c87685548f37243c383828d052213c44844787878e1f6a3c1c63f085d1e063c08ec51c160b5c74947818f02380c1698dfa8f030b5416d8e888c8714a489c418f8c86063a3bfc5cb215d1de608d81271c05166e2cd925909d11d9e30f926b0ecd1d963b28ebf06be3a7a3bac5ab0b46080494847739c9239541ad8e5e8ee318647b647698ed237323b7c36106b2377a3b6cdd506ae374a3b4cdc70c3e373a3b3ce430c3e39623b2c35d06c23a9a3abd26b06ba3aa21b9c37307451d3600183f70ab700dc2ad83bb20c51d262e58219042240b2067c0cf018636ca390c7210e4b1c942db472b81a61caa3a0c13f03f20bba2c8c04d0b211cf602880808e5f3a841ab8eac8e5703146d947258b262f8a390c2630b2e2b1a38fc5311d691c761ea84e88e1f056471447078522) (ReplayFast.packedGroup 6 0xfb62f283ec886f046c088440b823243121fdc1190dc504a6323812884d31814134438f8fce114a15acb49086e2c0a0fdc56b1dcd051e8ba83fa8147028c15e80a3253e0ad4051814708c61e0c0fd84630146102c23f87d50b8d0ad60a38463056a3ed42b38494856b028c0a384630f062bfc0fdc6430dbe0ad4216414791f2028e0fd8147071e12a40fd80a3090e18ec2fb82050d4a10bc008438f89b20e3a051c147213a028a0fdc0b1028e12ac80481fa895740247e280a38c76028c0914403865642521c7c525216907ee09c832b0769051e1c782050146051c0fd84030c76121c24484d90d4a10bc008868d0eea143a201c38f08062b6a217c63f0b9d100e94d80a303f6051c09c91ed0d4a12a4024840317f50e3e0fd81470272101c1e6848709d507ee0fd8525089d07ee1c7814703f6121c37080f90ae233b42548010871f051c1e891cc83f70f4435291cd090e443c2b886630021051e0a3863b03f6028c1c784d90af2136c0d28077040a1f54217438f828e18ec0fd8463014611041c78fc500ee10be81e850e871f03e40a341fba536051a0a5c0e708ad051e051835281ff12ac0cd40a38322177c31d838f014619a488786b304a2486a051c525071e02242ef84d9216a028c079908b02960c9405584a90bed028e1c78205213a177c26c838f216a0e3c04480ff0bbe136426d84630c7612a4253842f0902093411f80a3028e07ec205438f8a4a05f431d859f0bbe19a435985c50faa443c352844f071e004434685a30b110e3e2ef84d90c76167c3ea910f0cd2118c24a838f0d6617ec2e185cb00820bfc7a5879a8b8f1104102459f8bbe118c31d84a902fa167c62985c68bbf202431d900901621f549338fc50bbe102a1ffc5b707fe2d7a1e7c03f079e3aba0eec57d03b9103e3528329081d1a7627a850b0a0e2b4233bc1a3082d198e34586de881f103c0a546438d5e1b8231dc5270dbd177e2928b8e8bb3176427a8507138117664e784fb1385171e1628011073a171c2ec906e87f70fec78c43df87be46d22e8cbef0a022f022e5cd7502de377228ec61b0ba2476a167c2cf0a2629920fdcf0503f640f40d9851c888319b4867433d8882172c55e833d148d172e22089e88b3724dc00089208aff15fc2cd42d99ea63d5416c45a1824216843e6427b8b86172c13d43f587ea177a201c15302d2100c6a841c183821f6a30fc50d09ea275a201c7e31a950e1630f8403070a057c6dd461f88060e146e545f78f8e00442e385d7080912161ef82890809024e04984848b9347543b4435386a617246a4816f1b7517260ae81591a750f9e3c084f50a16280a10bc3e7042d16c60b9815f1a9516b601281af0b61166e5868b088a1f1c840ae859889cf039c2a28b8689030cb4126822e87130e242878dd08713059424042cf964613ec59e40d5819203546d240078c3e001a050c3d10d39015e3b9814f029a34fa011c6a700ae028401182cf0a42422c07980890502278437b87f9237a229c92285c903263ff404a42cf8046028409c82cf09ce479c2fb42cf890e0b3c1c4437387a2101a011c0570046420c29082808047015c0508139210e015c01185ad0b36008c29083728b37148402b817d0e16008c2cd832b04090fd61fa83f11abd187e7088e9905ae3b32050c02300ae02842d6c1930a423e1c858440b881605942d3423d824245ec21840a180ae008c0c9817d0a4241fc27085ad0142443c77d8023079a13a409f8f87047916b629080570502420c2d645f7879a101a2d6c0570046167e0be8afe8b371ebc2c4c72102d2102a287c16b1bd512060b88e64889b03140658d3686af0d5c757440fa292040202bc52100ad100e0b8838502b2385a11ccf870ee1048e11c812302a6371202bc05709c1058e0a681631c690fee2fe823f0bb90fa61ef91da879f393c1ab8ea287131bdc243840686a705940a981691a7108e60b281238c763872050d24502461b4a02bc0a100ae0d2c33b4057a166015c011910f1f0e42c477d8239027242ac177823d880639cc77583571da108e602b80231f0e42c477d8281221e3f1420741978c8a0fea050c0a120fe42cc02b8023221e065c09c848909d21c747f68389080608e40c482ef0eae102a11cc02300ae443c0cb813909d23fb438e8489071241fc20180a10e3a42cc1408fc505de0d4a0cbc023216641fc28780a1050214a402b86a7032e1b3c3688189069608e47f6880f089a16b478285f503ea16241ed83a3081208f482a4239a16208e20cbc0a120fe42cc0118f872162065c30c8f6d030e08e20cbc0231f0e0f3a050d07f2166015c35380a1090e122424087c70efe491420383e900221b3c0cb80a5048e0094043859f0b35065e050907f004604e438e82811f8a1cc2050d0b300ae008c88780a10c92065c33b9045065a0904851822e881f100c6fc8e73029a38fa0cbc05701421a2429487e50d9e1b34323864913c242cc2078f6d032e02ec0818641043209ec78b8741045d103e05086890d9e0f3e01190b120fe16641408fc50816103c858840b0b3242cc0cd813305de198a050d07f13c242cc294802300ae443c35391c9079e06641a48677065a143c05085671e0e16b422687e503b6084c14f8641055e195a1e7d0ab00ae008c7c390b10da6472483f8677081616641e781330336103e321814f0e41))) (q (ReplayFast.packedGroup 6 0xa92174c05705d20d2c95a83df0a5216dc96485e30cb60c2635687df0f520c22174d2b50b9e0f7c2db865b0bc61ab43eb8f0f05d10c26280839485d31404172c9cf1e7e288a16cc501139d015e02b82e505b218245af42e580ae175a16cc0570a8506863f687e90fe21cdc7b1876306ce07f42d98f68813f2ea45e38789168d015e02b81a1013e2f0c27f910115f9027e02b81a1064e159c04f86df1ce9053e06486fc813f0b6402b81a1064e492495c829b00be161c18e8d6b013e027433f89b906761efc5548ea505ca053c0c9835c85b3068402b83291e890686058876d07be19fc02b85050032180495d81a1068a485410286bf0fd61e34119877117d228c417985b683430064282867f257611bc36e829b25723ae42a088d311aa28c44ee897b06720c2455485e705b20bac17382e903420f047cd45418cfe14043b945058c56015e02b8505161e29ca282c05716be015c5878b5716ca0c4c2f944b38f721f043a787350ec60e62228c60708a101be2f2806e80af015c07f86090da507f60a984ec80af015c07f85b71f0a07f48fd832b1446286c471891d0943051428241fd8b6e3e1451184ff03f90e5e2cb8540872b2e645e087bd16690a8e4e789cb137a07060a2878882673c0c15240bf8c8a0702050c96915da3c1c5df40578b2216da00cc0a10d6604cc1a48023050242cc2db90ab072a0ac43bf82a30a5228b485182eb00ae076425986190031015e1a486131fda02fc2748f4b0272425402b43958142008c5d38bc308c216dc33c84bf028214a45a183dd09da1e443c2878d09420e541cb8bed0c261a242c1858b254218a2259ca2d17da276c0ed858480af015c3b241338142008c2948b43174e2f0c2308aa1028a0f7427687971e860a9451640bf85023fb42748133033612cc05f46b38142008c1ef45fba4e228aa1efc77517e90a2647185908143028427083df0cd20a0485586df221e2d2c35985fb0159028627083df0cd20a0485586df221e0284841852b03221acc57f82890daf04e43c343dfa1560a0436b90b30a561da45a581230dee138c09c8013040a0f7c04384848ed342ac14086d701fe08143b4862b23791da657f826384c604e4274475795421d5c0a2820f0666125a17cc2f90ed105366f58e65029a38d2012c0251e7a09fa3bfc32920a11dc63f485010dce1dc23bac50117851b16194898a85ef0cd417b86c48ee7273c3d589688a0b1e7c28247719f822efa3b6cb990a022ea23b4d271132d08de11b8d828ecf3bec54e47659b9235640aa8e14881f022420791bc88ab11542df475786262a82066cd891d5e03342d34255818e09523a0caa1028a2f0a390ce311bce05546be45a79d5e38346d68ec904aa3a520fdc1fb1d5d12ae2d384ab0e411cc65e184ff15f9132e58c84cb166118de0618f0a89cb07940f78e84889b11340618d9c86bf0a7c27241c18c7e194c328855882572c842638b18824304840e086ec824b047c092812b1b710d461a88e5d0ece39421aec35f1c420d7470f435f86be18da147c2d5051d00be14f9013005d1c964be891d067e24aa2dcc93d0b7225da07fc0ff0b6d175e2eb8bfc81ff03fc2eb8501151e3e14511423782d239920feca5316063e1450241ad83fa08dc6028f33053a06b48fc471f81c647ac7fd90908e3b0f7487d463d82d618f22e3c5c712f11c2e38f8e490a5e392a37fc0e3210510d603c92e4856b0ad421a427d83a609f234ac65d0d291b8e35d80b08da72a3c27f8a528d5f064c8cc43ed95ba0fb44af466395ae2d8c26384c11729191e15a8bf688a318345a0407d80fa1142302c6050a6214cc76c43518c8e0d441a78e428c8f394c1ad8e468c872954738852f1cdd18ee3c792828c57494c0c98ffc8c3b0f5c27646059cc214bc72f454d8a9a17843ca45f79dba177e2988e648baf14045e445cf8a022a3a2e5c1531c6903fe07f8aa48b8f41cc5c8426f89ea1434137404385d6010a2e1ca8f0002288a2cfca2900022a6a2ccc979157200045224591954e000451945898a1a13d45ec40ff81fe2ff22c3c96909fe24f22a1cb0309fe2f2226dcbf715423e14516447989ea142c5784435962610d45a7445394622fbc31589dc86e7000c1fb83f1186d0a5e5fe845317d509be5ee900317c1098e1e6837282c3000c1dd83af1a3d03fe7c28a308147028c07f91050a4e15442a986df02c215920ccc2d7140d05863db8cb481ff149429384a901fe1a9423c80a3097e066400891050dbe1f54887854304c605820ccc4a901fe1a940518049220a1624123819884c7098c15a8b931009066636f8afe82c3362c73781611be503fe29284a70952028c88280b10dc2136c26c852701fe013406d9167033206442c88427052e161c124826e81ff12a40519105016211e42cf859901fe0814231895b0ace0e7419682490d32175c934459f8146167c1238a01068a0cb22cfc193014644143708b4a84df09bc30e91dc8b13028c2d290091efa13aa15ac589056a10e456645998eba427407f447981460f44292876a84df11e465b826f19f9162621e82b484c33f2c13082651b4115e638b87ac87370ec41cd456b9be236240aa8e3a87270e4c6ee450f9c6e36140aa8dec86af16dc2ba8ad2807b00f41ab8ea2895705542cc44958f5a002c38c443781de10da23fcd8b02de37ca229c5e90dfd) (q (ReplayFast.packedGroup 6 0x8941ee84fb09da07f453c815f008627c2112c4fb14b904c600481310286089453f8a610bf23f743f58a71152e130c5c98a910cce12ec23e830f02ca010c4f942258012050c530822514de144452742259fba1fac3c682250a2229c2112ca4d14b20b9491e4143801204c40a18a6715722a1c306867f12f21afc3f48f63044a47ec1878a9507ba11840fe804313f5089652b84ff1529050e098800905460be40a1910f05f5050e098800905460be41ee860305f647ec1878143157a2a342308225065624dc1488f610f721f047b1876303fa4a241b442258b16165c77d8aaa828704c48fd860300120aec35f87ed0f32050c544822503960cac49342258b16165c77d8a828287002415d86030d7e1fa47b187ed0f321e8409891fb061e0f7400c846109da07f40a1815d062e0c2418c8043122e08944fb43198a7208ca112c5e70cba165c112854c862f0aec30186bf0fe21d8c3f587850fda1e6439b91fb061e11bc4338863061224cc2f38291039608b41b383690c4e0efc0f68339211a3e3c21d8f9b09450c2619591fa85f70bec27f8a5a85f70f7430182bb0d7e1fa47b1830908c20bec0af84ec861313fc52742fb8576180c35f87e91ec60f7423084ff03fa296402189ec85f30a8c3018a9b14fe2a5c7ac87ed05f229448fd830f065624a432a89f285f31e642118f01152224a419584ba85cb0bac4f642a394da297c3008a6914c23d643f8876309fe292c8fd830f06562494148838d13dd002600c8521001109a630682a283833e145084009826200242cc83131f4a25e40e0860d04d2074e7c28a2483832ce4597894f066a1282004c13105ca3e940e982f90002180c7d2859f028a0f742cd80090382288217cc60317be2eec4c8814507ba00240e042e582623e9430082f905ca0bec151c14507ba0a8a17dc60112be0fb41898335041a0a442f385030bf212cc875862701360f5c97042e592922c9c598820d05c90be617c8fdd0fda1fa43f887371ec61d3c3b181c1066a0e644b78f8512350be633f860105f218044a58317041a1b0419a907b0e663d44781839885f311547ac42f7a4563bea134c14507ba09a2174c15d1c6909f66be815d1c61086610c827c85cb19d48f740578662015a098c1310a3e006216ec33b0ae50aee33a867f1511015e32d805685470c4c134c6350c720bda107c99d1f0a279a0bfcb5121aa2c92098c0190a4204c2099c17f0549015e15380570cd504c60988133174214045de4133841e2e7c599860d1516287c19f868102663d42107c20f0a0229fa107c501173a3e1450c41318262083c5a98abf17c207043cb8f432465083e280859f17bd074e5a88001141d04c609881d314d62adc55d87b30fd23d8c54c846107ba07f4276815f008627fa0e9c3130c6a16fc7898bdc826304c40e985e30c023d643f486e7064214047d48a9683a7140454a4131841e0cd418d867f0a0204c495781d2841f0cd418d867f0a02083c4bc8b390cb618346049099179a14544b68f0715e1083e2f186010e760c64330865b12de2f3c783801683a7144c5b4417f9f120702050c31b0bc63d4c15d87e90dce437a04fc58b0b2e3bec5e9406f8c1a43e202bc5af0b6a126c39f83ee8033015c04f929500ae14a400c809f00de2e9c5408a1b173205142db8313054a0cc487482eb06ca3c3c4b0817f17461d6c10883630656436a037c019013e01bc550892f14c617fc2db85930f7a1e9c3dd8f611f4a24aa037c09f0032028423081450b6e0c4c107806f145a2d0c0e982a480df0514230806f062615d40a28b1d141643a41b284ff129a2cfc7838ac4841f11845a085fb03a70f74951406f87ba01ba050c5b717862f041ca85ff0b261e9c3dd8f61254901be2768faf0f79006602b8019174e2a045cc8529028a015c1898b2914360a943a987510eaa1e3437484fb16ae0f74344861300de13b42db8adf08b618b431983651fe62e8a00cc0570a52015c04f89c50d12184c35380190b6e15d433c820f04d2028423082a3154229cc94e8a630c060b743c9879900de294c18481d31ec218bc49542dd94c60f74301857514e61b4c0fe830903a618bc49585e70522425a0e9c6690aa60f6c1f181d307c203d41af42a38b6e051415183dd09da1e4c3cb8f4324e228b430182fb1f4a2472151c1451686282c87482a5129a1d5431786e90c3902862ba8a8f17862d945118b3521d20bac153833112d218bc1ed81c705ba1d0c3a2806f0fa20bcc050420f8aea09a41748461041e29cc4d4929d05f1083e172820f0eaa1ba415142e9951e2f0c51182e9139d09a6187831314e647ec369420f828a0ccc1079273092e1d4c2d983dd16860a3413442f988c20be43a987610f2649cc5508a63051a0f740fe836885f319e417c87910f2e1e347a192731542298c0378a53065247ea17cc4610cf20be41ee875709da07f4146814506d21b4c3af91fb0f1a0ca6184869504662a72184c58b0b2e1d9a17cca6316860ccc3d18fa512990ba615382eb074905fe5408ba502fe272a172c2e5028a0be204fc3df0b6e015c174834906520c245f782ab1ffa25ec2f385290bfe153c5e386a117522d1c1ee87bd0f4a3d8c3d89277013d0c2619485b700ae0ba41a485290bc6196c7fe92bb06110ca602b82e906924b22174c05705d22a945188529178e051404f87971e86) (ReplayFast.packedGroup 6 0x11a4195822d0a4e14a400c90ab06460b140c587c90d320812191d15302960f8c1ef40e981d21094191844e88f30ad476683551d6d074e7748ee71dc6383424e81d288d739bc0b48d8a88d30cac19280fe845b2d2c0be8193045a2bfa22ac00306f2486c92187c688a71394349444387da424214bcbf117d6163c14b409f813e46aa21dc4c7128510de2a885530b461b7c6968677196908de31e8236852b308414a443181ce3ca2169ce9505a638321a8c1a306a1108e16f8d0287af1b1c36487f482c7443c1eb41519dba14bc76d414d829a058c0a88dd0882712ac4bc86911b1e38fc0aa8df887db10940a543e38a5e11fa1efcd8d02de37da1edce391b0e05546f743d99b3634d40aa8d9287af19a43ea8fe4877f028c01143a59bb2389c0aa8d7085f30be402a439984b21fdc2184397884a1c7a037c06f087219ba1cace2d1bbe055c75e439385b63a321c6c39305460d542b54171871a057c0b88dc4842b08547fd438d9c6a05646f54383886e38d20b1c16302ae38720a8c1511b890da62c483de812f025c75b43659bba0d8e0b28e4e86c309847578e8504ce36921afc8bf0a02235a04bceb31b4a3ac404b8e28867b28bc3b8845282db0cf40ad816d1b7d0cf669f81571a990c260f6855a8567019c2344107820e27aa137c0e309a503fe13780fe83830704104c2dd067a42e44cf80011365070675e83091d49040e23582b3020506ee0dd8507041213d40e08a7080df01bc4f2435d86ba05740ac8d3e86bb35340b78dbe8677141c27a85d9066629c215ac031066a0ad207bc5b70aea225444c80f6865319c428384f516d10c6e81c86f504f105fe2e3843902fe29b218bc317259629dc21c8a5c863338dc0ad8d84862f25e421c8a68861336a470382551d1d0bee7198de902aa35fa17cc1ab0b590b7619a82dc85ef07e479e40b38a6a02ca012c27901be46547fd8024856b0ad432340f7877a03da175c0a305750b968138aa0857711e439842a39bca38bc0aa8d7a84d727544dd89d3139201c44e8424586620ccc4da899880fb01f48e9422580ca110a107c52323a5082e28584f514a1082627a850716dd07f628584f515b9074e0e98ac1087a2cba0e9c439209106ee27a850716d504ae260812a836b074c54a41a18a1a13d45ee41678a1613d457b4107841e26c2052c0a506c20d5470c815d1ab90416082816902a6352a082ce1302ba355a052c0a502d2054c6a640a59c2a05746ac409fa48e05440b38d4a80df0cec0dd406d8e0e274a00bc0190a3e00642908009002e01bc0368345014a0aac90e8141177a11845a983dd09da1e443c687930f323ff44c98c1b0c0613fc58b8a49183a0bac1798f61247a027c60640a5801201b403780170db20d147fe80a516662ed44b28291048a1fb43cc81cb1ee213ec2c58ae916c23bec5d7859717710296155921d0282118438e82ab243a05241a29249014a0ce4506406d80de005c36c806d0011027e2c58efb172d01b604f8bbd16a60f744f59093172e04140368992820b306c23082ab064a096c9298c0d028229242f084ed0d0e30741cb8790813f027c59989cd176a0f7419d828d143e1a0431589650536179c083409f88c219fc04f83dd020a263414d81a113c6244c2f3831d1fba3aac67487e90fe21e547b18763041213b40fe814106ce0cbc21341a188c219fc04f8105131a0f7419d92bf0fd21fc47b1876309da07f40af8366820f33a477f410587ba3ff4929832f028218ea04fc1a10c562542037c501002f1b640048017167a2e7c155806f020e0d1490e8ffd029225c404f8be1118e2f647ee87ed0f32072c2c5838317a2165c5ee409f92e22f8457a80ab013a289c19c8d8880df2f845cf867f167a275c95f87ed17c2275c19d860d1f9a18ac4eb8bd9051a1e6439c89710536082c13585e719d21704209928e802f002400b82bb00de027c2898b6e813f0d147fe8973044a1f743c68a2917be196c8fa809f17b501be15d89d900de25cc08281b50fbe08961ec8bde836b082c1438737205206d47828bd30f322f6c8e38bde80df276412d8bd300de303a082d09316dd01be5ef921317b5005e00486d90556005c037862b0a262d544aa867f0f5627041a29249243a05240528339142101be082862b05ca1fa4373806f12be0f645ce406f820a0c8431582e50fd21b9c3f687990c1a01bc7e085e31f5225bc17b8bce820b0c84082894b141208943f486e707b22cea112c33922062ce2082cffd04b60cbc1a282a2802f0024082862b044a145449d83d9002d089630687d71dee3f7411242e59fba28bc5ce40a582fa39a40b481651b1237c4052822d857a0f3a112cbb7143101b618e8b5307ba1a8427f8b17044a1e4c39b87cf181a3c140da806d183508962308b5309fe2c5c143831d07ba1a8427681fd02ba292419b83670ec21cdc3e78225045909165c68a1e83430c742308245137e3d6419d820b050e0682151cb2713762cdc30785e90cc20a8a15dc51515ed0a8e33f873a844b06d47828c0c8287185c13f406f92f225b45ec8bdb167219e432d85ef00dd002600c851f001104c66b6815d1c45002600c85210012050c1128009028604c415184fb14ed0a8e53f8a7112f2197c261902113f504c60a18009026208969318a7c826300240a18131044a13ec537422588c218047ac87e91ec6)))) (q (q (ReplayFast.packedGroup 6 0x17542e2842f22360a0c0c08403081a00947bf801080df001c0149149085e446c021800700060de421b85510aa6168c0149149052a0b143ce852700db068c00c4043880611540cd40298dc232d433b8564804f01ac3e1402582a605a461240118b8a174c0018379080a15446528c711a860fd40cc8ca0800f004403c80270022159c0be822522a61ffc0c181870312010c24c85270a4a271c36f814b202a009415c82c5026a1294257842900da4334861868d005600a42d581d9072209e400380cd012e4ae4130806e80db0b1415c86df0ace042487f85ab00da0c9c1589287044200bc102406d865a443c23c81fb1c763b9c05592cd0061009601387ff202a010c29291530296149c36f8011138e12640c48187030608940be807500da4a6c8298125011a037c0128ffb01b6109c0038453064e035407b83170b4e0cd40bf408d8dbe0e3203ac7ff138e06240be904f071901b6887832d084e01d41588103044212d43204043804e06240c381830ffe454c112817d0022159c8558019138e405403682b9058a062c09a81a50852010c294808d0dc21b2436386b1064e03d409590cd0cae101c2b68465086a0e8c91187e103b6025405283e6812b0aec3cd8130811b08e47c381db07520234193809503a6001c052c2450061023605d9052808714ac01381890ffe00444e390150dbe42ac00c905322a6089403681350852062c1628187033a159c05d83270086443c866866312a61a3c14482dd0155010e187804280db009c3ff90150022271c00c90ab0312061c0c1915302fa03f4294814b00da037c8279195004a3fec04680db084e17e40a386c9012b443c82980a5000d01b601391530a52052c3ff90150022271c00c90ab0312061c0be819d012a1b84364832706ba045c09190bd04fe036c19d806d04660d5433284f50a5e09ac1338e808247142c27a820b06aa280c166893a812b3e1c2d5809481fb009c3ff90150022271c00c90ab0312061c0c1915302fa1b7c82980fd01be413c0128ffb01b6109c2218007064e443c06a866305ba169a07ec02703121ffc00889c70dbe05f407e406d874a0f6427a826500d9045e287852f07b5010e285816709ea010a07ec7ff202a0e3204ac09520a5036e0fa877903a902ee27a824704e902ae6c48e7d04523aba04ac4130545009e008802700f31a947cb40758ace0cb421382ab08e1009e01381170d961b1c0088075212a02ac2b38353057a0ae416286570a52052404a829b01b63dbc05d86d480eb02ac01380110ace01d407e812305560c9c0d084a5095e07c436d82b1250e1b1c110847100f201ac034806500ce452c1a9412380ea149c09141498ace0d4c15e917d0b4a0252091c0fd03760ffa07ec075004e159c23180fd05560c9c0f340fd80ea009c008832d0d6203f436f84630ace1b2421685bd22ea0ab415782b9031e0e048718f1881fb009c03a84630156159c1a982b9085a1b7a021ca0300862bca03ac02700ea0c9c3704075804e004419686b10156159c08b86c90d8e4aac07e812322ea01d478c4123804e045c05592ab22220d4a08bc6df004d02ae013856701560c9c35883d70dbd03a685d922681571b84013c011004e42540d940278292159c01380ab097212c432b82b902450296052843916b902ae055802680eb01d408b40ab829244440914027804e4a9c05881b30156149429380270292066c1978011061e159c8878463065a0e741a281cd0ce612a424882c51e0a3f9c1bc86210c8616dc14b86fb0ba21b0c19e8771096d02ae0138149033600440558349254e0cb2055c0ab09c206cc008823e815706cc01381490022443c19682ab0246065c11f4079897a0acc8be4027829200442b380e9040a048c15c84a5169602ac05684fd004e01e4231816281d300440d980ad23d603a20e3d0c70e221bc20d9c1491695068625c84b10739052600885670282092415c81a1094a149c2928149064e200c953844f0c8611ac2db826f09b600c491685b88293068412482b9032614942938567094a0044196814901e60b1415c82bd040a02c41968303061e159c82090ff1fce19cc1bc83870366094432141b39e0a16dc0d98451052d06ce78285b706be0a5c01786bf03661fb43b881c70f522fbc33e8be884a31dac1e741a18492094440490870032068429482350c850686008824903424a9c16a4251864614a4128910f0032113c32183bf05750c8e128910f05ab0c9c00c819302ce082c19a8263834639a2128c2490022068600c8251040a13d413a81a10346098c2638e70851309e42c0851c84df0a242db4251a37a490c07442498326004457f875d237a417c1e74247898e068211fc0190a560e5c32141978ace075c0cb84a50dae1214295407b80f60b541c9422d87d214aa074c0e90031065e25286f68257120c8be401186561b8400840a58256132a04ac0a502090046192832b012a004484e80df2566069409a84811ed602c2008c095048e094411f8469064a065c15e852700320f3c35386d10d9e09bc00841978d4e159c091852724de0064080822d0d9a09bc0cb84e10c8504fe09f90b305dd090664e8153196d08b684186ff01d30a04321409588d208b412080951e76301c09a822f0c92472484f4095845a092423486a7064a2bfc5a580f30a4e006404a86cd01d200460088642845b) (q (ReplayFast.packedGroup 6 0x94c15f81668023056c108801100b2050c7fc81d88303083c1838c071e7604d416391b102cf1c8415a82fa81cb02540c4817d060e01bc1128183030e059c001cc071e76427c07281350c360b1c16581c30c9e0f940014167844a1ffc8a9830725aa056c09d842904a60afc0c7415b83020ab40b3407d812a06240be830700de083c3ff8183030e271c0ca815b032e01f40cc82b50822067c74d824f1b4638846ff811d0c6d067e0ae83551c55066675f83551d4d065e0c4818702fa0c1c04a806f0ffe271c0ad81270412016478d416184f208220adc18902fa0c1c037904f012a061c13e83070ffe271c82786df024e058402c82091b12056c71d4195831205f4183806f253d02560c4817d060e01bc0c385270a5200640ca87ff138e413c1078094814b0c4c0184095860e159c10286bb00b2025405282bb0f3616c475341958ace262c10240b981720d6c1ca418f84121c820c0c1d5038102e66ea81571c4501f63ff904f1afa35146988d4f1aee03bc1aa8085051e35ac38c8f3b01ca0a64382813504be458405c80c9082201f417d417f841205fc0c08d6d1a8e34cc12a8d688303056c1ad8e2282ff35e40ad8e2c82f7470c004400b8192105400541738ace41a20b3c1bd0591058e383927a82c30c3c35c414b8cb61852001c00303590526001871e828f000c33d41318006158a096c00303fd04ae00181ce8253000c094404980060122092c00313e9048e00190a88243000c1ce4117800645d2086c00308390406001826c81fb000c08040f78006433207ac003212103c600185dc81b7000c32b40cd9282487c48c40bf84b62d9a05bc0b712f102ee1f78083206102de0da8bda80bf494c02f40ab8496492a047c121232501e619b902480eb14fc1f6404581361132013c6170431004613d8370801b17241c24003804e0044006800306f2174c2e2863f008a1aec84e90ab081a0baa022c00d004e03e4008800306f21f1c10240278022003432580bf0162454c2a885530ffe16a421791490dbe009c066820f209e34a4692852f0175009e00183790f8e15c429490b480230044006800306f21f1c2a4854501b5004600680030022151c2a280f102490046006864b0aa217142a9863f017e04348a48b89209e168c07b800d187605bc0ae8c6b23fa326a006c00306f215442a98557015601e4034805100a6009c0068be71966232c46c8fe9038a452428688f4801b01e4028802700060de40558075004a023c2a98551002202dc2b8804507d611bc027800d00a605ac0cf8007084502de2858130811f01e403a802508de013c006802700a601440018379190a347c08d808f07d615c402282de811f01e405580650036029c0a3407580f2019c03580ab0f0613ac05b80750a62226a03cc00306f2023c2b880f5114e01e4001837901fa447465980f5011e0b147f481170f8e02ac37b80a30246154427a8bcc81eb000c07e911d19661e0c62c847b01e9048e07e911d196602ac20b40fd811e000c1bc80ab0ae2048c45380fc824702ac2e2863f0f061b8c0018379011e1f1c05587830ae2038c322863f0162103c07e408f815604ac066878300060de42a8808f025a052461383f7024613d40b98ca7058a3fa457741498156023c096814782d605a40038c30811f04ac08b80ab028e0dcc091808f184e05cc0038ca6811f14cc04741478b8a18fc10291490d7602b41758280819b15442a980cc825b47ac8a48204824716dc2a8855315f2163c57d41178156192c2a88553017e04ac01485070c9602fc07a812a81fb001c0ca40cd8052142c28381168157048c09685370a5a192c05f802700a60144027800306f219142e680ab01fa15c402280cd01ea15ec23a906709ed03360b0800d000600e46948c85019a347a096c12300060de43e3812d026244fc1b941318aa2154c440887b0b1e21e2096c04d00a6188c00183790f8e009c6928c4f07e20b4443640ab8c9602fc0554123820610bc29e8103085e14e4091412b8aa615442d184728247154c2a885a308e603de32580bf00060de43e380f5024611d407b41258aca048e2a985510afe2c1c1828b0a822f15442a98ad481ef0fc469140db8c9602fc00180db01ed043632580bf04ed040e296851b002d02ae0278053004e1d1c055817b0aa203f42bd82a911c903f63a3802700a6013c2a8855311722374477830502f502ee001841706ae02ec69240f78aca03d62a88553152615442a98a9e81e30fc469340db88ea34aa066c475045502de05b800281770fcc61d40b788ea4492055c0030aa221cc449837b116d023628d911080f306543b7407596b632c2037c52d0a360022021c06b00ca1162014c5b70aea12b2012c01d00ce0432008c5b71192163c46540078022060c0088025026a45340038011004a05f4112818b030e117c08485c500060de42e9840906e61a741ab4025800e154400886530aae00949598028804b191432886530c96159c0be8024805308bc12687ff03890096112818708d900460038011004a02dc2a885530b4610dc027800306f2191432886530c96159c23984170346322427a815918b20b140968d430ab20efc5e64025800e0044027829501e21a6a008c011057a001c0149149085e0a5488d80428023001c03785530ca61a1460b822f0052452414d85510b46000c1bc85cd0ba6) (ReplayFast.packedGroup 6 0x36c424e8db5093201440528da103ca0474033806b000a1fcc00a8db30762009c386880709d211bc29d840b1b3a365439584870dde1be4066402780a636c46d983b100a2013c05287f31b2e12746da8da103ca0474002804b1eea367429d8841087e212200ac04f1b2e014c6d8849d1b6a126403385370d05004e15080118282060c700817d030e06247148da51d5e03bc0098e8504ce0b6c00887030e2e1cb4147914503c202147514011830638040c3817d1c520624757801100263a1400a8eb9027a3694133849900fe458406a86831d6d005616d8da504ce126408f849d01723acc38d87190e521c148b0805d01aa074475b856f20e9004e0088499030638040be8e2901de062475781871b4a011c0a7807f00a2004c11c803b005a069c1588027035e06ac13f80bd1cee0eac01b8eb3093a3ae409e84e7002a020475b8375056900ee008849900fe00ec04690a51d71023600881831c021274759807f0932053c00c84c50312061c009825f1b4a05f4714804703b2015482c81431d76087421891951d6e35d406a8033074e1c0c8eb91e102aa3a8c0f68085811e377201dc01304be00440c18e0102fa38a40c38da50312011c0a783ad00763ae424e8eb3078a0f241e18eb71d763ac406a803922c21c0c8eb91e11d4607b417b8e770e9209fa01dc187029e05f47148da507a20f341e38eb71d623acc1b6919b0735004e0a781d502fa06241588012802b02141e883cd1d6e3ac48d2836d0e01004e0c48eaf029e076c7c38208802305f471481871b4a02140c18e0101de062475780111d7200ec38c870500263adc06a91a522e6458405a8eb31d0a097c20881dd02fa38a40c18e0101de004475c803b0e321c140c38da500263adc06a81891d5e02148b98e8522c2097c75d904703ea39da009c17d011a38a2008c1831c0205f40c48eaf030e36940a7813d02ea0044073816c802305f40c38175027a38a40c481831c02053c03f8eb7012e014c00984a7233a3c442158d7502ae3ac41f980110d3200548879287084e049c7554157894e01fc0b384e30e0615e46ee4097830e3adc06a81831c0205f46d2807f1d66025c0b483b1092a055a0bac3d1079a0f1c04b416d8e7a0204742827904ce1c8a046c07f031602320b4c1870cb1053e0a7814082af075c6ee414f80fe1ffa046c1591bb901fe03f8e01029e02346ee414f82b238a41b1807f02ee380203fc07f0281023e15f8e7680ff14b429f817d0a763ae40b48ddd00fe3adc714808f0a36055c237813501be0ed48f98174811f0ef40418e2880ff3adc7148157093a3acc24c81351c52037c0c38da501aa01fc1f583f1015a023c758407f893a3acc24f8499077a047c09a8047029e10447f88eb108ea01fc22e8ebb061239dc0b681f3057e3a8a0b6c047023e0c2401c83bd23c2018c7cd877d0eb21a4422282f506fd01fe03f81df07460dac34b416982fa1c3a0b3d1651fe2369406a815b882241b2047c6ed0b42023a07ec0fd24dd055e0ae8d748283393c01ec19d06ca054c714816b1d560af40b48d75007a0bfc401410f840e1172066cdaf1b660edc31240b981de0b6c08740a59b420b5c6cb4079961e00a644d80b914e600a45bd91f10692029400c4029817229cc1558567019a270c307889b003203945bc8a13064e1a041a18f5116ca1fa47b1802909aa1a340a0830d024207d422d83a109da0f7458e4029819a270c05c8a7314260d0c30786811ea21fb43d4873916e601e4305895704b600a2072c6ab0161033605880b914e630442af40b9815e2dec5098b75243e1fa43a782a516c902be2938018814b1a2c26840018a4a146c29382f10002170c2c8826914150276148809d128e1484148809d128e14a4148828d121202bc0a09285124602941988918815f0a441468909013a251c29380110696186414280b912463d2c7a6893b015e24e4230860307ba13b43c98777083210e4290893c81730a4404e894712320cc42908529014b0a4449e809d128e0a344848527004600441a58939089e10e421d8ee4813b0a4404e8923066a0c4c48c82c3028a24ea04ec291013a25141908919067201f44a1409d8522246406687eb0f1a250c1798f950aa902560bd8016802300440db8ae915ca2b9c04a8aeb0a5a00241939249136e439425d8ae0812b1484008407d8cb619d4957401183fa2b7a001c18902fa0c1c03787ff041e025400180190a4a004482789c700fa029401882b50b7235f4718809d028a2bb2052c3071da63a9c17d8199057e089c392407d860e029418c831d0e4900460c4817d060e01bc00180190a4a02541078187002202940ad82250ffe454c183807d01be10a48568135058e1d3418d820902ae1a7a03ec259063240e41a04003812a06240be830700de083c11287ff22a6060c0c3807d002203940528003017204ec214825304b2085c1cc81c3037a0afc11e869d0ace0a7c3c3849281734b5418380b90852094c0fa817e81734b541838135041202e2001c2250005039610780e502b7301c79d8135058e46c418c834f02d9039611287ff22a60c1c072815b01be10a409a874d05f21a7c0b0815782ae38da0adc30704a60c640de805502c1039611287ff22a60c1c09d842904b20c6481c8208802302540c4817d060e01bc10782250ffe454c0c1818701ca0604008813b0852))) (q (ReplayFast.packedGroup 6 0x399408d804722c61e2c1dc803280d307a402dc2bf1cf5003e11b800f1db6014c2a584871daa0fc426b84dd0272399402d852d08de0174704811b008e019c1b5836d1dae147c1d14067876e0df434b86f903be1dec009844501c20a4c008400f9cca14b4029846f00ba382408d85371dba019c0a98e3501121bfc8d083eb1daa0b041dc800f225d019e29b8edd00a601747048499093a3b5c20f83c50746159c7c6405380a64a5c081405380a63b7473292970a620262024cd0909520122029c13900a6399202dc0d300b63b6a02bc0cb00ae360a02dc0d1019603140338eab1b0636ac223805a80cf342406880cb018a3aac6c18dab230e44e41fc8401020101962b38fe680bb060c02e40519d8607ac0288e7a80bb39940c685ca80b74134111808701ae3424054823b049639ec08691390c22097c1388edf09f2016c7488ed51dae06a40dc90812181015e68480d301a2031476d8eab1b56461c84a85fd07f208ec0868101227101467618d0903ca07bc0f98e911d563b7c098802b00a1014e0a990871c6901468478131055e0424165404f86da0ebc1be404b87a611240094033899e126400c402d86de10841fe90590afa06bc20d80f080530a6c4e381f7229d00264d3800909ea26a2004c52d001200a44d9802d0a3226a2016c4f5134d00a601689af135a1af401489b1009626bc4d6892f0b261e640e58fa5120d00b601989ad135e1a340168a2f0fda269c01489b1135e26a43cc92391356199c35284ef09e226944d0846323f60e2c06d80a3091900b634689af135a19d401489b10d4a013c3f687eb0f421e344d384fb134a118c5bb86690aba036c01689aa809f00cc51789ae80971fb410482b6806714944d14029806600a44d44033935e012c35e89ad111a162c2cb89ab0066082403e404b8a3226ca019c31f01f6241a014c4f3134d00960128b6d00523e944aa402996d600a45b4402581ca012c5b4852d004a29c45b580331421012e012804b14e100a6012805314e1009602e89c116d600a45b78675257e1fa4373804f16da1eac01280bf12a9013e5b5802916de19d402e89c1257e1fb439b856700ae013c4aa85f123ca2b42027c5670d8900a602781a30a4200a2027c04f00ae017402689550536058c18e8e44809f0aac2b380570d5201445b6804f16aa1a2c09680f7202a0e7a02bc06500ae2dba032c00700ca0c9c5b64065809e14645aa405d80ba2dbc6088b6d00ca14640584065809e2d5202ed24900af2da41928955061e284432a8b6a809f1264355804f002d014e8748a1080a32da45b58521005214a42938b1b16aa01c45b380070975013e29680b0809b0d247fe404b86622842022c28d00210006000863080870004074402f800200ba01ec0010e5d00ee000837680430004101401f8002112a00ec00107c1006e000829e802700040404005842a42f2000c04f000214a401e81930076012c0228043003a006c00f8021000a004c3754001800200f401d834c800300f40c9834b00960004022804300a601345a5822d227d00f603f803b8c5601a4032803b053a012c01e801080770114000805100760614295404f808a0892025c04b008a1b7a025c04500ce01940d286c70d960004022801900ce019400d804d009e01a403592ab0ad200ec0908ffd1e320a7401e804300e604a43854045808a040c357806e808b14b404a80018a36149c36f80070096000428680448003015c00085b680af089411b806700ca01a4035862b2295012e14586b68087012c021806500d6149422b404b808614f4025806500a6013c03585370a2e095c1c740438096010c033806500ba015c0d2807f80ce0194026804f00d201ac2b4819a80af010c025805d00ae165202ec52d2332002202bc52100ca01ac29484568097040c025804511ad012e2868501117d010e0c980430a7e0894021c0570206019c02b804b00ca01a40358457008607c45a582412296048c294834c80af012c037804322364a9a025c065003601a41a2862b05423c6401e8104808b13d4463403d8d462044143882c80770d1c0254013809a013c294819b06960172002c9c5000a23bc43085270696015c45c4005809a014c0c48e6d008a00ec009843900a63bbc026800500ca01a4293834b00460a8401e88231de5004e009834b104d0176009881e80af20b42bb8848809703742c68124808b01340028053009e263c707403b809a001402980511d2e105474c40018002216a009c06500d2097c1468012806f0c841898aba80670a9c18a85e30cb6015c2da8fef0e7e1f2c8fa859d017500b615c84ba804f0a6c00840258bd20b8200ac98d002100160028da700ce01a41774005800a365401380051b2a013c6cb801500a202941fd8da10e361c9c0338065003601a4035914b0446415c6cf8f1f048600b2002c01500a2013c0528d97023a001438d8114800b0094032801b000a029c033806b00d2452c783822300a2368400f872720ae367c3da82c5005b00441ad8daa800b0054028804f014a36840f28d9700a636c40028d3700660094237802d007600dc067801500a2013c0528d97023a019c03281a501f214b46da912d022900de08e8036807700cc00a8051009e02946d081e51b2e04740028045006f3dd438c8114805b0ebc1d98daf090e36d2013c16f1a6d00560278d9700a6) (q (ReplayFast.packedGroup 6 0x11c7d28035004202ba01ac01f008e008c36f8236804701047d28803011246f482f803c803f3e9400f829b00b6008c30c803501c2015a01ac05b0601008e2b380470dbe1ad473a80ab03c5007e01a804b006a004400f805b013e014c293802280a7011c0578fa50d4a1b240a4870a803f007c7d28930803f00d4023801f1c8a38840d18740803f00d402980351b7a0b147d28105212a026c02381a306520aec27a8f05152a25b45e6820d0bd608c439b876106ce0ccc00f89d280a7011c057804a806b014c02382e500a600d40238bc3015e017a01acfa5006a425427a8163003f007c2b3804700b21b7a029c0530522011c02e81a300c20c4c0038e1680c30a44031805c80a70a447d2805d006a42542b3804700c605140b1805300b30d2c02c80070d75014e023805280bb3e940238969125602bc02e4035806a016c0f14035806a018403280471f4a13d44954065808e00d41488aa100c713d4030cfa512520a4454a403586a63e940238313006a02bc0d184f502c60d2c02d83511ab6397415f8e41066208a448d405f808e13d400c805d05222fdc134852516850176023814506263e944bb897d0ac2247202dc047000d015e7d286a5015a3c642fc811680a71b7c00f404b808e012a028cfa523bd013e1a49000806b011c36f403180620c442dc8035127210e44a0404b8dbe0042024c6df0001011614d8044808f01bc021c6af238500ee0e486d8805b049c0164039855a084c0de82c903f205ca01ac43d0b7500ae015804b1e3900ce0e48f86805f176c110821f007500b6196800080573bec1c585f51e3a10341e990b4802b0a6c00a401f803e4a5c193806e80430aec285809c803f001c94b400f8bf2010a005c07b05a500161c58f1d0bea442400f40018002001402b8e64800b00040608d09000a36ac06480c3018e3b6c6c18eab0a7e002c8a9807480170524095823b01e900160028deb02f2056471a4001801600840a8802100163b742ef80210a5a00042188ed680030004010852d00163b7402e8e09000a37ac0768119008e0ecc00780330056039c0178ed5089e0fac0e34001805a01740058edd1c12107c76b849d082236ac0028deb092a00840058edd098a0002017c3cb005d00b60168020805f077c028813b002500b60c3800b0bed0086015800b0042126400280190a7e3f240b8402180163b7402e8e09000a37ac07681190002003c0d884ce8003002c76e805d1c1200146f580ed023201841de83b907820ecc76d8ed51dbe3b5c1c480011d860084089871b0e2a1d2c384840b099a0bb2010c05d1c12342416b802d1d21003e0058edd000a11dc6f5400b805614ec007802f00423b6c02e8e09000a37ac08c8035027a1e1c76b80d91b5610540be800b1c6a00e47854035806a39940108edb1b56002c036403985ce04fc7614035800a06440a6400f805e003c0108edb00ba38240028deb01da04640238033075a0ec476b84a7214a0594732402f80423b6c069802f1cc900ce01a8f75099100be0108edb0192061c6d5400f800a37ac01783cd001d00be237825d0055002e02e8e09000a37ac07681190932129c0888ed70e320ec4005402b800a0e22010c00501f20e22007c47b1da900160078005025e3b6a002c0331c6a003c00280df005d0016002800f0a7600cc71a815d213a360a002c0331c6a00bc21981510066008400c8039252e0014019800f218600ac76e8e350042147c0c382cf1b56105476b8ff1074647fc76a9065258a11d45c0403988660544010801922da040a002c05f05560014185403382fa003a010c00f004200e4019806523f900ce0108ed500723b741dc80490a5a11d401940499c6a012402e8e0901de008476a80391dba0ee424c800f225e062c0a8404980723b7401084751da900e602484890d6e135c010800f0072062c76d403989ae0814219909d080d008600780210a76003c0108487079a04d427540218042360c007817d05d100be0ae8d8280433b74010802f00664a5c28d902280671264007805d1c12020c0be8e34805f14b402d81508043003c1de8edb0a7e3ed2007c05d1c123994029846f001e08dc019849900723b6c0108ed5090e122c76e8fd322da0ef4059912f1c6a03ac044880303260814885802e804300e476d80331cca015c11b805308de0174704811b008e008476e8139094e136476b853307e20db40334039806612647328057046e014c237805d1c12046c02380e300c63b5401c8021009e3b7409c84a709b2004c76b81df05be1b941f587130dfe0e0a031c033046e003c02dc5250c41013e1dc83af1dba129c76b403380a6399402d8edd0272121c76a80330a663b6c02783bb075e3b7c1718ed6809f016c76e8139046e399402980330a663b6c07183d10026077c2438ed50072015c237805d1c12046c02386f300c61c0c3ac806907d6013c1be8ed706d645e2034c05b1dba399401985331db60f4402b8237001e461c37f8f2b1b56056c71a405b9cca14c4019c00f0031008625f8e6500ae08dc029846f00ba382408d83b900d23aac070803300d63b0c09b805b021e008476b8fd3093a0db404182c11c6a0fac841405b9dbe07b402d406b846e038468481f303d6079476f8e7b1d22090c0d58273028e3cca034ce6501a200cc0f780691d8500ce007805308de3994298805d1c12) (ReplayFast.packedGroup 5 0x1402f80070022062400083210012004c00183130095000e00680090022005494f87ff0072060c00181d90015003600f8009802e00440be8189000e0c1c02481870dbe1ffc0078039006e015c02a867504f20d8400680090142016a00bc01102fa001c36f8f3b026a05c2008c01b0042005c00880190c56004c92186df0c850066003801b0ace008440183890dbe1a9c36380fc802f00840c98007003600541c480f303ae04e484386d7005e200a008c01b0ace008400e8079003202bc31590170dbe46f48ea8017021601dc00882ef007d006e003801a8043001c00a8060803f004c00f401d815e008200dc015046d005e00b801b002a0a6c0488010802f005c00dc015068a003a00bc015004d004e00a804f0026148402c82d90085004e00a8005009a097c022400d865e0582002c0050a020032002c017173625e40028bc3001a196c512801300a6006a002c00d12f2196c5128321000a1f5c77b8b8d0a422f6a00bc02317b60074512800d0642005c01289d31eca1fa43738fc104b62f32012c01d068a3ff200bca2500462f6c19c800d0642007400b802512da17bc0e68bd5029625e2011c01d002e0094231868b0241007629380b6800b005c012800d1f821ab45e685ed0009006e00b8025001a3f042848bcd000b001457840178a260032009c3210019001678281bf1df608041c585f5000a1104247864d08ce006c1ea801d1e3a1034071808b00261f6426f8f2d0469001678281bf1df60804336810902160074002802a801b017428d803d001a00d4290804709ea00b2006c0310d7a005c011862b0019008e018821b068a005c023802d0d7a1aa4028833909e214ac011861b1e9a048c0148262802f14b400b4031807600d40208031067e00cc17e802c807714a401d8031008204cc016404f809e3bf2017c02f1e71000600a800080c300040af816b1c39013e290804f0d160062029cfb325dd013e28680070d8e19240279293004f014c013403380620a9c01e4003800600ca01bc003006d017e001810280bb000c1b4405b8006041a00bc003002d0166001861e80af000c557405380062632028c0030db9012e00189fe808f000c5fa404380062772020c003176900f60018a428077000c5a640358006306a018c003156d00b60018bd88047000c5884021800603fa00fc003024d0056001803a801f000c016400d80061b7400a40038086011c0068567000e4794001400d808e001c00f8fa5008e008c01a80af0a5200842d280510f8a149c274800d01261814079800f1f4a011c0184021803e008c1ac856723ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24243 : (runProg 6 (evenMask 217) (s24243,get4 s24243 0) p24243).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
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
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  intro h14 h32 h46 h64 h78 h79 h90 h91 h96 h109 h111 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u26 := (R u90 Z1288 90)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24243 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4122,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1012 68),(R Z5430 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1966,Z5855,Z1966,Z1966⟩,⟨(R u53 Z2808 53),(R Z7237 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4504 u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1180,Z5552,Z1180,Z1180⟩,⟨Z2166,Z6210,Z2166,Z2166⟩,⟨(R u57 Z3012 57),Z7572,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4722 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1479,Z5691,Z1479,Z1479⟩,⟨(R u46 (R u14 Z2358 14) 46),Z6538,(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,Z3384⟩,⟨⟨(R u79 Z737 79),(R Z5180 u124 124),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1743,(R Z5776 u124 124),Z1743,Z1743⟩,⟨Z2659,Z6846,Z2659,Z2659⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4214,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1069 117),(R Z5480 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2009,Z5958,Z2009,Z2009⟩,⟨(R Z2880 u64 64),Z7333,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z264,Z4570,Z264,Z264⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5568 u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2210 u47 47),Z6298,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7641,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z5101 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 (R u14 Z1516 14) 32),(R Z5714 u124 124),(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨(R u111 (R u79 Z2437 79) 111),(R Z6650 u64 64),(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,Z3488⟩,⟨⟨(R u32 (R u14 Z772 14) 32),Z5223,(R u32 (R u14 Z772 14) 32),(R u32 (R u14 Z772 14) 32)⟩,⟨Z1808,(R Z5795 u109 109),Z1808,Z1808⟩,⟨Z2696,(R Z6970 u64 64),Z2696,Z2696⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4344 u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1113,(R (R (R Z5503 u91 91) u120 120) u124 124),Z1113,Z1113⟩,⟨Z2052,Z6042,Z2052,Z2052⟩,⟨(R u121 Z2933 121),Z7401,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z334,(R Z4626 u109 109),Z334,Z334⟩,⟨(R u90 Z1329 90),Z5654,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2243,Z6378,Z2243,Z2243⟩,⟨(R Z3233 u64 64),Z7695,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z599,(R Z5134 u120 120),Z599,Z599⟩,⟨Z1568,Z5733,Z1568,Z1568⟩,⟨(R u111 Z2490 111),Z6738,(R u111 Z2490 111),(R u111 Z2490 111)⟩,Z3575⟩,⟨⟨Z903,(R Z5269 u109 109),Z903,Z903⟩,⟨(R u4 Z1838 4),(R Z5818 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2736 53),Z7058,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3832⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4408 u120 120),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1134,(R Z5534 u109 109),Z1134,Z1134⟩,⟨(R u57 Z2095 57),Z6130,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2951 57),Z7448,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4682 u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1366,Z5674,Z1366,Z1366⟩,⟨(R Z2289 u124 124),Z6462,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),Z7770,(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u14 Z663 14),Z5158,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u32 Z1623 32),Z5759,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2598,Z6787,Z2598,Z2598⟩,Z3617⟩,⟨⟨(R u4 Z973 4),(R (R Z5307 u120 120) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1903 117),(R Z5837 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2754 53),Z7120,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4142,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,(R (R Z5456 u91 91) u109 109),Z1023,Z1023⟩,⟨Z1973,(R Z5860 u124 124),Z1973,Z1973⟩,⟨(R u53 Z2818 53),(R Z7256 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4530,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1186,(R Z5556 u124 124),Z1186,Z1186⟩,⟨Z2178,Z6234,Z2178,Z2178⟩,⟨(R u121 Z3036 121),Z7582,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u90 Z476 90),Z5061,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1497,(R Z5695 u124 124),Z1497,Z1497⟩,⟨(R u46 Z2362 46),(R Z6568 u64 64),(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3413⟩,⟨⟨(R u111 (R u79 Z741 79) 111),Z5186,(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1750,(R Z5780 u124 124),Z1750,Z1750⟩,⟨Z2665,(R Z6855 u64 64),Z2665,Z2665⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4230,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,(R (R Z5487 u91 91) u109 109),Z1088,Z1088⟩,⟨Z2013,Z5974,Z2013,Z2013⟩,⟨(R u57 Z2914 57),(R Z7342 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z277,Z4582,Z277,Z277⟩,⟨(R u57 Z1250 57),Z5572,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u111 Z2221 111),Z6314,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7650,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z5107 u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1535,Z5718,Z1535,Z1535⟩,⟨(R u111 (R u79 Z2447 79) 111),Z6682,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,Z3498⟩,⟨⟨(R u1 Z814 1),Z5228,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1816,Z5800,Z1816,Z1816⟩,⟨(R Z2716 u124 124),Z6992,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4356 u91 91) u120 120),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1117,(R Z5508 u91 91),Z1117,Z1117⟩,⟨Z2060,Z6074,Z2060,Z2060⟩,⟨(R u121 Z2938 121),Z7428,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4652,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u90 Z1336 90),(R Z5660 u124 124),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2250,Z6406,Z2250,Z2250⟩,⟨(R u111 Z3245 111),(R Z7704 u64 64),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨(R u79 Z639 79),Z5139,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u79 Z1595 79),Z5737,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2500,Z6764,Z2500,Z2500⟩,Z3585⟩,⟨⟨Z935,(R Z5277 u109 109),Z935,Z935⟩,⟨(R u68 Z1854 68),(R Z5822 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2740 117),Z7071,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4414,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1151,(R Z5539 u124 124),Z1151,Z1151⟩,⟨(R u121 Z2123 121),Z6150,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2978 121),(R Z7460 u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4690,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1400 32),Z5678,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2293 u124 124),(R Z6489 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3337,(R Z7790 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R Z5165 u109 109),(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R Z5764 u109 109) u120 120),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2609,Z6809,Z2609,Z2609⟩,Z3633⟩,⟨⟨(R u4 Z982 4),(R Z5311 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1919 u109 109),Z5841,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2758 53),Z7131,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4176 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1053 117),(R (R Z5465 u91 91) u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1977,(R Z5866 u124 124),Z1977,Z1977⟩,⟨(R u53 Z2822 53),(R Z7282 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4554,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 Z1197 32),(R Z5560 u109 109),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2185 u110 110),Z6254,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3072,(R Z7596 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R Z515 u15 15),Z5067,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1502 32),(R Z5703 u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u46 (R u14 Z2366 14) 46),Z6602,(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,Z3420⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R Z5191 u124 124),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1762,(R Z5785 u120 120),Z1762,Z1762⟩,⟨Z2670,Z6889,Z2670,Z2670⟩,Z3737⟩⟩,⟨⟨⟨Z35,Z4246,Z35,Z35⟩,⟨Z1100,(R Z5492 u91 91),Z1100,Z1100⟩,⟨Z2026,Z5990,Z2026,Z2026⟩,⟨(R u57 Z2920 57),Z7353,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z291,Z4588,Z291,Z291⟩,⟨(R u121 Z1279 121),Z5579,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 Z2228 111),Z6330,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3199,(R Z7666 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u68 Z580 68),(R Z5111 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1554 32),(R Z5722 u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u46 Z2467 46),Z6721,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3505⟩,⟨⟨(R u65 Z851 65),Z5233,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1825 4),Z5809,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2723 53),(R Z7021 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4368 u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1122,(R Z5524 u109 109),Z1122,Z1122⟩,⟨Z2078,(R Z6098 u64 64),Z2078,Z2078⟩,⟨(R u121 Z2942 121),Z7434,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4663 u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u90 Z1340 90),(R Z5664 u109 109),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2266,Z6422,Z2266,Z2266⟩,⟨(R u111 Z3257 111),(R Z7732 u64 64),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u14 Z655 14),Z5146,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u32 Z1608 32),(R Z5751 u124 124),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6773,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3593⟩,⟨⟨Z942,(R Z5286 u109 109),Z942,Z942⟩,⟨(R u68 Z1862 68),(R Z5826 u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2745 117),(R Z7081 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3864⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4478,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1161,(R Z5543 u109 109),Z1161,Z1161⟩,⟨Z2138,Z6174,Z2138,Z2138⟩,⟨(R u121 (R u90 Z2982 90) 121),(R Z7482 u64 64),(R u121 (R u90 Z2982 90) 121),(R u121 (R u90 Z2982 90) 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4697 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1447,(R (R Z5683 u109 109) u120 120),Z1447,Z1447⟩,⟨(R u46 Z2350 46),Z6498,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨Z3352,(R Z7826 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),(R Z5170 u109 109),(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨(R u65 Z1692 65),Z5768,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,Z6824,Z2623,Z2623⟩,Z3647⟩,⟨⟨(R u4 Z989 4),(R Z5421 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u46 Z1935 46),Z5846,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2763 53),(R Z7144 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4196 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1062 117),(R (R Z5473 u91 91) u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2001 u47 47),(R (R Z5870 u120 120) u124 124),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2847 117),Z7298,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z225,Z4563,Z225,Z225⟩,⟨(R Z1229 u96 96),(R Z5564 u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2189,Z6274,Z2189,Z2189⟩,⟨(R Z3077 u64 64),(R Z7622 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z5090 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1509,Z5708,Z1509,Z1509⟩,⟨(R u111 Z2433 111),(R Z6626 u64 64),(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3427⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R (R Z5218 u91 91) u120 120),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1787,(R Z5789 u109 109),Z1787,Z1787⟩,⟨Z2680,Z6920,Z2680,Z2680⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4322 u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1104,(R Z5498 u91 91),Z1104,Z1104⟩,⟨Z2038,Z6010,Z2038,Z2038⟩,⟨(R u57 Z2928 57),Z7365,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z307 u15 15),(R Z4608 u120 120),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R u90 Z1320 90),(R Z5583 u120 120),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u111 Z2234 111),Z6350,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R Z3208 u110 110),(R Z7681 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u68 Z587 68),Z5127,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1560 32),(R (R Z5728 u109 109) u120 120),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u111 Z2486 111),Z6732,(R u111 Z2486 111),(R u111 Z2486 111)⟩,Z3540⟩,⟨⟨Z887,Z5251,Z887,Z887⟩,⟨(R u4 Z1833 4),(R Z5814 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2729 53),Z7042,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4394,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1126,(R Z5529 u124 124),Z1126,Z1126⟩,⟨(R Z2082 u120 120),Z6110,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2946,Z7442,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z365 68),Z4676,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1353,(R Z5669 u124 124),Z1353,Z1353⟩,⟨Z2270,(R Z6446 u64 64),Z2270,Z2270⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z7754,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z5151,(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨(R u32 Z1614 32),Z5755,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2560,Z6782,Z2560,Z2560⟩,Z3613⟩,⟨⟨(R Z967 u91 91),(R Z5291 u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1874 53),(R (R Z5833 u109 109) u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2750 117),Z7113,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4492,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1176,(R Z5548 u124 124),Z1176,Z1176⟩,⟨Z2151,Z6190,Z2151,Z2151⟩,⟨(R u57 Z3002 57),Z7525,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4708,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1471,Z5687,Z1471,Z1471⟩,⟨(R u46 Z2354 46),Z6526,(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3359⟩,⟨⟨(R u79 Z733 79),(R Z5175 u124 124),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1712,Z5772,Z1712,Z1712⟩,⟨Z2645,Z6830,Z2645,Z2645⟩,Z3689⟩,⟨⟨(R u68 Z1004 68),(R Z5426 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1954,(R Z5850 u124 124),Z1954,Z1954⟩,⟨(R u117 Z2787 117),(R Z7172 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4124,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1013 68),(R (R Z5446 u91 91) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1969,Z5856,Z1969,Z1969⟩,⟨(R u53 Z2809 53),Z7242,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z176 1),Z4506,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1181,Z5553,Z1181,Z1181⟩,⟨Z2171,Z6214,Z2171,Z2171⟩,⟨(R u57 Z3013 57),Z7576,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z436,(R Z4726 u124 124),Z436,Z436⟩,⟨Z1481,Z5692,Z1481,Z1481⟩,⟨(R u46 Z2359 46),Z6542,(R u46 Z2359 46),(R u46 Z2359 46)⟩,Z3385⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z5181,(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1744,Z5777,Z1744,Z1744⟩,⟨Z2660,(R Z6847 u64 64),Z2660,Z2660⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4220,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,(R (R Z5481 u91 91) u109 109),Z1076,Z1076⟩,⟨Z2010,Z5962,Z2010,Z2010⟩,⟨(R Z2881 u64 64),Z7334,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z270,(R Z4574 u120 120),Z270,Z270⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5569 u124 124),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2212 u47 47),Z6302,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7642 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z560 4),Z5103,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u14 Z1520 14),Z5715,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u111 Z2444 111),Z6654,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3489⟩,⟨⟨(R u32 (R u14 Z774 14) 32),Z5224,(R u32 (R u14 Z774 14) 32),(R u32 (R u14 Z774 14) 32)⟩,⟨Z1813,Z5796,Z1813,Z1813⟩,⟨(R (R Z2713 u120 120) u124 124),Z6972,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3784⟩⟩,⟨⟨⟨Z88,(R Z4346 u91 91),Z88,Z88⟩,⟨Z1114,(R (R Z5504 u91 91) u120 120),Z1114,Z1114⟩,⟨Z2053,Z6054,Z2053,Z2053⟩,⟨(R u121 Z2934 121),Z7423,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4634 u109 109) u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u90 Z1330 90),(R Z5655 u109 109),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2245,Z6394,Z2245,Z2245⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7696 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u14 Z606 14),(R Z5135 u124 124),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1571,(R Z5734 u120 120),Z1571,Z1571⟩,⟨Z2497,(R Z6747 u64 64),Z2497,Z2497⟩,Z3577⟩,⟨⟨(R u90 Z908 90),Z5270,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u68 Z1848 68),(R (R Z5819 u109 109) u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2737 117),Z7066,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4409 u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1135,Z5535,Z1135,Z1135⟩,⟨(R u121 Z2112 121),Z6138,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2952 57),Z7451,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4683 u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1367,Z5675,Z1367,Z1367⟩,⟨Z2290,Z6466,Z2290,Z2290⟩,⟨Z3319,(R Z7781 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u14 Z664 14),(R Z5162 u124 124),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5760,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2602,Z6791,Z2602,Z2602⟩,Z3619⟩,⟨⟨(R u4 Z976 4),(R Z5308 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1907 117),Z5838,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2755 53),Z7122,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4150,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1027 53),(R Z5457 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1974 u110 110),(R Z5861 u124 124),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2819 53),Z7259,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4538 u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1190 32),Z5557,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2182,Z6238,Z2182,Z2182⟩,⟨(R u121 Z3037 121),Z7586,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u90 Z482 90),Z5062,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1498,(R Z5698 u120 120),Z1498,Z1498⟩,⟨(R u46 (R u14 Z2363 14) 46),Z6570,(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,Z3415⟩,⟨⟨(R u79 Z743 79),(R (R Z5187 u120 120) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1755,Z5782,Z1755,Z1755⟩,⟨Z2666,(R Z6873 u64 64),Z2666,Z2666⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4238 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1090,(R Z5489 u91 91),Z1090,Z1090⟩,⟨(R u111 Z2014 111),Z5978,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u57 Z2916 57),Z7343,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z279 u78 78),Z4585,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5576,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u111 Z2222 111),Z6318,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3158,(R Z7651 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z566 4),Z5108,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u90 Z1544 90),Z5719,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u111 (R Z2448 u109 109) 111),(R Z6686 u64 64),(R u111 (R Z2448 u109 109) 111),(R u111 (R Z2448 u109 109) 111)⟩,Z3500⟩,⟨⟨(R u65 Z840 65),Z5229,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1817,Z5802,Z1817,Z1817⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7000 u64 64),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3792⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4358 u91 91) u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1118,Z5521,Z1118,Z1118⟩,⟨Z2067,Z6078,Z2067,Z2067⟩,⟨(R u121 Z2939 121),Z7429,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4656,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u90 Z1337 90),Z5661,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2254,Z6410,Z2254,Z2254⟩,⟨(R u111 Z3247 111),(R Z7711 u64 64),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z5140 u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u79 Z1599 79),(R (R Z5747 u120 120) u124 124),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R Z2506 u110 110),Z6767,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3586⟩,⟨⟨Z938,Z5278,Z938,Z938⟩,⟨(R u68 Z1857 68),(R Z5823 u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2741 117),Z7072,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4418,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1153,Z5540,Z1153,Z1153⟩,⟨(R u121 Z2125 121),Z6162,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u90 Z2979 90) 121),Z7462,(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨Z387,Z4692,Z387,Z387⟩,⟨(R u32 Z1401 32),Z5679,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2294 u124 124),(R Z6490 u64 64),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3339,(R Z7796 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u46 (R u14 Z668 14) 46),(R Z5166 u109 109),(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,⟨Z1659,(R (R Z5765 u109 109) u124 124),Z1659,Z1659⟩,⟨Z2610,Z6819,Z2610,Z2610⟩,Z3637⟩,⟨⟨(R u4 Z984 4),Z5312,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1924,Z5842,Z1924,Z1924⟩,⟨(R u53 Z2760 53),(R Z7136 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4178 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1056 117),(R Z5466 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1981,(R Z5867 u124 124),Z1981,Z1981⟩,⟨(R u117 Z2843 117),Z7295,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4556,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1200 32),(R Z5561 u109 109),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2186,Z6262,Z2186,Z2186⟩,⟨(R Z3073 u64 64),Z7599,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z517,Z5071,Z517,Z517⟩,⟨(R u32 (R u14 Z1503 14) 32),(R Z5704 u120 120),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨(R u46 (R u14 Z2367 14) 46),Z6606,(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,Z3422⟩,⟨⟨(R u111 (R u79 Z747 79) 111),Z5192,(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1763,(R Z5786 u124 124),Z1763,Z1763⟩,⟨Z2671,Z6896,Z2671,Z2671⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4250,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1101,(R Z5493 u91 91),Z1101,Z1101⟩,⟨Z2030,Z5998,Z2030,Z2030⟩,⟨(R u57 Z2921 57),Z7356,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4592 u109 109),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u121 Z1280 121),Z5580,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2230,Z6342,Z2230,Z2230⟩,⟨(R Z3205 u110 110),(R Z7672 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u68 Z581 68),(R Z5112 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1555 32),Z5723,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u46 Z2469 46),Z6722,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3527⟩,⟨⟨Z859,Z5234,Z859,Z859⟩,⟨(R u4 Z1827 4),(R (R Z5811 u120 120) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2724 53),(R Z7026 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4374,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1123,Z5525,Z1123,Z1123⟩,⟨(R Z2079 u120 120),(R Z6100 u64 64),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2943 121),Z7435,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4665,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1346,Z5665,Z1346,Z1346⟩,⟨Z2267,Z6426,Z2267,Z2267⟩,⟨Z3259,Z7735,Z3259,Z3259⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),Z5148,(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨(R u32 Z1609 32),Z5752,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6777,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3594⟩,⟨⟨Z956,(R (R Z5288 u109 109) u120 120),Z956,Z956⟩,⟨(R u68 Z1863 68),(R Z5827 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2747 117),Z7107,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4480,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1162,Z5544,Z1162,Z1162⟩,⟨Z2140,Z6178,Z2140,Z2140⟩,⟨Z2999,(R Z7488 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z418 65),(R Z4700 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1450,(R (R Z5684 u109 109) u124 124),Z1450,Z1450⟩,⟨(R u46 Z2351 46),Z6502,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3353,(R Z7836 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),(R Z5171 u109 109),(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨(R u65 Z1698 65),Z5769,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,Z6827,Z2634,Z2634⟩,Z3649⟩,⟨⟨(R u4 Z990 4),(R (R Z5423 u91 91) u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1937,(R (R Z5847 u120 120) u124 124),Z1937,Z1937⟩,⟨(R u117 Z2784 117),(R Z7162 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R Z3914 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4198,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1064 117),(R Z5474 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2004,(R Z5871 u120 120),Z2004,Z2004⟩,⟨(R u117 Z2848 117),Z7305,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z228,Z4564,Z228,Z228⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5565 u109 109),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2193,Z6286,Z2193,Z2193⟩,⟨(R Z3078 u64 64),Z7633,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z5094 u91 91) u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u14 Z1510 14),(R Z5709 u109 109),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6630,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,Z3428⟩,⟨⟨(R u79 Z752 79),(R (R Z5219 u91 91) u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1788,(R (R Z5792 u109 109) u120 120),Z1788,Z1788⟩,⟨Z2681,Z6927,Z2681,Z2681⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4330 u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1105,(R (R Z5499 u91 91) u120 120),Z1105,Z1105⟩,⟨Z2040,Z6022,Z2040,Z2040⟩,⟨(R u57 Z2929 57),(R Z7369 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4610 u124 124),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u90 Z1325 90),(R Z5584 u124 124),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2235,Z6358,Z2235,Z2235⟩,⟨(R Z3209 u110 110),(R Z7687 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u68 Z589 68),(R Z5130 u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1562 32),(R (R Z5729 u109 109) u124 124),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u111 Z2487 111),Z6733,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3543⟩,⟨⟨(R Z888 u26 26),(R Z5260 u109 109),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u4 Z1834 4),(R Z5815 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2731 53),Z7053,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4396,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1127,Z5531,Z1127,Z1127⟩,⟨Z2083,Z6114,Z2083,Z2083⟩,⟨(R u57 Z2947 57),(R Z7443 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4678 u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1358,Z5670,Z1358,Z1358⟩,⟨Z2272,Z6450,Z2272,Z2272⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7758 u64 64),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R u14 Z660 14),(R Z5154 u124 124),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u32 Z1617 32),Z5756,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2576,Z6783,Z2576,Z2576⟩,Z3614⟩,⟨⟨(R Z968 u91 91),(R Z5294 u120 120),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1879 53),(R (R Z5834 u109 109) u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2751 117),Z7116,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4496,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1177,Z5549,Z1177,Z1177⟩,⟨(R u46 Z2154 46),Z6194,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z3003 57),(R Z7530 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4714 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1472,Z5688,Z1472,Z1472⟩,⟨(R u46 (R u14 Z2355 14) 46),(R Z6530 u64 64),(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,Z3373⟩,⟨⟨(R u79 Z734 79),Z5176,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1729,Z5773,Z1729,Z1729⟩,⟨Z2646,(R Z6838 u64 64),Z2646,Z2646⟩,Z3690⟩,⟨⟨(R u68 Z1006 68),(R (R Z5427 u91 91) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1957,(R Z5851 u124 124),Z1957,Z1957⟩,⟨(R u117 Z2788 117),Z7221,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4130 u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1015 68),(R Z5447 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1971 u110 110),(R (R Z5857 u120 120) u124 124),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2810 53),(R Z7247 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z186 1),Z4514,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1182,Z5554,Z1182,Z1182⟩,⟨Z2176,Z6226,Z2176,Z2176⟩,⟨(R u57 Z3014 57),(R Z7577 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z440,Z4732,Z440,Z440⟩,⟨Z1495,Z5693,Z1495,Z1495⟩,⟨(R u46 Z2360 46),Z6546,(R u46 Z2360 46),(R u46 Z2360 46)⟩,Z3386⟩,⟨⟨(R u79 Z739 79),Z5182,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1746,Z5778,Z1746,Z1746⟩,⟨Z2661,Z6850,Z2661,Z2661⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4222 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1077,(R (R (R Z5484 u91 91) u109 109) u120 120),Z1077,Z1077⟩,⟨(R u111 Z2011 111),Z5966,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨Z2882,Z7337,Z2882,Z2882⟩⟩,⟨⟨(R Z275 u78 78),(R Z4578 u124 124),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1235,Z5570,Z1235,Z1235⟩,⟨(R u111 Z2216 111),Z6306,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7643,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z561 4),Z5104,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u90 Z1531 90),Z5716,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6666,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,Z3491⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z5225,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1814,Z5797,Z1814,Z1814⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z6981 u64 64),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4350 u91 91),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1115,(R (R Z5505 u91 91) u120 120),Z1115,Z1115⟩,⟨Z2056,Z6058,Z2056,Z2056⟩,⟨(R u121 Z2936 121),Z7424,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4638 u109 109) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u90 Z1331 90),Z5656,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2247,(R Z6398 u64 64),Z2247,Z2247⟩,⟨(R (R Z3235 u47 47) u64 64),Z7699,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u14 Z609 14),Z5136,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u79 Z1593 79),(R Z5735 u124 124),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2498,Z6754,Z2498,Z2498⟩,Z3579⟩,⟨⟨Z913,Z5275,Z913,Z913⟩,⟨(R u68 Z1851 68),(R (R Z5820 u109 109) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2738 117),(R Z7067 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4410 u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1137,Z5537,Z1137,Z1137⟩,⟨(R u121 Z2117 121),Z6142,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2954 57),(R Z7452 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4684 u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1394,(R Z5676 u120 120),Z1394,Z1394⟩,⟨(R Z2291 u124 124),Z6470,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3327,Z7782,Z3327,Z3327⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),Z5163,(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5761 u109 109),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2607,(R Z6792 u64 64),Z2607,Z2607⟩,Z3620⟩,⟨⟨(R u4 Z978 4),(R Z5309 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1909 117),(R Z5839 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2756 53),(R Z7127 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4166,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1032 53),(R Z5462 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1975 u110 110),Z5862,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2820 53),(R Z7264 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4540 u120 120),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u32 Z1191 32),Z5558,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2183 u110 110),Z6246,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z3039 121),(R Z7587 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z488 u78 78),(R Z5065 u109 109),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1499,(R Z5699 u124 124),Z1499,Z1499⟩,⟨(R u46 (R u14 Z2364 14) 46),Z6594,(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,Z3417⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R Z5188 u120 120),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1760,(R (R Z5783 u120 120) u124 124),Z1760,Z1760⟩,⟨Z2667,(R Z6877 u64 64),Z2667,Z2667⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4240 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1097,(R (R Z5490 u91 91) u120 120),Z1097,Z1097⟩,⟨(R u111 Z2018 111),Z5982,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u57 Z2917 57),Z7344,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z280 u78 78),Z4586,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5577 u120 120),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2224,Z6322,Z2224,Z2224⟩,⟨(R Z3180 u64 64),Z7658,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z5109,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5720,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2454,(R Z6710 u64 64),Z2454,Z2454⟩,Z3501⟩,⟨⟨(R u65 Z843 65),(R Z5231 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,(R Z5804 u124 124),Z1818,Z1818⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z7008 u64 64),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4362 u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1119,Z5522,Z1119,Z1119⟩,⟨Z2071,Z6082,Z2071,Z2071⟩,⟨(R u121 Z2940 121),Z7432,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4661 u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u90 Z1338 90),Z5662,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2256,Z6414,Z2256,Z2256⟩,⟨(R u111 Z3254 111),(R Z7722 u64 64),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u14 Z653 14),Z5141,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5748 u120 120),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6768,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3589⟩,⟨⟨Z940,Z5283,Z940,Z940⟩,⟨(R u68 Z1859 68),(R (R Z5824 u109 109) u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2742 117),Z7076,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4472,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1158,Z5541,Z1158,Z1158⟩,⟨(R Z2131 u109 109),(R Z6166 u64 64),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2980 121),(R Z7473 u64 64),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4694 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1418 u26 26),(R Z5680 u109 109),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R Z2321 u47 47),(R Z6492 u64 64),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3341,Z7810,Z3341,Z3341⟩⟩,⟨⟨(R u14 Z669 14),(R (R Z5168 u109 109) u120 120),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u1 Z1663 1),(R Z5766 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,Z6820,Z2611,Z2611⟩,Z3641⟩,⟨⟨(R u4 Z986 4),(R Z5419 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1928,(R Z5843 u120 120),Z1928,Z1928⟩,⟨(R u53 Z2761 53),Z7139,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4185,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1058 117),(R Z5471 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1984,Z5868,Z1984,Z1984⟩,⟨(R u117 Z2844 117),Z7296,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4561,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1205,(R (R Z5562 u109 109) u120 120),Z1205,Z1205⟩,⟨(R Z2187 u110 110),Z6266,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z3074 u64 64),(R Z7604 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z518 u15 15),Z5072,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u32 Z1504 32),(R Z5705 u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u46 (R u14 Z2368 14) 46),Z6610,(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,Z3424⟩,⟨⟨(R u79 Z748 79),(R Z5208 u91 91),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1765,(R Z5787 u124 124),Z1765,Z1765⟩,⟨Z2675,(R Z6900 u64 64),Z2675,Z2675⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4252,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1102,(R (R Z5496 u91 91) u124 124),Z1102,Z1102⟩,⟨Z2032,Z6002,Z2032,Z2032⟩,⟨(R u57 Z2922 57),(R Z7361 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z303 u15 15),Z4599,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u90 Z1315 90),(R (R Z5581 u120 120) u124 124),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u111 Z2232 111),(R Z6346 u64 64),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3206,Z7673,Z3206,Z3206⟩⟩,⟨⟨(R u68 Z583 68),Z5113,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1557 32),(R Z5725 u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2472,Z6726,Z2472,Z2472⟩,Z3528⟩,⟨⟨Z864,Z5247,Z864,Z864⟩,⟨(R u4 Z1828 4),(R Z5812 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2725 53),(R Z7030 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4382,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1124,Z5527,Z1124,Z1124⟩,⟨(R Z2080 u120 120),Z6102,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2944 121),Z7438,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4667,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1347,Z5666,Z1347,Z1347⟩,⟨Z2268,Z6430,Z2268,Z2268⟩,⟨Z3293,(R Z7747 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u14 Z657 14),(R Z5149 u109 109),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u32 Z1611 32),(R Z5753 u109 109),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6778 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3595⟩,⟨⟨(R Z964 u91 91),(R (R Z5289 u109 109) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1864 68),(R (R Z5828 u109 109) u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2748 117),Z7109,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4482 u109 109),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1163,Z5546,Z1163,Z1163⟩,⟨(R u46 Z2147 46),Z6182,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z3000 57),Z7502,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4704,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1469,(R Z5685 u109 109),Z1469,Z1469⟩,⟨(R u46 (R u14 Z2352 14) 46),Z6506,(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,Z3355⟩,⟨⟨(R u14 Z673 14),Z5172,(R u14 Z673 14),(R u14 Z673 14)⟩,⟨(R u65 Z1700 65),(R Z5770 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,(R Z6828 u64 64),Z2635,Z2635⟩,Z3651⟩,⟨⟨(R u68 Z999 68),(R Z5424 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u46 Z1939 46),(R Z5848 u120 120),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2785 117),Z7165,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4206,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1065 117),(R (R Z5478 u91 91) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2007,(R Z5872 u124 124),Z2007,Z2007⟩,⟨(R Z2857 u120 120),(R Z7306 u64 64),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u14 Z248 14),Z4566,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R Z1231 u120 120),Z5566,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2198,(R Z6292 u64 64),Z2198,Z2198⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7634,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z5095 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 (R u14 Z1514 14) 32),Z5710,(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨(R u111 Z2435 111),Z6634,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3430⟩,⟨⟨Z758,(R Z5220 u91 91),Z758,Z758⟩,⟨Z1789,(R (R Z5793 u109 109) u124 124),Z1789,Z1789⟩,⟨Z2683,(R Z6945 u64 64),Z2683,Z2683⟩,Z3776⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4336 u91 91),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1108,(R (R Z5500 u91 91) u124 124),Z1108,Z1108⟩,⟨Z2044,Z6034,Z2044,Z2044⟩,⟨(R u121 Z2930 121),(R Z7387 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z327 79),Z4613,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u90 Z1326 90),(R Z5585 u124 124),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2239,Z6362,Z2239,Z2239⟩,⟨Z3211,Z7688,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z590 68),Z5131,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1564,(R Z5730 u109 109),Z1564,Z1564⟩,⟨(R u111 Z2488 111),Z6736,(R u111 Z2488 111),(R u111 Z2488 111)⟩,Z3550⟩,⟨⟨(R u90 Z895 90),Z5261,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u4 Z1836 4),Z5816,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2732 53),Z7056,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4398,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1128,Z5532,Z1128,Z1128⟩,⟨(R u57 Z2086 57),Z6122,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2948 57),Z7444,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4680 u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1363,(R Z5672 u109 109),Z1363,Z1363⟩,⟨Z2279,Z6454,Z2279,Z2279⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7762 u64 64),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),Z5156,(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨(R u32 Z1618 32),(R Z5757 u120 120),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2581,Z6784,Z2581,Z2581⟩,Z3615⟩,⟨⟨(R Z969 u91 91),Z5296,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1885 53),(R (R Z5835 u109 109) u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2752 117),(R Z7117 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4498 u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1178,Z5550,Z1178,Z1178⟩,⟨Z2160,Z6202,Z2160,Z2160⟩,⟨(R u57 Z3010 57),(R Z7538 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4717 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1473,(R Z5689 u120 120),Z1473,Z1473⟩,⟨(R u46 Z2356 46),(R Z6532 u64 64),(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3375⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z5177,(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1734,Z5774,Z1734,Z1734⟩,⟨Z2649,Z6839,Z2649,Z2649⟩,Z3691⟩,⟨⟨(R u68 Z1008 68),(R (R Z5428 u91 91) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1962,Z5852,Z1962,Z1962⟩,⟨(R u117 Z2789 117),(R Z7226 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R Z3958 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4134,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1016 68),(R Z5448 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1972 u110 110),(R Z5859 u120 120),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2817 53),Z7248,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4520,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1184 32),(R Z5555 u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2177,(R Z6230 u64 64),Z2177,Z2177⟩,⟨(R u57 Z3015 57),Z7579,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z464 u26 26),Z5059,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1496,(R Z5694 u120 120),Z1496,Z1496⟩,⟨(R u46 (R u14 Z2361 14) 46),(R Z6566 u64 64),(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,Z3390⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R Z5183 u120 120),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1749,(R Z5779 u120 120),Z1749,Z1749⟩,⟨Z2663,Z6851,Z2663,Z2663⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4228,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1087,(R (R Z5486 u91 91) u109 109),Z1087,Z1087⟩,⟨(R u111 Z2012 111),Z5970,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R Z2883 u64 64),Z7338,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4579 u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u57 Z1248 57),Z5571,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2220 111),Z6310,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7646,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z563 4),Z5106,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u90 Z1533 90),(R Z5717 u109 109),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u111 (R u79 Z2446 79) 111),(R Z6670 u64 64),(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,Z3495⟩,⟨⟨Z811,(R Z5227 u109 109),Z811,Z811⟩,⟨Z1815,(R Z5798 u120 120),Z1815,Z1815⟩,⟨(R Z2715 u120 120),(R Z6991 u64 64),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4354 u91 91) u120 120),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1116,(R (R Z5507 u91 91) u124 124),Z1116,Z1116⟩,⟨Z2058,Z6070,Z2058,Z2058⟩,⟨(R u121 Z2937 121),Z7425,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4644 u109 109),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u90 Z1335 90),Z5657,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2248,Z6402,Z2248,Z2248⟩,⟨(R u111 Z3243 111),Z7703,(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨(R u79 Z637 79),Z5137,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1594,Z5736,Z1594,Z1594⟩,⟨Z2499,Z6755,Z2499,Z2499⟩,Z3581⟩,⟨⟨Z917,Z5276,Z917,Z917⟩,⟨(R u68 Z1853 68),(R Z5821 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2739 117),Z7070,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4411 u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1146,(R Z5538 u120 120),Z1146,Z1146⟩,⟨(R u121 Z2119 121),Z6146,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2977 121),Z7455,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4686,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 Z1399 32),(R Z5677 u124 124),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2292 u124 124),Z6486,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3331,(R Z7786 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u14 Z666 14),Z5164,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5762 u109 109),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2608,Z6800,Z2608,Z2608⟩,Z3632⟩,⟨⟨(R u4 Z980 4),(R Z5310 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1913 117),(R Z5840 u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2757 53),Z7128,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4174 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1038 53),(R Z5463 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1976 u110 110),(R Z5865 u120 120),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2821 53),(R Z7277 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4542 u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 Z1196 32),(R Z5559 u109 109),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2184 u110 110),Z6250,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R (R Z3050 u91 91) u124 124),Z7588,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R Z514 u15 15),Z5066,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1500,(R (R Z5702 u120 120) u124 124),Z1500,Z1500⟩,⟨(R u46 Z2365 46),(R Z6600 u64 64),(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3418⟩,⟨⟨(R u79 Z745 79),(R Z5189 u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1761,(R Z5784 u120 120),Z1761,Z1761⟩,⟨Z2668,(R Z6883 u64 64),Z2668,Z2668⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4242 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1098,(R (R Z5491 u91 91) u124 124),Z1098,Z1098⟩,⟨(R u111 Z2021 111),Z5986,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2918 57),(R Z7352 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z281,Z4587,Z281,Z281⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5578 u124 124),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u111 Z2226 111),Z6326,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3197,(R Z7659 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u68 Z577 68),Z5110,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1553,(R Z5721 u120 120),Z1553,Z1553⟩,⟨(R u46 Z2465 46),Z6719,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3503⟩,⟨⟨(R u65 Z849 65),(R Z5232 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1822 4),Z5805,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2722 53),(R Z7015 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4366 u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1121,Z5523,Z1121,Z1121⟩,⟨(R Z2077 u120 120),Z6094,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2941 121),(R Z7433 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4662 u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u90 Z1339 90),Z5663,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2264,Z6418,Z2264,Z2264⟩,⟨(R u111 Z3256 111),(R Z7726 u64 64),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u14 Z654 14),(R Z5144 u120 120),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u32 Z1607 32),(R Z5749 u120 120),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6769,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3591⟩,⟨⟨Z941,(R Z5285 u109 109),Z941,Z941⟩,⟨(R u68 Z1860 68),(R (R Z5825 u109 109) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2744 117),Z7080,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4474,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1160,Z5542,Z1160,Z1160⟩,⟨Z2136,Z6170,Z2136,Z2136⟩,⟨(R u121 (R u90 Z2981 90) 121),(R Z7478 u64 64),(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4696 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5681 u109 109),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u46 Z2349 46),Z6494,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨Z3351,(R Z7822 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R (R Z5169 u109 109) u124 124),(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨(R u65 Z1689 65),(R Z5767 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,Z6823,Z2613,Z2613⟩,Z3642⟩,⟨⟨(R u4 Z987 4),(R Z5420 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u46 Z1933 46),Z5845,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u53 Z2762 53),Z7140,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4194 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1059 117),(R Z5472 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1998 u47 47),(R (R Z5869 u120 120) u124 124),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2845 117),Z7297,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4562,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1209,(R (R Z5563 u109 109) u124 124),Z1209,Z1209⟩,⟨(R Z2188 u110 110),Z6270,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R Z3075 u64 64),(R Z7617 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R Z5088 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u14 Z1508 14),Z5707,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u111 Z2432 111),Z6622,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3425⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R Z5215 u91 91),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1782,Z5788,Z1782,Z1782⟩,⟨Z2677,(R Z6916 u64 64),Z2677,Z2677⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4314 u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1103,(R Z5497 u91 91),Z1103,Z1103⟩,⟨Z2033,Z6006,Z2033,Z2033⟩,⟨(R u57 Z2927 57),Z7364,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z304,Z4600,Z304,Z304⟩,⟨(R u90 Z1317 90),(R Z5582 u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u111 Z2233 111),(R Z6348 u64 64),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R Z3207 u110 110),(R Z7677 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u68 Z586 68),Z5114,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1558 32),(R Z5726 u109 109),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u111 Z2485 111),(R Z6730 u64 64),(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3531⟩,⟨⟨(R Z885 u26 26),Z5249,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u4 Z1831 4),(R Z5813 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2728 53),(R Z7036 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4390 u109 109),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1125,(R Z5528 u120 120),Z1125,Z1125⟩,⟨(R Z2081 u120 120),Z6106,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2945 121),Z7439,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4668,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1349,Z5667,Z1349,Z1349⟩,⟨Z2269,Z6442,Z2269,Z2269⟩,⟨(R (R Z3311 u120 120) u124 124),(R Z7753 u64 64),(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨(R u14 Z658 14),Z5150,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u32 Z1612 32),Z5754,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6781,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3596⟩,⟨⟨Z966,(R Z5290 u109 109),Z966,Z966⟩,⟨Z1871,(R (R (R Z5832 u109 109) u120 120) u124 124),Z1871,Z1871⟩,⟨(R u117 Z2749 117),Z7112,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4490,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1165,(R Z5547 u120 120),Z1165,Z1165⟩,⟨(R u46 Z2149 46),Z6186,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z3001 57),(R Z7511 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4706,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1470,(R Z5686 u109 109),Z1470,Z1470⟩,⟨(R u46 Z2353 46),Z6514,(R u46 Z2353 46),(R u46 Z2353 46)⟩,Z3357⟩,⟨⟨(R u79 Z732 79),(R Z5174 u120 120),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1706,(R Z5771 u124 124),Z1706,Z1706⟩,⟨Z2639,Z6829,Z2639,Z2639⟩,Z3684⟩,⟨⟨(R u68 Z1002 68),(R Z5425 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u46 Z1942 46),(R Z5849 u120 120),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2786 117),(R Z7166 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4212,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1067 117),(R Z5479 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u111 Z2008 111),Z5954,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨Z2878,Z7332,Z2878,Z2878⟩⟩,⟨⟨Z251,Z4567,Z251,Z251⟩,⟨(R (R Z1232 u96 96) u120 120),Z5567,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2199,Z6294,Z2199,Z2199⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7637,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z5096 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1515 32),(R Z5713 u120 120),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u111 (R u79 Z2436 79) 111),Z6646,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,Z3456⟩,⟨⟨(R u14 Z771 14),(R Z5221 u91 91),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1799,(R Z5794 u109 109),Z1799,Z1799⟩,⟨Z2689,(R Z6958 u64 64),Z2689,Z2689⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4338 u91 91) u109 109),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1110,(R Z5502 u91 91),Z1110,Z1110⟩,⟨Z2050,Z6038,Z2050,Z2050⟩,⟨(R u121 Z2932 121),(R Z7397 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z330,(R Z4624 u109 109),Z330,Z330⟩,⟨(R u90 Z1328 90),Z5586,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2242,Z6370,Z2242,Z2242⟩,⟨(R (R Z3232 u47 47) u64 64),Z7691,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z5132,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1566,Z5732,Z1566,Z1566⟩,⟨(R u111 Z2489 111),Z6737,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3574⟩,⟨⟨(R u90 Z899 90),Z5266,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u4 Z1837 4),(R Z5817 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2735 53),Z7057,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4406 u120 120),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1129,Z5533,Z1129,Z1129⟩,⟨(R u57 Z2089 57),Z6126,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2949 57),Z7447,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4681 u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1364,Z5673,Z1364,Z1364⟩,⟨Z2281,Z6458,Z2281,Z2281⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z7768 u64 64),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),(R Z5157 u109 109),(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨(R u32 Z1620 32),(R Z5758 u124 124),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2582,Z6785,Z2582,Z2582⟩,Z3616⟩,⟨⟨Z970,Z5297,Z970,Z970⟩,⟨(R u117 Z1900 117),(R (R Z5836 u109 109) u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2753,Z7119,Z2753,Z2753⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4502 u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1179,(R Z5551 u109 109),Z1179,Z1179⟩,⟨Z2164,Z6206,Z2164,Z2164⟩,⟨(R u57 Z3011 57),Z7567,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4718 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1476,(R Z5690 u124 124),Z1476,Z1476⟩,⟨(R u46 (R u14 Z2357 14) 46),Z6534,(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,Z3382⟩,⟨⟨(R u79 Z736 79),(R Z5179 u120 120),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1738,(R Z5775 u120 120),Z1738,Z1738⟩,⟨Z2658,Z6842,Z2658,Z2658⟩,Z3696⟩,⟨⟨(R u68 Z1010 68),(R Z5429 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1963,(R Z5854 u124 124),Z1963,Z1963⟩,⟨(R u53 Z2807 53),Z7228,(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z3963 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24243 ok24243)
