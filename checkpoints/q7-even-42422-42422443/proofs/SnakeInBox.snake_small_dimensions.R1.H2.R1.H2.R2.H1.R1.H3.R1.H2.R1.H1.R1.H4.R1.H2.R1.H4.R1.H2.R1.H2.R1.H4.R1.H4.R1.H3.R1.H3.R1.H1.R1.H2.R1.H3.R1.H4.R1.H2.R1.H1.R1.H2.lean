import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s24372 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138546786959388) (lf 155653) (lf 155653)) (node (lf 103915996995733) (lf 138553766936676) (lf 103915996995733) (lf 103915996995733)) (node (lf 12765696389844703002698) (lf 7969786150348663422988) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17114783983) (lf 990893084231794726) (lf 17114783983) (lf 17114783983))) (node (node (lf 1812111379) (lf 1080962874132037676) (lf 1812111379) (lf 1812111379)) (node (lf 1548473) (lf 1022407285701640218) (lf 1548473) (lf 1548473)) (node (lf 843875) (lf 7305658332095684329492) (lf 843875) (lf 843875)) (node (lf 3473717) (lf 999917870841004094) (lf 3473717) (lf 3473717))) (node (node (lf 15944730714125) (lf 15435874350) (lf 15944730714125) (lf 15944730714125)) (node (lf 1794251) (lf 1022424879364341808) (lf 1794251) (lf 1794251)) (node (lf 2056431) (lf 7674638250666331865110) (lf 2056431) (lf 2056431)) (lf 3228009)) (node (node (lf 7046832169) (lf 8265105217603160948794) (lf 7046832169) (lf 7046832169)) (node (lf 14698569923) (lf 1022439175700070488) (lf 14698569923) (lf 14698569923)) (node (lf 111830139851395718072385586) (lf 990883188224344096) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 131948911902727))) (node (node (node (lf 106663500726404) (lf 119852807667740) (lf 106663500726404) (lf 106663500726404)) (node (lf 1515577) (lf 1022413881831981068) (lf 1515577) (lf 1515577)) (node (lf 15101305037) (lf 936825693676224524) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 990895283926171696) (lf 3178761) (lf 3178761))) (node (node (lf 10182836929063844724740) (lf 1008923970718318636) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11953940559313576148996) (lf 1044959918455324698) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003074085041039229124) (lf 8191183112428646236180) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3309887)) (node (node (lf 1826971) (lf 112162266251316) (lf 1826971) (lf 1826971)) (node (lf 130306155323533) (lf 124809335210040) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389500973) (lf 8191291199919214952470) (lf 8389500973) (lf 8389500973)) (lf 3449251)) (node (node (lf 3959808043) (lf 138550948364346) (lf 3959808043) (lf 3959808043)) (node (lf 16443285653) (lf 7231790286609372577804) (lf 16443285653) (lf 16443285653)) (node (lf 2007157) (lf 8560118000500578123808) (lf 2007157) (lf 2007157)) (lf 131948911968263))) (node (node (node (lf 204817) (lf 981902372551442460) (lf 204817) (lf 204817)) (node (lf 103916399648923) (lf 1022405086275698708) (lf 103916399648923) (lf 103916399648923)) (node (lf 17114603743) (lf 6789077440436839301140) (lf 17114603743) (lf 17114603743)) (node (lf 3326229) (lf 8191327243009885143088) (lf 3326229) (lf 3326229))) (node (node (lf 3825410071) (lf 1144052852273938476) (lf 3825410071) (lf 3825410071)) (node (lf 15503777987) (lf 138003474546720) (lf 15503777987) (lf 15503777987)) (node (lf 1908841) (lf 990906277163565076) (lf 1908841) (lf 1908841)) (lf 3457357)) (node (node (lf 12013887651) (lf 139650057355316) (lf 12013887651) (lf 12013887651)) (node (lf 1827015) (lf 999902478013808700) (lf 1827015) (lf 1827015)) (node (lf 17114718439) (lf 990883187821690906) (lf 17114718439) (lf 17114718439)) (lf 3539327)) (node (node (lf 61027123601455) (lf 119861129461846) (lf 61027123601455) (lf 61027123601455)) (node (lf 122610110881943) (lf 6125012663782550487052) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986667575) (lf 7674737335355692335136) (lf 7986667575) (lf 7986667575)) (lf 1080981565829988359))) (node (node (node (lf 42333143965709) (lf 1144040757645852700) (lf 42333143965709) (lf 42333143965709)) (node (lf 68723570810909) (lf 1022408384944848918) (lf 68723570810909) (lf 68723570810909)) (node (lf 1585320401457315872) (lf 6051252713483388846100) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162407) (lf 120958896029756) (lf 3162407) (lf 3162407))) (node (node (lf 14564139161) (lf 1008908577555300398) (lf 14564139161) (lf 14564139161)) (node (lf 14027399367) (lf 1022413883576811558) (lf 14027399367) (lf 14027399367)) (node (lf 909421) (lf 7674566193072293806102) (lf 909421) (lf 909421)) (lf 3162463)) (node (node (lf 88858040197222780681601030) (lf 1008926169741606966) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16174948557) (lf 1022439174357893188) (lf 16174948557) (lf 16174948557)) (node (lf 132507057660081) (lf 990906277566218266) (lf 132507057660081) (lf 132507057660081)) (lf 8925855788)) (node (node (lf 12550840499) (lf 125358956118106) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348761) (lf 990879888347234316) (lf 53332287348761) (lf 53332287348761)) (node (lf 1711436586065756220) (lf 990893084097576996) (lf 1711436586065756220) (lf 1711436586065756220)) (lf 16107217008)))) (node (node (node (node (lf 286727) (lf 376860) (lf 286727) (lf 286727)) (node (lf 103915996881045) (lf 139653412798566) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610379350171) (lf 6936804511016068513804) (lf 122610379350171) (lf 122610379350171)) (node (lf 2089213) (lf 8191201136722760400934) (lf 2089213) (lf 2089213))) (node (node (lf 12013707411) (lf 102258474139692) (lf 12013707411) (lf 12013707411)) (node (lf 1515697) (lf 1130504671874973722) (lf 1515697) (lf 1515697)) (node (lf 1892579) (lf 6789194534027151147028) (lf 1892579) (lf 1892579)) (node (lf 3227961) (lf 8560226106682844512324) (lf 3227961) (lf 3227961))) (node (node (lf 33537319477269) (lf 17046683694) (lf 33537319477269) (lf 33537319477269)) (node (lf 44535388872717) (lf 124809335144496) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859755) (lf 990893083158052886) (lf 1859755) (lf 1859755)) (lf 3391851)) (node (node (lf 12416524455) (lf 8265123232001670463546) (lf 12416524455) (lf 12416524455)) (node (lf 14564352149) (lf 138003609256030) (lf 14564352149) (lf 14564352149)) (node (lf 2007219) (lf 7231916398394055458848) (lf 2007219) (lf 2007219)) (lf 139646432821255))) (node (node (node (lf 565253) (lf 138546787041308) (lf 565253) (lf 565253)) (node (lf 12416622761) (lf 124803965501452) (lf 12416622761) (lf 12416622761)) (node (lf 53332690034775) (lf 7674728317161321299980) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293449) (lf 120958090723376) (lf 3293449) (lf 3293449))) (node (node (lf 810731505810817156) (lf 1008926169741606956) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 15369543875) (lf 1130500274231050272) (lf 15369543875) (lf 15369543875)) (node (lf 57731273252903) (lf 990895282047123476) (lf 57731273252903) (lf 57731273252903)) (lf 3195205)) (node (node (lf 1297054836503805968) (lf 9298122882434240004148) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 8707800064226900869260) (lf 138001326260284) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484325) (lf 8560289131788860375062) (lf 16980484325) (lf 16980484325)) (lf 3391869)) (node (node (lf 12483649698) (lf 9371909871923351961676) (lf 12483649698) (lf 12483649698)) (node (lf 1098997070428668052) (lf 8559955859918876213260) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16980549861) (lf 990895282852429856) (lf 16980549861) (lf 16980549861)) (lf 1080966174076698682))) (node (node (node (lf 598057) (lf 1135024762163740700) (lf 598057) (lf 598057)) (node (lf 1126003273486385306) (lf 1022418280415428628) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1827035) (lf 7969669061156398088212) (lf 1827035) (lf 1827035)) (node (lf 3277079) (lf 846777889176649784) (lf 3277079) (lf 3277079))) (node (node (lf 5972893717) (lf 1008905279020367918) (lf 5972893717) (lf 5972893717)) (node (lf 1646665) (lf 1022408385884373028) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 999920073488187412) (lf 62129454227529) (lf 62129454227529)) (lf 3342673)) (node (node (lf 55528894341157) (lf 1008908577555300406) (lf 55528894341157) (lf 55528894341157)) (node (lf 1712209) (lf 1044959920737026108) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 990888685379911706) (lf 62129454063665) (lf 62129454063665)) (lf 3624108039)) (node (node (lf 11142328850567594852390) (lf 8486529212276024311894) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 118211661586583) (lf 693631312589963276) (lf 118211661586583) (lf 118211661586583)) (node (lf 139654554501334) (lf 990906277968871456) (lf 139654554501334) (lf 139654554501334)) (lf 14630821978))) (node (node (node (lf 81000834017453136398098436) (lf 17046683676) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 139100906021045) (lf 1130506870629826582) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101321437) (lf 6936696429023057936404) (lf 15101321437) (lf 15101321437)) (node (lf 3375405) (lf 990910677894496316) (lf 3375405) (lf 3375405))) (node (node (lf 50029725442059) (lf 13690830894) (lf 50029725442059) (lf 50029725442059)) (node (lf 14564270277) (lf 124805710331942) (lf 14564270277) (lf 14564270277)) (node (lf 909387) (lf 7674584207470803320854) (lf 909387) (lf 909387)) (lf 3408225)) (node (node (lf 126455112851618) (lf 15033172022) (lf 126455112851618) (lf 126455112851618)) (node (lf 6107619411) (lf 124809335324742) (lf 6107619411) (lf 6107619411)) (node (lf 16174948529) (lf 6493992592248802672672) (lf 16174948529) (lf 16174948529)) (lf 112155286667271)) (node (node (lf 12550824083) (lf 131956025983066) (lf 12550824083) (lf 12550824083)) (node (lf 1549291054346862616) (lf 6936714439023520940044) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 16980549821) (lf 8191201135623248773156) (lf 16980549821) (lf 16980549821)) (lf 17046683653)))) (node (node (node (node (lf 548875) (lf 1008905279020367900) (lf 548875) (lf 548875)) (node (lf 9002839869819446395028) (lf 124805710831654) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956933029675162) (lf 8191183108030599725068) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072817) (lf 990906278371524646) (lf 2072817) (lf 2072817))) (node (node (lf 14161207443) (lf 1008908577555300396) (lf 14161207443) (lf 14161207443)) (node (lf 1597507) (lf 137999044558874) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280644) (lf 7305703368091958116372) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3391803) (lf 999920076843630662) (lf 3391803) (lf 3391803))) (node (node (lf 10805797015) (lf 12080037940) (lf 10805797015) (lf 10805797015)) (node (lf 12249124496039062568972) (lf 846777891659677752) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9224444023323630321834) (lf 972859988790198294) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3375473)) (node (node (lf 15637749925) (lf 123157785346106) (lf 15637749925) (lf 15637749925)) (node (lf 14832836805) (lf 5682263784414951669772) (lf 14832836805) (lf 14832836805)) (node (lf 2023603) (lf 8191147090228696973344) (lf 2023603) (lf 2023603)) (lf 1080962875541815348))) (node (node (node (lf 1613957) (lf 981886979388424220) (lf 1613957) (lf 1613957)) (node (lf 34638710399019) (lf 1022435872064864268) (lf 34638710399019) (lf 34638710399019)) (node (lf 1576329145255452762) (lf 990906276626694156) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 3260685) (lf 990899681972748336) (lf 3260685) (lf 3260685))) (node (node (lf 84023517546404981246148614) (lf 1135030259721961516) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 15369609413) (lf 124805307678752) (lf 15369609413) (lf 15369609413)) (node (lf 135805324288199) (lf 936830091722735636) (lf 135805324288199) (lf 135805324288199)) (lf 3162439)) (node (node (lf 1319065) (lf 9371927873127721943092) (lf 1319065) (lf 1319065)) (node (lf 14027415751) (lf 936852083230507068) (lf 14027415751) (lf 14027415751)) (node (lf 7584211047) (lf 6936696432321592819738) (lf 7584211047) (lf 7584211047)) (lf 3506557)) (node (node (lf 33538393350157) (lf 9371954907919625748556) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232775721031) (lf 675616914080448524) (lf 52232775721031) (lf 52232775721031)) (node (lf 16443547829) (lf 891800691847708704) (lf 16443547829) (lf 16443547829)) (lf 981896877879017548))) (node (node (node (lf 1646725) (lf 14630469660) (lf 1646725) (lf 1646725)) (node (lf 33539064504365) (lf 1022424877485293588) (lf 33539064504365) (lf 33539064504365)) (node (lf 17114587351) (lf 6125012668180596998164) (lf 17114587351) (lf 17114587351)) (node (lf 3490077) (lf 7674728341350577111096) (lf 3490077) (lf 3490077))) (node (node (lf 10268893333) (lf 117653515976750) (lf 10268893333) (lf 10268893333)) (node (lf 7047028807) (lf 1022420480512458788) (lf 7047028807) (lf 7047028807)) (node (lf 132506789388489) (lf 990876590483390486) (lf 132506789388489) (lf 132506789388489)) (lf 3293529)) (node (node (lf 125906229436579) (lf 981896874993221686) (lf 125906229436579) (lf 125906229436579)) (node (lf 12396716473473078755400) (lf 138003205521470) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16175194345) (lf 7674692296060883664922) (lf 16175194345) (lf 16175194345)) (lf 123151744991239)) (node (node (lf 11216124826914795094032) (lf 131955757547606) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076798002144061571270) (lf 6051252709085342334988) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007675) (lf 8560262115688654241824) (lf 1007675) (lf 1007675)) (lf 1035953267547095140))) (node (node (node (lf 2214731789) (lf 102258474074156) (lf 2214731789) (lf 2214731789)) (node (lf 69823216705591) (lf 1022431474689376278) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305049) (lf 7674566191972782178324) (lf 15101305049) (lf 15101305049)) (node (lf 3408175) (lf 8560289152679581302844) (lf 3408175) (lf 3408175))) (node (node (lf 12550627475) (lf 1144031961552699438) (lf 12550627475) (lf 12550627475)) (node (lf 15638143177) (lf 1130517866820010022) (lf 15638143177) (lf 15638143177)) (node (lf 614443) (lf 7231871356900223533078) (lf 614443) (lf 614443)) (lf 3375461)) (node (node (lf 2751782949) (lf 15435874358) (lf 2751782949) (lf 2751782949)) (node (lf 6107586579) (lf 1130522267685158992) (lf 6107586579) (lf 6107586579)) (node (lf 958547) (lf 7674584212968361459744) (lf 958547) (lf 958547)) (lf 131948911886343)) (node (node (lf 33538930286613) (lf 125359358771296) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709622509769) (lf 8560027917512914272268) (lf 123709622509769) (lf 123709622509769)) (node (lf 9335178535360133824700) (lf 990910676283883556) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 3624239132)))) (node (node (node (node (lf 1204357) (lf 1144013269854748700) (lf 1204357) (lf 1204357)) (node (lf 34638441930775) (lf 1022401787203895308) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101305051) (lf 7969840193544191967244) (lf 15101305051) (lf 15101305051)) (node (lf 3227907) (lf 990893084902883376) (lf 3227907) (lf 3227907))) (node (node (lf 1220629) (lf 1144016568389681196) (lf 1220629) (lf 1220629)) (node (lf 14161600707) (lf 1022435873004388378) (lf 14161600707) (lf 14161600707)) (node (lf 130307766132901) (lf 8560081965106489327636) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522875) (lf 999920078051590232) (lf 3522875) (lf 3522875))) (node (node (lf 14966595735) (lf 102266661453876) (lf 14966595735) (lf 14966595735)) (node (lf 130306155323589) (lf 1022425979412856888) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194605) (lf 990900779739562006) (lf 7584194605) (lf 7584194605)) (lf 3482023)) (node (node (lf 8560118009301034123428) (lf 9371972912422530613306) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14564237461) (lf 6493920523659648335884) (lf 14564237461) (lf 14564237461)) (node (lf 1859795) (lf 7674674284960909033504) (lf 1859795) (lf 1859795)) (lf 102258474139653))) (node (node (node (lf 57349) (lf 1144016568389681180) (lf 57349) (lf 57349)) (node (lf 94905178124558541550665754) (lf 1022439170599796748) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101321435) (lf 999920072951316492) (lf 15101321435) (lf 15101321435)) (node (lf 3195157) (lf 990906279042613296) (lf 3195157) (lf 3195157))) (node (node (lf 117657945956498) (lf 16107044908) (lf 117657945956498) (lf 117657945956498)) (node (lf 98531217821732469624815622) (lf 1130517866417356832) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394310) (lf 7674728321559367811092) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342663)) (node (node (lf 11476967587) (lf 125356405981236) (lf 11476967587) (lf 11476967587)) (node (lf 1712327) (lf 1022435875286089788) (lf 1712327) (lf 1712327)) (node (lf 7449927727) (lf 990879889286758426) (lf 7449927727) (lf 7449927727)) (lf 3408255)) (node (node (lf 90673421238059478307651596) (lf 131955086458956) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 122610110882003) (lf 990874390789013516) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800663) (lf 999887084515213344) (lf 8523800663) (lf 8523800663)) (lf 1080976068271767559))) (node (node (node (lf 109962438312068) (lf 1135030259721961500) (lf 109962438312068) (lf 109962438312068)) (node (lf 68723570860077) (lf 124809334915092) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690018337) (lf 693635710636474388) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277089) (lf 990910677626060856) (lf 3277089) (lf 3277089))) (node (node (lf 10805780629) (lf 138546787041326) (lf 10805780629) (lf 10805780629)) (node (lf 5973352521) (lf 1022435873675477028) (lf 5973352521) (lf 5973352521)) (node (lf 8855486620552901755048) (lf 6789122477532624715798) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3440987)) (node (node (lf 8412526037914533249156) (lf 1144026463994478646) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12396716473473078722576) (lf 1022425980218163268) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507057856721) (lf 120956614328346) (lf 132507057856721) (lf 132507057856721)) (lf 1089564)) (node (node (lf 3691421747) (lf 9372081014206750490710) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061472918) (lf 6936696424625011425292) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056379) (lf 7969786163542802956324) (lf 2056379) (lf 2056379)) (lf 15301910628))) (node (node (node (lf 5436088337) (lf 837768490630152236) (lf 5436088337) (lf 5436088337)) (node (lf 1432213954964701238) (lf 1022439171270885398) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 123709622460577) (lf 8560009907512451268628) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244337) (lf 120960238354494) (lf 3244337) (lf 3244337))) (node (node (lf 119859250946194) (lf 15033172014) (lf 119859250946194) (lf 119859250946194)) (node (lf 1679563) (lf 1044959919260631078) (lf 1679563) (lf 1679563)) (node (lf 2056429) (lf 990883187553255446) (lf 2056429) (lf 2056429)) (lf 3424615)) (node (node (lf 3288670245) (lf 17046683702) (lf 3288670245) (lf 3288670245)) (node (lf 1728659) (lf 1130525566220091472) (lf 1728659) (lf 1728659)) (node (lf 974899) (lf 6789149504627947126816) (lf 974899) (lf 974899)) (lf 102263507337262)) (node (node (lf 93091568025196665124454420) (lf 138553498501216) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1008925627905540248) (lf 792710504392294412) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14093884496544902529086) (lf 8191147093527231856678) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 123151745122332))))) (node (node (node (node (node (lf 548869) (lf 139646432804892) (lf 548869) (lf 548869)) (node (lf 99517816152213) (lf 139653278580836) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765696389844703002650) (lf 990888684440387596) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17114783967) (lf 8560118003799113007142) (lf 17114783967) (lf 17114783967))) (node (node (lf 1812127763) (lf 12080021548) (lf 1812127763) (lf 1812127763)) (node (lf 1548465) (lf 1022408385213284378) (lf 1548465) (lf 1548465)) (node (lf 811075) (lf 7674593213570546450452) (lf 811075) (lf 811075)) (node (lf 3424567) (lf 122060555403326) (lf 3424567) (lf 3424567))) (node (node (lf 33537051025429) (lf 1144040757645852718) (lf 33537051025429) (lf 33537051025429)) (node (lf 14698504387) (lf 1022425978875985968) (lf 14698504387) (lf 14698504387)) (node (lf 1958091) (lf 8191147084731138834454) (lf 1958091) (lf 1958091)) (lf 3260777)) (node (node (lf 7046897705) (lf 8855401027962940342330) (lf 7046897705) (lf 7046897705)) (node (lf 14698569875) (lf 1130525566756962392) (lf 14698569875) (lf 14698569875)) (node (lf 2023669) (lf 6789194540624220913696) (lf 2023669) (lf 2023669)) (lf 376837))) (node (node (node (lf 106501) (lf 123151745204252) (lf 106501) (lf 106501)) (node (lf 11511025036863824265240) (lf 1022418279878557708) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 16980353229) (lf 120955674804236) (lf 16980353229) (lf 16980353229)) (node (lf 3211529) (lf 8191201142220318539824) (lf 3211529) (lf 3211529))) (node (node (lf 10182836931263069331460) (lf 14362001452) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11953940561512800755716) (lf 1022407286104293408) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9003074085041039229092) (lf 846758097967349780) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3350935)) (node (node (lf 1826967) (lf 8043744285419708792884) (lf 1826967) (lf 1826967)) (node (lf 121509793800333) (lf 1130525564609478712) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315497005) (lf 8560226081394077073430) (lf 7315497005) (lf 7315497005)) (lf 3187075)) (node (node (lf 3959775267) (lf 139650460008506) (lf 3959775267) (lf 3959775267)) (node (lf 1098999269854691524) (lf 7674512144379207122956) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8389566565) (lf 846764695037116448) (lf 8389566565) (lf 8389566565)) (lf 1089590))) (node (node (node (lf 335889) (lf 1008923970718318620) (lf 335889) (lf 335889)) (node (lf 103916399583387) (lf 1022407285298987028) (lf 103916399583387) (lf 103916399583387)) (node (lf 14967070935) (lf 6936651393026784149524) (lf 14967070935) (lf 14967070935)) (node (lf 3162391) (lf 8560262124484747264048) (lf 3162391) (lf 3162391))) (node (node (lf 5972893719) (lf 98959670804526) (lf 5972893719) (lf 5972893719)) (node (lf 127008023044291) (lf 1022439171941974048) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243941) (lf 8191291198819703324692) (lf 62129454243941) (lf 62129454243941)) (lf 3490125)) (node (node (lf 8338730055520019054755) (lf 9372080995515052818484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1958087) (lf 1022439173821022268) (lf 1958087) (lf 1958087)) (node (lf 1958119) (lf 6936768489915630878746) (lf 1958119) (lf 1958119)) (lf 8925839388)) (node (node (lf 91277957943850287122169894) (lf 9371927891819419615318) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 135804250415303) (lf 6493947545257412608012) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783975) (lf 990900780410650656) (lf 17114783975) (lf 17114783975)) (lf 14362001413))) (node (node (node (lf 42334217805837) (lf 16107044892) (lf 42334217805837) (lf 42334217805837)) (node (lf 68723570745373) (lf 1022413882503069718) (lf 68723570745373) (lf 68723570745373)) (node (lf 1585320401457250336) (lf 6125039689778361270292) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227943) (lf 7969930291925018607676) (lf 3227943) (lf 3227943))) (node (node (lf 7969822190145161576596) (lf 12482723886) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 14564270279) (lf 1022418281623388198) (lf 14564270279) (lf 14564270279)) (node (lf 893027) (lf 7969714098252183502870) (lf 893027) (lf 893027)) (lf 3244383)) (node (node (lf 88859811084653856798556166) (lf 14630469686) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16174948553) (lf 1044959921273897028) (lf 16174948553) (lf 16174948553)) (node (lf 16175145169) (lf 990910675612794906) (lf 16175145169) (lf 16175145169)) (lf 98964972404780)) (node (node (lf 12148170915) (lf 9371972930014716657754) (lf 12148170915) (lf 12148170915)) (node (lf 12691792317210438467608) (lf 8191075021639542636556) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1711436586065690684) (lf 846766894060372004) (lf 1711436586065690684) (lf 1711436586065690684)) (lf 1144046255204073479)))) (node (node (node (node (lf 548871) (lf 139646432821276) (lf 548871) (lf 548871)) (node (lf 6936804533563976614036) (lf 138554572243056) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510733439131) (lf 7674674273965792755724) (lf 121510733439131) (lf 121510733439131)) (node (lf 2089201) (lf 936839987327385638) (lf 2089201) (lf 2089201))) (node (node (lf 14161191059) (lf 112155286749228) (lf 14161191059) (lf 14161191059)) (node (lf 1515681) (lf 846761398985261082) (lf 1515681) (lf 1515681)) (node (lf 1859779) (lf 6936768486617095995412) (lf 1859779) (lf 1859779)) (node (lf 3277113) (lf 8560262135479863541828) (lf 3277113) (lf 3277113))) (node (node (lf 33537319477261) (lf 1144052852273938478) (lf 33537319477261) (lf 33537319477261)) (node (lf 12249124497688531386436) (lf 1022439173015715888) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056395) (lf 846759197478977558) (lf 2056395) (lf 2056395)) (lf 3457387)) (node (node (lf 15637749927) (lf 119859250413626) (lf 15637749927) (lf 15637749927)) (node (lf 14832787653) (lf 127558584336488) (lf 14832787653) (lf 14832787653)) (node (lf 2056439) (lf 7674638256163890004000) (lf 2056439) (lf 2056439)) (lf 98964972421172))) (node (node (node (lf 1155205) (lf 139646432886812) (lf 1155205) (lf 1155205)) (node (lf 12416622745) (lf 1022424876948422668) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701915) (lf 8191237151226128269324) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326217) (lf 999895880608235568) (lf 3326217) (lf 3326217))) (node (node (lf 1237015) (lf 14630469676) (lf 1237015) (lf 1237015)) (node (lf 13758963909) (lf 1022418281220735008) (lf 13758963909) (lf 13758963909)) (node (lf 108203214782563847118798918) (lf 8191201126827155750932) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227973)) (node (node (lf 10625756950164750401552) (lf 9371909858729212428340) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8707854109071898132620) (lf 882808887701962812) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 6125039693076896153626) (lf 15906676941) (lf 15906676941)) (lf 3416479)) (node (node (lf 26941055131661) (lf 8265123241897275113548) (lf 26941055131661) (lf 26941055131661)) (node (lf 1098999269451923604) (lf 6124994649384040972300) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2072821) (lf 8191201133424225517600) (lf 2072821) (lf 2072821)) (lf 12482723845))) (node (node (node (lf 79791760605869320014184452) (lf 1144031961552699420) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 9224218816401005428890) (lf 846758100450377748) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17114587355) (lf 990874391325884436) (lf 17114587355) (lf 17114587355)) (node (lf 3293463) (lf 990895284463042616) (lf 3293463) (lf 3293463))) (node (node (lf 3825475609) (lf 12080021550) (lf 3825475609) (lf 3825475609)) (node (lf 4899528773) (lf 1022413883442593828) (lf 4899528773) (lf 4899528773)) (node (lf 62129454227497) (lf 8560289130689348747284) (lf 62129454227497) (lf 62129454227497)) (lf 3178841)) (node (node (lf 88253503491431971867082756) (lf 12482723894) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 62127843418185) (lf 124807723647038) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510992464) (lf 8560081968405024210970) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 102263507337244)) (node (node (lf 1450033) (lf 125358687682646) (lf 1450033) (lf 1450033)) (node (lf 122609976533143) (lf 7674539165976971395084) (lf 122609976533143) (lf 122609976533143)) (node (lf 1024123) (lf 8191291205416773091360) (lf 1024123) (lf 1024123)) (lf 14630469639))) (node (node (node (lf 1155204) (lf 1144052852273938460) (lf 1155204) (lf 1155204)) (node (lf 16980091061) (lf 137998776123414) (lf 16980091061) (lf 16980091061)) (node (lf 123710025179345) (lf 720657308400746516) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391789) (lf 8191327249606954909756) (lf 3391789) (lf 3391789))) (node (node (lf 50031738724379) (lf 1144026463994478638) (lf 50031738724379) (lf 50031738724379)) (node (lf 15638012101) (lf 1022424878693253158) (lf 15638012101) (lf 15638012101)) (node (lf 909355) (lf 990882088041611286) (lf 909355) (lf 909355)) (lf 3473761)) (node (node (lf 15436415143) (lf 1144037459110920246) (lf 15436415143) (lf 15436415143)) (node (lf 5839151171) (lf 1022439174492110918) (lf 5839151171) (lf 5839151171)) (node (lf 8892402629997261095088) (lf 6789140497428692369440) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 125353251864620)) (node (node (lf 837768498751226002) (lf 9372026973210245202010) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 15101272279) (lf 7969732107153134878732) (lf 15101272279) (lf 15101272279)) (node (lf 16980484317) (lf 936838887815757860) (lf 16980484317) (lf 16980484317)) (lf 17046741118)))) (node (node (node (node (lf 286739) (lf 1080962874132037660) (lf 286739) (lf 286739)) (node (lf 9002857884217955877012) (lf 138001326563388) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956933029609626) (lf 8560117989505461846028) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072801) (lf 990910676418101286) (lf 2072801) (lf 2072801))) (node (node (lf 12013756563) (lf 1080966172666970156) (lf 12013756563) (lf 12013756563)) (node (lf 4765294659) (lf 1022424877887946778) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280612) (lf 7674638249566820237332) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440955) (lf 990910679236673616) (lf 3440955) (lf 3440955))) (node (node (lf 1319067) (lf 8043618184630142189620) (lf 1319067) (lf 1319067)) (node (lf 12249124497688531337228) (lf 1022420481854636088) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7584194661) (lf 120956345892886) (lf 7584194661) (lf 7584194661)) (lf 3408241)) (node (node (lf 12416589993) (lf 9298167921729048674362) (lf 12416589993) (lf 12416589993)) (node (lf 16443482329) (lf 5903624713299868942348) (lf 16443482329) (lf 16443482329)) (node (lf 2056419) (lf 8560081971703559094304) (lf 2056419) (lf 2056419)) (lf 12080021509))) (node (node (node (lf 188423) (lf 1008908577555300380) (lf 188423) (lf 188423)) (node (lf 34638710399003) (lf 120955675107340) (lf 34638710399003) (lf 34638710399003)) (node (lf 1576329145255452758) (lf 8191291194421656813580) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3293453) (lf 8191237171017337569328) (lf 3293453) (lf 3293453))) (node (node (lf 10256777044238889312262) (lf 1144037459110920236) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 8412634141899923931268) (lf 1022424878290599968) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805324288167) (lf 120956211675156) (lf 135805324288167) (lf 135805324288167)) (lf 3211591)) (node (node (lf 1843361) (lf 123157382692916) (lf 1843361) (lf 1843361)) (node (lf 1712331) (lf 1022431477239513148) (lf 1712331) (lf 1712331)) (node (lf 8523751535) (lf 720660606935629850) (lf 8523751535) (lf 8523751535)) (lf 3539325)) (node (node (lf 33538124849165) (lf 8855464088253328293964) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232775720983) (lf 7305586270103599759372) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007221) (lf 936836688792502304) (lf 2007221) (lf 2007221)) (lf 1026932874152804428))) (node (node (node (lf 1384601) (lf 1144034160575987740) (lf 1384601) (lf 1384601)) (node (lf 33539064504349) (lf 1022425976996937748) (lf 33539064504349) (lf 33539064504349)) (node (lf 2089183) (lf 6493947549655459119124) (lf 2089183) (lf 2089183)) (node (lf 3178785) (lf 7969876246530466807864) (lf 3178785) (lf 3178785))) (node (node (lf 10805780631) (lf 119852807667758) (lf 10805780631) (lf 10805780631)) (node (lf 5436416069) (lf 124805576114212) (lf 5436416069) (lf 5436416069)) (node (lf 132506789388457) (lf 6051252714582900473878) (lf 132506789388457) (lf 132506789388457)) (lf 3342681)) (node (node (lf 125906229469349) (lf 1008918473160097846) (lf 125906229469349) (lf 125906229469349)) (node (lf 12396644407632368042000) (lf 15235514430) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16175194321) (lf 7969840201240773361690) (lf 16175194321) (lf 16175194321)) (lf 125351036682245)) (node (node (lf 11216124826914660876304) (lf 9372026971011221946454) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8191327264458147414166) (lf 6125039685380314759180) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072827) (lf 999920074293493792) (lf 2072827) (lf 2072827)) (lf 1080989263820882020))) (node (node (node (lf 3288473613) (lf 376876) (lf 3288473613) (lf 3288473613)) (node (lf 69823216705583) (lf 1130517865746268182) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101305041) (lf 7969714097152671875092) (lf 15101305041) (lf 15101305041)) (node (lf 3440943) (lf 972885277557686334) (lf 3440943) (lf 3440943))) (node (node (lf 14698111123) (lf 1008926169741606958) (lf 14698111123) (lf 14698111123)) (node (lf 6107537483) (lf 1022435873809694758) (lf 6107537483) (lf 6107537483)) (node (lf 109412288176133264657432618) (lf 7305658333195195957270) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3424613)) (node (node (lf 3288670247) (lf 16107044918) (lf 3288670247) (lf 3288670247)) (node (lf 1761491) (lf 124809335406672) (lf 1761491) (lf 1761491)) (node (lf 958515) (lf 7969732118148251156512) (lf 958515) (lf 958515)) (lf 1089580)) (node (node (lf 31339638464533) (lf 9371972933313251541088) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622509721) (lf 747674508118507532) (lf 123709622509721) (lf 123709622509721)) (node (lf 2089087) (lf 6789194543922755797030) (lf 2089087) (lf 2089087)) (lf 102258474057756)))) (node (node (node (node (lf 1335443) (lf 102258474139676) (lf 1335443) (lf 1335443)) (node (lf 31339772698647) (lf 1022405085738827788) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709890977997) (lf 990895281510252556) (lf 123709890977997) (lf 123709890977997)) (node (lf 3416479) (lf 8560118009296671146032) (lf 3416479) (lf 3416479))) (node (node (lf 29139004465171) (lf 1080976068271767596) (lf 29139004465171) (lf 29139004465171)) (node (lf 8338874188302428700867) (lf 124809334964250) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134705812644005) (lf 7674674278363839266836) (lf 134705812644005) (lf 134705812644005)) (node (lf 3162431) (lf 1044957174105440350) (lf 3162431) (lf 3162431))) (node (node (lf 1826977) (lf 9297996781644673400884) (lf 1826977) (lf 1826977)) (node (lf 114912724033677) (lf 1022431476971077688) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501029) (lf 8191246163922941165590) (lf 8389501029) (lf 8389501029)) (lf 3359091)) (node (node (lf 1400875) (lf 126456320278586) (lf 1400875) (lf 1400875)) (node (lf 16443449493) (lf 6789068428839538032652) (lf 16443449493) (lf 16443449493)) (node (lf 1859763) (lf 7969822190140798730272) (lf 1859763) (lf 1859763)) (lf 102263507337270))) (node (node (node (lf 139271) (lf 1008918473160097820) (lf 139271) (lf 139271)) (node (lf 94905178124558541550600218) (lf 1044959917515800588) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101321431) (lf 1044956069225103372) (lf 15101321431) (lf 15101321431)) (node (lf 3227925) (lf 8191291214212866113584) (lf 3227925) (lf 3227925))) (node (node (lf 1253401) (lf 1144046255204073516) (lf 1253401) (lf 1253401)) (node (lf 12027736550504451858438) (lf 1022435873407041568) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 9076870068535266394278) (lf 8191237155624174780436) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244363)) (node (node (lf 12013838499) (lf 126455917625396) (lf 12013838499) (lf 12013838499)) (node (lf 1827025) (lf 1130522266342981692) (lf 1827025) (lf 1827025)) (node (lf 8523735087) (lf 8191075029336124031002) (lf 8523735087) (lf 8523735087)) (lf 3441023)) (node (node (lf 90673421238057828838834188) (lf 138552156323916) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119311441748167) (lf 8191029985643268849676) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800631) (lf 1044923081460006944) (lf 8523800631) (lf 8523800631)) (lf 13690830853))) (node (node (node (lf 1812045835) (lf 1144037459110920220) (lf 1812045835) (lf 1812045835)) (node (lf 68723570860061) (lf 1044959918052671508) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332689952801) (lf 7674539170375017906196) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293473) (lf 999920075904106552) (lf 3293473) (lf 3293473))) (node (node (lf 12416393365) (lf 139646432886830) (lf 12416393365) (lf 12416393365)) (node (lf 7047094345) (lf 124809335046180) (lf 7047094345) (lf 7047094345)) (node (lf 1049465172316979368) (lf 6936696430122569564182) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3473755)) (node (node (lf 1026919682161262724) (lf 1035945568885194806) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 101553901350691461164236816) (lf 1022431477776384068) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507057856689) (lf 999883785980330010) (lf 132507057856689) (lf 132507057856689)) (lf 229383)) (node (node (lf 3959857203) (lf 8412724223781565628506) (lf 3959857203) (lf 3959857203)) (node (lf 9076798001593970114710) (lf 720652910354235404) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 990888686051000356) (lf 2072701) (lf 2072701)) (lf 15301640199))) (node (node (node (lf 5436219409) (lf 963869282075574316) (lf 5436219409) (lf 5436219409)) (node (lf 1432213954964668462) (lf 1130525562327777302) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 15101272225) (lf 6493992585651732906004) (lf 15101272225) (lf 15101272225)) (node (lf 3260721) (lf 999913472794427454) (lf 3260721) (lf 3260721))) (node (node (lf 18143888236565) (lf 1144037459110920238) (lf 18143888236565) (lf 18143888236565)) (node (lf 13758980291) (lf 1022418282294476848) (lf 13758980291) (lf 13758980291)) (node (lf 1941707) (lf 8191102048734865047574) (lf 1941707) (lf 1941707)) (lf 3457383)) (node (node (lf 3825541157) (lf 1144052852273938486) (lf 3825541157) (lf 3825541157)) (node (lf 14698602707) (lf 1044959922079203408) (lf 14698602707) (lf 14698602707)) (node (lf 811091) (lf 747685503234785312) (lf 811091) (lf 811091)) (lf 123151745138695)) (node (node (lf 101716973740197) (lf 139653010145376) (lf 101716973740197) (lf 101716973740197)) (node (lf 1794139) (lf 7231916387398939181068) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902398014) (lf 8560081975002093977638) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 126450682658844))))) (node (node (node (node (node (lf 90119) (lf 112155286683676) (lf 90119) (lf 90119)) (node (lf 103916265447573) (lf 131956831289446) (lf 103916265447573) (lf 103916265447573)) (node (lf 12765696389844702937114) (lf 8191147079233580695564) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1148555360443678942) (lf 846767993571999782) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10134659219) (lf 1135006070465789996) (lf 10134659219) (lf 10134659219)) (node (lf 1548449) (lf 1022413882771505178) (lf 1548449) (lf 1548449)) (node (lf 811043) (lf 990883187419037716) (lf 811043) (lf 811043)) (node (lf 3178809) (lf 127558113624126) (lf 3178809) (lf 3178809))) (node (node (lf 33537051025421) (lf 16107044910) (lf 33537051025421) (lf 33537051025421)) (node (lf 1679437) (lf 1022431476434206768) (lf 1679437) (lf 1679437)) (node (lf 1958059) (lf 6936804516513626652694) (lf 1958059) (lf 1958059)) (lf 3309929)) (node (node (lf 11342766245) (lf 117660227125306) (lf 11342766245) (lf 11342766245)) (node (lf 14832836819) (lf 1044959922616074328) (lf 14832836819) (lf 14832836819)) (node (lf 2007267) (lf 6936768493214165762080) (lf 2007267) (lf 2007267)) (lf 1089582))) (node (node (node (lf 172037) (lf 126450682740764) (lf 172037) (lf 172037)) (node (lf 1405154423445192728) (lf 846753702403866636) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1135030266232520908) (lf 999876089398935564) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3227913) (lf 8560136023695180660784) (lf 3227913) (lf 3227913))) (node (node (lf 12147925139) (lf 1135024762163740716) (lf 12147925139) (lf 12147925139)) (node (lf 13758931139) (lf 1022408385615937568) (lf 13758931139) (lf 13758931139)) (node (lf 9003056068993060733092) (lf 7674692292762348781588) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3547567)) (node (node (lf 122056529363094) (lf 8265105214304626065460) (lf 122056529363094) (lf 122056529363094)) (node (lf 8707854109071898132676) (lf 1044959920468590648) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177957) (lf 990910675344359446) (lf 16175177957) (lf 16175177957)) (lf 3219847)) (node (node (lf 3959775243) (lf 9372080998813587701818) (lf 3959775243) (lf 3959775243)) (node (lf 990910679371776148) (lf 990873291277369356) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8389566517) (lf 7674692299359418548256) (lf 8389566517) (lf 8389566517)) (lf 918836587491065914))) (node (node (node (lf 598033) (lf 1026938369496236060) (lf 598033) (lf 598033)) (node (lf 1126003273486450858) (lf 1022408384810631188) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 14967070935) (lf 7305586274501646270484) (lf 14967070935) (lf 14967070935)) (node (lf 3211543) (lf 999920075367235632) (lf 3211543) (lf 3211543))) (node (node (lf 2214797333) (lf 837768490630152238) (lf 2214797333) (lf 2214797333)) (node (lf 15503909063) (lf 1130525562998865952) (lf 15503909063) (lf 15503909063)) (node (lf 57731273498697) (lf 8560226080294565445652) (lf 57731273498697) (lf 57731273498697)) (lf 3211601)) (node (node (lf 1351717) (lf 918836583665713206) (lf 1351717) (lf 1351717)) (node (lf 1958111) (lf 1130525564877914172) (lf 1958111) (lf 1958111)) (node (lf 2089199) (lf 792718200973688858) (lf 2089199) (lf 2089199)) (lf 98964972404764)) (node (node (lf 11142328842871013457958) (lf 8412724221582542372950) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 119311441649815) (lf 6789095450437302304780) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783959) (lf 8560181050895361425440) (lf 17114783959) (lf 17114783959)) (lf 14362386518))) (node (node (node (lf 80999653353768227677749252) (lf 1135039055815114780) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12685107381) (lf 1022418280549646358) (lf 12685107381) (lf 12685107381)) (node (lf 1585320401054597152) (lf 6493974571253223391252) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260711) (lf 990906279847919676) (lf 3260711) (lf 3260711))) (node (node (lf 1269787) (lf 1135009369000722478) (lf 1269787) (lf 1269787)) (node (lf 15638012103) (lf 846767996055027750) (lf 15638012103) (lf 15638012103)) (node (lf 893003) (lf 990879889018322966) (lf 893003) (lf 893003)) (lf 3318163)) (node (node (lf 88859811120682653817520134) (lf 1135026961187029046) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 132505178579145) (lf 1022431477910601798) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175145137) (lf 999920073890840602) (lf 16175145137) (lf 16175145137)) (lf 8925921324)) (node (node (lf 12148170899) (lf 126458467762266) (lf 12148170899) (lf 12148170899)) (node (lf 1549287205854838808) (lf 8560009903114404757516) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 14020088513050675347516) (lf 7969840206738331500580) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 16912449541)))) (node (node (node (node (lf 155659) (lf 837768490630152220) (lf 155659) (lf 155659)) (node (lf 9002857885867424759972) (lf 139654083887216) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510733373595) (lf 7969822179145682452492) (lf 121510733373595) (lf 121510733373595)) (node (lf 2089185) (lf 120957419634726) (lf 2089185) (lf 2089185))) (node (node (lf 10403111059) (lf 442412) (lf 10403111059) (lf 10403111059)) (node (lf 1450145) (lf 1022420479841370138) (lf 1450145) (lf 1450145)) (node (lf 1859747) (lf 792714902438805524) (lf 1859747) (lf 1859747)) (node (lf 3309881) (lf 990906280519008326) (lf 3309881) (lf 3309881))) (node (node (lf 33537050976269) (lf 837768490630168628) (lf 33537050976269) (lf 33537050976269)) (node (lf 12248998395249496195084) (lf 1130525564072607792) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2056363) (lf 990895282181341206) (lf 2056363) (lf 2056363)) (lf 3539307)) (node (node (lf 11879653541) (lf 9298140900131284402234) (lf 11879653541) (lf 11879653541)) (node (lf 14832787605) (lf 1044959923018727518) (lf 14832787605) (lf 14832787605)) (node (lf 2023651) (lf 7969786161343779700768) (lf 2023651) (lf 2023651)) (lf 918833288956182580))) (node (node (node (lf 1220741) (lf 918836583665713180) (lf 1220741) (lf 1220741)) (node (lf 101716906541208) (lf 1022425976460066828) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825498701911) (lf 8560172032700990390284) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195149) (lf 1044931877553029168) (lf 3195149) (lf 3195149))) (node (node (lf 10256632912558071889926) (lf 1144034160575987756) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 125907840344261) (lf 846764697520144416) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798886) (lf 8560136008302017871892) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293509)) (node (node (lf 1297089471455625232) (lf 8265123228703135580212) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8707854107422429315212) (lf 1022424880169648188) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484301) (lf 6493974574551758274586) (lf 16980484301) (lf 16980484301)) (lf 3441021)) (node (node (lf 33538393350181) (lf 119860458373196) (lf 33538393350181) (lf 33538393350181)) (node (lf 1098999269854576788) (lf 6493929530858903093260) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16980549813) (lf 8560136014899087638560) (lf 16980549813) (lf 16980549813)) (lf 12483338298))) (node (node (node (lf 1253509) (lf 1008926169741606940) (lf 1253509) (lf 1253509)) (node (lf 1126002723126591642) (lf 1022420479438716948) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 17114587351) (lf 8559964871516177481748) (lf 17114587351) (lf 17114587351)) (node (lf 3326231) (lf 936849882932035640) (lf 3326231) (lf 3326231))) (node (node (lf 5972959257) (lf 1144013269854748718) (lf 5972959257) (lf 5972959257)) (node (lf 5436416071) (lf 1022418281489170468) (lf 5436416071) (lf 5436416071)) (node (lf 13282128667113555558440) (lf 6125012669280108625942) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3227993)) (node (node (lf 88255274414891845003001860) (lf 1135009369000722486) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 62128917192781) (lf 124807857881150) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992432) (lf 990893083426488346) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 112159112134684)) (node (node (lf 62125695688749) (lf 9371972927815693402198) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804653068439) (lf 990876589812301836) (lf 135804653068439) (lf 135804653068439)) (node (lf 1040507) (lf 8560226086891635212320) (lf 1040507) (lf 1040507)) (lf 15033475168))) (node (node (node (lf 13691363460) (lf 98959536537644) (lf 13691363460) (lf 13691363460)) (node (lf 138551150198964) (lf 1022424877619511318) (lf 138551150198964) (lf 138551150198964)) (node (lf 15101321433) (lf 7231844334202947633172) (lf 15101321433) (lf 15101321433)) (node (lf 3457325) (lf 999920076172542012) (lf 3457325) (lf 3457325))) (node (node (lf 10404369013426366930962) (lf 14362001454) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 14564335817) (lf 1022425978204897318) (lf 14564335817) (lf 14564335817)) (node (lf 811083) (lf 8191093041535610290198) (lf 811083) (lf 811083)) (lf 3490145)) (node (node (lf 15436406946) (lf 1035953265466703926) (lf 15436406946) (lf 15436406946)) (node (lf 5839151123) (lf 1044959921408114758) (lf 5839151123) (lf 5839151123)) (node (lf 974965) (lf 6936714450018637217824) (lf 974965) (lf 974965)) (lf 125351036813319)) (node (node (lf 1482805) (lf 138553095848026) (lf 1482805) (lf 1482805)) (node (lf 14564384969) (lf 990882087370522636) (lf 14564384969) (lf 14564384969)) (node (lf 16980484285) (lf 990900780679086116) (lf 16980484285) (lf 16980484285)) (lf 17046683655)))) (node (node (node (node (lf 548883) (lf 12080021532) (lf 548883) (lf 548883)) (node (lf 9002857885867424645268) (lf 1022398488668962828) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224362949183415074970) (lf 846753699920838668) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1974497) (lf 6936804530807277813808) (lf 1974497) (lf 1974497))) (node (node (lf 14161240211) (lf 12482723884) (lf 14161240211) (lf 14161240211)) (node (lf 13356277955) (lf 1022431474957811738) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 990888684977258516) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473723) (lf 8560262142076933308496) (lf 3473723) (lf 3473723))) (node (node (lf 14966595739) (lf 8264979113515059462196) (lf 14966595739) (lf 14966595739)) (node (lf 114912724082885) (lf 1130506872911527992) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389533805) (lf 7969876227838769135638) (lf 8389533805) (lf 8389533805)) (lf 3441009)) (node (node (lf 15637815465) (lf 9371954898024021098554) (lf 15637815465) (lf 15637815465)) (node (lf 14832836757) (lf 6051198665889813790732) (lf 14832836757) (lf 14832836757)) (node (lf 2056403) (lf 828750296527601696) (lf 2056403) (lf 2056403)) (lf 12080685108))) (node (node (node (lf 319495) (lf 12482723868) (lf 319495) (lf 319495)) (node (lf 33539064487963) (lf 124809334849548) (lf 33539064487963) (lf 33539064487963)) (node (lf 123710025195735) (lf 8560226075896518934540) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326221) (lf 8560172052492199690288) (lf 3326221) (lf 3326221))) (node (node (lf 14429659287) (lf 15301640236) (lf 14429659287) (lf 14429659287)) (node (lf 1630279) (lf 1022425977802244128) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 999880487445446676) (lf 128108608413863) (lf 128108608413863)) (lf 3260743)) (node (node (lf 2617548835) (lf 9298167918430513791028) (lf 2617548835) (lf 2617548835)) (node (lf 14966988999) (lf 1130517868296405052) (lf 14966988999) (lf 14966988999)) (node (lf 7584210991) (lf 7674566195271317061658) (lf 7584210991) (lf 7584210991)) (lf 3359103)) (node (node (lf 90673421238059478307651620) (lf 125358016593996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48934106488855) (lf 7674521151578461880332) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 972865486348337184) (lf 2023543) (lf 2023543)) (lf 1026932871938015239))) (node (node (node (lf 1646745) (lf 1026943867054456860) (lf 1646745) (lf 1646745)) (node (lf 68723570860085) (lf 1022431474555158548) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 6789095454835348815892) (lf 1843297) (lf 1843297)) (node (lf 3211553) (lf 990906279579484216) (lf 3211553) (lf 3211553))) (node (node (lf 12416393367) (lf 123151745204270) (lf 12416393367) (lf 12416393367)) (node (lf 5973286981) (lf 1022424878559035428) (lf 5973286981) (lf 5973286981)) (node (lf 1080992019110461640) (lf 6125039690877872898070) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3359067)) (node (node (lf 810740302977712260) (lf 13690830902) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12396716465226405969936) (lf 16846127166) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175194289) (lf 990895282449776666) (lf 16175194289) (lf 16175194289)) (lf 125351036682247)) (node (node (lf 16174686377) (lf 138552827412566) (lf 16174686377) (lf 16174686377)) (node (lf 9076798002144061571222) (lf 6493974566855176880140) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2089211) (lf 1044956070567280672) (lf 2089211) (lf 2089211)) (lf 1080989262411497479))) (node (node (node (lf 5435957261) (lf 139646432821292) (lf 5435957261) (lf 5435957261)) (node (lf 69823216672815) (lf 1022435872735952918) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101304993) (lf 990879888884105236) (lf 15101304993) (lf 15101304993)) (node (lf 3457327) (lf 120959432949822) (lf 3457327) (lf 3457327))) (node (node (lf 14698373275) (lf 14630469678) (lf 14698373275) (lf 14698373275)) (node (lf 6107521091) (lf 124809335062566) (lf 6107521091) (lf 6107521091)) (node (lf 1958125) (lf 7674593214670058078230) (lf 1958125) (lf 1958125)) (lf 3457381)) (node (node (lf 3825541159) (lf 1144046255204073526) (lf 3825541159) (lf 3825541159)) (node (lf 1794259) (lf 138003474939984) (lf 1794259) (lf 1794259)) (node (lf 974947) (lf 990882088712699936) (lf 974947) (lf 974947)) (lf 360455)) (node (node (lf 33538661720085) (lf 126458870415456) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101272265) (lf 990883186882166796) (lf 15101272265) (lf 15101272265)) (node (lf 69826438225983) (lf 6936768496512700645414) (lf 69826438225983) (lf 69826438225983)) (lf 112155286667292)))) (node (node (node (node (lf 1597587) (lf 112155286749212) (lf 1597587) (lf 1597587)) (node (lf 34638307581975) (lf 1022407284762116108) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853197) (lf 8191201122429109239820) (lf 14832853197) (lf 14832853197)) (node (lf 3514795) (lf 846773491130138672) (lf 3514795) (lf 3514795))) (node (node (lf 83417800140907063963435012) (lf 13690830892) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1613893) (lf 138003474497562) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 7969822183543728963604) (lf 128108474179749) (lf 128108474179749)) (lf 3244351)) (node (node (lf 1269911) (lf 9371783757939645825076) (lf 1269911) (lf 1269911)) (node (lf 130306960662733) (lf 1130517868027969592) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315693613) (lf 7969930271034297679894) (lf 7315693613) (lf 7315693613)) (lf 3424627)) (node (node (lf 3154485291) (lf 131953878499386) (lf 3154485291) (lf 3154485291)) (node (lf 14832672917) (lf 6936642381429482881036) (lf 14832672917) (lf 14832672917)) (node (lf 1728691) (lf 990893083829141536) (lf 1728691) (lf 1728691)) (lf 125353251864630))) (node (node (node (lf 204807) (lf 1026932871938015260) (lf 204807) (lf 204807)) (node (lf 94905178115550791936065562) (lf 1022399588717477908) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101321431) (lf 8560289126291302236172) (lf 15101321431) (lf 15101321431)) (node (lf 3277077) (lf 8560226095687728234544) (lf 3277077) (lf 3277077))) (node (node (lf 1677910037) (lf 16912449580) (lf 1677910037) (lf 1677910037)) (node (lf 14430052551) (lf 1130522264463933472) (lf 14430052551) (lf 14430052551)) (node (lf 8781695141208057757862) (lf 8560172037099036901396) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3375437)) (node (node (lf 11476983971) (lf 131953475846196) (lf 11476983971) (lf 11476983971)) (node (lf 1958097) (lf 120958896332860) (lf 1958097) (lf 1958097)) (node (lf 16175194343) (lf 990882088310046746) (lf 16175194343) (lf 16175194343)) (lf 3473791)) (node (node (lf 34637904994347) (lf 139651667968076) (lf 34637904994347) (lf 34637904994347)) (node (lf 122610110881991) (lf 8559964867118130970636) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798679) (lf 7674728328156437577760) (lf 7986798679) (lf 7986798679)) (lf 13691297868))) (node (node (node (lf 5033271307) (lf 15301640220) (lf 5033271307) (lf 5033271307)) (node (lf 33538661785629) (lf 1130488178931875862) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332287299617) (lf 990876590349172756) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195173) (lf 882808885621538876) (lf 3195173) (lf 3195173))) (node (node (lf 14563877013) (lf 918836583665713198) (lf 14563877013) (lf 14563877013)) (node (lf 7047159881) (lf 1022439172210409508) (lf 7047159881) (lf 7047159881)) (node (lf 1080992019110232232) (lf 720658407912374294) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3490139)) (node (node (lf 1368103) (lf 14362001462) (lf 1368103) (lf 1368103)) (node (lf 14027432137) (lf 1022435875822960708) (lf 14027432137) (lf 14027432137)) (node (lf 16175177937) (lf 990899680496353306) (lf 16175177937) (lf 16175177937)) (lf 138546786828293)) (node (node (lf 3959873587) (lf 123159932829786) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 7674566187574735667212) (lf 1777753) (lf 1777753)) (node (lf 1711436586065756268) (lf 8191147092427720228900) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 15435874309))) (node (node (node (lf 1204243) (lf 981883680853491756) (lf 1204243) (lf 1204243)) (node (lf 12685090993) (lf 1044959918186889238) (lf 12685090993) (lf 12685090993)) (node (lf 8302034753247350751392) (lf 7674584206371291693076) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3309873) (lf 1044949469739221054) (lf 3309873) (lf 3309873))) (node (node (lf 18143888236557) (lf 15301640238) (lf 18143888236557) (lf 18143888236557)) (node (lf 14698520779) (lf 846773493613166640) (lf 14698520779) (lf 14698520779)) (node (lf 1941675) (lf 6936768487716607623190) (lf 1941675) (lf 1941675)) (lf 3178857)) (node (node (lf 7046766629) (lf 112162668904506) (lf 7046766629) (lf 7046766629)) (node (lf 14430134467) (lf 124809335472216) (lf 14430134467) (lf 14430134467)) (node (lf 811059) (lf 7674593220167616217120) (lf 811059) (lf 811059)) (lf 125353251864622)) (node (node (lf 101716973740181) (lf 126459138850916) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232909840411) (lf 7305703363693911605260) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544365527102) (lf 6936804525309719674918) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 131948911886364))))) (node (node (node (node (node (lf 155655) (lf 123151745138716) (lf 155655) (lf 155655)) (node (lf 101716973625493) (lf 138553901154406) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696388194831515674) (lf 8560081960708442816524) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17114833121) (lf 990895283255083046) (lf 17114833121) (lf 17114833121))) (node (node (lf 10403094675) (lf 1144013269854748716) (lf 10403094675) (lf 10403094675)) (node (lf 12416589985) (lf 1022418280818081818) (lf 12416589985) (lf 12416589985)) (node (lf 1876195) (lf 8560036929110215540756) (lf 1876195) (lf 1876195)) (node (lf 3211577) (lf 7969930296323065118788) (lf 3211577) (lf 3211577))) (node (node (lf 18143888187405) (lf 16912449582) (lf 18143888187405) (lf 18143888187405)) (node (lf 42336231399437) (lf 1022435874480783408) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859787) (lf 7674674279463350894614) (lf 1859787) (lf 1859787)) (lf 3359083)) (node (node (lf 11879653543) (lf 9371909862027747311674) (lf 11879653543) (lf 11879653543)) (node (lf 14564352197) (lf 124809469722718) (lf 14564352197) (lf 14564352197)) (node (lf 2007251) (lf 792721499508572192) (lf 2007251) (lf 2007251)) (lf 139646432821253))) (node (node (node (lf 303109) (lf 442396) (lf 303109) (lf 303109)) (node (lf 1405154423310975000) (lf 1022420478901846028) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1826911) (lf 1044912086343729164) (lf 1826911) (lf 1826911)) (node (lf 3260681) (lf 936845484885524528) (lf 3260681) (lf 3260681))) (node (node (lf 12147957909) (lf 1144031961552699436) (lf 12147957909) (lf 12147957909)) (node (lf 125907840311491) (lf 1022413883174158368) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074083391570215076) (lf 7969840197942238478356) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178821)) (node (node (lf 1318945) (lf 117659824472116) (lf 1318945) (lf 1318945)) (node (lf 8117504253868195217548) (lf 103360737296444) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177933) (lf 999920073622405142) (lf 16175177933) (lf 16175177933)) (lf 3375485)) (node (node (lf 12550758563) (lf 117661435084876) (lf 12550758563) (lf 12550758563)) (node (lf 1098999269854691476) (lf 8191020978444014092300) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 7852564533) (lf 7969840204539308245024) (lf 7852564533) (lf 7852564533)) (lf 1026922978548154426))) (node (node (node (lf 598041) (lf 14362001436) (lf 598041) (lf 598041)) (node (lf 1126003273486450842) (lf 1022413882368851988) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 17114587355) (lf 7674521155976508391444) (lf 17114587355) (lf 17114587355)) (node (lf 3227927) (lf 8560289146082511536176) (lf 3227927) (lf 3227927))) (node (node (lf 3825410069) (lf 981883680853491758) (lf 3825410069) (lf 3825410069)) (node (lf 1035945575462789314) (lf 1044959918857977888) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 62129454243913) (lf 8191327227616722354196) (lf 62129454243913) (lf 62129454243913)) (lf 3244369)) (node (node (lf 29140078338083) (lf 981886979388424246) (lf 29140078338083) (lf 29140078338083)) (node (lf 1071978771065159878) (lf 1044938474623098940) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1974385) (lf 7674638252865355120666) (lf 1974385) (lf 1974385)) (lf 98959536390151)) (node (node (lf 11142328850567662002218) (lf 123159664394326) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 135804250415255) (lf 6936669403027247153164) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781975) (lf 7969930276531855818784) (lf 16577781975) (lf 16577781975)) (lf 14630469637))) (node (node (node (lf 81000833945388945089052676) (lf 16912449564) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16980091067) (lf 846759199962005526) (lf 16980091067) (lf 16980091067)) (node (lf 123710025212121) (lf 6789122476433113088020) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309863) (lf 8191291220809935880252) (lf 3309863) (lf 3309863))) (node (node (lf 50029725442067) (lf 1144016568389681198) (lf 50029725442067) (lf 50029725442067)) (node (lf 14027399365) (lf 1022420480646676518) (lf 14027399365) (lf 14027399365)) (node (lf 892971) (lf 8560009908611962896406) (lf 892971) (lf 892971)) (lf 3375457)) (node (node (lf 11275657378) (lf 1144034160575987766) (lf 11275657378) (lf 11275657378)) (node (lf 1080987069898653896) (lf 1022435875957178438) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132506789224625) (lf 1044956070164627482) (lf 132506789224625) (lf 132506789224625)) (lf 112159112134700)) (node (node (lf 12550824099) (lf 9298194960918998990938) (lf 12550824099) (lf 12550824099)) (node (lf 12691792317210438467608) (lf 6493992581253686394892) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16980549853) (lf 990895283120865316) (lf 16980549853) (lf 16980549853)) (lf 16912523388)))) (node (node (node (node (lf 286731) (lf 918833285130780700) (lf 286731) (lf 286731)) (node (lf 9002857885867424759956) (lf 139654889193596) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224371956933029675210) (lf 990893082486964236) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980517089) (lf 999890383050096678) (lf 16980517089) (lf 16980517089))) (node (node (lf 12013723795) (lf 139646432886828) (lf 12013723795) (lf 12013723795)) (node (lf 103366442483872) (lf 1130506870898262042) (lf 103366442483872) (lf 103366442483872)) (node (lf 57731139018789) (lf 7231916391796985692180) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359035) (lf 990910678565584966) (lf 3359035) (lf 3359035))) (node (node (lf 10477894764999764770828) (lf 981883680853508148) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12249124497688531386380) (lf 1044959919931719728) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1663147) (lf 936831191234363414) (lf 1663147) (lf 1663147)) (lf 3285391)) (node (node (lf 12416524453) (lf 9371927876426256826426) (lf 12416524453) (lf 12416524453)) (node (lf 14161584277) (lf 5534689831825006821388) (lf 14161584277) (lf 14161584277)) (node (lf 2023635) (lf 990888685782564896) (lf 2023635) (lf 2023635)) (lf 1026919680013271092))) (node (node (node (lf 1351813) (lf 963872580610506780) (lf 1351813) (lf 1351813)) (node (lf 1531963) (lf 1022431474018287628) (lf 1531963) (lf 1531963)) (node (lf 69825364451415) (lf 990900779068473356) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244301) (lf 7674728336952530599984) (lf 3244301) (lf 3244301))) (node (node (lf 10256777027746147745798) (lf 15033172012) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 15369576645) (lf 1022420480244023328) (lf 15369576645) (lf 15369576645)) (node (lf 108203214782563297027211302) (lf 891794094777942036) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3342661)) (node (node (lf 10625756950164750401552) (lf 119858847760436) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8707854109071898083468) (lf 891816086956720188) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135039063399366860) (lf 6789122479731647971354) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3473789)) (node (node (lf 26941055082509) (lf 123158993305676) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 6936651388628737638412) (lf 1761367) (lf 1761367)) (node (lf 2007269) (lf 882793492458749984) (lf 2007269) (lf 2007269)) (lf 963882479369502796))) (node (node (node (lf 1384581) (lf 1080983764853276700) (lf 1384581) (lf 1384581)) (node (lf 1548349) (lf 137998641905684) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 5903651739295679725588) (lf 1827031) (lf 1827031)) (node (lf 3195163) (lf 120958627594296) (lf 3195163) (lf 3195163))) (node (node (lf 5973155865) (lf 112155286749230) (lf 5973155865) (lf 5973155865)) (node (lf 5973286983) (lf 846766896543399972) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404901) (lf 693636810148102166) (lf 132506789404901) (lf 132506789404901)) (lf 3277145)) (node (node (lf 99517145063587) (lf 1144016568389681206) (lf 99517145063587) (lf 99517145063587)) (node (lf 62128917192777) (lf 138002668585022) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510795824) (lf 846761396502233114) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 123151744991237)) (node (node (lf 62125695672337) (lf 126458199326806) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804116066455) (lf 8191048000041778364428) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007707) (lf 990910676015448096) (lf 1007707) (lf 1007707)) (lf 1144037459110920199))) (node (node (node (lf 13691363460) (lf 3624255532) (lf 13691363460) (lf 13691363460)) (node (lf 34638576148527) (lf 1022425977131155478) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709890961617) (lf 7305631310497920057364) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522861) (lf 1044956072446328892) (lf 3522861) (lf 3522861))) (node (node (lf 10404369013426366930954) (lf 1135024762163740718) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 15638077641) (lf 1022431475763118118) (lf 15638077641) (lf 15638077641)) (node (lf 811051) (lf 6936723451720333836310) (lf 811051) (lf 811051)) (lf 3514795)) (node (node (lf 1384489) (lf 15301640246) (lf 1384489) (lf 1384489)) (node (lf 6107586627) (lf 1022435876628267088) (lf 6107586627) (lf 6107586627)) (node (lf 958563) (lf 738678303980027936) (lf 958563) (lf 958563)) (lf 131950321729580)) (node (node (lf 33538930286629) (lf 139652607492186) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564384921) (lf 8191093036038052151308) (lf 14564384921) (lf 14564384921)) (node (lf 16980353213) (lf 8560226089090658467876) (lf 16980353213) (lf 16980353213)) (lf 98959536521244)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135006070465789980) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34638441930791) (lf 1022399588180606988) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224371956382669815962) (lf 7674692288364302270476) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139654890127584) (lf 7674674293757002055728) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 7748434236364146507923) (lf 1135009369000722476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13624713411) (lf 1130517866014703642) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132933) (lf 8191147083631627206676) (lf 130307766132933) (lf 130307766132933)) (node (lf 3506491) (lf 999920077514719312) (lf 3506491) (lf 3506491))) (node (node (lf 1319063) (lf 8855274923874838855732) (lf 1319063) (lf 1319063)) (node (lf 121510062301381) (lf 1022424879901212728) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194637) (lf 8191237156723686408214) (lf 7584194637) (lf 7584194637)) (lf 3457393)) (node (node (lf 15637881001) (lf 125356808634426) (lf 15637881001) (lf 15637881001)) (node (lf 16443449541) (lf 6124985642184786214924) (lf 16443449541) (lf 16443449541)) (node (lf 2056371) (lf 7231952427191074488352) (lf 2056371) (lf 2056371)) (lf 1144013270325116980))) (node (node (node (lf 581639) (lf 1135009369000722460) (lf 581639) (lf 581639)) (node (lf 94905178124558541550665770) (lf 138003474382860) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101321435) (lf 990910674673270796) (lf 15101321435) (lf 15101321435)) (node (lf 3178773) (lf 7969930285327948841008) (lf 3178773) (lf 3178773))) (node (node (lf 14429642899) (lf 15435874348) (lf 14429642899) (lf 14429642899)) (node (lf 12027664485213765386246) (lf 1022431475360464928) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 135805189808295) (lf 1044916484390240276) (lf 135805189808295) (lf 135805189808295)) (lf 3293511)) (node (node (lf 11208532131) (lf 9371954894725486215220) (lf 11208532131) (lf 11208532131)) (node (lf 16040730823) (lf 972880880249536572) (lf 16040730823) (lf 16040730823)) (node (lf 8523735143) (lf 7969714100451206758426) (lf 8523735143) (lf 8523735143)) (lf 3383707)) (node (node (lf 90673421184014633310388236) (lf 126457528238156) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 52232641372183) (lf 7969669056758351577100) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800679) (lf 120957016981536) (lf 8523800679) (lf 8523800679)) (lf 1080976069681348684))) (node (node (node (lf 1646761) (lf 15033171996) (lf 1646761) (lf 1646761)) (node (lf 33539064438813) (lf 1022435872601735188) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690018385) (lf 6936669407425293664276) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244321) (lf 8560226100085774745656) (lf 3244321) (lf 3244321))) (node (node (lf 14563877015) (lf 442414) (lf 14563877015) (lf 14563877015)) (node (lf 7047028805) (lf 1022425978070679588) (lf 7047028805) (lf 7047028805)) (node (lf 1080992019110461608) (lf 6493974572352735019030) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3391835)) (node (node (lf 1026913085091496068) (lf 1135019264605519926) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12396716473473078755344) (lf 138003608223806) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16175177961) (lf 8191201130125690634266) (lf 16175177961) (lf 16175177961)) (lf 131948911755271)) (node (node (lf 16107577512) (lf 139652339056726) (lf 16107577512) (lf 16107577512)) (node (lf 9076770979996205891734) (lf 6789122472035066576908) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056411) (lf 6936768495413189017636) (lf 2056411) (lf 2056411)) (lf 15301640197))) (node (node (node (lf 3288604689) (lf 98959670804524) (lf 3288604689) (lf 3288604689)) (node (lf 1432179320012849198) (lf 124809334931478) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 15101272273) (lf 8191075026037589147668) (lf 15101272273) (lf 15101272273)) (node (lf 3211569) (lf 972891874627551294) (lf 3211569) (lf 3211569))) (node (node (lf 120409073868947) (lf 1135026961187029038) (lf 120409073868947) (lf 120409073868947)) (node (lf 12175256454401242972170) (lf 1022439172344627238) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 1941731) (lf 7969741119849947774998) (lf 1941731) (lf 1941731)) (lf 3359079)) (node (node (lf 7046766631) (lf 16912449590) (lf 7046766631) (lf 7046766631)) (node (lf 1728707) (lf 1022439175163199568) (lf 1728707) (lf 1728707)) (node (lf 974931) (lf 6494001599448057430048) (lf 974931) (lf 974931)) (lf 8925921326)) (node (node (lf 93091568025198314593337380) (lf 131956428636256) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101272217) (lf 6936768482219049484300) (lf 15101272217) (lf 15101272217)) (node (lf 14093884496544902529118) (lf 990888686185218086) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 117653515894812)))) (node (node (node (node (lf 1597603) (lf 117653515976732) (lf 1597603) (lf 1597603)) (node (lf 93696104730988573316399126) (lf 1022408384273760268) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16980353243) (lf 8560136003903971360780) (lf 16980353243) (lf 16980353243)) (node (lf 3383707) (lf 7969840213335401267248) (lf 3383707) (lf 3383707))) (node (node (lf 10182728842672787832836) (lf 981902372551442476) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11953832472922519257092) (lf 1130525562596212762) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 130307497435301) (lf 990893083023835156) (lf 130307497435301) (lf 130307497435301)) (lf 3277119)) (node (node (lf 14966546583) (lf 8043699249423435006004) (lf 14966546583) (lf 14966546583)) (node (lf 121510062301325) (lf 1022435875017654328) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389501005) (lf 990906277297782806) (lf 8389501005) (lf 8389501005)) (lf 3252619)) (node (node (lf 3959791659) (lf 9372026955618059157562) (lf 3959791659) (lf 3959791659)) (node (lf 16443482261) (lf 666609714825691148) (lf 16443482261) (lf 16443482261)) (node (lf 9224480056518695862450) (lf 8191183119025716002848) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 131950321729590))) (node (node (node (lf 598023) (lf 13690830876) (lf 598023) (lf 598023)) (node (lf 94905178124557991190806554) (lf 1022401787740766228) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843423) (lf 5903633724897170210836) (lf 1843423) (lf 1843423)) (node (lf 3293461) (lf 990910677089189936) (lf 3293461) (lf 3293461))) (node (node (lf 2214797335) (lf 17046683692) (lf 2214797335) (lf 2214797335)) (node (lf 14430036163) (lf 124809335013408) (lf 14430036163) (lf 14430036163)) (node (lf 9076870067985174806694) (lf 7969930269934786052116) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391821)) (node (node (lf 12013854883) (lf 138550545711156) (lf 12013854883) (lf 12013854883)) (node (lf 1663175) (lf 124809335242812) (lf 1663175) (lf 1663175)) (node (lf 1974511) (lf 747682204699901978) (lf 1974511) (lf 1974511)) (lf 3506559)) (node (node (lf 34637904994343) (lf 8412697199984778100822) (lf 34637904994343) (lf 34637904994343)) (node (lf 135804653084887) (lf 5903651734897633214476) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986798647) (lf 8560172043696106668064) (lf 7986798647) (lf 7986798647)) (lf 13690830855))) (node (node (node (lf 1155085) (lf 15435874332) (lf 1155085) (lf 1155085)) (node (lf 68723570810925) (lf 1022405086409916438) (lf 68723570810925) (lf 68723570810925)) (node (lf 1585320401457315920) (lf 8191048004439824875540) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309861) (lf 936852081955291196) (lf 3309861) (lf 3309861))) (node (node (lf 14563942553) (lf 981886979388424238) (lf 14563942553) (lf 14563942553)) (node (lf 13490512069) (lf 1044959919126413348) (lf 13490512069) (lf 13490512069)) (node (lf 1080992018976014504) (lf 7231844335302459260950) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3539291)) (node (node (lf 56628540203047) (lf 1144031961552699446) (lf 56628540203047) (lf 56628540203047)) (node (lf 15101206733) (lf 124809335308356) (lf 15101206733) (lf 15101206733)) (node (lf 16175177905) (lf 990900780007997466) (lf 16175177905) (lf 16175177905)) (lf 138546786828295)) (node (node (lf 3691405347) (lf 9371954915616207143002) (lf 3691405347) (lf 3691405347)) (node (lf 53332287348809) (lf 7969714092754625363980) (lf 53332287348809) (lf 53332287348809)) (node (lf 14020088513050675347516) (lf 7674674287159932289060) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 15435874311))) (node (node (node (lf 1543675923) (lf 1008905279020367916) (lf 1543675923) (lf 1543675923)) (node (lf 12685090977) (lf 1022405086678351898) (lf 12685090977) (lf 12685090977)) (node (lf 827491) (lf 990882087907393556) (lf 827491) (lf 827491)) (node (lf 3424565) (lf 120960775290942) (lf 3424565) (lf 3424565))) (node (node (lf 33537319477275) (lf 1144039658134208558) (lf 33537319477275) (lf 33537319477275)) (node (lf 1663171) (lf 1022420481317765168) (lf 1663171) (lf 1663171)) (node (lf 1958115) (lf 7231916392896497319958) (lf 1958115) (lf 1958115)) (lf 3211625)) (node (node (lf 3825606697) (lf 8043744288718243676218) (lf 3825606697) (lf 3825606697)) (node (lf 14430134419) (lf 138003475005528) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 7969741125347505913888) (lf 679987) (lf 679987)) (lf 131950321729582)) (node (node (lf 103915996995749) (lf 131956697071716) (lf 103915996995749) (lf 103915996995749)) (node (lf 50033349713947) (lf 7674638245168773726220) (lf 50033349713947) (lf 50033349713947)) (node (lf 115457101795695841518534718) (lf 7674674288259443916838) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 360476))))))
set_option maxRecDepth 524288 in
private def p24372 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17c62e985f09f5b172c7d64299858e122c14c859e9f5f14240d3859f06ff0df41bf8020895b14dc2564fad8b9e17444c64fab8a3a05240da4cb3984632cc0838db69f530b8c174829a9f4f03ec0838bcc9f4b33240838c388bcb172c2f24fa1890214e42df8fa09f47168c0d08f9f84e63e7a7d0c15f09593e7e29d85798b9615e27cec0c71df919ce33981c29f37168c28d85df8b96177a336c7190cd93e660808a7e9d6734b4632810117a917862e585e09a5706847594bd39a562f4c0808c629e030da421784028af3177c78085789f2f10bc2fb4d31996e309c0838dba978f1a3c5ec81011a611a3e07d8107178d17962f2868e87770eec2cf46f58ba2068413782368d031bd438c86808d2b19d434a4f9582e22be27c1c04b1f0601a27c9c7190de93e4629b84aa8c4b1c7c312804a9ed73dac0254f7380963dcc0a54f8f8b46146c23f8211041e051412784930bbe3e3637987210e593e2e06a80589f1304b47becf7d07cd3e1e36586438e46190a7bdcf7b0c8d18e639286389f0b221c12a88989f0718b43114f818cae04ba4a6c07f015d19e6344867891cb09d447248d9929a23644bd46838e421a0a7bfc5a70e3b1c8438e85808d9b1c7c3664f7d8d9a3dee38f86569ef31bec34a4f7784de25ea316c7250c593dd613888d984e62362547c0eb151d26fe21589be9ee719743114f7187d2189e02586270d9d3dbe025835b1ed73dac3124f6d8d9a3dae38f86c69ed3038402c43ad83aa01621d2c3a50b0e0eb27b3c5d70a8a0c04302858f081d3d9614c829507453d8e34c86a50dbd3c3e2e882710dd93a761ba8e9c9d8717440758ec28e6b1a9434c46fb8e321bea2fcc5d104e23c3a2bcc7350d1e17342fc8579046d3d8676887269ebf0da421484009ebb16dc29b85f69e5317747944f5b85d601627acc6591eaf189c02546898e3e1a227aac19109b93d4e368868d8dca1a327a4c3eb1e913d4625a84da9e9f187c2fb4f118a6617da385c70b09e51ca62ec859d03ce07a479584168c37186c39446d780c630e230fc5cf0e6a1ce430f861b0e4e1b5c78884e50bc53c7e2e782f30a3e3c7a7a6c5dd0e621b747944f4b85620c9236ac5cf0bba1b547944f4986e60f52783c5890b3a0e9a36ac6d50bee187c2b68f069e8f1cdc36a4f298b9e101420184e91e5117f62e685fc9d97176476546ed8b7617ea2eec5cb0e6a1ce430f861b0e4e1b5c2ee461d8c3a1bb22eec405080613942b885dc9e8b14cc2dd85f69c1f057c7074df9850637e27a1c5f30c2d3d062d583a69e63148479885f69e7f0ddc1bc8020849b17641264f3d8bb218121ecc5d901ea3c921e9c3d90b1e0f4a79dc53b0b9a16ec13a85f89e730bfc0104f378b9a16dc29b85f89e6b065426d44af890212ba799c4890a860b142e384be9e633c5c2f147098316061425147078c3e1c1c279467189e6070c384872b0ce13cbe27987270e6e1c1a36ec61d0db93cb639586d69e570c0c01042fb85f6008275fcebf0dad1be637c873a9e5315dc2fb4f27891612340104f2586f6111420b46c18e321b02791c54d1e431ca439587129e3f1ce430d86d70e6a187c39385dd0ae2100278ec5331e3717342fc4f19827e05b278bcf010e6919ce33986f98e421be278ac19d039a070a753cea709e53c4e27986db0e321c2a788c5cf080215c42f04f0f83ba08da786c1a103ba08fa785c5151e13172c2ee45f78b9a17da783c7270bb93c16200830f0daa1cdc35e4f038daa3c0639b87268ceb1c6433a4eff8cea1c6439e4efd844a012c34586278e1e189a10ac02f030a04dc0ac420b8416162410a4efb8c721c9432a40ef86f61042076c0ef001a03b277cc0710251022e04580890b3d3bde0f082449deb16442ce83d087730ee41df859e9ba337446c181831b2537460bf81811b41371e77a8dd105b6371a77ac2dd05b23732779c02d01b6016276fc4b505ca3b7a778c13702ad3bbe2d9820e9dd33ba46df82d31b993bb655a82cd156d3bae09e81a89dd30b6c16b8dbc9dcf03841788ee680db00ac190806c9dcf062402c4ee5810e02a2771c17f04453b8604380db01513b7e0b4801f058d3b7617280589db712242ea85c30b3d3b66043820701513b5e177856309b901ae015806a8cbb1c9432e4ed5830a04dc0b446b18e461ac22f2c61f0e4e1792761c23d0afe101a349c2ef00b1138e27185e50e4e187c347871b046e13bc2c044e389c6139c2c082370e3a1c84349443786ea10642eb84371d853b4e07980209da31cdc3474ecf8b9a07742dd823f1d7217e275fc61b0e713a7e2eb844906ea3afa72fce9f082d397672e8c150612397a348c5cd0d221a5c30d861d0e721b742fb84e908093ad62918eb49d6311fc2d3851d1d613b360f082128943121c2504ecb848e09242c484fd0be13b2675186e69d8f0a9c0104ec58bae0dec2218ec38602103a760c5d706f6110c75fc301082d3af624382b1094d3aee2d2852104be177a75cc7391d6f1cac3484eb580c606ea759c1db046d3ac60a484949d5f0bac26e4ead8b9a1b5436b861f0c361c9c39c85dd09c217da755c5cd0bf61ce430d86d705e6148c755857b08013aae2e6853b033a17e4754c4f30e723a9e39587089d4b077411e4ea38e6e1cd2750c5ab0be13a7e1c083838706008274ec41f081d135e0d0819f10e5135626a805709ad) (q (ReplayFast.packedGroup 6 0x1fc0504327865e13ec193507183ce069c125506f813a41b6111868d0c7d41ae3638352a0d303540c4822ca0cf190c0565065892e0c64159506380e2008c019807f0c4218e482f506189fa143c195505f820e027a82ec08101f6027a82dc2f109b6129c26e852509b5193635c864c9a3700dc0198d1a8a8315043024635853e1a8c31a505989ba415e02983f8a0ab02b400981609e2b0bf478a50538b06163c1d350518d461902827c0df07f14136321870e9eb714547ad504b85a21892824c229051d411e2d685f0872f032403f83b501610e1e1c383970b3d40f623b83668127024c2cf503b80fe027a24dc49b02b136c60c2816689bf127426f4dafa07a36d46db8db1072236ba6d8c2cb05a640ec6d84633808e0114024814b0cbe18fc319903f813a0034032400f808e01140078013207d41161e280b8a08716bc2ac84a6a08312d426e503f80ca18c404f503d859e36c416c903b867236ca81cc0810202027a81bc65f0c7d40d604e901b015d40ce78d90319d7208da817c3010892105a7adcf231e1139ae0188f5a9cc739ac731845b1b4d276e2d98f3f07510d5e216842f13b50d461a8804506ad40b616c8b7aa0572d9c57984a9170940a66c790279c7e117471c470d86fe0f5237cc5b71e6e1be4386473785be1cda812c1350295271652d81f515bd26fe4e689bf1389408e25082ad0e6d3b262fe8ec908c54086131901f8a42178a80ecf170bc5406e31c8644a03314ec2ff46318c6218f2188c2f306210f967ab86cf07c93ebe7d78244a02f147c2f150158aee13a420050138e7e1cc42fe85fb09c215b47845011828a0a74253500f8b66167a806c5430b8e0b1425c500b8292169c249489b8a3e226a804c1e11f5e3bda803cf390a2140162e3859e9f9f150c7e750038b621282800c4ed08013ffe2a286049ffb14847844fbd8b4a3ef27fdc5bb14193fe6290826303693ab62d28ead1e51226e290889a9fef1be47d045bf890216fc38e4ff583c2091a7f9c4c109753fc61308fef8b4a17827f6c5810e4d3d667ac81289fd7077411c4fe9831205aa7f3c15f1c093f961808e9c9fc70dcc1d34fe1854a0e8a7efc1e1041d3f760cf81db04793f6e0cf823a9fb307842cf4fd7833e08f27eacf6b06a93f4e28d85a31e113f460d38f3e88370bf420d4fcf858a0d1a7e6c2651ded3f1e756840109ca13a47e34fcb9d46100427485f69f931b742014fc78bee1ce430d8f089f8b3c5c2ef4fc386e60e8a7e0c18b02cd3efe79684009f7b09842ef4fbb853e1a8c02542ad8a560ab42504f838a523e0a7dcc0e107f13ede0cb84dc9f6b036c054408b811602a27d9c0770cfb188c33e81d09f6302c47c8c6430c313e3e2d784a09f0716a42504f5f88420ac41b983eb0b5e0e8a7a5c35f05f214ac2108f4a9e6314ac7a5470585e61c1278ac41d1e1b0dd42074f058a3e3c22781c52b0b5e0ac42504f019e061782767c1a11d9d3b667818f089d9f096c2ef8f6104753b0e1b48ea585e6100220dc41b081d397e0ca84d89a57188c33e81d2929b065426e4737852a0b1a395c0231f051c962e58f8e8e47173c78247218b963cc2271c5cb09c51c7e1798ec28e37175c72f471984e23b3a256c48109591a3e084868e8e2f1744695470f80662532386c4811f211c2e2e68f008e0b173c7af47038a6a3c52380c26f1e191bb62e686ec8def036c76c423b8ba208ea248c47f09210276012809c89571204255414d804e05320a5c02702950a7e014829e854300a4150406580460192033c02300cd01a60118068816300cc05840af806602ba059c033016502b601980ac814300940504163806a058a0b2c03502c9058601a81608147009405142a380520a8a04fc025013d1bce2e88ea4857300dc15c42b7806e0ada15dc037057517ee2e685fa8cd71cac33546bf8e561afa2c0c7370b011bbe39b86f68ccb1c3c33246318e1e18c2372c70f0e0519ee387867a8d6b1c3c35a40178e3e005a355c71f0e011a9638f86aa8cc71c7c33146478e3e191a31dc71f0c7519be352866e8d871bbc36146518dde1942370c7190e151b4e38c87168cff1c8433f46af8e421bca351c6a30d5d1b2635186d28d771a8c36446b98d461ae2354c6e50e091a8637286a08cfb1b9433e46678dca199a32fc6e50cbd1a6e39286a88c9f1c9432746618e461b82315c7230d3518a639186608b031c6c2c044f38e1a13ca17bc6bb05ed012e315804a8c4718a402546218c46012a30cc6210095005e30c80168d331a6435287410bfd08de2e88236847f174411f42398ba208e211ec5d10479178e2e585e28bff17342ff44058b9e1012200c5cf0801100e2e78402880f173c203449388fe124a24ac47f09293ea62458fa89ecf111c7b34ea18ba63a82384c4870e113c962eb8f2481df175c0774ef78bb23bda778c1851de13b860168ee09dbf062c76f4ee5805a3b9276bc1971dad18162ea860482af00bc0ab44138bae104a208c5d70821105e2eb8416881f175c20744158bae105274ec5d71d39050e24681428537122c14d40a9805a02a225fc489097d01be015806e8947121c25144a5890e129225ec489097912ee24484ba8973122425c4155805e05520acc02f02b1056e017815a856700c415942458bb20912123c5d9048d09262ec8248849717641254ebb8b963aea253c487094d) (ReplayFast.packedGroup 6 0x17e28dfc19f04e208da754c4811d523cda8cec1e5233946f639a87330bc146ee0758404a3733d8c11e51b79d7e17fa8dac4e109ce40ca8d9c4510a813da60c98f68a36306340aa51af8b060624259905aa35b0f1c05c51ab85b201ec30c504385de3edc8219162a2f71b9436743a185d645ea1c7c38f0742167a866d0cd07c546a61d882b6a00705548018156a34f113c1e951a5893a05628d1c0cf0c491a9606783e88c6700a4352862500160a7a007c00f0c6546860f980a28cb7197c32d4693832a1a4a8cfc1950ace075a8cec1e3004136c609b8db0a33714fc17c85270a211c6e38d80f781ee00827f6c0d300b13f662ec8fd89e433c842a74fbd9f7a07647f65199874a0e8c2d98ee4838f14d40e35197890214c438349898a5226222d6cef70b5a465627e85f0a3270a14107519184b220ca8c7c28d0ad546360358326a317105408a840ea26b01fc89a503b817a40ea1f3c6cf07cd462629284a2812b160c1d44093812a024a75ec4d502c314ac75e4135826a05828c3c02905a63d5a8c2c2e300b1460e05f9166a3031ae4025504d87c641343654e1d813a419c31b49db806e44a200cc0190036276a70ace150432387235ac6490d6a0ada8bfc0b122fb193415c517b893a136a8bcc0e10459454e15c9153054145de25a8168a2eb0c8c03750fda1fa04a2893c09d0c72449a8b9c0750612019a8b8c05b00cd11362e2844d1ffd45be0cb8058a2831a343255135817a450489a516d811a02e276ec1911db945ae04280b8a2d30dd4208447985da11e41fc504b806e412a0f5c13b03d5459e0198f58852f0a5c1595165806e0a4c7dd41fb83f605628b1c19709b545862a184baa0bb031482e515f812a0dd407c515d840a3b828adc025025e195432b86390c4a001c04f4f5387d23d4c1135159893a0aca85fc185217d44a60129128863b0c742ae903ca2af0dcc1ed433d86660cf4288503d85da40f28aac2cb05260adc14f91538d361aca8a8c449081d0cfe19f83430a21453e1da80aea29b02040f9809ca083014c02a9040a26705d489944df85d6137a7becf7d0255452e01a91498c46451e3468222a28b199c0b2514382f608641115141a036027a001c6b51eae000c15b50c580ee43125c8c12b1df6027a347c68f172203fc5ce4a8d951a042c07f8a18a27f0ed453e513d945e11745185121962603fc890513b970a11645c64b139532117454a4a4d949a2b3458981f5149144e62a48ab6a26f02f489ac07f015944ce10b8222a237130c4db5117a22e2d8c1698b7a9f2b446c7ca8adea263004c0a5512f83ea4092896c56509a944ae06680c514ad44a67ab863d013d449e32a8128951b2a3407e8a26a24b108c15950ff890e122487f5123843629b2526d123149a07bc521512383e207cc56851219666117459c511f8912121c30884d4a23b0c7c037511b82fa05dc56451198052009c56a511785b60b5c5ad4f73826a3dca88ac07100f228ba81fc6250c4218bc31c903ea21f443c51381071499443e084910ea22713fc2838346a1af081c86b511196f611745c2510f82162852886d10d161e05cc57c510d830205dc57043bd85c60ef2885cb8115762b0c22b8ab697032e045b7845916ed2e0622e845b1701442652b845d14a9441e55980fb152544165b991038a922c22880c0bf018a29d48658a568ca3194434b4f87815e3e1c1f150ff927624e4261893ca197034486550fda0ce194a86bc487091a435a87dc48f156543e605f80aea1ef00dc0198a6ea1eb01dc69543d78b1a16641eb833507a943ce17884daa1e32dcc22e8b7ca1df121c246819102b143b6214836908050ef6244848b077a0b1a3a2c74500b143ae18b90e985ce0aca873c21b14bd434601690d0a1cb121c24490e390ba218c261885ea1c3012c35182a2a1bf28d40838a58a1bb2afc51a810701fa296485a8a9aa18b189486250db8c52186286cc0f31e4d435e0c78158a1ab03140bb9062a1a72aac55181f314812dae5b58b81076a29e2868c0871e4d08e636f8735047126262d485f0930310bc215898092ff25fc21689889ea30b947a846278c4e0f8a867c6230d1a3b8a866c6b50d9d04fe09f81eaa08b035c82250cb810a02a21bcc37901713d460c58f50a193123c3ed50c787920f3c2cf50c58cae04b2861c18902d1430604280d1017142fe09b8154a17b056410a8191097542ee0f381a7048942e606c80a8897312fc7e084b8a16f129c0c884a0a16b03747724de9983a37a40d78e22a16715a414750b181ea1ca4857509d86ea4272857c0f5049a42b628781a70e3542ae2dd8f1aa153171c80450a78912171c80750a587520c8c1d3500f86e6403a851c5b906d23f1a850cfc50bed427e2a284531e79427618080f5082d426e16285c707a13e5e2dc8f969f0318947c05099869213042a543d987b203d4287824ca12f03d41235095883e3a82792c37b21251d0639a87411e350bf617e8f249d7b16bc75e40ef886a03ba849c0f5205d106e21a841aa12318bc032508f88463a82846cf1b09d608da845c2eb0565422636e87310bc5421e2998517069a152a842c19f046d420e2c8820ca10314542f1507f886a0f4283ec5150bc6098c439507b9d463c6a83cc657025141de12d85e2a0eb169412a85dea013176480440918172023e048808f0b3d41ce8338618865f))) (q (ReplayFast.packedGroup 6 0x497e09c81a88923146c92f8490a533047491b5067a0ce1a1477152979d463cea94ac53f068d4a4e0dd807303694a46947846300ee01c40dc528f80f601d40dc4fcb9e8e3f2a946c2f31f7d41fe15f834686e3161c2c1907e86df0dbc1b88016a51703ac2158f28a513017c805522d84b248b2943cf3b12d14a1646b827111c53fce4048f3b104d087e10f82b51fe5179612d82710bc94a0e13a8962a50309c44b1527f84e225a293ecf3b12b949ee2dd8962a4f314cc2fe41c7839a071a339c1cd0ce5449e0629126a4ef0b0425c52758b7648b284bc265212d49ce1808416a4e30afc1ed51b784ca091a385c42f236e1c2a937c4c3140149b62a28346a47b0b8c1634ed98a3e15dc2b68ed91d49404e78f90130bf61b742bb923c8dd31ba43738f2d1d4648f42bb85faa2df0bbc8b747238a46018c391526b885a16e4788526986ea106420752678b723f1a251c5af0945499600d80f89ee705c47b950558c8e198c82a52638b3e024c20580f89ed30ba40188f68a2d310648b4847d01b23b92930c2f906c20c92249c49324bf3e347e9515186ea454292ecefb0145496e03f9128a43b0bcc37052098b364872856c1072159428e21590a28a7b149429e50058bae4012257c5b7095d402e293920883f71474805413b827607ea839c03520e53ef62d28fbca297009c8a54feb899e3c0a2f2c5e51fd53e961298257110d1b667d28dd289df1b6436f871d0e6a13bc11e525986c20d1a92bc2511181495609e816ca08f14b482351fd8a5247f2823c26b208d494e7b086f4a4a314c42a548cd84de2332927c29d09823e0a37ac1dd0de947d621d91f4a06b01fc81a52378b8e48da74ece9d09f63a82926c2950565492e1a685170a9d490e1ba9242a49314cc2a5520d88aa185a29ec53d2419491e1b28058a00f14fc8034f8781863e1a91fc5b307460e9c155923ea48b140c1964eb5a0223ad2921c0e5205d490617483aaa47f029c02c4881853a0eaa409c8131102094c3fe481384a2095c409523d88563a9291dc375083e454291cc57b080d476607591d8a46f0b141ed52358a7e149c1b082830ad548be0cf9234a45b077413891b50bbe48b491752358a661d022c0c53d0979077e24281df0b0148ce2e383d4a46309748f2c19d039a4792917d1b51f8948b639384eb1da217e2802c489200948ae2f28236a4530b0c25f522783263bca912c22902ad488e15f829aa00b0dec8025001833e1d0234cc72d0e4e1c747a39000847f1a6411f472984be3f121ecc0f5088a1ca41ec5221889642c275fc70b1d7e3e5a8f4c257033e14648f446818292402c34081f8a06709cc29d81a12065128629284a0895f14dc2574f9f84b2067c2908f9ea43f076c0d0823ca19f05fc86751bd84aa46f290ec585090e3bc410641ff83fe167a90dc02f005a084a90cc4471ffd485e16285c70a8612e290ac5371d51484e12685910c0919c6240853902be19c2908c53f06c215aa83dd07b0e4d46f68de8716a41f149c018802b2411477e22580f523bd420e1b09082a41b133c2b54f3d8b8a114479e520b8a4e0d848f5520986c2481e17c83289c3b01fc05e8e1ca40b114c7ff4bbf821a2efa901c529094d48062298540a3ff114430251fd806200bc25351fb8d820c2a8fcc063184547de283859ea3eb0d7c23e51e9a3d208f2208c1e3082147ce1a58f80a3e304045f046658cca196232dc65b029947be179830e8e07057c38151d1a3a215322dec4810b7947b67a384068b7b16f438e4ff381560f6a0aec6750da6070c2a6815d1fe547ae17c832aa3d315f437051e789f615aa8f2c0630a4606e28f1cc8d1a8a04045fc51e19952306c0838da8a15b04346d44ec7a15a1ca412545b18b623b1a8efc24d0a0a143c302858f082d47766a68d9d01fa303a8edc10902162ea28ecc2f3080d46568ca824aa3af14d42a64ec78a56128476384a29a87350c6c251d59a5a04145ea4d4397ee03f46a142c3858600828e9c503082d3c4e7898406a3a31bbc38851cf85ca473685b84dd0941472e28c81b885f70c9c195803105f53abe2518eaf094d3b1e0a88ec6a393129c85b8154a1070be4293871f80d60caa279c2f309e61b8439a86db0e3d3efe7cb8369085e3efc39c4f2b8b06420a249c51b0b46124a208c59d03ca3cac20b4383870610428e3c3810606103a339c15f0ce645928e2c19d1f55106e1bd841a97d3018c12e8be88cdf097c0ce81cd1d763eac33787329f8b3f1478d516589863e82842c1db04a242128adc0c522b53d4e0678f529f5f17647d74ea98b9a3aa28a3c17b228d2e460628b90a2870b2c8b24003806e000a837c0c720dd1c8e17987228e8316ec3a04981817e450a4bfc98112fd418e05f9062a0b7065c82d505985e24162811c52b204546fe0ee91bea15714cc85551a9859e46a2352c2dd0d49468606391a0a29b031c8a6514f8186453a897c171225d44060669100a0bf031482f51b38b8646ca8d6c0d723590e860c883a0a34b06448d2506585de41922d6c2690b59126e0c8849a88f3037c23c4019814a00620fdc18f03f5137e0c884dea387065c8bc515985d645628bbc18b22ed45461809150a04b05c481251c1831a055a44dc515113512b62db84ac8e1f02f438747018ba21c0237bc02d0ded15062e18540a11f14b48474ef1805e3bc23a0c2710e82) (q (ReplayFast.packedGroup 6 0xe942d780ee852f0fac2eb90cb22d2138c1e940ef87d603bc20d837b052e015416f8ee506e20e9a10fc5b702be3cec13a873d0e761bec341821f095d17d622b8db28b7f03d48ef85910b3a474a271c33706621442223c44f02490f6610d8164849307848db41f9849226740fc89e90fc2111c858424990c60f640fc89e91d82138c07287391d6e16fc12485f5141916fe33f88b889c707e44f483d9088a0dec1248a0d1d824a6450285f51e6d0f661ec844783f211244f443d9849228342df89d1085a0f64505886304b617d44ff43d983f23f944f44249849203940fc89e907b20c0420b858f24310f660fc844713d1092643181f913d225cc91d8a0b1172096c29084e283f307e43048a0b04921b743988863137222ba124c1f90b7e0f64214824887b307e42fc899d10c60f6407286731172114c1318541120a25cc502816d02be382413289fb127a1cb42d28d4487b30f640fc45f983f216fc43180eb089a43b44e841f990c616fc50681f9133a378c9458a0b10c607e44ce80eb0b7e283421585f90806215c2bb86909bc707e44ce85bf141a10ac36e873f1e1e25ca42bc24f04d622e47ee893c8cff095c7ed41f99bc6282c33f8a0d0b7e10ac42b87390c3627ec482897311723fec75581f89bc719fc50685bf0856218c4ff89b984c622e233fca0d120a09d44b945f9880a0bcc0fcd08f137107de39c8eb70e7619fc39e866d1f2614740cf81db04a2169c0a481fb0bf206d40fb929303f2125416b81811f3935162e784530a82281422689d112e62b4e0ec83690b7927fe50688571e2e22ba4fdc24f04ce0994505893d117214842d285de838714e40e145bf827e16fc43149f784b2067c13989f58a7615ca4d7c537033e148c75445bf93ea16fc45c45f584e225ca2dfc43713d226bc4ce80eb0c26282c29085bf137224141398ecf0b463d2c4ff45bf8b7e1b7412b80eb05e627dc8ec84050bea48aa4fbc19f04ae173c8ec85230af613ca4d7c9f5135e24144b982750a7616ec21b89e913ee168c2d289ff127a07843f082651f9a46dc85d850f1fa20394078870b0042274415f82a9053527de48289731e761ce430d8ffd117127d63068a0c935f184c50548af915e178a4c8c107182922be29088b890af1bb44b943d988060da4124c44d13a104fe12489f707b204fa124c8af13ea27ec2998857049226440cf8257135d27d61ec89f492d30b8416343d9849226444b481dd115e14840cf885704b6178c3938ed107b208da4fcc5d723ee105a09fc61113f1023e24485c7058a150c91b859f097e023c09f49f58c1227e24f8c47f0a363cbc7cd45798e4e178a271c19f0af21bca189c57b0ade15d42be84e2861b0c4c272830c93bb122424384da935f1d044b44933a52e1c9a2bcc7350e66178a2b9c579126615cc81849339e3615b42bc48f984e242aa34ac5150bbd19c62dd908c8b7f0964290819f0d2e1cc407585df0ae608f21ecc249132225a413788f8838709bc37a815f0d2a070a124c5bf0ce23fd412489330b7e19c447c896913ea057c838816d07b222bc4d78e04938f16cc6d88167031208323e6c19102ad09263e689f10b7e19c483883d9115e091c124859103c2141485e89330292378c4d7c25d10ad1f362df86710f9a091c0f084b9a0e2091c12485890b2207a427e8505239212e414a80208ce7079c0d3824c8ce30994499826713f222bc75d87271d461cbc3368857049e16fc1ec88f905060a1433889f70c164a1c4fd4671833a07348e58d4501fa361a2dfc5bf01ea27722dfc5bf13f622bc2ec860913f2148433889af10ae19cc120826512662b4c84f85830b1e173c2cf8edb0b6a17144fa89c712d212041b48fbc8ce718244fc88af10ae098c1ec87cd217619cc6fa81e11f9a25a447c8fd11db627d40b68fe69beb19cc85d8df50a560ac48e446738b6616bc6fa46718b7e27ec30483fb060a0f64457885700de10948fc45bf8b9e0f6445785bf084e10bc4e388571e5219cc4d7806f0a46018c179837312d2099c30889f7182a097449992991f9a27d447c819b039a19c2339c2f90f9a03c41ec88af04ce184485d89f700420dfc29982bf25320a6c4fa8969054e23e44f8819d0ce53ca62df842f138e109c7944ff9a106185a794c9f907b20dcc94c89f50a6e16dc83d8857204222ba6fac9f121760f64457893302b6097c0a48de295a724cc1ec88af091a121c0ad89f102922b4a2dfc3d90b7e1ce479680e51e5210144fc82f3135e170e133908e8b7f1bb44b443d987b224cc47c85bf13ee22bc0e68fcd034e066c13281e10b664a844fc852110ae25a4131827513f6427c2e189f502da057c2f18df50e5e0a24336820d028a3fe22dfc8f912d209d494e43d987b2164494f909f13f50f6695089f90b4a22bc12f85210f9a16fc4ee9221215e0f644fd88f9084e271c29d85b9214116fe2df8968a3670da421792668b7f16fc9518369089a271a2dfc1d9254227e44578ebb0e5a16942e585bf13ea4a942dd85c113f646cc4e352a58b9622bc75d872d0b4a07642df89f50d32109c2a092a393f609d447c52a18c1227ec94fc8f904ea25a294ec60b13f548ae2bf857109d613849154e779cee177a94dc5b3005e00b410850a98b66078490d90a89cef3d8411e463b88b639da01ec63b002e00f404e525985f249628e9d1d30c09) (ReplayFast.packedGroup 6 0x12242c28ed504211f3e16482d9059a1f3c5ae467d8cfa2a4c040827d162e031c47381ed013a18fc34680990b36161410884891daa2bac8998b4a91cf09f433e8a9301022c5c0638ae9013a18fc34688e7044d2ba613e8b17090e1234573c1f302b62b52541c285165929160d987ee8cfb19f40898ab28f130a34580467d8cfa01c43c4467d84fa2c5c063867d0251239e243848902de060c0bf8b631602159c17784d88cfb09f458b829915aa218c0f6867c90c7121c246815a8cfb09f458b86550c72031c05142998caa18e48d0427d89120a6413e8b0105162acc062867d11ce195c4318ed716c5239e03b812890c709f4580818105162acc03b80c5072e0094323862511ce218a33ec299020e28ac88e8b5e872f00d47ed8aea853300945ad83971fb62bac508827d16020a2c55980c5169605cc01a81bf150619f213ec06b1fb62bac14c865d15ce2b545158a4504fa2cb2573c19315c3121c2468156948b06cc8974a1196b611ae03a8788872f0b2457042999fb619140128aeb006a291453680bd1422218c3108299072e2d6a14ccaeb148a29b4322886305321acc17682e105de2d745ac8b63076a12a415d439780f601e4580828715650a665758a4514da19142c6859b0b2612242c2846b16ba0f5c14c8b5915ce0e5a235caeb148a29b432280e115d20ebc4cc8b6108d60fe2574c07f017a02c4573c21d1695218e536848909160b24570886316c60b445ac82c7075e1c3a431c19710c52b86243848915c129165228b4a95c3458c88b4a4595d629140df828916012916575867705122c040b98a4516b601ec0e88a83890e12242a3854909aa2d8a522caeb05122c040b98035004a122476b8b6311ce2a0c310807714892a0e0628a4585162aca508c17302ee2c043cb8b6293330ebc244848b07660edc5ae923d16b1240e01a81770c4123fe1468ab291cf0b247ee82d10f9f28345ac4797890e1224896478980d628aa3c3c1ed02b51c965928adf03de2d22262c4c303f10ff607d8f58837b12340de848702b625e4574848902da41bc56483fd045e09bc85788cc87fb1224246816d037a121c0ad897915d241ec284859b15c62b2410c8a6107fa09348658f99148a07cc3cb43fd919a0ff40a4889887fb266413788fe837b1224246816d20f6378c4bc8ae90a12121c7e687cf15de086410b8a6113722b840de89030f0e23fc3c4890b07fa1224246816d0a122ba47e6897915de085c10c8a610f9e26e40de88e715cd0ff60bf859b0b0a08241428a450e4a2a9406384c509863eca0decae11422378c4bc8ae920f616342cc859b090e161413781bd038226944cc811d0246045c54189f915ee0a3c4c7824f07f92bbe244850915d23f344bc848d02da41ec83847cf891212340b6907b0f9e2b8c2cd929b0b0a08445748979043a29944e8c0851e4d1f3e83d8ae912f2274426090bd004e16142cd820d04221224246816d042e05ec3e78af3072a2bd23e7c489090e13544bc8ae9042e033c89682850c2a158c5708aa515de117416c87cf2189274683d850915d23f34244848d02da25e486190eb21ce2742875d07b15d225e4244848d02da41c657190711211439e2c2907b0b3608341088489091a05b494d897915d213fc27b8219042e298456480d1050606642b590e7143e491c03750e795c206bc45f4de392f22ba483d84870912378c308826b09aa274490490c3964a085c57c50bd959a2b7c10b90a51591378e246848702b625e4574907b0912184426a89d1164a085c57c90b11bc617bc5c550b1891212340c38168a107420c55550af91fe052443a50a58912123484bc18b02d14236846826104a62692846c86b04aa20e2787cf0f134a495c4a148e79016239c12b887491cf41ec2cd929b0a12239c7cc824aa107439c55243fd87fa27c2574c489091a05b4574507b9fb625e483d890904de2ba68378ae8a0f7166c1408509048a268a838c26f20e141be244906ea0e3266c0af88e6a0df28244bc815f121140c67f38b649fcb3f9455a49d193a207e2816d02d05ba0b6c5b7502da05a2e12804c2d1059e2e127fdc487091643aa7f3cb7b09522bba7f2caa509522b1a7eec2d705ba2d727edc489091a430a7cec9ff158d3e660788f26919b233448e4f8584b622627a0cf41134a098c41c4f4184b2095c4354eab85e23cba51fceab020e03f451f4f2f832a2772794caa7035a2aba787cf8504be096448e4edb890e12240cb8eda9dbb42941594b33944e2cb41848b329db70bac26d4ed394362a9c0d78aa295032a0454281af14313aae7cc8a409d530bc44ee4de39bc62c3a704cb0915b606bc51a4df582f605fc5654de38b0a166c1068b2515be2d240f781ad110d351618d82b2941b122424583c5058d281621082b293ff43ec55149fb83e641ba4f4d1031715274624489d093c710a44f149d193a2130c50449d1890e280a4dcc487091a47024ced105171525ce5639139154d24f656d848f16bd2416006905e91732b5c5b6848f16b122be0468f2683e307c40f98de690c70bbc4ee48578b66486c80447e1887a0f4a348c2ed00b11a0e6ba8d8f035e2f8233fc25f04c61d122fcc3731e81138e17182ed068d12be29f830108920d1a1c1d1c71da60e0a20dc2610d290dc60178edc852f078484b40efa4d2141c28784fb07d610641bd8297074e)))) (q (q (ReplayFast.packedGroup 6 0x1fdc87880cd0cfa0f8c36786cd0cae29fc5418a3516d2008c07e810b006e2a6c59f8f5722ba060c5904a8380f204ba53fc09d090e122c27b850706560acc1758b8a8cfb030c5b9809d090e122c27b806b0a0e0cac15982df05d60b2402b80550fee2e2c33e81831642122424690d702d23e52536ca1d21ae288a33ec3af14fe43c4243848d14da008c33e90d702b2288c0f68f5294ff45ac87b4a6d819a01e48788f7094a301e45b94681953603ec52c45a78b4e1a0251fc2d906a63db41f148ff80ee01c451047fd8ffa188431680671469218e8048b6705ba2db23fec0cd017e29d23c4c037006a2bb23c3c0cd0e3f032c58f467d804e008c50e463f804a009c521420f970a44fc5b640c3813a030c1078031091a122c31f839914a118fe142858d0a0e1664244918b022e044c08d83d50e6e19f42cd8509048a211c4e0898501d62a6a107c0c30c7e027438f8285041d1c7e7fd8788841f0a2c146839d0b3616141078863149a43fc52d8b49161e2b7c03581ad147604343f7463f813a030c018862314da0bac243848b0566141c27b839d0e3d188e24384890f0d030e04e87fd05d63cbc76d8623013a23fc3fe82eb13ba2aac553817f156e01ec52080c7004a122c1758031091a062c0c88aa51546434c01a80c31576008403e80a10c7a18fc7ab91471dda086c5068a5e818700d4553807b148200941ee82d901862a0c7b947fd8c461ff447fc39d157d1ff65638ab705b6290447f8a1b00ea1ff451f80c701922aac7b48aba947f2b9c55190b1154a00d4563817d004e00c43108639147e40e453f4a3fa1622a94246848b115e008452f807d20e625ce10e8ab08ffb2adc47f8a1b00ea290456382db15ce2a8c0be8027006213fc27b8aa712e615ac76987710ffa22bc52f80bd1a551ff650d8a3f0ff923fe47f806e95cf188c4dc8ad589fe13dc4b9856b03f12ace0cb8ef2952708248774a83890e12343e68ed2940b121c24582eb140929b6246848b14a300842cc859b022e044c04b4a2b85be2812508c2710379266605e903492d3147412c8fa291ff0c8c55f48e7817a496a2b3c4870912159a461c2cf2345159e2b38e5e8fef1664243848b0b0a0acc17483a68f1313fc27b918e8e8f121c24582e71a8912462d184908cfb2dac33e83b1076629ba33ecb67076e29d2235c08d08d5188e7fd8abe863f113c39b40c38b32121c245858505d63b72058c2e3141902765af809d0e8e0274058847316b502c604e845508d202c45b0409d8186112404e427d8ad20d9a113c0dd05da0fe204ec0c3013a046c559409d96be19f4113809d14a2121c24487f7084a0c7c515860b09aa2d8c87280fd04f9089e3118b5d044e2d6c2438489027e07e426a845d16c62acc2a487888fef182433ec67d044f184409f809d14a22d7c1ca842516ba0d845ad82d908ba1fdc559856505162c0458b80cf044d1fde27f84f70692117447f856a8cfb121c24484d516c6439433e86168c470274528839516bd089e5ad80c302fe01ec3118227006e0d045ac4623813a2944016911921de02947934227813a29443118efd0d1a089c85281ed15d6432c89147878ac6135233ecb5f0f0e2acc3e78a2b0186045454981050cf91e1e04e8a5121a21e1c54947cf884601ba3c3c0ff0cfb17bc59645f18b0a0a142f840c396be027452890d1018518de10c90ce8187030c31b911d145518de04e8a51072a2a4c09f80c316c216342cc8b5d08b218dc559811707aa0a141468b2d160204140d887f68c6f0ebc1d88b59072f122424589688187030c5ad8b61013a294422b83968187027452886371566030c13ed0d11525030e04e8a5116c20e545ae80c304fa1b2c321867d022e29b233ec083133202ba061c0c314da0274528814b810a052a31bc09d14a218dc06683968c6f2d6c03c809d14a204b432b86cd04fa0e5e1ca8b5c84fb2d6c5b0809d14a20b641f1899904fa0214536427d813a29440a5c02d1e4d02c603c809d14a2121c1ca8b5d019a0b6409686570d121b340a581ed01622c5c1cb90d715aa446431283e302e205f41d88aeb16c63d445ac414b813a29448658a6d13320f8a058c0cd09121234113816f02ea05a4575409d84fa2c5c063814b013a19f45808787145600ac31b87cf1566441c03b8b5f223a2d6c0588b6108b62d2c09686571e4e1a240468223043229b2058c14b013a1f3c883878714562acc5af911d0cfa2c0403b827d162e18dc063811f14da01fc05880a08f9f1224246816d0cfa2c0413e8b17169618dc04c859b0b0a2bac0df82172326230a3c3c14b013a041c559810d15051d1e23a8ab28cfb052c04e806b1456041c47f414b84fa2c5c0bf817b160226e456a409d8cfa09f458b80c7029629b403f8637013a2844058463784fa2c5c243848d03da2b9a058c07f00662d6c13e8b17018e0094244848b0c6e18f43218f570592445c1668b59058e0ebc058821b214a2baa235c48d091600ac010414b8e8e18f413e8b17018e121c246814b15aa00bc4578a9301021e1c04e414b8e8e18f44738b010cfa2d6c23587cf04fa2c5c063802503e6453404e8a93000e004c45786210056197451581af0295239e13e8b1713722b548a6811d15251d1e33e8a11004a19f45ad87cf04fa2c5c0638f57006a2bac13e8b17090e239c10a8ad503e61d1a473c0990b36) (q (ReplayFast.packedGroup 6 0x121c79a809d00063b6c1a980c3013a016c7fd84870916000c17582b306464454182839d224a281426084890c422dbc52b8a31163e2bcc5838025020e05fc01a849117020034166831f16cd124642a849110b1188604e805b00060bac061848709160acc191839d224a00c4284859b0b0a188488789dd032208441368f990499188604e805b1ff6000c50284c10186121c310849110aa18fc33e46218916121c04e805b00060bac8928a051ff6030c42c86210cfb1174582463f8186027402d8ffb090e122c00182eb05660c8c88a8305140a1d5442a87531702117458d8a2f02fe00341ef844f10891886061809d00b63fec243848b00060bac1598323222a0c148928a050ebe1d7442c8b8108ba2c6c517817f001a0f7c227884886a74294001420f890e12340ab8aca8007000c0b7820f090e12340ab8fdb1f29000e04e805b073a000c04e805b10c6000c061809d00b63fec8958a5716de01e41a98025170a2d9c82586570c421f7a1a9c6210186027402d8ffb00062dbc03c820f044240b4243848b05be0acc1ce8421060a0c8c8958a5706a628c436781070d8e1d4431246218006027402d8ffb205a030c2448b810c7e28c4310873707960e7453a906322111886107863f000628c404e805b1ff640b41f4867c801b027402d8ffb01860e7489591090c42041c3168067001a44a233ec0c3013a016c7fd8b8116de01e41ce912b2212418c3ad8a75023e2c4a31fc09d22ea016a001c09d00b63fec06186c90186000c22e820f013a016c7fd902d0c7e0fa406687fb004a1884025862d0c721ae44e887870cfa2d94083905f20c6028c00a8a7103da0ae4834903093a3027402d8ffb018611741828323145e041c482c90500cd1fee0618003013a016c7fd839d2211000e107809d00b63fec816863f0186000c18287fb13a20fa406682210d9e3dc24e8c003060a01ba3fdc09d1ff6030c03791148007016c04e8ffb205a18fc00147df820e04ba3edc0fd22e11b3e0128027004629b450a43e99fb61e22001c0c3019a02747fd80030d9e1e1c1a986c70d9a0fa23c3c0c3019a02747fd8b65006e0ec41da8b7714e2047c54a875b073a29523adc0fb13b51b3e04e8ffb01861b268ba9114800703341f186cb0d62000c03c807716ca2c1415d90b11fcd000e1f186cf147e000c5b2463f813a016c7fd80c3090e122424582df0e6e0acc1d7839d060a0c8c21086c9222a18fa364c05b013a121c24582df05660c8c1ce8ffb01862e0422e910913a228ba31fc0cd07c628fc3648a2f14aa008c08387510095083e04e805b1ff640b4061848709161e1c3fd875b0c7e2e145bd8a3b222201e41ce832314b60acc01282df16da00dc3138621041e18e4235905d154118fe04e805b0ff61d6c06187871ff640b4243848b073a18fc58f8b1b1446292422e80790646009415982df163200dc3138621076a18e4532905d08d62a1a31fc09d00b63fec1ce863f0ff61d6c0618787205a1f7c3ed8a2b10c51f7e02d809d10c6016c04e8ffb01861f7c515c45d22ea28ba4edc08122511f7e02d809d1ff6030c4ed813f00f2108433ec06f145d18fe27f848709ee122431f89b90ad619f23edc487091204fc3ed87df0c2a13124edc05b013a012c36486a510c745d451847fb890e12340b787fb030605f40ab8acc8ff705bc244848d164a05d40b48af88eb71fec0618787013a016c7fd902d0eb6218c1ce8a5690c7030c0388023013a121c245813f14560e747b8803714a51d6e3fd80c300e2008c3c3809d00b63fec81681070eb63e023fdc0c30f0e027402d8ffb205a12245c091110ff644244318b1f0306276c5b387370796418c53a49db8306030c08380710046121c24680370c4218e405191a103da056c56c48638186027402d8ffb22221fec8848107170201c40118787205a00c422e8b1b0306218c4e88b65006e188431c903b115e29c24e8c0c3013a122439b83cb20c629c2431c0c3020e027402d8ffb170201c4589886306822d92431c08113b51fee04e839d00b7016c2cc8585074e030c3fd80fd15051fee0358a348cfb1f7426287d680b719f4311805a8e570b3c313405b80b61224246816c80b729fc0358a35221a030c03588ff0ff60334243848b013a19f417382b3060a16642c283a700621224246802313a20f5c39b88630f121884395862d00ce016c79380a5010e056c5404a7fa162027433e82e7090e122c159806b006229fc51a90b101861fec06684870916027433e82e705660c142cc8585074e1224011807113a20f5c39b88630f121884316806700b62a0e8688a9a93a3027401889d094ff1664243848d02de3e5491f81588ffb06040bc817f15be435c59247fb8cfa027417387fb0b3216141d3848709160acc182806b1462030c0388a7f0c5a19543fe80bb0f0e240e0cb8e6a8ffb3be406147fb8b32161404e867d05ce0e9c243848b05660c140358a31018601c453f862d0672008c5c287fd10c640ac57987fb120529fe033805b21a22a623fdca31091244043c3820521ae2ce456c81b30ff51ff633e806b14620ce44318b8516ce00dc06180710046121c245809d05ce0acc18285990b0a0e9c01890d121622a64583805b0302019c3fe862f219648fc0b781890f0e412a33ecb7d01862dcc03c809d090e122c27b806b0a0e0cac15982df0592) (ReplayFast.packedGroup 6 0xf5e2c785c507f20ea21a8c59d07550d0e2c1858f07550cae2ce83a8863f05f416b9062847308e420142eb98ea47c469c42b7973a31a407e8c56850f032c64e42158f5e10bc3d841c99eae1a7a01ec02d00620fac1d240398b5247f2005c0351a3633ec005806b177600e4293852b1de20adc6768d29042a340c0d787710eda0a1c2478d210632345a01cc00b1a3600e4292803d0392348401a8cfb001600e42928ef119da01ac5dd83090ed21ed40d7848f1a06156c69441c9806a33ec00580390a4a3bc4676806b1776346c17085610ab249346818d291a2e06bc247876c8073346c01c81c91a520a1c17541c9839201ac5dd800b006a33ec0c584970932345c67683090ed206bc0eb8d0285d701ac5dd87710f72018c3ab41c980d62eec01a8cfb1a363bc415b8ced1a520a1c3ea87b9091e07249268d16856f062c17284b509b1072617082df1a420c2468b403d9a2e00ee16f924c80730ce4690400b806a33ec68d8a7b14f20cfc09e81c902cd002601c800b0012001c002803b03ea043401e9090850f0a1c2a48d028393346c01a8cfb056e12d46948a7b058a12dc53c833f03360d0c19c8d21030e340c2b585490f021f043d085c103923ffc3f141c9806a09d429d81c91dfe17fa15bcd1b006a33ec53d8a7924aa0cfa143c547006a33ec10ac18703ad05a605f90fc813b0e241cd859e80c313dc2f8405b8c0a185a009c06b00b601cc030821507ae0e5c0098b0314c601cc58383b500060a4c02090d102d22a12020c003053a16642c283a88027003415b801321620a1c52f89731549004e85882b7042a027403083d7072e003402080450086000c175828715762a947f28ab505260ed415c917f0d6e004c8a242eb856e00341438a5e856f085404e806107ae0e5c00690b1056e0a342448fe512e10ade858828d2105085610a805a80c3016c030821580ea003455b8073051a2c12030c003042a016c039833916060a4c531804506762c2c1db82b722aa1acc0308639161240ec1ca8a46842b0a3402d8073001a2a9c19d8339001a02748588fe5158e2ad452f8003053a16342cc848709122b0c1ed83b7139226e44ff405b80b628b40068a1b06720c7a02dca17042a285403f82eb076e000c149805a85d7003450d811b1471085650b8215001a286c175831f945e01ec1468a20842b000c1498a1721a228640b4c08300b50036022800300e200340359115013a42c451d8a1f067228b414984a902d2285c10a8a1901060bac15c864d21f10bae19c8a2d076e0cec51c421580060ce4516829321a20cec50a8a39076e083e8be870e82d301c4035800d222a027451d90b1143e0ce451684a9041e22bc0b4420f8006121c244802f0fa2123c50e416980e201ac00690b1143e445404e8a3b067228b425480030b1a13fc284859b090e12244dc8a1d091e28a4126899b02461814508896c8187011402186a90999016e020804500b50276177856680b71ad4057400d80ee01e447f8b05223a2c22001c09d01861244001831f11fd000e06182eb018a027400183910732003402d90df025105660b7818102fa083a02dc09d00060bac061874700b611ac1a8905d0c7a0e441748a0d16d200dc06b80c5004a00c45b982cd1eae05bc02c405b813a1d1c0b480c305d60314012849100060e4402d863d16e62c2453b845b00662e1c1de8b69059a3d5c0c0817f17163b6c590405b82d2030c17580c5004a124404e80030722121c5b98b0914ee116c019807f20762e1c050805b077a07b45b482cd02b23d5c324913705022c840f9821b15b6085457a4159890e12340b7817902b22b6a006c16901860bac06280250922027400183910732121c24686550cb218e419590df001a1d1c2358b7314ee116c019807f170e02841de81ed16d20b347ab816f02b22b6c0bc8b088657027400182eb018618e482e839107321fdc182832320760cac1a8846b14ed0d4604e800307222a6a195c09d00060e4451a416982d20274001839107321fdc1af813e864718b431c890482d30d4426d816909220c8c195818303022bea191c2db06450cae195862105d6456c061432b86a2188427b809d00060e441cc87f70a0e0cac06182eb018a00942488305001a2dcc23582db161227a453b818106b600cc7b5416989220d44310809d00060e441cc87f701860bac0628025060a1224191816909b60b6c09f83eb0e6e27a41f48f6e82d31244244848d02de05a488644db813a000c1c88b8a86a3121c24484d5013a000c17484870912151c26d805306a1188624880c300f201dc5824351813a000c1c883990fee0c1431086c706a22dca310c09d0006141c17484ff0c420d1c236844f07f1188604e800307220ba401884890e6e28341d78f2700fa29dc32390f901851246035809d00060e441cc87f7060a030c1758a3500e218c45b4862109222a6a318c09d00060e4403584f707321fdc28383390655188604e8003072201ac17484f707321fdc283832b0ace2e2c168809d00060e4417484f707321fdc283806b0656159c5c58a3505d6030c01890b1115e2bd486a8a768923417431887da86470274191800286a70b347ab432387222dca18fc74700060e4452880c285d7027400183990722296202dc09d00060e440618109167d003604e800307220e6434080c28007027400182eb0912))) (q (q (ReplayFast.packedGroup 6 0x8423d2c517069a4942382c51f21121c123d1cfcb0e4d133e26784a08f4349041d343a189be0e842a884be8f3f2334138827511891e7604089fa8f3708340f181668e9b1acc83c4729843204b47bd874a88c7118c07e91ee846f095411b4635a2e60c2431a45fd8f1a10ac7e4456d8ada15dc3a645fb88561e342fd85fd0dba405236fc6db0dbe1cd43944795843202ca3c9c083076602ba3c8c27320311e3e0c6820c8f1b10ac39f927903f21844215873f0e6217ec2fe86ed0ada138478489768f171ffc40a908510691e1e06791488f0712cc76a471580c61b043368eb506191c1e38280eb23711bbe09880588d7b07348eb46af8b9e4872328c2a9014a00822a6c0a90036055228dc01f095b1d8414d44958ca208f2118c4950fba1f5c256860d0fd21f0c30987e5090214dc7af87bb0a3e153435e86c11d461cbc79b851b1e8e147c2e582f31e0a1c1c2f185710b4a08c420387930f56039412444ad892a1f5c30987e51e9610dc3dd87c70a3e0bcc1b484ad0d7a3d1c200842f0c1a1fa22a6c4ad0a3710dc3e344ad804600a418844958fba184c3f2851b092a1bc43578ea30dde1c5430a860d098a07e43f4854d1e6e12b40df87828a3b076c28e4495804e00a42d184948f0b009c01a90db0cfd1e06060821920cd1dfe10d8e1c8efb01dc0b4402b80563e6225cc02b09711de60159184870700ac1c14777805648fa3b9c02b200d1dc601592288edf00ac76342c380560b0a2d8c02b0b61104601584108edb00ac7f6476b8056467238dc02b0e351a4e01586928ed300ac86c476780563f42386c02b0e191d960158fae86ff00ac1bf43ad80560eb23b1c02b1e711d860158f3e8ebf00ac77340218056008202cc02b00b1169e29d85a68ebb300c71c83091c611d6e0d88d2a8eb34a1413a827312951d4e2cc888100051d3678084028d2300ac348474b818202b21a9c03706a5156e16c855a8d670874359432380e20c8a0b4c08302d11c2e01b88c2886b078442b40ef886a03ba374c42b0dd1169e2dc870a8acf10ac809451d8a3a169a20dc5a5083505c62d98566801306cc004413582e204d23a3c37d24451d162d98fde8e8716cc7ec420d8b660832109c5b30425002e019800a893716cc24d47298ba247a236ac5cb1f791b3e0bc914a8d33173c34c46b98b4a46f2319c029228518be2158fc680cf082485f4011861218cc3178067000a0044253435380f20d4a2adc4570ab5139e131825f103108de30d8eb703b641d427382368d6b24cc78240f78056069c07b46b3837e05cc82a42118b66084234bc0fb22990ff6012807707f91a06015916e8533031c08382991df119fe0bc81bf026919f614982cb054118862ec81e1214d09f6176827c8bb700940118b92844b05d410d82250b43450405941b58a3206740e681b4803b007407c457381f2048478a44b581fa12d22b3c2691d99158634b87350dba1ccc20384e50bc5156e06483b3209915660158f8a89e7086489b44db9cf2308c1848e74896b008c0389182894f00a418482d31f750f5e7d08f790de908562878328838707348e2402b87ae00aa027c1f31ad100e608380fb178500c60d081c2805700ac3f5402f8b9e13ca016cc8d17f2041c6c3402b8ee61e1410a802b039a07e2015c4a70f2a1dcc10a80310072013c0eb802f029200ac2b08dd6805700bc0158be7005a31ec1428759020e35a201cc0390fb1129e33e87850a761dcc3d187ad0ab64002018c0310fcd0c1e2d98ecc842b00c430887e682c3076c819404d881a03e201ec2730d6900c6018804d0a8e176c7a14031805a00ac018803d074a12d40b087bc807b00f426d855902c2013428a853308421d343d887af042a1b542dc8f4f01d609843d2867d0f1900f60b0803d08421ef201ec4370b6600f418387951d761dca183c7271d46013429987c51f2e1f220b0c04d02c20c1c2d08f0a860f013429984db060e4a343e443078ab21f120b0c7a30e4e3a8c79d878480a316e4340404d83f2129c3c28573009a1dac3b185671f361c9c7518f3b0ec901362b9804d0d663aec3938ea31e761e72026c04d009e014433f819d0a7605842e6804d009e01447cd89f10e5e3e4c3108063060e3ac43a246219f361c9c7518f3b0e5e19b40b0819d0a3e06ec0a4878a8ae7129c33e85730c421d822b9c161094e19f428f853b0d721dac3d3819d04b215ca35cc67d0ee6168c7cf86b904c61d2a35cc5a31f3e3e6c3938ea31e761e6a0b0c1610d72483c3b346b982c21dba35ac1a113e9058601786b50d721dfc3db81610fa6168c7cf867d0f5115ce13985728d73129c33e86b90c431df43bc87770b46188235cc4a7005600c480586b88d9309642b946b98f6625a43d246b58a421ae42dd86b50efe1e4413a853b0b4a1ca235cc79f0d6b483c3de46b3894e1e3a340c42d0bed19f6016802f0b66099476644a983b212a231fcc771986117466346318e7a1b4c92446218b7648b22a6c5330a9917fe75d8f8d1d6117c601988e68b3b0dd4849456784c21d0a2b0c25d0eb1156e12b87588ab300b4018837307d60ea226dc02d00620dd420c83aa89b314cc94644b78aee3c4225ac477064d129e01780310b5e1494253432d85f20cb2254c47f1efd12660a48be8892306c46ee43d78c1a4814026802d006201442c183d688d731cc5ef81011a6d) (ReplayFast.packedGroup 6 0x339a10fc52724c103b610f80ed08aa175c2e98ab91582109428584f90c9e2332326c42d0852214a10fc79908b6087c22c8b710bae11542e98391084a142c27c864c8f33175c28584f90ba611545bc845d17062e24212864f8722193603583288c8b20c43e2427f8e1e406c81d423581ae0fe210fc45b16e903b610f827f01da2e0c146828b050a2d145918b0d02fe01ec16c8b23019e2d5c2ec8113022e2a7c0058a7b046608643cc8efc843f0a14076827f08ae2d4459d8113022e087a076c45501da175428084f90ba60bc48c7861681db03b422a904e843f237c10f40ed8a163f3c2ca858b022e044c07683d5075e17542ec85d3046a29ac5488b55050a2ca48468395149e040c4cc42358a163f3c08b811301da087c11a828b050a193458a42358bae17542ec8967129e0a14547882a843f17542e9821f0466297411a897b04b620aa11ac21905162a2210fc5d50bb2174c7a0889881db16542c583d507ba049c2ec80ed16ae118454f86e7050a3a8c5a28f5d0466266a076c5950b160f541d7842b11be29ac5488b55050a2ca410f80ed072a293a076c70f020619144cc864f04aa03b210fc5d70b2a162c2ec85d3131a23dc4b289e7046a087a13fc113152e045c5398b4f16f2175c2ea88df10e208cc59a827f12ce03ac415427f843209fa438cb7911be29cc2eb85d50b2a17644a78871043a086491b8af11fd22c7246fc5d70bb210ac940894704ea237a13fc27f163923ce27b85070651233656284571579231e2d982030b3d22a645488c7030205cc70148c7915237cc0bb8e1a915305d40c1817f1bf519f6828867c8c9b2ca410c8a6885770ed48a7864d05751c260c38166815b05ec10c89810d0a1a1c321865d226202b2347c0bd043213cc8a082228b5316a429491cf1f0512e615b810b0d1d0c2e3d7830b119a099c8478989083e184c20a84b9125a26ac4b088f31e761cf43369231115112e620a87af0a660c2c133908f1312107c25c890f123e231c79d8517069a1cf4369854f039a21f225cc4150f5e0c2c4668267211e262420f8963135a23d479d873d0cda48c4455446380c60c42185c267211e18443098415027e07e4215853308c62554179834d06161b6c39e84b71d49118e20a8267211e184c09f842b119a16a430881f91e8a1cfc30e873d0d821ce479684630a5223a413a867521761c2425c80e50b4e24144d344b9882a099c84788e904ea18440fc84b9113a1c0c4db490591d2485c2278e0f136d2336133908f1312107c3088613082a2144413813f03f220fc215834d0a660bcc4668f4491f3040c0828b92856f2f1c15b45b18c2207e44138905124623e439c8eb70e7a1b4c360853303c61ffc28c91bf0c2604fc492852902a616c441f834d210e153c26081b1121a400a2d8c92511f21cf43ff85190da607942d884c10d7a2022492c92311f21cf4309813f0c22078c2c887cd1de221744928933907e24c62119046924b1b4c84384c522c2217a47cc923120a23e4413484188562102491c60910d1243614e830c920b078441a48e783c220d44738591240923fe173836691f7423c30b48e7904e09c443448e183fa3b82466c73d0617145c36986c10616493c2a546c9833e1b22338ced11d460774138867083ff16cc0ff48c58a4227da3a0c19f04b21d02461cff71e7522be1b983ed0751032606480cd019e319a456c025207d12760668f7c8277127409d83730b3d075e02981d69143170441547d398b234cc0838bc88fa31f443e9489f84de20aa422c5f311122112426cdeb184206bc7134845908a22a2421c843085e2132444c889085610b444f4889915a10a445348818b7616dc2dc895a90ef0d3439147d38fa6226243ac1cd006121c64c38429131d21be08080fd18d5038e09880e28e0f067c383486d828206a2431c18b00b1215e3608f2d0c3a118a42ac09301f12126086810b18ed211621788a0906320c4215842d124520c6496842f12491f1649b8931085224aa248cde9092206b40d98c04892312445f747b18f622f6c6d1810d18d51ec63e281090f61206660e8cab020e36aa3fdc853106209c441047f7806601fc10c8fb08fd706cc3f3c48f11691f9643b827510d91e7e3cf890c8fc7015c0eb47df835e30623eac2570fa91f4e438827511111f463e887d28fb71f6c4ca896b04de23ea3edd27f11c209d44a447d981d63afa3ebcd951ade07cc63545fd81d617f23eac19f0a4600ba3e9c88f04de21d23e8c27304e221ba134c5b303c209a48ca457189ca15c4200476f81ea1dba3e4c5a504aa49d20b0c25302c11f164c88ca288c70bcc28b834d08c610123dcc1e302ad1ece2cf83a3053a000a3d6c25d1131105630987c5060a105430487ad0c22092407288bf13de1ee40fc87b312111eb63d6860912811f161338609211e26f23e1d1d11f411f060f480f1048d1ef61a687aa8f7304fc0fc834d13791eb63d6852904ce42ec2d481ed23920aa43dbc7b7048e07a401047b7a17603c401047b5a17600823d9c2f30f551ec6635810b173d1ebe30881f88f5b182450187ad03da18241338149211e26f443490bb00de056c5f447ad8c1222fa2e7c5cf1e251eae28c85cf033a14d40e6854f0e263cb491c8ea68e131c240b3441584ce0dd420f909509f603d420a47a980aa0d9a267cef1099e3b523d3c191032e)) (q (ReplayFast.packedGroup 6 0xc7c4bd88a90c8e131c09486530c5609e44ff85f10e9e47cc41d464792b6201c41989fb04f21a7432386b3226e3212416ce2114f2363a3c0cf6120ed1d763ae8a7f1732042c645475d9b0a2f540868c648927114c2a283470a82295c302437980d6114c2a28493024a1834304860501ae430474f83f90b06138c1bc82f9084915360d78d708a3b0e1c18c886d0679124e229854501be11ec4828e9f051a0a141458fff0c1215042c185910b1e192423c904f048e0ba4271811709f60be47c784250756147479581450a9a247c249885c8a9b29cc2a6854911a915366018e21020a352228ec099084a02a42a6807d0a3a247c3ae813f107e0d3473e8def1cae399469181ef0f011d764b2875d10591476539851d11ab359c61d81051cdd147651488d50a392a166d8821094ff041c0848bf6842b13f410a4a558c9e3af2528ca5114aa306c07e8d5494ab03fc52a495b94fe363a4abc95b12ad29760198d188073297401c80fd17312a0e40b880d04b21fba540c0fb020e2f2a53fcc03020e325253dc4f70a0e0c923dcc7b91ddd1ede85d87b68f731ee41054a798216300a539cd611cca04146184a6f8f323882536c409084929ae0818d3894d31dac7774a6383c608424e4c029004627224c0cc9b020e302a3cecbff020e324a196cc951bb635243ce8e18864f0cb419348f99f4e317407e8ba4869f004c87b80031eae18cc1a7868b169a2b5c58c8a6f03e6260225ccc71021a2f7215bc4b9056e23e45df8c4e94bb00e46294a59978a041c62a495ba3b6307c0838cac8d9f04240858ba28c93015c82b434f8006294c52480cb0c65001631a8005069e18f45d48cbd189a00cc253463d827e152422d8c96869f13cc0838c27177a2fc4609809b01590016002834f12b5026e083809b187a2ef4609845b0e5113ce48f813f0a92041c22d8c04814304ac4cc8ee9014227fc6c58d71126e36643678d7c814304ac4c889f1006601fc7ab863d0c92028427987d681170274100808a94af1cdc1a14195832a016252ac10b179929466d48be1020a34e2419cbb9020e312a408c81110b2095441942258db2201c09f845b1caa3a3468f8e11076e0892403cdd51b1e15246e44805900a0d3440344938926219a527cc930206351a523cdd51876042c7374a3fa31a01ba517ca3f145e31d251fd1e1021604245d24a2fa15a2f824abcdad18f204345f2491f8a8e438a095c91f025525160808bdc81170374045437981ae0fe41bc87a0911717c46604637818218da28ec13f069a25bc445894512ae285412f851c91ab25842a48a2f04aa097c44a48cf919e0d3446a4a2f9c2a33f2516cd051c9208746fe4a2b818a3d62256c4ad004128a609f834d1241288e44c8efb20b9288606b916c926f24dc6384a1f818e44a2027cc65009e360a4b0d26f140d24de6cc81f31ae11a562d286948c9f0bc47aa4635804a00a40118ba08c5b22a42f8813e898f193c18fc937063d04ae4b08c3f0182319a034c16f02d622a2002c0790a8e135409586550cae18b400284c705a60d2c0348c2c800b189401a8033000a2eac31a8cf0939327245fd4a19806a00cc66a4a17a0764684674493780ee24da18fc93700f601cc5ee4299863e331461a82991bdd256e03c845b00163d62438c025004e008c5ca40119dd221c44ad85491b7a2f74670807300212856261897093eb11344fa45f188b60d3c66485f11a4d256e6e8893712b6360a438cee91b2636fc5f28ce710e20042196c2ed065928467ce8ed3116928360018a2115fe2c3c3f58aca93fb38a474285491cf113266dd85491b65131e26484c713f92816670868f1b311d4e2c2875293ff27fc7268d0f0436382a4ffc9ff1a0e085c67a49ff843208746ff49fb8432087470049f7843208746bc4169843205a21a8c58906a127d63f181d707f127c666b854919cd27a626e84d50322480a4d5c02900f226aa4bdc03312f524b64968d00933326646384925842e3352327c64f1249247e062891e8147336461f8cdd19a6335410b81f3014520c6670913518e1193e3278dc119c231c44188dcc93cf05e40bf8d6a8c9f152432749c9985a152461440119ba217c400880c118ce0e546ce40118be2151c008903d18e20e546e44949939225224adcbd51b12335c774895b1b15276e1a489c9128e17c45d685f1002233fa327c64f13a30b346e249c985a60b6c71a49ab85a63e024cccc650a9231e24c8cd830a92368218fcd071936395c7288ddf063e302a4c6c027091e0b5c870497b806e00d46794973830e01624b6c8f702a600ea4b4c45b08ba3902143c0c9050d24966328d771b2605dc49249659a9638941198e2c92c3031c06280bd19b1256e0608010928f324c64c8b991912251c64749499c7a0b5c71749478196060c16b8010926f24dc038807917fd24de5ea80751b1524b689a8e170432389a492cd8b1b26335c16d85f0923f032c05f8c40921f391422d8e38921b031492e8128920b0bc41fc42c383c607943b582c305350cb619683668f8b326c3e28c4686370c6c8ac48f785be0162466cba3188e32e40118033017e0b5c7ac4899818a04a2438c07700f637323a6ccc518f231346438cb700f61d32429c4c3116d1f9e0d787e690630b442f847c598b61e6465840658c5a0014032479981061e02051c0c720da028a327cc790be2) (ReplayFast.packedGroup 6 0x374c22b8dc886cb0d9402c48dd88ba30c246dce9708ba3a62402c55310092356483827313410b0e2d9837b05851dfe01c877f02fe0fea469c45b1d05233e001898d0c662b5a466c5090b3600ac12648c992163ddc4d2488b9ab632d40808c2490db2b0407e8a3690b710941c8900a908b325c0838c04906720cc672456790ce20fc434885110a6159a421cbf5190a041c6c048419362018c4594831906231dc5f181011a7520c64188c5f01fa2e9a418c10701f62f3a402c55d0a211e564878d8e8f2714843c2479185e20bb42b54785833e39da3b9c7731b1e01cc5f0477380ee01c4601477180060b5c1658b6c8e9b13fc24384f7091a26e43e6856a8e8f0bcc4d746bd83c607940d487728ae3178c2b885e08d6714fc8f383468c9f149c9084601857e0e6a2e2ceb90f2116fe28a8f23210115ce28a8f212101022e141808a85870b0c802409389f2142c194408b8a8e022c2f780928a9b020c87c452d85f249b228ec8d30856236a1a5cbdd0a9a362a04ec09d0b120d2a280cfe90e990a1e0628286889703343c943bf817e1e52197c5190d7902f605e832e873714fc92c427d88ee09f21c3c44b0b7d0bfe17f874682bb14d40ae43278b8e1dc218ec2db13a10a466b581af17ad022e140808a81270c9c2a28616811701ac045408f80ee01e471c408b8126023c148839b0a8e0c7419386170a0213fc300808a863b0a142e9839907360fb42a3831d011612244f4899c865b00dc52e431d877e210a148c54702d6023c2a3831d07320a44193c6170b8a47fa18ec5470a5a0e6419341eb827a04e40cc40a380760d1a047c285089e024c051875307da0fbc1b9854701420c7c2268059024a17c430b816f078e02dc1d585d30bda099c135838723d6023c0f58f19063a20143ff81cd065a38a470c82171bed0c766b08cc114463722051c3ed0a8e0d9c227875306e60a142268125078e17c430b82670756174c28e4093889a151c2f886170bda099c1358ec507de3b943a9806b0a8e185c2e983ed023a044c07c801b0126171c1e186b3212e137452a864f02de0d9c051809b1966256c2b981cd0fa1028e18f812b063a028c42d46b383520cf442989fc86a7086410b8cf88697165c2cd808a8647211444488b2863b21c409486550c72196432b897b1eb21e1418e835306960c8c6408caf0d663112191c63920760c8c5d947858f0a210218ec31d19622e8c63e87d7835e1f423c2c1290cb219547ac835306962ff41918c908eff279c6b4817b1b05028e05187851af631ac3eb877f1b291e1609589f7106244d46318c6118de0b343c2485b99ae360c6328d87009f013c34748538eb2214c4d1826f12f1214e3ac8908900f25f444e89bd20022552323c647100d0d5e4df835713c627ca421c26b21960492420c92d1925208e4c88d988c9b208c42d864d1095208e421864d10811e863d0882318ea03fc62e48238f42042453547a1995236a407d8d548f3b388c73885491ccd1dee847806e8b63082c2d88eee8e9f06b40d88bd08e9b36c40b681e30419198604390b503c203e2323c6471cca03fc6b046478c8e03fc73785491c41191e6a485491acd18f60358a2e83df32a464f81ef18fd18b60628c9e8be317a430b45738fb60d3446788eb04e22372289c5130a3222d2279c7c1049202a2271d11b1369132604380f8898f0bc48e684d4894f2f546b48d891b0a1fac6c94417884a0dd420b44939326094c49a443190a622d21fdca5901fa03ec5cd437986f2316c5408d3486f30de454080fd17450de64a28c7086871dac109431da076285c6834319886236ca18ac13d02cd00e601c8eb285d704345e542998202040c60d429189ea491213dc1f30d1d09e66b380fd1875089607e8c3082d70bb41b340a191f20baa04dcdc91982041c618401185f23cc2002c54508a60de4306800501ba0e5404383f91dca3d9c271850f1f9a03e2002c54508a618142c683790c1a17542a38225000a0bb423c8367063a0fe417c851101c227d413c828e800b0de4510845300d608941c886350a8a18342a3854120b2192408989f502d60c7c00882f91e2a3c0c1a38779247a02ec070801f0522007414788a902ae09940508299000a026c4ed81cd1011026e454800504f615241a181cd062a026c464429993fe0a6450a896e813722a400285490686026c0e68cbd17521dec253427b8f3a09ec08384f3180d09ee31e8c98813713cc04d401186f22884229806b0a82044c2a385450c1a27d418f864902d608941c890590c1217cc21283fb01ea0c041a38779247a02ec0708291051e22a413681ed04f6004448689470e9a1524466427b91520c6413d84c9062a1524218cc21020e32c218accb7020e309a13dc8a9027e0c541a189ff13023b8c342862b04f606fc67a868f19050d0e2a4845b187a041c665431593320c545024319863e25241a183191b0d0d0e31a879d06860d3422d800b1f7638ca1a1c12d0ca6195c33086250862002a18cc9991b160c564f8868f132108961bc8a2108a601ac2a286050b1a163c2c1860d0a8e150482c86490c1217543d08343209e0fe405d80e113ea0a3c0b5822506ce0c5418c851104f3090c0d4801b0ae5089645484530a82151430283430e6e3d9c2f98493063e0be413c822f01f209b4112807d03da131c893862d111627fc411427993fa))))) (q (q (q (ReplayFast.packedGroup 6 0x51c2e485de828f0b0425f84bd068e163c8cf829b20920a3c1158e6a81cf120429c86ae80bb00bc09f80e70c2a283c21f81330872241c0fc89ed117a2754217805d0506075c3e080a900d6042202ec1cd085e38ac13a8976802f067429884810e5e1cb433686e106d616f40da81b923ca017417b836d028e005a0efd27d11d9039e09f80e701d318540fc40e781ce275c476892708361c9c751927c81cf04fc01785150b9617741b488c10a6a23544a087e90fda101c4bc88bf04c2106c2e081d9033a07342b9872f0e5a1c9c0ef84ed06d63d6c33680e901ce0b6c918928f002e41aa46ad1b3251a16942d189211e9624e2460c9090e2a232a2eec4390a2a27bc47a892f0a6609842d292830bb922164d38f03139521ee7818560905f0984131887a887310e484e47d5a03e405c44e45dd8b723f122d3c94304ba23022bec92904ba22922b7c5dd0bed101e4a085a5141d068617987d504ae06820dcc519039a06740dc402f827e184c01741a18ade101a017c02f134204fc306813f005e06822b0c96114150c4e7ba88c88477094c12b8884834310dc4ea8a0f120e27b446a80eb0b4d00be09f860d0aea04fc417802f133e25d44e9825b086e27ac07583690ac2077411e819f117500be417813f134608ec4af88f1086e270c075825b0a2a068429a826f1d9e0c4c2d1802f0af908ee429843713de24240d0823a905f07e409f882f130a10dc47991b3131523ce21b85330b46265c4c58f4b11a34a344be482f905e145412d803d11e61c9c33888d0905f096c21b85330b721f644b18271105d15f64e68f4b135108ee12d836901d6158411d45758c2a04fa203c57b0aea15f42778406905f20bc78e45798ce246d42bc45c5927e241c12985c48ecf098412d89128b9f0da417985ce8e3b402c39b839a8dab14ac48745df9f9a1d9c3a144038bbe1c9c7a380eb080a100c278857f1ced0dae241836b0e3913b62d282610bbe1b5439384ed23d90dde1bb8fe0854b0a9410a49158a764a32487c2b10b5e472238ac5a523651746294871489df174427747b38b1a1eca481d2431ced23ce12d908087f70fec47948f986760492437c0dd0f220fe234fc67b0d3d08966e482251ac11c5e22484248b8b09cc2e287168fa702842f782b689c313842f147698fa621bc5ed80fb173d16662cc858d0ed123ce6338bd7020234ba40ccc331986041c6e5410982122062424c3831e1a143c0a1410990922f8c0848ba691bb01ac15b48b19e2a01ba3b4c59b0ed227e2448c1130a1e484a444c41f1d3922066a78ca30202305242cc763095920de65b810d184d20be28a901c9053277c0758994849b093413642e585ca4104431481180060a7447948039b3a31d40f98d748f6716142cd85990f651fe60c781548eb715a447f44d382fe1d6a268c4d309a201623efc13923811e1627d85030ad51df627e85050ad51d2e10c874a8d031d847f080208823104477744938b4a1e12041c083027d0cb6196849304c6096c44844939162095c4c943459022124c408825b04c22452196c85923221fe2166c55f051d05a6144820c811f076c73b40838106236c47c83450c224544047886b059a423c0b48888859b23e46e9810b11b6184484787ff02d306c44c08892811f1dec1a24083868a020c19d88eb051224d40908123068201ac7658a5111ba023c22e80791a4a358c0b48e588107048c1a2833b11d604841a08ecb126a020c3bd8a508107020c047cd39121e08cc4174083a052023c34086530c860b3422e8d1f1ac2020c74642cd8efa36c41968e931a4a3a3c6f880bf059a009c0bc8f588d0320dc0944639932237943ef8e1e868b200c46d89af10060d1431c915111b60a3c06a90c10f420ce432686811d22224c6b28dd31d32332474d8037059e03340c083fc9007048c1a2464791ce3bba1a2c639024a18e40358a511ff20d122b3cac113622dd21a2c64722a218e419d893511d60d141a084270ace42ec123824910121c242c888030a7609d425f8881104220a478f881c91bb30c472a8d611b92347c03881688c8f18e40928639051e0cec1a088eb126a23743d08a51137e036c279806f147e34e44878903122e08cc323898291bb0cec4758ff900de23743ff49bf81fe358c22e8d60936311745bf477d9b9e1df4692821d1c251df6692877d1ac5245e10f89030c9d020e041914e8c73047431c812111b6245c8598616922f3b8430b822906c70d8c7794639a2a2048448b8a2f10d619346938dd3199202fc77c86550c7240ea48bc121122e01ba4d7c5690c2d26962a38616922f236c1b086169127391471f84591b1d21ae61c8c3708b22f8241bc0cd017e349240bc58f0745200641b881704a22002409c8131126097448b481f8b7216ec40f480390d6139c401499da11a247412d89428c6318c493c4881910217da46ed029133a06c446e8be0933b30dc0d890271b1926464c88c01036637624c8c1b1035a2faa4c6cea10c2d26063f183668283497c0d48141041925ee17382e1053525960a7820c928f497c288431583120c5243cc26310f1251612c87fe901b096412f880c926b39fc73c845d1b6d24b684590e90ad5247e3d48ee4921f33946e183b51b9d24362998ebe921706bc6b648f99cd236a422c8e6c91d739a46d4845d1cc9236e47588db08b2116c74948eb9b9e) (q (ReplayFast.packedGroup 6 0xf8608182a685d7249466c4103949e1f1408182ea836b06d41efc6cf09710da66218107175d0d5e5ec890b1b090a9e6a88ca50202305a0dacca5054e06d2188c19102a90bd6653810718310a9e0838c1684df1134008423d9b3e041c6084239a1960e541ea41fb9b3632740838c0c83ef116422b8da483b342ec93241c59aae32ac0808c1c8383040465441bb836a0d2446d85ef1b56115c6d341b59b9217bc6d2416185c20d9a0a3ce6708ba36aa00bc1cd0ae500460088609002e004449f92010c1607e41538911119624ec44190810a6a07340ce815f0e5e023e33a81c4802f004400b89d50c1648047f8872f002e1bec33681f912ba23b44e788a31f42459491884c11109005e3058017011e48042778145934222f40fc890712ee21d4503408f88a63ffc2da9201011e051c2298fff0b1e40bc0728ff10e4e3b4427781f90bba05144a5921f11ad05163938ed103b205144718fd710e505163938ed10e5e19b43808895246225f200bc14504c2005a0a2c45324024274305808f117a27b40fc890712ee281c28c8369085214d40e6887713761f0c260887a802f114c900909d1ffe16d4305808f02c23fc439786d30cda07e400b81d9111a235c33781b5065e25bc0a284c10a56128a00bc1f90a2a3fc42d285cb002e0da42148698802f07e447a89e50f961f1c00b88aa82c3114c84e860b011e11542128161000a07e20b0c4531ffe163c2c192010c1611542a283a30e6e23fc936889111b5051e277816103b6051c4f6890712ee0da421480eb04de08e20b0cfad133626842d28ff10e5a262c569894a828f16947f884390e4e3b4447a86f512c5023e09f8607028d0046008808f0c22249c4eb8161114609742e181f9130a48bc4ae4161a476275c17b88a302c227040fc8985134e10ac075853305e61b7c202416191460c2c133806f2176056c4d384991395023e17b801102c2023c29c89d5138210ac30f88ed0bf609d44ae41618022023c49388a31d3e0394224909d13aa26142d285210bca2572047c53905ee11544ec892b1fe21cbc04785a702c2270c4958ff10e5e19b47c985a5114e14840de81c10806261c2ec919b0336069c36a89cd0bfe052414e928903750706213806b0e3a402c7f5829d1d620d5a0b0c9c30d820bdc4ec88a70a42115421289a900c60c448f7829d069201bc26d88f1183628cc141819d0d5e0704601408f925627642d288a70a4214e4224909d130e076c0cf89028023023c0b080110c220bdc91d81fb03ee24bc0fdc61104ba093c455908f113a13640fc401182c2184400882f7011e058491d892f03ef0da4216888303f221dc29989210b861712008c2f7011e058491d81fb0f5e16e42e6853324d61cf439d86d3047a07dc1b48fbf0fb213942118011132e12a44a541f78e7a1b4c29987cb0f8e22ac4c581f70a32108c00889e0847b49ac39e85330b821f643e587c7115626b40fb819f0b560d342e889e083f748ec18582672176056c3d7842d0a6649ac289873d0e7e19b430e908f00de07ec11e8461121a4a347df80fd113a26d42788149037507ee1f083df24d61cfc30e873d0cda3e4c2898533085a01bc11e928d1f7e1eec44e87bf136a13c417a81fb1d62132c9488fba847b22ac4f08499135905860b0823d054f24fc1318882847b0584047823d05ee10b42dc893f125e070e27083690f450586047823d05ee0584249825d0bb2070c0fc853f054e0be41b08527119a14440d3819b054e10b42dc8493087e0da47e586f10cd21c9c7f886d5140207ec7d584c103961df2249c8ab0e2a22f2153c42d0b720a9c21f83691f961c9c3ea8907122a26ea21fc9ed0afa23d2153c8ab113a1c1445e41c38a6649ac39e87390cda186c34a89ed117a243494680e5137619cc36a8a010386241a11ec23d054d101e12d8878854f112484e893f1232220c29082570bc61c9c3388910847b112484e82f709de1124136842d00d630742dc85dd09de3a7c072823d00c626ec249897c847b227444a88bd0a3e076c2d28e7709d64282047c2a7128210542b6808f05ee27bc4d1823d117d0a9e4a082f7011e101c27381bd0bb2169c8cd86e1034e1f0401081bd2336066c21f8a0f117e16f47f884c10e5e193c33681cb00d63eac80582a714051b862ec81bd233648d40d384c10b7b283c45f8ebb0e5e3e4c0fd86d51405139e04782f70b7a1054273443986d2076c075843889cf26f44a089ef134622fc2b684e68b7b023c17b843f137a27bc3828a0e811f177491d808e8adb3e943d6408f928210fc224909d1d3e03944d188bf033e023a0b0c42d0b7216f42d290a31316058447a4407928226744d181db13de283c2038369085203ac2f0856d0d3117762248f14811f26f450784071346147c04745c592321f6449745c191a2262a2dec5c51341169e90682f68afb14ec39040119e06426400844e189c23d3a29cc82f0af908ee277823b123513be12e825304c2225a249c52103b6124a276c73d0e72215c39f44e783b61c1a25fc2831c5108f60ed819f01d608f47b190ec887f169c2738261110d10e627790ec8837432c050436d9b1e352407e8c0286d7327c6ce8107181d03fe8ea80ff02162f0a17bc13f0c26051a0dcc12521961f4a0a3c13f0c1a017609f802f00ba10fc09982650f823f340d380210a1e142428281e1138e) (ReplayFast.packedGroup 6 0x326008800102aa09bc06441b98b06161c1ea41b5983607046aa41558266025a081c5b712e1025e04b810302aa432c47c41558002040c03580a08207025c1378155036a3b9408188fb0f5106d604b8155000228bc13781b500de0c844c641b586be01ba0aac26f0206185c13384c9020600440da826f0206185c2f4801100023f8a081c011012e11dc21e8339015f04741e940978002004404b80af0f4202ee8658446815f02bc04b800100d602ec51740af800201ac04b8a2f015e294204bc06b012e00041378011020605542f890b501ba437430b80a90ba602241dc81b8847735640f5cdb701fa308a0aac103219601ac04b800104de004430b85d30bd217b41338155088d07266b181bb986e03f46e7415586e60e8c3d98ee5010e0074932805500a6055417d82b30476171c7574103812e004408181b5811607e2081c097000209bc00880c98bf2185a057cee1051d025e0008011087a0fac23e409587860eea027cce51006367463a868f1b6d000613780110806025c00084730c2e17bc2f3911d009e423c48f81ea809f00443e990cb072a00fe19c83d28003025c13780010bde00fc02783950f62214c000804f0bde004485d87c1015e0082027c001012e00fc201804f0372184c04a80bb83ae3b92027c03f0002025c20181b9017600fc00086130bde025c201826f009e3b840da80c90eba470c4ab854903f103263d881bb0fb502ee01f80010c2617bc04b8403002242ec3e0828f1f6a008404a80af87220bfa04ac5ef036a06ec09f404f812e00042f7828e807f1f3c000402d88ae3632000c06b0001001e143843f1d2a0b5c74340018206001c0008283031a00b2000c007020608bc137861708e2115404b840300220ebc18f804f217e00048658f49024a171c772839d00aa014c05d84dd115208c401f8a191b8e1864313862b1b3635fc6da82771b1900fe454812d0ca61964321862b015e00fc4a489ff0166341c67a82771a1d00060818007009e09bc30b8471012e100c0e48000809f0a04120402da1760552000c01107a61154016831f119a176411783af051e032412190bf04f622a400085db1432371c02586190d76190c315825d009e025416d83050076127c19f42db8bb60c7c1ad89991046124c21c84a2809f0c646c582771b310006064812d0ca6190c00080af009e27fc0598496815f04b432b82db0c4900060128023000202bc5c742db806a00cc7c48cf684f7004426f809484bb33543878c62807f00fc8c382d91ca634541df8e72848342ec3fc41c98206001c04b826f0c2e1154238811d005b0c7c117867300721da43fc90bf02aa0c4406483fb02de0f842ed8dc717a600d40e48276800f040c00382830f8200b40eb80a8805b040c00382830f8242ec201826f0c2e11c4008802103f6025c003828304b9001e08180970806233400885d904de185c23882f5000e432c7708ee51e920f4c210839d073e0a3c02a80530b8e090c26e84a50a5e0cfa003c10305ea03c404b8403002209bc30b8471000e0a0485d8021005a07ee15f83d2805b047417a400790e203c418f801108aa0ebc064828f0486090408e83d3012a0a54010814305ca3d242e3806903f6371c00386c70dc60b6c1ac827b133200b441142db80220ebc40c8319069624dc3f2843284f70c7c1ac89991046152425141fb819204b432986570c86001c24c804f85b60b646988407077e07ea003c6cd019221c431283e30066001c0fd827b1a2100b6016804f19ad128e69887f719cd02561b980951e91126618c8497077e1c3c64d4497880e0b7468e44398a920d6a203cbbd020e313217ac097063e100c0818011045e09bc30b847108aa049433990cb056e0de43b48039050203241fd877f05ea21c41f08bd3006a085c13b869d0c56198c8d5867f1ae50f8609683690ca618ac13bc1bf042e09da1b4c369172e03f46284369820e03ec5e042f5a42e05b2143c2d90931032614380c909450a9e264812484f709ec3948c49020e2eda13dcc731ae609ec671410380d6025c13681032196097608e82b684a709bc42987b0847716bc42a41c5847613bc203410384de185c2388403002209b404b81250872499407c85830b16163c2c6807d010e01ac3d8801107a611541d78421075200ec08181c5092e0bd44ab82dd1f0e0da466d4097812e09bc23a8617050a1dea0f5c373211e40f447f83a8812f044c08b8096838b1f4412b825d0f3d025e1428011012e0e440e282ff0f6d071604b839104de11d430b85eb0bce100c00883ed0dde42dc142908f207a0e54145828d06e6214c4408813246e478c44084c7106e10c42a482a704ba0f8204bc011080604c4145828d050a09bc23a86170ba617ac1b985e707a60f5419c8591048e025c85c801b0022100c1b983d507a609bc23a86170b1a174c2f5810383520cfa04bc01106e60f542c882470b8e16341e982b504de0ea404b829511ee0cfc010813903d6130408088811116040c4cd86f90ada2472081c25304ae0712080c7db0fa20404248863904ba115c08144a39b36031c0658c7289330b4c16d8e8a89271c3c5d6810719ad10fe16a82dd1d110bd617a8da68873499438680b701f106ee08481bb08b6115c5ef810d18e50716443887f085621f20ddc1bb08ba398a080c2a7038a115c6a98c190202329a201c44f0021))) (q (q (ReplayFast.packedGroup 6 0x12340c79002879b003455b807b154d097612e80028293000c14e850709ee0ca42438b3315a220f440781490fe90e7e1cf8df502f22b321d0c3a10e3e2aea1dfc00305a60b545b743bb970e2dcc22d8abe8773064410643ab95462abc50d87eb158d0ea62f78a6c86b70d6c55d431391b20c4c47243a7850a3bba1d0c0cf019a2aaa1cfcdf515f50dc6283848d09161c6a1b4c035006629821adca3102162ce2192c455087a00ba17dc06b064a02b40908a510c220bea192c0ad02420ada056c28501590bd627f84f705e908ee11d8aab0182297a11dc0bf01962992056c0ad000209ac0e4c4530c2d02b609182830392000413582810b3607b419d874d0422048403582fb0159072614281c882cf36c4531816683ef12c426a41d1a03602f20e4c1d103ee072411d800104d6175430b85d700d608e211dc5d50a1613e4000826b0c2e0d8419283990ace04fa0e4c1f70002074410081c904d616cc11d838d0b3e180c8cd861684770a0c0fb8121000207441048205039209ac0f6919b0c2e1144860806b015907de000826b0e2e0d6a056c36d23ba08ec05681f686b70a0c090800103a20824102806b000207b41b691dd047602b409181f6815b03043cc8d39179a34f40d780ac85fb07541b241d180d6114c000826b0c2e0a04141800104d60d6c224842503a2162c2cb82112016193c1a08db10741074600081c9089209ac1ad919b0849072603581c90a1a000413585b303a208041c6859f0c06185c17dc44904710746140800104ca0744112c1e303510746000925f04210726229828306e200041ad820904020814286826504d616cc0f6836d0c2e151c1b481c90ee607441e6900e83a308ec8ee81f71dd627ec3cc81d1037e35020e4c547218204fc8ee836d02fe0bf477582fb04461a2c33d88f9063e074c341822508ba07221b4c50d07720da21b8c00106b60994043844901f10da628284fd10dd074617e81d086b70484050435981fa2fd21a9d25f14c606a20e8c17f03a219e411142fd81960bf217ac3c105e90d2e2d08ee2868b1d841d3432185a6452217dc2fb0432085c5d58ccd01fa335217dc2fb04362fcc6bd80fd1a7d03fe07f8d42862314948e442fd8182033c67142fb99ba2ec407e8cce85eb1e4411a427ba21e286c557810d148109de3198ab484df365410d8d7a845b015402b822c84bb0b2c16a8b668487138c11ec34d027d022e045800484731094117d00b073a482a0dcca8d142105561b991570ef20f520a3ccb5020e36e201cc039145a342c10d8e048137329460b81071b4900ae45581cd11e900461b982388003100c0158011051a0a0c04d80010c7a432c04390b507a606e47628f6501df1ed407c400180560a0c000828d013601ac07782890f62100c30a861104de00440a3909d10a5051e0358425023a05541cd900b05be0eb2077c02b0002026c201828d0506185430885690022432c1ca808707a60afc01090bb038a025c09f409b8056100c03580ee807328b410c821719dd00ae0008611002200e4762802a809f27ec1a98d088057051c0898039002200040a38403047a01ac172827b0bb208bc1d78a2f12b6090c0158773023a09741b5817f19661b6441982190166192c32186a10ca609dc4218db1009e04b422d809b0aba0cf2172c281051628ba13dc06b028e100c13d8113028d09ee0088001007208f41368a2e84bb0974065862c84bb36740638c74847b432c04390b500d60dcc1e981b907aa3d941d1858b0b1a482c01d852501f200840d3833e82ab0fbc07141478022100c11e8285028e045c123859102a9051e11e8117007208f4145828500d60b6c20180010c2a09bc12e814704f6306c7308db10fae379a16dce4b1a9a0414607427b84ba051c7368d0d1cc2381c10c81bf0a3a1f6a0a3c99d068a214c0a3842b1d0509764298e28847b100c01c812500d6106a0fbcce5177203f466841478ece27b2081c5bb0205040611e8ca0807300e400086150c220404212801102263b02080c039022e00e4089803905160004142806b028e158c008855702621854308826f05fa113c1cd8601240e216c1b887b7073a04040e28880828f00e4089825c8177085c67d40a3837e147201cc011014602ec01c40979cc607dc0a340398002184413d8563014601ac01c82b7063e0a041fd809704d90ace22d845708d5025e0bf87690a8e08bc3398fc1012e06fc13b869f03a10a1e308885a84f7028c12ec0111d82000430a861104a7193c21240a38022028c222909d04a63b84000861104da0a3a129c00101460044308825d088a4274136825284bb01bc0518011088a3c52051c0010c2a184421280a3073a0902051c0010c2218540518391084a0906035900a833330ac0838cba8147100c00880010c2218541b98425014604741ea81b90b8e0ea415582b10c9e458c14740a38002184430a8041084a00441b9811d07aa162c8cd824304d90006000801101463b12077c28d0506049486582b68147028c000826f083e185a051c01101de000204bc36917a50006051809701b202a400d801106e6432c000826f05160a341428133089e48dc30b898902da056c26a81990dde07061f682bd07a5055685d87c1019300841bf92708147100c0648001012e09bc0aa82850c2e2624008837307da423c75085ab06ce13d427d80a30755) (ReplayFast.packedGroup 6 0x2c2400180291a5601bc7044015801e11dc0078489091611b488983eb2479004621d805c801f164c3d98009801e0a34020805b00ca003c00480150b1a166c4dc8073051244741d0820d097200441cb90b108d61dc40bb89b90756003400180290c4a195c7ac812d08b20d6a007c14b00060a7427b848d001e016c0a4861100ae003c020808b0296002430481bd119a0a2c3bd805b083e00542c6859b090e283425c820d018e101a0a4c009090e12340a4815b014a12342458020829301042cd85090116003c27b814b002a002402d877b09fe15ac1228609037a0a2c20f858d097212c410680c780220942045c00f0c22003c2f78073223a019402d80150296000c14e84f7091a04fc0458057a006015c21183668117000c14e84871422283420181ad227501ce03280150296442c09f4065872a002202dd11f001d01062f7800f8012052c00a805b00d6131c11c400980120a34243800f00d601040638a0d080e06c42cd80c7042600043ff4041a23e003c243806b0082031c50684070362166c06382130a121ffc12281c4808301ac3118811002a052c2c285990849003e1428009801201ac007827b1372022a007c2830013000c014848700820524035827b00e6031c11d8a0d080e06c445a800905ae05640dc848f0a8e287452181d3018a19dc03290f4801306c456f8a5b147627140bc8009018a003c4564149802a16142cc814b002a17bc020825300b7163427f805a808305a43118489090e13542cd848d00d609ec40887cd04260524308859b091a121c3e6821304f600540a58003053a12242c284250082416c1b88a4d150505a62f78623002a052c243848900d62044212804106e20bc44ee91630322126200ac015051a093411780150b3607240b489b9223a15a4144820d21ca2d2456f8725148a28ea0e4c277049a08bc00a8003053a445c0b481c913720bd41ca83a10ef60eac85881770992184423990e5222107260b48277049a08bc00a814b090e123486882f5072a47041d085090b36092c001829d222e0834858817709920a8c1d581c908350a8e8658013000600a402586a3053a01bc18282a31eb23e7217ac289002905a6000824d002a166c0b44277802a09344dc82770117166c1098289011509de2cd8487091a00048e0821284bb0384348424d85060052117c7970029072622883fa802b046c00a41ad836206e200ac1ad002a07241178611223a17bc147848721ae08ec5068407036206e451d810b0ffd08be0a58015035a07242f7839515aa0934868822e849b13dc27f856b000643945878b7b170a44443fe80cd0ea226aa0e4d11f035906e62438489116a131445b41ad823600541ca81ad051e07240d680150296121c86b823b049a0cd488e83e9141a1ff420381b10ffe121c506840704760034001829d03720d6c0858a6d019a28ec18288ce849b00540a584ff0a12166c27b856b048a434411790e516924444196423b80060a742438438845f448409f41c98c46052c03588110e2d06b600a8395029600540d680ad09fe13dc0e4856b066a0a0488e823b045e0ea211dc073074209740018029053a14242cd8487049a082424f839f1eb228420e4c14b002a02b4549806b02460a041cf83a10c460f341df8003005242943ff83691eb23b4a0d6c0ad00060a74243848909aa43945878ac70ffa0a0459280cb035a445c19a8770835b0034001802922ce048c53e4015802a072430881ac839317bc00ac041002a052c27f84f703921e44227904e839307240d6c4870912135406381ac83930a1400a40c78b36121c246847502b5005600a828f0296010400a80c7077a1dc41f481c905ea3f6c88683e1002613dc27f856b000600a42cd8213000244741d584a31eb106b62cd8213000243945878b4915be27140d687ee818f0054020859b090e122417889dd22c61e9c0c880010117293440a401580820ef413b8771029602b4001802909120a0404583a9023e0c14009823b21ee031c76a910d1f7618cc00a8b19143e294a063d0f70476004c3b8800300520e7c467834f158d022e0a5804104ee0a041de8771015a13fc27b843f01160cec2b5408b8c2e4394570808b14b62c3c5638b25154205bc3ab80c707f910fe284859b0422093213bc14b00820bc44ee84870912458c26a82f50476004c0c8859b0f4e05bc1de80030c4612a421f83a909260c1413b44998b3612620a5c471029513260018487006a2be48648ac888eb0f847774473800600a4239414b88ea052a0b4c9b902d112c64088003053a121c2448b3309622d2427189b2898f16142cc414b8082052c020846921a2049225cc4b916850c8e001829d14f601ba128c645064609444bf44b98006121c5c68a390fd62b7225ac4871c1222d2258c00315a2123c5a441778962060c0bb8ae289632c940ba8af8836306b40d88a1c8953000c16582d316c9128e06280bf1479127e001829d090e00dc45c87548933084413644978412056a249c493000600a41d4811f060a0d3a249c0c501962922239c00d1f0111ae858878888a30efc58984b5219629c422e8a74887f14242cd824c88732a8c7ce8f2911690eae00184870755106e001829d0a0e13dc194883b065a2cca203c003090e289c56887e71691100e59c8459168501ce0068aa700e6286a1fdd13d14350f86001829d09ee)) (q (ReplayFast.packedGroup 6 0x48040008501240a1644229844d0a8a023c2ea84fd0a1e02c40dc821281634304058828b054d02c60458038811f114c2a28387213e3cf490085830b221834305813f01620be40fc8005011e0c1c000408f90122144423882710be1ffc29a842902be06740e681c501ca43b404786da838b19cc123816d1bf1039e86080388163151479e909f0b22114c306813f070e0714900860b084a02c47e682650492066c07280e70622226c0fc833d069a0cfc191833b116d0cfe47a887304c61c1219ec89d135a098c2148e6c867714c4240834d0646173c455432384c6005a188c9a703f2270447688a305e61ef2073c89b10120c8c36d8851107e039c42f40b1800202c43938f470622091c072832390a243b44234311849e21444238705107d0c266118c03037e2fd20e2c60b03f2151479e84530c1a04fc4338001038a151422982f91e7a001484f92010b060c1e7e6826509fa069c03587c10d020c1c194833909590c1e39b83170a59071621289bb049203941a689ed05e6071447787ab1149071621481c4860b3fac0fc42f588561b6c39e84b708010b1e00088148577111444442a38e6a1ccc80f42038b5e008415483108347080c0d1429f8b06205a04fc67d013d0a760008808852707b4000427d85de218a11fcd9717ae0c246cc415d833a07340ae40eb81d617f43c685770afe1b748dd84f109d208fa13dc27112a907164dd886700de1b5c45e4119838a046212dc3f707ea0eb20c3c18704b509de261899683a307443874261801e11f2063c08b018d095608d825484b736c43cd425585f61104307801084a7207c450884a849b1154306861310120174210824c84a323f42628900849b0fac09991f48497480422682c682330464400424587e20fcc1d6423b88ce003a118c471001d08be02b880b113e20e210fc76320fe00820ffd1c10419005e29a8016812b145c29188ba801f184c0074003800602520e9c0030bbd072600188c6837b000c402409d800602720dcc003128d06c600186bc8123000c04841ad800607fa09dc0030275069600192628347000c1c741a18006466a0bbc0030e8505ae001833c82d3000c19f41478006431a077c003201d038e001851080c3000c2cf405b816a029c11580e2801f1084007404185260ae2007c60d001e01041c5806100b611a4434841910a220d441f909b10be015c3a387fe80b71064007805a80c3003c0308867049203ba02dc86900b6185440f81f9028e1ce478840618082003c1ce841900c2219c077c869107e03bc41341498b76209a0a3cf2d028d02c60a487d480c3099418387450f6e07640c7815a801f18340208419071605a4007841908aa017430a806080e703ac0d0406180c207e2007c45500ba0a740588615001e07e44558963011648bc4c5400f8c2a07e404585330faa201c3938073001d02c630a889b0162178c39786c1117e26f423189ee82d30004020839d04ca052c85d830704521edc0adc2a902ad004622a801082b31b941f3414b84ca1d1202dc05b10a105263ff825f1029051e41f88511d86211a08cc80d0fe609543f740418c2a0102063c9a104ae22f2058c2631f0901060fc860d0082219c020841908aa0174030c00113da26ec507897705e6145c2998061134203ac38c819f117901863108fcd140e241c0cd80b080831834020841910a2010420c8061107e21a441382ff018e03be40a85a50d6a2022063c533104e006403288350e821ffa030c04110d2018402dc42f108d0106306805b0832115402e83730002006402089ee816309d490a4041887a0104000405b8c1a106422a805d087a0dcc000801900b626f4020c2ff213601940588f1700810196124826501dd016e00083730032016c03280b10e4e01ce21e83af213601ca058d0810117098c12d889480e708c417985150b9611547a38ea300821fb42198a0913461b8c8cb91d9034606941b740418eb20102032c2491f9a09940ec850f00420afc256405b8002003c02d80e501d609244d14061907e003c434405b85e6101436e87312102098c45f4057906a09c441340419e6e42ac4b840159f6e25341474013828e3092007cf1f1db23c42006c2cf0575002629086c88007003c00a800900822e2c001860b119a06f43ac8b5280070034146801300122c2400190e48027003400480608007000c16b800d001200a42c684ff090e122430b856105160a145908b530c0a2cfc1de811904c2004c53b90f70c6d0106004800f001a166c24384891d560bc47549163032201844668623050a0c8c59f820d1c1207143ff400d801e0054004800300520a7455f800d0ea603740208b8b05ae015c1828a7b05da089c86883af00b22a6c0b7805b14ee00cc05f8f910a99016e1d78009000602c48aa8b6880af003c02b827d00de002451a80570006003c3a980dd00822e2c16b8abf001a00540148487091a2c2402d90d71642032c570818502d62bd42a3803509a6125c59f405b8012000c14e893d0969015e004800f0ea600245b980dd00822afc00a8003027e0eec1de8b6900ae0c240378a3480af000c149800916e62e2c16b800d090e1224271829f0d361b141aa404180122afc0068003053a121c2448eab09aa0bc4754854722c6218c0b781911642032c02b821f0081015e004800305960b4c5b4833916e501060048af5006a) (ReplayFast.packedGroup 6 0x2cdc22b82d9008e120c8d483b12199006e08e8a8b00a6020408b8aad01f6006c57e8025166201ec0918b4108b62e42029c399149500960128b3700870e4459e402585ce014c02180251496034402c404380862d1c16e801b15fa060408b8aad01a6015619c8b2e8087045c556801b15fa284c021805515ca02fc59780c501a605fc0bc8b11159e035409b849b0f0604ec04840c59426120401280270fba03145258acf0966007c0d191a481a700dc03b8047090612047ab86190cb21ac415c83af2182292c061c0c3113103160138023159e0c6c51240bf852a0cdc83280c480ab05cc02a404380362bf408b8aad00ee011c5098049059e2cbc14a8335066e41945a08459018a2b9402180be818b45dc09e833101c502fe24284810189014e00d8afd022e2ab4029816f017e2d1c13e805515c903160b181bf164d02fe0b78077008e121423f805515ca06240c28b11159e05c437f86ab0cba195c0a682930251015603b8047090a12040918b41164e11640df816300871994096401b890a120400d82e700aa2c440218aad01a61db4349897302de2d1c57280bf166e05c437e862902ca085c59340bf817e11e2021c01b00aa2c4402190c11496030c0628b3704a228840b7818d15162b3c8a69037036d031600d8b3d07ba0c5c007875a8087006c02a8b11017e2cdc0218455167a0c5c3ad40bf81ae0944349816f031a2d1c05f8ace80ab064c0f3404380360ebc021805505ba2d1c05a869280ab011c1f1404387ba006c1738107018a0ebc02386d10d961b3432f86a90d62195c0b88b4700860114097404394960314093801b0906120402a82b9008601c459781b7144a0a5418d8ace820f0ebc02380d1244e1a4c02c8b11168e05bc0c68acf017e2cdc16e815902e1031600d82e70186292c06892270d262c441cc8b47166e05c48bd86a48187041c512808da23a2cf200dcb31022e2ab403c80c3166e0b6422e801b075e011c7c44055966e2ab40238f7c803743045258117155a2cc40618b3708ba0b6403c828916222c9c00d80b900aa090c0918b2f04c20a5401ac24b0f6e1f6a00dc025003602343848a8b15ca03ec01a81751455030e08b8aad05122c4459880d705d2030c0ca8b468187035c03c80c3159e063402c40c38306009c0628a2121822a2c52581b7206e1a5a05fc027090211fc05f80c501861ada121cb371662117403c8123023a2d0454583b101f612720f9c0010939079e1738558836f121423f81f3029905c6240847f03060b74266415f890611fc15040c5878a2cbc01b8047017e0b448c040bf890612041d783c5165e0b4415c404782be2ab405f8a67018a292c04280cd166e011c241848108fe430482283af07322cbc8a98b2a82bf0a2c58880c1022e299a0a8c5b3094205443284103846209a2015c15f082a040c0158267211e1844309813f03f214cc0b889e1136a10ac2fb84ed10b905c6015861103f2144c20a85330c2604fc0af810304ce423c23f81b7085617dc39e86c10da605c4271824308621abc92581ab23dd06de4b189e50986230c47a4171827e421c4aa89b7118623a20afc15f0ba616ac1b985c700c2079c90b415f84ce42ec3db815f048e1644151415f8c1205c400082530c2609bc0728267211e18443098415027e00040af885082e316b4124802b04ce42ec0b880871f9a143c0db417183c2099c777922502e106de010839d058212b2015c267211e184420a830b005606dc21582e503a616d417580e502bf057c36e873f1e2207e2175c2671fea0c2a0dbc613027d00ae309813f0c2207e445582670a52423c2d584150a66146447a802b135a21440ce924b069a018c38986bf0cd60c3480881b685cb0c2c13387c100ca0aa417f42a79e6e217a151c54324ed09de2bb840084df0004326425181ae1a42127c9691c6d02ee05d89f704dd02ee1758cdc8027004c0808219017507164b48e3a837306e4740845d1cf506e622c863a831739e44698db682bf43b420282f3134d00b66c8802d1b1505160008011064a11a42d640118882004201ec521007a2022073d00d05e23ccc0c58373246e035c02c40b181f20492047ce3d1c86115c723408b84a2291a002c609000900b622d802c80db494c2f040178b661dac03040058c1a04fc30581f9089a114c90285832402023c002806d0116268400b82631069005e4cd81cd0a6a16fc00b84c104ee0d241a6814512f9022e002806d01ce096404582a30de9022e229844d240248142c182590a6a14642da860b016225c439788270cda022c19191e5098213141a4895512de0516811852c81cf182c9008005011e051412b886680db001428c844d08a648142da858f2402182c047890711c623b446b890109ae057c12c872f0e4e1bec3698ed100da1bcc260825101ca3c0c93980e711d10016002887280db14c425587a50a960ad403688e882bf145483b880881cf1c1447a4005800a2232058c51520ee209a045c6fb0da612ac3d2854b056a2554036c3490a5900163ff92050b1e023c002902f01ca22f428a88950f021c02002c8bd000211340028453240a1644900808f0a2a02c4280806d0116025c14580e71ddd022e047808a8163093c2f19253112901b60008453240a1644900844d0c1a023c2ea850102be02c40008eef045608a40b5805900da0d7421282e482bf)))) (q (q (ReplayFast.packedGroup 6 0x29441e881d923823caa049cec501050136305804d0c2202f402e404d851a185417d802f050618f42b4828903aa236c03580dd14a20eb43bc804b095e037477281d90cc207fa017c1d5005e18440268283051218542b284251e061ee4000404d80d600bc1468093051a02cc84e80010bae03cc02640bd87de0fb41d6404d85060a24026409385060ada017c0010126092405e8455001e091401740bd8c2215a4049828d016601ac1ce80bd082e0c0421240bd8a4e481a049c06b072a003c05e85d30bae1094000839d014e0bf4049404d851a0b342aa804c817b021c14182890aaa15942af8001009a078477b820d02a21f7a026c141009a038a059c23b05f502b609c925f004229a4043824881570e0c058409f837236d42fa8db8813b0a1428089fe811b07e41a6883e806b00d4042c00510d100d641387ff010a202479d873d0e721b4c30d8fd310ba3c0c2608035065e0c12042c42310cd020613881dd0b7615e203fc5b9038501f616280e7234d01ee41c882b07ae218203cc381053501de18988c8809716bc0254075885603aa02dc3ef00b5019e3c191ae80ab11bc007405386fe0a6a027c94f04ae223a025c2af09a21282024c4f301ea00aa023c5b3115e0fb4155896d1de900de0278054806716241954023928a219a008c06b002200cc69c8047000229441028d4d0196082469e817b179a01c40f6802304461a2432b812d08aa00dc0568d64806f34e454e842708b204946b18085235a0272011c03314a200040088d39008e08146a682091a7a05ec1008bcd00e216cc0118d5901962a7410c8cd1024643040a380791aca0ebc6af8d63006e116439540338022045c6ac8cd10066086402540338002011c06c811b0022359408b804b19a200cc0f68bcd0046030402483b70766357c6b183390ef20e646b0816f1aba01d4190404999a235640f68221018202cc325868d1dc6088c8998d490092061c6a0404b85163532024c17502f635040338d3c808b11f40018346804f0bc40c88058802301141428047008a012c8658205040208242d9801110da012402991dd004e01e40dd8077019e43041d781471b860a0c01b82cf0ee60f9203cd0cb004a430203bc0fd0096011c4368123008a432c1048053004e08148ee8011009208042d981bb10d60a0c0658773025a195c366870b0d4a30bc13c81471dbd017e22a80ad10d50126024828123b9012e0228281008a0a1402581eb05060db48ee82930f3101260bd806700a501165288117000207b40248011030e0112024c28b14a10046008828b0002004408b805f03da0a34022c2db009201140828a6f1cc1015602a8e0c80bf0a140084055809e344c10d8e4e802300040238a5100aa08148ee8011042e07aa008c055008e0004528820900a608148ee817b040221b40f680110096017c01281bb019e088c34286870c52197409a902505060db40d7830880bf430402340118156049405683250206004202ac3591b01014e6ba80fd17d9012e5dc80fd19c901265dc81051a19011e0508047050a06d414c81051749011e62e8bcd0132017c08681b5050a0282022cbb918062f346118799181d010e6758df1076a37b2020c82510561fc429b8008806b0ac4120852b0b5e0ac485b8f03006a14ac158806b240d00d617784dc804b0f1c077401b803e056a006c01b14ce0114525807f004a2cdc240800d165e0ce401a8b37004b00940218b2a806b2cc40128b2b006a0104525403580922d0402380491682006c53382d90906120410780348093006c2ad8a66808f006c53383b5006901160128b2b00830e7459e402588fe120c01282a105a60b2c02a8b30804b1ab434d86670caa009455680410592012402282d505a60b5c59b8b31168e030c525801b14ce121424080dd1566218c58883d915c901060208b37008e014c525404780521a8c0208b370d4e190c0238025155a01c403c8a25011a2cc2023c01b14ce00cc023804b164e006c533913700fe1d2c10e8b1115ca1d7c6d88b4702fa2b3a020c025155a0f7459e800f00822d0422c813e8083009455686a70082048454540418c86006c533854d08960ed45a0803586822cba012c6a30c82006c5338025149640ec14980bc804b01dc012811b1681009635386430036299c1d9801b14ce011c1458b1101660864593401b822e009400d804108aa2ab422d845916622cdc176823480370104556801b1656120c240847f075e02dc03d8b4108b22cdc822803480f701ec5258aad00362cac023847f023e0f2c5458b2f010203ec04f407b80362cac241848108fe43041d7807b16820f041e58b37165e0b548a9407b80822ab422c8077966e014e1ca8b3c8083010408e8a8a8083006c5958053166e0b5455680411496057c828905c8083006c5958053166e0b54023848121820ebc03b8b2f219a010203bd0c1155a01ec03b807915fa2cc4170810680f743041e483cf075e006c5958053166e0b5455680471426121423f81f303da16cc0e48147159e07f4588817b0cb604b2029c0d700a645b45458aad2182292c07d80b900fa006c595807b165e0b8c1fc8231167901ee023847f013d014e00d8b2b0906120423f83af078a00d659782cb22a5006e00d802582462d0200dc11700a62cbc0128b3100362cdc22b842704c20a5416f8035164d014e0128b310036) (q (ReplayFast.packedGroup 6 0x14141a4807081330004002854704ca214c0238231097d016600281030132151c023823100b2214c73040598002078471087e303ae032c02c40998002098c06380a50132427412482751e763f3405f80e50e7a141433a80fd0e0602e42e3890d0191040e0028547028a011a07ec5190cea057438180b88193211c00280c901fa1ce430d9021114503f60ef89d681f73cb430d857081ef3ea47dc402788f6001423c802707120a3406c8395120a011c129813f07ba049c3c2918b0c9a11843738ea310d217dc079c53b1011009e1ca8026811b10642108455011a0172049c379056620c2010c0210125008e010802281df008420b40c78042031a075c0210231039e010823880bb008402e4077804201da06bc021065903360108866819300844ea40c58042219205fc02113d902e60108a06814b00844bb409d8042241a04cc021141d0256010826c81230084212408f91d6102404b401585de0052046c021084a0fac007407d81b202e203dc021134901d605f81ee80e7008400289a4805b257c2148966805700b40158459049d01c6227821e80af035c048404f84e246fc75c86ec80930014023c0210c2d00e60108035084900ae0e28d90805304345ef4021a47600e4014802b0042015a01cc021124500a6304802110d200ac010802910a218440fc8613027e10ac93c87391d6e0084499878a805318440fc85330c2604fc28b834d007210ac3c680c505e61ba431886dd0d8600a416b8fbf05ea0c3c200845f1d921b4c2bd8071019a492c357818103561dd41f2403990a20086309813f0072011c024923b005600844d6807512f9008691d8049007218440fc8613027e01cc010842b09d90086024923b008e0a4c163826b0042013c4554073827e3c742fd927a809f018c12b806f18290126304804905260b1c14b8852809300ac023861103f200e4309813f009e10ac024834d09da3c447a285770e462232027c03925020082024c27b12f9011e1498931058d00e614982c7126218244de803913de10544d1804700e622fa023c6090c2207e429a8908807318244de841513460a4c163826b00de22fc12b8063083e306a010c02b1315001e227828d0266045c1428007000a008403e908f0002202416386170736193c30082b509821edc11788670072052429d8f1b0df21ce411b899a80733c3c03d4021822e01f40028007058e00041458285026600e42ce90bb004210940b68037104d00e6404813f045e20fc01c88670c2202340fc8517008e1c4475182a710d1011e0fc85350a9e07343ff40398b4a3c1439386b91d4620e479d881a80433c940154007800a008414282bb00560084308800703f1009e0898010800f001c1428021211e18440f6828b075e045c099828d026201bc2278889004e082c777804700b20d9c6d8816f032200e409f888d13fe0d3444e40398072095c4be8063047a2e8c6108c0b0d1e2ed201cc08f00721e74031895112a610ac4ac4027850a00840938133211e001c227888900de02640138049137a00843088095069a22fc0f6828b050a0ebc08b828d024e018c047804f04ae263c8f786c10dd611941ee807d07a60ce404e408f982a2ebc60480c117ed012641488b3108226544b5810f03ba095c0cf8494804f04cc09f8131051a04cc08b8285051600843088007004e113c44481ed009201f40478501006e258a047c34d1112423c1b9839507aa0f4c79581611daa27fc4b1404986e60ebc21580e709da0e547a28f5d246625c2013d08f089e22242e981ed075e26b409f842b01ce17ac1ca91a7057a016401381a902d1001e1428021211e0a2c08b8133026216c4024806f089e1ffc30881f9027e423c04685b106e6174c14680071312023c8ab80ef03920584473884c811f1ffc0fc85c721c613541178809039a38b2003c5b1027e423c1b981ed072a0e741ea83d324663cac2d4816103ee438c778800713fe22a44e4808f1cae3a543a481cf0f0d0086227811305160a1408b80211dde16440f181e50191008608b828b050a04c40108155014a0324013c1e312c90086098828d022e04cc30b858b050a0a2c79580271fea008492f8f2b0b1e162c30b85b3037a03ac1e981a1084a25b41d140eb87864a52013c4fb0a1e05a40b583d3004e1aca010cec100421bbc08b81c08043045c1bd85d700420f6c15f801680430a1414580f30b223cac777814f00420e0c1ce82fe81cf349c7418e5b1c8a030610c80c10695033e1198834815b0d2431f845b08ae31ca053c5510aae038a025c1530096016200dc60b014e07842a9856300360a2c77b820d015a074c6d885c9058212f200dd0b30c16033c30a80a7010615742b1861103c208ac11483651dee3fd485d842501ee006c1b1821281bb006c01040d5845608a402c40a79dee1edc7fa80cf014e044408a81fa814f069c1bf850f0f6e25ec05383ad2092016200dc01b2005029e11580a70e89034e28781a7095903460cb83b8819f3bdc3db850f019e0e6419c851a819f0bb40f08eef042603840c780588197064c3c740b981ba020a029c0210172051c02940c585e60d348fd82f481870744149827e817f07c46f081f51c95024e118861681130224123404d8a4e0ca2017c001051a00bc14186150c160bec026809301060dcc31e828903aa16cc05387771f860eb403788f7055e) (ReplayFast.packedGroup 6 0x18d40f680a700f2059c454800b0202116c013823f14323f52013c1ed059236bc1698fb919be31b43478d96802b008c84e8039083a0e441c98009072a102c206813f000a175c1618045001e009c140806f002a07b41a980a700f201a4019800b1e322a12005c12b06920c7c31a803b08b621140cc801300160b4c867403b8692013c05d8a19229100561e383c500760052019c3af0202116c6ca80c31b061f441e381ad0521009e84e8039004e0bfc534402780720fb406a4007800e009a018c00908220002011c0050012008c2218026804701ec05940158bae102c00b400d80620054124800c802b42ec0118033002a1edc07a80090002011c0f08fcd138e003c00d806b054a024441681bf1c0e0c240858d80808f00cc0394023851600cc0028009000201ec0114033806200143db80090002092408e80010b66115402e83eb011a3d943f0403184ca00360008009819a00c4064808501a604fc00480f300a10026019800d001e00c400480850be6168c023885d003603440e940338e72186c7fe87fe806300cc06b80850292034c09f842b00620b1c124880901ca14ec2b7403180c6035c04281490b4a034c09f862f08563ab41ff80f30061035e0198f2510a100ce042883500661ffa069c0e9001b00343ff406384be1ffa021c063035e010c4d340d180e21722067c30101c5031605d845b13fd030e63380c319b10256118801080c3024420585d700c101fe07480b680db08c40504039812a03ac0008835058e00e409f860d01d2033434a87271da21ffc11790848073001400080cd000220d403682c70f92169406281db08aa01fc410842b007239b203fc83500120dec81780e500fe1ffa036c2c7000220ac2d2883500da2022062c001089e0022011c02303f1006e00d81f8814f029c0fc404d809a07e2059c0b303f102fe12a81f8801f003c0fc40bda52a07e205cc0e703f102de17d81f8816b1e140fc40a98efa07e2052c36303f1027614381f8813306f40fc408b925a07e2044c36503f100d601a81f881070e6c0fc4081899e07e203ed18903f101e625081f880eb16040fc40718a7a07e2032d23503f1016e0d081f880b3158c0fc40578aba07e2029c55303f1012e1b081f88093182c0fc40478b4a0b1a00ac047002a182c48440479012000404e8015052e0924072861510e623d409f902108563d32011c26503c23f34007801b0efa034485d814b051e083406c804b02ad005614e8809008e001c13290bb1f9a01240a287b706fa16cc0f087650a0a1f044e38327000a016c1f5808d04c20ddc829802300de0054328808a808f2024002805d08aa0122020c30100b100f614b80648037099400d403b860601e201ac597036100ce12c803c806310ac7f780fb0e4e1ce47a382770bed00be31f80ad197e11646384021841a18e4248845900421d3c1ab4023853e0e940bb80a8801f0a0c018800f051a008c1d680b5088d008e018800f051a111c0078023051a185405b8123045a42cc01790bb008d00be1468023045a42cc00780bd005e04fa018c00f017a008c146811d0242469c19c82bf0f6e15d4017c0eb012d003e017828d0012182c0198031001e1854041400f805e003c01d4031806600c4011802f001242ec8d882c704b600d403a803b81ea00e201ac1d522f100ce018802f0012091c01d8f07006a00ca01dc02f0012091c2c885890062008c85d91b10bb20b1c0ea828d22f2096c02b812500ea112401c4033805e002485d824703d2008c10180311e0e00cc007803900761d6c2574031805e00240188087011100c601780230012185430580a900fa167401c4023805e075414485650abe008c00490bb04921d140f0808701ba0832011c0230abe159414481d52176092421a8745010e03747954023805e202430a813f017a15942aa860b0ad20a240ea81cb106a014c0388eef02ce191c06680230b2212ec020808100622182038c02f101202f4146839d126a09cc4344053906a16cc7e1803500de20fc11780231cb9011e29f8070804f009c004847b209e0a1417182e90f8242ec42c4027804e11ec14580df000216cc023904f0c92241415682850f71011e000802708f60a2c82782e9008e0e140488113205d011e1a883a68057034c77b40218056363c0fe85b315520084301838d00c100ae6c78bd51b0a081c6b481b3008e008417d87fe80432f546c282071ad206cc44681fd0b66036c04c8087072a003c1ce805301ae00ac05290430ac6150401040a5894a129a029c5b31b0e2aa485d8ef7062a143c6bb8053043a335a04ccd851b0e03fc6968ff5019d01fe12c879280130024423404f863a00ec774400981321ffc004800d0189002602780850ffe20d412c8009086e213c217807e8013021441a88c5009e14cc3a08009014a093440e40a5809e02142998005251a10dc3fd40998c2a013e3ff8835004620d409f800510d210b4027882680b303bc209400d801a001440480590e7a19d4434819d104e09d40e340599fe621a2022c5470041003608180050a32151c00085b300b20734484809d11ae14cc131907d0e821cbc47185d904ca42740f08fcd001a011c47a819b0a0a143c118845502661abc17b804506be23a202cc001000a14642a3809900b2242404e88d70a6641f43a080470e5e238c22a86d321763f343e0805d0a9e))) (q (q (ReplayFast.packedGroup 5 0x1ac0108281023a0ebc011c041004e003c01c81ed001603e40438cb312b6008c1b5402180320bb401c8041002200ec1fc8227045600b200cc039007616cc005802124ca03e40438029068a024418b80188043010400880210bae009c0148eeb005f014c02b80ce8053007c020801100510086020801f004200a6429809e8043010400a801f0016047401c8281004e01ac2eb800f0b66015c02c8339005a012c01a91a7006208240d2803700be224c021888c803f00ec09f4015805e01bc01780270082002c074813f016e011400f8015010e008408e80aa8043009c0078041051e002c01c802f01d204fc022801511c21bdc02480b7012210341ca85d7013200843e8809e802b009c05b800b145e0424048840d0bae026400a800708ae116c0568029011d007e0138045008203a405b813f0092002c93285d7003e1ec4517840d01321f4403b801504c6001c04b401f801649942eb803903c6007c0228041004e003c07480b7027e0a3c1159049005e16cc37b83750286005c023840f09f6140c027808b073201f402c88da809f009c05b8375081e002c8cc806704ba02d2023c045004e010400592650bae03a409f840d072a0264063808e808b0104013800f009200e407480b7027e0a3c824800b0352007c0f19265027a04e41a18849072a00843e880a5013d00be01380410072003c005828f209208ac0748089027e02dc022804701f2021c035821520c2042400a839108ae116c04b8029005d011e01380410072003c07480b7027e4124147822b011203b402d4045804e010407480b71e290106089800a807f00040a58027009200ec09f800f001600743b582111b62027436c88430f2a028c0c5402d80160d4c01d813f023a01ac2d9802700a6015c199833901c600d4041858b0b2a175c108806107b636c436c8b55006e237c0164031804e0f4c03a85c88023009c03f400b80160a14008400b80d600fc050803100aa002c0088027006201640324031804e00fc05080b306f200c409f8093000e0272018c03f00d900460238001004e013c01f804500760a2c77780310b2e0104008404f804e02fa023c047007e0004124828b050a08947774047808a0a040008249007e0d4a022c8dd007f0044118803e8083016c048403f8022009c0358e9f017100ee0748027804e0254039402780e6183422a802700b900ce0659048804f047403983eb00e604cc21d803f04c1008e0608832802b0f7c04d400b9d3e0242003c007004610740208023027e1074002840d072a0e4c1c88015116201ec5108649213a175c1a480270256002a013c0e10ef202f2005c03900120d4c1a4800f063e) (ReplayFast.packedGroup 3 0x5c1c181e3050200741088139005d00767628226802f002c00c83950026103400380150bae00e4013809905020d4a003c027008200ec00c80130022003c00b80b51e1a001c1ca806b10a60c6200bc0410022007c00b88530315005e00c8027002e002c00985d7007210341ca8353014d005e1408014802700541408039001600743b58017003200e40208011075e007c01080ed004e16cc0058025016201ac011808707220844040803f018a004a00bc015050200640058a2100720104008801f004203b4932801d0076009c007864901621dac8af8017010e08442e4807102ad008600c803b004e01ac04e80150016)) (q (ReplayFast.packedGroup 2 0x3f3401987610a1e02a40098003002a3d9414a809100d6013200ac0070082009c132800b000a03c401e81e10066006c0078fcd01520034008828f21761d842878013015e000e85481e10b66176400190f3055200aa009c0410076017407b809e800f009c0248015008200e4013803b0022006400985d7000e) (ReplayFast.packedGroup 1 0x24000800703c216cc020800b004e003c002800d04ca006c008803b0ede03c401e90bb051e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24372 : (runProg 6 (evenMask 217) (s24372,get4 s24372 0) p24372).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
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
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h60 h64 h71 h78 h79 h86 h91 h95 h96 h103 h106 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u7 := (R u71 Z281 71)
  have u72 := (R u103 (R u79 (R u71 Z316 71) 79) 103)
  have u69 := (R u103 (R u79 (R u71 Z322 71) 79) 103)
  have u87 := (R u103 (R u79 (R u71 Z327 71) 79) 103)
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s24372 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4766 u78 78) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1320,(R (R Z5860 u60 60) u124 124),Z1320,Z1320⟩,⟨(R Z2316 u46 46),Z6824,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u128 Z3242 128),(R Z7584 u46 46),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5084 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z6238,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7100,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3568,(R Z7788 u95 95),Z3568,Z3568⟩⟩,⟨⟨Z657,(R (R (R Z5304 u60 60) u87 87) u124 124),Z657,Z657⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6462,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2743 117),Z7232,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3795⟩,⟨⟨(R u4 Z989 4),Z5552,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u121 Z2126 121),Z6678,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2929 57),(R Z7419 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4239 u87 87)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4805 u78 78) u91 91),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1394,Z5982,Z1394,Z1394⟩,⟨(R u106 Z2385 106),(R Z6850 u95 95),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3351,(R Z7648 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R Z464 u42 42),(R Z5158 u86 86),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1736 u42 42),Z6286,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2607,Z7125,Z2607,Z2607⟩,Z3611⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z5360 u60 60) u124 124),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1966,(R Z6518 u46 46),Z1966,Z1966⟩,⟨(R u53 Z2762 53),Z7280,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3861⟩,⟨⟨(R u53 Z1038 53),(R (R Z5584 u60 60) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u106 Z2182 106),Z6740,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2946,Z7442,Z2946,Z2946⟩,(R Z4355 u91 91)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4868 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1479,Z6110,Z1479,Z1479⟩,⟨(R u79 Z2437 79),Z7042,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3420,Z7679,Z3420,Z3420⟩⟩,⟨⟨(R u4 Z554 4),(R Z5192 u86 86),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u103 Z1803 103),(R Z6336 u46 46),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2666,(R Z7159 u46 46),Z2666,Z2666⟩,Z3675⟩,⟨⟨(R u65 Z854 65),(R (R Z5416 u60 60) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u103 (R u71 Z2021 71) 103),Z6557,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R u117 Z2843 117),(R Z7328 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3886⟩,⟨⟨Z1138,(R (R Z5793 u60 60) u124 124),Z1138,Z1138⟩,⟨Z2222,Z6766,Z2222,Z2222⟩,⟨(R u57 Z3015 57),Z7468,(R u57 Z3015 57),(R u57 Z3015 57)⟩,Z4607⟩⟩,⟨⟨⟨Z243,(R Z4897 u78 78),Z243,Z243⟩,⟨Z1519,Z6182,Z1519,Z1519⟩,⟨(R (R Z2477 u46 46) u64 64),Z7068,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3498,(R (R Z7737 u46 46) u95 95),Z3498,Z3498⟩⟩,⟨⟨(R u68 Z592 68),(R Z5228 u87 87),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u68 Z1851 68),Z6402,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2721 53),Z7196,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3750⟩,⟨⟨Z938,(R Z5481 u91 91),Z938,Z938⟩,⟨(R u103 Z2059 103),Z6618,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2901,(R Z7384 u46 46),Z2901,Z2901⟩,(R (R Z4122 u86 86) u87 87)⟩,⟨⟨(R u121 Z1268 121),(R (R Z5825 u60 60) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2249,(R Z6789 u46 46),Z2249,Z2249⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7518 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩,(R (R Z4710 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R (R Z4781 u60 60) u78 78) u87 87) u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1331,(R (R Z5867 u60 60) u124 124),Z1331,Z1331⟩,⟨Z2325,Z6829,Z2325,Z2325⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7594,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5088 u86 86) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6252,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7107,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3583,Z7806,Z3583,Z3583⟩⟩,⟨⟨Z664,(R (R (R Z5311 u60 60) u87 87) u124 124),Z664,Z664⟩,⟨Z1937,(R Z6478 u46 46),Z1937,Z1937⟩,⟨(R u117 Z2748 117),(R Z7244 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3803⟩,⟨⟨(R u68 Z1004 68),Z5559,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u106 Z2166 106),(R Z6692 u46 46),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2934 121),Z7426,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4251 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4811 u78 78) u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u96 Z1431 96),(R Z5994 u95 95),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2402,Z6857,Z2402,Z2402⟩,⟨Z3357,(R (R Z7656 u46 46) u95 95),Z3357,Z3357⟩⟩,⟨⟨(R Z487 u78 78),(R Z5165 u86 86),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u106 Z1746 106),Z6304,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2623,(R Z7133 u46 46),Z2623,Z2623⟩,Z3633⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z5388,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1973,(R Z6536 u95 95),Z1973,Z1973⟩,⟨(R u117 Z2784 117),Z7290,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3874⟩,⟨⟨(R (R (R Z1070 u69 69) u86 86) u87 87),Z5679,(R (R (R Z1070 u69 69) u86 86) u87 87),(R (R (R Z1070 u69 69) u86 86) u87 87)⟩,⟨(R u106 Z2186 106),Z6746,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2977 121),(R Z7449 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4406⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4874 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1497 u95 95),Z6126,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u103 (R u79 Z2442 79) 103),Z7048,(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨Z3427,(R Z7688 u95 95),Z3427,Z3427⟩⟩,⟨⟨(R u4 Z561 4),(R Z5201 u87 87),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1818,Z6350,Z1818,Z1818⟩,⟨Z2678,(R Z7167 u46 46),Z2678,Z2678⟩,Z3696⟩,⟨⟨Z882,(R Z5424 u91 91),Z882,Z882⟩,⟨Z2030,Z6562,Z2030,Z2030⟩,⟨Z2878,(R Z7339 u46 46),Z2878,Z2878⟩,(R (R Z3991 u78 78) u91 91)⟩,⟨⟨(R Z1155 u7 7),Z5802,(R Z1155 u7 7),(R Z1155 u7 7)⟩,⟨Z2230,(R Z6770 u95 95),Z2230,Z2230⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7475 u46 46),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩,(R (R Z4638 u60 60) u124 124)⟩⟩,⟨⟨⟨Z254,(R (R (R Z4902 u60 60) u78 78) u124 124),Z254,Z254⟩,⟨Z1533,Z6196,Z1533,Z1533⟩,⟨(R u128 Z2483 128),Z7072,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3527,(R Z7759 u46 46),Z3527,Z3527⟩⟩,⟨⟨Z608,(R (R (R Z5255 u60 60) u87 87) u124 124),Z608,Z608⟩,⟨(R u68 Z1859 68),(R Z6414 u95 95),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2728 53),Z7209,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3759⟩,⟨⟨(R (R Z967 u67 67) u91 91),(R (R (R Z5491 u60 60) u91 91) u124 124),(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,⟨(R u57 Z2095 57),(R Z6638 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z2905 128),Z7399,(R u128 Z2905 128),(R u128 Z2905 128)⟩,(R Z4143 u86 86)⟩,⟨⟨(R u121 Z1280 121),(R (R Z5832 u60 60) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2268 u42 42) u60 60),Z6796,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨(R u128 Z3197 128),Z7528,(R u128 Z3197 128),(R u128 Z3197 128)⟩,(R (R Z4725 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4792 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1338,Z5903,Z1338,Z1338⟩,⟨Z2344,Z6836,Z2344,Z2344⟩,⟨(R u128 (R u96 Z3305 96) 128),(R Z7619 u46 46),(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5108 u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1659,(R Z6260 u95 95),Z1659,Z1659⟩,⟨Z2581,Z7111,Z2581,Z2581⟩,⟨Z3591,(R Z7827 u46 46),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z732 79),(R (R (R Z5324 u60 60) u91 91) u124 124),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R Z1949 u46 46),Z6493,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2752 117),(R Z7260 u95 95),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3826⟩,⟨⟨(R u68 Z1012 68),(R (R Z5569 u60 60) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u106 Z2173 106),Z6732,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2938 121),Z7431,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4298⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4818 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1449,Z6010,Z1449,Z1449⟩,⟨(R (R Z2425 u15 15) u39 39),(R Z6870 u46 46),(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨Z3376,(R Z7663 u46 46),Z3376,Z3376⟩⟩,⟨⟨Z517,(R Z5176 u86 86),Z517,Z517⟩,⟨(R u106 Z1755 106),(R Z6314 u95 95),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2647,(R Z7139 u95 95),Z2647,Z2647⟩,Z3642⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z5396,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u103 Z2004 103),Z6545,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2807 53),Z7297,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3878⟩,⟨⟨Z1090,Z5692,Z1090,Z1090⟩,⟨Z2194,(R Z6755 u95 95),Z2194,Z2194⟩,⟨(R u121 Z2981 121),(R Z7454 u95 95),(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4482⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4880 u60 60) u78 78) u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1505,Z6138,Z1505,Z1505⟩,⟨(R u79 Z2446 79),Z7055,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3456,Z7706,Z3456,Z3456⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z5213 u87 87) u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u4 Z1828 4),Z6362,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2704,(R Z7184 u46 46),Z2704,Z2704⟩,Z3730⟩,⟨⟨Z899,(R Z5446 u91 91),Z899,Z899⟩,⟨(R Z2051 u39 39),(R Z6584 u95 95),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u128 Z2890 128),Z7356,(R u128 Z2890 128),(R u128 Z2890 128)⟩,(R Z4023 u78 78)⟩,⟨⟨(R Z1207 u32 32),(R (R Z5811 u60 60) u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2236,Z6779,Z2236,Z2236⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7481,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,Z4674⟩⟩,⟨⟨⟨(R u4 Z345 4),(R (R Z5059 u86 86) u87 87),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1566,Z6210,Z1566,Z1566⟩,⟨(R u128 Z2492 128),Z7076,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3538,Z7766,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z637 79),(R Z5284 u87 87),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u68 Z1864 68),Z6428,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2735 53),Z7219,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3775⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5500 u60 60) u91 91) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u57 Z2102 57),Z6656,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2917 57),Z7405,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4175 u86 86)⟩,⟨⟨Z1300,(R (R Z5840 u60 60) u124 124),Z1300,Z1300⟩,⟨Z2273,Z6804,Z2273,Z2273⟩,⟨Z3209,(R Z7557 u46 46),Z3209,Z3209⟩,(R (R (R Z4753 u78 78) u86 86) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4798 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1347,Z5966,Z1347,Z1347⟩,⟨(R u106 Z2375 106),Z6843,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3321,(R Z7639 u46 46),Z3321,Z3321⟩⟩,⟨⟨Z440,(R Z5114 u86 86),Z440,Z440⟩,⟨(R u65 Z1700 65),Z6274,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2599,Z7116,Z2599,Z2599⟩,⟨Z3596,(R Z7843 u46 46),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z738 79),(R (R Z5337 u60 60) u124 124),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1962,Z6506,Z1962,Z1962⟩,⟨(R u53 Z2757 53),(R Z7274 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3830⟩,⟨⟨Z1018,Z5576,Z1018,Z1018⟩,⟨(R u106 Z2177 106),Z6736,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2942 121),Z7438,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4313 u91 91)⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z4825 u78 78),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1470,Z6018,Z1470,Z1470⟩,⟨(R u79 Z2431 79),(R Z6878 u46 46),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3413,(R Z7674 u46 46),Z3413,Z3413⟩⟩,⟨⟨(R (R Z543 u67 67) u91 91),(R (R (R Z5187 u60 60) u86 86) u124 124),(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,⟨Z1789,Z6328,Z1789,Z1789⟩,⟨Z2660,Z7146,Z2660,Z2660⟩,Z3651⟩,⟨⟨(R u65 Z843 65),(R (R Z5405 u60 60) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 (R u71 Z2010 71) 103),Z6550,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨(R u53 Z2819 53),(R Z7303 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3882⟩,⟨⟨Z1100,(R (R Z5702 u60 60) u124 124),Z1100,Z1100⟩,⟨Z2216,(R Z6760 u46 46),Z2216,Z2216⟩,⟨(R u57 Z3011 57),(R Z7458 u95 95),(R u57 Z3011 57),(R u57 Z3011 57)⟩,Z4499⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u67 67) 68) u72 72),(R Z4887 u78 78),(R (R u68 (R Z174 u67 67) 68) u72 72),(R (R u68 (R Z174 u67 67) 68) u72 72)⟩,⟨Z1509,(R Z6154 u46 46),Z1509,Z1509⟩,⟨Z2461,(R Z7059 u95 95),Z2461,Z2461⟩,⟨Z3472,(R Z7723 u46 46),Z3472,Z3472⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z5220 u87 87) u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u4 Z1836 4),Z6382,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2715,Z7191,Z2715,Z2715⟩,Z3737⟩,⟨⟨Z914,(R Z5453 u91 91),Z914,Z914⟩,⟨(R Z2055 u39 39),Z6602,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2897,(R (R Z7366 u46 46) u95 95),Z2897,Z2897⟩,(R (R (R Z4038 u60 60) u78 78) u124 124)⟩,⟨⟨(R u57 Z1239 57),Z5816,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2240,Z6783,Z2240,Z2240⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7507,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩,(R (R Z4682 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z352 4),(R Z5074 u86 86),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1576 u15 15) u32 32),Z6222,(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2498,Z7080,Z2498,Z2498⟩,⟨Z3547,(R (R Z7783 u46 46) u95 95),Z3547,Z3547⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R (R (R Z5295 u60 60) u87 87) u124 124),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6442,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2739 117),(R Z7223 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3787⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5507 u60 60) u91 91) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6664,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2922 57),Z7412,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4198 u87 87)⟩,⟨⟨Z1313,(R (R Z5850 u60 60) u124 124),Z1313,Z1313⟩,⟨(R Z2293 u124 124),(R Z6820 u95 95),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3233 u64 64),Z7575,(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R (R Z4761 u78 78) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4767 u78 78) u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1322,(R (R Z5861 u60 60) u124 124),Z1322,Z1322⟩,⟨(R Z2318 u46 46),(R Z6825 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u128 Z3243 128),Z7586,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5085 u60 60) u86 86) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z6242,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7101,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3575,(R (R Z7791 u46 46) u95 95),Z3575,Z3575⟩⟩,⟨⟨Z658,(R Z5306 u87 87),Z658,Z658⟩,⟨(R u117 Z1914 117),Z6466,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2744 117),Z7235,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3797⟩,⟨⟨(R u4 Z990 4),Z5555,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u121 Z2128 121),Z6680,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2930 121),Z7423,(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R (R Z4241 u60 60) u87 87) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4806 u78 78) u91 91),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1415 u32 32),Z5986,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u106 Z2391 106),(R (R Z6852 u46 46) u95 95),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3352,Z7649,Z3352,Z3352⟩⟩,⟨⟨(R Z466 u42 42),(R (R (R Z5162 u60 60) u86 86) u124 124),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R Z1738 u42 42),Z6294,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2608,(R Z7128 u95 95),Z2608,Z2608⟩,Z3613⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5382,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1968,Z6524,Z1968,Z1968⟩,⟨(R u53 Z2763 53),Z7281,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3866⟩,⟨⟨(R u53 Z1041 53),(R (R Z5585 u60 60) u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u106 Z2183 106),Z6742,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2951 57),(R Z7444 u95 95),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R (R (R Z4358 u60 60) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4869 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1481,Z6114,Z1481,Z1481⟩,⟨(R u103 Z2438 103),Z7043,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3422,Z7680,Z3422,Z3422⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z5193 u87 87) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1805,Z6338,Z1805,Z1805⟩,⟨Z2667,Z7160,Z2667,Z2667⟩,Z3677⟩,⟨⟨Z859,Z5417,Z859,Z859⟩,⟨(R u103 (R u71 Z2022 71) 103),Z6558,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7333,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,(R (R Z3978 u78 78) u86 86)⟩,⟨⟨Z1151,Z5795,Z1151,Z1151⟩,⟨Z2223,Z6767,Z2223,Z2223⟩,⟨(R u121 Z3036 121),(R Z7470 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩,(R (R Z4609 u60 60) u124 124)⟩⟩,⟨⟨⟨Z248,(R (R (R Z4898 u60 60) u78 78) u124 124),Z248,Z248⟩,⟨Z1520,Z6186,Z1520,Z1520⟩,⟨(R (R Z2478 u46 46) u64 64),Z7069,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3501,Z7754,Z3501,Z3501⟩⟩,⟨⟨Z595,(R (R (R Z5232 u60 60) u87 87) u124 124),Z595,Z595⟩,⟨(R u68 Z1853 68),Z6406,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2722 53),Z7197,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3753⟩,⟨⟨Z940,(R (R (R Z5485 u60 60) u91 91) u124 124),Z940,Z940⟩,⟨(R u103 Z2062 103),Z6622,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u128 Z2902 128),(R Z7388 u46 46),(R u128 Z2902 128),(R u128 Z2902 128)⟩,(R Z4126 u86 86)⟩,⟨⟨(R u121 Z1270 121),Z5827,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2264 u42 42),Z6790,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7522 u95 95),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩,Z4719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4783 u78 78) u87 87),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1335,(R (R Z5869 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2328,Z6833,Z2328,Z2328⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z7599 u95 95),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5090 u86 86) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6253,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7108,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3585,Z7810,Z3585,Z3585⟩⟩,⟨⟨Z666,(R Z5312 u87 87),Z666,Z666⟩,⟨(R Z1945 u46 46),Z6482,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2749 117),(R Z7248 u95 95),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3806⟩,⟨⟨(R u68 Z1006 68),(R (R Z5563 u60 60) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u106 Z2167 106),(R Z6694 u46 46),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2935 121),Z7428,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4812 u78 78) u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u96 Z1432 96),Z5998,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2404,Z6860,Z2404,Z2404⟩,⟨Z3359,(R Z7657 u95 95),Z3359,Z3359⟩⟩,⟨⟨Z493,(R (R (R Z5169 u60 60) u86 86) u124 124),Z493,Z493⟩,⟨(R u106 Z1749 106),Z6306,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2634,Z7134,Z2634,Z2634⟩,Z3635⟩,⟨⟨(R Z780 u15 15),Z5389,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1974,Z6537,Z1974,Z1974⟩,⟨(R u117 Z2785 117),Z7294,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3875⟩,⟨⟨Z1079,Z5680,Z1079,Z1079⟩,⟨(R u106 Z2187 106),Z6751,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7450,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩,(R (R Z4409 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4875 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1498,Z6129,Z1498,Z1498⟩,⟨(R u79 Z2443 79),(R Z7049 u46 46),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3428,(R Z7693 u46 46),Z3428,Z3428⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5205 u60 60) u87 87) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u4 Z1822 4),Z6354,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2679,Z7170,Z2679,Z2679⟩,Z3725⟩,⟨⟨Z885,(R (R (R Z5428 u60 60) u91 91) u124 124),Z885,Z885⟩,⟨Z2042,(R Z6570 u95 95),Z2042,Z2042⟩,⟨(R Z2880 u64 64),Z7341,(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z3994 u78 78)⟩,⟨⟨Z1182,(R (R Z5804 u60 60) u124 124),Z1182,Z1182⟩,⟨Z2233,Z6773,Z2233,Z2233⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7476,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,(R (R Z4639 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R (R (R Z275 u69 69) u72 72) u78 78) u86 86),(R Z4903 u78 78),(R (R (R (R Z275 u69 69) u72 72) u78 78) u86 86),(R (R (R (R Z275 u69 69) u72 72) u78 78) u86 86)⟩,⟨(R u96 Z1539 96),(R Z6200 u95 95),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2485,(R Z7073 u95 95),Z2485,Z2485⟩,⟨Z3528,Z7760,Z3528,Z3528⟩⟩,⟨⟨Z609,(R Z5257 u87 87),Z609,Z609⟩,⟨(R u68 Z1860 68),Z6418,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2729 53),(R Z7211 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3761⟩,⟨⟨(R (R (R Z968 u67 67) u87 87) u91 91),(R Z5493 u91 91),(R (R (R Z968 u67 67) u87 87) u91 91),(R (R (R Z968 u67 67) u87 87) u91 91)⟩,⟨(R u57 Z2097 57),Z6642,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2908,Z7400,Z2908,Z2908⟩,(R Z4166 u86 86)⟩,⟨⟨(R Z1282 u91 91),Z5834,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2269 106),Z6801,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u128 Z3198 128),(R Z7533 u95 95),(R u128 Z3198 128),(R u128 Z3198 128)⟩,(R (R Z4726 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4795 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1339,Z5914,Z1339,Z1339⟩,⟨Z2345,Z6837,Z2345,Z2345⟩,⟨(R u128 (R u96 Z3306 96) 128),(R Z7623 u46 46),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5111 u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1663 1),Z6262,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2582,Z7112,Z2582,Z2582⟩,⟨Z3593,(R Z7833 u46 46),Z3593,Z3593⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5332,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R Z1950 u46 46),Z6494,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2754 53),(R (R Z7261 u46 46) u95 95),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3827⟩,⟨⟨(R u68 Z1013 68),Z5570,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u106 Z2174 106),Z6733,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2939 121),Z7432,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4301 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4819 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1450,(R Z6013 u46 46),Z1450,Z1450⟩,⟨(R (R Z2426 u15 15) u39 39),Z6871,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3378,Z7664,Z3378,Z3378⟩⟩,⟨⟨(R Z518 u15 15),(R Z5177 u86 86),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1761,Z6318,Z1761,Z1761⟩,⟨Z2648,(R (R Z7141 u46 46) u95 95),Z2648,Z2648⟩,Z3644⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z5400 u60 60) u124 124),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u103 (R u71 Z2007 71) 103),Z6546,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R u53 Z2808 53),(R Z7298 u95 95),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3879⟩,⟨⟨Z1093,Z5694,Z1093,Z1093⟩,⟨Z2196,Z6757,Z2196,Z2196⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7455 u95 95),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩,Z4490⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4882 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1506,Z6142,Z1506,Z1506⟩,⟨(R u103 (R u79 Z2447 79) 103),Z7056,(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,⟨Z3469,Z7707,Z3469,Z3469⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z5214 u87 87) u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u4 Z1831 4),(R Z6366 u95 95),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2705,Z7188,Z2705,Z2705⟩,Z3732⟩,⟨⟨Z905,(R Z5447 u91 91),Z905,Z905⟩,⟨(R Z2052 u39 39),(R (R Z6586 u46 46) u95 95),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u128 Z2893 128),Z7357,(R u128 Z2893 128),(R u128 Z2893 128)⟩,(R Z4025 u78 78)⟩,⟨⟨(R Z1208 u32 32),Z5813,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2237,Z6780,Z2237,Z2237⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7483 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩,Z4678⟩⟩,⟨⟨⟨(R u4 Z346 4),(R (R (R (R Z5070 u60 60) u86 86) u87 87) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1568,Z6212,Z1568,Z1568⟩,⟨(R u128 Z2494 128),Z7077,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3539,(R Z7771 u95 95),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z638 79),(R Z5285 u87 87),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u53 Z1879 53),Z6430,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2736 53),Z7220,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3778⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5503 u60 60) u91 91) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6658 u46 46),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2918 57),Z7406,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R (R Z4178 u60 60) u86 86) u124 124)⟩,⟨⟨Z1302,Z5842,Z1302,Z1302⟩,⟨Z2275,(R Z6809 u95 95),Z2275,Z2275⟩,⟨Z3211,Z7567,Z3211,Z3211⟩,(R (R Z4754 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4799 u78 78) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1349,Z5970,Z1349,Z1349⟩,⟨Z2376,(R Z6844 u46 46),Z2376,Z2376⟩,⟨Z3331,Z7641,Z3331,Z3331⟩⟩,⟨⟨Z446,(R Z5134 u86 86),Z446,Z446⟩,⟨Z1706,(R Z6278 u46 46),Z1706,Z1706⟩,⟨Z2601,Z7122,Z2601,Z2601⟩,⟨Z3606,(R Z7849 u46 46),Z3606,Z3606⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5338,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1963,Z6510,Z1963,Z1963⟩,⟨(R u53 Z2758 53),Z7275,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3833⟩,⟨⟨Z1023,(R (R Z5578 u60 60) u124 124),Z1023,Z1023⟩,⟨(R u106 Z2178 106),Z6737,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2943 121),Z7439,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4842 u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1471,Z6022,Z1471,Z1471⟩,⟨(R u103 Z2432 103),(R Z6879 u46 46),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3415,Z7675,Z3415,Z3415⟩⟩,⟨⟨Z546,(R Z5189 u86 86),Z546,Z546⟩,⟨(R Z1790 u39 39),Z6330,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2661,Z7149,Z2661,Z2661⟩,Z3665⟩,⟨⟨(R u65 Z845 65),(R (R Z5409 u60 60) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 (R u71 Z2012 71) 103),Z6552,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨(R u53 Z2821 53),Z7304,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3883⟩,⟨⟨Z1101,(R (R Z5705 u60 60) u124 124),Z1101,Z1101⟩,⟨Z2217,Z6761,Z2217,Z2217⟩,⟨(R u57 Z3012 57),(R Z7459 u95 95),(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R (R Z4501 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4888 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1510,Z6162,Z1510,Z1510⟩,⟨Z2463,Z7062,Z2463,Z2463⟩,⟨Z3473,(R Z7727 u46 46),Z3473,Z3473⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z5221 u87 87) u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u4 Z1837 4),(R Z6386 u46 46),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2716 u124 124),Z7192,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3738⟩,⟨⟨(R Z915 u86 86),(R Z5476 u91 91),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2056,Z6606,Z2056,Z2056⟩,⟨Z2898,(R Z7367 u95 95),Z2898,Z2898⟩,(R (R (R Z4039 u60 60) u78 78) u124 124)⟩,⟨⟨(R u57 Z1242 57),Z5817,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2241,(R Z6784 u95 95),Z2241,Z2241⟩,⟨Z3158,(R Z7508 u46 46),Z3158,Z3158⟩,(R (R Z4683 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z353 4),(R Z5079 u86 86),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1578 u15 15) u32 32),Z6224,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u128 Z2499 128),Z7083,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3548,(R Z7784 u95 95),Z3548,Z3548⟩⟩,⟨⟨Z653,(R Z5297 u87 87),Z653,Z653⟩,⟨(R u117 Z1903 117),Z6450,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2740 117),Z7224,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3789⟩,⟨⟨(R u4 Z984 4),(R Z5508 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u121 Z2121 121),Z6666,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2926 57),(R Z7414 u95 95),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4227 u87 87)⟩,⟨⟨Z1316,(R (R Z5851 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2295,Z6821,Z2295,Z2295⟩,⟨(R Z3234 u64 64),Z7576,(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R (R Z4763 u78 78) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4772 u78 78) u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1326,(R (R Z5863 u60 60) u124 124),Z1326,Z1326⟩,⟨(R Z2319 u46 46),Z6826,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3263 u95 95),(R Z7588 u95 95),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5086 u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z6246,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7103 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3581,(R (R Z7792 u46 46) u95 95),Z3581,Z3581⟩⟩,⟨⟨Z660,(R (R (R Z5307 u60 60) u87 87) u124 124),Z660,Z660⟩,⟨Z1924,Z6470,Z1924,Z1924⟩,⟨(R u117 Z2745 117),Z7238,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3799⟩,⟨⟨(R u68 Z999 68),(R (R Z5556 u60 60) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u106 Z2163 106),Z6682,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2932 121),Z7424,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R (R Z4242 u60 60) u87 87) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4808 u78 78) u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z1419 u32 32) u60 60),Z5989,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R Z2398 u78 78),(R Z6853 u95 95),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3353,Z7650,Z3353,Z3353⟩⟩,⟨⟨(R u106 Z476 106),(R Z5163 u86 86),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u106 Z1743 106),Z6298,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2610,Z7131,Z2610,Z2610⟩,Z3620⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z5383,(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨Z1971,Z6526,Z1971,Z1971⟩,⟨(R u117 Z2780 117),(R Z7283 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3868⟩,⟨⟨(R u53 Z1043 53),Z5586,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u106 Z2184 106),(R Z6744 u46 46),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z2953 57),Z7447,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4374⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4870 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1495 u95 95),Z6118,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u79 Z2440 79),Z7046,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3424,(R Z7682 u46 46),Z3424,Z3424⟩⟩,⟨⟨(R u4 Z557 4),(R Z5194 u87 87),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u103 Z1808 103),Z6340,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2669,Z7161,Z2669,Z2669⟩,Z3690⟩,⟨⟨Z864,(R Z5419 u91 91),Z864,Z864⟩,⟨(R u103 (R u71 Z2023 71) 103),Z6560,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7334 u95 95),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,(R Z3986 u78 78)⟩,⟨⟨(R Z1152 u7 7),Z5796,(R Z1152 u7 7),(R Z1152 u7 7)⟩,⟨Z2224,Z6768,Z2224,Z2224⟩,⟨(R u121 Z3037 121),Z7472,(R u121 Z3037 121),(R u121 Z3037 121)⟩,(R (R Z4610 u60 60) u124 124)⟩⟩,⟨⟨⟨Z249,(R Z4899 u78 78),Z249,Z249⟩,⟨(R u96 Z1527 96),Z6190,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7070,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3503,(R Z7755 u46 46),Z3503,Z3503⟩⟩,⟨⟨Z599,(R Z5233 u87 87),Z599,Z599⟩,⟨(R u68 Z1854 68),Z6409,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2724 53),(R Z7198 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3756⟩,⟨⟨Z941,(R Z5486 u91 91),Z941,Z941⟩,⟨Z2068,Z6630,Z2068,Z2068⟩,⟨(R u128 Z2903 128),(R Z7392 u46 46),(R u128 Z2903 128),(R u128 Z2903 128)⟩,(R (R Z4130 u86 86) u91 91)⟩,⟨⟨(R u121 Z1271 121),(R (R Z5829 u60 60) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2266 u42 42) u60 60),Z6791,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R Z3183 u46 46),Z7526,(R Z3183 u46 46),(R Z3183 u46 46)⟩,(R (R Z4721 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4785 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1336,(R (R Z5870 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2330,Z6834,Z2330,Z2330⟩,⟨(R u128 (R u96 Z3300 96) 128),(R (R Z7601 u46 46) u95 95),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z5099 u60 60) u86 86) u91 91) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6254,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7109 u95 95),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3586,(R Z7819 u46 46),Z3586,Z3586⟩⟩,⟨⟨Z669,(R Z5313 u91 91),Z669,Z669⟩,⟨(R Z1946 u46 46),Z6484,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2750 117),(R Z7253 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3809⟩,⟨⟨(R u68 Z1008 68),Z5564,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u106 Z2169 106),Z6702,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2936 121),Z7429,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4266⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4814 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z1444 u91 91) u124 124),Z6002,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2407,Z6861,Z2407,Z2407⟩,⟨Z3373,(R Z7658 u95 95),Z3373,Z3373⟩⟩,⟨⟨(R Z514 u15 15),(R Z5171 u86 86),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1750,Z6309,Z1750,Z1750⟩,⟨Z2635,Z7135,Z2635,Z2635⟩,Z3639⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z5390,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1975,Z6538,Z1975,Z1975⟩,⟨(R u117 Z2787 117),Z7295,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3876⟩,⟨⟨Z1087,(R (R Z5684 u60 60) u124 124),Z1087,Z1087⟩,⟨(R u106 Z2188 106),Z6752,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z2979 121),Z7451,(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R (R Z4410 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4876 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1499 u95 95),Z6130,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u103 Z2444 103),Z7051,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3430,(R Z7699 u95 95),Z3430,Z3430⟩⟩,⟨⟨(R u4 Z564 4),(R Z5207 u87 87),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u4 Z1825 4),Z6358,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2690 u60 60),Z7175,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3727⟩,⟨⟨Z888,(R Z5429 u91 91),Z888,Z888⟩,⟨Z2044,(R Z6574 u95 95),Z2044,Z2044⟩,⟨(R Z2881 u64 64),(R Z7349 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4002 u78 78)⟩,⟨⟨Z1186,Z5806,Z1186,Z1186⟩,⟨Z2234,(R Z6775 u46 46),Z2234,Z2234⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7477,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,(R (R Z4662 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z277 u69 69) u72 72) u86 86),(R (R Z5057 u86 86) u87 87),(R (R (R Z277 u69 69) u72 72) u86 86),(R (R (R Z277 u69 69) u72 72) u86 86)⟩,⟨(R (R Z1551 u78 78) u86 86),Z6202,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u128 Z2486 128),Z7074,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3531,(R Z7763 u46 46),Z3531,Z3531⟩⟩,⟨⟨(R Z622 u15 15),(R (R (R Z5282 u60 60) u87 87) u124 124),(R Z622 u15 15),(R Z622 u15 15)⟩,⟨(R u68 Z1862 68),Z6422,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2731 53),Z7212,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3762⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),(R Z5494 u91 91),(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨(R u57 Z2099 57),Z6646,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2914 57),Z7401,(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4167 u86 86)⟩,⟨⟨Z1288,(R (R Z5835 u60 60) u124 124),Z1288,Z1288⟩,⟨(R u106 Z2270 106),(R Z6802 u46 46),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u128 Z3199 128),(R Z7548 u46 46),(R u128 Z3199 128),(R u128 Z3199 128)⟩,(R (R Z4727 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4796 u60 60) u78 78) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1340,Z5958,Z1340,Z1340⟩,⟨Z2346,(R Z6839 u95 95),Z2346,Z2346⟩,⟨(R u128 (R u96 Z3310 96) 128),Z7633,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5112 u60 60) u86 86) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1689 65),Z6270,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,(R Z7114 u46 46),Z2585,Z2585⟩,⟨Z3594,Z7835,Z3594,Z3594⟩⟩,⟨⟨(R u79 Z735 79),Z5333,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1951,Z6496,Z1951,Z1951⟩,⟨(R u53 Z2755 53),Z7267,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3828⟩,⟨⟨(R u68 Z1015 68),Z5571,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u106 Z2175 106),Z6734,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2940 121),(R Z7435 u95 95),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R Z4302 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4823 u60 60) u78 78) u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1453,(R Z6014 u46 46),Z1453,Z1453⟩,⟨Z2428,Z6872,Z2428,Z2428⟩,⟨Z3380,Z7665,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z526 79),(R (R (R Z5180 u60 60) u86 86) u124 124),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1765,Z6322,Z1765,Z1765⟩,⟨Z2649,(R Z7142 u95 95),Z2649,Z2649⟩,Z3647⟩,⟨⟨(R u1 Z814 1),Z5401,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z2008 103),Z6548,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2810 53),Z7301,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3880⟩,⟨⟨Z1098,(R (R Z5695 u60 60) u124 124),Z1098,Z1098⟩,⟨Z2198,Z6758,Z2198,Z2198⟩,⟨Z2999,(R Z7456 u95 95),Z2999,Z2999⟩,Z4491⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4883 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1507,Z6146,Z1507,Z1507⟩,⟨Z2454,Z7057,Z2454,Z2454⟩,⟨Z3470,(R Z7719 u46 46),Z3470,Z3470⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z5215 u87 87) u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u4 Z1833 4),Z6370,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2713 u124 124),Z7189,(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3733⟩,⟨⟨(R Z911 u86 86),(R (R (R Z5451 u60 60) u91 91) u124 124),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R Z2053 u39 39),(R (R Z6588 u46 46) u95 95),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u128 Z2894 128),(R Z7358 u46 46),(R u128 Z2894 128),(R u128 Z2894 128)⟩,(R Z4027 u78 78)⟩,⟨⟨(R u96 Z1226 96),(R (R Z5814 u60 60) u124 124),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2238,Z6781,Z2238,Z2238⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7484 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩,Z4679⟩⟩,⟨⟨⟨(R u4 Z347 4),(R (R Z5072 u86 86) u87 87),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1571,Z6214,Z1571,Z1571⟩,⟨(R u128 Z2496 128),(R Z7078 u46 46),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3540,(R (R Z7772 u46 46) u95 95),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z641 79),(R (R (R Z5289 u60 60) u87 87) u124 124),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u53 Z1888 53),(R Z6434 u46 46),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2737 117),Z7221,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3780⟩,⟨⟨(R u4 Z978 4),(R Z5505 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6660 u46 46),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2920 57),(R Z7407 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R (R Z4179 u60 60) u86 86) u124 124)⟩,⟨⟨Z1305,(R (R Z5844 u60 60) u124 124),Z1305,Z1305⟩,⟨(R u106 Z2279 106),(R Z6814 u46 46),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3231,Z7568,Z3231,Z3231⟩,(R (R Z4756 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4801 u78 78) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1358,Z5974,Z1358,Z1358⟩,⟨(R u106 Z2379 106),Z6845,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3337,(R Z7643 u95 95),Z3337,Z3337⟩⟩,⟨⟨Z461,(R (R (R Z5135 u60 60) u86 86) u124 124),Z461,Z461⟩,⟨Z1712,(R Z6280 u46 46),Z1712,Z1712⟩,⟨Z2602,Z7123,Z2602,Z2602⟩,Z3609⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5339,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1964,Z6512,Z1964,Z1964⟩,⟨(R u53 Z2760 53),Z7278,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3837⟩,⟨⟨(R u53 Z1027 53),(R (R Z5581 u60 60) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u106 Z2180 106),Z6738,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2944 121),(R Z7440 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4843 u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1472,Z6102,Z1472,Z1472⟩,⟨(R u79 Z2434 79),Z6881,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3417,Z7676,Z3417,Z3417⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5190 u60 60) u86 86) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u103 Z1796 103),Z6332,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2662,Z7150,Z2662,Z2662⟩,Z3671⟩,⟨⟨(R u65 Z849 65),(R (R Z5412 u60 60) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 (R u71 Z2013 71) 103),(R Z6553 u46 46),(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨(R u117 Z2833 117),(R Z7316 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3884⟩,⟨⟨Z1131,(R (R Z5706 u60 60) u124 124),Z1131,Z1131⟩,⟨Z2220,Z6762,Z2220,Z2220⟩,⟨(R u57 Z3013 57),Z7462,(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R (R Z4502 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R (R Z4891 u60 60) u78 78) u124 124),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1517,Z6172,Z1517,Z1517⟩,⟨Z2472,(R Z7064 u46 46),Z2472,Z2472⟩,⟨Z3489,(R Z7733 u95 95),Z3489,Z3489⟩⟩,⟨⟨(R u68 Z587 68),(R Z5223 u87 87),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u4 Z1838 4),Z6390,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2717 u124 124),(R Z7193 u95 95),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3739⟩,⟨⟨Z917,(R (R (R Z5478 u60 60) u91 91) u124 124),Z917,Z917⟩,⟨(R u103 Z2057 103),Z6610,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u128 Z2899 128),(R Z7373 u46 46),(R u128 Z2899 128),(R u128 Z2899 128)⟩,(R Z4041 u78 78)⟩,⟨⟨(R u57 Z1248 57),(R (R Z5820 u60 60) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,Z6787,Z2242,Z2242⟩,⟨(R (R Z3179 u46 46) u64 64),Z7509,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩,(R (R Z4697 u60 60) u124 124)⟩⟩,⟨⟨⟨Z387,(R Z5080 u86 86),Z387,Z387⟩,⟨(R u96 Z1643 96),Z6226,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2502,Z7089,Z2502,Z2502⟩,⟨Z3550,(R Z7785 u95 95),Z3550,Z3550⟩⟩,⟨⟨Z654,(R (R (R Z5300 u60 60) u87 87) u124 124),Z654,Z654⟩,⟨(R u117 Z1905 117),Z6453,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2741 117),Z7228,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3793⟩,⟨⟨(R u4 Z986 4),(R (R Z5529 u60 60) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u121 Z2123 121),(R Z6674 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2927 57),Z7417,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4230 u87 87)⟩,⟨⟨Z1317,(R (R Z5854 u60 60) u124 124),Z1317,Z1317⟩,⟨Z2310,Z6822,Z2310,Z2310⟩,⟨(R Z3235 u64 64),Z7578,(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R (R Z4764 u78 78) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4777 u78 78) u87 87),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1328,(R (R Z5866 u60 60) u124 124),Z1328,Z1328⟩,⟨(R Z2320 u46 46),Z6827,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u128 Z3293 128),(R Z7593 u46 46),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5087 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1649 96),Z6250,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7105,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3582,Z7803,Z3582,Z3582⟩⟩,⟨⟨Z663,(R (R (R Z5310 u60 60) u87 87) u124 124),Z663,Z663⟩,⟨Z1931,Z6474,Z1931,Z1931⟩,⟨(R u117 Z2747 117),Z7242,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3801⟩,⟨⟨(R u68 Z1002 68),Z5558,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u106 Z2164 106),(R Z6690 u46 46),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2933 121),(R Z7425 u95 95),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4249 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R (R Z4810 u60 60) u78 78) u91 91) u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z1420 u32 32) u60 60),Z5990,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2401,(R Z6854 u95 95),Z2401,Z2401⟩,⟨Z3355,(R Z7654 u95 95),Z3355,Z3355⟩⟩,⟨⟨(R u106 Z482 106),(R Z5164 u86 86),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1744,Z6302,Z1744,Z1744⟩,⟨Z2611,Z7132,Z2611,Z2611⟩,Z3632⟩,⟨⟨Z758,(R (R Z5387 u60 60) u124 124),Z758,Z758⟩,⟨Z1972,(R Z6533 u95 95),Z1972,Z1972⟩,⟨(R u117 Z2782 117),(R Z7287 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3873⟩,⟨⟨(R u117 Z1067 117),(R (R Z5677 u60 60) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u106 Z2185 106),Z6745,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2955 57),Z7448,(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4398⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z4873 u60 60) u78 78) u124 124),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1496 u95 95),Z6122,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u103 Z2441 103),Z7047,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3425,Z7685,Z3425,Z3425⟩⟩,⟨⟨(R u4 Z560 4),(R Z5200 u87 87),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1815 u67 67),Z6342,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2672,Z7164,Z2672,Z2672⟩,Z3691⟩,⟨⟨Z869,(R Z5423 u91 91),Z869,Z869⟩,⟨(R u103 Z2024 103),Z6561,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2859,Z7337,Z2859,Z2859⟩,(R Z3987 u78 78)⟩,⟨⟨(R Z1153 u7 7),(R (R Z5799 u60 60) u124 124),(R Z1153 u7 7),(R Z1153 u7 7)⟩,⟨Z2225,Z6769,Z2225,Z2225⟩,⟨(R u121 Z3039 121),Z7474,(R u121 Z3039 121),(R u121 Z3039 121)⟩,(R (R Z4637 u60 60) u124 124)⟩⟩,⟨⟨⟨Z250,(R (R (R Z4901 u60 60) u78 78) u124 124),Z250,Z250⟩,⟨(R u96 Z1530 96),Z6193,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2481,Z7071,Z2481,Z2481⟩,⟨Z3505,Z7756,Z3505,Z3505⟩⟩,⟨⟨Z606,(R Z5234 u87 87),Z606,Z606⟩,⟨(R u68 Z1857 68),Z6410,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2725 53),Z7200,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3758⟩,⟨⟨(R (R (R Z964 u67 67) u87 87) u91 91),(R Z5487 u91 91),(R (R (R Z964 u67 67) u87 87) u91 91),(R (R (R Z964 u67 67) u87 87) u91 91)⟩,⟨(R Z2082 u72 72),Z6634,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2904,(R Z7393 u46 46),Z2904,Z2904⟩,(R Z4142 u86 86)⟩,⟨⟨(R u121 Z1279 121),Z5830,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2267 u60 60),Z6794,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u128 Z3196 128),(R Z7527 u46 46),(R u128 Z3196 128),(R u128 Z3196 128)⟩,(R (R Z4722 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4787 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1337,(R (R Z5872 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2342,(R Z6835 u46 46),Z2342,Z2342⟩,⟨(R u128 Z3304 128),(R Z7602 u95 95),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5101 u86 86) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z6256,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2576,Z7110,Z2576,Z2576⟩,⟨Z3589,(R Z7823 u46 46),Z3589,Z3589⟩⟩,⟨⟨(R Z674 u46 46),(R Z5319 u91 91),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R Z1948 u46 46),Z6486,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2751 117),(R Z7259 u95 95),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3823⟩,⟨⟨(R u68 Z1010 68),Z5565,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u106 Z2171 106),Z6731,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2937 121),(R Z7430 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4290⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4817 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1447,Z6006,Z1447,Z1447⟩,⟨Z2413,(R Z6865 u46 46),Z2413,Z2413⟩,⟨Z3375,Z7661,Z3375,Z3375⟩⟩,⟨⟨(R Z515 u15 15),(R (R (R Z5175 u60 60) u86 86) u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u106 Z1752 106),Z6310,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2639,(R Z7138 u95 95),Z2639,Z2639⟩,Z3641⟩,⟨⟨(R Z784 u32 32),(R (R Z5394 u60 60) u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1976,Z6541,Z1976,Z1976⟩,⟨(R Z2805 u86 86),Z7296,(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3877⟩,⟨⟨Z1088,(R (R Z5690 u60 60) u124 124),Z1088,Z1088⟩,⟨Z2189,Z6754,Z2189,Z2189⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7453 u95 95),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩,Z4478⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4879 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1500,(R Z6136 u95 95),Z1500,Z1500⟩,⟨(R u103 (R u79 Z2445 79) 103),Z7053,(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨Z3443,(R (R Z7701 u46 46) u95 95),Z3443,Z3443⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z5210 u87 87) u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u4 Z1827 4),Z6361,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2693,(R Z7179 u95 95),Z2693,Z2693⟩,Z3729⟩,⟨⟨Z892,(R Z5430 u91 91),Z892,Z892⟩,⟨Z2047,(R Z6580 u95 95),Z2047,Z2047⟩,⟨(R Z2883 u64 64),(R Z7353 u95 95),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4021 u78 78)⟩,⟨⟨Z1198,(R (R Z5808 u60 60) u124 124),Z1198,Z1198⟩,⟨Z2235,Z6776,Z2235,Z2235⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7479 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,Z4671⟩⟩,⟨⟨⟨(R (R (R Z280 u72 72) u78 78) u86 86),(R (R (R Z5058 u86 86) u87 87) u91 91),(R (R (R Z280 u72 72) u78 78) u86 86),(R (R (R Z280 u72 72) u78 78) u86 86)⟩,⟨Z1564,Z6206,Z1564,Z1564⟩,⟨Z2491,Z7075,Z2491,Z2491⟩,⟨Z3534,(R Z7764 u46 46),Z3534,Z3534⟩⟩,⟨⟨(R Z623 u15 15),(R Z5283 u87 87),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u68 Z1863 68),Z6426,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2732 53),Z7217,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3763⟩,⟨⟨Z970,(R (R (R Z5496 u60 60) u91 91) u124 124),Z970,Z970⟩,⟨(R u57 Z2100 57),Z6654,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2916 57),(R Z7402 u95 95),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4174 u86 86)⟩,⟨⟨Z1299,(R (R Z5836 u60 60) u124 124),Z1299,Z1299⟩,⟨(R u106 Z2272 106),Z6803,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u128 Z3200 128),Z7555,(R u128 Z3200 128),(R u128 Z3200 128)⟩,(R (R Z4752 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4797 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1346,Z5962,Z1346,Z1346⟩,⟨Z2347,Z6842,Z2347,Z2347⟩,⟨(R u128 (R Z3311 u124 124) 128),Z7637,(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨Z436,(R Z5113 u86 86),Z436,Z436⟩,⟨(R u65 Z1692 65),Z6272,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2598,Z7115,Z2598,Z2598⟩,⟨Z3595,(R Z7837 u46 46),Z3595,Z3595⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5336,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1961,Z6502,Z1961,Z1961⟩,⟨(R u53 Z2756 53),Z7269,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3829⟩,⟨⟨(R u68 Z1016 68),(R (R Z5574 u60 60) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u106 Z2176 106),Z6735,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2941 121),Z7436,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4310⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4824 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1469,(R Z6016 u46 46),Z1469,Z1469⟩,⟨(R u103 Z2429 103),(R Z6874 u46 46),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3412,Z7673,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z532 79),(R (R (R Z5184 u60 60) u86 86) u124 124),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R Z1787 u39 39),Z6326,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2659,(R Z7143 u95 95),Z2659,Z2659⟩,Z3649⟩,⟨⟨(R u65 Z840 65),Z5402,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z2009 103),Z6549,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 Z2817 53),Z7302,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3881⟩,⟨⟨Z1099,(R (R Z5699 u60 60) u124 124),Z1099,Z1099⟩,⟨Z2207,Z6759,Z2207,Z2207⟩,⟨(R u57 Z3010 57),(R (R Z7457 u46 46) u95 95),(R u57 Z3010 57),(R u57 Z3010 57)⟩,Z4498⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4886 u60 60) u78 78) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1508,Z6150,Z1508,Z1508⟩,⟨Z2459,Z7058,Z2459,Z2459⟩,⟨Z3471,Z7721,Z3471,Z3471⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R (R Z5219 u60 60) u87 87) u91 91) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u4 Z1834 4),Z6374,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2714 u124 124),Z7190,(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3735⟩,⟨⟨(R Z913 u86 86),(R Z5452 u91 91),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z2054 u39 39),(R Z6592 u95 95),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u128 Z2896 128),Z7359,(R u128 Z2896 128),(R u128 Z2896 128)⟩,(R Z4035 u78 78)⟩,⟨⟨(R (R (R Z1231 u72 72) u86 86) u87 87),(R (R Z5815 u60 60) u124 124),(R (R (R Z1231 u72 72) u86 86) u87 87),(R (R (R Z1231 u72 72) u86 86) u87 87)⟩,⟨Z2239,Z6782,Z2239,Z2239⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7502,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩,(R (R Z4681 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z351 4),(R (R Z5073 u86 86) u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z6218 u46 46),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u128 Z2497 128),Z7079,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3546,(R Z7782 u95 95),Z3546,Z3546⟩⟩,⟨⟨Z644,(R Z5290 u87 87),Z644,Z644⟩,⟨(R Z1893 u39 39),Z6438,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u117 Z2738 117),Z7222,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3784⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5506 u60 60) u91 91) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6662,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2921 57),Z7411,(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R Z4194 u87 87) u91 91)⟩,⟨⟨Z1310,(R (R Z5847 u60 60) u124 124),Z1310,Z1310⟩,⟨(R u106 Z2281 106),Z6819,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R Z3232 u64 64),(R Z7574 u46 46),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R (R Z4759 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4804 u78 78) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1367,Z5978,Z1367,Z1367⟩,⟨(R u106 Z2380 106),Z6846,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3341,Z7647,Z3341,Z3341⟩⟩,⟨⟨(R Z462 u42 42),(R Z5157 u86 86),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1734 u42 42),Z6284,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2605,(R Z7124 u46 46),Z2605,Z2605⟩,Z3610⟩,⟨⟨(R u79 Z744 79),Z5355,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1965,Z6514,Z1965,Z1965⟩,⟨(R u53 Z2761 53),(R Z7279 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3854⟩,⟨⟨(R u53 Z1032 53),Z5583,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u106 Z2181 106),(R Z6739 u95 95),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2945 121),Z7441,(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4354 u91 91)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R (R Z4846 u60 60) u78 78) u124 124),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1473,Z6106,Z1473,Z1473⟩,⟨(R u103 (R u79 Z2436 79) 103),Z7038,(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,⟨Z3418,(R Z7678 u46 46),Z3418,Z3418⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5191 u60 60) u86 86) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u103 Z1802 103),(R Z6334 u46 46),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2665,Z7158,Z2665,Z2665⟩,Z3672⟩,⟨⟨(R u65 Z851 65),(R (R Z5415 u60 60) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 (R u71 Z2016 71) 103),(R Z6554 u46 46),(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7323 u95 95),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,Z3885⟩,⟨⟨Z1134,Z5790,Z1134,Z1134⟩,⟨Z2221,Z6764,Z2221,Z2221⟩,⟨(R u57 Z3014 57),Z7466,(R u57 Z3014 57),(R u57 Z3014 57)⟩,(R (R Z4503 u60 60) u124 124)⟩⟩,⟨⟨⟨Z228,(R (R (R Z4895 u60 60) u78 78) u124 124),Z228,Z228⟩,⟨Z1518,Z6174,Z1518,Z1518⟩,⟨(R (R Z2475 u46 46) u64 64),Z7065,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3495,(R Z7735 u95 95),Z3495,Z3495⟩⟩,⟨⟨(R u68 Z590 68),(R Z5227 u87 87),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u68 Z1848 68),Z6394,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2718 u124 124),Z7194,(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3741⟩,⟨⟨Z935,(R Z5480 u91 91),Z935,Z935⟩,⟨(R u103 Z2058 103),(R Z6614 u46 46),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u128 Z2900 128),(R Z7379 u46 46),(R u128 Z2900 128),(R u128 Z2900 128)⟩,(R Z4043 u78 78)⟩,⟨⟨(R u57 Z1250 57),Z5822,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2247,Z6788,Z2247,Z2247⟩,⟨(R Z3180 u64 64),Z7516,(R Z3180 u64 64),(R Z3180 u64 64)⟩,(R (R Z4699 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5081 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1644 96),Z6234,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7091 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3566,(R (R Z7787 u46 46) u95 95),Z3566,Z3566⟩⟩,⟨⟨Z655,(R Z5302 u87 87),Z655,Z655⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6454,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2742 117),Z7230,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3794⟩,⟨⟨(R u4 Z987 4),Z5551,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u121 Z2125 121),(R Z6676 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2928 57),Z7418,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4238 u87 87)⟩,⟨⟨Z1319,(R (R Z5857 u60 60) u124 124),Z1319,Z1319⟩,⟨Z2313,Z6823,Z2313,Z2313⟩,⟨Z3237,Z7582,Z3237,Z3237⟩,(R (R (R (R Z4765 u60 60) u78 78) u86 86) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24372 ok24372)
