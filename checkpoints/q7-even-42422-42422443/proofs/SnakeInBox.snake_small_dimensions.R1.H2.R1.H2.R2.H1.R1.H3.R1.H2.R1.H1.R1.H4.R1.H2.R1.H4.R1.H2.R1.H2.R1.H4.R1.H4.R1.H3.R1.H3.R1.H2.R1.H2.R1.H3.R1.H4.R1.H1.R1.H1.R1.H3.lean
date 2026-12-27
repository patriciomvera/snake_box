import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s19864 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 17046470742) (lf 90119) (lf 90119)) (node (lf 103915728511117) (lf 1153029266276384782) (lf 103915728511117) (lf 103915728511117)) (lf 14967070927) (lf 3359083)) (node (node (lf 13624270987) (lf 140752723279892) (lf 13624270987) (lf 13624270987)) (node (lf 136901614280857) (lf 1044925283570614308) (lf 136901614280857) (lf 136901614280857)) (lf 109412288176133264657432618) (lf 136348502523990)) (node (node (lf 1482901) (lf 1044959920468590648) (lf 1482901) (lf 1482901)) (node (lf 7047028807) (lf 6789140497428692369440) (lf 7047028807) (lf 7047028807)) (lf 2040053) (lf 1144050656337657900)) (node (node (lf 8338730055520019054755) (lf 792710506405560332) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 62127843434573) (lf 1153035865627951152) (lf 62127843434573) (lf 62127843434573)) (lf 3260681) (lf 1523824))) (node (node (node (lf 1335435) (lf 139654620708964) (lf 1335435) (lf 1335435)) (node (lf 1071953480082866342) (lf 6493947549655459119124) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 122060287901856) (lf 3375485)) (node (node (lf 9961593089371192508422) (lf 1022405086678351898) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8389107765) (lf 891813891356016696) (lf 8389107765) (lf 8389107765)) (lf 7584194605) (lf 126451354222599)) (node (node (lf 14563877013) (lf 1022439174492110918) (lf 14563877013) (lf 14563877013)) (node (lf 6107537483) (lf 7674728328156437577760) (lf 6107537483) (lf 6107537483)) (lf 136905775456473) (lf 11677859926)) (node (node (lf 127005338427555) (lf 6493920524759159963662) (lf 127005338427555) (lf 127005338427555)) (node (lf 1794259) (lf 1153035866164822072) (lf 1794259) (lf 1794259)) (lf 3195173) (lf 14630649946))) (node (node (node (lf 581639) (lf 124803965747212) (lf 581639) (lf 581639)) (node (lf 97318323159184) (lf 8191291198819703324692) (lf 97318323159184) (lf 97318323159184)) (lf 108203214782563847118798886) (lf 12483674247)) (node (node (lf 5436088337) (lf 1022420480244023328) (lf 5436088337) (lf 5436088337)) (node (lf 401441) (lf 1044943975268286534) (lf 401441) (lf 401441)) (lf 17114718415) (lf 139649655078956)) (node (node (lf 10403094669) (lf 675618018826502156) (lf 10403094669) (lf 10403094669)) (node (lf 51132727140365) (lf 8560081973902582349860) (lf 51132727140365) (lf 51132727140365)) (lf 2072827) (lf 138550545711156)) (node (node (lf 11342766245) (lf 1044917586452348942) (lf 11342766245) (lf 11342766245)) (node (lf 134154513055892) (lf 1153049061109858372) (lf 134154513055892) (lf 134154513055892)) (lf 3227975) (lf 17047715964))) (node (node (node (lf 1384593) (lf 124804099964942) (lf 1384593) (lf 1384593)) (node (lf 93091568025198314593222676) (lf 747685509140365344) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 62129454243881) (lf 15436144742)) (node (node (lf 10403094675) (lf 1022425978204897318) (lf 10403094675) (lf 10403094675)) (node (lf 13758931139) (lf 7674566195271317061658) (lf 13758931139) (lf 13758931139)) (lf 2023603) (lf 139650460385324)) (node (node (lf 6375612431) (lf 6051252709085342334988) (lf 6375612431) (lf 6375612431)) (node (lf 52232238784527) (lf 7674674293757002055728) (lf 52232238784527) (lf 52232238784527)) (lf 141304358887647) (lf 1035926877187637300)) (node (node (lf 12550791339) (lf 7969714093854136991758) (lf 12550791339) (lf 12550791339)) (lf 104576584825608357357961290) (lf 3490139) (lf 1117004865827799116)))) (node (node (node (node (lf 155659) (lf 17046569046) (lf 155659) (lf 155659)) (node (lf 130304812884109) (lf 8191327224318187470862) (lf 130304812884109) (lf 130304812884109)) (lf 139652943790286) (lf 3457393)) (node (node (lf 9887652990688889487364) (lf 124805576835108) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1116994424494424216) (lf 999890386808455206) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 1941675) (lf 119855828041818)) (node (node (lf 10134634630) (lf 1022431477239513148) (lf 10134634630) (lf 10134634630)) (node (lf 7047094345) (lf 7674638256163890004000) (lf 7047094345) (lf 7047094345)) (lf 2007221) (lf 1425508)) (node (node (lf 88255274378863047984037892) (lf 7674674273965792755724) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 62127843418129) (lf 1153049059767681072) (lf 62127843418129) (lf 62127843418129)) (lf 3195149) (lf 13690912844))) (node (node (node (lf 1597603) (lf 1022395190134030348) (lf 1597603) (lf 1597603)) (node (lf 1071952929991475342) (lf 7969714097152671875092) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 827491) (lf 3473789)) (node (node (lf 7600842263877932630150) (lf 1022418280818081818) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12685107381) (lf 999900282413105208) (lf 12685107381) (lf 12685107381)) (lf 8389500973) (lf 139653412872294)) (node (node (lf 7969822190145161576596) (lf 124808529150032) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 13758980291) (lf 1153030366995988512) (lf 13758980291) (lf 13758980291)) (lf 141303956185305) (lf 17047076964)) (node (node (lf 1035923583082487942) (lf 693636815516811278) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14698569875) (lf 1153043562746331192) (lf 14698569875) (lf 14698569875)) (lf 3227943) (lf 917604))) (node (node (node (lf 1630343) (lf 1022398488803180558) (lf 1630343) (lf 1630343)) (node (lf 12148170899) (lf 1153049057888632852) (lf 12148170899) (lf 12148170899)) (lf 135805189808295) (lf 11678048356)) (node (node (lf 11879456911) (lf 124805307924512) (lf 11879456911) (lf 11879456911)) (node (lf 3825606689) (lf 1044949472826425424) (lf 3825606689) (lf 3825606689)) (lf 62129454063665) (lf 7600869300864496861228)) (node (node (lf 12684894357) (lf 675621317361434636) (lf 12684894357) (lf 12684894357)) (node (lf 130306155323589) (lf 1153024869706203172) (lf 130306155323589) (lf 130306155323589)) (lf 2072701) (lf 1135009372759359540)) (node (node (lf 11879653541) (lf 6789095451536813932558) (lf 11879653541) (lf 11879653541)) (node (lf 103367511432038939215151174) (lf 1153040265150922822) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3244369) (lf 1135020368278290510))) (node (node (node (lf 1646761) (lf 124804637294612) (lf 1646761) (lf 1646761)) (node (lf 103916265447573) (lf 882793497961725984) (lf 103916265447573) (lf 103916265447573)) (lf 66528037642313) (lf 2080901)) (node (node (lf 12013756563) (lf 1022418282294476848) (lf 12013756563) (lf 12013756563)) (node (lf 56630687948871) (lf 1153011674895384602) (lf 56630687948871) (lf 56630687948871)) (lf 1859795) (lf 8486421102795223040044)) (node (node (lf 778267) (lf 7674566187574735667212) (lf 778267) (lf 778267)) (node (lf 122609573945543) (lf 7674692308155511570480) (lf 122609573945543) (lf 122609573945543)) (lf 1153061709118554334) (lf 1035926877858742324)) (node (node (lf 1417261) (lf 1153011674090078222) (lf 1417261) (lf 1417261)) (lf 1126021967331868874) (lf 3514795) (lf 1144050658485141580)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139652607377498) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709976289488486540) (lf 693636815919464468) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 17248805073) (lf 3252619)) (node (node (lf 9887797121270329483268) (lf 124807724318788) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 103916399583387) (lf 936845489583292464) (lf 103916399583387) (lf 103916399583387)) (lf 1859787) (lf 126452763508836)) (node (node (lf 5972893717) (lf 1044959920737026108) (lf 5972893717) (lf 5972893717)) (node (lf 14564270279) (lf 7674674284960909033504) (lf 14564270279) (lf 14564270279)) (lf 7986798679) (lf 16912859260)) (node (node (lf 99517413531813) (lf 7674737324360576057356) (lf 99517413531813) (lf 99517413531813)) (node (lf 12396716465226405969936) (lf 7674728341350577111096) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 3162383) (lf 13825245262))) (node (node (node (lf 303109) (lf 1022405085738827788) (lf 303109) (lf 303109)) (node (lf 7583703081) (lf 8191147083631627206676) (lf 7583703081) (lf 7583703081)) (lf 1859747) (lf 95669055447084)) (node (node (lf 1140973581) (lf 1022435873004388378) (lf 1140973581) (lf 1140973581)) (node (lf 16980091061) (lf 936852086653059132) (lf 16980091061) (lf 16980091061)) (lf 138554371571884) (lf 139654620831864)) (node (node (lf 14698111123) (lf 1044959922616074328) (lf 14698111123) (lf 14698111123)) (node (lf 14698537163) (lf 8560226086891635212320) (lf 14698537163) (lf 14698537163)) (lf 9445854497302812360920) (lf 12483723316)) (node (node (lf 3825541159) (lf 828744804338171918) (lf 3825541159) (lf 3825541159)) (node (lf 16443449541) (lf 8191291220809935880252) (lf 16443449541) (lf 16443449541)) (lf 3473717) (lf 15435956326))) (node (node (node (lf 335889) (lf 1022407284896333838) (lf 335889) (lf 335889)) (node (lf 1482805) (lf 882790199426842650) (lf 1482805) (lf 1482805)) (lf 9076843046387410583718) (lf 12080701492)) (node (node (lf 14026940557) (lf 1022418281489170468) (lf 14026940557) (lf 14026940557)) (node (lf 13624713411) (lf 140751985098840) (lf 13624713411) (lf 13624713411)) (lf 974899) (lf 119858310889516)) (node (node (lf 103364831690900) (lf 792716007184924684) (lf 103364831690900) (lf 103364831690900)) (node (lf 936861435992506508) (lf 1153049058962374692) (lf 936861435992506508) (lf 936861435992506508)) (lf 114852565098911132447113276) (lf 9150503893848021368884)) (node (node (lf 15637815465) (lf 8559982882616152113166) (lf 15637815465) (lf 15637815465)) (node (lf 1777865) (lf 8191327260602071187536) (lf 1777865) (lf 1777865)) (lf 3490135) (lf 139654621249656))) (node (node (node (lf 1812045835) (lf 1022408384810631188) (lf 1812045835) (lf 1812045835)) (node (lf 9002857885867424759956) (lf 87970997305376) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 136355080093896) (lf 1035941173053407310)) (node (node (lf 1243006692703223812) (lf 124806381666352) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 8486430125394151096454) (lf 1153018271965249562) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2007157) (lf 1116987273641639980)) (node (node (lf 1319057) (lf 1153009474932572172) (lf 1319057) (lf 1319057)) (node (lf 131405532684431) (lf 882802290162434096) (lf 131405532684431) (lf 131405532684431)) (lf 17249050873) (lf 139650057240628)) (node (node (lf 33538124849165) (lf 7674638246268285353998) (lf 33538124849165) (lf 33538124849165)) (lf 68725718605901) (lf 3359079) (lf 113257214672974)))) (node (node (node (node (lf 1204359) (lf 1135033558256894052) (lf 1204359) (lf 1204359)) (node (lf 97318524477583) (lf 936831195797913620) (lf 97318524477583) (lf 97318524477583)) (lf 14564335777) (lf 3449251)) (node (node (lf 13758505101) (lf 15234941020) (lf 13758505101) (lf 13758505101)) (node (lf 9224218816401005428890) (lf 1044931880640380976) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 9224444023323630321834) (lf 136347495727111)) (node (node (lf 10805780631) (lf 140752723673156) (lf 10805780631) (lf 10805780631)) (node (lf 15638012101) (lf 1153022670414479392) (lf 15638012101) (lf 15638012101)) (lf 2039929) (lf 113261375422542)) (node (node (lf 810742502000967812) (lf 1153040261258608652) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14027432137) (lf 1153030368606601272) (lf 14027432137) (lf 14027432137)) (lf 3227925) (lf 917590))) (node (node (node (lf 1351813) (lf 1022418279878557708) (lf 1351813) (lf 1351813)) (node (lf 797232803100295312) (lf 8560136008302017871892) (lf 797232803100295312) (lf 797232803100295312)) (lf 107598678076771388835266596) (lf 139649520558124)) (node (node (lf 2214731789) (lf 1022407286104293408) (lf 2214731789) (lf 2214731789)) (node (lf 499761) (lf 140750106050620) (lf 499761) (lf 499761)) (lf 7449927759) (lf 927837192293302316)) (node (node (lf 981886983751221386) (lf 17181728860) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8043708269824413548682) (lf 1044923081460252704) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 9445854497302006923448) (lf 119858847760436)) (node (node (lf 7046766629) (lf 936831195395260430) (lf 7046766629) (lf 7046766629)) (node (lf 134154915823812) (lf 8560181070686570725444) (lf 134154915823812) (lf 134154915823812)) (lf 3227973) (lf 16912449648))) (node (node (node (lf 1253511) (lf 1022420479036063758) (lf 1253511) (lf 1253511)) (node (lf 31339638464533) (lf 999883789738688538) (lf 31339638464533) (lf 31339638464533)) (lf 66527500755045) (lf 98962757812231)) (node (node (lf 7674638256168252850316) (lf 124805576359972) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1613893) (lf 1044957169407819870) (lf 1613893) (lf 1613893)) (lf 2007251) (lf 17047060524)) (node (node (lf 2214813711) (lf 972859992280072204) (lf 2214813711) (lf 2214813711)) (node (lf 1062963875027648652) (lf 7674674288259443916838) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1153060609606910140) (lf 9298086853637220974644)) (node (node (lf 11611234467) (lf 6789122473134578204686) (lf 11611234467) (lf 11611234467)) (node (lf 16711885001) (lf 1153043564893814872) (lf 16711885001) (lf 16711885001)) (lf 3342681) (lf 112157702930508))) (node (node (node (lf 11476770955) (lf 1022424877485293588) (lf 11476770955) (lf 11476770955)) (node (lf 1515577) (lf 828752501456437284) (lf 1515577) (lf 1515577)) (lf 1117020816129196200) (lf 1135020364855738446)) (node (node (lf 1220755) (lf 1022431476971077688) (lf 1220755) (lf 1220755)) (node (lf 1646665) (lf 7969930273233320935450) (lf 1646665) (lf 1646665)) (lf 8389566565) (lf 94565517000748)) (node (node (lf 11476967587) (lf 8560036924712169029644) (lf 11476967587) (lf 11476967587)) (node (lf 8781650092566125297806) (lf 7969930285327948841008) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3514795) (lf 1523798)) (node (node (lf 103915460059277) (lf 7674674275065304383502) (lf 103915460059277) (lf 103915460059277)) (lf 52232909938767) (lf 3506535) (lf 139652607197270))))) (node (node (node (node (node (lf 155655) (lf 126451354222678) (lf 155655) (lf 155655)) (node (lf 130304812916909) (lf 1153030365788028942) (lf 130304812916909) (lf 130304812916909)) (lf 17114587355) (lf 3285391)) (node (node (lf 11476885643) (lf 124804905746458) (lf 11476885643) (lf 11476885643)) (node (lf 101716906541208) (lf 140748495437860) (lf 101716906541208) (lf 101716906541208)) (lf 1958125) (lf 138547525812310)) (node (node (lf 83573018345606) (lf 140752723574840) (lf 83573018345606) (lf 83573018345606)) (node (lf 5436416069) (lf 8560027928508030550048) (lf 5436416069) (lf 5436416069)) (lf 16712114357) (lf 12081020980)) (node (node (lf 1351717) (lf 1153018271025725452) (lf 1351717) (lf 1351717)) (node (lf 62127843434569) (lf 1153040263674527792) (lf 62127843434569) (lf 62127843434569)) (lf 3293449) (lf 16644522104))) (node (node (node (lf 1597579) (lf 139653412683878) (lf 1597579) (lf 1597579)) (node (lf 8781442908838841073806) (lf 6493974571253223391252) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 140752388292768) (lf 3391869)) (node (node (lf 113811198697611) (lf 1022407285701640218) (lf 113811198697611) (lf 113811198697611)) (node (lf 8389107757) (lf 936849887629803576) (lf 8389107757) (lf 8389107757)) (lf 8389501029) (lf 126452897808486)) (node (node (lf 12416458905) (lf 1044959921408114758) (lf 12416458905) (lf 12416458905)) (node (lf 6107553867) (lf 882793494069411872) (lf 6107553867) (lf 6107553867)) (lf 136905775456441) (lf 136351119769686)) (node (node (lf 783718705347707014) (lf 7674512145478718750734) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1728707) (lf 8191327247407931654200) (lf 1728707) (lf 1728707)) (lf 3260709) (lf 136354072559706))) (node (node (node (lf 1171591) (lf 1022439170599796748) (lf 1171591) (lf 1171591)) (node (lf 1466419) (lf 1153035863748902932) (lf 1466419) (lf 1466419)) (lf 131407277777095) (lf 113261375709262)) (node (node (lf 5436219409) (lf 1022425977802244128) (lf 5436219409) (lf 5436219409)) (node (lf 4094107697) (lf 140750777139270) (lf 4094107697) (lf 4094107697)) (lf 17114718383) (lf 98967589650476)) (node (node (lf 12684845205) (lf 5903597691702104670220) (lf 12684845205) (lf 12684845205)) (node (lf 51132458639373) (lf 1153018272636338212) (lf 51132458639373) (lf 51132458639373)) (lf 2089211) (lf 17047126068)) (node (node (lf 11879653543) (lf 140747555848206) (lf 11879653543) (lf 11879653543)) (node (lf 134154915709076) (lf 8560226107782356140102) (lf 134154915709076) (lf 134154915709076)) (lf 3391821) (lf 927853685907243084))) (node (node (node (lf 1646737) (lf 1044959917650018318) (lf 1646737) (lf 1646737)) (node (lf 103916265447603) (lf 792721505414152224) (lf 103916265447603) (lf 103916265447603)) (lf 66528037642341) (lf 1106032)) (node (node (lf 10403111059) (lf 1022431475763118118) (lf 10403111059) (lf 10403111059)) (node (lf 13758963909) (lf 7969714100451206758426) (lf 13758963909) (lf 13758963909)) (lf 2056419) (lf 7600977387255553949740)) (node (node (lf 778273) (lf 6493974566855176880140) (lf 778273) (lf 778273)) (node (lf 52232104501263) (lf 8191183127821809025072) (lf 52232104501263) (lf 52232104501263)) (lf 9445881521099734106334) (lf 98963563511860)) (node (node (lf 11745452171) (lf 8191075022739054264334) (lf 11745452171) (lf 11745452171)) (lf 104576584825608357357961242) (lf 3195229) (lf 139651667755084)))) (node (node (node (node (lf 286731) (lf 139654889177174) (lf 286731) (lf 286731)) (node (lf 6936768500368374268044) (lf 1153040261392826382) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14967054545) (lf 3482023)) (node (node (lf 9887797105876965343236) (lf 124806382141488) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 136351858360472) (lf 140748629655590) (lf 136351858360472) (lf 136351858360472)) (lf 1958115) (lf 1117012563415990362)) (node (node (lf 1253401) (lf 1022435875286089788) (lf 1253401) (lf 1253401)) (node (lf 7047159881) (lf 8191147090228696973344) (lf 7047159881) (lf 7047159881)) (lf 2023543) (lf 15436464230)) (node (node (lf 88255274414891845003001860) (lf 8560117989505461846028) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12396576851988690042896) (lf 7674692312553558081592) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3244301) (lf 13691027532))) (node (node (node (lf 7158066364012550996100) (lf 1022398488668962828) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450033) (lf 8560009907512451268628) (lf 1450033) (lf 1450033)) (lf 843875) (lf 3506557)) (node (node (lf 927837190414786694) (lf 1022420479841370138) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12685107373) (lf 1044936278686892088) (lf 12685107373) (lf 12685107373)) (lf 16980484301) (lf 138547525812336)) (node (node (lf 1269787) (lf 1022439175163199568) (lf 1269787) (lf 1269787)) (node (lf 14698520779) (lf 7969930276531855818784) (lf 14698520779) (lf 14698520779)) (lf 141303956185273) (lf 1117019163103002726)) (node (node (lf 1384489) (lf 720658413281083406) (lf 1384489) (lf 1384489)) (node (lf 14564352197) (lf 1153049060304551992) (lf 14564352197) (lf 14564352197)) (lf 3309863) (lf 16643981412))) (node (node (node (lf 204807) (lf 124804637245454) (lf 204807) (lf 204807)) (node (lf 12550824099) (lf 720660612841209882) (lf 12550824099) (lf 12550824099)) (lf 9076870068535266394310) (lf 126455515242598)) (node (node (lf 14026940559) (lf 1044959918857977888) (lf 14026940559) (lf 14026940559)) (node (lf 1441184869865881632) (lf 140751448227920) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 13577312605488510992464) (lf 1144013272941756460)) (node (node (lf 12684894349) (lf 6789068428839538032652) (lf 12684894349) (lf 12684894349)) (node (lf 114912724033677) (lf 882795693092667428) (lf 114912724033677) (lf 114912724033677)) (lf 14020088513050675347548) (lf 139650460450868)) (node (node (lf 12416524453) (lf 7674539167076483022862) (lf 12416524453) (lf 12416524453)) (node (lf 12618104422856248672326) (lf 8560289158177139441734) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3260753) (lf 139652607983706))) (node (node (node (lf 7379454317793767374980) (lf 1022401787740766228) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 101716973625493) (lf 891800697216483360) (lf 101716973625493) (lf 101716973625493)) (lf 66528037642281) (lf 12483354736)) (node (node (lf 14161240211) (lf 1022420481317765168) (lf 14161240211) (lf 14161240211)) (node (lf 98531217785703672605851654) (lf 6789194537325686030362) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1859763) (lf 1144026467081486380)) (node (node (lf 778255) (lf 7969714092754625363980) (lf 778255) (lf 778255)) (node (lf 114912858267791) (lf 8191201142220318539824) (lf 114912858267791) (lf 114912858267791)) (lf 1148555360443678942) (lf 9150620987438333214772)) (node (node (lf 33538393350181) (lf 7305658328797149446158) (lf 33538393350181) (lf 33538393350181)) (lf 1126021967331868826) (lf 3391845) (lf 139651801858126)))) (node (node (node (node (lf 1138821) (lf 1144050659424665690) (lf 1138821) (lf 1138821)) (node (lf 8707709974640019669132) (lf 720658413683736596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14966988961) (lf 3375481)) (node (node (lf 11610988683) (lf 124807858536518) (lf 11610988683) (lf 11610988683)) (node (lf 1126003273486450858) (lf 972874286602321968) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 1859755) (lf 126452897726564)) (node (node (lf 3825475609) (lf 1022431477776384068) (lf 3825475609) (lf 3825475609)) (node (lf 15638012103) (lf 7969822190140798730272) (lf 15638012103) (lf 15638012103)) (lf 17114800375) (lf 2080942)) (node (node (lf 6641602578041397330052) (lf 7969885229540465754124) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027448525) (lf 8560172056890246201400) (lf 14027448525) (lf 14027448525)) (lf 3211535) (lf 13825343566))) (node (node (node (lf 565253) (lf 1022407284762116108) (lf 565253) (lf 565253)) (node (lf 7583703057) (lf 1153018271562596372) (lf 7583703057) (lf 7583703057)) (lf 57731139018789) (lf 94567060389932)) (node (node (lf 2214731791) (lf 1022439171539320858) (lf 2214731791) (lf 2214731791)) (node (lf 16980091053) (lf 103364160094268) (lf 16980091053) (lf 16980091053)) (lf 1957999) (lf 139654889267324)) (node (node (lf 12550627467) (lf 140752723837016) (lf 12550627467) (lf 12550627467)) (node (lf 13893197963) (lf 1153035864554209312) (lf 13893197963) (lf 13893197963)) (lf 9445854497302812360888) (lf 112162266251316)) (node (node (lf 7046766631) (lf 846759202847686670) (lf 7046766631) (lf 7046766631)) (node (lf 14564237461) (lf 8560226102284798001212) (lf 14564237461) (lf 14564237461)) (lf 3350935) (lf 136354877866086))) (node (node (node (lf 598033) (lf 1022408384407977998) (lf 598033) (lf 598033)) (node (lf 31339638579237) (lf 891797398681600026) (lf 31339638579237) (lf 31339638579237)) (lf 9076870067985174806694) (lf 102266662084660)) (node (node (lf 11879587985) (lf 1022420480512458788) (lf 11879587985) (lf 11879587985)) (node (lf 13624729795) (lf 122055857782876) (lf 13624729795) (lf 13624729795)) (lf 111830139851395718072385586) (lf 11543543852)) (node (node (lf 103364831690892) (lf 828744804203954188) (lf 103364831690892) (lf 103364831690892)) (node (lf 8707800064226900869260) (lf 6789194543922755797030) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 141304224653501) (lf 1144026467618357300)) (node (node (lf 15637881001) (lf 1153006176531857422) (lf 15637881001) (lf 15637881001)) (node (lf 2040025) (lf 140751447752784) (lf 2040025) (lf 2040025)) (lf 3211609) (lf 927853680941187148))) (node (node (node (lf 1812062219) (lf 1022413882368851988) (lf 1812062219) (lf 1812062219)) (node (lf 9002839869819446395028) (lf 999887088273571872) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 136355080093864) (lf 113258624057422)) (node (node (lf 10182836929063844724740) (lf 1044959919931719728) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1035937878814244998) (lf 7674674281662374150170) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 8389599349) (lf 139649520156716)) (node (node (lf 1335331) (lf 7231862344203410636812) (lf 1335331) (lf 1335331)) (node (lf 8781650092566125297862) (lf 8560172052492199690288) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 141304291885304) (lf 1144052855897817140)) (node (node (lf 90673421238059478307651596) (lf 792711605917188110) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 191321265094732) (lf 3408231) (lf 1117005965339426894)))) (node (node (node (node (lf 1335431) (lf 139653412601956) (lf 1335431) (lf 1335431)) (node (lf 131403519221927) (lf 999881590581215252) (lf 131403519221927) (lf 131403519221927)) (lf 17248755873) (lf 3473785)) (node (node (lf 13758734477) (lf 124809469149278) (lf 13758734477) (lf 13758734477)) (node (lf 1126002723126591642) (lf 140749300744240) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1941613) (lf 136348502524004)) (node (node (lf 12416393367) (lf 1022431477910601798) (lf 12416393367) (lf 12416393367)) (node (lf 14564335817) (lf 7231970441589584003104) (lf 14564335817) (lf 14564335817)) (lf 66527500640313) (lf 1035941175670653006)) (node (node (lf 810742502202318980) (lf 140746884349964) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14027432081) (lf 7969930289725995352120) (lf 14027432081) (lf 14027432081)) (lf 3277077) (lf 16643981398))) (node (node (node (lf 1613957) (lf 1022420478901846028) (lf 1613957) (lf 1613957)) (node (lf 97318457409704) (lf 1153024868632461332) (lf 97318457409704) (lf 97318457409704)) (lf 1892455) (lf 98967724548148)) (node (node (lf 3288473613) (lf 1022408385615937568) (lf 3288473613) (lf 3288473613)) (node (lf 499745) (lf 936857584211198022) (lf 499745) (lf 499745)) (lf 17114718439) (lf 95669055045676)) (node (node (lf 10805797013) (lf 1044959923018727518) (lf 10805797013) (lf 10805797013)) (node (lf 1679437) (lf 140748226527264) (lf 1679437) (lf 1679437)) (lf 9445854496202495295672) (lf 12080414772)) (node (node (lf 3825606697) (lf 972859992414289934) (lf 3825606697) (lf 3825606697)) (node (lf 118761350267028) (lf 8560226106682844512324) (lf 118761350267028) (lf 118761350267028)) (lf 3260741) (lf 2080880))) (node (node (node (lf 1384583) (lf 1022425976594284558) (lf 1384583) (lf 1384583)) (node (lf 33538661720085) (lf 1044919786012475418) (lf 33538661720085) (lf 33538661720085)) (lf 57731273498665) (lf 1035926879402246196)) (node (node (lf 1204243) (lf 1044959919126413348) (lf 1204243) (lf 1204243)) (node (lf 11953832472922519257092) (lf 140752387752030) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 2007219) (lf 927843789363068972)) (node (node (lf 270363) (lf 999881590044344332) (lf 270363) (lf 270363)) (node (lf 1695823) (lf 8560118003799113007142) (lf 1695823) (lf 1695823)) (lf 1139548161054703804) (lf 1144027567130001460)) (node (node (lf 12550774955) (lf 6936696425724523053070) (lf 12550774955) (lf 12550774955)) (node (lf 16711884953) (lf 140753058463836) (lf 16711884953) (lf 16711884953)) (lf 3359067) (lf 981896876469731404))) (node (node (node (lf 13624254603) (lf 1022425976996937748) (lf 13624254603) (lf 13624254603)) (node (lf 3825639449) (lf 846766899965952036) (lf 3825639449) (lf 3825639449)) (lf 136355079848104) (lf 139651802259534)) (node (node (lf 12147957909) (lf 1130517868027969592) (lf 12147957909) (lf 12147957909)) (node (lf 4899528773) (lf 1153035864151556122) (lf 4899528773) (lf 4899528773)) (lf 8389566517) (lf 139649520271404)) (node (node (lf 12013838499) (lf 6789194529629104635916) (lf 12013838499) (lf 12013838499)) (node (lf 8781650092566125265038) (lf 936845485690978352) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3547567) (lf 14631256154)) (node (node (lf 103915728511141) (lf 8191183109130111352846) (lf 103915728511141) (lf 103915728511141)) (lf 6376087639) (lf 3211625) (lf 126450683117654))))) (node (node (node (node (node (lf 286727) (lf 1117019159478976598) (lf 286727) (lf 286727)) (node (lf 130304007577741) (lf 7969930266636251168782) (lf 130304007577741) (lf 130304007577741)) (lf 17114587343) (lf 3408241)) (node (node (lf 13624369291) (lf 87970997362720) (lf 13624369291) (lf 13624369291)) (node (lf 136351858458792) (lf 891803995751366694) (lf 136351858458792) (lf 136351858458792)) (lf 1941731) (lf 17046757462)) (node (node (lf 83573018345606) (lf 140754334187576) (lf 83573018345606) (lf 83573018345606)) (node (lf 7047028805) (lf 6789149504627947126816) (lf 7047028805) (lf 7047028805)) (lf 2072821) (lf 1523886)) (node (node (lf 55528894341157) (lf 6936804511016068513804) (lf 55528894341157) (lf 55528894341157)) (node (lf 62127843434513) (lf 140749300269104) (lf 62127843434513) (lf 62127843434513)) (lf 3326217) (lf 16912957564))) (node (node (node (lf 1335443) (lf 9298276032309361573990) (lf 1335443) (lf 1335443)) (node (lf 1071953480082866318) (lf 6789122476433113088020) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 140752388227232) (lf 3416479)) (node (node (lf 783705509597364358) (lf 1022408385213284378) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 68723570810925) (lf 972878684648833080) (lf 68723570810925) (lf 68723570810925)) (lf 7315693613) (lf 1117019160485757030)) (node (node (lf 14563942553) (lf 140752723689542) (lf 14563942553) (lf 14563942553)) (node (lf 6107521035) (lf 8560172043696106668064) (lf 6107521035) (lf 6107521035)) (lf 136905775325369) (lf 119858445287514)) (node (node (lf 8486285992611741450374) (lf 8191020979543525720078) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1728659) (lf 140749837140024) (lf 1728659) (lf 1728659)) (lf 3309861) (lf 17047437402))) (node (node (node (lf 1237127) (lf 1044959917515800588) (lf 1237127) (lf 1237127)) (node (lf 12550840499) (lf 1153040261795479572) (lf 12550840499) (lf 12550840499)) (lf 131407277777063) (lf 11678048342)) (node (node (lf 9731956877) (lf 1022431475360464928) (lf 9731956877) (lf 9731956877)) (node (lf 4094107681) (lf 972891878788366416) (lf 4094107681) (lf 4094107681)) (lf 16040714415) (lf 837768498280562732)) (node (node (lf 12684845197) (lf 7674485122781442850828) (lf 12684845197) (lf 12684845197)) (node (lf 100344827939109294114947140) (lf 7674674287159932289060) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2056411) (lf 927843789899939892)) (node (node (lf 12416524455) (lf 5903651735997144842254) (lf 12416524455) (lf 12416524455)) (node (lf 52232775721031) (lf 1153035867104346182) (lf 52232775721031) (lf 52232775721031)) (lf 3457359) (lf 981897980947415118))) (node (node (node (lf 1384601) (lf 140752723230734) (lf 1384601) (lf 1384601)) (node (lf 103915996995749) (lf 828750302433181728) (lf 103915996995749) (lf 103915996995749)) (lf 62129454227529) (lf 16644104312)) (node (node (lf 12013723795) (lf 1044959919260631078) (lf 12013723795) (lf 12013723795)) (node (lf 918844288368394372) (lf 8191075029336124031002) (lf 918844288368394372) (lf 918844288368394372)) (lf 2056403) (lf 918828887755554860)) (node (node (lf 221199) (lf 6789122472035066576908) (lf 221199) (lf 221199)) (node (lf 100949364644899552838074382) (lf 8560118009296671146032) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1153061709118619886) (lf 1116991671688265780)) (node (node (lf 12550758563) (lf 8560009904213916385294) (lf 12550758563) (lf 12550758563)) (lf 104576584825607806998102042) (lf 3342685) (lf 1035940071998275660)))) (node (node (node (node (lf 548875) (lf 1035947767908565082) (lf 548875) (lf 548875)) (node (lf 8707709976289488486564) (lf 1153043559927758862) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 17248805081) (lf 3424627)) (node (node (lf 81000834017446539126980612) (lf 124806919012408) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1116994424494424216) (lf 828759098526203952) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 1958091) (lf 1135026961925505114)) (node (node (lf 2214797333) (lf 124807186972732) (lf 2214797333) (lf 2214797333)) (node (lf 13490512069) (lf 1153018272367902752) (lf 13490512069) (lf 13490512069)) (lf 8121147495) (lf 1425520)) (node (node (lf 99517145063587) (lf 1153024868095590412) (lf 99517145063587) (lf 99517145063587)) (node (lf 101553901283135817486237712) (lf 8560136028093227171896) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3260685) (lf 13691125836))) (node (node (node (lf 106501) (lf 124804637229068) (lf 106501) (lf 106501)) (node (lf 7583703085) (lf 1153009475469443092) (lf 7583703085) (lf 7583703085)) (lf 1892579) (lf 3539325)) (node (node (lf 927837190347636870) (lf 1022425977399590938) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 16980091067) (lf 140749837615160) (lf 16980091067) (lf 16980091067)) (lf 16980484269) (lf 17046757488)) (node (node (lf 6107127827) (lf 1044959922079203408) (lf 6107127827) (lf 6107127827)) (node (lf 13758980235) (lf 936836689597956128) (lf 13758980235) (lf 13758980235)) (lf 141303956054201) (lf 138550143058032)) (node (node (lf 2751782949) (lf 738672811790598158) (lf 2751782949) (lf 2751782949)) (node (lf 14564352149) (lf 882808887232200764) (lf 14564352149) (lf 14564352149)) (lf 3457325) (lf 16912449636))) (node (node (node (lf 598023) (lf 1022401787338113038) (lf 598023) (lf 598023)) (node (lf 12550824083) (lf 792718206879268890) (lf 12550824083) (lf 12550824083)) (lf 9076870068535266394278) (lf 11678048368)) (node (node (lf 10805715085) (lf 140752723378208) (lf 10805715085) (lf 10805715085)) (node (lf 4765294659) (lf 999917874599149656) (lf 4765294659) (lf 4765294659)) (lf 13577312605488510992432) (lf 12483657772)) (node (node (lf 12684796045) (lf 720658413146865676) (lf 12684796045) (lf 12684796045)) (node (lf 130305886822541) (lf 1153035864822644772) (lf 130305886822541) (lf 130305886822541)) (lf 14020088513050675347516) (lf 7600977391653600460852)) (node (node (lf 15637749925) (lf 7969687072256372719630) (lf 15637749925) (lf 15637749925)) (node (lf 1777753) (lf 1153043563685855302) (lf 1777753) (lf 1777753)) (lf 3342673) (lf 17047175268))) (node (node (node (lf 1138699) (lf 1022405086275698708) (lf 1138699) (lf 1138699)) (node (lf 103915996881045) (lf 936836693490270240) (lf 103915996881045) (lf 103915996881045)) (lf 108807751456828358694338600) (lf 927853682484691020)) (node (node (lf 7748434236364146507923) (lf 1022425978875985968) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 127007486173379) (lf 6936768489915630878746) (lf 127007486173379) (lf 127007486173379)) (lf 1728691) (lf 9298086849239174463532)) (node (node (lf 1318945) (lf 720652912367501324) (lf 1318945) (lf 1318945)) (node (lf 122609573945487) (lf 1153024870511509552) (lf 122609573945487) (lf 122609573945487)) (lf 17249067261) (lf 1144040761269731380)) (node (node (lf 26941055082509) (lf 1153012773601722382) (lf 26941055082509) (lf 26941055082509)) (lf 1126021967331803290) (lf 3424613) (lf 1144034165944696910)))) (node (node (node (node (lf 1204357) (lf 126451354222692) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488437388) (lf 792716007721795604) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 17248805025) (lf 3408249)) (node (node (lf 13758472331) (lf 124808529625168) (lf 13758472331) (lf 13758472331)) (node (lf 1126003273486450842) (lf 96767090327600) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 2056363) (lf 7517011975)) (node (node (lf 5972959257) (lf 124807723843652) (lf 5972959257) (lf 5972959257)) (node (lf 14027399365) (lf 828750298540867616) (lf 14027399365) (lf 14027399365)) (lf 16712130791) (lf 138550948774012)) (node (node (lf 774711505958748292) (lf 7969930265536739541004) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14027448521) (lf 7674737348549831868472) (lf 14027448521) (lf 14027448521)) (lf 3178773) (lf 136353267253326))) (node (node (node (lf 1155205) (lf 1022408384273760268) (lf 1155205) (lf 1155205)) (node (lf 97318524526761) (lf 7674674278363839266836) (lf 97318524526761) (lf 97318524526761)) (lf 107598678076773038304280644) (lf 1116987273641295877)) (node (node (lf 3288473615) (lf 1044959918455324698) (lf 3288473615) (lf 3288473615)) (node (lf 1135011022429913260) (lf 999902481436360764) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 7584211047) (lf 11678351404)) (node (node (lf 14698111115) (lf 124809468690524) (lf 14698111115) (lf 14698111115)) (node (lf 14698504387) (lf 8560262115688654241824) (lf 14698504387) (lf 14698504387)) (lf 9445854497302812229816) (lf 113261777895476)) (node (node (lf 3288670245) (lf 882787999866716174) (lf 3288670245) (lf 3288670245)) (node (lf 16443449493) (lf 1153035866433257532) (lf 16443449493) (lf 16443449493)) (lf 3522881) (lf 17047535718))) (node (node (node (lf 79791760605869320014184452) (lf 1022413881966198798) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538930286629) (lf 936833394955386906) (lf 33538930286629) (lf 33538930286629)) (lf 1908841) (lf 927840488345157684)) (node (node (lf 14027071633) (lf 1022425978070679588) (lf 14027071633) (lf 14027071633)) (node (lf 14161600707) (lf 127553416003676) (lf 14161600707) (lf 14161600707)) (lf 2023669) (lf 11543642156)) (node (node (lf 103364428988556) (lf 891795198987255820) (lf 103364428988556) (lf 103364428988556)) (node (lf 1062963875027697804) (lf 7674638259462424887334) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1153060609606975724) (lf 8043708256622689763380)) (node (node (lf 1400875) (lf 6051252710184853962766) (lf 1400875) (lf 1400875)) (node (lf 1777817) (lf 1153043564356943952) (lf 1777817) (lf 1777817)) (lf 3227993) (lf 9150512914241415659596))) (node (node (node (lf 9597722763) (lf 1022418280415428628) (lf 9597722763) (lf 9597722763)) (node (lf 9002857884217955877012) (lf 1044923084547358752) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 128108541313192) (lf 113258758275150)) (node (node (lf 1243022085866012676) (lf 140752723509296) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1035941177416278150) (lf 1153022670011826202) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 8121131109) (lf 9150566939844758159404)) (node (node (lf 2617548835) (lf 8560027917512914272268) (lf 2617548835) (lf 2617548835)) (node (lf 8191291231262545068174) (lf 7674737344151785357360) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3227907) (lf 13691732044)) (node (node (lf 103915728511147) (lf 1153018271159943182) (lf 103915728511147) (lf 103915728511147)) (lf 191323345494092) (lf 3424615) (lf 139651801972814)))) (node (node (node (node (lf 1597575) (lf 17046569060) (lf 1597575) (lf 1597575)) (node (lf 131403519221903) (lf 1044917586855002132) (lf 131403519221903) (lf 131403519221903)) (lf 17248690337) (lf 3187075)) (node (node (lf 7527046280383705464964) (lf 127558583763048) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1548349) (lf 846777895082229816) (lf 1548349) (lf 1548349)) (lf 7584194661) (lf 17046741092)) (node (node (lf 14563877015) (lf 1022435875957178438) (lf 14563877015) (lf 14563877015)) (node (lf 15638077641) (lf 7674692299359418548256) (lf 15638077641) (lf 15638077641)) (lf 13872496543863466164280) (lf 113261375520846)) (node (node (lf 1368103) (lf 1153049057351761932) (lf 1368103) (lf 1368103)) (node (lf 941365585509941392) (lf 936849883737489464) (lf 941365585509941392) (lf 941365585509941392)) (lf 3293461) (lf 2080854))) (node (node (node (lf 122887) (lf 1022425976460066828) (lf 122887) (lf 122887)) (node (lf 97318457409680) (lf 8191246162823429537812) (lf 97318457409680) (lf 97318457409680)) (lf 57731273252903) (lf 1425541)) (node (node (lf 5435957261) (lf 1022413883174158368) (lf 5435957261) (lf 5435957261)) (node (lf 466993) (lf 972886381230227526) (lf 466993) (lf 466993)) (lf 16040911055) (lf 981880387821846572)) (node (node (lf 10805797005) (lf 140752723886174) (lf 10805797005) (lf 10805797005)) (node (lf 51132727140421) (lf 1153043561135718432) (lf 51132727140421) (lf 51132727140421)) (lf 1024123) (lf 12080513076)) (node (node (lf 7046832169) (lf 82472902295566) (lf 7046832169) (lf 7046832169)) (node (lf 134154915823764) (lf 1153035866970128452) (lf 134154915823764) (lf 134154915823764)) (lf 3293509) (lf 138555109113976))) (node (node (node (lf 1646727) (lf 1022431474152505358) (lf 1646727) (lf 1646727)) (node (lf 93091568025198314593337380) (lf 140747824349210) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 66528037642343) (lf 1116991671687872519)) (node (node (lf 1812111379) (lf 140752723410980) (lf 1812111379) (lf 1812111379)) (node (lf 11953940559313576148996) (lf 140753058840680) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 2023651) (lf 981886984891613228)) (node (node (lf 6375612443) (lf 1044917586318131212) (lf 6375612443) (lf 6375612443)) (node (lf 52232238784583) (lf 140748629180454) (lf 52232238784583) (lf 52232238784583)) (lf 141304358953199) (lf 139650057027636)) (node (node (lf 11611234443) (lf 7231844330904412749838) (lf 11611234443) (lf 11611234443)) (node (lf 1794139) (lf 1153049062854688862) (lf 1794139) (lf 1794139)) (lf 3440987) (lf 1035940071327170636))) (node (node (node (lf 10403045515) (lf 1022431474555158548) (lf 10403045515) (lf 10403045515)) (node (lf 8120639541) (lf 936838892513525796) (lf 8120639541) (lf 8120639541)) (lf 909387) (lf 126452897726550)) (node (node (lf 1253525) (lf 1022435875017654328) (lf 1253525) (lf 1253525)) (node (lf 5436416071) (lf 1153040262198132762) (lf 5436416071) (lf 5436416071)) (lf 7852564533) (lf 1035922479812231212)) (node (node (lf 11476983971) (lf 7231916387398939181068) (lf 11476983971) (lf 11476983971)) (node (lf 8781650092016033906830) (lf 8191291214212866113584) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3211529) (lf 1523812)) (node (node (lf 97318390243469) (lf 1153022669206519822) (lf 97318390243469) (lf 97318390243469)) (lf 6376087631) (lf 3228009) (lf 136347495727190))))) (node (node (node (node (node (lf 548871) (lf 136347495825494) (lf 548871) (lf 548871)) (node (lf 103915460010125) (lf 1153035863346249742) (lf 103915460010125) (lf 103915460010125)) (lf 140202699612367) (lf 3441009)) (node (node (lf 7453250302387237781643) (lf 124805308399648) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 136351858458776) (lf 972868789044183078) (lf 136351858458776) (lf 136351858458776)) (lf 1941707) (lf 1035947770123173978)) (node (node (lf 10201784454) (lf 1022425979681292348) (lf 10201784454) (lf 10201784454)) (node (lf 5973352521) (lf 8560036935707285307424) (lf 5973352521) (lf 5973352521)) (lf 16980549813) (lf 1425494)) (node (node (lf 88253503491431971867082756) (lf 7231952416195958210572) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 62127843418185) (lf 1153043562209460272) (lf 62127843418185) (lf 62127843418185)) (lf 3178765) (lf 2080954))) (node (node (node (lf 1597587) (lf 1144050660229972070) (lf 1597587) (lf 1597587)) (node (lf 1071953480082833550) (lf 7674566191972782178324) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 140751985574048) (lf 3441021)) (node (node (lf 927820697673220230) (lf 1022413882771505178) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103916399665325) (lf 101165136838712) (lf 103916399665325) (lf 103916399665325)) (lf 8389501005) (lf 1135033558995271782)) (node (node (lf 14564139161) (lf 1022435876628267088) (lf 14564139161) (lf 14564139161)) (node (lf 13893214411) (lf 1153029267484344352) (lf 13893214411) (lf 13893214411)) (lf 136905641107641) (lf 1117012566033236058)) (node (node (lf 1035920284480454790) (lf 1153002877996924942) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698569923) (lf 8560289150480558047288) (lf 14698569923) (lf 14698569923)) (lf 3162407) (lf 15435874404))) (node (node (node (lf 1368199) (lf 140752723214348) (lf 1368199) (lf 1368199)) (node (lf 12148170915) (lf 140747421220884) (lf 12148170915) (lf 12148170915)) (lf 128108608413863) (lf 119858445475930)) (node (node (lf 10805715087) (lf 1022435873407041568) (lf 10805715087) (lf 10805715087)) (node (lf 4094042145) (lf 999913476552638544) (lf 4094042145) (lf 4094042145)) (lf 62129722499121) (lf 7527082324569524437036)) (node (node (lf 10805747853) (lf 7969633027961332547596) (lf 10805747853) (lf 10805747853)) (node (lf 112713566560397) (lf 8560118002699601379364) (lf 112713566560397) (lf 112713566560397)) (lf 2056379) (lf 102266661797940)) (node (node (lf 15637749927) (lf 6493947546356924235790) (lf 15637749927) (lf 15637749927)) (node (lf 65426915254343) (lf 8191327255104513048646) (lf 65426915254343) (lf 65426915254343)) (lf 3211601) (lf 113262180728910))) (node (node (node (lf 1646745) (lf 140754333843470) (lf 1646745) (lf 1646745)) (node (lf 103916265447589) (lf 846764700942696480) (lf 103916265447589) (lf 103916265447589)) (lf 62129454227497) (lf 16912539772)) (node (node (lf 14161207443) (lf 140752723427366) (lf 14161207443) (lf 14161207443)) (node (lf 1630279) (lf 1153009475872096282) (lf 1630279) (lf 1630279)) (lf 2056371) (lf 8043699245025388494892)) (node (node (lf 6375563279) (lf 7231844329804901122060) (lf 6375563279) (lf 6375563279)) (node (lf 114912858300559) (lf 1153022671488221232) (lf 114912858300559) (lf 114912858300559)) (lf 1153061709118619870) (lf 139650057142324)) (node (node (lf 12550758539) (lf 1153009475066789902) (lf 12550758539) (lf 12550758539)) (lf 122610245066907) (lf 3318163) (lf 9150621000632472748108)))) (node (node (node (node (lf 286739) (lf 139652607279194) (lf 286739) (lf 286739)) (node (lf 8707655931444491223180) (lf 1153049057485979662) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14967054497) (lf 3506547)) (node (node (lf 9887797121270128132100) (lf 124807187447868) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 103916399648923) (lf 882802294054748208) (lf 103916399648923) (lf 103916399648923)) (lf 1958059) (lf 139652607565914)) (node (node (lf 3825410069) (lf 1022439173821022268) (lf 3825410069) (lf 3825410069)) (node (lf 14027399367) (lf 7231952427191074488352) (lf 14027399367) (lf 14027399367)) (lf 8121147479) (lf 16644423800)) (node (node (lf 99517413499043) (lf 1153029266142167052) (lf 99517413499043) (lf 99517413499043)) (node (lf 12396716465226540187664) (lf 1153024871048380472) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3326221) (lf 17047322700))) (node (node (node (lf 172037) (lf 1022401787203895308) (lf 172037) (lf 172037)) (node (lf 62125695672337) (lf 8560027921910960783380) (lf 62125695672337) (lf 62125695672337)) (lf 1859779) (lf 3383707)) (node (node (lf 1187857) (lf 1022431474957811738) (lf 1187857) (lf 1187857)) (node (lf 12685058221) (lf 882808891124514876) (lf 12685058221) (lf 12685058221)) (lf 15906480301) (lf 1135043454599921784)) (node (node (lf 12550627475) (lf 140752723771472) (lf 12550627475) (lf 12550627475)) (node (lf 13893198019) (lf 8191291205416773091360) (lf 13893198019) (lf 13893198019)) (lf 136904835801273) (lf 17047076976)) (node (node (lf 3288670247) (lf 792716007319142414) (lf 3288670247) (lf 3288670247)) (node (lf 14161584277) (lf 8560181066288524214332) (lf 14161584277) (lf 14161584277)) (lf 3424565) (lf 2080868))) (node (node (node (lf 204817) (lf 1022405085873045518) (lf 204817) (lf 204817)) (node (lf 837768498751226002) (lf 828747003898298394) (lf 837768498751226002) (lf 837768498751226002)) (lf 8781695141208057757862) (lf 17047076999)) (node (node (lf 11879456909) (lf 1022408385884373028) (lf 11879456909) (lf 11879456909)) (node (lf 13356277955) (lf 1044953870872936536) (lf 13356277955) (lf 13356277955)) (lf 13577312605488510795824) (lf 11543429164)) (node (node (lf 87971266199692) (lf 738672811656380428) (lf 87971266199692) (lf 87971266199692)) (node (lf 1062963875027697860) (lf 140748494962724) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 14020088513050138345532) (lf 918833286741590068)) (node (node (lf 12416589993) (lf 8191048001141289992206) (lf 12416589993) (lf 12416589993)) (node (lf 1549304248486395928) (lf 1153049061244076102) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3424599) (lf 17047175280))) (node (node (node (lf 1006739467) (lf 1022407285298987028) (lf 1006739467) (lf 1006739467)) (node (lf 6936804533563976614036) (lf 972865490509299744) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 108807751488355205487591464) (lf 139651668041804)) (node (node (lf 1220629) (lf 1022431476434206768) (lf 1220629) (lf 1220629)) (node (lf 927851487757353094) (lf 7231916395095520575514) (lf 927851487757353094) (lf 927851487757353094)) (lf 9224480056518695862450) (lf 1144027566593130540)) (node (node (lf 1319065) (lf 8560009903114404757516) (lf 1319065) (lf 1319065)) (node (lf 113813078204559) (lf 7674728336952530599984) (lf 113813078204559) (lf 113813078204559)) (lf 17249067257) (lf 1116991671688364084)) (node (node (lf 33538393350157) (lf 6789194530728616263694) (lf 33538393350157) (lf 33538393350157)) (lf 1126020317460381850) (lf 3457381) (lf 1035941170838798414)))) (node (node (node (node (lf 1138823) (lf 1117019159478976612) (lf 1138823) (lf 1138823)) (node (lf 97318524510351) (lf 828744804740825108) (lf 97318524510351) (lf 97318524510351)) (lf 17248755921) (lf 3424633)) (node (node (lf 11611021453) (lf 124809066496088) (lf 11611021453) (lf 11611021453)) (node (lf 1126003273486385306) (lf 999895884366594096) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 1663147) (lf 9060614244)) (node (node (lf 5973155865) (lf 1044959921273897028) (lf 5973155865) (lf 5973155865)) (node (lf 14564270277) (lf 8560118000500578123808) (lf 14564270277) (lf 14564270277)) (lf 17114783975) (lf 113261375307854)) (node (node (lf 810740302977712260) (lf 1153035863212032012) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14027448465) (lf 8191246182614638837816) (lf 14027448465) (lf 14027448465)) (lf 3195157) (lf 819286))) (node (node (node (lf 1220741) (lf 1022413881831981068) (lf 1220741) (lf 1220741)) (node (lf 97318524526737) (lf 8560117993903508357140) (lf 97318524526737) (lf 97318524526737)) (lf 107598678076773038304280612) (lf 1116987273641295879)) (node (node (lf 5435957263) (lf 140752723329050) (lf 5435957263) (lf 5435957263)) (node (lf 499769) (lf 1044938477710147644) (lf 499769) (lf 499769)) (lf 7584211023) (lf 102266259734572)) (node (node (lf 14698373275) (lf 127558583386204) (lf 14698373275) (lf 14698373275)) (node (lf 14698504331) (lf 1153040262600785952) (lf 14698504331) (lf 14698504331)) (lf 9187586568371679461560) (lf 12080300084)) (node (node (lf 3825541157) (lf 891795199121473550) (lf 3825541157) (lf 3825541157)) (node (lf 16443285653) (lf 1153049060572987452) (lf 16443285653) (lf 16443285653)) (lf 3195205) (lf 16643981424))) (node (node (node (lf 1187975) (lf 1022418280012775438) (lf 1187975) (lf 1187975)) (node (lf 33538930286613) (lf 972862191974416410) (lf 33538930286613) (lf 33538930286613)) (lf 62129454243941) (lf 98965106901044)) (node (node (lf 14027202705) (lf 1022431475628900388) (lf 14027202705) (lf 14027202705)) (node (lf 8338874188302428700867) (lf 17181098076) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 2007267) (lf 138550008840236)) (node (node (lf 103364831641740) (lf 936831195261042700) (lf 103364831641740) (lf 103364831641740)) (node (lf 1062962225558880396) (lf 8560081975002093977638) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1153060609606975676) (lf 8486430114392524308532)) (node (node (lf 11745468587) (lf 6493974567954688507918) (lf 11745468587) (lf 11745468587)) (node (lf 16711884953) (lf 1153049061915164752) (lf 16711884953) (lf 16711884953)) (lf 3277145) (lf 9298086866831360507980))) (node (node (node (lf 10403029131) (lf 1022420479438716948) (lf 10403029131) (lf 10403029131)) (node (lf 9002857885867424645268) (lf 140748227002400) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1117020816129196200) (lf 1117005966346223694)) (node (node (lf 1243022086067363844) (lf 1022420481854636088) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1035941177349128326) (lf 1153030366593335322) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8121131061) (lf 1144034163662995500)) (node (node (lf 11208532131) (lf 1153011673955860492) (lf 11208532131) (lf 11208532131)) (node (lf 8781587041621250719886) (lf 1153030368069730352) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 3416479) (lf 13825949774)) (node (node (lf 97318390292621) (lf 7305739393590442262542) (lf 97318390292621) (lf 97318390292621)) (lf 1826911) (lf 3457383) (lf 1144050658619359310)))) (node (node (node (node (lf 1204363) (lf 1135043453861691492) (lf 1204363) (lf 1204363)) (node (lf 792729753094504590) (lf 140747555897364) (lf 792729753094504590) (lf 792729753094504590)) (lf 140752388292816) (lf 3219847)) (node (node (lf 1171471) (lf 17181728918) (lf 1171471) (lf 1171471)) (node (lf 4094074925) (lf 882806692101259320) (lf 4094074925) (lf 4094074925)) (lf 8389533805) (lf 17046757476)) (node (node (lf 12416393365) (lf 124807858061382) (lf 12416393365) (lf 12416393365)) (node (lf 15638143177) (lf 1153024869437767712) (lf 15638143177) (lf 15638143177)) (lf 13872496542763149099064) (lf 1117005968963469390)) (node (node (lf 10847144904496058220550) (lf 675621317495652366) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6107619411) (lf 8191291218610912624696) (lf 6107619411) (lf 6107619411)) (lf 3326229) (lf 14630551642))) (node (node (node (lf 319495) (lf 1022431474018287628) (lf 319495) (lf 319495)) (node (lf 97318457376912) (lf 7969930269934786052116) (lf 97318457376912) (lf 97318457376912)) (lf 108203214782563847118798918) (lf 1425543)) (node (node (lf 3288604689) (lf 1022418281220735008) (lf 3288604689) (lf 3288604689)) (node (lf 466977) (lf 999907978994499654) (lf 466977) (lf 466977)) (lf 16040911023) (lf 1135002775152721964)) (node (node (lf 12684894363) (lf 140753059471464) (lf 12684894363) (lf 12684894363)) (node (lf 44535388872717) (lf 1153049058693939232) (lf 44535388872717) (lf 44535388872717)) (lf 1007707) (lf 136351522422836)) (node (node (lf 7046897705) (lf 999881590178562062) (lf 7046897705) (lf 7046897705)) (node (lf 1098997070428668052) (lf 140750642446404) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 3342661) (lf 17047683192))) (node (node (node (lf 1253521) (lf 1022435872199081998) (lf 1253521) (lf 1253521)) (node (lf 93091568025196665124454420) (lf 738678309885607968) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 62129454243913) (lf 139650057429044)) (node (node (lf 10134659219) (lf 1022413883576811558) (lf 10134659219) (lf 10134659219)) (node (lf 11953940561512800755716) (lf 6789122479731647971354) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 2023635) (lf 1135009372222488620)) (node (node (lf 270351) (lf 140747555831820) (lf 270351) (lf 270351)) (node (lf 44535523106831) (lf 7231952435987167510576) (lf 44535523106831) (lf 44535523106831)) (lf 141304358953183) (lf 1144034164199866420)) (node (node (lf 11745452195) (lf 7674566188674247294990) (lf 11745452195) (lf 11745452195)) (lf 52233044189211) (lf 3473755) (lf 112157703045196))) (node (node (node (lf 11476787339) (lf 124804502618132) (lf 11476787339) (lf 11476787339)) (node (lf 136901614280873) (lf 90170020560932) (lf 136901614280873) (lf 136901614280873)) (lf 614443) (lf 9060614230)) (node (node (lf 12147957909) (lf 124806918537272) (lf 12147957909) (lf 12147957909)) (node (lf 5973286983) (lf 1153049058291286042) (lf 5973286983) (lf 5973286983)) (lf 16980582645) (lf 9150620983040286703660)) (node (node (lf 12013854883) (lf 7674638245168773726220) (lf 12013854883) (lf 12013854883)) (node (lf 1712209) (lf 8560226095687728234544) (lf 1712209) (lf 1712209)) (lf 3227913) (lf 15436562534)) (node (node (lf 130304007577765) (lf 1153024868229808142) (lf 130304007577765) (lf 130304007577765)) (lf 6376054863) (lf 3309929) (lf 138546787418198))))))
set_option maxRecDepth 524288 in
private def p19864 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbc07b42df80660b7a07ac02f01e903c601780f085d701041754441885611022e1c6250b8517ae31285ea8bdb18bc2f845bb8c0616ea2d1c6030b451636301858c8b97180c2e540118c2200422f4c6110bf916e630885b88b5318442d445998c2216622e0c6110b8117462f485d08bcf182c30445e58c32185a2d7c6190b5d178e30c85ec8b6716cc2f245bf8b6616fa2ecc5b30bb117362d985cc8b6f179c2ff45ab8bce16aa2d2c5e70b49169e30f85e28b0b187c2db45838c3a169a269c60f09a501562c280548afb160c02a45758afa0152008c5750021152e29e854a8aa314f42a8454f8a7a153a1f2c53f07c90f8629f83e087c714fc1f14437885210da60ec0451839310e0218c4e986f12bc61b42878a8e0a1a619c40718bd30c62618c428a8315046194c138092304a608c045186130362a38c1097e30704606456b83a62fc20d1c0470345069e02381a685e7012417942f180920bc2177c04905dd0bd602482f485ef012417b45678a86159a2b2c5430ac915a62a185688ac7150c2b145458a8615aa0cac03903290fb62a283ec87d715141f5429b8a8e0a6a1f4c54507d10fbe2a283ee98a7151462945578a82155a0c0c43103010b5e21782d68153010c05440ad808602b2229c42d08a504260228108820f011408340ab808602aa052c0430149029e02180a6813b00d404e4103808a040a228c42d08a1113e216844e889b10b4226444b885a112a0c9c0390325066e01c819a832f00e40cb419980720662172c03b05c90a4e2a38292852b151c14a42978a8e0a5a14cc54705310a9629e82a48ab315042ac45558a8215521b3c04306cd28f601c8a3c834b011c0d24ca380c211d20f5c1ef03d625da650c4a50f41327e1e98538993b02fc0618b1099371ec464cc4590f512cfe1648b3e992f2c34578815913e9324e6498adc992b029403f80810931324e54d84c915951cb65c48b830a362d9a35fc72d045a1afa648c2f3085e0b542774c8f892612440438c2a991b2c7c5c782c916d932260ab815100ee02721b3c0cb06ce32225f7c1d7019603441118bef041d322e26b84dd0a61322604080a698f3010c023822298cb14046324c7180460ccc6384a4183b60aac09e82108a77140463c45398a72135429d4a3d80b6006c0cb49a5948226941af8a3c990f13e4251854d8a7a153251dc51318b116b630585ac8bdf2d2451d8259171d171630585c48b6313b41e0425d84ba17bc30585b0990b075c1074c83835a2392639cc7300a9320610b829a98ff0154639809098fb0f4c2984c7b8c1617ba63cc3d3077d15fe308857f00a93186630805498c701546318186830713e4251842904e609c40c1829d086e153463bc5ed0c32189a63ac11b00d531a66358535024631a22c0c58100a9165e30f859698e716242be4c7185e60df2637c4fd0c1b186430684d28bab18442ea45918c3a1642636c5c70b13187c2c44c6b824a31a6069806a98cf0354035474785421d1a632c3d70a69318e2d0857c8b03160407886030b3531862bf86110b912f8e093806a878715045f141b5836a061a1ddc3bb09b20f0a62fc54509820cc42b584df07d1317616a82cf07710a1e155828698b70934125832898b3150c261856498af150c28b84bb0ac9306e2a28c1a98ab150460d4c41988215922e7c6190b9d314e1d083e898a3035c03545f78c1617da627c0c9014d3136174843e98970b840154c49839e0a32623c327069d30be18c806a97c3151c5ef829917c2092c1268c2e982b305402a4bdf8a8e125c0f281e717bd31160e684789887151c2b44c4189c20a4a311c547026e0fb41f5849709da0a6a2bbc5770c452fa62a38be8987f078424c4c3d8a8e0784261856b09c20a6a61dc4db09da0ef261cc54703c2130c14984e10ad530d62578c348a9315242b94c3783b60aac61ac09b0421176e31785da986714142ab4c3181c60422300c505077908f61d183a5005508ee11e806104751786199832f0055069621684310349120624086210c5e18022bcc5790bc130be19b833500550ca61968329005530b611684cc985710bc218802a9853188c3128604984f08b42674c2583c20892611c09b041d17d630c85f49843033c11f4c1f8136084a60ec11d02051dbe22b876e983714142aa4c19824e0a3260bc5db0c5e1882082c0ad0156007c02f8104982b180c2c04c13859e0bc213bc039038205dc0cb426f84de136c13b4c11848a0a4a59acc11166a0c245954c1186160c1c5984c0f806e047c0354c0d82ee0652605c50904e1301e60184990a8a04e2592cc07164a0c0c5984c0991860bf44624c0786120c145904c05861a0c3c1a74c038a8e076c24c4bff808e2ffa600c047038a01aa5ffc1a700520bca5fec049062601aa5fdc4c916652fe6100824097ef10b42a1851709dd2fd609d813f04e92fce0a3814b04e92fc618e852b08f1168630f85a097df07040238177034d06a602381c303512f9e1cc806a894b0e842a2840117cd10e621484fd094a10e25f6c24504e9156e2a0855a97d71504159855a97d30e841f545b5820205422bdc57b0b692f9e19883e8854b13ec25482a50a9910e60c2843897cb0c6423c428783b60a5a142c28700ca0a125f1c5050ab52f861f784ed05312f7e1f783a7075200aa17bc2d305ed11ce02f8065048111c6238806908e5) (ReplayFast.packedGroup 6 0x184a0c3c259030d149e08d85270a4a040c3dcc0e701ca13ba1acc4750f7211ea1a8c359090e0d42695c2fb059a03c469582da8b4b16942de4d3f887a067a69ec0c10b920e2c1ad8d0a9a7702e4016810d01ee166c2c68c150002022a144c11b038a0a221a4c34905c934e6244849706a934de09180c7185d0dee16682da86eb0dd41bd4d3589761512281c31d063601a403385030515338e0328ce29a6708fc0e781d10a7134c65da82c3174134be26a84df077934b6241848d06a933562578cd49a5716fc2cf4d298222343a693c4571009349629784789a47038c60e4d2180d208fa68fc49f09f60a842a64d1d8a0e156a68dc1d3063e14bc23d4d1987560ec42774cff818a33fa074c0e909dd345e03680889a2b05ec0cb4d1381e600240444d118b160222687c0dd01e10da61b482ee8b3b16942ce4d0d80de0282685c075018a029a684c1c9032d341e28481011a0b09c413a8d0383960652617c03b185d340614f86de99ff01d404e4cfd864e331263bcc77086933ee05a80b31611275e06080b713ad33e6183892c99ef047c13a4cf581da00aa679c06705151866186861899e305d40c34cef83fa0652362c2a305421b12676c119020d33ae06380aa99d306e460a4ce783c23164270829a99cb16342cd4ce380be08fa670c1e10535337e05e839118da023266ec4a70a9d336e0ed82ab0525336618f847a99af061427e843699ab075c24c4cb38172024263ec51318f9326e2618544981b0aa4606429585520a52630c1011815312e0e4823e97c301d401547b98a2a114a2a8c4a70aa10a56122829483cf079c14b47b18212304407282948e7b0474083470d891e0a4a304c4c303c218221edc56d0f7509863dd82610ada0f6a309c50902020ef2285c2e5077509863dc826107b61eec2b787810f6e13cc38682a905561cf436a827d1962189c2f286130a16145c64d851c8e1b30e438647a182460a2a3ccc24504e11e4e1558cb28f1b046408146138a8a130c386426184c2100c3dd45cf826e2f82278c32b19890f2e2568bea87930914277426187b61e841308c4b09e2135428085090f6e1cf43dd87a909460fdc20285610f321e4c150827d073e143c309854d0f62189c2e785e50a3a115422582e707950e36630838c84c31e841ed87bb081a14fc1fb856f0ada10143db87b90f321e4c279839f0a1e31c430983230f1a1ec43d4842909460f2417183bb01de040439e82a104fa153431386210b5e176c13083e5030a1e0409582870da9334e07e861e99a301fc0564ccf83b63032666c1e503ce08f2269c10107750f6e1ed84d317921eea665c12300d5331e1958c529793145c25d856289a72f242694cc5895e026c1aa4cb189520a8c2a64c8182760ef22e0c5c10b91317663d843489a7134c3dd4c4b8a0a1ee2269c40309a52fde16782ee8ba304041238c4b0781134e1ed8c5708110f2663f82e705de0b5462e8bf7079a090c1e485d109a531fe25d851708a6112c62fc1c708f5107e0b8842687b731fc252879319021e4c62f83db0f621e641748bcd0622107a63fc7a1196233143c98c5f198e31fa664c5b905bd331e5ec87ba998b1e843d883fd198a1edc3098798998b1e841fe8c5f07b61ec41ec879905d22f3420fc30f083d32c61fd87988a0714c4281828299330b6c2df805498bf0f6c033810718be32c2309c2e9097214442158c990bf2182a2f6c5ed0c25330e03e80a48c3f037c08143db87b6187c3cc4cc18aee185265dc1cb05150f6e65d83db18fd32ee65d87ba997f038c65ec11b020532ee1ed8ca70e1932e627f8c4c87b70f6c62f87bb0f621edc3cc8caf080a1e4c17a82e919322f3a62fc7b10f321eec1fb8403080a1e8462f8792996f074c23a4cb589ea116428e4cb383b60a62657c1d308f132560e7828298bf144c25c842b0a220ba42fc860b17bb11541e985010a6117e61cf85f90ba20f2a5ccc1e10525187603e80ac87b72e6464a8caf18be01941ed87b708f22f7430e811d15b50f6e62f8caf07b62b6c08c8422995f2e645e4c4050f752e6662f80650f621e4c65787b708f21e6417a82e917322f3c28d8bc9023a2b0a2a8cc170aa132be62f83db00ca11d429c4c5f8e1a32bc3dd84c3194e158c3cc84df18fe0fec1ff87a118be1e4a657ccaf0f7532c63db87b1193211c456e4caf8f6210143c982f5020e1e641748ac2995b01f46214cab80fa029a654c393064e0dca653c4c30a26158a652c4c30ad132862558c54992b1eec1fb862f09be1e641fd8c5f0f4132061ff879898ff1edc3d887a908e211645ee4c7189e6152e25383f107c2305c2a54c5f86620fa2627c0cb01553136255855487c30e7c1f8832107c1310626084050ac5066e0e4819a983f074423a4bf981c6040a5f7c1d108f12f66289862f8982158a312c0c901550dd624683748c3f0ffc1fd8ca10f2518765d4851b17b1186616782f28c2f00b463f41838a7a060a308c043192908de11b8bee8c1f005c638460b8a223132304c5431881180e2a38c80836b00c40da45ff82360a0a082c045020917f62578c1e8be3033c5fc4435885210d221fc42b087d06260188188831700c40c541878062061a16dc03305b50b7601982dc811b00b4046408f805a023a044c02d0111022e016808a812300b404840f3805e03ca050c03d0141067e01f819e81ef)) (q (ReplayFast.packedGroup 6 0x7241d445eb893a115c6a585eb19ad37560e882408e5f08b43974dd388ba206a6e8c27d0e85373e06b82409b9b088462182288883143425a845d088217b428e41f3894207ca3a0c27d0e810ea60648240809b0e9c02683eb07da0ea419b802a874f0e9c19a83e89b97063c0c04793848a1e4a5f3c39b17cd37260e9847a9b8f15bc6e2c5130ac9370e18982ee99fb0e4c67e4d09895e354468482109af70bec6bd4d6580b635926a3c3ab1a8d17e61fe85f89923012464847f9893e1fe26cdc30b1b3536ae0878daa9b4f0c546d34c67808a319a222c1c7088935e61868d789b8304340784d3783a634da69fc1b31a7d061e0db81869a4b074c6924cb58a1a32d263ec56f18f936e60678db886930c741a44d69862a0d2268ec2b11a3935860e68d6899e306b46784c5d893a317225cc4851ac110ae25c842a9a1b02c46864cef839233ba67dc0b719f5275e06189d68be3073c2f84db7818a36da65cc5711971009601e80249a6b145c69a4dbf89560f0a5fbc30d17ed304e1868c1297e300e45f844a78492129a62dc32918b604bc14c4dbd856615625f1c1cf17c536ee1728023013936e60e481fd048136de03a8d0b098a02926dac021013906260d9843302ea06226d9c48706f136c626283769b37045c6cd4daf806616e42bf800705b536b60648cc29b57096407b4da998fe11c2106c483091e08326d3c03b01a20d2c0358d77803a0b92658c0d11aed021604280830931129e123802a868b00a40ca4321894e0c841f8834498cf046463343c98a8e0f22601c79318062f46099812f18551fe61168cb1099f30a426747ed89b2137c29a47eb861e0bc2113c2270fd60ff43fc422787fe0fec3f6421f844e123c10f4bc7818e32aa504ca0917a20d7c5e34da580ca041a6d1c5891b1d35de1a5809c81d70bbc6bb82f281d303ac0744da18682367e03780b101153676188806a9b37146c1e7421581960dac053420b8416122410a4d99824a35ba222c44508f10da618783689b2f049c1454d83824e360a6cac0bd067e022a6c9c3410115364605e83411b1f01c40454d8d87420fba6c5c1271801362619e82da9b0f0e841f54d85898215a26c1c1d30519005600a801900d5004e009801700d5360617e835d071535fe1a1808a9afb0b441724d7b80820b3464c4d79859e18641778d77897a1132687c10d1a1d01e603c807b093135d62bf800301e135ce06080b713b1354e0e08d528b0300bc2c04d71805e044418385809adf00d4066806a9adb13042a24d5b86ea0c9c1b98d2d098a356a1b8c4f30a990dbe1b78371093135ae10b821d093134ae06e8d2a9ad30c6423d4985857e0aec4c24d6780fa30aa6b0c4931ac135960218057045208fa6abcd5711a223dc12d88749ac702cc42e4d618426201c1084c83899223125f5c4ad09ae2faa3abc43d0ead1f9e22b87e68ecb10b43b0876508ba1d8a48bc2c510e9244e4898917060624b2467c8cf1906236a6afc0c51ab701d40524d59807200d41094d2780e20222403c4311a111ff621688071a4e1ff23b7c76f0ed5355e6ab887704aa21ba6abc25704b2234a67bc28519ee0a2a467c1b90366233a489c309060a244a631c17518c5283e50785749a2702e4060883e97ff15fc2ba858b0b2e344a507c59701ed282e135852691cb237c47981af11c9237e0de81b311bd201618886989007018402f828c8ff710b43fd880508c6200a500c5d9079d149e218852693ff22a4451825910d527b61b582f0934f01044494867886207340cb4865885a32dc60f83b68b6f16dc2be4699885a10bc179465d862a0b92144c03705111966216805d00b611d22e9c901059223ca293c1cb032d111e45f88b904b221b21dbc8cd12060b2447a43af83a60a0a144c0e100ee30aa0bfc42d026b019c032847482630ba4491404d826a04c401540259386219c4328041007e280c4f68025088e11241db804d0a62149c299404d809a00fc4f6828913fa219443380411406009422483b70f72111c507827713d2196450585d30a36197434c825904aa06144d389ff0c6e0ebc15584ef02fe093a32cc03f13da219443380411406009422483b70f7230721dbc041140600fc4f68025088e283c224804d10ce219426d8501051209dc4fe89e9076e282c68c83b5140219644d345d3941e28046ad89e8804b00fc4f680411406174c0d3802517fe040a1dbc5011ab6146c500865d076e09644d345d38082280c034806505e6009c081404d807e27b40208a03009a356408d811d17fe27f450584470a36283a026c2510006012c6ac80ff009a269c6ab85d29ab3357c284803f13da0104501886710ca3562026c04b009a04741e78a0a9abf04040208a0306220c340338509077e35761d281029ab7146c21986988cb3096421986589ab3040c01387b908920bca6abc59701e52ffe033806517fd35560e281a69aa705dc0c94293849607941494d51895e084a62ec4f518b9182e0638cc287cb0e7c1f2455187c20fc42a8442b8856182a1f3c4ed07ce2f7c14d4d4f8236041a6a6c6290bce132a6a5c457096a30b62508c2c9a93100c2b14d4789be0e8c2988d4586320b926a1c1d30515311e1c98c4686570cac19a82e48bd717ac302461588c610dc30a851c98bb118c21a46158bd6185230dcc5d0c35077610a8211031e07740154d418742) (q (ReplayFast.packedGroup 6 0x1ed40bf842d11d610bc1788131023e0a0c0e7823705ca237429d82d90dde2024400880b08ae127468f84fd18ed1bbe24984850f5e1dc446d8923030a0ba461186ee8ee31ebc3b6c4570f7504c621687670eda1dc43ad875d08ae04c2475c06700d20a0a473c8dd0ae614b439448d39222243446988eb107624241a081ed0992337a46ec8dd1cca0a1246ec48517a91bee37d891a8d3b1a744614827904e10b43db8e1310452086410830b0612249a410ccf91261206e18082ff12611ca627486128df724b421e88e28d3b22ec21e88ca84d709ac49f453b8a76072c32cc12707a60a2a29dca0b1cb1140e093852d051511de21684311aa909ae473843d124909a627484d7077108de11b852704d6396a11bc269046d0f660e78dce84d312141ec826907850f6627484d707b215ca134c4e909ae0f041dc82690a5a0a121ecc52d077108de0bf8237103a0d4e49f89190866237211bc237085a10c40e781a702fe137427584e309ae393c64583d9192224fc48c88dd11ce249421e8433103508de0bf84dd0916124c242842d085e24fc48c88dd11ea10cc34e881d10362084264822d191624bc37d8729024e140c11b8c0111ce088c21e89ed124905fe21681d308ee14bc295865902fe32dc6518c2f063a0a0c72a853b04d60d4c27584d717e6109a1a9c491092612141098353048224bc48c88471ca20cfc375453b88ee074c0bf8659194630bc274853a9cab074c0bf82830cb2328c617847709d209a429d4cf3892613ac72a4435886a133223bc42d03a633cc23b4e67863e074471b4e4b8862392a732cbeb09d610c41588d0697cb10b40e98be49cc720c445e81ed1171398645388a90592228267ac4e9092613ac2428431085e083c0a68093028a33d272fc149077921664278857058a216272ec34b05c9396e27484d70781396627484d70779395e27484d71892049c08f83bc9cab2f4414c4e53828e04ec6474e25890a135c2aa44358c0e178c27484d709f2389421a4e5191ba23d40f688469103237448182591101328e21680631945393e21b8827885a209a6e9c14301f2053464748279042118c22b8826904310b46e988209c9b10c40fd8e4b83920652641c8cb190622f2724c4dd09ae0f4c29b491591b210cc48a4e4789d2135c722c317077937060048dc09c8714d418f8c1e9acf038c6b34e41863a38da254c4a906e12d365c08b4d03da265a6d9c4831b652f562b88c54940f281c1b18bc4979b2f545e6835f141938fe22b877e9c7b12ec28b8de88ce719d4339802a9c77048430f4d9d8092367271cc32707260dda643c4030099079e0528cc303cd0c3e18782f2890310a42518481190d38de21684768a9b127c2a642d388a611341698dc29c6b07340ca424b8496079414d4e338a1209d413881cb0f410c4e03b802a80972fc42298313089900462cc8011009603ca631c03f18c537ce2578df29c6308cc2ba42398192086411c4e2f9c5e105c20c8b3c9c5f2f5420d8b2e8bf3115c21545118a2217e2690cd211c5b035c1ce43e187f60f826a8c4af1aa10c4e1898e2b839a11ea6a8cd511805207e22e8457103d38a628085348b6f16dc2374e2789820dca203c31105e50cc6198840707d1389616c83b881d302140744e2381a60902710c07d0271318e0d68c62996b0c5c01d804301922f8a30dccb508b2186a70fc0cf0481387628482749c3709e470c454b87f6152a70cc2a902021e6628487989c2f0b6407783c09c2b0eec1d182e481cf039c60e4d37808634da692c31f1a4931f62808c7c8ba3136c2e844ad856612b41e14e1388b220726dec4ad1b7937c628b8df09c23019c708476388ba11643b145078562141a708c05f0739383e62984870785383616782e481ff14241dc83bd05c603fa705c3bd07820f441724e0985ca0f02703c48d06ad141e28385569c0b0c5c1e040ff81fe01aa701c2d90781380624b82229bff11742154dfd812a0cb41aa40e581ca04226fdc1cf181d37e60e3821e8a3b1ee4084443f88ba10fa21bc42d08e224fa129c43704a614726fbc48f0421099613284ee984f0a6c2708544894312846134df599aa0ad2046c06f0162023211cc1c3047130fe2a184c3187d34860318d2098b709141548b9898070abc12281db180617f40c78c5a8df31be422c86fc9be737941ab429f84fa0a7a6f8c4bb08950a7e14f825c9bdf0e4c2104ded861237b22c2c5850b8d37b605e8c6d98da022a6f5c3090afd37a6023804908a51ef625a87bc98db31b41c54de78556173a68ec1df03011b2622e850d0a3918561c086c889a30abc04d8d39186912ae2558d1c84bb12840c284630c2a10dc268825c9aa3026c07d8d5083b3091c0ec4dd78976145c2264d598afe34f22fcc2e90bf210aa07dc2af02de03ec6eb4d51895e123c6968d511ab206445f34dcb880a35b20ecc1d91b95379624384970425378e1c9832706a93786013813881d303a409c4ddf819e02726eec2c713650ce61688338956b0b144d9cab502c226ca6edca651bb32aa40b089b09baf026c0ab4ccf854e333a5b5c06100be0a2a576c2c515d91ef622e84cc8e831d043de429783c20a5a576cb6b02ba2bb2412c46310490d361a3834d0931185624e86149ba3073c1454c5d85b23172397c157019e32222e6c0550b9a0e2a360c72f0d81352e6e887be99af) (ReplayFast.packedGroup 6 0x149e46580ff0862072c50581950922331436d40ff808600ec274842f062a032c17287190396149c035812701fd1c6621685a711860c0447b8831005a10c445f871903d2392c0cc8bf1117a094445d80bb03de2304136886d021e03dc2cb880a8e3322fc0df842d0b4e230c1808041085e0c54172833b11ee20c404783b310da09c408788bd0bab02ec30b408f885e0c54172833b11ee20c427484d7118e0ef407088a100e2023c2c585d51b35116e22d88cc8df30ecc377c03b0086221c6b3814e8bd323dc18a887f0b8e20c445e80bb085e0b9419d83b3104e21b445f810f0122162c2cc80f704a2219c22345c7886207a471a8e6288df0cec46288cb0612124421680c3037a0e442e485990bd203d4078810b021e01ac45f8699038a072c34e88b9102a11bc0c28cc50df1169e1b58c128b270c64096445b99da227a21ac42d0ede1d92096c49109d2121421784d702590e362168470825b0b941de814706a901ce0778073025a03bc04f838d042213a426b83bd085a0d6c6098879081e239a209c92d06be248a1c6c4e909ae164c07788f7013e00ec40080ef076610b41ad8c13062a027c209889b083a24342d3804704d619f2096c42d06b6304c461835f118a23dc27484d7025a0ef40a78d23110d04b647b803b110e03e407e809f008a2fe4647407381de01cc09682e79232230a096c0ef025a0b9c04f84e909ae224c02285a70b250b9e217831505ca10b414cc393182504b604f80ef09d2135c09680ef05ce027c248848b06ee10bc18c82e5092613ac21884d7042233142e3887b1c6a04f40a588d517e6241c14c86ee85cf027c10882e7013e122c248849309d610b421a8377124621ec3e186db067604f40a588ad05321f1c3bf802f061202dc01e845708b60e34088891d02ce103c49046fb8b1a022221ac4e909ae20141de42e7813e13a426b891b025b201410883bc80e703bc09680730f9108460a385c680e701cc108849105ce122c04f8377092610b421a853b0df608a438d4435925a027c2458493085a089438c871b08ae1c72108c211085e0c5421a82e48b2710641de421191ee084441781670826210a108c4e909ae1064640407385ce0c6403980b1016a084447b887f106d01ce217831905ca0cec17380730b16367c4868211885e0c64172809f115501ce2cc82e7013e13a424984850862135c46b8593001201bc03988d911ee20bc09d813f077a20ac108882701ea38d46ab4593813e0b9c217831905ca0cec05085930b12022c46c890d89ba10b426b841d083211c465b853491b310bc18c82e51157122c2488377107e124424984eb0862135c662813d0296051c71a88aa91af0c6443f48ab853209d4484887d0dde235a43fc42d183d1f2621788c5062a23dc1728831086b0cec03780b10116161c2c880a0825b10d409688c8886b04b4077849105ce122c04f837f06ee10d42e347c5834e233a3e1c09f0b8d10d6248849309d610c426b813d0296051c14c890d10fe1b6c6628d050862066437788d8825b1244173848b013e0dfc1bb82fd01de124c2758431025a10d42e3813d0296051c14c88ab10d61b6c6628d070332228c377c25b0e891b6e274842f09ae391417245c789221214217835505ca017472385a781f21bba21ac8a1086a02dc418806f068231b221ac313110d04b624882e70916027c1bf8377025a13a4217833b09ae0b9418b83bd00ba00ec21a8dd301f21bbc460443589d2124409583ef092613ac24284d7053a0a642ad87c907e21f12096c49102560b9c245809f06fe0ddc17e849309d6121426b812d053a0a642ad87c90f86331415186da825b02dc039838b02ce171c2c4808b0b4e17242cc809f06fe04b421a888f121634a46698876886b13a426b84351cbe20c221ac14b118e34a40a6886c825b1244242842f07660c5c172835507e604b4487814b086a21b40788d4f124d243e460840f121d249e08788be923310b430c48f7885e23d618a8e5c91cf24ac1af89209137226c44b83c51125046608c8bf8862701140718312912314a4238487986c20d8c48d40ef912203bc43c8e3b04d123760218be081c3010c070430f885a10bc1874313886210bc01a8312834b070c10c81a491b701c405d808890ab0d0404840ef81de396a404c491090a0804404482783a614bc720480b807e06cc2ba427189d6135c7268271100d200609d80df100120261a78cfe9003011464747b59202236c12a89108ee302cc05f88548edb0aec15f88f68ddf00dc72944fd806e374a251c45908ae1eda21ac8870507056442542378086011c114417f899a30a42a64131846e04c427e87af02621f04251817f045610b43da8455046e11c429487bb096a10d211bc23702fd04c60bf8beb05061db40bf8beb1c961b643d781311202236c15b81850dde24423b6c42d0ee21ed20bfc42d0f6a1ebc098817f0eda240415e88f282ff122c249817f04421c4a377c2b10e8508de098842d0dde11c411b46ef89ba10b426b8e430a6514ee21684310386069a27ec57302623922070c037086210bc03e80e100550a0e6518dd482ff10b421881c7034d04c60bf8131046e0f4c6454237904e24fa098c2370076137424584e909d6138c242842d086210bc26b88e7050a14b447582e5077a047c141805b0262378c6488e3900ea03e40154131885a)))) (q (q (ReplayFast.packedGroup 6 0x13d427e8cb517c601140248377112a224c4258889111e0d7c12d86548ad70bf460a45278602305227ec76d00e513d6077808f0766033c18b8073007621dc27a804517c6245a27ac0ef011e0ecc43444b98862239467788ce88b7368c2ba44479b82022a21ac47708690b9e06e85808507074c617408f81de10b4047831905ce23dc141847485cf023c27480ef09ae0ef407c80fd05ce0c6443f810311150b9e27484d7077a03e407e810301de023c18c842f05ca13a43098867090a12441aa84b905ce01cc43f846f067610b4223861908b613d416488fc89eb10b42b58932897310b40d5847488b7116c0f6888888b7269c30b82ff11250b9e04780ef0632121421782e509220d5427484d7077a03f441680ef063221fc41b8073008a0b9c27e82c710750b9e03980ef063221fc41b80cb185e074c070c2c91071023e27484d7077a03f407c810301de023c18a84e909ae0ef4309842f05ca23dc01d84930862038404f82e7033228f46e98d0885cf01cc21680ef0c32116c22389a711ee20b407788f705ce01cc059842f062a0b9419d842d0862367c2c5857f03561f12070c08f09d2135c1de80f901fa03bc47b842d0c32116c416884b00e602e4016842d01de0c5430c89a7085e0b9419d88f7007610c402180cb005601ac03681ab01c111be05f80b9106d038622380e088b7206c48e830b1245111e08a889681c315d42c4808b1059023e07780e1011e111c425828309d2184c2ff444782be01ca21ac041007e2382047c0ef0086023c07084e90c2623aa108cdcb1a15083e27a861a81c303bc141821101c2083a141c06900b6023a108c4e90862184c0cb420f9cb201cc0b6820f042221640a1884c8423334c141420f9cb201cc0e08435104200f41088447041e22c445a88a3037e00c460a85d71b35083e4108073086a070472c8211088e083c01e814302821ed417381bf182a175c1628d9b1215111e01e88f911fe240445488d1037205040188575107216246d04435822a044c47e420f9cb2137426b853701de00ec2458491090a10bc108820f02821ca41aa82e500ba0c345e883770e8a03cc20942e7806200b4419421182b201ca107ccd3110507060608d62825b00bc018886e81c303bc021808f1c8e334c44e84dd09ae14dc21680e10f66128c3d540e1912e146c44640df91de0b2447c408f807613a4242842f09ae0b941de8dfd01f230aa039c0ef085a116c039808f01c2106c06f81c1061a169c09640df8836037c20e812d020223aa0e0c41b0382107409641c1842210c4021841b01be05240a3820f0e52066426e84d70a6e00ec67984850ab610bc17c831503821ed407c84150056334c036889b11a61ff43fd86c508b21ffa108c41b01be10740968149018e051c10780690481083e27486130971070626e84d70a6e20840798931126e24044888923125a23cc42281170376010406181ef0682185a098c89d0602224a07fc07500fa0552079c42d0eca10d425184630ed10386039845b01de037c20e821081bf106c72c408f88b601cc20d80ef00e6164c039841d08b501ce22d807301de13a426b884f011e0c6406f887f01e603842f483bc81e714ac5f240e181de116c039884f01be023c18c84e909ae038471b85290779038645f88bd03762314061886d021e00bc217831905ca010c01d8491090a10c40e381cd1176111c01f835500ea00ac06d80f30b36305434c8c0881bf10bc047831905ca010c01d8491090a10c406f82e706a9037e217808f0766231c18c82e5067610b447b85a70ad621fc4188475118622fc45e85c70356010417f81170ba9023e02180df062a032c07081311bf60ecc463842d0b4e03840d2869d01fe22e446584dd09ae22fc29b851b011e205c0c281010ed504c606f84e909ae105c1de40e191ee13a426b80e10df20ef2070c8f7106222f405d80ff1cc6232c21685a7085e0c54172833b019622e40dc803b0766038404788a1117e01c408f808b1802162c45d869d0b5205d40cf40df81fe010c01d8493090a10b421881c10766231c0988c830ede221c06f8c2b00ea398c10786fd1aaa1214217869d061a37f4172413183822314021803b086210bc09880bd08dd04c607f81a501920704021813088df20c4173c0750056037c4434131917600fc1d988c71196231418488b9037200c40988c150bae0b9c6cd88be85cf232c18488b9037222ec01f8031026215f42d58175039e303c1868d3f118504c61d988c7022e22fc0808e570ade04c20e0c6ef10da010c01d8431085e031403a802b01b607040878111117e231c18b8cb505ca22f4641846e8383010c2178431007601d401580db10da231446580ff1172070406188bd034a22ec0ba852701e616542c18d3f05cd149e43688b904b6111c2f888c08383232c07f88b90372231418481c1008610bc218803b00ea00ac06d858110d9070602082e681ff232c021803b092212142168431085e03fc46283090a4e22fc0df871d10da09c436d802f021e22f464183550186031403a802b01b61dbc46381c10a32160435084a30d29070618b88c5117a030c64188cb061200ec216871907ae186403588c30382010434e85b68edf22fc46584dd09ae0f3428d85370e311c7629388bf119603fc26e843109ae0ecc07088c70a6e146c38c8cef1c9a054a38ccc830f6d) (ReplayFast.packedGroup 6 0x3ac179844306f110d601b804518e910a6019833f06063262109c483091e084a1dbc40505dd00de01b863c86d7057c53143578a2615bc620435596da260c0f88b42862709f45d540df81be2e3412d8a3685cf13fc2b8855685bb095c517429986822dba138c50917d9037e12a80de806f00dc3344269885231ba0e0c49f0a9d00ee0b38a72806f00dc01d83bb038231642068c9a838300dc01d81ad89aa069626f83c0831309f45d241319982147a079c1d7048103c60238043092e123411440ef861a3832070c14f02a2082404e40df84b228e201ac0f9006a10c421788dc81af12442428356811f002416c826880e7002416c8e5a80a3002416c84e909ae10641dc40398172014441680b900a201cc689808f108a02cc41481a5106a037c41e843d0072010c6b380d68073002421680390d2210cc41940d7817201440ad882e80a3030402880730012070416c880905762422028c0730a7602cc06b80e1061e216c0048073011e218c2188cef10a210cc029805110a610f407780f108da17ec2d083d903d20622078c1cf086233bc27584d70a3217c467b40ef90be218c26e842d09ae14dc42b851b102d038605980d710960c6c00480b301ae0c3c42d82cd00e6023c431843119de2144219803500a602bc022811d00d6070c429843d01c216f416e40e182ea01442d5819e81bf0dac06f40d781ae135c00482d900860a2427483c081af01d403980d71885037e216842f0fd5035e039808f06da035c06f815d1169037e039836d06d6035c0ae81a5092613ac21688a5115a10f414d877e81af056c459408f863a21fa039c46f0ee2010c01a80751856002416c84e909ae03e41e0400980e603bc04783b301be23dc004846f01ae043436d833b01e6165c09680f101c2036c65e882c81e701cc06b810d01de023c06f88f7001211bc079813108aa00bc0d6847711ca10d42ba8301082e24920d6c0df011e01cc0b68009082e0eda070c00900e6038441b413180e6023c004816d085a04c40d68891076d06b609880730012174a098c08f01be209c20b893e825b16242cb844681bf0024077808f07661b6c248848506aa04b4098827101be24b447983130376240206fc2710012037c0d681bf037a23a206fc2710612037a0d6c2710916121400480ef011e0ecc36d849106aa01cc0b6842d076e06b4020803d081a18641b98d0b10b506b606b80ef011e04b40398271090a0ecc36d849106aa0434004833b02da06b417382990afa3982138c485026204b4077808f07661b6c248835504e2164c27e831389ea010417e83128b27002421684310356069c472431380e6035c08682e7116a0c4c44e44fd84e213f417e8041011e049c2428009026204b407783b30db612441aa807301ae043419d83170076026460084b905ce0a64453857d8626222a27ec271011e049c2428009026204b407783b30db612441aa807301ae043419d8317007610b427a80991802237c14c861911d913d6077808f062e1a644914299805e0c2426483910b9216646ba4271811e049c2428009026203bc1d986db09220d5418b803b085a23bc49681bd01323004471803f035a0c0430c891a835b01cc077808f076604b424286db09220d5406b810d05ce22bc1898894826303bc0478073062e05b421684710a52219206fc0730012037a096c00900e6030405f88ee81e7201404740d781de023c1d9807300120b04439400980e60024077808f0766035c15f887481af04b4077808f0766002418b84850db612441aa80d700762f8c0228868801303bc0478317076604b443f807309d6135c00480b9016621144148cb504e209cc41c883304b20f4c07940098012162c2cc8073021a03dc1288807090a03bc04783b30db612440968355082e0f541e98c491101002624280ef011e0ecc36d8491025a0d54216857d09fa002414c883c801315f427e84f500e60434077808f062e12141d986db092204b41aa887f067600ec0d68d9f011601b400080090b0204c402286991856038c4564131885a04c42d3884a8afb03bc047831707661b6c096887f067601cc01d8845035a367c45a88630086359c44e44fd808201cc086802f090a03bc04783b30db61244096835501ae0cec18b803b060213d42ba85810b2e002407b808b04a220b4403804510662f8c6d5883889eb1214077808f07661b6c248812d06aa035c18b803b037e06e40d984f51072362c41a44f581de023c18b83b30db621fc19d80731b3e32cc0f48e4b119e069442841ad8172343c6728d8e825b13d40a280ef11ee023c1d98073007613a4275812d0afa0702096c4f5028a03bc04783b300e613f4435812d02b22122096c43119de03bc04783b309fa21bc47b887d025a1b6c19d831700e6069465a887110ea00fc0d681130d3221ec17e8d5889fb13d40a280ef011e0ecc01d84e909d613f42bec04300ea30ac39e80ec89fb13d40a280cf086233bc07788f7011e0c5c039803b09fa2f8c2be8159110610c467780ef011e0ecc067803b062e2f8c27a814513fe23dc45784eb09ae09cc2458491085a047434c806b06ee07440e188a5115a22d41af87568afb01cc08680ef011e0c5c42b884d10ba21440db869910b6010417e82e689fb0114039884b02b2220a27ac0cf086233bc07788f7011e0c5c1d9803b0916124427584d704ea)) (q (ReplayFast.packedGroup 6 0x105c2088d411a5e14dc116883b107a1bc458986f582220c2c07b878d0b36000437d46f1800604343c6830b08d22e8c37883fb0de920f61608a2490770b044b24809817e02ec4b2476d8bae0abc0a2876d16322bd40ac89fd19fe0e4c685476d855e0ac40808509082e34bc30984e5074620ea2ebc1010bae055a10ac4c90456265c5da854f046d045e10a8117021e094407b859b0b1a20bc264822b107a210c42289970176202409f876d046d20262648808908b043c12880f70b3e17646cd859b0b1a1324418841b09da265463080bb027e1db457c4843905e045c10a883d0992052c63084ed1062202241ec10f04a203dc2cf85d91b36166c2c6841d0832184c2768c61029604fc4cc8afd01761db61168d26842b045c087825101ee167c2d985d9059220bc26481011b3608545958bfb165a0f542068e2f0eda20f40a784c917f229b241ec2af028a2b841ef83f3067633fc0b389de8edb132431ac2c31639085608b810f04a203dc2cf85d9105e366c2cd858d059213240808635042a184c1dd896b07460c5417280bb067608b40484215821e03dc2cd858d037a105c4b880bb045a0224036800100de1db44f38301042a2ca231ac25101ee167c2d981bd020214242eb82b1055e051431a84e509be0e8c41d8b3b166e2b9c20583ab01ba38bc59383df060a0fcc19d8cff004a279c05a85809077034428e8417077614dc1a58d690ae61d5c26080788c6b040428486130782105c205834b167a2b9c67f816713cd175e080850918c209bc0a884ed00ee184c1e08cb107aa06446d344ab895612b46dd4117859220bc26481010a1220ec69786130a6e13b463082af0bae08cc08b45d7907628a4522841d147d045e0de81170616146c6cd85d7045a18d431bc637182920ee41d84190836290a41dca27082e28b2417c82f10760b0458b483b905e0b2441cca75106f136439e8612906704042848011106520d64ae88db14b520ce6cc86129063106c309482f820220bc6768a1c905f20bc119822d04a2043c16180f70b3616346768ab7029604fc4ae8d2714b520be6768aaa9057162c2cc80f4836720ac2c541b1867a34aa0d7c1b1036606f40d78b5a836706c45a981b316c906c60d881bf03762d5a416c1b3037e2c1238ccb0703622c5a08ec11d0e3120ae0df8dea86e32d8c5cf84c9174d04c627982a104fa04c41b8482982ca056c4d5403b904e00ec0ae89be904f292c01d89aa9043043c2c0481b8292155a40ac8151036266c19e898e90370cfc1a08bbe902b2ef44cb834317a514965e6836106ba280a1aac303085107ae1aa81eb0a49202e6988b8090130b0c5da480785c200aa16bc2d7005520062028d8487c70e7c1fd83e289030c8c25b848084cb14241324377839207ec12042258922122c1bb408380fa020c112478d805e2ffa1a2c3451a890efe1778bf707460efa27ac7b90f19124e28084f5092500ee0ac803a8fff2c841a189688ffb043c0898a128ff7306c2438d8c8fdb032403547eb808e071c035471b896e12d438d47c9872e0e54035442b890e120c021804906f908de5788afb09922bfa018c489090608da016c033006200b44b9424f8dc61ba421586e48053009c014824e8f8f2b2c6768b328f8b02b4055802100c2068a3e1cd4f15b91ed656d8d4f17511dc627783b905b200223b7c1cd03a609ca008ce050779001e0e781cb0415000e0038005000600040088d108edb00b405d8c148ed702f46c747698906158a03cc07901391d96068839c8eaf0c541ce47459c0236c2397c403198d1ca60148179069a0b9201bc03719e91c7601b8c868e3300dc6ce46fd806e354237cc0371bcd1bbe01b8c028dcf00dc39746db806e2f9a026c0370099173e01b85ce8d4300dc63344a7806e129a1f3c03707cd077601b81dc8d3b00dc66645d1806e174234cc03719111a5601b8c688d2300dc635468d806e2f7a2f0c0370bc10ca601b8328847b00dc11e4683806e300233cc03717f900ae01b802a80d700dc03542998cf20a645bd833f16e10a661a182988cf326044bf833d12f919a628886e68b571a3434186790a221a9a292c98d03da2d2228ec4e91c06002226cc4e909be139426c851c854f00dc1538cf3048a151c28481010b56386413883bd09de14940e58d968c7b00dc18d8c508c37270c0af8a76802300bc008456b808215aa096c0b90259120629e84808bff00c4631451f8082147a108c55f04210b4e24682d28b2714245fa444382c6164a199c333088512a615184a8879314241e44539823e048429c45fb85922bb212ec4f704b9060e2848182853f13dc14f45e9806635ea2eac0471ac9174e26c8d468b8f00dc18f81d118d510a619f8daf0b16022c000800d085115ae060856a8b7b16f459e816b13cd16f60b1815f141916de58f82bf171d16ae01b8793054e1424080813317da063c11e45a792da2cb419f8b228b432afc1af8ac68b27010c022815f137d16261c98ca906ea36dc69640eb806e012417785e101d509ce28482728afb15f44ca82ff132115f617e83071325153e0f788da8a77032466180a7064e35aa28fc301088d116e016845a89fb0b346c444f5806e137c29887ed03a6332a249c501077911de1818309177111be03e860e88db0b0415e8b18888f00c467442758a12092413a444383c6028c04340eb85de) (q (ReplayFast.packedGroup 6 0x2542e841a588f238f403541838a12040428e80030c260eec27284ed0ede09cc22a8319032a11d439484bf023b1afc0c1878c822f000c073c10118c209bc276800b8202142430983c10a523582001c22b020209440018117034a07bc11b800b01ce1324521899701ba02ec07a859b0b1a085469382671699039e128899d149202ec06e80f50b361634693854f03da2d441338bb68017045c0f7811d09922b2c080800b0296000c02281b50466072c0738832823b07bc56e822f04a2040408b81ef14920694115823701ba03d42cd85bb001603340a58003008a08c45ed82630466072c6cc811d062e2f3c27e8bc084c70be421a81cb046709d460e4231822e07bc5eb422f83de2b7400181b5001507be0f7822f0016000c0d28117020209440aa8267106208c420d84c9037a28644ab8a7d017607b413141ef8016106c005800303de08bc001800b0246033408083bb0296184c2768e1d03960b540de84c9034a045c50c8a55158a2aec0178111061634a402085971c6108be117800b00060694080825102aa099c418823108362874417859b0b1a20d44ae81ed150108c60918d5c845f002c20d800300160694117823303de03340a581230202184c1dd84ed1c3a072c16a80c314b62b3c06e8ac1008208c216ac049061a01aa119c1ef02022872117c1170006002c56481ef883606d609182d4834b000c0058123022e040409f813d034a06d42648bf9159506d6128899d149202ec5eb8bdb176e0d040f780910b16166407a8add01b6040a0d2c00b083606d40d284c90016000c0918107027a04fc08b8233037a09441178263958a1bd44ab422f92ae07bc55841b5834a132400580030246041c08b810114310696005841b0006045c00581b5034a048c083813d027e0944417859b0b1a08ba118c2311ae108be0618ab712ba07bc37841b58246041c56441a5824604040838a1c8017045c00580030f8613246a78aca80170404005814f022e20dc0d281b51072069605f8837001608bc001852d024e045c080850904a2054415882af04c615cc1e8840d034a13240de8a19005e043407b822d0b361b4c23284630c6d06962a18395018a01d467f8683014e16246eb8c910c320692005c22f022e000c2da800b08a329d40dac4c914d9002e0018117045e11442da81011012132405f825102ae099c421810d01ee08b42cd858d0b46255c53e8089001606d2421c4c91431202605f8451045e045c001810104a216d45648a1d021a03dc116859b0b1a1bc64ae885515a916d60938bf888a3000c08b84510de213242da8a6c8de332fc53a456b83963872228c145022e15ac26484510b6b32fc001456b828a000c65f82c7156d08be08b8003045e132430983a5197a0b045364451858e2ac2117c101000608bc0a78cbf08a108be08b8613074a0e8c08083bb1a5e000c128822f04ce16d403b81771af232fc53a86f1005e20bc086859b04620b1c5d9856b175d1bc61638a388957139428481010a3a016402f8281047a12ac2b985610e5105de0238176845f184c27681011c3a05141588117074a109c2108003045e040c228c2c114e9112604c82e4845f0a0408d857304221bc453a4117822e106422481170c26040469783bb01aa000c09183a50206052c13382af0a1210742988a1f045e0c543418d7908a20e94081880912bd20f607b811115a1202654181ed0dff1b4c23184570dfd08be18a8683074a040c128882f0b36168c40480bb045e25d46788978901309441d2831502060e8c417880910770cec172482f81ee044456748098b361634540895d03da02423c6c22d0da50e5601d8a5a85df00f44db4117822e000c22482af02020e5c1c982ef082e049c1ca82c114ed0e5665f8103029e007c04e42ef822e0e541c981011c2a184a08bc003022e0bbc08b81010c2619761dd83a30cb90e6650d8161133d0bbe18d83d316d60e7216acd5d0c25045e00181010a12094419d83990f1a053c65f8117082e0b5450f8a77017e043441d80f7045a166c4ce858d19650b565fb82ef05aa0f0208bc003073204043c6814f197e0cec2848251077e2024119802f105e06f441d86fb01ee166c08b8a6a907706f4017810d01ee08b42cd858d022e32cc4aa482f94ea043407b822d0b361634659895c90130b04509478d87320e6c001844904c6099c0808509012a0d2c1dd83c1082e049c20586830b7a010c0548d1d04791db60b08ad882ef129c01581771c3901be037816112b51bee0888a6e83b30764049823c8de320a40af89d0889304040018449083a048c28484191a5e184c29884ed0c6332ec70e45d7845a18c2132c41902020992293c01319611126001844906e2049c080815117f229dc1638ab88893105c1b8c10102ae099630983bb074623d208bc0410a4d000e28481010a3a045c41784c90bae2e745d088fb000620c426f84f51545000e080882f0992045c51a88fb174206f411582511622327408680f70b2a166c2c1858d0b4608b41638b8b06e226240018cb301121e341a1800b06160c0422f8b91036a067c5cd8b9507562d145ac8619089209921b8c2b1020214240a28af302b205744fc8371042210342b98d2f0a6d175e28481010a3a045c2eb841d0832241469784f51559175e08b85d705822c622ebc117105e1db440481010bae0abc28481bd04a2) (ReplayFast.packedGroup 6 0x73c139410b820215ac63040eb8c2613b408083bb01d6055a010c10b004204041dd8003084e069c0a78dcf022f2fe454d410b8042002c001810104a211cc0858b8314662e2454d830b01ee046c2cf872d1401021e2138cb100ea325a010c613074a04041dd8d410016000c04382b1055215cc08b8021039a053c71080030016184c1d28087056215cc08b802103c7040c0ee41cd828a069c21081030399069e18a833280430aa40808613074a13946978d410a12147411d8dcf04820324261842100c6033c202814f077e03a409c8df1091200840d3822883a703dc28f859a822f021c1548613074a04046a0800308e6074c0a78117023604e403e81dd86d626ba0e9c4730562000c0a281170236074c67f81c683a711cc2b981010776000c1a58421039b08440e3c8291499021e30984ed02020eec0ab808701d7060c075806305c61a620c1c01b1a0d03ae1d1844900d5021e080815102ae01dc30984ed1c3a31841b883bb00ce12ac210400b8006040400580eb055e060c0ab81550232021c297831f0a5214841378c61039a13b423a81c70b8e2a6a0e3c2af00ae0c34167823e810f0abc080818302ae142430983bb1a5e13b418c876f18c232dc043852b0d2a034c1678d3283070abc08085090136025c0c1852f063e0f5c1378c61039a13b403583c1003a35120c1c1010c260eec1d18d4481d7002c00180eb0a56074c140852f0306388c0808613074a040c28c8251170628cc41e81110b3e17640b883cf0cf20bfc5bb4183801603ac001852b050214bc30983a50206109c1ec8a9a81d7002c1e981010c260eec27683190ede09cc71a801b01d604a60b7817100d503ae080861309da09cc1dd8e3502f2008400d83190ede11d41d18d45074a13946a08e190a121474075823b022e01ac36d809901b238840a74117820220dc09440eb897e0d3409c814e8017002c157818303c603aa005c00b1a3608ba005c101001613b43b782731ac233641dd401f89ea2a6a005c1c7020214241e08d6104e6092400f80650206002c08b41c78c2603ac1588573081a34d4238417f8e2a05fc38f87230e4e1444395417f893e13cc0bf411d96ce0afc58641178476020e0018a9a803f0404284801108f5002e080800b063e071c00581e3020214241e0800b0006047400b801f010620c42e38c1d1535020e080850907820474005831f022e0744041411799b2002a075c1010a12318413784ed0429002e0808613077613b418c80ea800708ac001811703a607bc291852f0016021e15781010c260eec1d183a50632351423a809b186a12bc2478de903b9002e1198117000607bc297800b02020eec18c80870bae05c424940d5845a1af2043c11703de000c29786130502040411983bb1a6e148c0e9800b0456174c08083bb0632184c1d284ed08ea12fc16784931ade035469c822317e206842c98329010e08f2119c233022e000c0f7852f001604041dd8527022e000c0f7852f02020eec21a8233074613a42728d410a460a040e9800b0a0e142414182a906921afc62085d705b21154213837f068a1b6c25984bb093e132c30386050bea170c116824f06421b721a4c2830552045c00181ef0a5e04041dd843504660e8c27484e51a82148c14081d3001614242618427068b0c641a4833301d2053a141c117000607bc2978101077608cc27484ed09ca0a040e98445068a175c1414527855e055c04d85d2868b055c70e80990689111618c810102ae387465b8d07097e1ca221ac003022e07bc297810104660eec18c83a51a820a040e9800b0846109c1b882af05520ccc0a784090f92005c09c433381a2149a119c117000607bc297861283df08cc08083bb000607bc08b42338006045c0f1c1271a85045e08b83d30202078c27680030ede336408b41e3822e0f4c119800b055e078c0808509088a0f040018d6104e6138408b840f0ace1b020f1c233088a052c09f8101000614241e0811d0666078c6b0827309c2045c09282af063e38640058507045605c420784190fd6361c2b382211a5a0a74296822d0dbe089c21a452d845a1c0227ec22d0d711116005846c81070404041814f08f601d46fc408380fa020c222821e823b35841398471097e047221ac4f30dd61bdc2a886f2872b06d467f430d8202142400e8de9091e30d470442638456098a167c4bf1bd108ce0018117020208cc1374263991a0b1c1618b188467040428483d3042b35841e041178006002c08b411d89c20c646f484a7059e317c2294117820214246978613077614d42768d6104e5002e001800b03a6140c0808003001614ac10a40e78836055a005c117055e08ac001811d063e14a420b840d01ce040420d814f0016386411686b68017040400581c789da03ae3b7847a80170ac42b984c30a12040428e8543055e386400583c104e61384124824701d612c4074804d18a6125c63c40eb998e0b8423d8da90272071c03e80ea846313b4309411d822e0abc158800308aa08ac0808613077613b418c82730ede2fc40ca847502f2047425f822081cf000c073852b03a6140c117c101042b0eec0f7c3191b9102d605a89de8307040430983bb09da358470e40e78006039c15882af03060c7c294857307aa38ac001810104e607bc030847a83df040428484ed0782000c0d281ed80b636ec0dac24909da))))) (q (q (q (ReplayFast.packedGroup 6 0x20c010801f018e010c00585090a3a000c128816f09ea01bc0b6806b05aa0be408d80ff18c2341c053817702e60d6c145851912a2285411885950b36167c2c185d9031a03ac5bf8b751a7e2d52075c5cb01d60e2a0c6c04f017a0f3c5bc411b827e254450a811704a208c42cd858d023505b628481010a3a184c2728d2f09ea13b40018251021604fc4a88a150462166c2c68117023729346c78a9101d70d0454a406f8146184c27681010776008400f80c7029633fc03782e301d5028e010801f018e010c09280a307a201aa051c083003e010c0108003020201bc20d840f1306028c07f81550216129c1248245074e04e2051c1010006002c0418a330042094409f823701ba03d42cd858d0145045e05e8a9081472e046c88b848107008400f80c702da002c080850904a208ec1208219043a01bc0f181c90236073c15884e109da045c2268613078233b40518c130836257c041818d143d03b60768bd706022f120c6cadd155a2b0c0e98a8281db0c2417e8bce810702f43e3401f8042040400f8e2301da020c350831506360eea041c41d010503b6010801f1c4603b4001810104a206340aa822f0232254450a82310b3616344d781a7152108be08080ed031a0554010801f1c46000c07381191535085605880bd13e10636010801f1c4603b428481010a3a000c128813f02de05c40c686131a5e139427a8a150462166c2c68951045e271c4f889f306820852117c22f152108c607b8111152508be2cd858d034f368454a401f8042069c0da850902021474001841d0832184c69784e5003d06d608081b50235069e07680210202000c0d3810b09da184c073840f03c62e1c0b589f483c707240e7826e834f03b4010800b0a12040428e800304a204fc0f18613077634bc27284ed0746046c27a8951034e08dc51980dd01ea166c2c68230834f046c4a8806904a210540d38a4d01ba03d42cd858d107608520f1c021027e03b400581010006094420d840f03c608ba118c9f5170236845c241e38a12147412881c9039e070c08d84e709c213b427a83c11af2287c4af81e301ba03d42ca8591138634340b38bcc845f08dc5198b8113ea260c5c280dd105636820f1cae915ea2bdc57f81e303a508566cf876b13e107b605889a283a7043c0e941e3816202f44e541cd98c206d620c823081db01bc01080cd029604040b781b50c260eec27680ec836b00840b78e23019a000c0c6c41b07a201ac0c1c045153503b607582e31b6a341a075c18300d501be01080cd02960404284806900b6042c27681b51b760f02010c0eb020203b40ab82b100de053c03e81170042348c0018a9b0202053c691840d14c6058c54b40b9831a02e4060897e831b258c05e8b08822f016c28481010a3a08ec08d84e709da09242e884a707820b442588d6a80df03b4080814f00de038c0758065020501be010806f082e102c2de406f820203b4075800b000601bc50f8251153602cc0e7822e816702cc0c6811680df03ac0108003081a01bc0e781c480df0084206810100de08520e2c1e314c501be0768021081a002c128806f016629b40c6c0bd016e250a08bc9690162277a059c0b9018202cc4a240ed81da369407540ed820203ac0e6811719fe01d4123814500c2016c284851d01da063413981c50302122424a848f03be1842076c23d078203b440341cd906e07b40018a9b03da03ac12381450042000c20681cc84cf29dc52e8159138507b60758101023613b4284806100d207b41e0424f80762842123c06100b6040408581b50d3106ce01e802f129a29d45388a651b42043c0d941e3935e058454b40eb820203ac0ab814f0042002c00183d107aa078c0218d2300d6032454d83d107aa010c03580c90202053c6918a630a0608ce15f8a8c83c70f541e881e304660364035804515360f441ea80d900d60114206844314c508ce1ea8251048202bc0508d23143e08bc1338a77004a043407b8add0b3616345658309088e25dc4f48da1169d08be53b8025005e043407b8aad15ba166c0df8c1506122b2a050c40d0a062fe410a806f80de26ac4a68ddb14e2043c07b859b0b1a3684536406f805e043407b8ddb0b2a166c2c8806f137225044de89c1068206fc1848d3a80df00f43b6806f02c206fc0508ac70706305210ac399142508460898a1683c7105c2058dcf161a27d40b08b8681d7008432c802107a20f540f78e1f000603ac0a28c97081a078a0f7c043018a01aa0f1c107039b00ec52641a7944226840b38a30832b33ec4eb89f0822f010c1ca40eb820209bc63082470329008600580030042040469785090a6e09fc14080eb0552184c1d281030a32350463e8117034e053c71081e2834f0eec0a281c70086031467f82e300d5045e1548613074a350408082511b9e090406485f1084202bc0a7840902720d6c0368117034e2cd437d80f70b2a167c2c885d901420f3c4f041a7821a03dc2ca859b0b22163405089411372364c4de41178202284c080808782be267a010c1010c2613b4010811b021601941dd8003034e021c08b814e810f051404341a78c2613b4010810b05520ac41d281011a82000c2b981a7029e388408080030042184c2768065074a040c08d81dc834f04041dd81a7042201d46588420834f184c276810b028a040408d8065074a040c0e3411b8392) (ReplayFast.packedGroup 6 0x560018077032a00520dbc3631729065610080a2802b033c1e98003004201dc1ea806b0402105c6dc801514da065461081d100a5065600a806b046a069402940779bbe01dc2b680970146209a010c40d0041046e05f819480430f4c00182850042046c1a580991a6a18640db800f028a028a0dbcd5b1a15046e206811a830720a4525412d8306289a08dc0210696026404d83b307a6000c2b68d350c3211c41428d5b1a16046c6ed8a1314ce04b412b86c50e9104b661c823b0125046e0018097012502be03685808117022c0ca409388a2298a010c31707660f4c001802107aa103408d8093015e054409682d9001231240fb820505ca35f40138c071b6e2ad46ed412d850a04b2057c40d07a60ecc18b80210236150c0a2800f1b6e02ba0daca4d02ba2a5a0c7caa902ba293a08dc56d00060a1408d86e7025b0b04119411b99fe000c0a28097016b376c16481c681630434108402187a6000c01080b11b060af453240b18042105c22840af85b2002410481f91afa1262048c55d1a31022e06180b480430c5c1e98003004206ac1ea828d002a033c53140158356069400a402187620c5c1d583b307a6000c04583d5082e15b453180cf1b72046c6248a6d004202360e881a48043033c34c820503ee054403b82d90012150c6be802114ea126411a8309098202a45328a1301621ff4046408b882e0ec418b83ab07660f4c1ea856d14c602bc16c80090a86000c6dc811b1892054434c807703ee08146be8021093208d426080a914da02dc1c483850e9a04b46b9403389922e4a000c013000225445488a9901222a3a009c18f002500360898299036a00cc6d78c990b1600340db808b12fd06de089842912a106d64be845b15dd06ce0c7895108522a3a0d3c4c91555064621884ee831f0c0c1848b72831b06dc0df8b4083170b0c58d418394461324515417794ea13245314175858a0b245b4402980520b9208dc11b012d05b6020803f150903ae1bf8b25142601b407540c182da05d418180c1067a36bc181833d1a7905d61628ab282db0b14557412984f605d2075c94d085229a2029c37f164a29c453a8053025103a60db81bf160501561bf8b25162a259458b80eb16022c3c1a0858b08663322016c02d06fe02cc59280550afe16fc2c580e9030605dc0b6842912c1060e4b68429164505b60b6817792ce36844ee417586fe0d44538894d14ea297c534834108661d3a0b6c433067a0b7a096c9d504aa276a035c047038601aa094ca5f14c229a40ba8433067a062c2d282de816302c453c825b1539048e12c8a5e823714742a18145040208ec67f82b50986085c670834d0b61046608c830915020964555411981fe042c55581b914f1042e0db81bf150103fe01780f504b22a9c4d889531b4200f463940f5805e253c4d68a7f068200f4096857481d72c544b28da113b103a659c89e51b4225ba05ec37f016606cc4d540b184ae096453d40a3956a3762029ca5f14ca09545334015835600540294097840208ec70f82b50986070c0f0822881230cfc6ca84290b16119c664408d80de022601e89aa80df00bc507406d821e04345324053905a1c62027c46b08ce118440b401f80861fb200ac04700d5004e5bf830516dd003e414815f1351002e15f894a8007002c00f82af0a12040404b800304ca0734003841d083234bc0274003812e007c15781e90006040412880130c260eec05184ed0746055470e8119031e00540078951142a134410a823105ca166c02e858d1a2e08f2007c101003e0abc009861309da38740c780150216025c630800b1a5e1424007804f8a621e8200ac04301fe08f2007c097003e002c08080130776028c30983a3055e13b40858e1d18c2048c20a8d2f02e20b5411f81ff031e055408c84e51a8212b40f485090a3a0944027805d05f20a9c11e80e900da086c26185730a32003c4a480150112161c2c8899f1a1a05ac4d24015817a07b2007c01500a601bc007808880df0e2405889b880a7014c07b859f0bb20f3c4ac404f85ca01ac0788cc4802b00540278091001f162c2cc85a9105e03dc07a8111001e2af469f8a86809f15f402980f70b3e17644a083cf009e2652029c11112b1013e07b859b0b3e172c2ec838b079e0d84504401580a6013c07b859b0b3e16342ec83cf002a023405e8a04802b265405b89468027025c00f8003024a0f4420d8013002a060c0944015855e04040c88275020603aa009c09707a60f440b88125003e0abc08081e300de1a4400a801302aa00746e882af0202142470c8c61027213b42788e0a80df0abc080809b03fa01ba04bc01f055e04040ab8097014503ae1578003020203aa051c09301360abc080861307760e8c1d2817705ca01740ec40978202007c157815102ae025c02182a707aa0f440f7819104ea38842528d0a812f007c157810102ae025c04d81510006028c691811b00de07f454d411b8202007c157800301d7078c54d40a387a20f5400f82af0202055c04b809b02a2000c284840d014601ac00e8e0b09da140c63040a383c62fe40e24083961a2db41628b6680df142470e826f09da049c010c3c1002235dc035401f80de008400f80430a12040428e80030106184c1dd8d2f09ca0c5420e812909ea06d454d408380de1064010406f8146184c1d283a309da13940808d2f0776)) (q (ReplayFast.packedGroup 6 0x334c13340a99306267426489968147056c52e40a1946629242648a428133103c20280010e7a053c6858266812f2f4c5c284c917b502565348a5102b226d2049ca9b14ee0b2455640918eda2702044c48509220d3a043c1130bd1021630c81ac810303dc3be4053900a0892014c02900a501f619f8bac80ef120c6fb407588c611743ee406f86220bd202ac2590bfd00ce0198750809b0af415f8b0a808307441d4403f8c2a1b1a000c41b000100f62618222806f069c01640338ec6118c3b0402d96c62bac0b389ee80530afc15d8b8a80031cf40004015802a38fc3a34021803e037c16e8b46803f0a8400a400b893e35340054015903e209440c400b89f61532002c041007e00f44f5400180060f4c0028001024e072c1464001881a001400a83d30006002c69a804f04ee01541da83ad024203e420b83d1003e00040a1804d02ea000c13b81af009a00840148033000609dc69a8037005a1294260807708de04e40408cc2806f150c03080d9032e00dc03e817905261574110813906621872016ccab03b9000620b8029035e024c00080e1004200ca00fc0030ada0724016801f0286028c6ed82b714cd0156001800b000a0f4c69a804f04ee005420b80e7035a15142618055035e00a404980b1018206cc548405583f608ea027c31f188901360bb81b8806f065c68a819080170ecc00a800507a63584001815700160ddc0fd81c90192354c0c9823b03be130c1144029817201ba002c40d0009004e03a809517860bec5dd400d80820bba000c02101720004009800d00522d82002c00307a60a14002403389920b240198355131500a601080b901ea0462002c00507a634d4238800b882e0312002cd350ada0f4420b83d5002a000c005802d000a04bc09980811b5a08ec03b82ab03b6336c17a8293042637942ea84ed05ad001600183d3002a0f5420b83d10ada002c01680291a6a00dc0f48005009e028a002c22b1a6a11c414e8143035a02c42a28d6d091a130c62986250166057c0438ddb1372042c04c8004806f000c00a83d5082e0f442b6800b06a200b4014854304760ad425884c301ce151407c84dd010a138405180430472085c0c0804d027100b669a8153005a0ad4027800e8053005420b800b07a634d42388003006e00a401680811b5a0152040cc391936050c0d6402d850e30f411d402980160f4c69a8471082e00dc00a83d107aa000c0148081028600b4029cb11056e2c72016c02d019201ac02940819a6a15b41e8841707aa00540018153056a209c027c0c9003e08d405280ab004602041798e268053002c69a856d07a2105c1ea801507a6000c073814f01d606b415a807d0192007c6b682350151002e1e98d3508e2105c00a83b30c32039c0a78089001604bc1558291051e04cc11d84c30baa024405a839880170ecc04480b107560f4400a80e701d20a740a782d9001234d430c83d308e215b420b83d50a86000c15a81e9040607d4014833b1bfa378c09c80db0a7602cc04b8ac9009e01d4005803d1371025e20b80b303d202c41158471014206a40b680990016013c04b409980ea025a005c5810c2e002a044c0150766053c0738d350c320f4c2388417011204bc1558291051e04cc11d84c30baa0264048c239188606042f0837281130f4c69a803707560f4400a83b301ce03a40a784710ada105c00182b5040607d40148dfd1bc604e406d8c43011202440598a13166201d40574091817a284a014c2d90012150c6be802901221262010c0ff004104665af842912f503fe08981a7151903d605c800100190156536802d81120154094802c817302fc05c406f8172030c05d8968800b03fc07a800500dd03d607a8dab0b3a061a050c0b1082e02cc11a80a102320e6204cc099142503ae0598471006e03ac536415d8046378207bc45708c61eca074c32b07d10316060823314c503061608450816b376c15f8099817a29b204bc71b02fd025617e847680eb1194234845f102d003e007818280db136c2d8403788e203a40278b168043044c5514015881a0f4c00182850042005401b8141035a01d40a280a3028a050404d833b0006376c5388a671426095c03680f70b3e16cc1fa86c5187208ec0df4037802a0084001803707aa0f442b680b5012a07bc0d5841701c2063c08980c0812b008401b8417002a000c1e9833b01360f442b683d503de342c19384c106e6025c05a80c502a203e41ad81ab0086025404c8a6501261fac238843b05da00ac0b98a63031629b4181838b0b9216a40cf8a60816b026c15a8c3d1abd025e0d58db90472074411d8c3d056a065201bc003104e15b405a8097014500560108015006e05040d680759ada342a01bc075082e00dc070ca5502ba2b1a01bc01519fe01d468581c30042150c01b85fb031d00ce0198b5e806f010c0a68207041207e401b80b106de06d41648a17149e2a7c55081b1154d01d60e18075028a038203ac1c3002a0f4c20b8d0b00ea0534070ca6314ca0b0c53340c5838e06e203ac3d119fe031403a80430a860544070820703f200dc1b78da90125071e0618a628387005467f83d107aa07bc11a8d5e802b0f440e181450146070c0a280151bb6299c0dfc2c314c505d60ba81bf1715070e00a80b5104d06fe1638b6083732c2431a8b10832b014c536407789820de41ba832f05e5) (q (ReplayFast.packedGroup 6 0x309a066c4e10a6503160b48a4a81871a7414d40c187ce0fba05fce150c0102f626b84eb09d21dc2051c0a314dd02ee0b289be815302a44ec40a181422b8c0b289e0816b02d453940b782b6057c4e740b582b6058c52c40b195ce05944f340a982ca2b7a051c15b14ad02860ad815f139902760048343067a20fa04cc4391c2e097a04bcac315ba10f4545409584fa1cd2049c04300920dd2046c5e106f10216135869280df29c40378ad2810329740b289c280f30abc37e40759366299a038c4af0ddd01be0b089bc80ab0acc67f404f88da047201fc31105e100f60918a1280772afc56c843d151100de0d78d530319004603a80108067169c06087fe805f2ec45cf82c5165d009611686ba803f0cf41a08967057e261a00ac0cb1985004e59f8baa80231f9c3f0400d807600340008099002600bc00080990026015400f800d801a0ecc000809917920f4c009801119a60484012810100aa1094650803f00662f2406c81431be6005411d4033839228f431e4025801a0ed41d9800101322f24009806f083204040a4881b19a600fc1a8881500f20092010c5570ab213543b4401380020264006801319a6342c010814101b100566188add002a2ae2010c013003f051c0064013801a334c1d983d300020264009835108320e6c0808285003e32ac058401f86a2035c0518ca10a86054c06c80ab06ce30c46fa4013800202641e9800d00260404669801f063600f41ce88030042036200fc00101321094009c00d07660f4c0008099179210640a4813b1b0e004c22a804f041602f2009c3d3001a04ec0a483b50002206c20c810119a60ecc04c8bc900de025c0548237006e004c0388815159600cc264801f16d901c60388bc1068635fc2c5858f0b7216cc16d83f3059a0f7c5e5403d863603aa010c1430105003639e800c80230c7c5f7400d80220084067800101322f24006803d010a18ba006c0110042033c006800101322f242a180810c5e130426a84df09ba109418d8093040a07dc046409399fe183c04e408d89320cbc705403d802200840008099007a00be04d802e8043008401dc09900023612010c0210636000404c801107a600340498bc900de342c1ce81c5067611c41a5809114ee06f405f803a810b02141a581ac810b02146ad403d80020264008800d0126008418d839c807700ec0a28ddd14ed00ee127803b104e025408685e914a50086074800d80220264000802101360034017cca5047500360088125083204f40a580010132003401e8d0b000202645e48d25046e09e400080991386059c3da400d8042004420c813d000202645e483d308e200345e4862f010a1622010c011019a02640008021005e073c11f8ca70f4100f63178bd909c203d4142402f800202645e480211a4a10646494021800202646c28001013200440178bc900de00fc092814b027a00f46dc8419179215046c383d1011a01e41378ad700421d643a683f10ea901e62928a07179900f62898566805f02640008d850022052c0668125027a10641e98d0b000202645e4806f0a86003418f804f071a1fac01784c3007a12240eb8078805f039c1068568801b0044685800101322f2403780a1159608dc06e8a9b001a13240dd8baa801b00bc00680ed016a2b2c05b83890b0102de29285cd016e030c4fa409381a21092008c73d0126000404c80111b0a00fa008c0010022186a058c1c51bb60b2453b409380020f4c00880030125004600080990022037c2b440a789f60382049c285012502460488a748023000404c8d85002100fe6528624802300fc00880818002026402ac42507a238b201fc011007e000404c8d8507a6015418d8011000203141ce406b83ae00f202ac00101320044212403f9a46053a01bc0bb022d004600080991b0a0f4c001803f000202645e483d1002205546918541083201bc0aa8bc7024a31240b8806b194a2b2c292823b047e07a40e48055006e257a01fc001013236140008099179201bc00883d30832150400181551a462f1c040804f1a4a082c40581eb0a4a00fc37682a10bdd02060548097006f2b2c2928341004b1f5c3a682a1157100460008099002231542418568802300441e8800101322f241e98bef000604fc05882ab19da2b745e48080802302641e9813f000610640008bc9006e315428284710906121c39e856309be06b400882850c320b941b9802302e2029c012403781320f4c0008bc908e200da073ca9b01ce2b2a01bc419000202645e480370c5e130426a84df035a004430c8d7d06e500de0008099194a33ac0008099179201bc1e9841900060f34676809701522a6c56585250682132426387d70e9a04c43ea402581522a6c05d80ed014208dc06e8025159600dc0dd8820804300842f740f58c62302a075c0cb073903a60008099084901560748389070e2e945a78a4716ba043c02a40e98e9a06243ea40e78a4a13f2070c49f099e153206fc4191a5902f640a81eb0179036601d8a5c819307c419f8b4a81830d0419e89668133026406083d31a4600042078405195632b4062c0610006306404940c1881e000404c8d230c3502f637486e30cd21b9205cc17d034502d60878aac81670c9c6d840a38906381a045c11b01150236067808c8107098c04140998132103c6698001014502c611d8ce70569028e0518a76815f) (ReplayFast.packedGroup 6 0x10542a484050806005c03e84a30d35005e02d843b00ba11e400c80170036007406e86730d1219fc28884a30d2d037622e8043008a29d40af89c0807700ec0008049008e016c02e80dd1c7a19ec25e8359089d037633884050d5100ee01d856f0d5203bc327403b80b2015c022805b007619fc08d80030ae60a3425682410d02195c06e8632823738f433e403b800200ec356800100761ac4000803b0006016402b805b0ae60a3425680df8482011432f863901bb09f41168a8c807710541fb8043008a38f42b684030d4e1a8c35286870a7a143c0078323073e04ac1f280030bbe177432d80df0d25000602c80490086011402d837501ba38f42b7812300761a8c35280030002046c33e828d0cb61a1c13e83f9155100ee021804906ea0374091805900ae016c02e856f034a01240238043008a00ec092836306ba26e2092c0490086011455d8361136d048e02c805700b601742b781a51c7a011433886750cee11740018655051a09f4555411b9b0e331c00e805d084204ec28540ef8a2a0b3a036c4ad0036007402e82b1020203bc0368d0681bb010c024837501ba19ec1ff868481bb010c02483750cf60124021804501b9045e09d8d2e822b15b45e4411388060fb41f5848d09be3522086c2a10e61042e11d80e281b30f841f880d881eb10146f740ef9b7e0b92074c0451385038e0718ced1535038e5868a9b0212038c0ad8af081cf039c4fd8b9f06be2e5a073c0e713ee0d744fc40e786c206da06ec5a1137d035e06b81db055617f40bd8cda81af076c155809b1a11035609f8c38813b000c3db407d8cee1a04288868a806b08b437f4033880605741db402f813a042200fc01f07b6035200fc0d50ada14141e586d9000603542b6841b081a105c1ea83d3003e1d2c3e88029853e1f3200fc22d000614141e582ad1b7e0f0c70780dd003e035c1c0822716fa3124017401f890e120c6d9837319fe03bc01982991892066c0148985003e00d403e40dd8ea61f8c14f87e881af1d6c07487f681ab14142ab82ad0a0e0f2c1e980b50f9e1f343e8874b053e1b8205ac00d04c1012e24185530096387202ac05501690346150873281930aa43cc40c581aa1c92060c0cb19550026004810a817b002461f40b780120f2204ec0090f7102460048cd4811f0024308408d80121262044c4c10119021e08b829a810b304430d407b81ce143425a843e80e7376c048851b159a29bc0b089ba80ab058c062405380a605a40b1816b1389014e05b8ae502ca278a028c4db01b900fe07a8736807303045f440118376004201bc07b021900d61a080c8802309e401b40098022002401f80350072023a01ac035011d00fe008800905b201440444039883610640938146806b004420d89388023048c00482d9006a011c024811b0022023c20b807300720cec06b88cd0972021c50580848073004401a808f0916015c02484910086102c1be805d0739004601a800905b202240228039007e004419e8894807f010c024822500120b640448123023624b4431833d082619b201cc035008a226201ac4e3006a389401c8417017900e601a8e2509ae12142ad800905b213a42178089011e10340298039002202740a68e0a8073048c216847100120b64489808909161244465892d007200fc4028372807f10b4217803f00120cf4091842d08e204a2029ce25081a002416c8089024610b426b8471090a156c274842f125224d449b8011067e210402a886100a60d840688915024a382a068c123085a1fbc3f9845d0fe100d60478115082e23340988139011e045400482d909221214216842f006a311c08980350736002416c80d70676105c205849109d20fa418d842d00e60f5414486db0356021c5058683127a09ac45b8353028900d620b840b092213a418d8009085e135c70581470686211c3b2803501a1051e0918011086d021e01c8009124a021c4814139811e045420b8938822b023c216842f080e04c408a800905b2022409c88cb118a0cf4008c123085a00443ef84a30fc904e6098811500120b64044808f09d210bc26b81391c160f5401c8009028e0cf430f8894828f1244245837309d20fa400482d912260224091842d025224b449580110fb21f4c1fc87da8253048c004842d02520044491893b059a36042c282da828b0f7c4064139807204c408a8009011e1034093800905b2244c0448123085a24fc49780110253048c004842d067a04a43ef87e50b92128c2dc837b124504c6091838c822b023c4648039026204e42128805126a1244245891f06e624a41ae8937022a048c0068572822b002416681230f6e045422c87f08273103449c4131824610b4733831f11e232bc16488fe82530cf41c84127867a24ba042c00905b210b41a98084824b10c4103826d0331048e1e9808e82431b146808748823b13143a2411b80ba016c71b40b18162057c0ad89d2823329940ad8a4e822f3344007411585fa0bac2e0838e82273014178411182220454511410f9b9e01a4716410d868e0ce2085c1f90412126207fc70304fa1c3a04ac0950f2903e61d083bc81eb09f43cd40df98f6037a076c27d04b903ae39c827d0f4503a614f87f481cf17b436440df8bca13dc24e846304a609a206ec4e10a6903662bc862b19b902f626e80bc818713b406140d189160c3c1be40cf892e)))) (q (q (ReplayFast.packedGroup 6 0xb8400c402d825e04cc0a08143052602f400c40278e821e241f28083182e1532008c005002a00042b7806f004e188c130800d0022326c05f8c38802309840068421018200b461d8cdb04760042016c143056e01d2013c56f00de098400280150ada30cc6e5800d084203d41cb8d2f028630e40f38036800b30440024011811a0132002ccd3002a00042b6856f005a103420884050abe158420184d901ca1ec40848107016e0a6c670829d004e036c033806519c609843a0809501d607540ed80b919a201ec179847901421204008800500ae1e34045402d99a600b414d84db09da1cf41de402d987a005439e842100a2014a00acced082a106c20e80010ade00b400a405b84c21c44387870b00b61c1a016c13f027634bc61d870d0a8900565f4805f00e60a5404680bb14b100060008295002a00042b78025855204ec0164001802a33b400a856f050a105420d841d000230f45f4805f050e0092039c4c1019e0de202fcc3d018e02ac05284c100fe309a000c00101aa182a000c13b1a6a04bc09f82931872000402f80c301ce1c5a02fcc130775005600a80a900be01cc6088a6480e7304404e405f802a02a403940158152017c00a8405020a187408c401580be005405984210e7a0152059c051189e1304613401580be005405a842080bf017c61c8c9b016602d405f40c3954a2aa41e28aa0817f050c697405f815202cc2028cab00be2fe46568a6505822a3205ec2e106a102ce0548ce101ca0462054c06f0ade0a12045c08b022202a42c0812c8153057c0ad89c680df01bc154810104e102760af89b080df333c60681e50202340c064402d848a38ca012c23b005a031401283fb155100de03a828500de376c075874107e2020a004c037001100ae3d487af013a0fdc05384bb01521eac05987ad0f2e100c202879f0f2231c4191878b0efa00ac00186d30e7612a4151822d04fa188431685db0af60f940ad82ca81671ebc05385170ada316438440a98f5e15bc51d8708814f1e9c04e87af014e1eac22e8403080a1e7c3cb85110f21029e05387af0a261e9c04e8403080a1e7c3cb879117ba1442053c56f0f5d02763d7809d0ade329c384409d8f5e1eac04e87ad09e6000c39d8d1f04fa189c2f286c91a6a1e9a04ec7ab0f5e15b408a85070f4e11c439d828508ba0c4a04bc1350a2a3192049c29d0c11023e65080be811b02541fe80ea81130a842b98078800f001c145408381a21d0203ec2b5024201e203dc4531b86113202cc4db01990096012872080af0bfc02c4051892a015a015c02b01ad011e02884db09c2011c2994079957233b46a785b680bb07a402e40738152056c0af89c880d70a7c408402f805e1cf46698d2e808b01ac2b6856f008901c61de85d3077501ae2618dc5008a141c25687830a820a743be87310d9a03b43c040458f0a1de4022806b00db13ec279809d0e7d01ae2a5877a808b30cc3bb877907fe30cc20180451b0e314c608806b0efe0bdc1748abe80d7145c0d082d280bb08b4085405b893e13cc6ff82e90be617d403d85770c0e153416187bc8087010c06b4059860e0c2c5e14057891e1224065808e8003000404440498002030a01cc0010071011e00085c6808b000438e4043800201e201dc0010df100ae0008070803b00042e7401b80021a3200cc0010055005e0a180f880170a2c04140018002010c022800b0822107400b801b00dd005e00b800b0002104400c801700021ab41c9867b096e002c208837f0006197c00e8cb90d660a8427d80e10ff208ac31c864f095e026c51e8c84803b1a141fc86b10cbe011402c805b051a09f4554401b802e002c02c805700b619bc00d868f07e21acc2b8806d095a1ac4356828d01bd006e000805700ba12941ce4019998e1a3a00bce3d0016000402d805d0ade104420e841708f2016c02c828b0086011403986648017002c00c801d002e006c33140178032005c154805700b6007411f800100b2017461b8793073a10141ab842b05162904041401b80ae016c11f801a802f006400e801700b6015c11f86670cc6006c155863b0542012200cc0170cce005c00c807d056a00041bf803b0c7e011c021806a80770a7471e822b007501f6001866280330064001866a8033005c33380190093011455c403b8cc6198432884b5014d00661508652802f2004000805700ba32841ce400b811a00041bf86ad0006197c0248047008a0a84327801701de1aa425a800b08aa025a00bc65f00b2011402d86b1051a09f455640018002005c049808d0d5a19bc32780190d1e0fc45e98381007619ea00cc07d00310236356808d1b7a1aca049c001002e010c024864f0166006600c867a811b015c02d82410c7208b4071407d8802024a01dc049008603c46d840178002005a018c2ad05cd006e2eb80e2802f006c00e86450036007432680170c8638f43258043008a00c42888647026e0202018c4570c91007607880310179006e320854300ae011c021805b043e03c401884c301e6023200cc043009203a40228acb06be2b0a00bc4050125000601d80010ade15c435686b30006127c342865f1a3e18a42fb85e70d3e12d40248047008617e422b864f0cf61334115811c8003000401d801700321ab435984ad00da18e432f85eb0d3d006621d856d080a100c35786ab08ba16aa00bc03b0002) (ReplayFast.packedGroup 5 0x3342004c0090111001e0048006804700243e0401b80121dca00cc01b049600e414d8335066e093400c4021989e33ac213401f80121b5c36a86b500061b0c15086d900060004006801300f2339c05f8c58802f1b6436680010daa005c67386b4802f002409580170da2000436b86cf07c615e431586b50126070200bc001026e044a00ac0030027002403e400f830a178c2d7809880130984282800f002e101400f80150012141c2568c4d0aaa155c2418021004605240a180fd19a6109c008810f051a038c01483b907460da4013839d063a112c01a8012804f002400f8557004605240a18cd3004e109a014c757004f032c1334023801212b400f83bd0776023c1d2806300ce01a418c83150206090464940218012155c626800f002e101400f80150a0e12b414284df1cbe109c087804e802f007c00780090042108c0a480170aaa120c6978562802f002400784d50acd0056004800f0a2632e427f8507003e01c47148c7d002e0eba007c4ad001e002400f85410a0a328421382ad1cbe00540b78d5d07460eec0478d4500d2388c64987ce801f14140048c4d003e003c32e83bc801f007c0048557001e0f740a4842300460db420440238012155c0a48143015d005e08f80970a71005600481490a81003e00787cb001e002401884ad0a0e203c3af881300d61bda008c06900c20e72007c009003e150428280170ff50026000800f0f9e12b400780090002000c3a580290dc1003e00480010ae212b4156801f0786126c0078003048a386426986130202207413c82d909be083c0258822801f12b436c87bb0e860a7c0154009800215c43df4007800215ca002c4c31896084a000c56f00021e0c2b7856d000200143c0878509e6000c1428121056a15343148c7b0e62003c13e8a9c800b00042b78783000215b42b785430f0a09842798705098601140eb87750e5e33f4048832d0006026c003873104fa37340ce84410efe34d4208800506a20b8c004400781360a1415780fb000d00162a1840d082a15840028cd30231003e0068cd3077631740154009806631fa002c151029e053400483ba800315bc2b68001002a0014008802d004e01542b0855f080a10341fb80a3001e027c29f802319c20a5c1218245053a09843a08095007e0c8c25b839f00da153431486270b8a0d941e3860d057e2212011c00f010e02b43e28245004601ec02d8094805b100c5f44027852a03aa008c0110ade15b400083f7081a104420284031c3604ac1308741012a03ac191803f07ca15e431580271a3e1cfa013c0eb064604ac01f83e50af218ac3a084f318e2009c2a6802d053a04cc09783bb0526)) (q (ReplayFast.packedGroup 4 0x4609b8018801b0034005800d054600540088ccf002d004600682a10546004406b86ca80230a843a982a100221e943ae854b09f21d9a00ac2a3002a003400e80d705421b2a00ec01505421d4c00883f10f4900560068c0d001a07940ed800d048a0a746834011801a0a7400e400d821a000c00087ce800b0a9439f400184c200040028c5909aa315c2a1802f0986371c2388add01ee029a002c26100160004006802d004200442b28027006204fc0b8813d002a001403b4011800200c408b802680170984006802500023164620800b0022010c0198d21083e34ca019c00104c2009462c8011055601e415c80e28023017435a400b84c200940008c5900ba1ad4130800d004a000462c8c4100860aac008800b084d0046012800102e215941558483050e04f40028a40801738440088d2100150096016800109c200942618ce1006a00dc0198c24806f2f1c656804e806b00942898c5b0509009e04280b0804b00942708cdb047500960008035009e33b4270802d004e144c012804f19da03fc5564025804a020201ac4e1005a009c28982851a9e00d40128294806b000430d4033800230442708b99005a32b409f861a806302c46768080805b00044004027804e187414d40298bce16b4116847f08fa0c8c19281f3094237b4616402783c2) (q (ReplayFast.packedGroup 3 0x242a38501005e2aca002c01f002a003400280070a02002c38981e10e86347c31486270c42176c00887a5001e04ac3ce80d907f600a41f2400f89f60a6c0248243001e00aa002c00500f1004e3c7800b0ee9002666782ab0016004c00480158016008a009c0130556001c00a40138016006a002c1e9045a038c23980130016017464a80050032050c09f8bf9155a186c3a182bf19ae00f2002c29d002e07a411680e308e63254009800b00460014316857b0596056c5568bf915e900660098473192a00643018c9f08e63754069810704cd00662398059008e041c0208266802f00046a540058952001200ac00d00f1) (ReplayFast.packedGroup 0 0x261000600043c380150016001401d87a501ae004c00683f10556))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19864 : (runProg 6 (evenMask 217) (s19864,get4 s19864 0) p19864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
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
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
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
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h11 h15 h31 h32 h64 h78 h91 h96 h106 h107 h112 h114 h120
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u95 := (R u31 Z1553 31)
  have u29 := (R u32 (R u31 (R u15 Z1556 15) 31) 32)
  have u27 := (R u32 (R u31 (R u15 Z1559 15) 31) 32)
  have u23 := (R u32 (R u31 (R u15 Z1561 15) 31) 32)
  have u63 := (R u32 (R u31 (R u15 Z1563 15) 31) 32)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s19864 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5806 u63 63) u107 107) u114 114),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1116,(R Z7015 u64 64),Z1116,Z1116⟩,(R u112 Z2429 112),Z3801⟩,⟨⟨(R u65 Z214 65),(R Z6166 u64 64),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1436,(R Z7213 u11 11),Z1436,Z1436⟩,(R u53 Z2736 53),(R Z4612 u107 107)⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z6526,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u4 Z1828 4),Z7400,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u121 (R u106 Z2975 106) 121),(R Z5191 u63 63)⟩,⟨⟨Z859,(R Z6825 u110 110),Z859,Z859⟩,⟨Z2033,(R Z7677 u64 64),Z2033,Z2033⟩,Z3355,(R (R (R (R Z5427 u27 27) u29 29) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5861 u63 63) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1177 u95 95),Z7056,(R Z1177 u95 95),(R Z1177 u95 95)⟩,(R u112 (R Z2502 u110 110) 112),Z3873⟩,⟨⟨(R Z304 u23 23),Z6234,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u32 Z1513 32),(R Z7241 u11 11),(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u53 Z2757 53),(R Z4695 u120 120)⟩,⟨⟨(R u68 Z587 68),Z6642,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u53 Z1879 53),Z7462,(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z3086,(R (R (R Z5281 u23 23) u107 107) u120 120)⟩,⟨⟨Z956,Z6889,Z956,Z956⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7722 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3489,(R (R (R Z5484 u27 27) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z6014 u110 110),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z1234 u96 96) u120 120),Z7160,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,Z2635,(R (R Z4200 u23 23) u29 29)⟩,⟨⟨(R u4 Z352 4),Z6310,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 (R u31 Z1614 31) 32),(R Z7276 u11 11),(R u32 (R u31 Z1614 31) 32),(R u32 (R u31 Z1614 31) 32)⟩,(R u117 Z2846 117),(R (R Z5072 u23 23) u63 63)⟩,⟨⟨(R u78 Z683 78),(R Z6714 u11 11),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1939,Z7510,Z1939,Z1939⟩,(R u121 (R u117 Z3136 117) 121),(R (R Z5325 u27 27) u91 91)⟩,⟨⟨(R u68 Z999 68),(R Z6915 u11 11),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z7817 u64 64),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,Z3645,(R (R (R Z5508 u27 27) u63 63) u91 91)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z6086 u110 110),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1314,(R Z7189 u11 11),Z1314,Z1314⟩,Z2673,(R (R Z4352 u27 27) u91 91)⟩,⟨⟨(R u65 Z418 65),Z6422,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u106 Z1743 106),Z7301,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u121 Z2938 121),(R (R Z5114 u29 29) u63 63)⟩,⟨⟨(R u15 Z714 15),Z6779,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1986,Z7637,Z1986,Z1986⟩,Z3245,(R Z5403 u114 114)⟩,⟨⟨(R u117 Z1064 117),Z6941,(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2316,Z3739,(R Z5695 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5813 u63 63) u107 107) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1122,Z7028,Z1122,Z1122⟩,(R (R Z2453 u79 79) u107 107),Z3829⟩,⟨⟨(R Z249 u14 14),(R Z6178 u11 11),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1444 u91 91),(R Z7224 u11 11),(R Z1444 u91 91),(R Z1444 u91 91)⟩,(R u117 Z2741 117),(R Z4636 u120 120)⟩,⟨⟨(R (R (R Z545 u79 79) u91 91) u107 107),Z6546,(R (R (R Z545 u79 79) u91 91) u107 107),(R (R (R Z545 u79 79) u91 91) u107 107)⟩,⟨(R u4 Z1837 4),Z7428,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u121 (R u106 Z2982 106) 121),(R (R (R (R Z5216 u23 23) u27 27) u91 91) u114 114)⟩,⟨⟨Z887,Z6833,Z887,Z887⟩,⟨Z2046,(R Z7687 u64 64),Z2046,Z2046⟩,Z3373,(R (R (R Z5445 u27 27) u91 91) u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5954,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1181 u95 95),Z7077,(R Z1181 u95 95),(R Z1181 u95 95)⟩,(R u57 (R u53 Z2512 53) 57),Z3877⟩,⟨⟨Z330,Z6250,Z330,Z330⟩,⟨(R u78 Z1532 78),(R Z7245 u11 11),(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u53 Z2762 53),(R Z4708 u63 63)⟩,⟨⟨Z595,(R Z6658 u110 110),Z595,Z595⟩,⟨(R u117 Z1903 117),(R Z7473 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3095,(R (R (R Z5302 u23 23) u63 63) u114 114)⟩,⟨⟨(R Z968 u91 91),(R Z6901 u11 11),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u121 Z2128 121),(R Z7731 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3501,(R (R (R (R Z5495 u27 27) u91 91) u114 114) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z6030,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1271 121),(R Z7172 u64 64),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2659,(R (R Z4232 u23 23) u114 114)⟩,⟨⟨(R u68 Z366 68),(R Z6334 u110 110),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1623 32),(R Z7281 u11 11),(R u32 Z1623 32),(R u32 Z1623 32)⟩,Z2878,Z5077⟩,⟨⟨(R u78 Z690 78),(R Z6731 u11 11),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1962,(R Z7530 u64 64),Z1962,Z1962⟩,Z3158,(R Z5338 u29 29)⟩,⟨⟨(R u68 Z1008 68),Z6921,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2210,(R Z7826 u64 64),Z2210,Z2210⟩,Z3691,(R Z5540 u29 29)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z6102 u11 11),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1326,(R Z7194 u11 11),Z1326,Z1326⟩,Z2683,(R (R (R Z4366 u27 27) u63 63) u91 91)⟩,⟨⟨(R u65 Z430 65),Z6450,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1782,(R Z7319 u64 64),Z1782,Z1782⟩,(R u121 Z2942 121),Z5133⟩,⟨⟨(R u31 (R u15 Z721 15) 31),Z6787,(R u31 (R u15 Z721 15) 31),(R u31 (R u15 Z721 15) 31)⟩,⟨Z2008,Z7646,Z2008,Z2008⟩,(R Z3261 u95 95),(R Z5408 u120 120)⟩,⟨⟨Z1076,(R Z6958 u64 64),Z1076,Z1076⟩,(R Z2342 u110 110),Z3763,(R Z5706 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5834 u63 63) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1126,(R Z7037 u11 11),Z1126,Z1126⟩,(R u112 Z2488 112),Z3854⟩,⟨⟨(R Z254 u14 14),(R Z6202 u11 11),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1481,(R Z7232 u11 11),Z1481,Z1481⟩,(R u117 Z2747 117),(R Z4674 u114 114)⟩,⟨⟨(R u4 Z561 4),Z6562,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u68 Z1853 68),Z7438,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z3013 57),(R (R (R Z5220 u23 23) u27 27) u91 91)⟩,⟨⟨Z901,Z6863,Z901,Z901⟩,⟨(R Z2056 u48 48),Z7706,(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z3382,(R (R (R Z5458 u27 27) u91 91) u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5970,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u32 Z1200 32),Z7115,(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u121 (R u117 Z2551 117) 121),(R Z4124 u23 23)⟩,⟨⟨(R u4 Z335 4),Z6274,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u78 Z1545 78),(R Z7251 u11 11),(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R (R Z2805 u114 114) u120 120),(R Z4728 u63 63)⟩,⟨⟨(R u78 Z632 78),Z6682,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u117 Z1911 117),Z7477,(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z3099,(R (R (R Z5313 u27 27) u29 29) u91 91)⟩,⟨⟨(R u4 Z978 4),(R Z6906 u11 11),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u106 Z2176 106),Z7756,(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3568,(R (R (R Z5499 u27 27) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z6046,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1288,(R Z7180 u11 11),Z1288,Z1288⟩,Z2663,(R (R Z4256 u27 27) u91 91)⟩,⟨⟨(R u68 Z373 68),Z6358,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u65 Z1692 65),(R (R Z7286 u11 11) u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2922 57),(R (R Z5094 u27 27) u91 91)⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z6752 u11 11),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R Z1972 u110 110),(R Z7566 u64 64),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3183,Z5360⟩,⟨⟨(R u68 Z1015 68),Z6930,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z7834,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,Z3722,(R (R Z5585 u29 29) u63 63)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z6118,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1337,(R (R Z7198 u11 11) u110 110),Z1337,Z1337⟩,(R (R Z2713 u114 114) u120 120),Z4536⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z6478 u110 110),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1814,(R Z7342 u64 64),Z1814,Z1814⟩,Z2946,(R Z5162 u107 107)⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z6792 u64 64),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z2022,(R Z7663 u110 110),Z2022,Z2022⟩,(R u112 Z3302 112),(R (R Z5414 u63 63) u120 120)⟩,⟨⟨Z1093,Z6976,Z1093,Z1093⟩,Z2356,Z3784,(R (R Z5739 u114 114) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5855 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1161,(R Z7047 u11 11),Z1161,Z1161⟩,(R u112 Z2498 112),Z3861⟩,⟨⟨(R u78 Z269 78),(R (R Z6218 u11 11) u110 110),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1498,(R Z7236 u11 11),Z1498,Z1498⟩,(R u117 Z2752 117),(R Z4683 u114 114)⟩,⟨⟨(R u68 Z577 68),(R Z6626 u64 64),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u68 Z1860 68),(R Z7443 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z3052,(R (R Z5262 u23 23) u114 114)⟩,⟨⟨(R Z915 u114 114),(R Z6877 u64 64),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u112 Z2067 112),(R Z7717 u64 64),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3415,(R (R (R (R Z5477 u27 27) u91 91) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5986,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1229 u96 96),Z7135,(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2585,(R Z4188 u63 63)⟩,⟨⟨(R u4 Z345 4),Z6294,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 (R u31 Z1608 31) 32),(R (R Z7256 u11 11) u64 64),(R u32 (R u31 Z1608 31) 32),(R u32 (R u31 Z1608 31) 32)⟩,(R u53 Z2818 53),(R Z5062 u23 23)⟩,⟨⟨(R Z651 u79 79),(R (R Z6698 u64 64) u110 110),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1919,(R Z7484 u110 110),Z1919,Z1919⟩,Z3103,(R (R Z5319 u27 27) u91 91)⟩,⟨⟨(R u4 Z986 4),(R Z6911 u11 11),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R u106 Z2183 106) u110 110),Z7801,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,Z3635,(R (R (R Z5504 u27 27) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z6062,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1302,(R Z7185 u11 11),Z1302,Z1302⟩,Z2668,(R Z4291 u114 114)⟩,⟨⟨Z384,(R Z6386 u110 110),Z384,Z384⟩,⟨Z1712,(R Z7290 u11 11),Z1712,Z1712⟩,(R u121 Z2933 121),(R (R (R Z5101 u27 27) u63 63) u91 91)⟩,⟨⟨(R u15 Z707 15),(R Z6759 u11 11),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1976 u110 110),Z7582,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R Z3208 u110 110),Z5371⟩,⟨⟨(R u117 Z1056 117),Z6935,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u112 Z2285 112),(R Z7847 u64 64),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3732,(R (R Z5676 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z6138,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1394,(R Z7204 u11 11),Z1394,Z1394⟩,(R Z2717 u120 120),Z4548⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z6510,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1818,Z7383,Z1818,Z1818⟩,(R u57 Z2951 57),(R (R Z5179 u114 114) u120 120)⟩,⟨⟨(R u65 Z843 65),Z6816,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2027,Z7673,Z2027,Z2027⟩,Z3337,(R (R (R (R Z5422 u27 27) u29 29) u91 91) u107 107)⟩,⟨⟨Z1110,Z6986,Z1110,Z1110⟩,Z2412,Z3791,(R (R Z5795 u63 63) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5807 u107 107) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1117,(R Z7021 u64 64),Z1117,Z1117⟩,(R u112 Z2430 112),Z3823⟩,⟨⟨(R u65 Z218 65),(R Z6170 u11 11),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z7214 u11 11) u64 64),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,(R u117 Z2737 117),(R Z4616 u107 107)⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z6530 u64 64),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u4 Z1831 4),Z7409,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u121 Z2976 121),(R (R (R Z5193 u23 23) u27 27) u91 91)⟩,⟨⟨Z864,(R Z6828 u64 64),Z864,Z864⟩,⟨Z2036,(R Z7681 u64 64),Z2036,Z2036⟩,Z3357,(R (R (R Z5428 u27 27) u29 29) u91 91)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5865 u63 63) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1178,Z7070,Z1178,Z1178⟩,(R u112 (R Z2503 u110 110) 112),Z3874⟩,⟨⟨Z323,Z6238,Z323,Z323⟩,⟨(R u32 Z1515 32),(R Z7242 u11 11),(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u53 Z2758 53),(R Z4696 u120 120)⟩,⟨⟨(R u68 Z589 68),Z6646,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u53 Z1885 53),(R Z7464 u110 110),(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z3087,(R (R Z5282 u23 23) u107 107)⟩,⟨⟨(R Z964 u91 91),Z6895,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7724,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3493,(R (R Z5485 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z6018,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1235,(R Z7162 u64 64),Z1235,Z1235⟩,Z2645,(R Z4212 u23 23)⟩,⟨⟨(R u4 Z353 4),Z6322,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1617 32),(R (R Z7277 u11 11) u64 64),(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u117 Z2847 117),(R (R Z5073 u27 27) u91 91)⟩,⟨⟨(R u78 Z684 78),Z6716,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1942,(R Z7511 u64 64),Z1942,Z1942⟩,(R u121 (R u117 Z3142 117) 121),(R (R (R Z5326 u27 27) u63 63) u91 91)⟩,⟨⟨(R u68 Z1002 68),(R (R Z6916 u11 11) u64 64),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R u106 Z2188 106) u110 110),Z7821,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,Z3672,(R Z5521 u29 29)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z6094,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1315,(R Z7190 u11 11),Z1315,Z1315⟩,Z2677,(R (R (R Z4356 u27 27) u91 91) u120 120)⟩,⟨⟨(R u65 Z424 65),Z6426,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u106 Z1749 106),Z7302,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u121 Z2939 121),Z5127⟩,⟨⟨(R u31 (R u15 Z715 15) 31),Z6781,(R u31 (R u15 Z715 15) 31),(R u31 (R u15 Z715 15) 31)⟩,⟨Z1995,Z7640,Z1995,Z1995⟩,Z3258,(R (R Z5404 u114 114) u120 120)⟩,⟨⟨(R u117 Z1065 117),Z6943,(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2318,Z3743,(R (R Z5697 u63 63) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5816 u63 63) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1123,(R Z7030 u64 64),Z1123,Z1123⟩,(R u112 Z2485 112),Z3830⟩,⟨⟨(R Z250 u14 14),(R Z6186 u11 11),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z7226 u11 11) u64 64),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,(R u117 Z2742 117),Z4640⟩,⟨⟨Z546,Z6550,Z546,Z546⟩,⟨(R u4 Z1838 4),Z7431,(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2999,(R (R (R Z5217 u23 23) u27 27) u91 91)⟩,⟨⟨Z888,Z6837,Z888,Z888⟩,⟨(R Z2052 u48 48),Z7691,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3375,(R (R (R Z5448 u27 27) u91 91) u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5958,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1182,Z7080,Z1182,Z1182⟩,(R u57 (R u53 Z2518 53) 57),Z3878⟩,⟨⟨(R Z332 u79 79),Z6254,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u78 Z1534 78),(R Z7246 u11 11),(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u117 Z2787 117),(R Z4716 u120 120)⟩,⟨⟨Z599,Z6662,Z599,Z599⟩,⟨(R u117 Z1905 117),Z7474,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z3096,(R Z5304 u23 23)⟩,⟨⟨Z970,(R Z6902 u11 11),Z970,Z970⟩,⟨(R u106 Z2164 106),(R Z7732 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3505,(R (R (R Z5496 u27 27) u91 91) u114 114)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z6034 u11 11),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u121 Z1279 121),(R Z7173 u11 11),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2660,(R Z4236 u23 23)⟩,⟨⟨(R u68 Z367 68),Z6342,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R Z7282 u11 11) u64 64),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,(R Z2880 u64 64),(R Z5087 u63 63)⟩,⟨⟨(R u78 Z692 78),Z6737,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1963,(R Z7542 u110 110),Z1963,Z1963⟩,(R Z3179 u64 64),(R (R Z5339 u29 29) u63 63)⟩,⟨⟨(R u68 Z1010 68),Z6926,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2215 u11 11),Z7830,(R Z2215 u11 11),(R Z2215 u11 11)⟩,Z3692,(R (R Z5565 u29 29) u63 63)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z6106,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1328,(R Z7195 u11 11),Z1328,Z1328⟩,Z2684,(R (R Z4408 u29 29) u120 120)⟩,⟨⟨(R u65 Z431 65),Z6454,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1788,Z7332,Z1788,Z1788⟩,(R u121 Z2943 121),(R Z5137 u63 63)⟩,⟨⟨(R u31 (R u15 Z725 15) 31),Z6788,(R u31 (R u15 Z725 15) 31),(R u31 (R u15 Z725 15) 31)⟩,⟨Z2010,Z7649,Z2010,Z2010⟩,(R Z3263 u95 95),Z5409⟩,⟨⟨Z1087,Z6964,Z1087,Z1087⟩,(R Z2344 u110 110),Z3776,(R (R Z5724 u63 63) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5836 u63 63),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1127,(R Z7038 u11 11),Z1127,Z1127⟩,(R u112 Z2489 112),Z3858⟩,⟨⟨(R u78 Z262 78),(R Z6206 u11 11),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R Z1495 u95 95),(R Z7233 u11 11),(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u117 Z2748 117),(R Z4676 u114 114)⟩,⟨⟨(R u4 Z563 4),Z6606,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u68 Z1854 68),Z7439,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u121 Z3026 121),(R (R (R (R Z5221 u23 23) u27 27) u63 63) u91 91)⟩,⟨⟨Z911,Z6864,Z911,Z911⟩,⟨(R u112 Z2058 112),Z7710,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3384,(R (R (R Z5460 u27 27) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5974,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u32 Z1202 32),(R Z7117 u64 64),(R u32 Z1202 32),(R u32 Z1202 32)⟩,Z2576,(R Z4156 u107 107)⟩,⟨⟨(R u4 Z339 4),Z6282,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u78 Z1546 78),(R (R Z7253 u11 11) u110 110),(R u78 Z1546 78),(R u78 Z1546 78)⟩,Z2806,(R Z4732 u63 63)⟩,⟨⟨(R u78 Z633 78),(R Z6686 u64 64),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u117 Z1913 117),(R Z7478 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z3100,(R (R Z5315 u27 27) u91 91)⟩,⟨⟨(R u4 Z980 4),(R Z6907 u11 11),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u106 Z2177 106),Z7757,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3613,(R (R Z5500 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z6050,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1290,(R Z7181 u11 11),Z1290,Z1290⟩,Z2665,(R Z4260 u29 29)⟩,⟨⟨(R u68 Z377 68),Z6362,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u65 Z1698 65),(R (R Z7287 u11 11) u110 110),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2929 57),(R (R (R Z5096 u27 27) u91 91) u114 114)⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z6753 u11 11),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1973,Z7567,Z1973,Z1973⟩,Z3199,(R Z5362 u63 63)⟩,⟨⟨(R u68 Z1016 68),(R Z6931 u64 64),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u112 (R u106 Z2280 106) 112),(R (R Z7839 u64 64) u110 110),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,Z3726,(R Z5659 u120 120)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z6122,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1338,(R Z7199 u11 11),Z1338,Z1338⟩,(R (R Z2714 u114 114) u120 120),(R Z4538 u120 120)⟩,⟨⟨(R Z464 u42 42),Z6486,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1815 u107 107),Z7347,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u57 Z2947 57),(R (R Z5164 u63 63) u107 107)⟩,⟨⟨Z811,Z6798,Z811,Z811⟩,⟨Z2024,Z7665,Z2024,Z2024⟩,(R (R Z3312 u96 96) u120 120),(R Z5417 u63 63)⟩,⟨⟨Z1100,(R Z6978 u110 110),Z1100,Z1100⟩,(R (R (R Z2370 u14 14) u42 42) u48 48),Z3786,(R Z5740 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5856 u63 63) u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1162,(R Z7050 u11 11),Z1162,Z1162⟩,(R u112 Z2499 112),Z3862⟩,⟨⟨(R u78 Z274 78),(R Z6222 u11 11),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R Z1499 u95 95),(R (R Z7237 u11 11) u64 64),(R Z1499 u95 95),(R Z1499 u95 95)⟩,Z2753,(R Z4684 u114 114)⟩,⟨⟨(R u68 Z580 68),Z6630,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u68 Z1862 68),Z7445,(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z3072,(R Z5263 u23 23)⟩,⟨⟨(R Z916 u114 114),(R (R Z6880 u64 64) u110 110),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u112 Z2071 112),Z7718,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3417,(R (R (R Z5478 u27 27) u91 91) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5990,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z7136 u64 64),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,Z2613,(R Z4192 u23 23)⟩,⟨⟨(R u4 Z346 4),Z6298,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 (R u31 Z1609 31) 32),(R Z7272 u11 11),(R u32 (R u31 Z1609 31) 32),(R u32 (R u31 Z1609 31) 32)⟩,(R u117 Z2843 117),(R (R Z5064 u23 23) u107 107)⟩,⟨⟨(R u78 Z679 78),Z6702,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1924,(R (R Z7485 u64 64) u110 110),Z1924,Z1924⟩,Z3104,(R (R (R Z5321 u27 27) u91 91) u114 114)⟩,⟨⟨(R u4 Z987 4),(R Z6912 u11 11),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R u106 Z2184 106) u110 110),Z7806,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,Z3637,(R (R (R (R Z5505 u27 27) u63 63) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z6074,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1305,(R Z7186 u11 11),Z1305,Z1305⟩,Z2670,Z4296⟩,⟨⟨Z387,Z6394,Z387,Z387⟩,⟨(R Z1734 u42 42),(R (R Z7291 u11 11) u64 64),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u121 Z2934 121),(R Z5104 u29 29)⟩,⟨⟨(R u31 (R u15 Z708 15) 31),(R Z6761 u11 11),(R u31 (R u15 Z708 15) 31),(R u31 (R u15 Z708 15) 31)⟩,⟨Z1977,Z7586,Z1977,Z1977⟩,(R Z3209 u110 110),(R Z5372 u63 63)⟩,⟨⟨(R u117 Z1058 117),Z6936,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u112 Z2287 112),(R (R Z7851 u64 64) u110 110),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3733,(R Z5683 u120 120)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6142,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u32 Z1406 32),(R Z7205 u11 11),(R u32 Z1406 32),(R u32 Z1406 32)⟩,(R (R Z2718 u114 114) u120 120),(R Z4552 u63 63)⟩,⟨⟨(R u78 Z478 78),Z6512,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u4 Z1822 4),(R Z7387 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u57 Z2953 57),(R (R Z5182 u63 63) u114 114)⟩,⟨⟨(R u65 Z845 65),Z6818,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2028,(R Z7674 u110 110),Z2028,Z2028⟩,Z3339,(R (R (R Z5423 u27 27) u29 29) u91 91)⟩,⟨⟨Z1113,Z6989,Z1113,Z1113⟩,(R u15 Z2414 15),Z3794,(R (R Z5802 u107 107) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5808 u107 107),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1118,Z7022,Z1118,Z1118⟩,(R u112 Z2435 112),Z3827⟩,⟨⟨(R u65 Z219 65),(R Z6173 u11 11),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z7220 u11 11),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,(R u117 Z2738 117),(R (R Z4620 u63 63) u107 107)⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R Z6532 u64 64),(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨(R u4 Z1834 4),Z7412,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u121 (R u106 Z2978 106) 121),(R (R (R (R Z5208 u23 23) u27 27) u29 29) u91 91)⟩,⟨⟨Z882,Z6829,Z882,Z882⟩,⟨Z2040,(R (R Z7684 u64 64) u110 110),Z2040,Z2040⟩,Z3359,(R (R (R Z5429 u27 27) u29 29) u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1179 u95 95),Z7071,(R Z1179 u95 95),(R Z1179 u95 95)⟩,(R u112 (R Z2504 u110 110) 112),Z3875⟩,⟨⟨(R Z328 u79 79),Z6242,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1518,(R Z7243 u11 11),Z1518,Z1518⟩,(R u53 Z2760 53),Z4700⟩,⟨⟨(R u68 Z590 68),(R Z6650 u64 64),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u53 Z1891 53),Z7466,(R u53 Z1891 53),(R u53 Z1891 53)⟩,Z3088,(R (R Z5288 u23 23) u120 120)⟩,⟨⟨Z966,Z6898,Z966,Z966⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z7729 u64 64) u110 110),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3495,(R (R (R Z5487 u27 27) u63 63) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z6022,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u121 Z1268 121),(R Z7166 u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2646,(R (R Z4220 u23 23) u107 107)⟩,⟨⟨(R u68 Z361 68),Z6326,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1618 32),(R Z7278 u11 11),(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R u117 Z2848 117),(R Z5074 u29 29)⟩,⟨⟨(R u78 Z686 78),Z6725,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1945,Z7516,Z1945,Z1945⟩,(R u121 (R u117 Z3148 117) 121),(R Z5329 u29 29)⟩,⟨⟨(R u68 Z1004 68),Z6917,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2194,(R Z7822 u64 64),Z2194,Z2194⟩,Z3684,(R Z5534 u29 29)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z6098 u64 64),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1319,(R Z7191 u11 11),Z1319,Z1319⟩,Z2678,(R (R Z4360 u27 27) u91 91)⟩,⟨⟨(R u65 Z427 65),Z6442,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1761 u114 114),Z7304,(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u121 Z2940 121),(R Z5129 u107 107)⟩,⟨⟨(R u31 (R u15 Z719 15) 31),Z6782,(R u31 (R u15 Z719 15) 31),(R u31 (R u15 Z719 15) 31)⟩,⟨Z2003,Z7641,Z2003,Z2003⟩,(R Z3259 u95 95),(R Z5405 u114 114)⟩,⟨⟨(R u117 Z1067 117),Z6944,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2321,Z3749,(R Z5698 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5823 u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1124,(R Z7035 u64 64),Z1124,Z1124⟩,(R u112 Z2486 112),Z3837⟩,⟨⟨Z251,(R Z6190 u11 11),Z251,Z251⟩,⟨(R Z1446 u96 96),(R Z7227 u11 11),(R Z1446 u96 96),(R Z1446 u96 96)⟩,(R u117 Z2744 117),Z4644⟩,⟨⟨(R u4 Z557 4),(R Z6554 u110 110),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u68 Z1848 68),(R Z7433 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z3001 57),(R (R (R (R Z5218 u23 23) u27 27) u91 91) u120 120)⟩,⟨⟨Z892,(R Z6847 u64 64),Z892,Z892⟩,⟨Z2053,Z7695,Z2053,Z2053⟩,Z3376,(R (R (R Z5450 u27 27) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5962 u11 11),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u32 Z1197 32),(R Z7081 u64 64),(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u121 (R u117 Z2544 117) 121),Z3879⟩,⟨⟨(R Z333 u79 79),Z6266,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u78 Z1536 78),(R (R Z7247 u11 11) u64 64),(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R u117 Z2788 117),(R (R Z4720 u63 63) u120 120)⟩,⟨⟨(R u15 Z612 15),Z6666,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u117 Z1907 117),(R Z7475 u110 110),(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z3097,(R (R Z5308 u23 23) u120 120)⟩,⟨⟨(R u4 Z973 4),(R Z6903 u11 11),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u106 Z2166 106),(R Z7744 u110 110),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3531,(R (R (R Z5497 u27 27) u91 91) u114 114)⟩⟩,⟨⟨⟨(R u4 Z147 4),Z6038,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u121 Z1280 121),(R Z7176 u11 11),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2661,(R (R Z4240 u23 23) u120 120)⟩,⟨⟨(R u68 Z371 68),(R Z6346 u64 64),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u1 Z1663 1),(R Z7284 u11 11),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2881 u64 64),(R (R (R Z5088 u27 27) u29 29) u91 91)⟩,⟨⟨(R u78 Z695 78),(R Z6749 u11 11),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1969,(R Z7556 u64 64),Z1969,Z1969⟩,(R Z3180 u64 64),Z5352⟩,⟨⟨(R u68 Z1012 68),Z6927,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2242,(R Z7831 u64 64),Z2242,Z2242⟩,Z3696,(R (R (R Z5576 u29 29) u63 63) u114 114)⟩⟩,⟨⟨⟨Z175,Z6110,Z175,Z175⟩,⟨Z1331,(R Z7196 u11 11),Z1331,Z1331⟩,Z2690,Z4472⟩,⟨⟨Z436,Z6466,Z436,Z436⟩,⟨Z1803,Z7333,Z1803,Z1803⟩,(R u121 Z2944 121),Z5146⟩,⟨⟨Z758,(R Z6789 u110 110),Z758,Z758⟩,⟨Z2012,(R Z7651 u64 64),Z2012,Z2012⟩,(R u112 Z3293 112),(R Z5411 u63 63)⟩,⟨⟨Z1088,(R Z6970 u64 64),Z1088,Z1088⟩,(R Z2345 u110 110),Z3778,(R Z5731 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5853 u114 114) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1128,(R Z7041 u11 11),Z1128,Z1128⟩,(R u112 Z2490 112),Z3859⟩,⟨⟨(R u78 Z263 78),(R Z6210 u11 11),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1496 u95 95),(R (R Z7234 u11 11) u110 110),(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u117 Z2750 117),(R (R Z4679 u114 114) u120 120)⟩,⟨⟨(R u4 Z564 4),(R Z6614 u110 110),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u68 Z1857 68),(R Z7440 u110 110),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u121 Z3027 121),(R (R Z5233 u23 23) u29 29)⟩,⟨⟨(R Z913 u114 114),Z6869,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u112 Z2061 112),Z7712,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3412,(R (R Z5461 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5978,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1209,Z7122,Z1209,Z1209⟩,Z2581,Z4177⟩,⟨⟨(R u4 Z340 4),Z6286,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1548 u96 96),(R Z7254 u11 11),(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R u53 Z2807 53),(R (R (R Z5058 u23 23) u27 27) u91 91)⟩,⟨⟨(R u78 Z634 78),(R Z6690 u110 110),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u117 Z1914 117),Z7481,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3101,(R (R Z5316 u27 27) u91 91)⟩,⟨⟨(R u4 Z982 4),(R Z6909 u11 11),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u106 Z2178 106),(R Z7758 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3619,(R (R (R Z5502 u27 27) u63 63) u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z6054,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1299,(R Z7182 u11 11),Z1299,Z1299⟩,Z2666,Z4272⟩,⟨⟨(R u68 Z378 68),Z6374,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u65 Z1700 65),(R (R Z7288 u11 11) u110 110),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2930 121),(R (R (R Z5098 u27 27) u91 91) u120 120)⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z6757 u11 11),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1974 u110 110),Z7572,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R Z3205 u110 110),Z5365⟩,⟨⟨Z1023,Z6932,Z1023,Z1023⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z7841 u64 64),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,Z3727,Z5660⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6126,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1339,(R Z7200 u11 11),Z1339,Z1339⟩,(R (R Z2715 u114 114) u120 120),(R Z4540 u120 120)⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z6490 u64 64),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R Z1816 u107 107),(R Z7352 u64 64),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u57 Z2948 57),Z5169⟩,⟨⟨(R u1 Z814 1),Z6804,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2025,Z7667,Z2025,Z2025⟩,Z3321,(R (R (R Z5419 u27 27) u29 29) u91 91)⟩,⟨⟨Z1104,(R Z6981 u64 64),Z1104,Z1104⟩,(R (R (R Z2374 u14 14) u42 42) u48 48),Z3787,(R (R Z5742 u63 63) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5859 u63 63) u114 114) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1165,(R Z7051 u11 11),Z1165,Z1165⟩,(R u112 Z2500 112),Z3866⟩,⟨⟨Z277,(R Z6226 u11 11),Z277,Z277⟩,⟨Z1500,(R Z7238 u11 11),Z1500,Z1500⟩,(R u53 Z2754 53),(R (R Z4690 u63 63) u114 114)⟩,⟨⟨(R u68 Z581 68),Z6634,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u68 Z1863 68),Z7447,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R Z3074 u64 64),(R (R Z5264 u23 23) u120 120)⟩,⟨⟨Z917,(R Z6883 u64 64),Z917,Z917⟩,⟨(R Z2079 u120 120),(R Z7719 u110 110),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3418,(R (R (R (R Z5480 u27 27) u63 63) u91 91) u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z6002,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R Z1232 u96 96) u120 120),Z7155,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,Z2623,(R (R (R Z4194 u23 23) u27 27) u91 91)⟩,⟨⟨(R u4 Z347 4),Z6302,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 (R u31 Z1611 31) 32),(R Z7273 u11 11),(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩,(R u117 Z2844 117),(R Z5065 u23 23)⟩,⟨⟨(R u78 Z680 78),(R Z6706 u64 64),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1935,(R Z7487 u64 64),Z1935,Z1935⟩,(R u57 (R u53 Z3110 53) 57),(R (R (R Z5323 u27 27) u91 91) u120 120)⟩,⟨⟨(R u4 Z989 4),(R (R Z6913 u11 11) u110 110),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z7807 u64 64),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,Z3639,(R (R Z5506 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z6078,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1310,(R (R Z7187 u11 11) u64 64),Z1310,Z1310⟩,Z2671,Z4303⟩,⟨⟨(R u1 Z392 1),(R Z6398 u64 64),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1736 u42 42),(R (R Z7292 u11 11) u64 64),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u121 Z2936 121),(R Z5107 u29 29)⟩,⟨⟨(R u15 Z709 15),(R Z6762 u11 11),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1982,(R (R Z7629 u64 64) u110 110),Z1982,Z1982⟩,Z3242,(R (R Z5389 u63 63) u107 107)⟩,⟨⟨(R u117 Z1059 117),Z6938,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2295,(R Z7852 u64 64),Z2295,Z2295⟩,Z3737,(R Z5693 u114 114)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6146,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 Z1407 32),(R Z7209 u11 11),(R u32 Z1407 32),(R u32 Z1407 32)⟩,(R u53 Z2728 53),(R Z4604 u107 107)⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z6514,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u4 Z1825 4),(R Z7391 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 Z2955 57),(R Z5183 u120 120)⟩,⟨⟨(R u65 Z849 65),Z6821,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2029,Z7675,Z2029,Z2029⟩,Z3352,(R (R (R (R Z5425 u27 27) u29 29) u91 91) u114 114)⟩,⟨⟨Z1114,(R Z6991 u64 64),Z1114,Z1114⟩,(R u15 Z2416 15),Z3795,(R (R Z5804 u107 107) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5811 u107 107) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1119,(R Z7026 u64 64),Z1119,Z1119⟩,Z2441,Z3828⟩,⟨⟨Z225,(R Z6174 u11 11),Z225,Z225⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z7222 u11 11),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,(R u117 Z2740 117),Z4632⟩,⟨⟨(R (R (R Z544 u79 79) u91 91) u107 107),Z6542,(R (R (R Z544 u79 79) u91 91) u107 107),(R (R (R Z544 u79 79) u91 91) u107 107)⟩,⟨(R u4 Z1836 4),Z7421,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u121 Z2979 121),(R (R (R (R Z5213 u23 23) u27 27) u91 91) u107 107)⟩,⟨⟨Z885,Z6831,Z885,Z885⟩,⟨Z2042,(R Z7686 u64 64),Z2042,Z2042⟩,Z3372,(R (R (R (R Z5430 u27 27) u29 29) u63 63) u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5867 u63 63),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1180 u95 95),Z7076,(R Z1180 u95 95),(R Z1180 u95 95)⟩,(R u112 (R Z2506 u110 110) 112),Z3876⟩,⟨⟨(R Z329 u79 79),Z6246,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1531,(R (R Z7244 u11 11) u110 110),Z1531,Z1531⟩,(R u53 Z2761 53),Z4704⟩,⟨⟨(R u68 Z592 68),Z6654,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u117 Z1900 117),(R Z7467 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z3094,(R Z5289 u23 23)⟩,⟨⟨(R Z967 u91 91),(R Z6900 u64 64),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u121 Z2126 121),Z7730,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3498,(R (R (R Z5494 u27 27) u91 91) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z6026 u64 64),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 Z1270 121),(R (R Z7169 u64 64) u110 110),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2649,(R Z4224 u23 23)⟩,⟨⟨(R u68 Z365 68),Z6330,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1620 32),(R Z7280 u11 11),(R u32 Z1620 32),(R u32 Z1620 32)⟩,Z2875,Z5076⟩,⟨⟨(R u78 Z689 78),Z6726,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1957,Z7520,Z1957,Z1957⟩,(R u121 (R u117 Z3149 117) 121),(R (R Z5334 u29 29) u114 114)⟩,⟨⟨(R u68 Z1006 68),Z6920,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2197,Z7824,Z2197,Z2197⟩,Z3690,(R (R Z5536 u29 29) u114 114)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z6100 u64 64),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1325,(R Z7192 u11 11),Z1325,Z1325⟩,Z2679,(R (R Z4364 u27 27) u91 91)⟩,⟨⟨(R u65 Z428 65),(R Z6446 u64 64),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1765,(R Z7306 u64 64),Z1765,Z1765⟩,(R u121 Z2941 121),Z5130⟩,⟨⟨(R u15 Z720 15),Z6785,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z2007,(R Z7642 u64 64),Z2007,Z2007⟩,(R Z3260 u95 95),(R (R Z5407 u63 63) u114 114)⟩,⟨⟨(R u117 Z1069 117),(R Z6945 u64 64),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2334,Z3756,Z5699⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5827 u63 63) u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1125,(R Z7036 u64 64),Z1125,Z1125⟩,(R u112 Z2487 112),Z3840⟩,⟨⟨(R Z253 u14 14),(R Z6194 u11 11),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1479,(R Z7230 u11 11),Z1479,Z1479⟩,(R u117 Z2745 117),(R Z4648 u63 63)⟩,⟨⟨(R u4 Z560 4),Z6558,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u68 Z1851 68),Z7436,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z3002 57),(R (R (R Z5219 u23 23) u27 27) u91 91)⟩,⟨⟨Z895,(R Z6862 u64 64),Z895,Z895⟩,⟨(R Z2055 u48 48),(R Z7696 u64 64),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3380,(R (R (R Z5453 u27 27) u63 63) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5966,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1198,Z7093,Z1198,Z1198⟩,(R u121 (R u117 Z2550 117) 121),Z3881⟩,⟨⟨Z334,Z6270,Z334,Z334⟩,⟨(R u78 Z1543 78),(R Z7249 u11 11),(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R u117 Z2789 117),Z4724⟩,⟨⟨(R u78 Z631 78),(R Z6670 u64 64),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u117 Z1909 117),Z7476,(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z3098,(R (R (R Z5309 u23 23) u63 63) u120 120)⟩,⟨⟨(R u4 Z976 4),(R Z6905 u11 11),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u106 Z2171 106),Z7752,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3566,(R (R (R (R Z5498 u27 27) u63 63) u91 91) u114 114)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z6042,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1282 u91 91),(R Z7177 u11 11),(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2662,(R (R Z4252 u23 23) u63 63)⟩,⟨⟨(R u68 Z372 68),Z6350,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u65 Z1689 65),(R Z7285 u11 11),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2883 u64 64),(R (R (R Z5093 u27 27) u91 91) u107 107)⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z6750 u11 11),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1971 u110 110),(R (R Z7563 u64 64) u110 110),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R Z3182 u64 64),(R Z5357 u114 114)⟩,⟨⟨(R u68 Z1013 68),Z6929,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z7832 u64 64),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,Z3719,(R (R (R Z5583 u29 29) u63 63) u120 120)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6114,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1335,(R Z7197 u11 11),Z1335,Z1335⟩,Z2691,(R Z4512 u63 63)⟩,⟨⟨Z440,Z6470,Z440,Z440⟩,⟨(R Z1813 u107 107),Z7335,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u121 Z2945 121),(R Z5147 u63 63)⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z6791,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z2016,Z7661,Z2016,Z2016⟩,(R u112 Z3296 112),(R Z5412 u120 120)⟩,⟨⟨Z1090,Z6971,Z1090,Z1090⟩,(R Z2346 u110 110),Z3780,(R Z5738 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5854 u114 114),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1158,(R Z7042 u11 11),Z1158,Z1158⟩,(R u112 Z2497 112),Z3860⟩,⟨⟨(R u78 Z268 78),(R Z6214 u11 11),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1497 u95 95),(R Z7235 u11 11),(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u117 Z2751 117),(R (R Z4680 u114 114) u120 120)⟩,⟨⟨(R u4 Z566 4),Z6622,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u68 Z1859 68),Z7442,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z3036 121),(R (R Z5259 u23 23) u107 107)⟩,⟨⟨(R Z914 u114 114),(R Z6873 u64 64),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u112 Z2065 112),Z7715,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3413,(R (R (R (R Z5475 u27 27) u91 91) u107 107) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5982,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1211,Z7126,Z1211,Z1211⟩,Z2582,Z4179⟩,⟨⟨(R u4 Z341 4),(R Z6290 u64 64),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 (R u31 Z1607 31) 32),(R Z7255 u11 11),(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩,(R u53 Z2809 53),(R (R Z5059 u23 23) u29 29)⟩,⟨⟨(R u78 Z635 78),(R Z6694 u110 110),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u117 Z1917 117),(R Z7482 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z3102,(R (R (R Z5318 u27 27) u91 91) u107 107)⟩,⟨⟨(R u4 Z984 4),(R Z6910 u11 11),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u106 Z2182 106),(R Z7768 u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3633,(R (R (R Z5503 u27 27) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z6058,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1300,(R Z7183 u11 11),Z1300,Z1300⟩,Z2667,(R Z4280 u107 107)⟩,⟨⟨(R u68 Z379 68),Z6378,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1706,(R (R (R Z7289 u11 11) u64 64) u110 110),Z1706,Z1706⟩,(R u121 Z2932 121),(R (R Z5100 u27 27) u91 91)⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z6758 u11 11),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R Z1975 u110 110),Z7576,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R Z3207 u110 110),Z5368⟩,⟨⟨(R u117 Z1053 117),Z6934,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u106 Z2284 106),(R Z7842 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3729,Z5661⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6130,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1340,(R (R Z7201 u11 11) u64 64),Z1340,Z1340⟩,(R Z2716 u114 114),Z4544⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z6494,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1817 u107 107),(R Z7382 u64 64),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u57 Z2950 57),(R Z5171 u63 63)⟩,⟨⟨(R u65 Z840 65),(R Z6805 u64 64),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2026,(R Z7672 u64 64),Z2026,Z2026⟩,Z3331,(R (R (R Z5420 u27 27) u29 29) u91 91)⟩,⟨⟨Z1105,Z6985,Z1105,Z1105⟩,Z2401,Z3789,(R Z5751 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5860 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1176 u95 95),(R (R Z7052 u11 11) u64 64),(R Z1176 u95 95),(R Z1176 u95 95)⟩,(R u112 (R Z2501 u110 110) 112),Z3868⟩,⟨⟨Z281,(R (R Z6230 u11 11) u64 64),Z281,Z281⟩,⟨(R u32 Z1511 32),(R Z7240 u11 11),(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R u53 Z2755 53),(R (R Z4692 u63 63) u114 114)⟩,⟨⟨(R u68 Z586 68),(R Z6638 u110 110),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u68 Z1864 68),(R Z7452 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R Z3078 u64 64),(R Z5265 u23 23)⟩,⟨⟨(R Z941 u27 27),(R Z6884 u11 11),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u57 Z2095 57),Z7720,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3420,(R (R (R Z5482 u27 27) u91 91) u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z6006,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z1233 u96 96) u120 120),Z7158,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,Z2634,(R (R (R Z4196 u23 23) u27 27) u91 91)⟩,⟨⟨(R u4 Z351 4),Z6306,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 (R u31 Z1612 31) 32),(R Z7275 u11 11),(R u32 (R u31 Z1612 31) 32),(R u32 (R u31 Z1612 31) 32)⟩,(R u117 Z2845 117),(R Z5071 u23 23)⟩,⟨⟨(R u78 Z681 78),(R Z6710 u64 64),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1937,(R Z7488 u64 64),Z1937,Z1937⟩,(R u57 (R u53 Z3122 53) 57),(R (R Z5324 u27 27) u91 91)⟩,⟨⟨(R u4 Z990 4),(R Z6914 u11 11),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u106 Z2186 106),(R (R Z7814 u64 64) u110 110),(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3641,(R (R (R Z5507 u27 27) u63 63) u91 91)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z6082,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1313,(R Z7188 u11 11),Z1313,Z1313⟩,Z2672,(R Z4312 u63 63)⟩,⟨⟨(R u65 Z415 65),Z6402,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1738 u42 42),Z7296,(R Z1738 u42 42),(R Z1738 u42 42)⟩,(R u121 Z2937 121),(R Z5113 u29 29)⟩,⟨⟨(R u31 (R u15 Z713 15) 31),(R (R Z6763 u11 11) u64 64),(R u31 (R u15 Z713 15) 31),(R u31 (R u15 Z713 15) 31)⟩,⟨Z1984,Z7635,Z1984,Z1984⟩,Z3243,(R Z5396 u63 63)⟩,⟨⟨(R u117 Z1062 117),Z6940,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2299,Z3738,(R (R Z5694 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z6154 u110 110),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1435,(R (R Z7211 u11 11) u110 110),Z1435,Z1435⟩,(R u53 Z2735 53),(R (R Z4608 u107 107) u120 120)⟩,⟨⟨(R u106 Z482 106),(R Z6518 u110 110),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u4 Z1827 4),(R Z7397 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u121 Z2973 121),Z5184⟩,⟨⟨(R u65 Z851 65),Z6823,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2030,Z7676,Z2030,Z2030⟩,Z3353,(R (R (R Z5426 u27 27) u29 29) u91 91)⟩,⟨⟨Z1115,(R Z7000 u64 64),Z1115,Z1115⟩,(R u15 Z2419 15),Z3799,(R (R Z5805 u107 107) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19864 ok19864)
