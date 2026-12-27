import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s29392 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3244383) (lf 155655) (lf 155655)) (node (lf 1026915284316102788) (lf 125351036878876) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 15638012101) (lf 927843783054671926) (lf 15638012101) (lf 15638012101)) (node (lf 2089199) (lf 17181728862) (lf 2089199) (lf 2089199))) (node (node (lf 1138699) (lf 8926101532) (lf 1138699) (lf 1138699)) (node (lf 130304007577765) (lf 7600842271570151194654) (lf 130304007577765) (lf 130304007577765)) (node (lf 64327135043605) (lf 8486529196882861523002) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800679) (lf 1153018271562596372) (lf 8523800679) (lf 8523800679))) (node (node (lf 1543675923) (lf 113258623778868) (lf 1543675923) (lf 1543675923)) (node (lf 34638441930775) (lf 9371729710346070769708) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332555767837) (lf 1144039658134208608) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105599) (lf 107764757299268) (lf 2105599) (lf 2105599))) (node (node (lf 837756402512576650) (lf 1144031962157006934) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015844126878) (lf 963865983540887598) (lf 105015844126878) (lf 105015844126878)) (node (lf 131407143297191) (lf 103365099675684) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309873) (lf 855787295641944120) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335435) (lf 3457383) (lf 1335435) (lf 1335435)) (node (lf 2751782949) (lf 954865381221548060) (lf 2751782949) (lf 2751782949)) (node (lf 100344827939109294114947140) (lf 1026933971449659446) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906709681) (lf 846766899294666764) (lf 15906709681) (lf 15906709681))) (node (node (lf 42333143932939) (lf 783713205641134110) (lf 42333143932939) (lf 42333143932939)) (node (lf 34637770743823) (lf 1144001175226843166) (lf 34637770743823) (lf 34637770743823)) (node (lf 9002984002601856041108) (lf 1144030862041055308) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577798329) (lf 891800697216483350) (lf 16577798329) (lf 16577798329))) (node (node (lf 83417800140907063963435012) (lf 126450682740741) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11585104751532957843482) (lf 1144008871808253996) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825364418639) (lf 1022421578547707918) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326217) (lf 140750643003460) (lf 3326217) (lf 3326217))) (node (node (lf 52228882882575) (lf 1144040758115811430) (lf 52228882882575) (lf 52228882882575)) (node (lf 14161584323) (lf 9371909855430677545006) (lf 14161584323) (lf 14161584323)) (node (lf 1908965) (lf 140752723427366) (lf 1908965) (lf 1908965)) (node (lf 3473723) (lf 140751448539216) (lf 3473723) (lf 3473723)))) (node (node (node (lf 188423) (lf 3539315) (lf 188423) (lf 188423)) (node (lf 15637749925) (lf 113256140750876) (lf 15637749925) (lf 15637749925)) (node (lf 131405666967751) (lf 1144039658134208566) (lf 131405666967751) (lf 131405666967751)) (node (lf 958515) (lf 103364831592462) (lf 958515) (lf 958515))) (node (node (lf 81605370723237347941498886) (lf 94566925893676) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131404458745999) (lf 927828389892030494) (lf 131404458745999) (lf 131404458745999)) (node (lf 1108004270019068102) (lf 963883576398102606) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1153056760108089528) (lf 855771900465889306) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 711652314142883974) (lf 9060483148) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 846779546229620890) (lf 963864884700430380) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 811075) (lf 1022418280549646358) (lf 811075) (lf 811075)) (node (lf 3326229) (lf 1153018272636338212) (lf 3326229) (lf 3326229))) (node (node (lf 855771900802187406) (lf 1134993975837704220) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1630279) (lf 102261024309300) (lf 1630279) (lf 1630279)) (node (lf 1958125) (lf 108864268427334) (lf 1958125) (lf 1958125)) (node (lf 3211591) (lf 990906273539784784) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1106053) (lf 3473791) (lf 1106053) (lf 1106053)) (node (lf 12550758563) (lf 139646433230876) (lf 12550758563) (lf 12550758563)) (node (lf 14027448465) (lf 9298086856935755857978) (lf 14027448465) (lf 14027448465)) (node (lf 1728691) (lf 1153025967741452302) (lf 1728691) (lf 1728691))) (node (node (lf 3288473615) (lf 95666571755566) (lf 3288473615) (lf 3288473615)) (node (lf 797232803100295312) (lf 9371900839435329765406) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564384921) (lf 9298122900026426048596) (lf 14564384921) (lf 14564384921)) (node (lf 1153060609204256956) (lf 91270203293734) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 10805780629) (lf 1144027563506122759) (lf 10805780629) (lf 10805780629)) (node (lf 4228243487) (lf 837765192095285294) (lf 4228243487) (lf 4228243487)) (node (lf 130307497435301) (lf 124805711134758) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227941) (lf 1044938478783889446) (lf 3227941) (lf 3227941))) (node (node (lf 12013887651) (lf 95662612267036) (lf 12013887651) (lf 12013887651)) (node (lf 4899528773) (lf 1144027563506122804) (lf 4899528773) (lf 4899528773)) (node (lf 8389500973) (lf 1022438074846249028) (lf 8389500973) (lf 8389500973)) (lf 3244369)))) (node (node (node (node (lf 548875) (lf 3408225) (lf 548875) (lf 548875)) (node (lf 88858040197222780681601030) (lf 102258474139676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 1026922976333217846) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 846758103201513484) (lf 16040911055) (lf 16040911055))) (node (node (lf 9597722763) (lf 116557158711324) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884133) (lf 9297942726354516951070) (lf 130304812884133) (lf 130304812884133)) (node (lf 102762974726248130400518164) (lf 9372080998813587701818) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986798647) (lf 855765299369590804) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094675) (lf 8926265396) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 94564442865708) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718556749) (lf 9371981942711529554020) (lf 68725718556749) (lf 68725718556749)) (node (lf 3293443) (lf 120958896832604) (lf 3293443) (lf 3293443))) (node (node (lf 51129237020685) (lf 138547391594592) (lf 51129237020685) (lf 51129237020685)) (node (lf 139650795946142) (lf 7822347324439237607470) (lf 139650795946142) (lf 139650795946142)) (node (lf 9076843046387410583718) (lf 1022425978070679588) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473717) (lf 140749837156408) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597603) (lf 3228009) (lf 1597603) (lf 1597603)) (node (lf 3288670245) (lf 1035930175722176540) (lf 3288670245) (lf 3288670245)) (node (lf 100344827939109294114897932) (lf 1026937269984591926) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17248886993) (lf 140750105968652) (lf 17248886993) (lf 17248886993))) (node (node (lf 80999653353768227677749252) (lf 954849991481524254) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318524510375) (lf 954849988058726430) (lf 97318524510375) (lf 97318524510375)) (node (lf 52232775721031) (lf 125351037239372) (lf 52232775721031) (lf 52232775721031)) (node (lf 17248985273) (lf 1044923084547358742) (lf 17248985273) (lf 17248985273))) (node (node (lf 83572884127876) (lf 139646903238710) (lf 83572884127876) (lf 83572884127876)) (node (lf 105016045559979) (lf 9297996777246626889772) (lf 105016045559979) (lf 105016045559979)) (node (lf 12913153249393488019486) (lf 124805308383252) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3260685) (lf 990906277968969808) (lf 3260685) (lf 3260685))) (node (node (lf 88521357615255) (lf 774706000279355420) (lf 88521357615255) (lf 88521357615255)) (node (lf 1613893) (lf 1144009971320225838) (lf 1613893) (lf 1613893)) (node (lf 1908905) (lf 1022424879364341808) (lf 1908905) (lf 1908905)) (node (lf 3375425) (lf 17181409374) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (node (lf 8560118009301034123428) (lf 963886874261880860) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 936862535504150670) (lf 954865381221695546) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 811059) (lf 972865489972428814) (lf 811059) (lf 811059))) (node (node (lf 113810124972175) (lf 954857687928700972) (lf 113810124972175) (lf 113810124972175)) (node (lf 8781505959783715651726) (lf 1026907583170576414) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1108004270018969750) (lf 9371909873022863589454) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1007675) (lf 990879889287249946) (lf 1007675) (lf 1007675))) (node (node (lf 963857191810515078) (lf 139646903238732) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16912982202) (lf 1135001672419639340) (lf 16912982202) (lf 16912982202)) (node (lf 1859779) (lf 1022424877619511318) (lf 1859779) (lf 1859779)) (node (lf 3277079) (lf 855787294299766820) (lf 3277079) (lf 3277079))) (node (node (lf 88521290481808) (lf 94561624227868) (lf 88521290481808) (lf 88521290481808)) (node (lf 98531217821732469624815622) (lf 113254932774964) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958115) (lf 120958896332892) (lf 1958115) (lf 1958115)) (lf 3342663))) (node (node (node (lf 1646727) (lf 86870344319004) (lf 1646727) (lf 1646727)) (node (lf 24741897609229) (lf 1144040757645852700) (lf 24741897609229) (lf 24741897609229)) (node (lf 1745107) (lf 8486457139288823463994) (lf 1745107) (lf 1745107)) (node (lf 8389566549) (lf 103364831641620) (lf 8389566549) (lf 8389566549))) (node (node (lf 5436219409) (lf 954858787440328750) (lf 5436219409) (lf 5436219409)) (node (lf 3959873587) (lf 9371909846634584522782) (lf 3959873587) (lf 3959873587)) (node (lf 14832787659) (lf 1135023662652194900) (lf 14832787659) (lf 14832787659)) (node (lf 14093884496544902529086) (lf 936845490254381104) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14563942553) (lf 116557293027412) (lf 14563942553) (lf 14563942553)) (node (lf 34638576148511) (lf 963865983540707374) (lf 34638576148511) (lf 34638576148511)) (node (lf 8707908163813707907236) (lf 15235252384) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3211559) (lf 1153022671488221232) (lf 3211559) (lf 3211559))) (node (node (lf 55528894341157) (lf 95663954444316) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416069) (lf 1026938369496236084) (lf 5436416069) (lf 5436416069)) (node (lf 1941677) (lf 1022431477910601798) (lf 1941677) (lf 1941677)) (lf 3473749)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 127005338443943) (lf 117653515976732) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893198019) (lf 116553870311478) (lf 13893198019) (lf 13893198019)) (node (lf 16040714415) (lf 103364831576076) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403045515) (lf 9060483100) (lf 10403045515) (lf 10403045515)) (node (lf 8707655931444491223180) (lf 86866519293982) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 134705007239381) (lf 1035941170838618188) (lf 134705007239381) (lf 134705007239381)) (node (lf 2023639) (lf 720660612841160726) (lf 2023639) (lf 2023639))) (node (node (lf 12013723795) (lf 139646903238708) (lf 12013723795) (lf 12013723795)) (node (lf 31339772813353) (lf 94563100704812) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980353237) (lf 124805308317708) (lf 16980353237) (lf 16980353237)) (node (lf 3514795) (lf 882809991307231294) (lf 3514795) (lf 3514795))) (node (node (lf 1302559) (lf 1035953265466703877) (lf 1302559) (lf 1302559)) (node (lf 175926021652528) (lf 9298086850338686091310) (lf 175926021652528) (lf 175926021652528)) (node (lf 13282128667113555558440) (lf 140752723410980) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473719) (lf 936853188714823742) (lf 3473719) (lf 3473719)))) (node (node (node (lf 172037) (lf 3359083) (lf 172037) (lf 172037)) (node (lf 7046832169) (lf 117653516156956) (lf 7046832169) (lf 7046832169)) (node (lf 52232238784527) (lf 1035945568885194806) (lf 52232238784527) (lf 52232238784527)) (node (lf 1153052362330144976) (lf 846759202847375374) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 774698310208405636) (lf 86870344859678) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318524477583) (lf 1035914782559354910) (lf 97318524477583) (lf 97318524477583)) (node (lf 103367511432038939215151174) (lf 1144039658134208588) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248887001) (lf 855787293360242710) (lf 17248887001) (lf 17248887001))) (node (node (lf 47832447049751) (lf 102263507648570) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916399583387) (lf 1135001672419475500) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555800657) (lf 124807187431444) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260687) (lf 118757993988184) (lf 3260687) (lf 3260687))) (node (node (lf 105014166282391) (lf 837756396002066460) (lf 105014166282391) (lf 105014166282391)) (node (lf 97926681115941660810297348) (lf 5100716084) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 893003) (lf 124807187726392) (lf 893003) (lf 893003)) (node (lf 3522881) (lf 990896377935134782) (lf 3522881) (lf 3522881)))) (node (node (node (lf 204805) (lf 3441021) (lf 204805) (lf 204805)) (node (lf 3959808043) (lf 117654187327516) (lf 3959808043) (lf 3959808043)) (node (lf 1712209) (lf 1035930175722324026) (lf 1712209) (lf 1712209)) (node (lf 2007267) (lf 140748226936846) (lf 2007267) (lf 2007267))) (node (node (lf 113811198828687) (lf 1035922481355735084) (lf 113811198828687) (lf 113811198828687)) (node (lf 3288719405) (lf 7896134291938117009438) (lf 3288719405) (lf 3288719405)) (node (lf 53332287332377) (lf 1144027563506270286) (lf 53332287332377) (lf 53332287332377)) (node (lf 1711436586065756252) (lf 1153018271965249562) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 5972893719) (lf 963883578881130574) (lf 5972893719) (lf 5972893719)) (node (lf 1564735) (lf 9371981911925203976236) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 124805308432410) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244315) (lf 140748494979108) (lf 3244315) (lf 3244315))) (node (node (lf 10805772432) (lf 963864884028997660) (lf 10805772432) (lf 10805772432)) (node (lf 118211393151171) (lf 125351037075508) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859755) (lf 17181409379) (lf 1859755) (lf 1859755)) (lf 3490125))) (node (node (node (lf 1646725) (lf 95666437472284) (lf 1646725) (lf 1646725)) (node (lf 11068532857727317475340) (lf 774706000950558750) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14430134419) (lf 8412679170193105797178) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 990879888884596756) (lf 7852433461) (lf 7852433461))) (node (node (lf 14026940559) (lf 1035923578652311557) (lf 14026940559) (lf 14026940559)) (node (lf 12550824083) (lf 1144001175227203614) (lf 12550824083) (lf 12550824083)) (node (lf 14765670602) (lf 9372081013107238862932) (lf 14765670602) (lf 14765670602)) (node (lf 141304358953151) (lf 103366442352696) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10404098780955983101962) (lf 1135023663256404052) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 69823216705567) (lf 837765193303277614) (lf 69823216705567) (lf 69823216705567)) (node (lf 57731273252903) (lf 124808529707088) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326247) (lf 1153025970023153712) (lf 3326247) (lf 3326247))) (node (node (lf 88255274414894044227608580) (lf 1144009971319816220) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7047094345) (lf 125351037239348) (lf 7047094345) (lf 7047094345)) (node (lf 1957999) (lf 124808529166416) (lf 1957999) (lf 1957999)) (lf 3408215)))) (node (node (node (node (lf 1138823) (lf 3457381) (lf 1138823) (lf 1138823)) (node (lf 1035920284480454790) (lf 138546787041308) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663115) (lf 138546787221558) (lf 1663115) (lf 1663115)) (node (lf 17248936113) (lf 972865489838211084) (lf 17248936113) (lf 17248936113))) (node (node (lf 13624369291) (lf 138547525812252) (lf 13624369291) (lf 13624369291)) (node (lf 1433647) (lf 86867861471262) (lf 1433647) (lf 1433647)) (node (lf 134705007206597) (lf 116554675683404) (lf 134705007206597) (lf 134705007206597)) (node (lf 17249001705) (lf 792721505414152214) (lf 17249001705) (lf 17249001705))) (node (node (lf 7748434236364146507923) (lf 117656670355510) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416516248) (lf 94564442882092) (lf 12416516248) (lf 12416516248)) (node (lf 53332690001951) (lf 140752723214348) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211529) (lf 990896382364319806) (lf 3211529) (lf 3211529))) (node (node (lf 34636696870927) (lf 1144039658134208519) (lf 34636696870927) (lf 34636696870927)) (node (lf 1597507) (lf 9298113871936450363438) (lf 1597507) (lf 1597507)) (node (lf 15638257893) (lf 1022421580158320678) (lf 15638257893) (lf 15638257893)) (node (lf 3309881) (lf 1044939579771912254) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1220741) (lf 3482023) (lf 1220741) (lf 1220741)) (node (lf 12416524455) (lf 138546787221532) (lf 12416524455) (lf 12416524455)) (node (lf 100949364644900102929432590) (lf 138546787385398) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1153052362061512880) (lf 7010456380421731205134) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 1171471) (lf 1134993976576671774) (lf 1171471) (lf 1171471)) (node (lf 131403519221903) (lf 7896044219945569435678) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311441649815) (lf 954876377143345230) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153056760913527000) (lf 882787996645490710) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 84023517546408279848181766) (lf 1135009369605242938) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 102816351084699) (lf 9371873825534146887724) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585320401457315920) (lf 1044959918052671508) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195157) (lf 127554087092318) (lf 3195157) (lf 3195157))) (node (node (lf 105014031999119) (lf 963857187447488540) (lf 105014031999119) (lf 105014031999119)) (node (lf 1026930679425286276) (lf 139646432886836) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909355) (lf 104466221916222) (lf 909355) (lf 909355)) (node (lf 3227973) (lf 8560226106682844512324) (lf 3227973) (lf 3227973)))) (node (node (node (lf 335897) (lf 3359103) (lf 335897) (lf 335897)) (node (lf 11611234443) (lf 1144031961552699420) (lf 11611234443) (lf 11611234443)) (node (lf 12396576851988690042896) (lf 7896134307331279798330) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023635) (lf 855787292823371790) (lf 2023635) (lf 2023635))) (node (node (lf 7600842271574581174406) (lf 1144008872278605868) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11879702697) (lf 7896161313535881281566) (lf 11879702697) (lf 11879702697)) (node (lf 12691792317210304249880) (lf 9371981930616901648462) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 141304224522429) (lf 1153025968546758682) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10268893333) (lf 1026933973664432206) (lf 10268893333) (lf 10268893333)) (node (lf 8523341883) (lf 95662612316206) (lf 8523341883) (lf 8523341883)) (node (lf 130307766132933) (lf 103364428587034) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522845) (lf 1153018272770555942) (lf 3522845) (lf 3522845))) (node (node (lf 11476967587) (lf 1144008871808172060) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 954876376337989684) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389501029) (lf 140752723623998) (lf 8389501029) (lf 8389501029)) (lf 3457359))) (node (node (node (lf 1384601) (lf 9060122652) (lf 1384601) (lf 1384601)) (node (lf 95119232770189) (lf 9371720695450234617886) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734814781461) (lf 1026922976333529146) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549861) (lf 846766899831537684) (lf 16980549861) (lf 16980549861))) (node (node (lf 11879587985) (lf 1144009971924451374) (lf 11879587985) (lf 11879587985)) (node (lf 11363716797751741530132) (lf 9371981904228622581790) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14094516378) (lf 1144031961552781398) (lf 14094516378) (lf 14094516378)) (node (lf 140754603065534) (lf 990893083829436472) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 10671579275) (lf 117656804655190) (lf 10671579275) (lf 10671579275)) (node (lf 105015911243935) (lf 8486340039101441851438) (lf 105015911243935) (lf 105015911243935)) (node (lf 131407277777095) (lf 127558583844968) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457325) (lf 1153040263674527792) (lf 3457325) (lf 3457325))) (node (node (lf 774711505958748292) (lf 113254932578332) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14564270279) (lf 1144039658134208564) (lf 14564270279) (lf 14564270279)) (node (lf 8523735119) (lf 124809066037336) (lf 8523735119) (lf 8523735119)) (lf 3211609))))) (node (node (node (node (node (lf 286727) (lf 3277151) (lf 286727) (lf 286727)) (node (lf 1368103) (lf 126450682724380) (lf 1368103) (lf 1368103)) (node (lf 14564335817) (lf 954865381221548086) (lf 14564335817) (lf 14564335817)) (node (lf 1958095) (lf 140753059471464) (lf 1958095) (lf 1958095))) (node (node (lf 1006739467) (lf 9060319260) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511117) (lf 7822203200455068467230) (lf 103915728511117) (lf 103915728511117)) (node (lf 102762974726248130400632900) (lf 9371972912422530613306) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523800663) (lf 855787293226024980) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812111379) (lf 116557158711348) (lf 1812111379) (lf 1812111379)) (node (lf 31339772698647) (lf 94561624293420) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725987057741) (lf 1135033558256894048) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105597) (lf 108864268927046) (lf 2105597) (lf 2105597))) (node (node (lf 15944730714125) (lf 125353386082400) (lf 15944730714125) (lf 15944730714125)) (node (lf 139650796044462) (lf 95663954690094) (lf 139650796044462) (lf 139650796044462)) (node (lf 9076870068535266394310) (lf 124807187562532) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375413) (lf 1044938479991849016) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597579) (lf 3539303) (lf 1597579) (lf 1597579)) (node (lf 3288670247) (lf 963872580610506780) (lf 3288670247) (lf 3288670247)) (node (lf 100344237589254090412032012) (lf 1135020364117164086) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17248919761) (lf 1153018271025725452) (lf 17248919761) (lf 17248919761))) (node (node (lf 24740957921293) (lf 86870478716958) (lf 24740957921293) (lf 24740957921293)) (node (lf 34637770711055) (lf 837756396002263070) (lf 34637770711055) (lf 34637770711055)) (node (lf 9003002017000365523092) (lf 117654187327564) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577667257) (lf 972865490509299734) (lf 16577667257) (lf 16577667257))) (node (node (lf 83418980732527781374738436) (lf 126452763508790) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11585104749883086422042) (lf 837764093791649836) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52232641437727) (lf 1022424877082640398) (lf 52232641437727) (lf 52232641437727)) (node (lf 3178765) (lf 936857584882286662) (lf 3178765) (lf 3178765))) (node (node (lf 52231030431767) (lf 1144040758250029158) (lf 52231030431767) (lf 52231030431767)) (node (lf 14161600707) (lf 1026916379263762478) (lf 14161600707) (lf 14161600707)) (node (lf 15638241481) (lf 1022418282294476848) (lf 15638241481) (lf 15638241481)) (node (lf 3506491) (lf 140751985410136) (lf 3506491) (lf 3506491)))) (node (node (node (lf 319495) (lf 3252619) (lf 319495) (lf 319495)) (node (lf 12416589993) (lf 1035941170838618140) (lf 12416589993) (lf 12416589993)) (node (lf 114912858267791) (lf 1144040757645852726) (lf 114912858267791) (lf 114912858267791)) (node (lf 974947) (lf 855771899660582926) (lf 974947) (lf 974947))) (node (node (lf 81605370723245044590043142) (lf 94566925910060) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 7010555477762724118670) (lf 954849988058906654) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 972895731106496662) (lf 8412679181188222074958) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1153055660596461752) (lf 882793498230161434) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 7895918115861830975622) (lf 125353251864652) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 855786745484361882) (lf 9298122878036193493036) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 811043) (lf 103364160151574) (lf 811043) (lf 811043)) (node (lf 3162391) (lf 7231952429390097743908) (lf 3162391) (lf 3162391))) (node (node (lf 855771900802154638) (lf 1144001175226662940) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 56630687948871) (lf 1035930175722176564) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941731) (lf 114361826566224) (lf 1941731) (lf 1941731)) (node (lf 3227975) (lf 990910671586295896) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1187975) (lf 3506559) (lf 1187975) (lf 1187975)) (node (lf 12550758539) (lf 1035953265466703900) (lf 12550758539) (lf 12550758539)) (node (lf 114912791167120) (lf 9371873833230728282170) (lf 114912791167120) (lf 114912791167120)) (node (lf 1108019663920054450) (lf 720658413683654676) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5435957263) (lf 837765197128482862) (lf 5435957263) (lf 5435957263)) (node (lf 1466419) (lf 963857188119035934) (lf 1466419) (lf 1466419)) (node (lf 14564368585) (lf 9371909876321398472788) (lf 14564368585) (lf 14564368585)) (node (lf 1153060609204125884) (lf 140748629737510) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 12416393365) (lf 1144027564110495822) (lf 12416393365) (lf 12416393365)) (node (lf 8523341871) (lf 95662612332590) (lf 8523341871) (lf 8523341871)) (node (lf 134705543946405) (lf 124806382223408) (lf 134705543946405) (lf 134705543946405)) (node (lf 3260709) (lf 140750106181670) (lf 3260709) (lf 3260709))) (node (node (lf 8338730055520019054755) (lf 927837185984806940) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416071) (lf 116554675683380) (lf 5436416071) (lf 5436416071)) (node (lf 7315497005) (lf 124807723860036) (lf 7315497005) (lf 7315497005)) (lf 3342673)))) (node (node (node (node (lf 286739) (lf 3440993) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 5100716060) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302231115) (lf 1035930175722176566) (lf 5302231115) (lf 5302231115)) (node (lf 16040911023) (lf 720658413146783756) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403029131) (lf 117656670355484) (lf 10403029131) (lf 10403029131)) (node (lf 130304812884109) (lf 9371729702649489375262) (lf 130304812884109) (lf 130304812884109)) (node (lf 119311307530437) (lf 954876376337989708) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986667575) (lf 8117450179329202356244) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 125353251864628) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 1026915279751774252) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51132995575837) (lf 9372081021903331885156) (lf 51132995575837) (lf 51132995575837)) (node (lf 3326211) (lf 12617777246) (lf 3326211) (lf 3326211))) (node (node (lf 1279072873654468628) (lf 138547525812320) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1144019321196232862) (lf 7896134300734210031662) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9076870067985174806694) (lf 1022435873675477028) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522869) (lf 1153049060304551992) (lf 3522869) (lf 3522869)))) (node (node (node (lf 7158066364012550996100) (lf 3260777) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 1135009369000722460) (lf 3825541157) (lf 3825541157)) (node (lf 1695823) (lf 1144030862041055286) (lf 1695823) (lf 1695823)) (node (lf 17248886961) (lf 720657313769357326) (lf 17248886961) (lf 17248886961))) (node (node (lf 81000833945388945089052676) (lf 963857190602063902) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015240155307) (lf 963857187447685150) (lf 105015240155307) (lf 105015240155307)) (node (lf 52232775720983) (lf 126450683084876) (lf 52232775720983) (lf 52232775720983)) (node (lf 16443580633) (lf 140748227002390) (lf 16443580633) (lf 16443580633))) (node (node (lf 954846693886673028) (lf 139647037456438) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105016045559963) (lf 954857684640301100) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690051161) (lf 1022407285298987028) (lf 53332690051161) (lf 53332690051161)) (node (lf 3162383) (lf 114359947477072) (lf 3162383) (lf 3162383))) (node (node (lf 88521357615247) (lf 783713199668314140) (lf 88521357615247) (lf 88521357615247)) (node (lf 55531042086981) (lf 9371972905825460846638) (lf 55531042086981) (lf 55531042086981)) (node (lf 909421) (lf 1044959919931719728) (lf 909421) (lf 909421)) (node (lf 3408193) (lf 140753059151976) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1368199) (lf 3375485) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 116554675683356) (lf 1400875) (lf 1400875)) (node (lf 1071971074416656526) (lf 963872580610654266) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 679987) (lf 990879888481943566) (lf 679987) (lf 679987))) (node (node (lf 113811198713999) (lf 1026915281966759980) (lf 113811198713999) (lf 113811198713999)) (node (lf 8781505959783715618958) (lf 1134993975838081054) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1108003719927611542) (lf 1026933971449806926) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2072701) (lf 87971265757210) (lf 2072701) (lf 2072701))) (node (node (lf 1253401) (lf 139646433067015) (lf 1253401) (lf 1253401)) (node (lf 138551150198956) (lf 1144008871808598060) (lf 138551150198956) (lf 138551150198956)) (node (lf 1859747) (lf 1022425977131155478) (lf 1859747) (lf 1859747)) (node (lf 3293463) (lf 103365099634724) (lf 3293463) (lf 3293463))) (node (node (lf 10805821592) (lf 94563100622876) (lf 10805821592) (lf 10805821592)) (node (lf 98531217821735768226848774) (lf 116553870311476) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958091) (lf 12617277534) (lf 1958091) (lf 1958091)) (lf 3375437))) (node (node (node (lf 1187973) (lf 86870478536732) (lf 1187973) (lf 1187973)) (node (lf 26941055082509) (lf 1144052852273938460) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 9298113878533520130106) (lf 14295916691) (lf 14295916691)) (node (lf 8389566517) (lf 855771900063236116) (lf 8389566517) (lf 8389566517))) (node (node (lf 9731956877) (lf 963865986695086126) (lf 9731956877) (lf 9731956877)) (node (lf 3959840803) (lf 1026907583170740254) (lf 3959840803) (lf 3959840803)) (node (lf 14832787611) (lf 1144030862041153620) (lf 14832787611) (lf 14832787611)) (node (lf 14093884496544902398014) (lf 990888685782925360) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14564139161) (lf 1026937272199315540) (lf 14564139161) (lf 14564139161)) (node (lf 69823216705591) (lf 95663954509870) (lf 69823216705591) (lf 69823216705591)) (node (lf 9003056068993060733092) (lf 124807321747518) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227943) (lf 855787295105073200) (lf 3227943) (lf 3227943))) (node (node (lf 88253503491431971867082756) (lf 1026916379263352860) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973286981) (lf 1035945568885194804) (lf 5973286981) (lf 5973286981)) (node (lf 16980484325) (lf 1022435875957178438) (lf 16980484325) (lf 16980484325)) (lf 3490133)))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 1204357) (lf 1204357)) (node (lf 127005338427555) (lf 6442893340) (lf 127005338427555) (lf 127005338427555)) (node (lf 1695947) (lf 117653516156982) (lf 1695947) (lf 1695947)) (node (lf 17248936169) (lf 855771899526365196) (lf 17248936169) (lf 17248936169))) (node (node (lf 11476787339) (lf 125353251864604) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488486540) (lf 927828389891833886) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510599237781) (lf 1135020364117164108) (lf 121510599237781) (lf 121510599237781)) (node (lf 17114783975) (lf 7010456384819777716246) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161207443) (lf 102263507337270) (lf 14161207443) (lf 14161207443)) (node (lf 3825639465) (lf 927836086473244716) (lf 3825639465) (lf 3825639465)) (node (lf 16913244372) (lf 103363489062924) (lf 16913244372) (lf 16913244372)) (node (lf 3547567) (lf 891817190561988670) (lf 3547567) (lf 3547567))) (node (node (lf 17044242358287) (lf 1035953267547095140) (lf 17044242358287) (lf 17044242358287)) (node (lf 21475344440) (lf 9371873826633658515502) (lf 21475344440) (lf 21475344440)) (node (lf 13282128667113555558440) (lf 1022418281623388198) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3522871) (lf 972881985733853246) (lf 3522871) (lf 3522871)))) (node (node (node (lf 303109) (lf 3457387) (lf 303109) (lf 303109)) (node (lf 7046897705) (lf 6443073564) (lf 7046897705) (lf 7046897705)) (node (lf 52232104501263) (lf 1135024762163740726) (lf 52232104501263) (lf 52232104501263)) (node (lf 1153052362330144944) (lf 7010438366023221690382) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 79174300680324) (lf 86867861291015) (lf 79174300680324) (lf 79174300680324)) (node (lf 131403519221927) (lf 1134993975837900830) (lf 131403519221927) (lf 131403519221927)) (node (lf 119311441748167) (lf 1144040757645852748) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248886969) (lf 140750106050582) (lf 17248886969) (lf 17248886969))) (node (node (lf 84022336846697872777953286) (lf 1026922978548154426) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911276715) (lf 1144008871808434220) (lf 105015911276715) (lf 105015911276715)) (node (lf 12986944728738600517712) (lf 1022421578950361108) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293455) (lf 140751985180760) (lf 3293455) (lf 3293455))) (node (node (lf 105014166282383) (lf 86866519113756) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926681115943860034904068) (lf 113254932594740) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 892971) (lf 1022421581366280248) (lf 892971) (lf 892971)) (node (lf 3547567) (lf 140750239809598) (lf 3547567) (lf 3547567)))) (node (node (node (lf 204817) (lf 3473789) (lf 204817) (lf 204817)) (node (lf 11745468587) (lf 1026938369496236060) (lf 11745468587) (lf 11745468587)) (node (lf 44535523156041) (lf 1135009369000869946) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007251) (lf 846767998940528654) (lf 2007251) (lf 2007251))) (node (node (lf 6420178585566483398790) (lf 1135001672419213317) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11215841098488869093392) (lf 927828391100006430) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103971162662587912732344344) (lf 8486529207877977800782) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1711436586065690716) (lf 855787293628678170) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 3825410069) (lf 963883579015348302) (lf 3825410069) (lf 3825410069)) (node (lf 4228341815) (lf 9372080991117006307372) (lf 4228341815) (lf 4228341815)) (node (lf 107598678076773038304280644) (lf 1022407285701640218) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277083) (lf 6789194543922755797030) (lf 3277083) (lf 3277083))) (node (node (lf 1335331) (lf 94564442800156) (lf 1335331) (lf 1335331)) (node (lf 127007486173379) (lf 126450682921012) (lf 127007486173379) (lf 127007486173379)) (node (lf 1663147) (lf 17181728956) (lf 1663147) (lf 1663147)) (lf 3359055))) (node (node (node (lf 1253521) (lf 95666571690012) (lf 1253521) (lf 1253521)) (node (lf 97318390292645) (lf 7895981169550786134046) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728707) (lf 8486466146488078221370) (lf 1728707) (lf 1728707)) (node (lf 2072821) (lf 87970863104020) (lf 2072821) (lf 2072821))) (node (node (lf 10805715085) (lf 1035923580733145134) (lf 10805715085) (lf 10805715085)) (node (lf 102266595197074) (lf 9298185920734395400222) (lf 102266595197074) (lf 102266595197074)) (node (lf 14765670554) (lf 1026938369496318038) (lf 14765670554) (lf 14765670554)) (node (lf 140754603131118) (lf 855785095008075832) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 102815008776339) (lf 1144030862511161428) (lf 102815008776339) (lf 102815008776339)) (node (lf 69823216672815) (lf 7600896323561772761134) (lf 69823216672815) (lf 69823216672815)) (node (lf 108203214782563847118798918) (lf 124809066578008) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375405) (lf 1153029268558086192) (lf 3375405) (lf 3375405))) (node (node (lf 95119098552483) (lf 3624304668) (lf 95119098552483) (lf 95119098552483)) (node (lf 7047159881) (lf 126450683084852) (lf 7047159881) (lf 7047159881)) (node (lf 8523735143) (lf 1044959922079203408) (lf 8523735143) (lf 8523735143)) (lf 3424599)))) (node (node (node (node (lf 1204359) (lf 3506533) (lf 1204359) (lf 1204359)) (node (lf 1035923583082487942) (lf 139646432886812) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 42336231399437) (lf 139646433067062) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040730801) (lf 990879888347725836) (lf 16040730801) (lf 16040730801))) (node (node (lf 7453250302387237781643) (lf 139646903238684) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637904994343) (lf 1026907583170379806) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510330671253) (lf 1026937269984591948) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249001689) (lf 828750302433181718) (lf 17249001689) (lf 17249001689))) (node (node (lf 1220629) (lf 8926265398) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 1026915279751790636) (lf 1531963) (lf 1531963)) (node (lf 69825498701903) (lf 124805308334094) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227913) (lf 104464342827070) (lf 3227913) (lf 3227913))) (node (node (lf 52228882915343) (lf 1144039658738401380) (lf 52228882915343) (lf 52228882915343)) (node (lf 4765294659) (lf 9371900848231422787630) (lf 4765294659) (lf 4765294659)) (node (lf 15638257893) (lf 1022424878693253158) (lf 15638257893) (lf 15638257893)) (node (lf 3359035) (lf 140750240579646) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1351813) (lf 3359091) (lf 1351813) (lf 1351813)) (node (lf 15637749927) (lf 139646433067036) (lf 15637749927) (lf 15637749927)) (node (lf 100949364644899552838074382) (lf 139646433230902) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1153051262549885104) (lf 1153006176531857422) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 43433863667727) (lf 1144001175697211422) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015105904807) (lf 837756398552432670) (lf 105015105904807) (lf 105015105904807)) (node (lf 135804250415255) (lf 8486457150283939741774) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153056760913526968) (lf 1044917583902130198) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 118207768879251) (lf 1144016568860000314) (lf 118207768879251) (lf 118207768879251)) (node (lf 855787295844221098) (lf 954857685445673004) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1585320401323098192) (lf 140752723279892) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3227925) (lf 17181179998) (lf 3227925) (lf 3227925))) (node (node (lf 7010483411371519295630) (lf 86867861291036) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8412670170696942895236) (lf 102259682132020) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 811051) (lf 124807321976894) (lf 811051) (lf 811051)) (node (lf 3293509) (lf 8560262135479863541828) (lf 3293509) (lf 3293509)))) (node (node (node (lf 598041) (lf 3383707) (lf 598041) (lf 598041)) (node (lf 11745452195) (lf 125351037239324) (lf 11745452195) (lf 11745452195)) (node (lf 12396644407632502259728) (lf 927843784262795322) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023603) (lf 103363623239694) (lf 2023603) (lf 2023603))) (node (node (lf 7600842271574514024582) (lf 1144008872412823596) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11879702673) (lf 954849988864278558) (lf 11879702673) (lf 11879702673)) (node (lf 119311441764553) (lf 9372081009808703979598) (lf 119311441764553) (lf 119311441764553)) (node (lf 139104664395965) (lf 103365100175396) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10805780631) (lf 1035941170838618117) (lf 10805780631) (lf 10805780631)) (node (lf 4228309039) (lf 963865983540690990) (lf 4228309039) (lf 4228309039)) (node (lf 134705812644037) (lf 1022421579353014298) (lf 134705812644037) (lf 134705812644037)) (node (lf 3408159) (lf 7231952430489609371686) (lf 3408159) (lf 3408159))) (node (node (lf 12013838499) (lf 95661001654300) (lf 12013838499) (lf 12013838499)) (node (lf 8486466154191170060422) (lf 963883575726948404) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693645) (lf 1022425980218163268) (lf 7315693645) (lf 7315693645)) (lf 3490127))) (node (node (node (lf 1646745) (lf 8925921308) (lf 1646745) (lf 1646745)) (node (lf 103915460059277) (lf 783713200071098398) (lf 103915460059277) (lf 103915460059277)) (node (lf 51133264076821) (lf 1035930175722487866) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980549845) (lf 1153011674492731412) (lf 16980549845) (lf 16980549845))) (node (node (lf 14027071633) (lf 8925921332) (lf 14027071633) (lf 14027071633)) (node (lf 11363716796102272647188) (lf 9372080983420424912926) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1810525) (lf 9371981935014948159574) (lf 1810525) (lf 1810525)) (node (lf 140204243271870) (lf 101165807943736) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12550660251) (lf 1035945570965700694) (lf 12550660251) (lf 12550660251)) (node (lf 140200551866543) (lf 9371783754641110941742) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407277777063) (lf 17181728928) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522861) (lf 1153042462697816112) (lf 3522861) (lf 3522861))) (node (node (lf 8412490009117514285188) (lf 116553870114844) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638012103) (lf 1144040757645852724) (lf 15638012103) (lf 15638012103)) (node (lf 8523735087) (lf 1044959922616074328) (lf 8523735087) (lf 8523735087)) (lf 3227993))))) (node (node (node (node (node (lf 155659) (lf 3318163) (lf 155659) (lf 155659)) (node (lf 56628003282983) (lf 138546787024924) (lf 56628003282983) (lf 56628003282983)) (node (lf 15638077641) (lf 963872580610506806) (lf 15638077641) (lf 15638077641)) (node (lf 1958063) (lf 720654015100207116) (lf 1958063) (lf 1958063))) (node (node (lf 1812045835) (lf 113258623778844) (lf 1812045835) (lf 1812045835)) (node (lf 130304812916909) (lf 783713203023888414) (lf 130304812916909) (lf 130304812916909)) (node (lf 102762089264516544363790356) (lf 9298194943326812946490) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523800631) (lf 990895282047385620) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812127763) (lf 117656670355508) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 94563100688428) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332555702301) (lf 1144040757645852768) (lf 53332555702301) (lf 53332555702301)) (node (lf 3162371) (lf 114361827065936) (lf 3162371) (lf 3162371))) (node (node (lf 51129237069845) (lf 126450683084805) (lf 51129237069845) (lf 51129237069845)) (node (lf 139650796044446) (lf 1135002771931103278) (lf 139650796044446) (lf 139650796044446)) (node (lf 9076870068535266394278) (lf 1022421580024102948) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391797) (lf 140750106329144) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335443) (lf 3178857) (lf 1335443) (lf 1335443)) (node (lf 3825541159) (lf 102261024309276) (lf 3825541159) (lf 3825541159)) (node (lf 100344827939109294114947084) (lf 1144027563506122806) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17248919729) (lf 855787292689154060) (lf 17248919729) (lf 17248919729))) (node (node (lf 42333143965709) (lf 927828393717252126) (lf 42333143965709) (lf 42333143965709)) (node (lf 91277957943850287122169894) (lf 86866519310366) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1761367) (lf 1135024762163740748) (lf 1761367) (lf 1761367)) (node (lf 17248985321) (lf 990879889018814486) (lf 17248985321) (lf 17248985321))) (node (node (lf 83418980840614172431630340) (lf 126452897726518) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178124557991190806554) (lf 7896044227642150830124) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825364418591) (lf 78071970119694) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195149) (lf 108862389338182) (lf 3195149) (lf 3195149))) (node (node (lf 52231030431759) (lf 1144052852743716988) (lf 52231030431759) (lf 52231030431759)) (node (lf 14161633475) (lf 1035923578652721198) (lf 14161633475) (lf 14161633475)) (node (lf 15638241449) (lf 103365904982064) (lf 15638241449) (lf 15638241449)) (node (lf 3522875) (lf 120958896291932) (lf 3522875) (lf 3522875)))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (node (lf 15637815465) (lf 1135020364117164060) (lf 15637815465) (lf 15637815465)) (node (lf 131405666967695) (lf 1144052852273938486) (lf 131405666967695) (lf 131405666967695)) (node (lf 974931) (lf 891800696679612430) (lf 974931) (lf 974931))) (node (node (lf 96216999387275) (lf 837764097616855084) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715651750) (lf 963857187447865374) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1108004270019068054) (lf 8486466157483194499150) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1024123) (lf 891800697484918810) (lf 1024123) (lf 1024123))) (node (node (lf 963853893275631750) (lf 126450682920965) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 139100906021037) (lf 9371909854331165917228) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876195) (lf 124807187447830) (lf 1876195) (lf 1876195)) (node (lf 3211543) (lf 7305739405685070168100) (lf 3211543) (lf 3211543))) (node (node (lf 855771350710796430) (lf 783720896249823260) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 98530627489893313900199942) (lf 1135009369000722484) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941707) (lf 118759873077336) (lf 1941707) (lf 1941707)) (node (lf 3260743) (lf 140751984640088) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1253511) (lf 3539327) (lf 1253511) (lf 1253511)) (node (lf 6862972516324592599178) (lf 1144039658134208540) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5839167571) (lf 7896161328929044070458) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 720660612706942996) (lf 2007157) (lf 2007157))) (node (node (lf 3288473613) (lf 95666437718062) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 8412679154799943008286) (lf 3691421747) (lf 3691421747)) (node (lf 14564368537) (lf 1026937269984690260) (lf 14564368537) (lf 14564368537)) (node (lf 2089087) (lf 103365905481776) (lf 2089087) (lf 2089087))) (node (node (lf 14563877013) (lf 963886877416013908) (lf 14563877013) (lf 14563877013)) (node (lf 8523341855) (lf 927837185984872494) (lf 8523341855) (lf 8523341855)) (node (lf 9003074085041039229124) (lf 124806919094328) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309861) (lf 1153029267886997542) (lf 3309861) (lf 3309861))) (node (node (lf 1351717) (lf 954858784151683100) (lf 1351717) (lf 1351717)) (node (lf 5973286983) (lf 1144030862041055284) (lf 5973286983) (lf 5973286983)) (node (lf 1941733) (lf 1044959921273897028) (lf 1941733) (lf 1941733)) (lf 3375445)))) (node (node (node (node (lf 548899) (lf 3473761) (lf 548899) (lf 548899)) (node (lf 88859811120682653817520134) (lf 113254932594716) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5167996995) (lf 1135009369000722486) (lf 5167996995) (lf 5167996995)) (node (lf 17114718415) (lf 720660612170072076) (lf 17114718415) (lf 17114718415))) (node (node (lf 11476770955) (lf 117656804573212) (lf 11476770955) (lf 11476770955)) (node (lf 6936768500368374268044) (lf 86865042898974) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119311307530389) (lf 963883575726948428) (lf 119311307530389) (lf 119311307530389)) (node (lf 2089207) (lf 1153029266679037972) (lf 2089207) (lf 2089207))) (node (node (lf 14161191059) (lf 126452763508788) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 1144008871808237612) (lf 1515577) (lf 1515577)) (node (lf 68725718556701) (lf 9372081023002843512934) (lf 68725718556701) (lf 68725718556701)) (node (lf 3416479) (lf 127555966599272) (lf 3416479) (lf 3416479))) (node (node (lf 1279072873654468620) (lf 139646903238752) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 4228325425) (lf 927837187193028654) (lf 4228325425) (lf 4228325425)) (node (lf 1908841) (lf 1022438072698765348) (lf 1908841) (lf 1908841)) (node (lf 3408183) (lf 882809993186279486) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1089541) (lf 3309929) (lf 1089541) (lf 1089541)) (node (lf 7046766629) (lf 1144016568389681180) (lf 7046766629) (lf 7046766629)) (node (lf 52232238784583) (lf 117654187327542) (lf 52232238784583) (lf 52232238784583)) (node (lf 15638077617) (lf 6493920524759159963662) (lf 15638077617) (lf 15638077617))) (node (node (lf 81000834017446539126980612) (lf 963857190736281630) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318524510351) (lf 86867861487646) (lf 97318524510351) (lf 97318524510351)) (node (lf 48934106488855) (lf 138546787385420) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443580601) (lf 738672808569372694) (lf 16443580601) (lf 16443580601))) (node (node (lf 116558232961156) (lf 102263507484730) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399648939) (lf 963864884029259820) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332690051153) (lf 1022408384810631188) (lf 53332690051153) (lf 53332690051153)) (node (lf 3211535) (lf 140751448309840) (lf 3211535) (lf 3211535))) (node (node (lf 105014166282395) (lf 86864908501020) (lf 105014166282395) (lf 105014166282395)) (node (lf 97926090784102505085681668) (lf 9371981913024715604014) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 893027) (lf 140752723509296) (lf 893027) (lf 893027)) (node (lf 3440961) (lf 1153029269497610302) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1630343) (lf 3391869) (lf 1630343) (lf 1630343)) (node (lf 3154485291) (lf 1035944469373550620) (lf 3154485291) (lf 3154485291)) (node (lf 1071971074416623758) (lf 102261024456762) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 111830139851395718072385586) (lf 87970460450830) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 96217938911371) (lf 1035922479140667397) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959233624260750) (lf 1144001175227039774) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1777753) (lf 1035941170838765646) (lf 1777753) (lf 1777753)) (node (lf 14020088513050675347548) (lf 1044923084815794202) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1677910037) (lf 139647037456460) (lf 1677910037) (lf 1677910037)) (node (lf 138551150198956) (lf 9298185928430976794668) (lf 138551150198956) (lf 138551150198956)) (node (lf 1876069) (lf 1022435872735952918) (lf 1876069) (lf 1876069)) (node (lf 3326231) (lf 140750106165284) (lf 3326231) (lf 3326231))) (node (node (lf 10805821584) (lf 927836086473162780) (lf 10805821584) (lf 10805821584)) (node (lf 98531217821735768159698950) (lf 117653516156980) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958059) (lf 127555966140515) (lf 1958059) (lf 1958059)) (lf 3440973))) (node (node (node (lf 1253509) (lf 94566925828124) (lf 1253509) (lf 1253509)) (node (lf 11068532859376786292772) (lf 6420241643651337650206) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1761491) (lf 9371900854828492554298) (lf 1761491) (lf 1761491)) (node (lf 7852564565) (lf 882793497827508244) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805715087) (lf 963865986829303854) (lf 10805715087) (lf 10805715087)) (node (lf 3959840787) (lf 1035914782559698974) (lf 3959840787) (lf 3959840787)) (node (lf 14832722075) (lf 9371972926716181774420) (lf 14832722075) (lf 14832722075)) (node (lf 14093884496544365527102) (lf 96767761432624) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1269787) (lf 1035944469373550597) (lf 1269787) (lf 1269787)) (node (lf 34638576082975) (lf 1135002771930923054) (lf 34638576082975) (lf 34638576082975)) (node (lf 9003074083391570215076) (lf 124807724400708) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260711) (lf 103365904941104) (lf 3260711) (lf 3260711))) (node (node (lf 88255274378863047984037892) (lf 1035923578652311580) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047028805) (lf 1135024762163740724) (lf 7047028805) (lf 7047028805)) (node (lf 15906676909) (lf 124807858077766) (lf 15906676909) (lf 15906676909)) (lf 3539285)))) (node (node (node (node (lf 1335429) (lf 3375461) (lf 1335429) (lf 1335429)) (node (lf 783718705347707014) (lf 125351036895260) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13893197963) (lf 6443073590) (lf 13893197963) (lf 13893197963)) (node (lf 16040927409) (lf 882793497290637324) (lf 16040927409) (lf 16040927409))) (node (node (lf 13624270987) (lf 126450682527749) (lf 13624270987) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 954849988058710046) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134704738771141) (lf 1144027563506122828) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114783959) (lf 1153006177068728342) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013756563) (lf 8926101558) (lf 12013756563) (lf 12013756563)) (node (lf 3825639449) (lf 954857684640120876) (lf 3825639449) (lf 3825639449)) (node (lf 53332690001999) (lf 1022424876948422668) (lf 53332690001999) (lf 53332690001999)) (node (lf 3383707) (lf 936853186835775550) (lf 3383707) (lf 3383707))) (node (node (lf 34636696870935) (lf 1135032459349426276) (lf 34636696870935) (lf 34636696870935)) (node (lf 21475344432) (lf 7896161322331974303790) (lf 21475344432) (lf 21475344432)) (node (lf 1621353597059530792) (lf 103365233893414) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3178809) (lf 990896384243367998) (lf 3178809) (lf 3178809)))) (node (node (node (lf 565253) (lf 3506539) (lf 565253) (lf 565253)) (node (lf 11342766245) (lf 125351037075484) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644900102929465414) (lf 1144031961552699446) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1071986469257216176) (lf 1153003977508569102) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 94567463469188) (lf 1035914784640122910) (lf 94567463469188) (lf 94567463469188)) (node (lf 105015240155279) (lf 1144001175226859550) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311441748119) (lf 1144052852273938508) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248755897) (lf 855766398881218582) (lf 17248755897) (lf 17248755897))) (node (node (lf 84023517438318590189256710) (lf 1035930177802911802) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911276699) (lf 7896134299634698403884) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401457348696) (lf 1022424877485293588) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326223) (lf 120957017243740) (lf 3326223) (lf 3326223))) (node (node (lf 87421577519247) (lf 927828389891653660) (lf 87421577519247) (lf 87421577519247)) (node (lf 125908377182403) (lf 6442893364) (lf 125908377182403) (lf 125908377182403)) (node (lf 909411) (lf 1022424879901212728) (lf 909411) (lf 909411)) (node (lf 3178821) (lf 1153049060707205182) (lf 3178821) (lf 3178821)))) (node (node (node (lf 335889) (lf 3506557) (lf 335889) (lf 335889)) (node (lf 11611234467) (lf 1035945568885194780) (lf 11611234467) (lf 11611234467)) (node (lf 53331750412365) (lf 1144016568389828666) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007219) (lf 846773496498749454) (lf 2007219) (lf 2007219))) (node (node (lf 7600770206283894702214) (lf 1135001673023848492) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318524526737) (lf 9298086841542593069086) (lf 97318524526737) (lf 97318524526737)) (node (lf 12691760790363645214744) (lf 9371972923417646891086) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 14020088513050675347548) (lf 140750106083354) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5972893717) (lf 113258623926350) (lf 5972893717) (lf 5972893717)) (node (lf 4228341807) (lf 95661135921198) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304280612) (lf 1022408385213284378) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473693) (lf 846773498109362214) (lf 3473693) (lf 3473693))) (node (node (lf 2617548835) (lf 1026915279751708700) (lf 2617548835) (lf 2617548835)) (node (lf 127008023109831) (lf 138546787221556) (lf 127008023109831) (lf 127008023109831)) (node (lf 1071986468854513834) (lf 1022424880303865918) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3408207))) (node (node (node (lf 1384593) (lf 8925904924) (lf 1384593) (lf 1384593)) (node (lf 103915728511147) (lf 774706003769131038) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728659) (lf 9298122885732774887482) (lf 1728659) (lf 1728659)) (node (lf 2007269) (lf 140748226986004) (lf 2007269) (lf 2007269))) (node (node (lf 11879456909) (lf 1135002772535476270) (lf 11879456909) (lf 11879456909)) (node (lf 31339638464533) (lf 9371972897029367824414) (lf 31339638464533) (lf 31339638464533)) (node (lf 14765605018) (lf 1035945568885276758) (lf 14765605018) (lf 14765605018)) (node (lf 1153061708850118846) (lf 936849888300892216) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10671579283) (lf 1144030862645379156) (lf 10671579283) (lf 10671579283)) (node (lf 69823216672799) (lf 7896044228741662457902) (lf 69823216672799) (lf 69823216672799)) (node (lf 108203214782563847118798886) (lf 124809335013468) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391789) (lf 1153030368069730352) (lf 3391789) (lf 3391789))) (node (node (lf 125905692565667) (lf 102258474123292) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490512069) (lf 138546787385396) (lf 13490512069) (lf 13490512069)) (node (lf 7449927759) (lf 140752723771472) (lf 7449927759) (lf 7449927759)) (lf 3473751)))) (node (node (node (node (lf 1335431) (lf 3408231) (lf 1335431) (lf 1335431)) (node (lf 1035923583015338118) (lf 102259682131996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388872717) (lf 963883575726948406) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248919785) (lf 87970326233100) (lf 17248919785) (lf 17248919785))) (node (node (lf 1155085) (lf 139647037456412) (lf 1155085) (lf 1155085)) (node (lf 26941189316623) (lf 1035914782559338526) (lf 26941189316623) (lf 26941189316623)) (node (lf 9003002018649834406084) (lf 1035944469373550668) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17249001657) (lf 103364831658006) (lf 17249001657) (lf 17249001657))) (node (node (lf 46731190542357) (lf 9060483126) (lf 46731190542357) (lf 46731190542357)) (node (lf 11585104751532957909034) (lf 1035922479140749356) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332689936415) (lf 1022418280012775438) (lf 53332689936415) (lf 53332689936415)) (node (lf 3260681) (lf 1044939577892864062) (lf 3260681) (lf 3260681))) (node (node (lf 52231030431771) (lf 1135033558256893957) (lf 52231030431771) (lf 52231030431771)) (node (lf 13356277955) (lf 963865984212058158) (lf 13356277955) (lf 13356277955)) (node (lf 1908967) (lf 1022435873809694758) (lf 1908967) (lf 1908967)) (node (lf 3391803) (lf 140750643232836) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1613957) (lf 3391859) (lf 1613957) (lf 1613957)) (node (lf 11879653541) (lf 954876376337989660) (lf 11879653541) (lf 11879653541)) (node (lf 114912858300615) (lf 1035953265466703926) (lf 114912858300615) (lf 114912858300615)) (node (lf 974965) (lf 747685508603494414) (lf 974965) (lf 974965))) (node (node (lf 81604190059559036492267526) (lf 1144001175831429150) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015105904783) (lf 8486340030305348829214) (lf 105015105904783) (lf 105015105904783)) (node (lf 118211661586583) (lf 9298113889528636407886) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153056760913395896) (lf 747685509408800794) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 118208171548823) (lf 1144016568994218042) (lf 118208171548823) (lf 118208171548823)) (node (lf 855787295844221082) (lf 8412670155297269645356) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 827491) (lf 1022401787874983958) (lf 827491) (lf 827491)) (node (lf 3277077) (lf 6789149506826970382372) (lf 3277077) (lf 3277077))) (node (node (lf 720663361889681550) (lf 1026907583170199580) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1026937276495052932) (lf 927843783054671924) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 614443) (lf 107764756799556) (lf 614443) (lf 614443)) (node (lf 3342661) (lf 140750642462788) (lf 3342661) (lf 3342661)))) (node (node (node (lf 598057) (lf 3408255) (lf 598057) (lf 598057)) (node (lf 12550791339) (lf 126450683084828) (lf 12550791339) (lf 12550791339)) (node (lf 12396644407632368042000) (lf 8412643141396086767674) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1859795) (lf 140750105985038) (lf 1859795) (lf 1859795))) (node (node (lf 1187857) (lf 95666437521454) (lf 1187857) (lf 1187857)) (node (lf 11879686313) (lf 8412670147600688250910) (lf 11879686313) (lf 11879686313)) (node (lf 14564384981) (lf 963886874932985940) (lf 14564384981) (lf 14564384981)) (node (lf 139104127525053) (lf 855774099891798052) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12416393367) (lf 1035941172919189582) (lf 12416393367) (lf 12416393367)) (node (lf 4228309023) (lf 95663954493486) (lf 4228309023) (lf 4228309023)) (node (lf 134705812644005) (lf 1022424877887946778) (lf 134705812644005) (lf 134705812644005)) (node (lf 3178789) (lf 8560118003799113007142) (lf 3178789) (lf 3178789))) (node (node (lf 11476983971) (lf 95661135872028) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489772093574) (lf 113256140750900) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7315693613) (lf 1022431477776384068) (lf 7315693613) (lf 7315693613)) (lf 3178833))) (node (node (node (lf 1646761) (lf 9060139036) (lf 1646761) (lf 1646761)) (node (lf 103915728511141) (lf 783713200205316126) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933972254741) (lf 1135009369001033786) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443547861) (lf 6494001592850987663380) (lf 16443547861) (lf 16443547861))) (node (node (lf 14027202705) (lf 102263507337268) (lf 14027202705) (lf 14027202705)) (node (lf 31339772796967) (lf 783720896786710572) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555767885) (lf 9372081014206750490710) (lf 53332555767885) (lf 53332555767885)) (node (lf 17249067261) (lf 140749837697080) (lf 17249067261) (lf 17249067261))) (node (node (lf 12550627475) (lf 1135024762768031830) (lf 12550627475) (lf 12550627475)) (node (lf 140200551866527) (lf 927837185985052718) (lf 140200551866527) (lf 140200551866527)) (node (lf 135805324288199) (lf 1022408385884373028) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408175) (lf 140749300285488) (lf 3408175) (lf 3408175))) (node (node (lf 1026913085091496068) (lf 117653515960348) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14027399365) (lf 1144052852273938484) (lf 14027399365) (lf 14027399365)) (node (lf 7449731119) (lf 140752723837016) (lf 7449731119) (lf 7449731119)) (lf 3277145))))) (node (node (node (node (node (lf 286731) (lf 3375457) (lf 286731) (lf 286731)) (node (lf 56628540203047) (lf 139646432870428) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638143177) (lf 102261024309302) (lf 15638143177) (lf 15638143177)) (node (lf 17114718439) (lf 720657313635139596) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812062219) (lf 113258757996572) (lf 1812062219) (lf 1812062219)) (node (lf 103915460010125) (lf 8412499010814847860766) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762974726248130400632852) (lf 9371981919621785370682) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986798679) (lf 140750106034196) (lf 7986798679) (lf 7986798679))) (node (node (lf 10134659219) (lf 117656804573236) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 963864884029063212) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057693) (lf 1144052852273938528) (lf 68725987057693) (lf 68725987057693)) (node (lf 3195139) (lf 118759873577048) (lf 3195139) (lf 3195139))) (node (node (lf 51129237069837) (lf 126452897726560) (lf 51129237069837) (lf 51129237069837)) (node (lf 1144019321196232862) (lf 1144009971320061998) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 8781695141208057757862) (lf 1022424878559035428) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424565) (lf 1153029269094957112) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597587) (lf 3211625) (lf 1597587) (lf 1597587)) (node (lf 7046766631) (lf 1026922976333217820) (lf 7046766631) (lf 7046766631)) (node (lf 100344827939107644646129676) (lf 116554675683382) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906513073) (lf 103363489021964) (lf 15906513073) (lf 15906513073))) (node (node (lf 42334217805837) (lf 954849991347306526) (lf 42334217805837) (lf 42334217805837)) (node (lf 91277957943850287122169870) (lf 927828389891850270) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232775721043) (lf 1144031961552699468) (lf 52232775721043) (lf 52232775721043)) (node (lf 17248985305) (lf 87970997321750) (lf 17248985305) (lf 17248985305))) (node (node (lf 83418980840616371656237060) (lf 138547391594550) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105016045559987) (lf 8486340038001930223660) (lf 105016045559987) (lf 105016045559987)) (node (lf 69825364353055) (lf 1022401787740766228) (lf 69825364353055) (lf 69825364353055)) (node (lf 3244301) (lf 972891879459455056) (lf 3244301) (lf 3244301))) (node (node (lf 10551960982613777399822) (lf 1144052852877934716) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8338874188302428700867) (lf 1135002771931267118) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1908937) (lf 1022421580829409328) (lf 1908937) (lf 1908937)) (node (lf 3350935) (lf 140752253845596) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1171591) (lf 3187075) (lf 1171591) (lf 1171591)) (node (lf 15637881001) (lf 1144027563506122780) (lf 15637881001) (lf 15637881001)) (node (lf 1071971074416656582) (lf 927843783054819386) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 974899) (lf 936836692953399310) (lf 974899) (lf 974899))) (node (node (lf 96217938927759) (lf 94566926090284) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781442908838841073806) (lf 86867861667870) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9076770979996205891734) (lf 9298122896727891165262) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1040507) (lf 972865490777735194) (lf 1040507) (lf 1040507))) (node (node (lf 963857191877664902) (lf 126452763508812) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12685099180) (lf 1026915279752134700) (lf 12685099180) (lf 12685099180)) (node (lf 1892579) (lf 1022421579084578838) (lf 1892579) (lf 1892579)) (node (lf 3227927) (lf 1153022670682914852) (lf 3227927) (lf 3227927))) (node (node (lf 88521290481808) (lf 94561490010140) (lf 88521290481808) (lf 88521290481808)) (node (lf 98531217785703672605851654) (lf 1144016568389681204) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941675) (lf 124809066807384) (lf 1941675) (lf 1941675)) (lf 3293511))) (node (node (node (lf 1384583) (lf 8925904903) (lf 1384583) (lf 1384583)) (node (lf 1417261) (lf 1135033558256893980) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 954865382027067450) (lf 14430150867) (lf 14430150867)) (node (lf 8389566565) (lf 828750302298963988) (lf 8389566565) (lf 8389566565))) (node (node (lf 5435957261) (lf 927837189676056622) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 9298122870339612098590) (lf 3959857203) (lf 3959857203)) (node (lf 977398781112287384) (lf 1035944469373648980) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 14093884496544902529118) (lf 855780696961564720) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12416458905) (lf 116557158809684) (lf 12416458905) (lf 12416458905)) (node (lf 34638576148527) (lf 954858784151748654) (lf 34638576148527) (lf 34638576148527)) (node (lf 9003074085041039229092) (lf 12617777251) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162407) (lf 8560118009296671146032) (lf 3162407) (lf 3162407))) (node (node (lf 55528357437477) (lf 963865983540641820) (lf 55528357437477) (lf 55528357437477)) (node (lf 7047028807) (lf 117654187327540) (lf 7047028807) (lf 7047028807)) (node (lf 2072813) (lf 140752723673156) (lf 2072813) (lf 2072813)) (lf 3424597)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 116553870131228) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5167996939) (lf 1144016568389681206) (lf 5167996939) (lf 5167996939)) (node (lf 17114718383) (lf 792721504743063564) (lf 17114718383) (lf 17114718383))) (node (node (lf 13624254603) (lf 8926265372) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486564) (lf 837756396002246686) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510599237829) (lf 113256140750924) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023655) (lf 140747421237268) (lf 2023655) (lf 2023655))) (node (node (lf 10403111059) (lf 138547391594548) (lf 10403111059) (lf 10403111059)) (node (lf 3825655861) (lf 837764092583657516) (lf 3825655861) (lf 3825655861)) (node (lf 68725718491165) (lf 124809066274904) (lf 68725718491165) (lf 68725718491165)) (node (lf 3449251) (lf 17181409440) (lf 3449251) (lf 3449251))) (node (node (lf 1279072873654419468) (lf 139647037456480) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 175926021652528) (lf 8486430111093989425198) (lf 175926021652528) (lf 175926021652528)) (node (lf 57731273498697) (lf 1044959919126413348) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424567) (lf 891817192441036862) (lf 3424567) (lf 3424567)))) (node (node (node (lf 106501) (lf 3342697) (lf 106501) (lf 106501)) (node (lf 3825606697) (lf 116553870311452) (lf 3825606697) (lf 3825606697)) (node (lf 44535523106831) (lf 1026938369496236086) (lf 44535523106831) (lf 44535523106831)) (node (lf 17248690353) (lf 720658413281001486) (lf 17248690353) (lf 17248690353))) (node (node (lf 81000834017453136398098436) (lf 86867861291013) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 105015240155303) (lf 1026907583170396190) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232641372183) (lf 139646433230924) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443449529) (lf 1153018271696814102) (lf 16443449529) (lf 16443449529))) (node (node (lf 116558434312324) (lf 954865384510095418) (lf 116558434312324) (lf 116558434312324)) (node (lf 103916399648923) (lf 94564443062316) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690018385) (lf 103364025933844) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244303) (lf 990910676015480920) (lf 3244303) (lf 3244303))) (node (node (lf 88521357582479) (lf 86865042718748) (lf 88521357582479) (lf 88521357582479)) (node (lf 97926681079912863791333380) (lf 9372080992216517935150) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1007725) (lf 103366441852984) (lf 1007725) (lf 1007725)) (node (lf 3473729) (lf 972881979425620030) (lf 3473729) (lf 3473729)))) (node (node (node (lf 204807) (lf 3416479) (lf 204807) (lf 204807)) (node (lf 3959791659) (lf 1144030862041055260) (lf 3959791659) (lf 3959791659)) (node (lf 1071970524325265550) (lf 1026922976333365306) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023669) (lf 1044923084010487822) (lf 2023669) (lf 2023669))) (node (node (lf 113811198697611) (lf 1035922481221517356) (lf 113811198697611) (lf 113811198697611)) (node (lf 1450033) (lf 7822347315643144585246) (lf 1450033) (lf 1450033)) (node (lf 53332287348821) (lf 1135020364117311566) (lf 53332287348821) (lf 53332287348821)) (node (lf 1711436586065756268) (lf 140748227035162) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3825410071) (lf 954876379626373198) (lf 3825410071) (lf 3825410071)) (node (lf 16912982188) (lf 9371972904725949218860) (lf 16912982188) (lf 16912982188)) (node (lf 64328477483045) (lf 124804636852246) (lf 64328477483045) (lf 64328477483045)) (node (lf 3162395) (lf 1153025969217847332) (lf 3162395) (lf 3162395))) (node (node (lf 88521290481808) (lf 954857684640038940) (lf 88521290481808) (lf 88521290481808)) (node (lf 113812943986883) (lf 6443073588) (lf 113812943986883) (lf 113812943986883)) (node (lf 1859787) (lf 127558584074344) (lf 1859787) (lf 1859787)) (lf 3457357))) (node (node (node (lf 1384581) (lf 94567060045852) (lf 1384581) (lf 1384581)) (node (lf 11068532859376786292748) (lf 774706000816341022) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14430134467) (lf 963872581281824826) (lf 14430134467) (lf 14430134467)) (node (lf 7852564533) (lf 972865490375082004) (lf 7852564533) (lf 7852564533))) (node (node (lf 11879456911) (lf 1026916381478387758) (lf 11879456911) (lf 11879456911)) (node (lf 12550824099) (lf 1134993975838244894) (lf 12550824099) (lf 12550824099)) (node (lf 14161633435) (lf 9371981933915436531796) (lf 14161633435) (lf 14161633435)) (node (lf 115457101795695841518534718) (lf 140749300826160) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 32437673631771) (lf 1035944471454072916) (lf 32437673631771) (lf 32437673631771)) (node (lf 69823216705583) (lf 1144009971319881774) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892455) (lf 124807858618438) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 140750106263600) (lf 3309863) (lf 3309863))) (node (node (lf 88255274414891845003001860) (lf 1135002771930857500) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973352521) (lf 1144031961552699444) (lf 5973352521) (lf 5973352521)) (node (lf 16980484269) (lf 140752723689542) (lf 16980484269) (lf 16980484269)) (lf 3359063)))) (node (node (node (node (lf 1597573) (lf 3424613) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 126450682740764) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663171) (lf 125351037075510) (lf 1663171) (lf 1663171)) (node (lf 17248936145) (lf 936836692819181580) (lf 17248936145) (lf 17248936145))) (node (node (lf 11476885643) (lf 126452897726492) (lf 11476885643) (lf 11476885643)) (node (lf 8707709976289488437388) (lf 963857187447668766) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311307415701) (lf 963886874261880908) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781975) (lf 747685509140365334) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 116557158711350) (lf 14161240211) (lf 14161240211)) (node (lf 11511025036863824265240) (lf 963864884029079596) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 69825498701911) (lf 1044959917515800588) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178761) (lf 972881983854805054) (lf 3178761) (lf 3178761))) (node (node (lf 52228882915351) (lf 1144039658604183652) (lf 52228882915351) (lf 52228882915351)) (node (lf 21475295280) (lf 954858784957300782) (lf 21475295280) (lf 21475295280)) (node (lf 1621353596925313064) (lf 124807187578918) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3277113) (lf 104466221875262) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1155205) (lf 3285391) (lf 1155205) (lf 1155205)) (node (lf 11879653543) (lf 126450682920988) (lf 11879653543) (lf 11879653543)) (node (lf 100949364644900102929465358) (lf 125351037239350) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1153052362329948336) (lf 720660612304289806) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 94567664820356) (lf 1035914784774340638) (lf 94567664820356) (lf 94567664820356)) (node (lf 131404458762415) (lf 7600896314765679738910) (lf 131404458762415) (lf 131404458762415)) (node (lf 135804250415303) (lf 7896161339924160348238) (lf 135804250415303) (lf 135804250415303)) (node (lf 15638143161) (lf 1153025968278323222) (lf 15638143161) (lf 15638143161))) (node (node (lf 84023517546404981246148614) (lf 1035930177937129530) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015911211163) (lf 927836087681400876) (lf 105015911211163) (lf 105015911211163)) (node (lf 1585320401457348688) (lf 1022435872601735188) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178773) (lf 140752253616220) (lf 3178773) (lf 3178773))) (node (node (lf 105014032031887) (lf 954849988058529820) (lf 105014032031887) (lf 105014032031887)) (node (lf 954873085387358340) (lf 126450682740788) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 909387) (lf 140752723574840) (lf 909387) (lf 909387)) (node (lf 3195205) (lf 7969930296323065118788) (lf 3195205) (lf 3195205)))) (node (node (node (lf 598033) (lf 3539325) (lf 598033) (lf 598033)) (node (lf 12550774955) (lf 1135024762163740700) (lf 12550774955) (lf 12550774955)) (node (lf 101553310987325458780586000) (lf 7822347331036307374138) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023651) (lf 1153018271159943182) (lf 2023651) (lf 2023651))) (node (node (lf 7600842263877932630150) (lf 1135001672419213319) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11879702701) (lf 9371873817837565493278) (lf 11879702701) (lf 11879702701)) (node (lf 12691792317210438467608) (lf 9298194954321929224270) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1711436585663037532) (lf 855768597904474138) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 5973155865) (lf 113258758144078) (lf 5973155865) (lf 5973155865)) (node (lf 4228341791) (lf 837765192095268910) (lf 4228341791) (lf 4228341791)) (node (lf 107598678076771388835266596) (lf 1022418280818081818) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490077) (lf 8560081975002093977638) (lf 3490077) (lf 3490077))) (node (node (lf 11208532131) (lf 1135001672419213340) (lf 11208532131) (lf 11208532131)) (node (lf 7896134315035445444742) (lf 139646433067060) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941613) (lf 1022435875420307518) (lf 1941613) (lf 1941613)) (lf 3440975))) (node (node (node (lf 1646737) (lf 3489890311) (lf 1646737) (lf 1646737)) (node (lf 103915460059301) (lf 9297933719155262193694) (lf 103915460059301) (lf 103915460059301)) (node (lf 1744981) (lf 9371909862027747311674) (lf 1744981) (lf 1744981)) (node (lf 2007253) (lf 6789140490831622602772) (lf 2007253) (lf 2007253))) (node (node (lf 14026940557) (lf 1144009971790233646) (lf 14026940557) (lf 14026940557)) (node (lf 11363716797751741530148) (lf 9298194927933650157598) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 120960373571738) (lf 1135024762163822678) (lf 120960373571738) (lf 120960373571738)) (node (lf 140754603131070) (lf 972878685319921720) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 102815008776331) (lf 117656670437462) (lf 102815008776331) (lf 102815008776331)) (node (lf 69823216607263) (lf 837765194645454894) (lf 69823216607263) (lf 69823216607263)) (node (lf 108203214782563297027211302) (lf 15235022942) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440941) (lf 1153035865627951152) (lf 3440941) (lf 3440941))) (node (node (lf 125905692598437) (lf 5100699676) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027399367) (lf 139646433230900) (lf 14027399367) (lf 14027399367)) (node (lf 7449927727) (lf 1022438076188426328) (lf 7449927727) (lf 7449927727)) (lf 3178841)))) (node (node (node (node (lf 1204363) (lf 3424615) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 927843783054671900) (lf 1384489) (lf 1384489)) (node (lf 51132727140365) (lf 113256140750902) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906709713) (lf 140748226920460) (lf 15906709713) (lf 15906709713))) (node (node (lf 15944059559947) (lf 774706006386376734) (lf 15944059559947) (lf 15944059559947)) (node (lf 34637904994319) (lf 1134993975837884446) (lf 34637904994319) (lf 34637904994319)) (node (lf 9003002018649834406036) (lf 1135023662652096588) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577798361) (lf 855771900197453846) (lf 16577798361) (lf 16577798361))) (node (node (lf 46732801187861) (lf 125353251864630) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104751532957909018) (lf 1135001672419295276) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701855) (lf 103363623280654) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293449) (lf 140750240350270) (lf 3293449) (lf 3293449))) (node (node (lf 34636696838159) (lf 1135033558861054054) (lf 34636696838159) (lf 34636696838159)) (node (lf 13624713411) (lf 9298122879135705120814) (lf 13624713411) (lf 13624713411)) (node (lf 15638257833) (lf 1044959919260631078) (lf 15638257833) (lf 15638257833)) (node (lf 3440955) (lf 140750777450566) (lf 3440955) (lf 3440955)))) (node (node (node (lf 122887) (lf 3424627) (lf 122887) (lf 122887)) (node (lf 12416524453) (lf 963883575726948380) (lf 12416524453) (lf 12416524453)) (node (lf 114912858300559) (lf 1135032458745249846) (lf 114912858300559) (lf 114912858300559)) (node (lf 958547) (lf 792721504877281294) (lf 958547) (lf 958547))) (node (node (lf 81605370651179753903570950) (lf 783720902088310828) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015105872015) (lf 9371783745845017919518) (lf 105015105872015) (lf 105015105872015)) (node (lf 135804116066455) (lf 9371900865823608832078) (lf 135804116066455) (lf 135804116066455)) (node (lf 1108019664322756792) (lf 103364831690778) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 118208171532435) (lf 116557158711372) (lf 118208171532435) (lf 118208171532435)) (node (lf 855787295844155546) (lf 9371900847131911159852) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 843875) (lf 124805308399638) (lf 843875) (lf 843875)) (node (lf 3293461) (lf 1153012775078117412) (lf 3293461) (lf 3293461))) (node (node (lf 855771900802187414) (lf 1035914782559158300) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1026937276696404100) (lf 963872580610506804) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 109412288176133264657432618) (lf 124807724630084) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3162439) (lf 8560262142076933308496) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79791760605869320014184452) (lf 3441023) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11745452171) (lf 138546787385372) (lf 11745452171) (lf 11745452171)) (node (lf 14027448521) (lf 8486430117691059191866) (lf 14027448521) (lf 14027448521)) (node (lf 1859763) (lf 855762000834707470) (lf 1859763) (lf 1859763))) (node (node (lf 1140973581) (lf 95666437537838) (lf 1140973581) (lf 1140973581)) (node (lf 11879686289) (lf 9298113863140357341214) (lf 11879686289) (lf 11879686289)) (node (lf 14564384969) (lf 8486466160781729382484) (lf 14564384969) (lf 14564384969)) (node (lf 1153060609204256988) (lf 855775199403425830) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 14563877015) (lf 1144027563976278094) (lf 14563877015) (lf 14563877015)) (node (lf 8523341879) (lf 1144009971319865390) (lf 8523341879) (lf 8523341879)) (node (lf 128108474179749) (lf 124805576917028) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195173) (lf 855787294433984550) (lf 3195173) (lf 3195173))) (node (node (lf 12013854883) (lf 837765192095219740) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 1135020364117164084) (lf 1646665) (lf 1646665)) (node (lf 8389501005) (lf 1022435875822960708) (lf 8389501005) (lf 8389501005)) (lf 3211601))) (node (node (node (lf 7379454317793767374980) (lf 102263641554972) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318390243469) (lf 6862972508620426952734) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132995510293) (lf 1144016568389992506) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 7010555462912068419604) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 8926101556) (lf 1204243) (lf 1204243)) (node (lf 34638441930791) (lf 783720899605282860) (lf 34638441930791) (lf 34638441930791)) (node (lf 68725987057749) (lf 1035953265466703968) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249067261) (lf 104466222415934) (lf 17249067261) (lf 17249067261))) (node (node (lf 12550627467) (lf 1144031962022789206) (lf 12550627467) (lf 12550627467)) (node (lf 140200551768223) (lf 954858784151928878) (lf 140200551768223) (lf 140200551768223)) (node (lf 128108608413863) (lf 1022418281489170468) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457327) (lf 1153049059767681072) (lf 3457327) (lf 3457327))) (node (node (lf 1026915284114751620) (lf 6442876956) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270277) (lf 102259682132022) (lf 14564270277) (lf 14564270277)) (node (lf 1958119) (lf 17180680286) (lf 1958119) (lf 1958119)) (lf 3342681))))))
set_option maxRecDepth 524288 in
private def p29392 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x451e0f48d82a28b08846cf46f586a20d8c4d286010de93e2e01b803b0c6617341484e79807200ec08f834f1cf13d1e493803d227e3d1c4ca4f5b807600f479e8f5d0aa23d6a7c3c5ff0b093d1e487806d007600f4037830f06323e2c7a385511f0d450e34690d09ecb13f480a4f3f8a7a00ec01e8f3f0aea15447b251418a26401289fc5450cea16842b2513d89ba130289dc83910311c6e421871b00bd44e622d9117a22e017a89bc817108a214289ac15d00fd44ce890911f0d7944c63fb8743908e1d0a88fc167223d20f6427883d0c9944be3fc873990921ce2399c781100a1cca896c101026944ae0af8140a2470f6c2274b6d96da448c5d7512986a63112893c85f0f1f21143c751258cde20fe422883f0c991e1642787848e57211c3954c0d86b20d7c606512386ce3112392c8490e4944860b4911f81f201fa5b6c36b06de2db288ec4030d71446e07d807ea23301043a281348e3b017c38e87fca22f445c38d47fb8ff6445e42187e0a22b011c166476190861d82889c997133601fa888c0f100fd443e7ed8390a21b05ac03f510b85ae442630282c8a20f11b41d183d6a20b141c29b51038bc21b4a84dc60f21354406364836b101d0c2e345830aa0f3144483c50ff81f2073a3f9c8450fe543f640887daa1f705ac12180fd00fd43e63d987a4a1ef1e4487ac839104141f6364836b20f943ce36482e906d20c72878c3d50b0543be42c879b21db1b1c3748647063943ae814884aa1d313e432c86faa1cf1b241a9907ca1cb1b8432a833aa1c742242ea50e1839635ea86fc84f10111f4e42d87d28aef14fc2bb50dd8d0217cc37350db81de035286cc5cf0cba13da185c1310615435e1e18572a1ab14142f180a72049424e05383ab084d3f4e200807e9f973f2c1a08fd305de424a3a7c8470e9d434e38e805e9f97174c13082631f951e6640287989067181431b45bf906616fa868c6010de5433e2f484132149433632984f0a1971a5437950c98d8a1a0c37550c78686423e33082ef05e2423c27c50c588e600aa7d7c47b1f5d430e23484f08e1b1c3442647158e2a212c36750c184ba175285fc25d06f6183c37d865b068542f6068844aa1773cd436c8f3a8ddb1b1c37650b980ee01ec0e450b78bf21bb285ac1cb1e7542ce30086f8a1630e54857c84d109e1eaa856c60320b5203e34286ea8e231c4440750ab821e052284ec5e1213a1b9a854c37d0df513262f4834e8987132432c84c2a14f17ec363868506e61ba2852c6030ba9428e20a841100551b3636386cd214341fc84fc6c70d0217cc37446d78cd21b5a84ed07f0da5426e1bd86f4a13308ec11a8566a12f151c2a5821690631c5441885bea12b16fc425885b1061424e178908f8832423a848c09902fa423e20b802aa11b0d142f7828ea117207c42f50898a92152c01550878d06148437347cf90721f3a842c17302ee00aa841c6c70dd142060bd8fe2a0ff41d442c481f908a207a2bbc3c30aed41f6174831ca0f711942584fc988d23f22373c6c70dcd41e633d86dea0ef036407680ef1dcd41d642d884a8eff20e43bf5073842a182c10c50718096085430590468e3b20dc38e457b873a0f62159c04b0af60acc10b506f807608d40eb81fca0db03e40e840b1806e0a0c058506b88da13ca086c10d0216198a834c0390cee04ba833c65b0cc21302832c03902c601fa2c0c5470b021752831c1d703f541862a285490771417e78983e71e39417611b8235051d416e12b85d4a0b3012c11c807ea0af0e043078384a0ab04240b18128a0a701341fd807ea0a30424094504f86560602826c0f3038d412e01b80b08ebf21243af47bf80961efa823c235208d41260b381cea08f012c0eb82188f7f086400a807e8f3b211c3df475b8f3a213c3ad41a786da02ec0d3470f83d21c3a822c5eb0cf21b82821c40500fd41062d686d5207f212c81ec7150f3620ec18e85bb0c9916b62d685b30c9a0c7481dc83f108a1e7a81cc10702591c3e28583ab0cda029c29e8557102e1c3c3bb87cd206f3fcc2de8426a06b01cc27348358fa216fc3888834a067119426784b0a0631844227502f82ea05e4015502d88da3f9427c902b882e0f62814c85b0f350c9636382e90d0a0c947fc86e8a04f4024299502588aa102c212502384c2098c0e6c1cd09f140861e8802aa03f115429b501d85a20e527f9c5e31fe53fb629e866f0bba3fb280dc35f20330c3c1c95017837e0ad40de5015899e14ca809c5450ac940463a388430e5d403e0f282cf04d9403612783208f6321941ca87138e261ec2805c3ff0d7140267ec8806a00f1b4c2d9831ca00b11b4801c41309e1400620984f89fff19ac2f086ce9ffb11a427b4ffb8d8e3fea7fac6c71fea1c544258fe90f3a1c3442e8ffb8dd61bb431e85ab0d9d3fa618f86411fd13fe642e8ff7909e1e727fac6c70f36216418f86470dd53fce05382709fe3133427d85349fdf0b9c18e4fed83d2155a7f5c4550a653fa619085b30d9d1f7639588470fb93f9e0bd8fe588263f8e23684f89fc30ba41914fdf873a0fd433a867707753f7616885fb06c60e443748fdb8f523f6642d88589faf1c444314fd5814e38427e9c4f70cc20d027e8c0a703193f3e23684f09f9b13f42414fcb89ee073623984750055072e0e5807303993f2628884f09f8f145420583c30869) (ReplayFast.packedGroup 6 0x465643286eea16f1b1c85b431d8d920c7218fc6c9063d0c8e36483228dab1b1436a46d38d8a1b4a377c6c70ddd155629e85548aaf14f42ab470f8bc61c3a815c04d2055461e0269186a307011c8c151718bd245c2895c0492255436e02390da9f0f151c7c35107809a441a885c25322150ace11b82b2a0e308d48385073809641ca058c0f5016142662a290988af701342bd508d84ae4232855c0492155421e2fc9086a0c708d4831505580724152828c03920a108560258214842f012c10b42198096086210ec04b04390f6e02683da87b301341ec43d7809a0f5a1eec04d07b9086e025821a83f700ec0fd40b5806e02d2059c0370165078e2a581e2874f15241d3412d807204b2094c0390251035e02380d681b7011c06d458b8a8e162a81cc0392071050e0248142828b01240a24149809205220a3c049028d036602380d881a7011c06940d5808e035205bc037016d04ae01c812a828301240a0412f807204ba2b3c5450acd15ae2a2856a8b13151c2c445878a8e161a2c2c5470b09160e2a3858283f300ec0fc4201807608020fec03b03f907fe01d81fe877300f41dc43b7807a0eda1dec03d07790eee01e83ba877f00f41df4fff8d8a3ffa2b4c5450ad115b62a2856ca317011c8c5401d8076007289fc5e5227d452e2f4914aa12f012c84b5061807a41827efc03d1fbd1c16382800ea3271a34379519181a6024c8c7c0950ba946367058e6303063a427a2c66302323d128a9c5d104c609843318fd788de11c40154f458ba2173c04d90889e7b0c3c8a981e91e8a15c479e47db9fae1f6a8c5c0f1087e460a8c4c25301e203dc16390470521461e21e902aa30b194432b86b8a307025406a5181808e012c163517f8cea45f62a285670d7608fc8af517b8cea168435c51798bba07a413650f18d22180c2a3859d21e10e8e1d1804d098545de2a585d103fa0a4221bc40b08aa10da8b8c2df1f59402e805851b0a2e331a805cccf0a4233da2b2c675201615928b5c691098a194c35e51238d2219dc26e86bc8d87008c20a912287471a4426184c507460f62360c6c10c9e1b0a8b4c16903a145960af815d0d79457e35c86bb229f05ac18c51438cee11a4331401d80ce00740fe50df9c2639ac0c48f18a0eb3b2475281931c953eb630184610c6d117e30185a708be18c23d2c7a50f66453a38ac6c50e29256629f85f70d1225627a7c87b0a1a245a426d0df10992566103857492671b1483a48598ca612d435e479b8a7a20543c1855505ee163418686ba8deb199c2ec86cf8d8a1b3a374c54722bd0186030914b0c0a1bd4362803d227e21648a1879b1266232c1278359123e1a1483e87a50f66219484f86e9132617e42a3859d0d1e161487789590c62160c154843d0b011e6e37a914300c2452c42c803d227e176433391690f360d7c1ac89128f371b142ec86670d9e212c42d879b007600f48508f4f22ca16747d65169a2961b14367884b10b61e6c01e913f06a242848b285470d1e45c28b2d169119e453449a51438dea01848a5885922861b1401e913f1276265c46c89290bb2199c38a914ca2a31b142ec86670d9e213442787ab0725216637a806122ca426c488803d227e242c2ec866710b21a3c486916b11f5216637a806122ca426c488825d0d8a00f489f890b0cce1764367884b10b621648a5917722a201b4037865511f60c641af86bb213e1674486517786a2427c486854722e1426e346909aa2eb0d9485047898f121de641c8778a2cb0184036806f0632452c1a79164a2e318142ce8585055e43ba8b2c039007620867a68e8705ea3e12030c82122ca018446e516f9a5234440c18d5080c3018403790970a8e23ec6d082071219459641085470dea00f489f916f0cae151c01e913f21a245928b3c3c31bd9208637a916722e200f489f8061002a01bc10a915f104245ce1af836311bd2086030806f002a085441088ef11e63cfe2ec86672141208648685fb0d02427c43088391042242c47d82071e7d45a648f866722d145c68a18910a2cf1bd401e913f00c20054037821522be459c8b7c66b22de19ac36283630bf645a4342830f0dd23f6e7ed8392a2df23bc46f88f322db17648b5c35f214145a648f89230bb242828b3c06100de005410a915f007a44fc8a1916580da01bc18c8061002a085449488f7132e3d6e4d0835b05ca0c3c29e85f70d12081c7ad83070b1a1e4c2ba87b31045458e12890e68da31b143684fef84a23fba8b0ce750306387a8afc59d0d1e3e1a8aec2750ba9456e10182cf0549456673a8e1f03063b3a877c59d0bfe18ca83ac6cf20ea43ba7dad1591f313eb67da85511f591f6641c87d8a2b315447c64ec39c22060c75f4e15807200dc01e8e6d1c2a060c76147158e2a1e6a850c6c521421b3a8a9c1e922a5205e0f48816a2af01b403581d0a2ab0bcc331514f90ca427a7a3d0f722911bd601e913f132a1bd48a588d51e8e16348a78927121e454e2ee853d0cde0b94187855505ee206640c88390f1145461a7833aa29f1bd48a588d5007a44fc4ca81e9121d453612790e6a29700dc01d82d704a60a4240bc66f0a7a1774168824d0aaa09b440b88450eed1bd67a3859d133e23d42fb858d007a44fc4ca853d0dea249c34482070aea208441c8791121e4526172830f060d40ee81d864c8deb0d8c37a868d1349)) (q (ReplayFast.packedGroup 6 0x15bc2bf820b1dbd4ac604480eb01a943b67ec902921d94abe3d587a91fee3f6487652ad8d924aac2df87a110c243b2955c6430c924aa684192a79ff20c72952c0f7016540867eb9285098204fc81052a3847a07f2950c23f03f54a7e172929d861e0bda94dc66909fe1b427e9c03d1fa54a662af83bea52f20ac875914ca07740ec41c52958c8e0c72949c087017d4a46301844aa51f11ec091528d81de0ad4427528b8e321edc2cb528988da1312943c5e10cd21b3a942cfd709894a0e32d866109890a9e12882a69fdf0fd47f7528183aa07aa3adc6670d99069e1b68251034e1d6c190527f8dda402429b527984ae49e492a527d82ca04ba93dc257067d49e632a8340a4ef41fc3695275814e063a939d07f0da149c6267811f08ca121a937c0f3016d49b60ad8146a4d71ce43a2526981d602da933c5fb0ddd49960c98e42a4c71e1c17c52618ce2497e18782e524bb047c17c430986ba0c2292dd0af2031496633491a48aaf176c2ab52578e521cf2184c1310d160c22405c80b0a6949562f783450dc1494e087814286130c3c1728308a4a3218c42a86ed0dd616ac31e86d4a49f1824926c69707aa160a925c1e90cde1552924c375101d491e32386eea48b19a436852438b1a1552920c5b30da948fe1298292a47b094c164523b84a6175291cc1e905ed48de307837b0df5155e1d58556a46b0cbc33152339e3e0cac76750a3a1461752918c6d520fe1baa8f5c60923d5473633a91cca45f19ac8d2522d8cd61b52915c159028148a610382a4a44f422c4ac50f7a1ee0c1a912c53f0d1220fa803c5fd200d488e131833ea44319ac36850f3849e43ca90fc71f1095487638d872ea4370e742505219817617f421b521785d20c7a90ac15f028d484e3c5864c843708e410d521180ea01e40e450e382fe05f419b90e2a41f19dc24f520d82de0c7a8f3c52723cd482e228853685130a242ea520982b60502903c51f203d481630885d4a407119424152018d06133c8ffc6eb23fb402429a51fb84ae0cea8fcc669099e1b4488bc84d0a69116688b8458a3ef176433386d4a3eb024c06d51f3811a412a8f8c3c10981473634791cca3df21548f6c757031947ae1ea8446a3d319a434184cf23ba14d28f3c365216d47967e485c520f1478e33183a187420eda8f0c6930c0e1bca8efc5e10d9d477640488070e1a3f648edc6d50b561b9a8ecc1cb1e3d12c61d585db0cda119424187e90fca44ec3f78553096216341e08582a39b166c8e651d7823e062a8e6c5830b1217043059099239a08528eac4690939474e83f86cea3a3076c0fc51cf8fce21528e6c1d70acd472e1ce83d6a1af140c8c8845521ae21528e4c6cf21d60c7a8e3c5db099e19b423284fd0756120c21087cf0fd14716233849c818b097c06282c8a387077c10a45a38782111a2b2c5a30ac9470641e885ca37f024406951bd8ce6427420386bca377043c8dcc15d028146de01383d8a36b114421a51b384860c628d8c7190ede08228d7c2c90596096c10c51ad82c604a28d5c2e7063d1e6e0f4879aa353024406d51a7821a04a2820c5db208146962f086d49f9b0eac26784650cda3f328d1c7070e59468604880d4a33f043c0c0519d88263f228cdc5032333177c36951978aa6120c3f3881aa323140c8c4c5df0da9210622a8840a2ef43ac190512d81e2036288fc60d2195440e07d81c8a1af1c44299501589fe405284ec6730d7541de0878140a0830eac2a9502d8d1a3fa23ebc7d70fe612c2806c0ef01b1401e12685be8893172c2244fef873a0f6a7f4c60d0de53f86382870a8f3719bc3cd4fdd832241da7e3c6c52139216e362904090b31b14803484f808e464216ac2d523111b0e2a291768b5f006436145ad8b5e16b2424c6c51fd1211e3638fdc8acb15142b248458d0e435a421c04d20590c961b58324908317d47e3483b8cb2216241cc6c91fdd20de020912c905f090c88f482d8d924032415c6c5220520a60ae8318901f1b1c40743218d920c822a9c53d0aa5048601881208ae714fc2b941ed806607b20f7c03303dd07ae01981ea875f00d41d743ad806a0eb21d8c035076102b601780ac815300bc05440ab805e02aa057c02f015d04de0208136826b010409a4139808204e2099c041026504960188124817b00fc05e40c1807e030205fc03f017d030e01f80c28417010c105420d80860832104c0430411049e0188126876700d41d941f1806607c2107c043041d048e018812290231b247f043c7808a0f1a1e4c04507910f1602283c4879b01141e643cb808a0f2a375c6c70dd515d629f85748eeb213c3ba471f90b61c7a3f7c85b0fdd1db641b876c8ec720dc3b14729906e1ca23f5c83710551cc641b87308f8b20dc3e247c3908620a23dcc8430f711dae421876a8e8f210c3a3473b90861cea3d9c8430f851e4e3d987928f171ecc3c5477b8f661dea3acc7b30eb11f9e40887ea8fa320443e8475790221d5a2dfc8390b7d1e1e42287868f7b21143f347a78f4e1ef2402c7a7105d1ffe3d387fe8fc71e9c3f147c98f4e1f223dbc80510591e0640287808edf20143b74765900a1d92383c8490e0d1d9e42487b68e0b211c3824721908e1d9a326c8410c991c7e41d864c80bf1c8402f47198e3e017a38bc71900bd1c2e38b805e801f1c2c00747098e12003a383c707001d) (ReplayFast.packedGroup 6 0xee2981c59b0d7d4c0634692ff8dfa434297ec6fd20594bee18684cd0d794bce97989eb0cde276a979d2f313de17ac4ed867113ca41e4979870313dd4be623484f2a5ef145c28d89ed13ce43c44f152f5849e0c72979c66b13b54bc61af89dca5df105c1dc52ed9fb2420a975c68513b92dc632c86be96c72dc41b58b62a5d3141c36952e78826430a968c46d0cc51b5e27f86d6a56f044408986ab8d564b42942c18703264ada09dc025003e04ec94252e585ea07aa971c14525c3044c0888662a5bf022407580b2a5b70f14965c7c90e694b1e12d82130c160b1295fc49325714ace959870aa57711f4092c10102494ae60b0812a8ee315c410583cb0f921dc2959c7430e4204cc10481910532034a1d9c7250ece02b41d982670a9a0802226c7c90e991126224844c8f031c643c082d2a1b70d8c1aa835b181d0306060875ca0bf01f403d83189e3b04cc00582089e27059c0e84f1180ee0742391c52f1eed15f681485618f520e4a2acc46d098112ce087912a892b01e40e8448b81e645a2235c3e70e350f7633586ce83a717142e9828e824f122c24a8662815f0f7c02b805b257e436c78b80af1dce049c07e80ef01ea3c547218e1307c60fa40418f131e22074c1ce83b708ee125c2478e6b21be3c642be841f01561c9c391873b0e56048c05f80ff020206440a18e9e824f049c78883ed1e3a02bc77383e90c5a3c52093c0af1dce4afc01e81271e2a0f8c1f88f131e3a09148294127815e3b9c316905f015e3b9c1ef803d257e013403f823d1dba08dc76f81d504863bcc1ce846b21b63c5c1db83b908ee125c2a68e6b07ba049a235d0db1e2e4afc1ef848f077e139c23185a12565049e17a812687bb39ac78c92c7030a3b0213cc55907710306390820a815f02bc70984b307be35ac78e905f07e20fb478a8f1101ee0e741dc83b70cfa118c220843d04f202da057c3df015e12cc95c40af87ba4aec76e803b257e0f7c96d8025003603fc060824100fe11ac72180f11e2a0fa4788855f015e099c0fd446b87be009c2358f1307c23c4425bc55f077111ae23584771cd6027486d8f1707be35ac2b084b70afa437c0c1849125954b3608a86628ac30904012802707b6166c0fe40c1a5b603fc00f8025004e11dc1ee8e6b25763b7401d809d21b63c5c95f805b00ae0f7c6b58f1d20be0fc41f68f151e22123c86f81230e6e1cac96f8e43010615f49668fef23960ee41338609085610f42b08eff018202fc78d85d50532066c13283311d814b7e00f801b01e2110c06b807f239615ec3058211096e161296dc47707ba4aec76e809d059e436c78b83df09663c7482f83f107da3c54788848f21be4b6c11a92df1c86110c8e5857b096e3e1a96fcedf1e3a0fb4788905f07ba39ac95f805b00ae0f7c041857d053a472c21580c10e5e051439d8e9f25bb040409152dba0be3c741f68f11073a0fc478a804d1cd600ec95f83df1ad601fc0788e43077215842be8fef2396182421e85d503b21a3c0158585018a08522bed0db1e2e016c25284b91e363a7c08081a1024649ac41b455d83b607f21eed2bb1dba00ec86d8f17257e0f7c6b592db092e3c441f683e107d23c747898f150482013403f83dd0afa157409452dba5763b7486d8f17257e35ac96d8f1107da3c7434f812b0abb0904012810d0aba07f296dd2bf07be04ac01383b6a5b308d410a52bb89664aea96bc121000a02a295dc26b013a436c78b805b00ae01741ef8f1d20be0fb4788839d257611dc24b848f1cd6437c96b872701520014003812307721cf42a6876303d94b5e04e90db1e2e0fb4788848f092e437c7358477257e016c39d812301fe040474f92d589720512969c6750acd0f7623084dd07b94b4634f8662a59f042409540af813a436c78b805b00ae11dc24b848f1cd6437c78c8123083e1cf439480ae8967436c2598f16a59b027486d8f1700b6015c23b8497091e39ac86f80a924af495c09152cb8cc60454760473f8e7e0ee2964c1030306048a95fd2bf1e2e436e1f78f1507e6436c78e52c7a1be4b1604580b2a5870f64960c69709891cfe2cc83d8824f016c02e81ef024e1d9439f52bf89ca12cc95d52bd8606075410652bb87be4ae678e905f07da3c441ce83b6a56f020c05f80ab256b1c9439642798bda175413c8566a5670f7c78e905f07da0f441db8f10a1b718a478f455b892604aa259c6b11e3d114e0828171026a1d1c3a841d380b6015c1ef842b1ad60f8c22983ef07e23c4c78b8f1d009a15ec1ce83d70afa15e425284b309723a7c78d84311c86156c33181d321b63b040df8105032e4ac406d81351c26025404987450baa1c942ac80ab0776061c2478f18a1b700f402d80572352024408a819101ae00ac03980ef01d6076c7738e131dba09ac05687270e8e20dc735820f892e04aa0e9cd6b07c63c4c1f78f1707be0e741eb84b307e23c742bd857d0ab6198c25c8e9f094a15e42bf804d007a016c02e8299041e3b0404881150056074c12d92b3058a1dbc07790db048a1d2c0c8807f106e0594735455b8ab612541dd420f87c63c4c1f78f1707be0e741eb8f1b09723a7c1f88f1d0af615fc76f84a50ade016c02b805d02da04140cb81bf026a4ac43a587451c261dbc392820f01560c0c0c381831de63c64735816b091e04ba959c3df07c60fc47898f1d0af6))) (q (q (ReplayFast.packedGroup 6 0x5a49e253fd8afe08629fdc40107754fe60fc933903f94fde07980b2a7eb0e741fa83b6a7e7091c03f53b582d203b40e75393829a4ed49c953f184720c62929c1a924a54fbe04180df017d4fb62d085e50c654fae9708142a7d31c0485953e787f20f5a9f2c10f02894f8e25783c4a7134ac41bc9388a0a709048295011a0224f2a37cc8bd117601fa306c60d0df14f86084855a88d7011423553df8026006c03f53dd83b60bca9edc011003201fa834d06902554b5e39292d6a7b3100c07d8462a7af04a4834d06902194f5624783b6a7a718242c253d1811a023c2ea532b846a4caa9e7c42f017d4f360c9829d01794f2e0c99292a74300c49d053c9836e46fa107c109041d02b6041841d01594d162f49344a78f19ec37153c5806e03cc03f443f887e11142ea43ad87c20e6c1e283ad0ece1f029e1c35510714f061ac824f21d9443e342835f061e443c84142b9855a0ae42ea53bf895a04d29dec10305ea0482897c123225e134a2adc1650ab540d603b9034a77708840ea81eea773091c11f8566a76f119c26e867709414ed693581228127024c15680d6a08703f482153b387fa126c1db53b1810e02f29d7c28f052a03d405953ad8ba215142a593a3016601d407a81fd051d4eae1218828a753024484453a78cba40029d1c5d1274525662f7865112b24e9638186e0a7470a549518292a7270404099538f8aa2360a6f9d38f1bca0fa46f95145a72645146c753a1a1a61cf4091539f807600dc14a539d810a02a2951c5450a964a8a788c07b1e214e6e0e88d64a73305840e8539786fe1bea9cac16101e607429c9c22d044e35f29c8c0350066361a9c7c3f107da377296bc73925ad4e3624d83bca717006403180b2a713022406b53879ae635dc2978d70a70b1d2409a53838b7e1e84191538182b64dfe0d881c6a6fb0584097537b863e062c3ab87a2a6f304d489884d2a6ef0424096533782b24cda9bac5450a964d629b9d0290f05354e00f80b29a4f355c6a982f51a4d4dc622183d8a6df195c32e84c481930324225536d8a8e152c10c536b8a8a152c12081fca32f176c1d59196a6d3379c23e8dfca68b0b7c31b4959a68e1b642f7934512b14d9e2a28549091e0eea9a2c06b268a35ea4acc5ef268e1b644ac53558f6e1c624acc9591af53d1e14e878092b3455c9aa4391861a0e4243cc68906b625641038f4690eb21d443c807e90e721c4439807ea6cb0ff41dc534980724d229b1c163025d4d8642e8ff7063d1e961b787a510714d4e1ac9352a6bf35d46888187031235447b68d28a6ab195c328935522d21af29aec0f708c54d6e2d38630a23b195c328840522394d5e2908ad2a2cf05e49ab49878a4e33024bcc6570b92173c32e85470092011c02689870996113c4bc916712ad4d6611f81fca6af05d48444df99aca357c17a8d289a9f37b46fc84ad1a9d4d569a28f12a6a70d7c603535185ae18ca9a7c16d269b173c32e84f8a697091c18c53498212022c84453478b9e1974278534580ea03e407986c2a68701d40e85341892649f28b3c52122cd1c7638e84d2a67f17042e382c8a67b13543e287fca677077c17953398bda404a96ac15f25a94cde0838128897f104c22544bd897a12fc331533184720862996c10702b20512995c1d703f14c7607a904a9eab0a8c7aa4589846e09142c4531385de098419d531182c204a27b6c16520a13d2e7138f4b04d63db2984c69d0d52198a854ce4d1d4e067c78d49e181da46fa0e2c049008e07124e2c17b211e27aa241c48313ce42a44f889c5135614944f089ef23d7072c3818f3a93c342a44f889c513560d9424189e70d0614944f086ea9fcf408c1a049c5a15227c44f48fe723d627149788fb293d705ec8118342938b42a44f889e923d63f9c24189e70d060d4437589dd10be21743c3870d26624c2497985e7068a19cc4ed89eb138a4c4c94f51eb8906279c341887110e61c0c4f7817b2046423c1a18351265a41fc8f550238ba6408a975c0f922d142a6241860125d61a3485452eb93d2279c4d581cb0a321c0479d4483890627a24f0c9e10bbe4caa241cf5113e23f9c241884b1fb2437497589ec8907120c984d32d13dd4bae87889e30bf24baa7a8c7012621120e24189f10dfe4c42241c9e90bce3f9c34887030ce64cd436f84fb262e27b486e885f0f7a1e1c4f586b9263a137424189e493d7276c4e285a1261227ac0f48f508907276c4e292f31f124cdc89f85a122f60ea498984cd0906192c17b533793b627144f581e91ea2080611f8200a62f1ba48779333046e4c5a99ac67324a94cce2ff859d0c6145f633a85a122f9490e0f292428ea71cc43a95331a65a27bc2f3932f8ce61b82996d2f30c7746444f046398c76170431c532b90ba1c3497986ce908b14fc42253298a3204c4753532780e605028e9d1d321054bae97586e6a64b102c21a5323a10205ec2e983429fcf145c4f3851b0a3e278c7f389aaa64343e44329082a63f05ec800531d93ba0c3c4ed531b8826111a98cc6ff0dc149361af9082a3d7420c84f86eb0be217e44f6851713c6279c8f58629249947ae84f86eb13da145c4f3841323d54c5e07e82e0a62b420c2dc831ca62707940f4856713d54c4630090caa61f20c43b9530da53e0b94909530b8aa610843e8c7d110354c261208200a60f10041df53058802) (ReplayFast.packedGroup 6 0x179431a900f0acd53c63688fd78f16215a25ec605071104660268fd7097a0462a77c24d05a252caa76d3d1016940fe16786348b5b1b141a982e90d1616b481f86cea9d7173c331485b85d219a442d54e987e6502aa73c257069d19262dd86490639216e232885aa6fb1a449444e85a6fa3a12a72c0a718350cfe1a7833e96e3194c5b84e1b8306386aa71c32b1e1153861d58420a9bf047c48854dda4be24a2a6dc25d06f20cfaa6cc6550cb61afaa6bc5090a1a28eaa6ad0eb23bd216e345885aa9a70c3c17c458b809601342c554d18ba60a423b6c2090eda1d22a67c1d7042d53361c68f188ecb14fc3b254cb80e6354aa64c41309e94556013802922a9531e9668180a98b104c85e54c386aa094419054c186a6485aa5fc61108261752a5ec1ad038d52263bc826ea0e3094ca44948720e20a3a3b2c687107d1c263b28708a9773ce472781a11d5115f62be9216a97300ec01b828ca96f008c0138180a96b171431a4f878d2e3e1aa59c0a70bc609baa58c07900e60b82a57c40b084d52b673581831c2552ae2f185be9c933a8c0d08e48a953390474e81a11e15529e0c48f08a92319c408f9490a94b392c75281a11e69528e1019148a943398c73981a11c55527e70e8e050342382aa4ed023293943a61a185cd0ba643a2a4ed08f0681526e34884c4a9334f440595497a53e286aa4ac0f5016d0eee1ff83baa927166c2c2c68f0b090e7e1cf83b6a9230be41c987850f55523e5d7835b1889523632d86610df6522e2e584f8a9130a4c96f82c2a90f0a4c96f923ca90b012402381c2a18b0d0c33192cd02fe4312a41ca8b06b62ad2863d023218d52061b28525219142f630890bca8ff09741bc8342a8fb022c05a547b8bd218da152c307054a1dfc3c8515b8bfe18d48ad8f869807300c1ac83531855300e636835f18053f9e0bd8fe6a8f3041c0a154778d0a3f6481490830b72439a323c6f5109640a47ec86670bb2472419086470b72420aa3ac2cf0c7151ce2ec86670aa951c627984f508ea1064015546f88e6105c278546d8cba1752a35c5e904ae0a3a9c1c2510bee1b249c1517985a209348bc54698bb614f40f4824d10621dcc7f9546784a21bd487590e6a8cb1b3c425902906b21a1487385b923a5518e302825305ae17a4162906f051d514e42585b928a5518612985e90ba942b62f4841321594ebe0108255275d38860538e20a1cb17bc12b90e48ef71dec42b545f87ba43ac41c520d85ce483297ac2e725e91dc61f38770a3f313fc8fc52018a2e48027eec0471fb941f6342907ca40719a4901540f81c6503a942c0e325094f3604393cca75b170c9d6413b80da04ea915c10724554aae1fe84628b6b16d495546c38b861b0aa2ac2e928a9511e1f2944689b30fcc26c511b8092446a9dec15327794f3e07193cea77f05449df40ad81c602b295dc15125754b9611592e4a883147c92452198a3a48629c4c241288109e6202827888830fec22040eb81d64e22107c165041d4ff611d93fca7ab0ffc9ea528184424a029d1c5c3274521162fa8844a4f30d1493c52598a1a496241bc14d106d277e24189dea8bb0584967536787fe4d9a8e5c3f52395461e1fb9186a0e3075c838457b87ea15ea831c03b20c54c8630880d1059941f61b5932120f95156127836b063944be0aa912ea47f0b5c91f50d18d1a4342a29d02906395146a29945528a233aca2cc64f25fd5156a2a8ce50bb63262a2ad45119d61bfc2eb86e128aa1804a2c945b84fa4fb2a2cc5d728a233ac37f945512b22f8c30085670b1a16646738c2710f22e5c16b82530c6e0a442ea80f7011e02caa29cce90bbe3262a28d45918ce51441ac94528b07168489f85ff27ea160aa2cd4551932177c67494578e064cd2a2acb3b0bc63262a29d44f0d0a309aa28c2e9184d513e2d585b325514436121910ca89b08f40fc544b81ee02da2b5c67d0ad551260da91a0a88f12a421683c4a31f01040a8871a812703bc06b8093231d5116301863528871714225529988024a62a20c55f03f94a3e0818155030a4a3aa1fc5e90c6913660ab84d8a87b03bc8df543b81f60742a1cc0f7258950de34884caa83303ec8b45043848a410a04bc099012e17522bcc67d283111062bc844107b150d684c8218a5b3075c96c543381e2118a9b9c2e727864dcc17c5431839a05f4015511b82b6446a868c70121a150be15c80ef109d480e28492028843102c210483b89861a4441d84c0a85b15242a3865d0cae13041fb83d8859705840e342c385961734161542b90ca1bb2a14c5490a8a0eea29cd0090a71509e07691a0a84b03cc045904aa8470dac50949eb8cc227aaa10cfaf149614245194faf8a1e143464c4e899f5e3a22192c2510649507e8058d06a83b3f64843474f82e21d3c39b539382024e4a9f1c3e9073610b49f152dd829a4b72a0dc3b727ea0e7c22354198bca159aa0bc0d501a610ac14c8770a7a70f5c9e983daa59b045c96640ab883e062404180aaa68701e49a140ab81be02aa294c52d0a51505601a83e921a5504e1fc807ea79f021c9e75285883e4a12351c6a30d5e0432a08c0ed27bd503e0cc93cea81b03dc6a9540ba1a61ff426b54098f92017aa03c68f0b0550162018462a8071a9c34d92e0852f064c0b8428d851a171c14b46a18d42198a25bc401096d500622683c8a7ff)) (q (ReplayFast.packedGroup 6 0x4344643843518e61a0c28b8fd9210e1b9c62f85fb298a2de23ead46d200110d621a8c7a8b6f163492544358faa32145e185b70d224bfc643851b23e231a421a84cd18a213f47f590d7100d10d6236869117861f5464292ff190e146c2db84c118a2302c1e0840b08aa1a1421a87db0dcd47c65e187d5190a10ac26e84670ce61a4428884c10af612723eac7d518a1435e7ec86e70d0a302a3eacb27178611b428d84550816177c2db86910faa31a436b866910a6435c3ec84cd23e210d23eac691178611b428d8455081616dc26e84c129ea0f043ea45678cfa159a5e1cb2718161a142db835f2106217438695bf190a317c80284fb1785571629b839508a20b3c31b55bf98be104c7e48c5f126a24dcadf86731fca459c23686910cc605d420986030bce1754ae1c1e105e5570612d94beab7f450462f511fa23e321a926c685249956f638686d2ab7731442878a28a9eb140c3868bc3a4422f0a818c46709ba13122dbc5b716f217ec593d0d1190d16de2f885b70b5624d449b94f5190e17e462f8c512b76104c7e794c522ce0f44a3084fb08a228a412d8b27014e175421285e70f9e3214429882a87a30344209902f07a240c2addd4f5190e17e47f28c5e855308dc0ee82a9042956e634686faab6f0d945164f1d8e8e1dac78e55b5810602f2ad9c4eb0cc556c613e932aab5f051c0a0869125c156b633986deab570ffc01e804701de4432ad4cf791d0211f47b94f219e423ccc23e8e74aad70584828555fa45e07a4aaf8850a40b0974902554b8c0a094c16b954a8527181412982d72ad60a4aaa5d54b058d569e08093a0a9ab53548a655a59fee1c3487385b30d9d030611080c0ab4719a4a8c540f810e503a9e6c0e1279904ee032813a8b3317942cc55698d0655a22abc66d0aad54de3349536a08319b4820524b8bba492a872c34521c956860ed9358a567010c9595417844e505a3eac7d50869567e2ed959aab3b3cd473981891c39554e174955322c543ce10f820aa0af43f43d146f78bc243ca379c6f320ae1bdaa82c2af2a0953ce2f594f2ab370eac210559990a61f3c210559780e6118aacac0d1206120d6205883488431154210559384a20c72ab8c6972ae156463c785baab1f0b5ca1f558d8826558aac5c58d08a250faac4c39d07714ce633e9338a6a317a43029350ab0f532480084690a2552ae2fc94aaa03f146c80f532588aa4c922ccc5ff0b31428e30190a2a6f305449bc55858ebe209aac1c3b9094555ce28d90b68e1355cc43141ed8e1207b2a43c253290d5606129860505ae0b12abfc4c50d2e15eaabec605058d03060ea80c103dd55ee0b695798a224be2abbc4510c6d55d62888be2aae71c447f5c51b1fd555c61ea84caaad317e429086eeaa3717ecab44fb185d20daca8d4e899d123ec2ab7c253058d55b62e285cb0c6547b68f687a2aad74b7c1634281a96e0f62139c27305021752ab4c5f91721161e8e58586864b17ec1925533aa66432aab3c25705c15596a2791d2aac7184491d50cda19a1b7a879d0f32ac343ac36a555f8f0e0bdaaaec24320c9556e1e883a6aab30bc40be833ca4c7498c4285557aa261b9aaaac24f20f9554e103879f0f1e0c1aa90d521169555460128180aa9f4b840a4554d8a2641aaaa5d2df052149067fb870d24820c728d7c2c3047646baaa4c15d0289551e1288830a957102ca55532382f6423c99154b38bf21b9a9b0c08b27ed0dc62fc816f06e2149c9b086eea8eb029c1d585dd22761f3c3bc9041085252cc2c6845128e94aa61b785fb04a24aa2aa2c0970301550e0b7837126c2420aaa0c0b9059920c62fe840b106154fe06881c2aa7b1734149553b8bca404aa9cc5e9052151ae7ec902926294e0e2f48292a2ef45dc368521f85ce487c1ee50718a7e4e0a075d0ad04ae430430282d720e21064a35829301d602cc16380f7208e41bc2cd943eaa6f14248c4507185ae41c27fac3591fe954d6a8090cb065654ce2e58fe289ef02d4a3e808f09ed54c6a2594950c6d54be0bd906aaa5b1a54331552baa02415c86553c1a7821dcaa88d0eb105954362fc950c8c9b54443268c7eaa530ff42235229849a0b4491455279fb6427aa92ccad0a16297aa91cfd90ee554866578d0114c21c3c5fb551f8bf65432a3cd44b097d05660ac9478aa3b0d7c1b18b6aa11b0d8c9ab42ed8bde4234315856685d70bb417587050eba07aa983d307077e0ff431845b58d8e16d2a8dd44f28c919263648ff70c914d5e2fd9082930f261c2929356930f261c57155138bf6544aa8cc50d0da120fe52f91f714b51936a888365157516ee3cf85ba8b6b16d4326883f21f216ee42f93148b6b16ec2da551786c62ddaa8ac1c3037e024406b55138bf22e32a88c35906ae2bc2939c5fb06c649cc84150c18c0a4302a87cfa31f3a11f4743550d8bc2474aa30c60528c1542e26284c308de0f62a84c3592a0f0d545d45505846e0b82a81c2e71769531e04b94c6aa031a5437b54ff9f5239740d08eb2a9cf539c1a150e986fa05ec87454fd86621752324c649107916662cc8634a9f70eac63c525f8bbe32a2909d21324bd53e60b481cea47717bc4ac923aa9ef0ffc1df4835906a108288cc707029a4462a7ac695272d53ce01e803b0ad94e5e30793969e033844782841d1e0152262f091df05a20934a448852a01f) (ReplayFast.packedGroup 6 0x34ec35986b7187630ac1c495ff2c0230d29fdcd3b0d661adc2a3854b048e08642c6838927f636841038cef2bfe33ecb00c4cf1bf957fe35986b71af6195c32e81b109894fee2a395fe9baf03ec7894d3b8a9215149fd86b30d6e151c2a582470432163432b8651063245940b195ff26de3684b008dd71a762e6ab00c6b70d6615242a293fb1a7630aa6ebc547040e33bc67d835b099e375aaffcbf71a0a2ea443c8c3a83f715142a581faa6d317242e186350d6618da69dd3691a7557f68a588d8abf703ec31b55f980de01ac17055ef8a8a2ff4af78d82abef1e741e24d8587521282699cd851b660bd469946298cae194435f86290d7957d62a3854909720f6a6becd7d0aa2366aaf9c5450a0e2992af2c4972bc957c60ad81c68ef7477c3bd9178abdf342c0f48b529a2f345c93482c6abdb0b9c17b55eb9b2236b41358d18abd307446b155e78cae197432f8651036206b47a252878a8e152494355e587fe50a2af1c5450a9609f40fdc23d03f557863b2879e9bc3195c32886ba9b1b36342a88de0abbf19742a285490ca20ffc24f83bca753043c9d454dfa9be226a888c5c70b9a18ca3bec77d1ce9387e20191108efb062470f47758eea1df273dc11f03d239eaa73d4e70679510e2e09442abbb3c6436c8efea4c7498c36a559589ba1ae2a1bc5a70b5201fa349c04d009211b4a1b46078c0e1a4c2c550bda17a566caca4f399e7215c4792531b8c064c6aa38d46f205e51c2a03c59d280d414e01d9052abb70fe496a84b9004e0f5aaecc68506be452280ec3632039575e2fd82d1221d4ebe2f681f5275d5756024804d0995574e1af909eaba311b434894eaaa3319ac92e8fd72a31573e2349000a347468c05f55cda92617b42cd92d925a5572e209851309e95726a4e908f0db653aaa46c52f1e2943a60bd948d21d1571e05980b70bd24f42adfc15108a5504e181820ca3db0134a09482d814e47b4416559f89fa567aaa0c2032a8156f61ac92f4ab7717ec499509586b2425216ac2d508c5566e1fb83da8aef1a1c2bb54eba9d613e2ab8c4650d0616d2ab2c6810ddd554e3449552a12b4bd47fc95688e2b14f42ec90950de916c642586d288531c541914423885216c421150b1a162212aaa3d537226e155aa88d13b249551963339464a54f0d64499c9332a2219049535511a10618f4499520d86ae483298ac8630f460ba43429314aa1b0b9c98a52ed86b2317a857c2ef04c20d0a80ec5fb203a42bc3d4863d25d947be8f7922e8aef17d42bb54f5882e0e9aa63c50f0bbe48b2a36c11f1cd1514e045802a8eb717643ad54278bf60d8c377464b8c96191431f93f386b24d56a27956528a61b3a97fd0eb064520d629e8834a52b0cdc81150afa3be42bc80e528787f60f622b9c5f70ae531ce2ed904109fa31ca91fc5e9247d49de3649546a38f471c82052478c6218cc07e8462a4333dcc2a88f40a407145452351ff8356509a1eac60907aa55c40da844ea3e30d648e951cf875654dc8e79202a38f44dca9b511f86be5432858cfd9214d41fe27d91f6a07f09c4072826c84df03a4073826e9f6b212c7ec8c849473140427e8a389f630d941af89ae990f0ddc1b989ae990b0d7c40744b1899e12c2640d07f0dd931ee2ec86d698e71f44acd42698b7a09a2634c0f52589317e37686eb0b724a5241ac3ab0bb613f441a4c519f6a3d222dfc6c70bf2102c2df87a110c2491c18e483588aa20d2605c7cf0ea9191e1ac864696f3144c8014b27a1621bd255ec6851f6128a6a889286926f114481f46958a3e1a522b2c6750ac909a613484268acb180434685648b2b4d542ca4435886a31ea34ac36523fd10d66288695190e447c21a8abd181628a46348937099e31cc3488b27190a19cc27e8695190e447c21a88630e22407c62f8fe50bce1c0c3018e01298d24de5148c6909fa1a54643911f086a2af429a88071fb2302a34acb27190a1bf463d869518e62c9c6428a2918d210d455e8935126e19cc3468c511fd2317c7b2840b08aa20348e387d9190248645bc860f0ac91a5634a8b2725fe321288fcb27190a447c8f886fd190d47c621a8abd0a3e31ea88fcc7b086a2af428e85190a3e317c88f8c72964f2c9c628519f8122467a605d2491815441622390fb87f20f6a593ca2918d214243658435157a2c9c62f8c7b0a26072c28e8f34964f31ec3658a2918d210d455e8513200a31cc28c91f8945331ec21a8abd18a243ec7e18c8518a231ec5148507086a2af42348603164e31cc7f290d1190e147c8f885350a6e133422884bf01220604087949a964f2c9c63d8435157a3f0c6428c510bbe28a42839277290143ee62f851d18f611547e18c85145243ec882520b812206028f8cc7b1f86321487dc5df1452141c404d5bd1011435e34886be8acb17942d093ed22f6159431890fb0d753f1629390b69f8310149f94435886a31ea3edc4132b2910d621a8c730fb63f0462f92fd190e145c2f3870308be467463484cf1f8a139c0b48f3a9ecb115428a8f649f83314422a843518e614543ed8fc109f6144463484cf0a66201c7ec9087164d3f06628843518e61f6c7e08c691f873f242e2870320f13f0622a8515085611dc26784fd1f863f0481a94048fb7321462885df190a56ec63d90d1190e10d463985170da6212c42a87db17871c4490547db98f6)))) (q (q (q (ReplayFast.packedGroup 6 0x32e9a785d10b9208748c0899906820be42a380cb0e660b141648d5b208e1b0c699473386f20d22065c5d10b9208748c082f90a8e152c06593370e660b1c10c807920a20c3c6ab47338d86356c15f89a08d8700e42a585490122042401540cb843a26641a085450a961b0c065807903fa2c02361c2f90b9217442a382c9058e411c39940cb8ba2172410e918113320d0417c8d0b01961b0a685c5470282342c01d9047211202444d04d0b9a66349c195920a8d874ac42e485d10a8a151c2a58013003e035403a821903fa1b0c1628d27069b0cac1a640cb843a26641a085c90ba2151c0658b01208e0b141a481c706563542580c99906820be469987339a4e0b4e1958348843b0bf410e8b010a8a2eac17c854b03fe342c5af421d9a560bf42a3854b043a0d0417c826716be0c3c6d98da31b260e2419582231aae34c46a08d650366347407093cd0e660b4a698c1b11ac934ae17e8999175e15145d585d90cce195c32e865f0ca22dec17491c902da53aa690c2f91bc1343e0d981ca93332664686c2f90e0636da4ccc9990e0637625a8c1cb1ad526664cc85c30ca21c0c36f499986820bf436c8999061e2d7c1bc90e093330d044ac83468a9f151c2a58397847608621a0cdbb068219442e193a486830be46d88397061e0be432f85d1068236c44cc85c90b9e170c48890e2872f153c6a283970709153e5a882f91b6217442a285c30a8e152c1818d970432411c11d905d1b06373c5868bf917fa2f1c2a794d496a30be41878db09333012402589989343355469e83031aad0e5e0d88d6885fb151c2a58299043a26841c18d99040e0be46d9839705fa564c3d087791a1e34344ac8b5114d253bc6594d0f8a8e152c14c821d13420e0c6cc8545040e3424a3383969a170c3c0f48d7e93434d342a3854b053208744d08d990656365a4d0cd0b05320be42a395ff040e26840bb83891b660c0c6b58d4702b643fa685c2990a8e342caff820713424d340bb83891ad6369c4f0829d1a41342e2a3854b053208746cc8d9706564d324cccd450606365a1cbc435040e2dea17cc2f9072e418224ec167063201d47894397872e0be469d86570ca20ffc38186b8872f0be46cf8d3b0a8e0e5c686849d00ee0fd478984d189a235ba24ed06105f10e5e17c85450a920e5c1fa83b8872f12744cc82cf0a8e151468486671a0a0c3465985032312215c38983969333151417c8d3b0b92170c2a493650c69127624e82f920c2367c69d8f1109a11b862a2854926c9165e0b3906c89a335842b88d78893b0be483080771e2635ba17cd3751a760c342e485450b8634e4620849d0236580c5fc824305ca18cc3818d0b1a0257cc33594f105f1127669886b51a62151469c8c410a8e34244cc8d9f1a7645149c886e1093a197432884a119da34046968d7d09a2343c69b848108fe11e46fb86d91a164a6c2cb8851104e48943af82e51a55134623e84d1251603747898d289afb34b469a8ddf02aa4a2c06e8f131ad934b61f683f31bbd34ae6be8d2b2776367423e8d2c9afb361c9dd8d9a9a7334e4b018d8c9a7312746cf8d7d1b5636242b885471a76170c2e482430c6634e46778c43061a2fec38182e51a1a54645344d398a8e310c69d85c30b92090c31986e1061a19743288d3924c6343427d85d90cce1ad42508bfb0236371a6d5c5c90b8634ec121863300fa151c2a486b51b1a0f6c99b936e9b3f151c2a593309b1b34c4381865d0ca234c435a84a1093a362c2898d8c9b17362c5278a6b09fe29826c5cd8b19d614346834d8b8a0e14046784d899bb615446c44d318dc234ec2e185c90c66578c31880fd0486417c2a2918502d6364488946e19a76195c32886e10d7212742e8865f0a8a170c3818d3102c64dd418c821f048608e482a828f068257bc6df8d831b1619ac2a88c41169e53546414d8b9b7e360c6cb83ed0aa24eecac285969a631b8424e865d0ca212849ba8d311b3d34ae6c5847d1a55367e2a28ced271e36fa370cd3b0b92170c35a86e1080618c2370c16b093a34ec2e485c30a8e152c2a486510d6a18c431986e1048603f410c93df27b6018401591ed134636842b88dee893b34ec70186b5093934e636c9262893b1274b024d1782ee51fa24ecd3b1b9e34ec11c8d9f048636ac11f8d8f1bca37ec70185c90ba2151ca06849d26c634e423e8b3f26d209ac68b8b9a893b1974328849d0db20d3aa06c5c90b8634ec1218635047e37ec6f2865d0ba219441489601094250348d656019a7658049b18d38ac0334ec11c8d9f048601d42e485d10a8e11f49b48b9b2b020b1cb008d78ac0b0c6469d81671af1580e0b18318abff24ac4d1820711f1498e32e86510d6a12726e3c2e524c536467018de70aa236420bbc17302ee4222698cdc71b7e11f4698536999de081c6154d3b9a761acc2a3854b048e08642e485d126d20b1416680ef2bfe41246bd55ff8b92174416686570cba197c3288d7b035653aa9b4cd3b0ba217242a3854b048e08649b4862d058e03c4aff9601836641229b4c6b30cae197432f86511af64da40b390ff035a53aa9fdcb6f06ba2a2a842c5d10cbe152c2a488f716de23e41a98b7b210a0d0a69dcd3b0d6e091c9fd8318abff1acc6bd53fb8cba15142a4865100f6058c1dc84a09a77580c9fd8b9b175234ec35986b7071257fcb008ba0ac07) (ReplayFast.packedGroup 6 0x512c6d4846b1b0e12546ae81030eba36d40a9801d02421cf43b1873916c2151c13381f125024b946cd80031406154c2a78de48aa71d746da81530062163c2a9871688d712546ae81030eba36d40a9801d02421cf439485450a964a8c0ff8da904ce07f468a82871b7d07f604280e50151007624a8d5d0eba36d45b08153023600c432b865d0cbe15142a3854b0a92194417a8d871b7e00ec95181fd26d600740ff906f050e36a403e8de504ce366c68a80e500864e74393871b08d61e546ed93711e8912563ae8db50a8a152c6b680fb175e0bd46c3849503f92ebe3ae811b175e50e46da8d0d041227ca686cd871a2a17442e18da9052209ac4e34baf9ada50e468a8baf0eba36d45b08153006215142a3854b26d607fc8378de504ce366c96b80430e2e280c2c78a009a1703ecaf84baf8eba36d407282f91b512d86119822f1bca18b46d4475d8eba35b2593c5db26151d766eb875c950301b40da814093330ad49e4475d8eba35b247cc6d906951d7678989991b52367c6cd88f91baa0a6c2e485d1058a1d74058872500d6018c07980ed1a2a348c59380830152060c6ae91671a4637742e485cf1bc6112c0d28431150123e608d88f900d6018c07980ed2bce072a47cc1671b3e366c4cc8da9044602c402188f9006252f40e38d5d036206cc6a48d23029a48749e64b5182ce52f2593c5450a96099c13592a11b0d26662cb8d6c8163377407480e301ce02c46d4475d9b3e366c3ae8d49029a2c9c02180311332037438b88f901f635b247cc8f91bb926663ae8d49029a04043a28b51032226625a8c1351602378a47cc3ef1be61adc6ef475d8b92170c47c8b510eba18d25a8cdd71ad923e66f3815d1b36010c01886b311f2379435a82271bbe055438b8b510c5e37725a8c0e701c635b468a8d23035e4132593c2270eba3792580c4a50a8e152425584af1bbe43ec6ed4999a09235b249bc043044e1c5a3aec6b31bcd082669a8b011b36151c10492a3040e361c17a8a0285f30be418686570ca24bac35f42f98c56379a104c20902ae35b49758dde84130be41048937044a4a8c0218d87272207548d8420984120c0c6a481070eba35b249bcde70c5618bc6f94209841235b247cc7950c5637923cac3df1a5a0f9c1a0d5f51bb50826951820905fe37541818d49067703e49c042099a6a054c1128d8703aa0bd410487210f2a0c5a17cc22501ba0cec6c381d50aa636a41a08d6d0e420be41048d4905fe056c9bf8dd48aa703841c68d6d1a46343c6ea43418f2a0cec6c38053044a35b41a08d2301be34542a9931d003e1d7418b82f5262234d23aec30305fe35246ea815b036205022a9c2831b7d0d066b6875d0676361c0ea80dd0ba2197c023834104ce25649728d351b7e05843618349038e06cc1a14341808e35b43ca833b1b0e014c06e82250ba2197c1a08dd505fe0c5c6df82f51a6a1b0c1a18346868319740d982b5201a46fc800433b867636a407080e51a4634546df828724d102c66df8d231a2a0224058433babc636fa17cc2250606082210ec35f16c107ee337866b1699032e0fd80cb05f2151c2a5821d0676086403a8079039e0d74550830f1ac90cee06583510b9217441a0821d27f60b3419d81fb05f2197c1ae82fd11762a841a1830f275235041828d92867717242e8804700960b3210ec0cb03f60cec10e82f906a62f1c18783491b610cee1a080cb06a2421410e85d10cbe0cec4d0914b069d0d060fd835b01950bf61ae8353157d087638181fb0196343417f838d1b422c046d641fb8aa60d0417e8b6f05ae2c840fd834f0a8a087462045538682154c315834112b22c8406583510b92174458082fd16de0b3450d926929ca34622a9c553068225640fd8b210a8a31046c781e91771154e17c86570ca2163438186ba868317242a380cb0a960d442e882fd16de0b1410c807900ea57a417c80cb0a8e17241a885d105fa2dbc162854b043201e403a838d27350bf6494892b01960d442e8865f21b60d841a181771569032e17c86570b92170c32882fd019635ec35e95fb22d1032e17e8dd301960d0462280cb0b860bf432886df0aa60914af189291256151462082f90cae1af42d393672242379c60d83ab1856124c6fc8bb88aa70bf469043418a8a032c62082cf164d0bf617e862b068215140658c410e06311417e858d0dea214c89d947303ca24ac2e885c30522154c9a4934c8aa7032c50d85d10b8615146208703188a0bf42c686f510a644eca3981e506820a4404e86670bb2154c1d488570e2621543ab865d0ca22ee41c982f50d62063c250850d18550d06065854518821c0c62282fd0b1a1bd4429913b1642492c5dc42fd81961c0c61d8c4505fa15140658c41188a199c2ec865705f2194435f84cd0daa215442b87110e26286c2e485c30a0e14ec49b839485fb141c50d421da28e2ee2065c21d01960d044cc82fd05f2195c2e186510d76018412285a716a223e48998d7a96a30b5c1a74b018a8e152c11b821893432c040258b50843b032c4d0854505fa266410e865705f2194431586bf059e0e543d5870d175e0c3c6d98d6502d20de487f4baf97fa1bd45fc4b518b9217441bc9115160108761678bab164e2eba065c0cb122217442e4821d23020d044d08b01269a0cac5a84b018cbe345a4d0c34113320d22399d5e50d7d)) (q (ReplayFast.packedGroup 6 0x34569cb801300225534686d237030124c6688868d272e48dc036806b039200e401b80130022060449885011c2a343468a85131ce134560c1847d1c3124c601c8931116205bc6868e149a2301b4035860f0d1a4e5c0e48039007a01c437e90cb09ce3c82687cd0f2bfa25cc44d8a81132e244438789489a1f226c4b989a50a1a244492288510f0e19c4a6e4d0d9d8e11f47324cc3878641ea4ccc345133102a604180df015256d24aac03d227d254666189510a2e2552661c51b0a4225da5d7c66d232d2de638195ac9213244428b890896030b9c33885090bbe2c025b0c3ab1fd92c06ab0831e950319e4a79499984a617bc9cf49378096011c2e985cb059921de1fa95888ff705cc178947e8fc306649d8479586ca0d5c5bd476d8cee19cc3b68a1f0ca62de23b6ca2521a228b428d85f90ce619dc33a8a2b1442289c63d884b1fb21b9c399c6851411015ea00883680ab015c02a87b70b251b861cd83c489b31db4099449f8d6235ea22ec3e721a50d060778998860b040c9d041d5848e3f4a0bbc3ef08ae1fec2694001800205dc2a2854910ed05de00081771a3615142a493050dc235e424f8d5f045a00cc6b883f1060a57946b981d51ac603a41a0918f266e34fa1a0c0e90fc211741a08d7488bb15142a4938c868357946b9853108ba107c96f8d1083ab0c14af286570ca21afc18280470a92152c01e8d7103aa039c68880890056041c69f95e51ae615149c68d750a620d0407786570cba151c121906507ea35bc26884c7095a33d20eac49f1abe0d046b081d501de0c14af28d73016235e46b883f1045a00cc023803d0a96152426c8d11011200ac07f81071a7e054495983031aca090cb0144d99ac2010caf28d731af235c41f88d5f045a00cc2a285490f2a434c3fe87331aca0ef423b849b09b214c46ba4795abca35cc0ab8d650e67090c83283f509a235442a285470a920ef424d8d75083e061c51b43059af235c41f88d2925be34440738733060a054c0aa8d652b5635ca182c49f1abe0d046b081d5008635e41168033007a15142a487170e720c146a8879525910c161a08d6101de011c2a5854901224ea40158d3f01fe4acc18289991ad51cce2e485c30c69127e49b849f26ea195c3288732926f4dd432b865126ce1afa470c24720c921de78883b88f2f17242e7844a8f2b11dc1de475d8cae194435f4729829a569a361c49b28b9127e32e85450a9219441de83b907fe127a2c7c0f30595125607994f8841301940e84177a69a082424a80010a8a15240bb95df077105de05c80010b92173c2a386e1089615ec0bb81f183e237c42178dec82ef00049b385470af6197432b84c10a9e154c3708cc10b1e1c040658001007a151c66285f30d02151466189530e06072c66381770bb2199c8f88c588b1f37d4700852f1bf9154e6a78553095212ac6a545539bd612bc6a6454f82b6494a24ac0b90002195c2e485cf0cba151c6bb86e1089635c42bd84311ade4d1c9b38d73270e13042548cc088d70124087849485f334a46ba81891a21082600081090412126c9a34209a85201ec09541fd835207220f8c431086637a2054d2b5015107ae3a9817080070c1447040018b9e197427880011a6a000c6b6812182c250ea058c0470d8500762a385492b35002e5a080a71945000e6b6800b1bba378c0008d350cae17242e7865d0a8e15240b081cb03a2064403b80ed269e348c2258d5d08620f640018ddb099635242578cc0801737746f180011a6a195c32e865f0ca214bc6ef93e129d5000e6ee8de3000234d401c85c90b9e01249d481a91a46112c2188ad2800335b40058da90eba36d400e80011a2a03cc0058da90eba36d40a985470a96072c0c881ad036206cc6ae8d491a46378c0818b01026a1d240e8873100f208649e68d9a8003000c00081831aba35b405881ad039502c63ae800b1b5236d400ec38d1ba9002e3ae82f91b69000e3ae8db5045e08ac6d492a31b0d0006001875d1b6a054c0008d490202007468a81eb024202c400541eb8eba36d42a2854b05ea361c6df828703fd00760008d490202000c6ee875d1b6a054c2e485c301ce002c09082f51b0e4a8c9b58634801704040208ddd0eba36d40a980310a8e152439b873d0e86434c1ef8df307c6376c1ed84a5026e0c0c2a78d9a8003000c6ee875d1b6a054c08d8031009200740f887970e7a11ac0008d23007e1c5c3af81fd1b0e0bd49de81211aba03fc00581eb092a34541358da904120c5a24ac54b0a9200dca2941fd80063774235801d0002348c3ae92a31b5200fc6da8153006215142a5906f03fe366c1338f468003000c6ee846b03e21cf400e80490eba36d40a980310a8a152c24a8da90002361c01d93a91aba41bc9b581ff1b7e366c6f28267050e24dc68a872503f900060f8873d092a36a40018ddd08d60074024875d1b6a054c01882f5277a04846ae800100164ea438b80370ebe345413581ea892b01243ae8db502a64a8c6c382f5277a04846ae80ff15024ea2235c75d1b6a03a46d482f985f235b20f8c003016207c21a0c2370562425a0f8c0310006377400e875d1b6a054c86980431b361d746da854520de361c17a8876803b0f7c1f783e30682377a001cd6d0eba36d417c846b1b0e12546ae81030eba36d40a9801d02421cf43948da90006345413581fc8007) (ReplayFast.packedGroup 6 0xe463bd825106de01c42f38703087a256454085fb04ea0e4430185d50b0210249564391859e1dec128836f0e06179c54085fb0b024ab420485d50c2a0e4495482e711fe102c48043918ef60dbc2fd8251255e19fc1c8909c8b0300540378011042e1dec2c082e725521a0444285db128d160647f85db121510f62ff859d21de1ba4a03933304ea160421e924690db23042f3877b00220d8c3819317119e427c42e8ff710722314436806d00d600e401b81d122c248ca3bdc0110ada23d43bd801100d601c4037806d10e623742b688f5150223bc01c803d023e1c0c74683ab11c91dee44788e88d9b0dbc46446cb8d0622d22b6c03d227e15b43bd80110d9a237445f88ef03d2004445f86cb006e00ec438834f1c411b362b686cd11961bd44258fd9214e230a366c6cd112622ec7ff884b1fb2429c48f4893849a17ec3bd86c700da01ac03780710dea1c54429913b1126029c20d8fed10e9224e37a884b1fb2429c42987790ef609342ef827103d223ea2b6c6cd118e15b42fd88930ef6177c8e986830d0a246401c803d276e245a463c6670cd622ea2b6c8930ef6177c366801111ba23a4335856d11de1bd4850884b11e63f648148547118e420c2fc88e72a1a42b447148c7802200e401e8683276e23aa449c01122e51dee36680110ef6224c47288ff118e0d8c49f856d1286176400888e50bf600dc01d945f125a095c14882cf221e2452481c5ff280d232612895ba8ef71b34008877b11d2240c2fd82d1221e245a3bdc8ff0ada0044335877b11de477c0f488510f0e4a7c46f477b8cd615b43bd89429177240c2b6890a916b145c37346cd916a19a423b801111be0d8c0378015042a00f489f86e9123e248c2ec8f4f0d9922d645a8669002201bc00a82150dd223cc01e913f22da23ba45ac03d214e21743869537227e1bd44a148b1840e5762449c5e9118d221601e913f0dd2264a3dfc2e512fd004e1d585091169004600987bf0022452c460806d00d600e401e88c710da07441d5811f1cd921ee2f38b7880231efc442889303d2004c336853d00da01bc18c801110f5224e0f48267002600e401d8e7b0e0639e2008c01300221b1c01c803b007a1a14187930d1cee11e47a14885910a243c33987030f7e004c008806d00de0c6447d835f1126243484f8861227622c42c6904111fd22c6009847700da01c435d86c10d22139a449c68f0b3a457a442c7bf0bba004c33680110dca477c4258fd911f61a141af880f23a63cfc2fc890d12021674927890912091efe01e87bf227e242a3dfc7bf116222144a1801300da01ac01c803703a2224c08f80a71c0d22165408884916300f489f88b1123d22d691791371fd9128e2f190928027004c25188bb111e22d245dc03d227e247a45ac0130f7e22144aa890b116300441af85e11ffe19ac42890a10f1e264c455d5d904061ba2442c03d227e26523dfc03d227e22ea394c0410e51128e009803d227e25aa1eac68f0b3a1ae2009c013007200f41ea8677110a128c27d91f7111e249a251c4a30f7e13ec8fb888f13111efe01e80390cee2212251c011007a00e49db88ab0f7e218c3888677007200f425147bf802200f401c93b70f7e22ae28b895108d2223c801907f12f9229e333919087ab004448b88a707aa1efa453c9170026217c42e87871fee22c446488ab114e24ba458c90303d20b94337929c9157266437a8970914f453468747bf990a0042009c01110963f644588013122e32141eac9670a36145c28f894f12ca229c209846d1fca05ec1ea892f12de0dac84f401390963f6401e8039276e246c3df868f0a8e00440368013028a2574455803d00724edc0368013028a22d449a495d802200f44258fd90076203c1808eb91d5a16742a88eba926b00f401c93b7002225440689157038522d6009801506f20bcc8a148b19a1a246c01e8039276e212c7ec8d150f7f0044036806b002e01bc03887bf07b622d44a887db115722c44bb851f115522c628b8525116122d600886850dce437445a85f912b922d600886852202492437590dd116a0d4449a825d2641345648d86e904061a3c2a380110d0a21443c7914305c60d7c183491b8cee00f401c93b710aa1c4400889191236145c251c46909463fc42504d118dd2233a686c9171a1a343e8a588c89a1b343433789029a1b240c428878703d20b9417b45698bca15a245dd14b1195226e8878926902311a4250456d807600f433e85e50ad9004600890d1007200f433b88bb08d2128c4c684fb0a22269444d89490bbe57f489f80a7132e199c36a885310961f3c814902512be5314ae7845102da05ec212893b0b7a2044494497f8a7a4492498c1e91c4122ee036806b03920044868803d00724edc4bf88bb131a004c0368143265224a2447c039007a19ec23485110945222e0cd81931d4d222672681971c5d221623484a290d33b049328e9e8023343c34693970d1a004c0088d0d10d201b40358889114e071c3468039006e004c44586fd1a2a2212445c8a70c1e01b401c80370026432c442c9650286245c098918c910339c470d8ec890d31a34307806d00e221a427390cb0dfa3452434c931111e1a3443486fd150219cc7f488930d722204442858d18e521a6447939710d201b403581c91a2a222c26785191e6124c6036868d00e2344468a84e71261))) (q (q (ReplayFast.packedGroup 6 0x151433a8662800f17b4969400584463c7439780bd000a001c26c40c38862030a490c36f24cd247e1fb84432865162e339859d21de4ccc2c5909d0d72100c0b5806c923730cc8788c22923317ccab244878fca1e0c338811f0cf24bec24348cf846a533a064c461019100e62ef850f00723fca466c5e30ef21f3c0539036912b16843184859847e0c623aac359210621747fb870d0da2190442c455786e6233a0c7c985112a063c2828944831f25142ab8755031d155e466899d005e00cc01a913b0f9e108c228845512b6179c381860320f218c44b685a10aae26420c7c895005e00c40c747d18fa23fb2478c66b253d23364a28985119a256c2ef850311e200bc01a94ae91e31f3c01648cd928a177c01a8001005e00cc20989850a06246c429884b0f9e1de481484270b7a09c446690ad28c210d448c88f09237466c4a24919a2c62482008c0111c3d245e00889a0922b0044a1b4913802247b2488c011218d243e00895c8921b0044a38490b80224a522b2c0110ac90f4600883d092130044851490580225272480c011205d23fe00893228233004408c48fd8022271247dc011218923de0088fe691eb004488d48f3802250c2477c01113d523ae008902291d300448b348e78022423a472c0112041238e008915291bf0044890482f802220ba46ec0111f9523660089090839b00440e648d580224162015c011005501fe008807e919f081c46348cb9c5209ac7a644bd8c0212f2464c01105e20bbc12b90a2918f15dc8459568918b197432c86532a9d16e62d985b919021b52461c5f90d06145437390091ec904ce0a781328fbb10c429681a108ae1f749f7406187de0182310c62125b123062ed94e084d316cc13448bf8cd6557a45dc5e92a950a4e2f482928ef714043bd48b58bb251920fec15b03f90bf61af82fc910b0dac98a487389fe28e233cc67111090bb633c82ec8dc3145c439448d81e2123220ac3e10dc101c620a807088df11bcaad489b83562782336c66d28e9224e1f39416911f1b1ca55488585ce4972176c2ed24a921e61af94768ee3089c3b8487389fe47a2438c011080e0914890486d8342053408084af00124e12030c52f00c1219e78f8f3b034a394240bc70d1fee0b9c1ee85b30639205685891888feb1a0c9f947b18fb21fd23bdc67124e11dde86e924912491c6602680490985073e0328063039d1c5602680471e5639342178f248c7f14c47954621a08e16749a8932a8bdf043c99391be8b0302249fb456d80223f02004c7310f8a02fc00483c48ad300bc0738718891b110c06a448988ce1a4489e44858a3652ca20dc48d24f90e4604885ae86fb0df4683850514d50df6281850f14c10c1634886772b290bee18d8ced03d20bec3c1902918064bd217dcced0cde4a7c615426d849e0b9c0f4866f0bba214c428884b22761de43c390291fda09b481f82712bda0bec19183ed045e060c0a9830481fb3c7c1c68efc819f2bc4556836b1575026e0a8813480e3097c067809a80df122431f848480db004407e9043221a1aea035c5e50b424b4a030c1550956068426b9131106d00f60088049226900ee0c193bc80731de4016c8530da5005e7168e7d054639fa00ac37d21d1004600b8391002a243c362801111ba00b4488803d227e1c042ce890b00c2243433385e90c4217dc47f88c1049a0b44a44871508363dca00bc391002a005c00888dd005a244438080610bd257e446082d11efd005e01680151222004446e8391007600f42c6801712161c0403085e92bf223041689218802f00ec01e8568802b0e440168011007a44fc00a89a511ea2654380866f00c217a446a917903d21ddc3c3929f124d0056016801521a225cc4a4802d00de01b40358071007a44fc88985d9002223dc065866b0026142446c86d510a6212c3e790292786263449d959f215a257a00ac03d00724edc33b913f005a0044036806b002a005c0378071042a0c6437483db0ada16044948f5b2225160603783910e021a34030915f0bd216340378011002a085401e913f0b02205c4428879123d16060378011002a085446188791a2115b60378011002a0854374803d227e0e44016803b11ee23bc46f88f30e023cf403085e9117d15561a99552887b1b7c2f78346872343441c8440f8cde48e21c8c02d0722223c4b94391805a2a044cb8477072201b40358039007a0744a6f8e6c881b081c2bb4391805a25241d5897285d7060c768421785ce4aa2016c77b06c600b416882170ada1a1449386810d0a00b413380110bce1c0c98b8922842f1ec4846402d805a15b401b88d5297217a4030939f0c5618bc10b82571271085e01b856d121e1dec128836f0bf615b417393c325521e8433f86810efe456c4cf40378bce19cc9d2402d8ef617ec2b6802d11aa17a401b825120fa249a01bc77b0bf615b401b803b1272095c148890f059e226a102c11f1ce100b643683450bce1dec0388703087a00b421a88fd040a163443c8912840b1dec38185e70bf63e2c167910f122500b603885e710da1c0c21e8a81006e00ec1c88291222216343bd836f0bf609448768815002a01bc0088217007200f42c0802d0d061a04442894712f641049db896e805b1dec1b785fb04a24ab48768815005a4d5c95488610c820b9c87a88ff10ce242c486840f081a15542ba820505d5) (ReplayFast.packedGroup 6 0x15a4cbc3e3132d0bae1758e809b6f36dc6dd8195033238d26ddce3b033e3a526dbce611d6e064c76c4db587360f841e442bb857608526d9ce451d42064c7624db1a59a060419792d09b5b06440e54daba58a02cc0478fe29b532a9c28d8ab49b4f26d4523851f148136866b28da09193197c46444a38a16128a1e8c3d11fc925ae28f896a8193180c064458b8bce162a061c0e30185088611092bc824b05340924d5381e6354a58dc14d163517be1fe83b688df06d42f74411882211ba336c50b0cd90466012811880db100c0364da39442289427f8a2a9b4327044dd84ff136d1e561b087949b3b0d5cadb4d9b86560e0a124d33b0491169633a85a50d7536661d093f50995365e7b88eaf06023da26c9ce0b0312398a6a7cd4f0705363e70281891c5500167778e5101c200126c6c0fd1ddd0a5e0438296972b2e6c28b8b949acb3594565850b15bd2d8e1b18b629a6734cc77d4d898a92151c2e785c92209361e96f8f351d96061c70e4d5b9cd2356c7844881a7ba0bcc0f0828e830b22040c28e0d031239920c2c187030a381a6c1cec91d4a065c79a4d7f9d9e3aac0cb8f3a9afb03c48df4d539aa64ae26bcc5131aeb11a427c4d7381c603a472b492787ce249a6b8ceab1e7606847284d6f857a213a5a7c43d0cf60d2221ec43d06912cf659e8b4e9adb5294a4f818929413596287850d1585358e97181bc9abb05949eb43bb89b20eea002ceef1ca2357475580051dc53586177802a9abf01d49624d5d9dfa3aac1818ee29ab7061475f421583ba0852422c8451d9d355e0c18e289aab08947b04d519c9e3b340c98ea89a9f4cec17981e1058d353615a900c9a970a0ca4a477d8efa3cda6a4cea5033e392a69ec14f1a79351e1c68ee493574c4c0b989aa9a8b124c2794d4184aa243269fc06900ca139a69ec303000930c62a38d771aca35bc69f8d6109a212bc1818c309a7705949674d3987fe0e7a69bc25503990a16142915c9a6b172416986fa8de31bc432f85c929d60cacadc46f18cc61bc4197948b2b71261612289848b831704a9e42899c22529c734427784ee0a22699ceed071a3c6a698c53d0a7e3422696c2fd15460d6455a4d2b83fe4f7426c4d298b8a5342693c15f27c9348e7958e4708663c8a688d3f90aba3442690c04300823a5a5bccb7901d2039470b4d1d9dce3bb40d18e989a3315248aa4d17832a3afa445d32b267241ba1edc44908220f6a434c869111638dc0cf8e908de31bc468ac3270cc507fe0ed81ff1a23152c3314bb78ae22eda687c04b046e01fa686cef105ea3b6a640c3e90761261602389849807012c03f4b8f86060c5a5bcce0f01ce3ba25a7ce3f01be383a5a6cecf1ca2064c7554b478ae22e3a39fc401073a1cfa135c26b03f52cf607080e51c092c6e0808136961705540a68ea288bb011422e4ad1a806050a540c6bf09ca13740a245ed8bda19d48094a39906e49ac96e49eb8d6218d24f0c47727e9158e21793cf2596105224cc56309320efa4eac9d513c208c41118f5c93c327547a982271ecd27561128233045e3d5a4e2c4ad277e11341e542b1856208dc10a49aba44600aa465cec31cd1222e4348199032a38ba002c29d00092226465888b1111232e71b8e9103423b2a436c3e3085a21b2447c8cb1edd0bae1758e2286db0e7483343698a3617e42ef824f1f8e1b4c321888f10a50d9e1b3836d06d227721b3c9ab06ce26ba4d2d4f50055211679b81851ce91596380856488730f0c422958b0871162e347858a8adb059c07d856c9343094c2a285ed0ba924ce1278932933f489c853499d88ce136c2504011808e0042472c46711ca07843314999820a0fbc4924997885e503c96583c683ef03dc1fe8161254a512c9c5807f004607dc9b2455f81ee4aaa159c1d7056610042af906325de09ca4cac16909cd264e362921e8feb0b9c33587f49323182ca49498d8b1a2eba41ec465175d1fc629f8687099e11941e1883d0fe241ea10cc1df043120661d588189313139427190512b0504c658c813116812546288895120f1261e34286810d0630c24bfc2e712fd2616077807e834f05bc28e81a692ff0b94603497d809608ec03f497b90ee54a41df41db83b607fa3e8d59f07561f424bbd3b710ee122240cc40f10323fb24b9c691206125c6068933e85f72f9459f82fb18d925be4b6950718fd25b6a8b836f06d62daa3cdc685060d17762ee879a92d7147428c8cc892cf206c56b8af10a2a2ba240dc9870a3e146c28b8ad08e3f1c7c243407d804e00a4179407980fa01e427346ef8bf21bbcab489190d0a30c23f3c81b0fce01ba2a8c55107da4a2a15ec2bd231617524b2c6830a4a1baa4afc603097d25764318711203d256e3358abc928b072c77f41fba1a22d3c58d835f1616256c5a681fb168e25143d5901892b72c6c58582e5061e43445a7835f13aa3f0ca488b3c92ab11b4a9649458e1a2512190c25106de0c824a8c5c51ff9253e173831c92930d1c01b49478a0616c2404c8090a6d2516368850713a9250e3469396927f01cc18c417385e205cc19e493ba1320852405c7bd101516c61af868505d221e4a2785b09273093c953420d801a083249ac5f30ea924be173897e925b0d648418ff9235524a607b9498924f00bc07290d2924b054426b91310135248e1af8fdb19090a5e082829689b3)) (q (ReplayFast.packedGroup 6 0x141c910435595be2b3c4db8a950a36141c1aa44cb99e22b845f28cbf1b1614741aac4cb0a69081628f8cbd193e479c22a853881fb177c2818455101101be23680c709c2137434884df040a179c339870325a2072c15b806f06aa0d1491a95af064e169427e95210d8e544c2d4836510d244b47ee86390d6e03f22d4cad3158e26ec5428a9914ea1f445754355818e08141c283550b52031c10285e70e0643bc348867325a20b8c037835509c20e1427e8abb15da36dc542435589c208142f38703018e0e1427e806f15e21e541aa406f8d22031c10285e70ce61c0c968846d09c201bc36a9235064e13f441a836513c920d68ec835f06c629f23e8c40b28d11b5603780c7040a0e14285c50b0b530d941aa450b89c2179c38180c7070a13f41aa835906c629fa27ed0ef0c0a18cc31b85a9002246ba037c691018e08142f3867310f60adc0e592d10e0611b427084dd09be01bc1a292352b5e0c9c2d284fd10d2011c48744fd959a2b5c5508a790fa22bd215bc6031fca025c6d8406f818e08141c284df09c2179c381887b09f60adc266835506ae1e54631860527da01ba1aac0c703961c0c78f42b7839622f415b86050c66378427e42b7957e2a2c1aa82b689fb2b5c566924727da16346398af4856f0e1c78f4205818e137415b914109fa08142858365106a2144425878f1fb2479c84f8bdd199a1ba410195d9183d142e27e84dd018e0adc10286690a160d7c556450b818e2b1c2ef84dd22822b4c2fc91d30d0a2ab2102ccad17ea144c0e5927d14be142c10244fd89ba450415b8d0719a232bc33494d70bbe1b5442987cf09fa374a41ad5372b4628ca27eccaf1a7227ac89f84511182340215bc4dd099a129415b914109fa147c41a8873100e3f64a2091e721ba246c66b4873899a21cc29a44fd89ba450415b80c70d22133427e84ff253621543888535253621543ab84ff2282146c549954d136a05b48eb44fd95962b5427e851b1fd6203440387cf1fb2567c86e8af30b062bda41ac3650a3e20d215bc46d018e13743488d8b0a26072c7758f370d4e1ad415b94cd1df12df655089c324c22ad24f5c5c50b9627aa426c3a9227d20d627f87e78a6a1c4492840c78d22031c236817b21021a4c4738dd68f9b19ac5f14709a13e2e922aec68506be177c8e944cb909a4882240c603296a111a23cc1c3065606f2063c4e109ba1a4426f84cd0692179c339927d0e0643bc96886931b7e366417180c708f2120465d8c57068e1a049548cb3171216a4a30855d19051206348867325a20b8c6cc85e70e0643bc43d84fb0902319ca288ce71932102c1a38cb30b5215746418fe328c205b48388b968903146c3f3870888f313843498dbf10f613ec34884df099a11e42408a411bca323c66583471966132c5ee448188f21374a7b82e309c21a4c6df85e70e0643bc43d84fb0d22137c266848106b21f341a38cb30b1a16a42ae8c831fc605b418f87a121f244ec4329041213e334a3e6c35919221a0484f92a910c62df438886052aee14ea240ca1f188e31741d58e8d023e2ef223cc4dd29ee0b8c27086931b7e179c38190ef10f613ec34884df099a11e424083590f9a0d1c659858d0b5215746418fe302da0c7c3d090f922762194820909f19fd1f3626684df0d221a4c2708dbf09ba53dc381887b09f6179c87782e308f212042fc8cab0d020d1c6598bcf0b5215746418fe302da24b2240c87b09f628946268de318f20d1c65984cb178111e628d8dff1d1e3ef423c84810f9a10d43f3c35923fa42da3e6c6c70d02470486e40c78d220d2433992d105c6137c26e8d9909c21a4c6df85e70e0643bc0638c6d19de328465f8ced0816176c1a38cb30b5215746418fe328c205b48388b9a818f137c26e83490d2219cc9688d9909c21a4c6df887b09f613343e680c714c232bc68083ab068e32cc2658bf68f9b21ec27d8a47192a33541d5834719662f84265c58d023e1f9c82040c789be13741a486910ce64b446cc85e70e0643bc27086931b7e21ec27d927d099a01bc3e685f5068e32cc2c6891509960d441aa80c7170e31cc5d540c78c0a031c91e44cb85c613ec2658bf9106932ce38185e7213a18e488895a126ba0a425fcc2e309f616342d48c730aba2fe408f937b02da3f8c641c5cb083234a49528636906b1b245328c73106a1634128935113e1132e23690ef0d22137c51d8bd7023e4dec0b68fe31086172cab684cb183618dc35b85a911ea0c3c73347cd9a6232cc684959f0bb631cc3e5858d24ee491c3028bac80df28b462a8c832b3e0eac3e687bd00de047c5e347098a3610d4624870921b9379e2ef86cc93d727ac31b432598fa2e9c1928c389bcb323c1d58cca9bc753ec6264de18d623eb448a4ddf9fb242da6eec3552b2536fe38185e70c06104c06489150c653666348806b227e36fc6cc4dd7a5a21aac353956c9b6f1a049544a4d861e248a4f2c4e10d224b44ad783271b6e4ed478f47a593f6288452687a513c924867fc89208b4b19d42f28dd7277216926edc0212aa12ebe5d78bf884db214c13695108b7f17e42f1824f25ea16fc87c864323293766566801315e9375e0358675227e47448f14dd589ba173c6e9c5131f9d373e0bd834a9a2b05ec1a442b79a2a0d22155c2ab056e17526e3c19b1c8536fe09f93dc9b77445c369405787c6) (ReplayFast.packedGroup 6 0x35d42e789eb0f2a06f4971869b0d3e55b2124cfc304922fc652f8a5114c205ec512831f8fea27fa124cfc304920f6c68a8f0e84930f6c35a869b18b6373c358824925ce3c2c6a08f08849325e48a1846902ea05ec0b6867709c6139427d848f09da44fc78582e303fe0c7c064824900fe244c0238406863f34e4a0f8bf1109640a418f8323049e0d645a54c5b9eda345435883db18b60a24861943919a5316e4bc817b1a2a0f6c2769461070625bc77f4979819625e44744bf1974a47dc9168bf0863f3f64814831f18de31fcab48c5a81eb03d40474325864a341a69ccc6f1a7a31fa4b6d48508d2170497181be9067349ca8a408fa58a02cc0478d7487b70f6c35a86b728324bac31c45c18cbe23a4a7543db87b606b49759169283240d44f58d748ac321e4187856087b750641ed401d8b92007422743dba2d2018c47e92eb22d203b486890350cee0374031807503220f6c31c88330b521a7c2348d7523ca13c42a788e92b660d2469c43dba5d645a407683db206a01d424586b10d361c0c66591091a92332c66990d10cee11a4278817509f6123c89f8d850b8225b4695941f1e962d226c2c34b1a2254e24b6d13f174a170469586d304d6214c4b6877917522fdc5a591791a0135263588cd31ae9031683980c49a8f17142e586309a83507c62e89690a1e328c2908c8e9a7b148462d426b84d63daa69cc96f23863d7c7b58f811d6234f472c4833a67e20ca69bc5c50b965262698cebf032e3a720cac1951e3532ce6598ec103463a42684ce4103363afa67fc5e7251933965858e6e99af194432e8d85000132ee018802f1c11320e11782311f0507e611f81f898a332ec799426b98a23d241358e24873f0ff41cf461ba316189c30d942e87b70f6c641944499a717142e5863487b7180c22594450b3a0f6a668c0fb2091333672f8ed703263ad2356c40112f91a8635686a08b831704a1f4ccb8b8e173431a4cbb9e7614bc7964cb3832e067474f4cab9dfe351c77847538d3a1aa40ae93ea852f0a5c3a993ca9953104c69b86d482670c040994c5d98ba2982648d2f91269320e1fd844898bb29442908a4097f3206c67c8af10a4633425d5cd491e312e962ec925e97333f5c3674935a84224d2214c66b05ce10a259fc15102ae3a6a0cacecb032a3a9a497c8770b323fba1b3c367125e277a597c6830d0a28424d0c61113411a96283850117311a6635286990cc52b3e234920e95172f942678bee93cb053c75142158472085208bd347022d260e9d6808b274518fe34186851859045e01b81168a5714ac31f492f86c60d844e1464985ce192248dc6c9125d23761ab8c0e8aa3141465241178aa2045c46e817b13063c242a8811711ba27940bd891a945307d403549398826350436a4117822e3c22487c5e11271045e2a8811718fa28942878c4c822f045c2a8890f12d20d644f289b70bc224cc2fc8c8f0a1e29024dbcb2f0a1e274a487ccf71a0e243c66792e7126b5494674490f96920d64ab4885d1fee453461c4117822e15444868255219e243c6378c7f18b61484785490f822e1544487893512d30df46574935921a508497c816d275e191c52d850f1951243e08b890d04aa433c2a88d0720163c2a08bc551022e31bc63f890f1575045e08b8551126a29d45788aef0bc20d6449c85f915a6104ca6490c302da28a456d49358aa226dc49a89e512d124d64f2893502da4be4a1049e58826430ca1049b78aa233dc4878d06822f15442f48117130725a440d8f0a92d333e46688af10a463c2a49ac81b1fe9246e67b8d0715de243e2928f0a8c7f3cbc79a852f1e5114ae295863e90e701ecacb455190e63c22116c22d0aa123fe12a802a918308c4869487390e63c2a31fc63f1e61045e20994c90c0613c408b95448a5714ac2968f26917b079403548738a563c1a41aca5113fe28943fa8a608fcf318422a8c528fa339340cf8ea68f2b03c4a0244fd8c2e13f2378cad721aa29e236ac5e9214917761bc88fe8b5317142e586368b4b49a4a3c450b9ce638740c18eca89fb188c2ea44e19f660e347c444078c06113a1b8c407080618e2037c69100de1974aea837089bf25a44c183ab12810dc603785cf0cba13c4037837109961b6487044cb8b9e23a47f143719baa01ba196c85d0dd90b6e87c942a85b3011c0268448840b1a0449a406f80de1384348820505b219cc38185e725a246cc17782f1065a1aec30a85d50832105c349802a85b301bc27084df0d26031c1a742b786ca3c6a102c06f09c2137c1a38693018d076e0c08868834f0b6416d807e818f0b7416f807e80df031c037869108da54d435386f0818f01bc980834880df137434884df018e01bc10285e710f619cc38192d1056e43bc17181a719d62b6c5258cb919ce0d94293868112320dc47ec8c67068a55d459d85a50bba33920d3c0c7040a072c2f387030d2219cc96884dd00de138426f81a7068a0c9c2d281db09fa132c41a83651e3d132e5708b9b17ca2cfc676836103d23b720d3c691018e08142f38673056e1c0c03784e109ba0e1427e850b18da2b8465f8a4f034e2e6a102c06f018e13742668349040a33ac674945115b62f8c33586cf22ea212c6738fd921e20d568f38cb8840b0d3c85684cb06aa147c1b282050b5228f428387e68b53147c8f380fd10ba2f2c517870d0a73))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e00280ef0d3e002c6378c7f18ce19cc38184650d061b1c1328bc084e353bc3ba922884cb0f5421a853f0ce2301c4bf921280171a7c0778005001633e4675867308ca21ec38184fb07aa341429f868717ee1b2417386710e3e1b2433f8c3b06a610e2005c69f01de099466e8ca30e0616a45a0800b049e178c61694550f421de43368271117a33ca2d4c0050e0619cc1ea8cf512b22f9c616830f0aaa0f6c5ce426581de252434f80ef000a256413283dba8c2104c16b895928c218142f386730e060f549a883db0b5109964b786830d561a0c339870307aa1c2442e8ff7056a09945ae4709a11a1c22355cb97042e2f8a15ac46505691a7e7e180ee8cf318846944615aaf646aa21cc2e90ce2498481e878287b7169c16a4265a2c620e45da40ef81de301c63f8c6f0d0631f45e093530cd6099463c806b03ca313494f8fd7298d099637a8f3f10a210d43c794a30dd103be0778cf71a0e09946748c3906d60ba4ab8867117e909960778cf704ca1814234867718720ba4683836b19ee1a0c4c5800507ae22142dd8d0321fa207c2f9909f2aaa21745a48ff705ae485c0b695cf283e333c21c88c70172080cab7426598720ba4683868325522e9a077c3db06a203bc61d826510ae1c4c80c8bf687b703bc61d826510a6212c8149163175218141ed85e500d644fc0f283a912d232bc4668b4b05ae0d24a4343db98760994425902922c62ea461d8d010cce0d24a6a946316950f5e37489030b3a1a3c10986bf1a320f6c82f83d684cb25a48cc8cae81df185433c826506a203ba30ac67906a21aac31f86150d3d1aae33c80050c7e0d4433b86e90b3a1a3c10186bf061a1aac17495910f351dfe2a389712b820f6e1ed87da8cf319e431f935301df03bc34fcabd2a064d5233cc6790c2a2af435546798cf2001434f46ab985a1fd45da469f8dd21674347867704221afc18c93530692059c77f40ef8cd62fcc2f980ef0ea919e631f896f0cf20b9c1748bb48cf34aa49aa866b16b919d627d8c908c9319ac4c946158cd21f322f6d1cb0bd90f6e1e9838f920240021b8c51309e50c963478675260507060e09158863f0974ab342b58ce21922153c60505ae51ea132c6830d0233d20e1c36f124220e20e0c1850db2232a0d3cca329de2e7207ac34524f503be2878bce80f3509ca9194ee800b434400280ef1a7e40d403c80f514c2292c0d381c10ce61c0c01b85e70b820a9c5128359056a29445308683099a317452094052ad24ccc42f8a5d0fe6330a0e0c1a701de03d452584cd2b962944530868318ba2904843885f0fe641ec1e08c5a834f03bc07a8a5114c201e481a800507b605ec4bc8a25063e297c381803710f6179c27681a70c06117c14284e703860b8207ac0ef00f240d469f800507b603d413285130ce61c0c01b85c1054e070415ac6032002104c2c5828508e642f417042a7a4f2239ca3f82e083830f6c00280ef1a7e40d403c80f504ca144c38185e7280a00dc6a586730b820ad432c841b09d2142c69c82a705560702153c0370ce6170438182cf05c20a142f886150d760c34a848829037a02e41c787af0f5a1dfc3c382a7172e19e45ae42bba95a3b0215ac4f91a8e24540af81bf202e0e0a132c4f308360aea124c829037903d6077800507b605ec4bc80f50e0600dc43d85e709da069c301845f050a139ca5881c382be0aaca9f41a78bce40d4a0281a709ce057c6a482ab0572070a0d3c5e70e064d6c3028d271a9103d60778d3b12f240d469f800507b603d40d392c50511069e0bd834b05ae24e46cd883281eb144c077c00507b63f0c07780f517e103be27184e52b9e35d42e285cb01de1a6c34f924681df35d420c85cf2b9e19dc4b68d6301de0ad406b40f588d219dc27180f5034e4b9ca3790c30b8a172c92385a11311069e07a817b02da00141ed81a704923cea0d3c4e509c605b40bd84fb091e44fc27680c91a1e1ba413281a7009a1f6a132c26518fe31e463e843516ee0d8c79f4265864a2e94369884b2052530c5d486471745092627d848f227e507c5d28d3909c61394369884b2052530ca60891d034e2daa07ac17b000a03d41ed82491eda34f2124c9790d36450c17180050c4a1864317817b02da138c27283db09f6123c276913f0baa092c0f0826504923c2c13a88f884cb05e40bd94c505b2031c1324249a83e34e45d292ff0da5070615c81c0800b001412483db099a247c1b884e702d625ec4c6887b213a13ec2c685a10d5629445258a33107a296a355c3db000a092448f837109ce26344bd816502d61aaa4c6c98d0a263ceca648c5c931b0dc42738165206a144c15d497b8cb21a7cab684f88577436415d491f800a092481a86b10e06144ca6484f5280a334a2e0c65d0cae1702355d1bd09ce057c0de92df22b10aee0c28d3709e9001612483db099a05ec0028a6114a2292c5128465063e297c381887b0bce13ec5198d850c064fb4319898d14b500164bc817902ea05ec12480791a7e0f6c0c88d410e0621ec2f3837109d613b427389eb0296057c6c2860327da18dc31985d512f61aac0f089a5123e070c15d80049b0b0dc4273815f206a501431b86051a930e0ca8a4d41849234ec81a83db02f6144c9628d3d86920a224f5c079229d0c869ab8ff9064109261ed824913d5316e48183c314b927ae33b84e52b9e) (ReplayFast.packedGroup 6 0x180c8678277050a4444035858d175d09c603c85e710f600dc1b7870305aa14441a3827118ee2e846718671023e4dcc1878c3484e313ec065827118da315449e8435023e1dec3f487ed0fb21d64420818b18c605b421c4271864609c428a832086470b9c06584130c061f5422f90cf050a4fb41df824b04aa096488881cd0cea16340b684eb074e0c8c1e087a10f3e43d43de871f0ef61914677857317350c86190877b099e1f9481487ef278620d45d64321994233bc5cd884120ae4f0a138c2e70d922e4c65f8cd9278619c40e1c4652bc101e603c81c30bce121c13a86c706de515c1908271179a2d6c5ed8beb160e102c2f1432186c60d7c5aa41c380f20b540e18427177e241c5e68b5b04a214142fd876521da2c1c4038959203e2f6c8678259195205b4190868106de2faa213c1c304e31a0c28b86eb10ca1c4c43187110bce21ec38184fb0a22571490085370c062f2c22a8bd883870d8c1ac8b5680f3070c2f38275090e01e40e2851b0a2e0d446468b8b183a0dbca2b85fb198a09c459a4079949a109c03c448788264c7c30181c50faa197448585d480f3179c13a836f28ae261c5b48c1300f22c5a213ca4d0d06202c2f3827502f6515cabc8b15182201e45b3427582f6109a0e1c1c30a36145c16a82750ce600dc1b787031f860d1c4ac8487189631645ba843518ca104c30190cf06c6427c13b828522222184035858d22764104638448786b2121c20990cf0faa092c12a8259129e07343d190f902da1d5c432818b213e047c66f4487996e2e2c2fd848684eb14143d6919d1919070e16a867310f600dc1b7870309f614441a3895904ea13840e185f90b16115493f836306b22dd22c5cc4b192e2d8c2438b80838731646628b8b0d02070a270c6831016162c423867884eb45c4867841304aa096413a8f3b0faa07347be8f13035a1382423c95d210d162e2c58c488cf3315c10b8b8885ab18142f3803706de1c0c1a3935105ae19e42d382d50c6d20f69308774907314445a793c6906b1a1c661457d86a60c3c2be480b8a021dec267880a90670b9c16d47ad8a0a140464b458b9942070c5bf436f8e0617fc2c542db86de0b6cac9456b8b3647344c891cb111615aa214c8bd19a9109612780a7085210940b684091ae90cfe12e83790f360cfa0c6c83305ce093c19187a321f21d5c42b818d0f5a029c6524833989631d405391ee8ff7141c3fd481f8bca225233cc9590c061c0c8b895c701a2558c16b86792add20566258b75102a30123fdc4fb0a0214149738c9e8fab011c02684068e3f1ef43bd8c6d19da33bc343891a8e13061419590de8bc7178c29f824d0bee1c222d2c6030b490a9638f834f0ee5081e103835b05ca0c3c15247bf8d161efa3e6d26118891ebe9308c348f5b531c9178b2c8eeb2c845b794ef183515de1e187d921ea10ecaa085768ee705ec47388f68ecb17ec9e094ee890f094410b90ed0c8a121a384d30f29dd1b0634183592ad20ad442e44878cfe121a34fcc0d225119d648081cc8b3f19642504585a08e55ba108c2110b3e1612336c15d25c508761b1821c8c7f0eac30285e905ae4d4431b858d08a22c9a2f6c6c905ce19c481d45218b3617b48e643db99b64aa45c843d58dfa42ca132c35b04e1069e16b910b2b02518496f90471a510016868800480171a2c103835b21ee15da002c00b13fe0f6c0d3800b14a2298400286c704ca2904843885f0a42292c339870308ca19c450983d505ca1d9452e452182f655e21edc1a71292002c4ff8a61144a294434181a7042e27a4002895907b510e620986d504b232a20d3c00b14c2294434189ff0872069c29089d314be27fc335834f29b627a4a8e951e8a43002c509800b14c20c3c38f8c5d124510e60bd81a7801620d452f400b800a002c0d385210c7e05ec381895119d6548421c913f0b4200a41db905f0d8118fe00594570a43069c0058521195e05ec5a58d0717ee0d3ca6394db10a62ea43bc94ee8a43069c6578cf90016341c3cd8ba918762fdc345835b298e21443c791490406081c3748d048873168403581f90d81069e33685e7001605ec0d38427922e1fec1bc84392181069e005866d04ca19d429081a709f621ea132c17b0bce180c2099001038a197438485d4834f00141328b41034e2e7466083631bbe1dca132c17b0d060994430885f0f9e1de43c3863f15fe2d745c18b8d16d6178c053840b24c2109c5cb83a90cf614448ea463faa2618fca7782d1179e443c60a463f96122c649309579167514860bd85e7038a1c24290860308261f52290c63f04ca1a7c43085210ef2069c5a04709865200da34fc63f166e2f7460f8b8d061e211a33ac00b28ae19b600586750c7e0d3c0bd94db2b0e0994430885d10ca1de438687130cda1a7c384882a8d3f32b4a778ba684cb544c13290828ceb002c0bd86750d3d1c262878bcf2036305234fc79b0d3e1e6c38f863f0e121dd23cdc17b122e1fec1bc9461087342bc21c4775aaae217c42e878f0e1a1dd45fa8c39199e2e9caec855704061ba46814775a33248845e747098a42507c0e283790e111c7e0bd93a721591c266478bdd183e2e34355c66b10291a7e67b8be719462e743358815185919b65a48b09136e48822d4c379038910e620c8417126e00aa132c351038b05ec0e288fc81df3e8c75984ab1f51)) (q (ReplayFast.packedGroup 6 0x63403c8005007233f4283922110ae1c4c06481c506a2406461a40c980f200140c6803919fa141c91088550eae212c81488510f0e032c1a48c7727862e840eb80c9194e104cac3816d1fa251845a241d78f5e338a064ccc919fa141c91088530f9e329c2ef8455084a40945a2809d247d00e60c6800504ca141c910885110ae1ef4389877b00721454064817b038a0d4480c8c2b2b9e3092064c079000a00e428a82650a0e488442887bd0ef6215c38988550eae1c44425902910a61de4335818d03ae104cac3816d02ea062c08d826d0c0609c423492e701920a9429d84a70eea16b480c835b16f50a961a484510a5e112c0d58f0f1e0e1ad4248869b1a563432064c46908261f54ac381750692032c36a8255071e0a9429d84cd095219dc25080c9073a3c0a152c7d50c061144297844b088e06ac0db83cf1e1e3c1c35a84e5018e32aa138cc6d27862e52136c413019653143ed8451009a14ec266946104da11a433b84a107ae3fba136d3f5227e0bea0ebd22110ae1c4c6318c2506a6406201cc079000a0994283922110aa1c440c6853708a200e40eb82d90549075e283922110ae1c4c138826d01fa2e1c0eb8c1a84db141c91088570e262e4c61281d786b6406201cc079000a0994283922110aa1c4429b8451069200e430183148073001413285072442212c814818d0072075c07e8c5527862e1a0ebcc6327862e4a01cc079000a0634283922110aa1c4429b834908a221443de877b10a61de4302803901fa252c62a8ca10cee075c59985e1049e09b465885a1201d00e603c8005031a141c910834910a21ef43bd8c9512c232fc63181d71672093c01c826d085109960c68079000a099428a8cdb0626063403c95cf02da11a498f8c890afa3112189c18d00f20014678877b0fda1e2c3e64265831a01e4132800484e305ec19f4265996a14144058cf108d2099498f8cdb08aa14dc40688130f9e1c4c86a8b53188a0c3c1c9879b291d099665a83491912099466d95871e163ea49b081ab035a389c4af8f970c06029c3178b6d247a2d4a132cc89196a141422a853710261c4c622869f203106360c68079000a09940bd958704e2146c28b8bda84e301e4002826502f6561c0c6827117da2f3407e8bda84e305ecac3868304e2141c8fc83130bf2421c4238fc710ba2f2c582870d0cee17a43cd86f517622d645e88557145224ec3748bd286272f248cc884b1fb232145d9427197aa0cb45ef4265831a01e400282650a36145c5ed8bed179a0e9c5df84132b0e177c1ac816d0d9a191c4168b5b17d22684583426580f20634002826517da2f345df80fd1fea0f6c5ed4265869209942838271177603f42ef8bbd0c062024228831484e3141c34183590eaa43242d5885d0e1a4ba2132c68306922f145ea83590a0a211c3758bdf10c6180c5e18314831b01e4132834f000a06340bd94db2b0e09c428d851712a61dca0c6c07904ca0d3c00283130a0e488442590290646146c28b83212b0e05b40c68b2506b246aa191c079000a09941a783130a0e488442a8757109640a47ec866b25da0e546258b2501fa3f4419183db82da561a1cac079000a09941a783130a0e488442a87110a6e114442590291fb24bb45268683210e1b9c2f88c01062b561c25f81ab1e150c4e189851720160e9c5a1958702da0632189c313074e329463a8b4306b206342df816d2b0e331a189c68310160f6c21382e706b2085ca3586eb0f52201c42e8395072614d429b8ff72b7a03a418a831307de234c46b8780884f314c594884718d6029c63095cf28fa389a1edc5050ff6314c598909519250c8662c95bd166909961328079000a05ecac3879b04e2146c28b900b191a2e2c1d386ab183909c6526827106421a0c1ed92210cd6212c9398fd9210e2d921edcc19108e308a190cc13183a03f4619426580f20d24002826508d219dc19084132b0e1fec3ea816d02ea260c36a9461049609541c780c91e16145c1ed866b102a0d648bb43db82da31d42be8c32819303240d591692622486c203432184ca01e41a48005064213ec0eb83db084e146c8058c8d1716379c62c4427884e4884335884b06463f6481480fd25da312a213cc75173e546c41943db8d060f6c910866b0fea212c939941d16e50f6e28b86832a361b9c43187110a6e1f9c173821707b6211c5c241d78cee17a412982d705260a3c0eb906f0ad650d2190c321074e3c2497c8fa5035a4d8428d8f95247e0d8c5c543a78a0e1542190c517149a3e94138c5070a0a3062132c0790692001428982650826561c3ea898312710996289834904e209941908f09023e3a12138c517101609c4843885d0e1a14e464f832d8a0a211a191ccc718b248841ac884b0b7240a44a74321996e3194670851b0bf20b9c1ac866b24820cb2138cc570fea32f2132c5070a02338203cc00500f20c8413885e704ea2d7c2438be10bfa0dbca2b8bfb161a2ee41328bd6864301e4190827128ae2d141b78cfb0bce09d45d08c3505a20934103c689040d08260318208840f17dc103432180f209c4a2b836f10f6179c13a84870a220c843bd87e90fda1de43c5883c86432e6c65f8c2b19de002e172830f00150b56a2d806a84e301e41388bd70a0a2fbc43d803706de1c0c288834717f62f94545846505aa2f8428a88410f6220d216ac0cb0826) (ReplayFast.packedGroup 6 0x1c343888533107d000600086570ca201b435d8701000205ac32b865100da1aec05886d901960b3c00e834f06920b5c16f82dd090617ec28984e309ca031c43a910f10f905ae2e185c90c6a01b624f80b0800302c400e86570a8e152432886b502d61adc9a682d31b3e01bc87d800100da134444b4001a8721adc11f86b50ba2170c14880010752151429a42d381621adc35a85c90b8618c211fc0010752195c32e85450ca208fc68841598072072a00ec1591ad207c400e846b087100766b482d305f2197400e895909ed0b4e0f8806f05a6100c2e4846b22de35dc00e86d923260e442e1865120f234fc2e04391819625642e485cf0b86151c2a58549103641e41c88d3f0ae500760f8806f05a6173c32885510b82011c031801d280915462358d7722de151c2a481f100de43ec2e485cf0aa6154406545538cae34d22a8c81b089e011c29dc551069111ae2a381f100de0b4c20185c9254a4d7404485ae85a707c4169843905a6195c32e865f0ca214eca7542d383e215ec169857d03e2151c2a4865121f611ac35a85c10092012c618446b8b8615f42e4863085a707c42bd81f10cae17246c4846b1ad20be48b78d771036032c8c986fb0db20b4a235c1f10a8e152487d857d0aa61ad49a6846b1abe4db4618455383e217248c98553019515f601c81f10d6217248c980cb0aa615ee0378d688aa7362440d8e0088734d049af41f181620566328857a816310e49a680b10afa1d7431486570cba4e1c3cb9287098200140ac8553198207c468d457d887241549a644398ca210e42bdc1cb041217022b5c5c1039510e62e7865d09e235a421c86d90ad5137e28b851b12a510e626f8d771ad24d3432b85c90ca2464c35c86bd223a091c2b5843926de50b4230803c8873256406585cf0af6001428d84390a2e1f544a9457b8a8e032c2e485cf0a96152440d83910faa15ce47983468ad7335c28944df9ad24d3466b80010b92151432893870a26137c36c85510b82464c32683851ad515462e7854b0a9205fc479453ba7164d22095c01b00ca04aa07bc0f72b8d14de2f393188a6b3644af581fa89c3096c17044c9a4d6049225fc6dd0991117e18f86250ba9109621285050a0e2b2a212cac70a1e2bba0cfc3db21be067c6c98baa87b7363c72543059dfe345c74e42fb8042006400f8259121109262f48601293203dc9a241d78c320a120c2cb3f13ca3bda064c64f0b3d00e6064849d007101e617d81d68073061403c84250071061601c807901920c1409d8691097e092422f8185036a0f6c3be430592e6109c182424980721a4406480790492117e33986b9048e0c649444249849205ec22f4489a76e1cfc24444cba22254e225fc0c9097e063496244bfa5be0922213c13d2695092601c80c9084e1a4403c8249048e1ae418286730a6911e606b847888530cac1a340c9819201e401c85e7079d10960378f0e879f1a44339932f00de1af2136d33726ee49f4097807b084903260648429097e09b41e7834f050601e40648429266e132a1e7c42900921dcc064c079007210a422f81a904da03e41a4933700920f3c064445f80f20d247874429807201e41369123027610a48b592eb08be144c6348288899705ec8ac44bf83620712253c25723e509b603c80390d22129c136806f069210a435e81a903621382136c4a700f200e4891826d1f0a12fc7b744a7807204ec03c9123094e132c29ac5131089138632a94e6897f06b425f44cb85a63632047c0f3011d12fe1c68f9a894f01e4787445f8a26356a0c2c5130309111e23383f707fa1304327899c82f305e47bb442980de45aa0bccf751cae3dcc2b18ed080f300e403c817904860c6435a937c87b71a4427584c482f301e4315803907b605e497581a9065a435a0bcc03907b605e422384290e063452225c2331aa9111e1ed8c6900f10f6e01c83db20d510e632885c0884f04ec01c43d18bce0f4203cc70302f200e423690051f9e41aca9781750692109c21481a900f21a4466986b1098910a609d8288884f0d242e785c508da13dca1c88810d32334a1e8c617125104ee348933712e604ea0bcc70302f1099626595c107a105e601c83db09da09943ea84cb0c0605e434885130cee25cc26e88e5036a175427e944284cb1c0c1ed817502f600e421486910d26144c2658265084e450a214d33712e64dda0bbc41d02ed0f6e38183da884b11b4261842509890f6e01c83db009204fc99b8fe50a2619dcae8826511ce109e99d86e8884b1a5c42143db92e6144a1ebc17b07050bee14d82fa879f3f8c2658d36874f3d7c7b5829d1cb109c678382711e150e5696184c286db03cc6d5428b84f60a2c2ea42a58a5e0a9219fc33d06da26aa196c64f0ca61312191c43125250c6609e831886432c2c67281511cc50c5619083151f7e0fb47db432187de0fa41f88fba862b0fac1f98fb88627010401f8e3085f70a7c729421d86b2087216cc23920e50a961f7871c827704bc096927d027509c62978f0484db553401c4265a76e15ec2444039a1a200e20ebcf551ca903260648ed4831b01d449f40c99aae3a1a03cc873287500e603c8005031a00e45fe8bef17ae032403c8005031a00e45fe850717ae4664425902903ae2f1cac3816d29822ee20ebc079000a063401c8bef17fa2f5c0bd958701932f8428a80fc8073))) (q (q (ReplayFast.packedGroup 6 0x3ec1cd807f18061c647ac82c3054623b23e6c7891d5e053c0c88135095e3df23d8c1910a523dd42168f7c8f5f4d0c77740f78abe180c07b44a98df60baa1cdce8107be100c1fe83f71ef23dccad48f7502aa0e6c21984a9078a1f0439c87ad8072048a3d4c6910d7a3f7c41d478982b6072c0e887971d0206a476881031efa03cc07d82eb0f123dda3cbc10702b604a23c4c191035e395c6b98087086207ae0f580be880b10144be441f883e1e2222ec23308b9043e08781a924111e2e44d91ff0c22506a055c18924ae02aa3c4d3611c45061e0c380852b7d1df603d86fba54a512c9ae86f38bd20002191cd730645194e2f385c08aaf538c83a4545a0de55ba29bca1914d6295c522855714cd13264c391d2893f172c8c944478ae644aa21dd1650ca5103e264883687bb1a4433b863b0ae615141aad1b929b10ca632d86fd0de50a2ea2c8536816b45e43c4840e812b1e2c3be8a4b07ba319c04a84130c0616b464c8b3b014e02d45cb837703220f7463381cb05a2407437d8ce90bce0a2c2a483291c2502565f18c991972102c05a8b970176149c1bb81910d8e0f74633945106aa33a421d8861012a339c29f900716760d142238e5a812b179c65c80b5172e0f7463394510bfe0254692900716760d1472d443b816a2e5c1bb891906de339a1aacc99081602d45cb85fb298e214c42587d91fb210ec48c83c11206339a05acbe30f2e33ac525803915b602d46748c99298e212c7ec835517c602d46748a4b1932531c4258fd90a2600e456d879719d64014a408cdc816b21ec2f383dd18ce17045258039006e072c1a28adb0f2e33ac12e84ed0b72106405a849f19711e5e1ee8c670c1f0dec30795b887bb0f745f1478ba1a233aa1eec3dd19d60d64525803915b6483487c88650f2d0f763d483dd0efb1df456d43dda8a21eb467483dd10961e2c3808cea8f5b1bf41ab8ceb0f2e1eb442e47a98efa2b6c18d87a90f3e1e3c61383092a5633723d6cff70f53483452547a38d2217423cbd09f1f8a339c65c90f112ca33723c5c879184d1e0634687011fd11df601c8a4a86eb0dd4342866b0f021b3c2d590830efa21923c0c37524b51df638990188eeb1dd48688ca68eeb28c401c8ca3158a147c6098a4d17991dceaee8f1e812b47d404a80da8c771a4433b84670a8d120e4f492f3090627bc3b9884b0c751dce4ef90d113e20d644f48fd92052427c97b92ec8907277438184828ecb072c1484483a1a227c434289e913be120c28b851b13ce278c23690f1200227b40b685f3125a276a241c9df21a227c4241838306b23eca10ed0db04391d76283882a8ea70d7c538421d843a1d4a12cc25911fd0026071842f00111366516835314350e861d084d88eb317a42a5475396de0d4c5bd473f854e16bc8c5910a812b02542a442498c020924a98471f8c8e456238ec2e7023e4dea2f1c5e307111bee70894951dc90e2e2d7838a804752dc01146efa6c64562206ca591436291c2068a68858344b416082bc893f0e44293850a85f73bfc24f8f0a8003000417d40f7800203da124c0010491075e00081d688bf000422f46d5800253f21e8c00107a119b6000866c834f00040d346bb800233fa355c00119511a8600086a08c37000430d46a380021d4a34fc0012b811a66000869889fb000427e46978002433a33cc0010da9198e0008d5c8cbf0004984465d80025512155c0010555195e00092348ca700049f54651800235ba142c0010509191e00094ec84ef000413b464580022b4215ec001057918c6000895485670004159462980022392305c0011251178e000920484e7000413945d58002571a2e8c00125a1173e00095ae8b930004ad945c380022422075c00101d5170600090c08233000408c40978002025a2dfc00111f516e600094be8b5f0004a3045ad800242b2049c0010125167e00093d0887f000421f42b980020ae22c5c001259915f600086a28af70004834457380024b822b5c001256d049e00081268aa7000442745518002450a086c0010219152e000905a8a9300042ea45478002198a2a2d22b091114ee1b192f08a6b321450644f78c0a563a011c0230052105c0e644d180621e0224fc1a31d390b7e16f8efe816f51f405b446b8dde246452141438bca18d205bd2df016a02dc444801f00e6050a223d2df23ea40349c144398002469a1c8d039025e04b49bb8073003e11d480080d511110da67248f3085bf0b7c78540c5816e525403a80c485f30d64504416b82d63d220caccb303290b7e0d28e40818b4b7c05a80b705860084062419985be06640ce81a51c6d066616f8ecb0332393216fcf1b1b8e3b0216ed083213e1a1450b42db91ce0d22169c00109d648d2164cd4f05910b3e96f8889028e532c0a4428b80020a2ca7642b78bf60b6a148c51f056d032e20f80ca847f100c223401d829e0072116c5e911910846305821083e319dc540416b806608b2065c0e70fb9031e1f289c48163140c1b4406d8bc224ca00ec225171d00060f8801d00c645a4000401d800219442b540019ad24d1c6bd80b100021c0427d845100de1b6400e86570b9e197432f8651019653ac03687d50a7501b632f86510cba195ca7594051036018c474401d899a00740368701019501b62a2806d0a8e43745318a5d14aa299c29986830cce4772036c85d10c6) (ReplayFast.packedGroup 6 0x4cd4195904b22b10b3681386e6854b3a5c71e81931d79076e12982d70c0a46020e7c06300ce0c7c170804b008e181416641c580ca018c0e881c505d600dc44c41c5839e076c43f81c506a2019403180470092019c034887d10ea0c3c19482a510ba3fdc8d5816d03790ca60e2860706fe225c2aa8482854b07141a8804d113a240c84f889683b70714175889900ca018c026806700d20de41a2848310fa21bc43a82d1049a081c15241cf838a006c00c904f009221ac0238888838b019403181d1038a006c00c8047009252140ed886a838b073c0e2886a839f0bac44c8047009206440e7886910f6018c026804700d213b43ea88911106221c18cc46308aa348a175d0d1113a2244026804b008e012410482eb10d6147c6b88ea71dc23c944818693112e223479c84ad0d620da2175c20921a22274023804905d606f4a42889702da0d4434085f3210621747fb870d109205ec43f42eb809a240a15ac04d008e01246d942a59206225a150c5f9121d0a5e2ef95990dad09be08a8d61030100062f480010d5509a632787a28153177c2fc86c50a06146c8c88853109621543e787d91fb21c448128437216e481c37380a90542190c418426589860cb4233957f2389083e24d8d52841b0f9c2b8820d079107fe1b28c0e82f30e1477f40718b3e01c205ac70302f205c452880b5144a0d5c4ff8a130d160c243c682b51072025205ac9ff02f205c45288703016a426c530852504ba284c1ae83090f1e217c2f3836f0b7211aa05ac9e90e064cd44e982d1049a284c4ff82e5061e081c05a8a5d14b61a3c2cd85eb22fd05e60bc85110e0605e433d85e70dbd05e6381867303fe05e427d843d0dc507fe33987a305c61c0c5198691012a495450989d313fe0c3c2f3917d1032296a0bcc70302f219cc04a81ff006e28943d182e314661a440168a6106ca01bc35c858d13fe0d1c338820f129e37742de89e922f618fc52d420f8f4244ec820917b14b507fe0bc81e78e0619cca8086312a660cd41944179a1a229840bc89e90d2219cc38188910bce00dc1b783cf00de1ae42d3824704ca0c64a8541798d2219cc381803706de01bc52e86b90b1a267c509414b8daa197208ec44709764852067c6fd093e48ea016c02d21a22bc2016c02d019e2bbc54c866b023a16b456985f9155a1574563411d819e2aec577866b157a2ab2067c5e90dca00dc1b7870328ae033c5768abb153214fc34085f31f860254496816d023a029c571411d88ca1b042f68ad32b1a2a12053c691079e01bc23684c120be210a016c02d10f614440bc8abb0e06047454286530c0a029c04a8a9914ea26ec575870f158d047654c836f15da29d412682d1040e2ab2053d13f073e207a016c1ff15d629d44dd8aef005a025492c88530ef21f3c28685e1116622bc5638513014e551c8e384a30756108c0f382690812102c13783f1227251bc278814b023a0ef432c857b1d1507fe53a89bb15de00b404a925910a61434107402d94ea2bbc2f089bb084a07fc5758297005907fe4dd842514ea2bbc8fb885322760a940ff8ae2854b13744b9863b02220d542db8a9883ff29d44dd8aef084a47dc4258fd90a9a19dc0bc8abb210e2b4c23495cf082616942788ac7054a0b4c0ff893115310a964dd842515de47dc4258fd9155a1a3cae98aec852f26ec107d13f00d60ea40f288cd158d05e653a817915de26ec556945521f2215c212882a82f30c6c4a44171800a26ea001ceef0006072a0b1c08508a504e696d92928007000c77740b98ea205c2030c16310b1000e0018f7c802300e424140038f123abc3d7819100c23de40b480031da2041405c8e57008e03b400881b3122601fc7bb8f711eea0ffc2578f7327c61ecc3e488010e9a1ec40998837041e3dea05cc0031da201847bc81690f123abc3d780b9094a12bc7ba804d07f2244c9ff899501ba03ec0028f770a5a14547bd829709260baa05cc0b9000601847bc81910272100c1ff83f902f104e63c48eaf00063b4408280611ef205a43d78191027201fc9ff941901ba388c7bb843125264a143978f7b0e8e04d441b814f041f3a047b4857d257d04e600187891d5e3b440828191009a018c7ba843302721d243e68f131ed104e639887c527de4f3c20a8e231eee03dc7b9400380c23de40b487891d5e1ebc0d58e5700063ddc21881391d024f84a2e8f7b041e11dc20f852d1ee600141f484a509b6032c1d68e231eea01349e241398356395c0018f77086235cc0d68f7100c23de40b487891d5e1ebc0c8810110da3dd402683f912264ffc71193ef0e5e1d1c099818d1ed1000e0d68f710356395c0308f7902d21e2475787af01f6100c601807f1eb20b0c151800280c31e247578191095612a476881ab1cae04e40b08e81106e01843a48f770e620a943be8e22854b06449f7842b10e504e6788820909523b443c48eaf0956054402087af073604e40e893c528ba048406e8e2308ee3ddc01782a489531e2475784ab03221c647bb87891d5e041404d87450e7203ec0b684cd03a23c4c78881211ed212a4740928f25ba4ef47bd8f6f08ee56a47a0929910e6180c25f86328e3312ac2978998827301740d687891d5e12ac0a8819107361c646cb81390e9a1ffc090872309ad1c6682a839b835a3dc40d58e570f123abc25584cd0f5e3a0408080611eee)) (q (ReplayFast.packedGroup 6 0x1dd48b889fd0d02427c52985d5042e21842ed866f090644ec9a89243070d0e5e52b8775144628444a38a50856f0c6c51f86e513fa0adc24186050e0621ec01b84fb068e0b5491d8a530eea1024337863f1072292215bca59056e146c528438785ae094ca9c4333954207a453c4065866601920a1c5a10285026633d809882ff179c35d83090c6d0266288809880230044868838716f629fc3b28b76825705fc095438f8e120f6c0d2959c825b40e4331812f025a131c03d91b686f73bdc77a852f1df50d8e01c90b4861303c432840cfa1a20eb464e80cf16fe17dc650868106c6420c42f878f179622c460840cf86f6327c1848ca10dfe181401b909b019d0c265e58397192e0eb464e8a2f00722b0c29283651232217c3c7830918210dee5e58397192e0eb464e866b18220dec59585e1071e32842f9835f09910e3e1c7860f18910dee3028397192e2f2c608838f18920eb464e85e904a61a5c2d78c8b081217d413a8ac306120dd4291879119420dec2bb438f861e1fd46508943071e2b0a1cbc3971ea232821cbcbcb072e18145618c1106ea327c1cd86530bce1a4433980370e0621eca2b806f0d7a28bc32381cb09da1bba1cdc39b18910eb61d690d119410eb604a836f193e167448183ad189230441af868527ea44fc64d85d90cce0ef459585ad191617e48e943bd86be1a148ef911f1096322c7ec924f0dd6145c3ba439b875a32742f98681073628ba1d6c3ad19360dbc64f88b518210eb61d6885d06b2427c64e868f0b050eb67fb8bcb145e483401c8ac287372f2c17380392a862b0a1cbc039145d0e3e1ab8393102e1eaa18ec6010eb10bb62e685c701e2154a0fac06f02be19120e9c9af03a6270486889c303ea3ed418e41f583ea26fc86889c305da26d428d802c85db43444e190f11372145c01641f583a6270418e884b1fb243444e18fb1213d074e86881d3138626b4016848303ea26d428d82ec83eb074c24189ad21a2270c0fa82ed85da26c415bc2e7056d0bb6176945713510bb686889c303a6120c2fd89ad05a2443c4d741f5805a43444e18517137243c486889c3137e074c24189ad190e427c42f878f116226ba0e9c1f503a625220fac1d321a20e141b781a683a70e3c4d481d3068a4114302865305ae48fc17683d125be07d46698599072e55ba0e9c38f13520d14302865305ae48fc0e992df0a890e3e12e89ad21a2270c1cd89bd0cde07a44d7929f0f06179c7ec924d0bf20e3a1cdc7030c0a194c1bf913f23ca0e7a1c7c5b913690dfe381881e863b26cc2ef86d30a0600b204cd46f25f2430c23485470132005a137c2e90639033e0678346802f005c1374001802e000212cc01704b1008e00b802285b7005c16d4379802e15b219fc017067d0d3600b8674865b005c1c74329802e1dfa18fc0170bb90c6600b955c822f005c08b42eb802e18a20eac01703a908b600b822c8587005c43842b5802e2382152c0171229082600b891083f7005c48641db802e242a0e7c0170ac9073600b85c2838b005c48241c1802e24020cfc0170b7d04ae00b88f281eb005c9e2407f802e23ba034c01711d5019e00b88e680cb005c4714063802e237a026c017105d012e00b88d88093005c0e6402b802e00aa023c01700fd006e56487bf154900662a88512802f08240e280170036006428785071281006e02680470c06104c227401980320194024869300350126031806908c61c5400c81c50072229200dc4df02510066032804b008e0124a5284ed0faa006428f852712ad006600d80190322060402380491e160cac8544065a1a2263c0e2806500ce018c03480f50df2012c4a680170a0e013402380490256529207ad0d1129a263c0258063009a011c03480f5025713b43ea831912c503d6a42835121a2012c0bd893d129a263c0b681c5002e141c868804d12061a4c4d1892b1302485c42d87a112ea1f64973884112c5012e025812b008e0124444802c8097067c2b781c5002e141c09590d100ca018c023804900ce01a40e086f912560ad402595ff0ae2076c3028d5111b616844cd86670dee24f412e80f5230107060e08351033e071400b85070256434402380490d0217cc3ad908310ba1c3429c882b11460ad402583890ae2076c6a885a103f507060cf81c5002e04ac868806500c6011c024806700d221a437c8693115a145c86e885d0e1a14e4451419f825601340238049033e21a448188b6833f04ac8688017038a013448189a3116e147c3bb885d0e1a0e240ed875d11a104ae0238049037904a6002802c802f434409480490412011c00b88b91112006c00c81811316269c148851f06563c2a094c01721a2269c0238209009206f4a42804d07ae076c1a68f0b0d261f6c80540f58c562d32025c04b008e0124152401790f600640e280630166006c00b80f5030201940e385110256070207ac01710f6144434980051a7e1c0c1048063009a01a4a4290d118a20e0c3ed8462802f011c0248017041205ec0de4017a7161c0c0e280f505d6019400d812900c6071c2f38047009201a48729079039e005c0cf84ed09d61f5416f8463065e18e43508d8c802f011c02582c300ca006c0e281291146227c45488a1023e0b4400b40f585d6019400d81c50252018c0e3801901ea412c0e042eb80ca006c0e2812900c6071c00c80370e06) (ReplayFast.packedGroup 6 0x14fc1f583e907da0f846e28dc31b9a37040b480fb080a0de4021d0531b2a36bc1108d80807f1e9c3a087670fbe1ed43ce8035001e350c02085430a8214fc01f8d2f02024b7438280810072010c6ac80531a26020c050809f1a3e47fc076842b078e37042468dcb1b86115c29794f91b89014e01f87a70e82003c6a18d2f25ba150401a87b50082150c0808705024a00e40218d59009e4b7ca128d1f209a059c6d782f51b0209fc6d2822f01c2017a021cd2f0306021c057403f8f6a00d40078d430082150c2a0931101fe042438281311ab100ee3da800f1a8601042a18541020a05c2007cd67001e1e5c697400f9ace043c6ac815b007636f401a85430a82040c0218191035e347c01f80870e0a1c1c3da872d02be37140298477001e26540ab83f91b864f3c6e0400f807636f42a080351ace043c6ac8103008606bc68f803f0a86021c38287b502be371400787c90a7e129425c8db51b81010e6b38dcb02b600ec6de804f0a7e49b425280430f821fe46da8dc1097237141f5847d09a614bc8818dc28087359c0878d59020600ec6de80350a8615043b3815f1b8a12e46e080450e0e021c0428d1f0b02344a01dcd6701863564052922b1a5e066c6d2815b24da48240128111008637340c081b91b5e1d8c9c4873d1b0200ec8268d12808702949368119245634bc018819b1b4a010c6e180e9046204e46e2852f1b950466052922b0086370c0cd8da50a7e14f46b3926d2412044408c87eb0ec606e46e6823107e216420dcc0251a5e06046d7822f03324e246c04119814a359c9048111003e009493680c31ab248ac697873d023237340c08daf2712360401d93f71a25060623886a082331ff40528d6724da12949158d2f0062066c6d280431b8603a4027823107e204e426b8dc48187043c6b340a59b96010c6e180a51b8a0fbc0c8819b1b4a03a42978d67036206bc6dc8d1f053e10c406187350fc6116a052c0a51acd03069fa8dc0814b06440218dc3033636942a185410a7e043c0d881af1ab236e46e58d1f132e0a7c01f80871b82030c96a872d01fe041c38380311a5d010e0cd8da507fa010c6e28d6711ea043c10f8d59023206440d881af1b72347c14f80e1010e02f439787b30ec21dac0608d95047208d411d8daf1b0237340cc80a5265a34ba08cc3fd242223d2021c0431acd034e1ce844104f24ff42bf81dd230e1522060c5430a7e082c14d829d1b7206e468f404387fa066c6d2804f0a8615040ad88f5021e03ec10f8d5903e249b4904922b094a007c07f81111a5e00c40608daf03aa23546e68d9507e6010c0698d1f01c2021c7f040d38a8612344498dc0818334bc00f821f0a7e14f408c8dcd048210146c08d9505ea030414c829d01a6347a08ccd2f003e12946ac83fd0a8214fc1f98181104a209c3ce87390ebe0f2494781991b8237246c08499023107c60878d59043e056c0cd8da50a8614fc0d881af1b72347c070829f0fc21cbc3b587c30416365411c86ad1b5e06046e6419b833618bc6e841ef9a2650e46ac419b9ace4eac6d7853f0a7a066c6e283ff0586018c0a78dcd089608f46ca8d8103de485499681b1035e34bc6dc8d1f05ea0a8c06041ef806614fc29e80a5027201543e3419b81f2056c9d58daf1b86013c2a1853f07de066c68780471b2a087c122823d008637346c081810066209440287b700be1c842b480e30416344c68f8299011206bc069419b8a8210041fa8dcd1b820604412879d288e372a0afc3eb02bd06662a1853d05ea07ba0c0c53f0a7a08cc1f9859282bf150429e847d0761055e20184e6829f08dc031413989723704022804f014a0f9ca0440a58a8214fc25284b91b820f9c1e4405ba71200a425b40598446089c6d282c31b99014e0af85410a7a0ec464083ed1b86373407d82a4809f359c027810f1a860534ab58d2e809f014c02d85411ab2013c6d7815702a6053c6e28d2f1a8648ac9968dcb032206bc25284b91a3e3704028c4330271013e6ac8051009e150c2a080a51a5e05540818dc500b220940b8c7050263021c04280af9a3e4b7c68940598d6e373402d80590a7e14f42c940a5814a4cdc6a140a582a2371435a8dd0814700b491581cb01463c6c74f8e1303424b7c72140a3839648ac0b88109005a02d40178e9f0082028c9f08f1b015e3c5c0d081510956390c04881810262502c06e80e7014a468478a844309861dd2098c13120aa3bca098c199045e08949898d1d05623b7a051c171016a072c77f905524563a7c020802f005a3c6c0578ef31eda06840a781991e2e390c255940b01ba039405191bf234234743088413200a0a14098419984563b7411782251dce56c476f4171805a066c0b881cb033105c60168171016a4b7c15d92112172056ca0892088337072c0ca4171a456065416580ed199a05c40cd81971c6505c671c81a11d2504f61b2835d187502d605a90d114c20b544ff8375142502d601681710d22434453080b512e604fc09e83ad00d6168442c81f0875b19dc348843912ed02d6016817108da02d41b8817b144a508c0168171016a11b41b8817b144a05b404a82d514662c044ff439b86b249fa1cbc17b00cd0c7e18f81d285ab02d452f42b7842e434452c42179446085c4e8824f072e0dbc52a85f320fa284210bca23072e0adc301835906de00dc3818a5505aa)))) (q (q (q (ReplayFast.packedGroup 6 0x38405e800d0e5e0f9c39d8fab06f209047c28039277a3d32013cf9f04860b0c68780330b123e147d58f6310420bfc5db400d80623974043821f008a02fc028872f001a1c6c0a98f85048e090c11c8fab00f21dc47b14009821e3b5403184b91f3e12947d48fa107c610b40138191035e3974071856300a200247ce8399100614a49ea8fa6804f3ea403184b91f3e3e8421683e3021e011425a84bb094a44ac08e922b004e0444743806d0676000c07480811f3a10543e480310ad61abc6418f8502a6017a040c127077501b67d48f9f1f4210b476a8f9b2a020cf40ce864d00da4ed4224406d9b522b5c1b58ab680c7056c0a292150a9e3b540318e29010a041c7438d5701fe3ea40c881af036205cc72e80df00d901d67d4842b0866576c7cf406d816a0adc28a81ea80c703cc0ad81d080b3043c76a4057905201d482440559f0a08ac02a8f4c809f4b7c714802f08863e7c7d484af088a01040828197026a1d2402b8f85009e186c001805901ca3e6c22e83090c3e3eaa027c42b08863e7c7d484af020a065c09a87490f8a10547ce874b0ede06cc0688f9b060201643168fab04660f9c10683c507963d8c1cc856f119e013a02cc38d0005015e1bc804d1f56000c118892680ab3e14112822f04663d8c7b782b31f55013e1fe93650af20eda021c3f9132a12e475984a502d23ea407a89131c5203ec0768fa11cba53fc21893ef0e5e1d1c41b927d1d0d00ee1f283eb1f3e0e747ce4035942e286c4e485f300d900ce11e8062801f359c0e581910a82150c0078d43009e34bc0808033008201546e2803b01361d1438380430a7e00d421580c71b82110c6e58d1f00b2021c0f740358a82150c0078d43009e34bc080803300821c1c01a8dbd00860ff42af8d13010650cc68f40558086015c02a87951a3d015e02180551a3e03c40408dc100ae344c0078d43009e34bc0808033006a36f41fe80410a86150429f842b1b9612bc1e687c10f8e1f24383876f0e9a021441b8d590322068c6b38d7d1b7205a414c82bf008e43cc6ca4055801e350c019804f1a5e040402b8d13010237046e580df08660152040c0571a26003c6a1804f1a5e040401980351b7a01042a18541073a372c02c93e7094a020468f808303424462040c0351b7a015c68980431b96016407892aa80ab010402a4059801e350c0278d2f020200cc02180410856110c68f80df00ab020c0d0805480af00d46de80f70085013e01a8dbd009e014e24b927c809f37146b3804f1a26028401d8033001e350c02085430a82041404287070e8a027c04d404f806a36f4019804307fa003c6a180410a86150429e94391ab204146b3816103ee03d4952926f1b02087c040826703d900ce02180351b7a00c4019802f1a5e360468981f71acd010e6b380351b7a014c6e283ff1b86003c6a18041009e150c2a0816900ae356408280a51a2600bc07380850e0e1c1439b80591a3e03b4023821f00861c5c69783e3259227846e04059801e350c082819300b1010e2a08543001e350c02b8d59020a0294689802f0082021438387691b86039c01a8dbd00a637141ff804f00ea087c38b804307e23732052c0530916371202bc05726c2344a02bc0531b8a00d46de8057091e372423b800f1a860294697810102d20ffc6e18041009e150c29f80e7031202ac0918d1f0e6e03b444d8721008e0a6410f820b274236541f886ad1b99015e01a8dbd001e350c02b8dcb095e030202bc00f1a8600d46de80531b8a02946978dc3015e03042a0853f00ad02be01a8dbd00a637141ff800f1a86372c0d0878b1a3d029624b945c80a7359c6d68052813f065c6e540539ace370c01a8dbd001e350c020804f0a8615040298d2f013e1b0c24d820f2572356468980ff005e02143838745007604d204fcd671b86014c697800f1a86027c08280a1aad6356204fcdc31b9214c46b380531a5e05841f7800f1a8600ec9bc8477025d00ee007803b1a85016607180351b7a003c6a18041009e150c2a0870700aa1d14215842f026a370425291ca80a7014c6e540558a8615048d14053801e350c08083ef095614bc49240358a8214f401a80531b8a0fac0af83af076234bc23b80551b8610746898d531acd01560298dc5006a057c69781211acd00fe9df844d007d014e01a85410a7a01546978053076211dc23f8dc9006e144a029c0591b86100c6b3816901f6011c10f80551a5e0fb41f080531b9a37043b4837920a61d7c6d781991b0101662a0853d006a0fa41d7841d1a26122c6b340559ace14f42a0803500aa37341f683b108ee0ebc0b28d5328ba344c20e8dc327b23f940ab40558d62374201ac0351acd010e0078d430a8614fc0b282b512fa36bca098d94807f12b46da403b8956372a01ac7bb0ede00d4029803f08ee010c6e2847d1a5e0584967803b1ab1010e3dd876f00a61ee439387a7006a003c6a18041009e010c6e1805501ba03e407680f300be369468f8d1300b208a40568d951b02099c99540558086370c0b487bb0ede014c3da879d006a003c6a180551b824f8c6e540558f4e1eec0078d430082013c29f853d07f2244c10f805f01c603a468f8da5130a01546e6404382d21eec3b78053007e11dc3da879d0f6e003c6a1853f0a7a03ec2018047132a087c25285931b6a37346e0837912fa010a029c00f1a86) (ReplayFast.packedGroup 6 0x19cc2f38603260e104c7f284110a921b542c58259068d01461b78a0310f613ec4fd80b513fa133c34390d1140e17cc28b86e7059a217c22887bd0fe620d44fc860306fe27dc7e68a00809f376453c404b81b2180c2a940478a120a5a022c7090511010e025812a8077025c0384033836a467a018c5e901d5009e146826a803b138c2728046801b111415e82ed087d00260c681c680073c3c00e80271cba03847b780df1c52038c7d080dd00060024759800d1d0e03bca7f944b04fe165c0228821081d009e96f800300123acc0068e87029a38a407781cb032206ac76a8d5702c500760018fa3006600740298fa0803b009c0018fa300123acc0068e870202053407794ff01363c3c3a680fb008a1ffc00e84d4804f00cc0018fa31f5214bc7d0802707be0f940369432804f000c7d180331f5214bc7d080f11e1e00240778eb3001a3a1c0a680310082009c23b950f07fa17bc01d943327ea0e64385842b2bee3e7a013c0031f4600cc7d4852f1f42010c0788f0f001203bc759800d1d0e04040a680310082014421584431f3e01541e2841507323e741fe803b26ca013c38585e51daa1d0c013809a80ab000c00480ef1f463acc0068e87029a4cf2028c00d1d0e002475991ff25623b546ab81971471010e0018fa300663ea42978fa101e23c3c00480ef1d6600347438101029a00c4020819101361d143a48739003a434c01d950f0f5900ee1fe821f00aa059c0234033800600240778033003a000c7d180091d6600347438101124a3c3c0048eb31f5253fc0cb81a301da3b545a88f9a806700740018fa300123acc0068e87029a00c4020940b1f0a000c7d180091d660034743814d00aa3e74a8784d30fee1fe43a1873916360c4495d401d80063e8c0048eb3001a3a1c080814d00ba0fbc1f583f307ca00ec7d08f9d1f563e7c78783791f0a007409b874b0f3212dc4108316803b0024759830301a63d8a001c0091d6600347438101029a000c00e8ed500863c3c0198123092a355a019c0511f423ea40048eb3003a3b540cb8043005a3c3c0068e870e6e1cf43a18837095e145428b8f9f07f2015c0198a93205a2a82021c0091d663ea400e8ed5032e000c0288fa1001a3a1c080814d1e1e00e40918a3927261cdc39e84af0e561d0c7cf83f900ae3e1409983031f363d8c0d9814f0646397200ec01d0072003474380091d6601447d0801d00063ea478781ab1cba038c4368f9f07f206b47cd81910202053409193930e7a0c0402b8f84803b3c3c9da8fa9000601447d080091d6600347438e5d29fe038c4368431005a3e7c2968f0f1f4e05a482694f91c52484407c808327de010c396848f0e4a3e7405683e9083a0ecc44740039e1e36b402880091d660034743800307fe0fe47cf801d106e12bc7d4401d9f3a3e840048eb30e921f149f18fa8800711dc0288fa100123acc0068e870202053401880411e1e265425281350e961d243cc80571f0a00cc00e8f63029e000c074822f21a60f8c7cf93430085015e0048eb3001a3a1c0a680310082013435b80031f5603a41f888c080670024759800d1d0e053401880411f0a2084019800301d208bc869941507e23e7402d8faa80a3506478740278322002475991ff113611147d482bd03463e6a006cf0f00a23c3c013800d1daa03740768e5d00ae3e8c0048eb3032604147d480ef0862404404d40579e1e009c0798e2901da39740068ed500123acc7d48431250a4d047d34027a7323c3a006c0271f4e3c3c006816100123ea4296805700b203bc57181c901da53fa02ccf0f00ae01647148fa9004e3e9ca2e80091d66125c7ce83e901964ed472e4059811e517202bc0271f4e3ea4296800d0009009e0848f0f001a4afc7d18027000a014e2978fa8804f3c3c08492bf001203bc787945d09363e742c78e29083a1dd4006cf0f03963c3c029800d004e51749b08e2908ee00247598fa302a23e7425281ab1f52397402880df0a5e10c40bb4053801a3e740138fa307d600247598151094a3b540828fa9032e026c3a687ff09ae009c7d18fa91e1e14bc0284027804e3b54ab58f0e804f49f40b6802680a304847d0402788ce3512006c0531e1e00247598fa31f52130c1ce800d27661b0c7d08ed5032e1c62006c0091f523e8c2528f0f1d663e9c9ca8e29001a3b54a2e900504c900360cb818680133c3c3cb800d1d0e002401381a91daa0db46ab402780123a1c0ad81c701e6355c02c4009801200342528fa3004e3e841f78fa90a5e3a1c0878ed5020644bca87847727ea014402b87a880a33ea40138fa11f3e10b40068009035e06c419f84491f3628341a98a1e804f00340048fa301f6017c76a80271a1606440d7813f1cba4ae40438e87008a0554081803900a1009e090800d08ee017c76a80091f463a1c11f81550206018c091873b004d01b62218f9e804f017c76a815b220606440d780271cb9018e37d8d5680bf03ec0fe400da4da153c76a80091f463ea40d78e5d265a00347d080fb008a00e474381031f460554043819100a31d3c091404588ee543c1cf83fd08c64fd42034027810e02e2006c52f000900260ad80630012003409f9102801b002420188f5021e3b5403184bb097212940ad8fa9028206bc0d88e5d1f3601d40068e87257e41aa006ce5d010e064407d84031f3e046c0138003053e)) (q (ReplayFast.packedGroup 6 0x2762023c0990046179c13a8483049a0b4404c90d10002011c103836f14d1026601c8023816e072c05e80230002038c33987a30d2204ec04c91eb0a3a147c0f38a4717c232fc280946d023e02bc735832718c5038e00080bd23d6434406040b7839602f401180010ce621ec381803706de434405b84ed01c6030478d842906560e2a071c7a30d2201bc2ac832f0d720fec14040b79f860254868836f006e1c0c2f380b5039602f400080a7072203042858e731d9602dc08f816f068a2f0206ec51d1b4d03064b58bf8817b434401b802d01ba02f40e98001018214145608a910a36293455240c1868a072c01180010ee60cacabc80c101ce11b4136906b09f21b642e5871e81bb02f41a281d3005a00045508a791f8621ec57084fb023e2b3493a8c0b0de102f60e981cb005a008c00080dd0d9202f456b8fc306de2b8457c8aa105ce19c408f80e315d211b4348812d070a39aa05ec0dd00460004072802d01ba074c0e580230bf2146c376885d1fee0d8c36c80bd1e6903760168001157e2adc28d80dd151d039e40d90ba81cb2a4c2b08aa6817b00b40e9850500462a4430a80bc81bb293455140c18b8a1b7427a406983a60d842414023806e0d441ea801706a2082401184ed10f5008e339835104120cbc3d183d500023f249bb806909d6072c46280c1005a074c011881b06be3cd42808aa88183072c1a8836506ba30ec50d8c2b0a020302034cfc90ce60d44104832f0f460f5400084f10cae1b6433f868f00d20d941ae8c251876306c6158c43186a1474047406983960004011881b1e75008e32994828003104c43d80370dba000401186030da9008e209887b25fa008c01b86dd01ba072c07282fd00d21932072c41310f64bf401180370dba037436c91d8800321ec01b86db0db2008c0e592fd1fca400432c843b000206541048d2d1e3d00061a8887b006e400436c80231fca1b6c32c843b039635fc01192fd10f6144427d8001005a2a8454a9201152d03762f1838480d334b414888dc80a70e144a240238002021200bc2fd1a5a0d5c0ff40018826179c3018549000201a436a803680031c0c01b84130bce433402980dd070a008c301854903960d1c13b828504f6000437984cb1b1a13ac00b86a081bb104c2f386030a92014c37f860d23c20a2c0bf81db04920372029c03901ca120c8ce84130bce434424380e7090617ec30180b510f600dc381805306de13ec1a38285056e1e94a3d84cf0a2e1a0c22882cc81cf293c029836f14d219c451686c905ce4f0c0e182b681cb104cab185a91291038e28a87f081c31c0c01b85e70ce61a4403783cf084e1ae206fc36b28aa3fe440740dd868e0e041c382d70b0903661b2875281a7009400f858b009103468d48e4306563902065c383043a3bfa060d4a525be030486f81a31d49024e0de9017012501e603c83a6818f3b9c77681a51c7d030e0399076818356749bb8d86817f197419b84ed0a9102f62828501019d00ee30484130d3e1f6c01d83d3069902e620c802a8163145c90140af82de1c72056c0b9155e02bc61f80b1015a30ba057c0af017300e450a40af986e02c46178aaf182e140c8cc884b10aa3f6438880af1ea23102057c0b1185e147c86e9207015d02c661b80b1187e43446208a150a0e02e4557948110ba1c348cc8c168173434462080b1187e30dc3708c2908d2145c05c8c09263e305c07e8c208173434462080b1187e30dc50a86e1185211a428385170d063fd43aa816d0bf2400461040b19f86285443d8039155e305c61b851906de30f434384fb1852133c047869518421e0462040af987a43c461040ad986e02b46208191039619cc3d18291070a0c9c01b40ad8322079a055c6130c3a1522025d18b01e2170402540a5839a098c01540a189b20d7c17c409f890614ec1ad8a1a81370c9c2a8400982ce002204bc8510f7a1dec0e9408f88ca21041e184cf0fad021e428885f23b50166157950505524b6402c408580720142041c3a1077d002601c80088103059c42c407584ae4e0a038c513022d01b682a91ad02160cf2031d3131bb5017e276814a80bb3c5ca468f1a80b317a414a405583d2525a028c05100aa21ec5024055a1a2281c05a804700aa014480289fd13ee140c02c4051808e434450384fb00a2281405a805500b601644fe405b8cee180c20986911fca18ec26e813b12e625dc2c585e50b42152404b82eb06a9016623490d1140e011c28b805914061a3c374890307a6154410181df05c60cb40e990d1140e27cc7d88c85224e0c2a02cd0d1140e145c34180470be643743aa885d13ea1c342d6882b138d011e0238a0510f601462888050808f01644fe89f921a2281c36389f70816177c02380b51402140c29e8667114e02a442988550162401c38889f50906481c18f40478bbe434450385f9008e1a4489f80b509ba0ea428d85030ab210841e087cb0fa64c9202cc9f921a2281c05a908710c221743e7870d13ee177c28188a70842213450040578692000a02ac603016a27ec33484ff008e27f426786830a2e4774209901508a227dc8e78a010bca1524035814303b209cca26404780a227ec023914113f1011e05a8a0513ee011c1d483ab227e2802028c6730e060144348803700de1ae42c6917b140227ec05a805313f231cc4fb40538e061a4401b806f22f6) (ReplayFast.packedGroup 6 0xb4c82a86b509de0d3c00486b306d252ec38085af00020fcc0c690490076528423d834f0056086c0f1827d050e031c6b68b3d04620d9c394808e805717fc3ac402980020d2400f402780020d22004c001003e0d243548023003e1a7435486b5004e0b4c32b833103a613bc004802d09fa14aa013c029217e000400f802920be0634015869d0d6a1acc0168da1004e118c27b8056804f000412e860526fa16b42dc85d70bca009c01e803715b22a5c573877514e6004c572403d8002218442e913b0e1a1b4c53b8acb153e2bcc5b08ade806f1a0c28b8c8521ba2aa455280ad09622ac2015c69d00ce1542014c701006d009e0008ae11542013c57d40258002561a010cd311e15007e38086b5031a007c0128021258a0712012d05f031a46cc30c824308be01340ae81c5082e104c27684ef072a045a010c01f031a00fc35a86b3004205ec82a91bb1e260c845bc8f0d1d3a3b9478382711e1632ec1188041095653a2010c1c5003f1a7401086a90d6600fc380804908ea197c00f802519a6034a012c5730b16009482f86190c4a01342a480b90826024a00fc01f031a02ca010c18d007e1acc0148605004e0084015958f209500ae01e802700521814024905f0e021ad401591b30c4a013402c815d0a9216e427684ef022e4b041d1402ba47e181401f8143258e0b141008239043200aa02cd05f031a0c6402688cb01423bfa01ec027004200a4302905f031a00fc380869d0d6a0e14a62803d0c4a013415582d7263a01649d586e92056156408b84ed012500f63808385004e01240148605007e1acc669943f028608040158661059206dc27c402b80021c0434e86a90d6a17440f193f102ce006408b4027809200a4302905f007e1c0434e86b305e6197c2a8808308e6026489f802b0a924d643128027070a53140669107058e240c9984027a21203340448017004d00a6024905f007e1c0434e86a90d6a1acc1c1821d1f223e647c983ef00ca3dac074823100520bcc32f85d108e619b4758804102a200f4a1f8143077207e40b58f8c807b180c2ff82d9220e3d7c7c78571031e1652014cf991f22417c0c68029004200f403086030bfe035c10d83d91cb23d7c03c8f8f085e2d1a030c14320960ee41008026807b00847cc8f6b04623e440748f9307de417c0c682670bd250fc34b828f03e617fc06b808100c2411c01e831306423a0c03c84d080cb1c041c1821d20be013477f4049831a00fc3598ccb04860194024825509c1019601f86b3199646cc0ae905f009a1c0434e86a90b16032c2e985c705560ab40dd80171dfd0126121818d05e6197c23982590056097c170403f8e021a7435486b50c2e188c03b8549031a01940368049007e05d478981172b86172201fc0490c2e188c038807700da0644354869d00ca19b42a4862f0e021ad4359807d08d211d4239808d03ba096c1db93d3070608747c68f991f263ac47af8ed31f1e15c4082803e811b096401581f904be023403583b707060874013407d80ee13e2024c6170c4601dc036854902f6098c130804880db1c04668807d00021ad4032870119a2045c27d86a90d3a19b4311861700ee1524317830d0a9617041318261009607e41c4821500d6556403c802b08e6197c1718339060a29ec5438a6d117e2a22032c18d0c46185c03b85490e021a7435487a303c201b46688065094e01f600b817880db3f8c840807d0381019666881e101720194178833900da46e405740b985e60e140858115022202be18280ae80ef01c4209818d08c501c634e87010d6a0fdc2ac86b50d521a7403b807b07fa000421c81d1102201c2057c8cb03a5029e0c880dc81330e9423a80b8811f36b474f405780020d3a01dc5571755001658c90d100022c7c02b8001164200ec0028b0f163e023c4258fd920524bb2002c00100762c3c0028b1708da2c8458f851b1626400c87884fb040a2c7201dc005162e11b4590803b0a3e146c538931f162500ee0008b1f0076217438689c90a722c0a01dc001000a2c5c5908b1f21ba2c748788b1301fa2c42002c4a5139200045908b1f162e141c0028b13210e2174386808e800b000458f80050cd62c0a002c001163e2c842838b1700762c540028001163e141c28b86831622177c06c9230800b00040028b1e807700042098b1f0a0e145c3418669099e477404385330fe6180c22885a32065001623490d1162e023c4258fd91642001428b90870d9643743418b130bf62c743758afd00760d44a6286270651023e41591991621015e28389c8808f000402b403787120822011c15d0b9d003600682c08003008c339803700021e8c03780e12505000604c80470636008c0008039042d0006023808f013221ec27d83592402011c047809900023f0c43d84fb014e02bc0118039147902be28d85f908aa0e6a053c87b09f63f0c04c804706b2023c06792010ee902662f3808f008e008c0008099015e05ec13a848300a2515c7e18703006e0dbc05380bd2bae282c5078a0d1186284205ec9d11396273c46189cc815f026404780470046000450f8a1d1f8600dc51088c3015e085a05bc505203d011e023808f804600e405a40479f86026486880230002291c5278a3b008e286c01b836f14d21a2404782b7015f11b4348806f01c21312047c0b1011d011e04c90d114360264868804728ae))) (q (q (ReplayFast.packedGroup 6 0x444258fd9005a005c28b8c851545004601e802d002e466c008403f807a2b343ba86e1019d005e868801706a600f401f95a50f562af480c8aa0802f00fc18d803d151a0b9c0208017156a192c3fa85b515561a040408ab109ba25cc87883dc80830c6c3808046807f00f4020803f0c8218f418d8017289e51ac42586d30172074a020c03d0cd6199c0e78a9a807f00f43358aa0807b01dc01e830f009a0d7c0169527149a010428b851b00f243c403e402582f60092015c0991f5e00fa002c005005502160d1808481af064416740d58d2219dc24480ae8183124408e40a1872e18ea04ec17b0105026e06089668127154481a404da1a2013203cca93154e00b403c830f03a614e442b871307260d441af93e915ad023634693e90e02026c00140878c760206041802d011e01d442b871310aa1d5c4258fd902da074c0c5808106be574c80c9573153a43c454940819552047c5464075a536488454a40618bbe140c6dd4005a1a2007c5a58b0906ea001200fc00514de0c3c0e580571de2007c001405b8656000a02cc039001d014ea1e8074806b072c784401d8cd60352007c047016a1c0402d80a100b200740078a1b141a146c06b8050801f016402d800f12b60142007c05b008e1c0402c800f003a00d4049848300a6212c81490e70b66011c380809309060164007801d006a014c42987cf148e28ec05a808d204a027403040538dea29940359047004e0a4a01ac0a1016a016c01a80870a06272c127826f21f2219451d9101213e146c521401d801e016402387010126120c050805b003a020401a808709f6014c209900528de42f2043c5b1252e276200ec0470e02024c00e8482801f011c38080930906167400784f70bd21814043401d84a61a5a007c903008e1c0404984830dd2084c10182110b3a016430280a100b6003c4ec8a1b049e17848a694d505d21e843cf86650c7a199c33487790f1e0c1c5328a4f061a44fc8078325003a137423091ca801f0204007805b01b2272432582a10bc228349278b2f0c92014206cc0b50b6213ec28189cb01be147c0fd81d280b3011c38080a100b60124036868505d216ec3c780590dd2080caec805080b301b402387010092024c241805b00b217cc83e9555049601c401382d70bd20a3c82382928127016c128809300b603648b190f910ae21948538a3b011a466206cc05b14361b342ef8a0a8127012403685fb20f9021e3058061804e48fa02dc0b500b64344516405b80c2016c50f406180c228742ef80930a0617e428d86e710c221743e7870d0842229c1d4913f144d016e04380d900b60ada06cc0d910963f64043846901261b9428b86cb21ba1bac2fd843509061ba4481821307a6367419681d281b301848cd8a1c8127021c3b6867f0d061a0415b843509ba167405740878022288406c82b70a2e1ccc03086690126021c3f990330782477480a84511eca4c6c50f40d98e6603644258fd9007640142428a1e81b3288403095370021035e40b885d18be43ac7fd40cb819613d206ad1911ffe272a03fc07f23520d0a069c0570005033630285e9054e182c1c34037943601442f480491476177c16b860504ae19ac01b86cf10a21e1c94f81e52a72182c2ce84f6806f17a412b80cd0b7200da066c8230f2620743c28a690d1201240d38351019a080c8a48050819b22ec0f288f100a100de5348689148e17d402480cd00a20b941878a3b0bbe00da066c2d70c0a17a412b8203208e15d4a9c858d0c1613da01bc66b117607945cc82f680232ffc8688c5506be00dc0668c4f00221bd479f884b086a3f648788c850eea145c62640cda1a2315401b8bbb0cd601ac0f2929f0f061e1c7ec88510d9e16ac9264011943a311c0088435189a434462a80370a36141c86e885d0e1a48845dd40118b3a434462a80110d0a434462a8a1d188e00dc2fc89030782313428d85070dce3f1c4308b230fb216bc27b8409236900468688c5500220dcc62385f90d0a00dc2ff8c4d2106217438680cd019e19a427f8c7b234a313cae68b22819b16748688c5500220dcc3428c470bf200dc626908310ba1c340698c4f019a47da069c5ff0bca19f4a9d856725b23e1c2c340cd8a0e2872057c6bf00121ae2053c2e529a502160d08e4280ff09748fa4029814e02d2011c0af1b0604a2004c49d003e00a400480cd00fe063423684752a920d44011866128fe005401c8057010a120c06994c909ea106423c40d388da13ec27485ad0eb217c42ff80c70cd61b44429884b21ea3f6416e840c819b002401483970cbd00060008d648033000400c40cb800235e2063c0010a6d02f600082da8173000421240b380020dc2057c0011269026600086a4812700046d1408f80023682046c00106f902260008d8a81070004aa6408180020d2a03ec00115cd01e60008ad480ef000455940718002275a036c001143101960008a5680c3000451540598002299a027c001148901360008afa80930004535404180022bda01fc001174d00f60008a9e8077000428940378002314a015c0011691008e0008d1480131aa434e8029003e00ac1938551004600240e580010656222428984f5299210640c680d480570004014801f0d3a1aa4104834f0cae13bc0c6802b0b5e46fa015c001003e00a40c6904904120cbc198869d0d52067c32b846d0d46) (ReplayFast.packedGroup 6 0x4c19580051e1604ec08b841b004d001600680070026042400484bd24560d041958389057e4b7c19a801b09d6005405f803b0d32526c0c28623093627541388315000a3c2c5bc809b1c223c147ea842b1a4200bc22c4013800e0cdc19a832b001a004c96f834105123c2c27684fd0156006401d869b0d22032404d892f0901004e0038337066a0cac006801b00263c2c27684fd25220064134809a8027001c195835100020114a54808b0186412a006c00700b60004003800d0026015a006c001000e034c00691fb045a46a4008865b0caa001c8b29076801f003c86f40158d4e1a6c086855a8027007c43340078072001a007d59d0346004a005c05100164344024800f000202d428f8020801f003c00a805700a20074241817b29b5007600590d10092005403895d700d90056007800b21a201242d6804f016a146c00e80230029007600590d1009216b40278065210e217c3c7801d0f360144241806d1156031a00ec0b50016434402485ad009e146c00ac1cb1e76006c003400b802a002c05a8029001e00740128a3f0bf2146c59786e710ba1c348cd8774803b02d40058517001e009400e884b1fb2421c29a401d805602d400e8050805702d400585170d06003c372879b013e1bac42f885d0f1e1c3405a800b0052003c028866b23221e6c24180250dea282c51a88b10a4228da014c015001e008e050809c802b002c00080b50396147c00a80571e1500560058001001e01441ba866b016a099c2d68a0d0152282a005c02321a2002c007803700d2120c12b80010d2e291c05d81cb01a2001a005c0510cd6003c011800b002a286c01488510f0e4a7c05381e5023601aca978977007500a600780b5002a014433591911475008e868805113b219ac05a801d10a21e1c0118a6500d60794a4b402390a21e1c02a400b80a2003c2f4801514b202d4014800b14d2008c481400b801e00542f48029148e00dc241800b143500a6243800e80470f0400780370906296452391cb016217f489f8a650dea214c3ec9325147500362f48253019a0b5c153873f001a1884abe4011802242a2010ca4d00d9005e311804a800f032c016801708da001ca4d4017800e072c015802d0052104c00080171112353401080bd19a61a6423484e90a56008a016c00300ce072c2098007005a000401588890d36024c8c1402d800e25cc041402b8056001e0038002805735fc00040298826462c0144007838a00b408980b309e60304088922b0826172c00086770c7600642e784a124da1a3403d887325de035c04d850b016a31440158699000e09f4a1f402da456104c0a4912b01aa020a015c057038900a60008873220622240a088730002440c44481470106044431d4027a006026a008c011010a3a7a00dc027003e072c19587010002095c34b802900de07d400d402984ae1a5c013801f03960cac380800100524df400d40298012009c0e5832b005200ac3178d328057009c0e5800902fa0cac01485e90056017c30c8d328057009c0e5922b003e0cac88580290e0200045678f350a56022405a809500560ddc74440278396009a014c1cb0e02095c013801f005a0a0c01481d6805b009c1978701006600c4a1c802c8067009c00f870104ae00cc27e802989da1a5c0008029013604ec1c74033865e1c0401680318b96180c04d8fcf0d220062016c32f0eb250fc2778698803f0cac19785e904ae012c96f801f0b9600b434b91a8805b0b5c1c39581028641ba013c02725be48fc02940278e02000416f80310711007e12b86790b5e01fa00dc19101361f440c8809b1e35005e0ca81bf0001000e02c81cb002e009c02c800300020b7c01982fa802f016486883848027364c7524011810a06947174003804e00440018f0b002305640074003801e01640008d311a124cdc96f88ca8003005c00d801f000600040088ab88007007c00d8003007a00b454a86e1152d000601e802d03a614e442a87110006000400f801b002600ec01f8035016e015c2d68078803f006c0098003007a00b45508ae115d2025c94d401b807a00b4009800301022b8494d88510f0e2df2009c701008e00f438081cf0c02000c016909b21961e0403c808f00ea214c42888550ef21c4400d8013003e127c18e401b807a000c016808f00ea21543888a95152e3d9454840138026006c56e91791505006e01e86c51eca119400d4013807a1dd4572801315b1000e02087010006009c046804183a60104026803d005a0d7c33b850700ee01f40438a9d0d1e02bc54884cd09ba018428b8a96810f0104026803d005a574c42e870d23362a4203ec03d0b3a168454e8f3f153501de92d9220809b005c551804100ee179489f83b5075200f40168aa50bbe466c281885310961f3c7ec8421009a01e417782f1014901de02080ad00ee137401e86f510963f64026865b10aa1c44429913b151a19dc01680af03a62a942c680b7249601e42d6801e80ef00f405686f510963f64020802d15561a0c36590870a2e1bac84685f300f20d4453e8ab10b5a104c062825d1206072c552887701a6015c27e8f00809b00f4016808715561b2c2f98ab10d1e1542020cab5007a2a84335830f00822bd437a88510f0e4a7c19981e5007a45441a8948322164b7c1c3404195420c3c172803d0cd600b403581e5159a0bdc7eb91908023)) (q (ReplayFast.packedGroup 2 0x342e2861d002212cc8dd90ab29b22dc4348801909e100460038001000a003400d805705f50026002800d000e000491580130022002400e801509da007c00b8d1d06f60e3402e401f800e50f431282b8803b001c002800d003651bc021805700c5004e000813d01450016009922b000e0cac00094a9000e) (q (ReplayFast.packedGroup 1 0x260048005001a000496f80110026003c00b8007012213ac276801f0b82036c30185490c6a0ce434c4013800e41dc237807304ba16e4a244011800e) (ReplayFast.packedGroup 0 0x58003000e05ec0ac90d100060014006800700360004004805705bd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29392 : (runProg 6 (evenMask 217) (s29392,get4 s29392 0) p29392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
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
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h64 h78 h90 h91 h96 h102 h109 h111 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s29392 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3753,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z916 u90 90),(R (R Z4793 u78 78) u90 90),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u68 Z1860 68),(R Z5420 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R (R Z6706 u64 64) u111 111),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z175,(R (R Z4002 u78 78) u102 102),Z175,Z175⟩,⟨Z1115,Z4926,Z1115,Z1115⟩,⟨Z2156,Z5572,Z2156,Z2156⟩,⟨(R u57 Z3010 57),(R Z7117 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4270 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1347,Z5072,Z1347,Z1347⟩,⟨Z2361,(R Z5842 u112 112),Z2361,Z2361⟩,⟨(R u124 (R u120 Z3295 120) 124),(R (R Z7445 u16 16) u30 30),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R Z646 u78 78),Z4620,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5249 u102 102),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2658,(R Z6361 u30 30),Z2658,Z2658⟩,⟨Z3550,(R Z7688 u30 30),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3789,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z973 4),(R Z4816 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1945,(R Z5458 u91 91),Z1945,Z1945⟩,⟨(R u120 Z2898 120),(R Z6796 u30 30),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z237,Z4056,Z237,Z237⟩,⟨Z1143,(R Z4951 u90 90),Z1143,Z1143⟩,⟨Z2186,(R Z5671 u102 102),Z2186,Z2186⟩,⟨(R u124 Z3087 124),(R Z7195 u16 16),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z461,(R Z4349 u91 91),Z461,Z461⟩,⟨(R Z1471 u30 30),(R Z5101 u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2418,Z6066,Z2418,Z2418⟩,⟨Z3359,(R (R Z7467 u16 16) u64 64),Z3359,Z3359⟩⟩,⟨⟨Z723,Z4706,Z723,Z723⟩,⟨(R u65 Z1694 65),Z5284,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u124 (R u120 Z2703 120) 124),(R Z6446 u64 64),(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩,⟨Z3594,(R (R Z7758 u30 30) u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3841,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z4852 u78 78) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2009,(R Z5498 u91 91),Z2009,Z2009⟩,⟨(R u57 Z2918 57),(R (R Z6936 u16 16) u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z304,(R Z4126 u90 90),Z304,Z304⟩,⟨Z1175,(R Z4991 u102 102),Z1175,Z1175⟩,⟨(R Z2236 u111 111),(R Z5718 u112 112),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u124 Z3103 124),(R Z7298 u16 16),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4488 u102 102) u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1498 u125 125),(R Z5158 u112 112),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6190,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3420,(R Z7511 u64 64),Z3420,Z3420⟩⟩,⟨⟨(R Z755 u111 111),(R Z4749 u78 78),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1765,(R (R Z5333 u90 90) u112 112),Z1765,Z1765⟩,⟨(R u117 Z2737 117),(R Z6541 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3644,(R Z7837 u111 111),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3884,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u117 Z1067 117),(R (R Z4888 u78 78) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u120 Z2066 120),Z5540,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2944 121),(R Z7008 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4196 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1229 u96 96),Z5020,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u124 Z2278 124),Z5759,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3206 u125 125),(R (R Z7420 u16 16) u111 111),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R u68 Z583 68),Z4551,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1561 32),(R Z5208 u91 91),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2605,(R Z6298 u16 16),Z2605,Z2605⟩,⟨Z3491,(R Z7595 u30 30),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4772 u78 78) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1822 4),(R Z5372 u90 90),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2762 53),Z6614,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3759,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z938,(R (R Z4799 u78 78) u91 91),Z938,Z938⟩,⟨Z1871,(R Z5425 u91 91),Z1871,Z1871⟩,⟨(R u117 Z2844 117),(R Z6738 u30 30),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4010 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1120,Z4935,Z1120,Z1120⟩,⟨Z2162,Z5586,Z2162,Z2162⟩,⟨(R u57 Z3014 57),(R Z7142 u111 111),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4286 u90 90) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1364,(R (R Z5081 u90 90) u112 112),Z1364,Z1364⟩,⟨Z2365,Z5856,Z2365,Z2365⟩,⟨Z3325,(R (R Z7449 u16 16) u30 30),Z3325,Z3325⟩⟩,⟨⟨Z670,(R Z4666 u112 112),Z670,Z670⟩,⟨(R (R Z1604 u91 91) u96 96),Z5258,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2663,Z6374,Z2663,Z2663⟩,⟨Z3568,(R (R Z7731 u64 64) u111 111),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3795,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z982 4),(R Z4821 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1950,(R Z5467 u91 91),Z1950,Z1950⟩,⟨(R u120 Z2902 120),(R (R Z6847 u30 30) u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z249,Z4084,Z249,Z249⟩,⟨Z1156,(R Z4956 u91 91),Z1156,Z1156⟩,⟨Z2194,(R (R Z5687 u102 102) u112 112),Z2194,Z2194⟩,⟨(R u124 Z3091 124),(R Z7200 u16 16),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4366 u91 91),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1475,Z5113,Z1475,Z1475⟩,⟨(R Z2423 u45 45),(R Z6110 u16 16),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3376,(R Z7475 u16 16),Z3376,Z3376⟩⟩,⟨⟨Z732,(R Z4733 u78 78),Z732,Z732⟩,⟨Z1712,(R Z5297 u112 112),Z1712,Z1712⟩,⟨(R u124 (R u120 Z2710 120) 124),Z6462,(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩,⟨Z3614,(R (R (R Z7767 u30 30) u64 64) u111 111),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3868,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1018,(R Z4859 u78 78),Z1018,Z1018⟩,⟨(R Z2025 u111 111),(R Z5522 u102 102),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2927 57),(R Z6941 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z316,Z4150,Z316,Z316⟩,⟨Z1179,(R Z4996 u102 102),Z1179,Z1179⟩,⟨(R Z2240 u111 111),Z5724,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7303 u16 16),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4510 u102 102),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z5176 u112 112),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6202,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3427,(R Z7522 u30 30),Z3427,Z3427⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z4753 u78 78) u91 91),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1789,(R (R Z5352 u90 90) u102 102),Z1789,Z1789⟩,⟨(R u117 Z2742 117),(R Z6553 u30 30),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3974 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1082,(R Z4897 u78 78),Z1082,Z1082⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5546,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u57 Z2952 57),(R (R Z7072 u16 16) u30 30),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4214,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1248 57),Z5028,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u109 Z2326 109),(R Z5772 u112 112),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3233 u64 64),(R Z7428 u16 16),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4564 u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1565,(R Z5213 u91 91),Z1565,Z1565⟩,⟨Z2609,(R (R Z6310 u16 16) u30 30),Z2609,Z2609⟩,⟨Z3500,(R Z7642 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z882,(R (R Z4777 u78 78) u112 112),Z882,Z882⟩,⟨(R u4 Z1831 4),(R Z5384 u90 90),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6630,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z950,(R (R Z4804 u78 78) u91 91),Z950,Z950⟩,⟨(R u117 Z1909 117),(R (R Z5444 u91 91) u102 102),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2848 117),(R (R Z6783 u16 16) u30 30),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4024 u78 78) u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1125,(R (R Z4940 u90 90) u102 102),Z1125,Z1125⟩,⟨Z2174,(R Z5658 u102 102),Z2174,Z2174⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7173 u16 16),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4310 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1396,(R (R Z5090 u91 91) u102 102),Z1396,Z1396⟩,⟨(R u109 Z2380 109),(R Z5970 u16 16),(R u109 Z2380 109),(R u109 Z2380 109)⟩,⟨Z3337,(R Z7453 u16 16),Z3337,Z3337⟩⟩,⟨⟨Z705,Z4673,Z705,Z705⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5266,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R Z2689 u56 56),(R Z6398 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3577,(R Z7735 u30 30),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3801,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z4840 u78 78) u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1986,(R Z5476 u91 91),Z1986,Z1986⟩,⟨(R u120 Z2906 120),(R Z6907 u30 30),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4094 u112 112),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1161,(R Z4961 u91 91),Z1161,Z1161⟩,⟨Z2210,(R Z5697 u102 102),Z2210,Z2210⟩,⟨(R u124 Z3095 124),(R Z7248 u30 30),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z512,(R Z4394 u112 112),Z512,Z512⟩,⟨Z1481,(R Z5136 u102 102),Z1481,Z1481⟩,⟨Z2465,(R Z6130 u30 30),Z2465,Z2465⟩,⟨Z3386,(R (R Z7480 u16 16) u111 111),Z3386,Z3386⟩⟩,⟨⟨Z737,(R Z4737 u78 78),Z737,Z737⟩,⟨Z1736,(R (R (R Z5315 u90 90) u91 91) u102 102),Z1736,Z1736⟩,⟨(R u53 Z2724 53),(R Z6494 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3619,(R Z7791 u111 111),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3876,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u53 Z1038 53),(R (R Z4869 u78 78) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2030,(R Z5527 u102 102),Z2030,Z2030⟩,⟨(R u121 Z2932 121),(R (R Z6945 u16 16) u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z327,Z4172,Z327,Z327⟩,⟨(R u32 Z1184 32),Z5003,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2255,(R Z5737 u112 112),Z2255,Z2255⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7342 u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4518,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1553,Z5186,Z1553,Z1553⟩,⟨Z2576,(R Z6234 u16 16),Z2576,Z2576⟩,⟨Z3445,(R (R Z7565 u64 64) u111 111),Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4759 u78 78),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1802,(R (R Z5357 u90 90) u102 102),Z1802,Z1802⟩,⟨(R u117 Z2748 117),(R (R Z6565 u30 30) u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3982 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1101 u30 30),(R Z4906 u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2125 121),Z5553,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2956 57),(R Z7078 u16 16),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4233,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1280 121),(R Z5041 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z5788,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3244,(R (R Z7434 u16 16) u30 30),Z3244,Z3244⟩⟩,⟨⟨(R Z621 u45 45),Z4582,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1569,(R Z5223 u102 102),Z1569,Z1569⟩,⟨Z2623,(R Z6326 u16 16),Z2623,Z2623⟩,⟨Z3506,(R Z7659 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z890,(R Z4783 u78 78),Z890,Z890⟩,⟨(R u4 Z1837 4),(R (R Z5397 u90 90) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2806,(R Z6662 u111 111),Z2806,Z2806⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3780,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z967 u91 91),(R (R Z4811 u78 78) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R Z5452 u91 91) u102 102),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u120 Z2894 120),(R Z6788 u16 16),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4044 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1129,(R (R Z4945 u90 90) u112 112),Z1129,Z1129⟩,⟨Z2179,(R (R Z5665 u102 102) u112 112),Z2179,Z2179⟩,⟨(R u124 Z3083 124),(R Z7190 u16 16),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z436,(R Z4334 u91 91),Z436,Z436⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R Z5095 u91 91) u112 112),(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨Z2408,(R Z6026 u64 64),Z2408,Z2408⟩,⟨Z3352,(R Z7457 u16 16),Z3352,Z3352⟩⟩,⟨⟨Z719,Z4691,Z719,Z719⟩,⟨Z1659,Z5275,Z1659,Z1659⟩,⟨(R u120 Z2693 120),Z6414,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3586,(R Z7739 u30 30),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3830,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z4847 u78 78) u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2002,(R (R Z5492 u91 91) u112 112),Z2002,Z2002⟩,⟨(R u120 Z2910 120),Z6923,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z281,Z4116,Z281,Z281⟩,⟨Z1165,Z4970,Z1165,Z1165⟩,⟨Z2224,(R Z5710 u112 112),Z2224,Z2224⟩,⟨(R u124 Z3099 124),(R Z7269 u111 111),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z518,Z4414,Z518,Z518⟩,⟨Z1490,Z5147,Z1490,Z1490⟩,⟨(R (R Z2479 u16 16) u64 64),Z6162,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3413,(R (R Z7486 u16 16) u111 111),Z3413,Z3413⟩⟩,⟨⟨Z748,(R Z4742 u78 78),Z748,Z748⟩,⟨(R Z1761 u102 102),(R (R Z5326 u90 90) u91 91),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2729 53),(R Z6533 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3635,Z7806,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3880,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1059 117),(R Z4875 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2053 u56 56),Z5533,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2937 121),(R Z6992 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z332,Z4186,Z332,Z332⟩,⟨(R u120 Z1215 120),Z5012,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R Z2268 u60 60),Z5746,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3200,(R Z7369 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u68 Z574 68),Z4530,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1557 32),(R (R Z5196 u90 90) u102 102),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2598,(R Z6253 u30 30),Z2598,Z2598⟩,⟨Z3458,(R Z7577 u64 64),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z843 65),(R Z4767 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,(R Z5363 u90 90),Z1814,Z1814⟩,⟨(R u53 Z2758 53),(R Z6598 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z3988 u78 78) u90 90),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1108,Z4920,Z1108,Z1108⟩,⟨Z2145,(R Z5566 u112 112),Z2145,Z2145⟩,⟨(R u121 Z2977 121),(R Z7085 u30 30),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4252,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1311 u30 30),Z5050,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R Z5801 u112 112),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨(R (R Z3261 u111 111) u125 125),(R Z7440 u16 16),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨(R u109 Z640 109),(R Z4596 u112 112),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨Z1593,Z5230,Z1593,Z1593⟩,⟨Z2645,(R Z6342 u16 16),Z2645,Z2645⟩,⟨Z3531,(R Z7681 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z4788 u78 78) u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u68 Z1853 68),(R Z5407 u90 90),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2820 53),(R Z6678 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3754,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z917,(R (R Z4794 u78 78) u90 90),Z917,Z917⟩,⟨(R u68 Z1862 68),(R Z5421 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6710 u64 64),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4004 u78 78) u102 102),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1116,Z4927,Z1116,Z1116⟩,⟨Z2157,Z5576,Z2157,Z2157⟩,⟨(R u57 Z3011 57),(R Z7128 u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4274 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1349,(R (R Z5073 u90 90) u91 91),Z1349,Z1349⟩,⟨Z2362,(R Z5845 u112 112),Z2362,Z2362⟩,⟨(R u124 (R u120 Z3301 120) 124),(R (R Z7446 u16 16) u30 30),(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨Z657,(R Z4652 u112 112),Z657,Z657⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5251 u102 102) u112 112),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2660,(R Z6362 u30 30),Z2660,Z2660⟩,⟨Z3563,(R Z7695 u30 30),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3792,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z976 4),(R Z4817 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1946,(R Z5462 u91 91),Z1946,Z1946⟩,⟨(R u120 Z2899 120),(R Z6828 u64 64),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z242,(R Z4060 u90 90),Z242,Z242⟩,⟨Z1146,(R Z4952 u91 91),Z1146,Z1146⟩,⟨Z2187,(R (R Z5673 u102 102) u112 112),Z2187,Z2187⟩,⟨(R u124 Z3088 124),(R Z7197 u16 16),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z462,(R Z4350 u91 91),Z462,Z462⟩,⟨(R Z1472 u30 30),(R Z5103 u102 102),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2419,Z6070,Z2419,Z2419⟩,⟨Z3372,(R Z7468 u16 16),Z3372,Z3372⟩⟩,⟨⟨Z724,Z4708,Z724,Z724⟩,⟨(R u65 Z1700 65),(R Z5292 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u124 Z2706 124),Z6450,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3595,(R (R Z7762 u30 30) u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3854,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4854 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2010,(R Z5502 u91 91),Z2010,Z2010⟩,⟨(R u57 Z2920 57),(R Z6937 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z306,(R Z4130 u91 91),Z306,Z306⟩,⟨Z1176,(R Z4992 u102 102),Z1176,Z1176⟩,⟨(R Z2237 u111 111),Z5719,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u124 Z3104 124),(R Z7299 u16 16),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z541,(R Z4490 u102 102),Z541,Z541⟩,⟨(R Z1499 u125 125),Z5163,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6193 u30 30),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3422,Z7514,Z3422,Z3422⟩⟩,⟨⟨(R Z756 u111 111),(R Z4750 u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1782,(R Z5335 u90 90),Z1782,Z1782⟩,⟨(R u117 Z2738 117),(R Z6545 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3645,(R Z7843 u111 111),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3885,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1069 117),(R Z4889 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z2078 u102 102) u112 112),Z5541,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z7038 u16 16),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u4 Z341 4),Z4198,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1235,(R Z5022 u112 112),Z1235,Z1235⟩,⟨(R u124 Z2282 124),Z5760,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R Z3207 u125 125),(R (R Z7422 u16 16) u64 64),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R u68 Z586 68),Z4552,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1562 32),(R (R Z5210 u91 91) u102 102),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2606,(R Z6302 u16 16),Z2606,Z2606⟩,⟨Z3493,(R (R Z7596 u30 30) u64 64),Z3493,Z3493⟩⟩,⟨⟨Z859,(R Z4773 u78 78),Z859,Z859⟩,⟨(R u4 Z1825 4),(R (R Z5375 u90 90) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2763 53),(R Z6618 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3760,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z940,(R (R (R Z4801 u78 78) u91 91) u102 102),Z940,Z940⟩,⟨(R u53 Z1874 53),(R Z5426 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2845 117),(R Z6749 u16 16),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4014 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1122,Z4936,Z1122,Z1122⟩,⟨Z2164,(R Z5653 u102 102),Z2164,Z2164⟩,⟨(R u57 Z3015 57),Z7148,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4290 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1367,(R Z5082 u90 90),Z1367,Z1367⟩,⟨Z2366,Z5862,Z2366,Z2366⟩,⟨Z3327,(R (R (R Z7450 u16 16) u30 30) u111 111),Z3327,Z3327⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z4668 u112 112),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R Z1605 u91 91),Z5259,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2665,Z6382,Z2665,Z2665⟩,⟨Z3570,(R Z7732 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3797,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z984 4),(R Z4824 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1977,(R Z5472 u91 91),Z1977,Z1977⟩,⟨(R u120 Z2903 120),(R Z6886 u16 16),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z250,Z4086,Z250,Z250⟩,⟨Z1157,(R Z4957 u91 91),Z1157,Z1157⟩,⟨Z2196,(R (R Z5688 u102 102) u112 112),Z2196,Z2196⟩,⟨(R u124 Z3092 124),(R (R Z7201 u16 16) u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4368 u91 91),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1476,(R Z5128 u102 102),Z1476,Z1476⟩,⟨Z2455,Z6114,Z2455,Z2455⟩,⟨Z3382,(R (R Z7476 u16 16) u111 111),Z3382,Z3382⟩⟩,⟨⟨Z733,(R Z4734 u78 78),Z733,Z733⟩,⟨Z1729,Z5302,Z1729,Z1729⟩,⟨(R u53 Z2721 53),Z6486,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3615,(R (R Z7768 u30 30) u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3873,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,(R (R Z4861 u78 78) u112 112),Z1023,Z1023⟩,⟨(R Z2027 u111 111),(R Z5523 u102 102),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2928 57),(R Z6942 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z317,Z4166,Z317,Z317⟩,⟨Z1180,(R Z5000 u102 102),Z1180,Z1180⟩,⟨(R Z2241 u111 111),(R Z5732 u112 112),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3158,(R (R Z7304 u16 16) u111 111),Z3158,Z3158⟩⟩,⟨⟨Z546,(R Z4511 u102 102),Z546,Z546⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5177 u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6206,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3428,(R (R Z7528 u30 30) u111 111),Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z4756 u78 78) u102 102),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1790,(R (R Z5353 u90 90) u102 102),Z1790,Z1790⟩,⟨(R u117 Z2744 117),(R (R Z6557 u30 30) u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3976 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1088,(R Z4903 u78 78),Z1088,Z1088⟩,⟨(R u121 Z2119 121),Z5549,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2953 57),(R Z7073 u16 16),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4218,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1253 57),(R Z5036 u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u109 Z2328 109),(R Z5773 u112 112),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3234 u64 64),(R Z7430 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4566,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1566,(R (R Z5215 u91 91) u112 112),Z1566,Z1566⟩,⟨Z2610,(R Z6314 u16 16),Z2610,Z2610⟩,⟨Z3501,(R Z7643 u30 30),Z3501,Z3501⟩⟩,⟨⟨Z885,(R Z4778 u78 78),Z885,Z885⟩,⟨(R u4 Z1833 4),(R Z5385 u90 90),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2784 117),Z6634,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z956,(R (R (R Z4806 u78 78) u91 91) u112 112),Z956,Z956⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R Z5445 u91 91) u102 102),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u120 Z2890 120),(R Z6784 u16 16),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4026 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1126,(R Z4941 u90 90),Z1126,Z1126⟩,⟨Z2175,(R Z5661 u102 102),Z2175,Z2175⟩,⟨(R u121 Z3036 121),Z7179,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4314 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1405 32),(R Z5091 u91 91),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u112 112),(R Z5989 u30 30),(R (R (R Z2400 u78 78) u102 102) u112 112),(R (R (R Z2400 u78 78) u102 102) u112 112)⟩,⟨Z3339,(R Z7454 u16 16),Z3339,Z3339⟩⟩,⟨⟨Z716,Z4674,Z716,Z716⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),Z5267,(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨(R Z2690 u60 60),Z6406,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3579,(R Z7736 u30 30),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3806,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),(R (R (R Z4842 u78 78) u102 102) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1995,(R Z5479 u91 91),Z1995,Z1995⟩,⟨(R u120 Z2907 120),Z6908,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R Z4095 u112 112),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1162,(R Z4964 u91 91),Z1162,Z1162⟩,⟨Z2217,(R Z5701 u102 102),Z2217,Z2217⟩,⟨(R u124 Z3096 124),(R (R Z7256 u30 30) u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z514,Z4398,Z514,Z514⟩,⟨Z1484,(R Z5137 u102 102),Z1484,Z1484⟩,⟨(R Z2475 u64 64),Z6134,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3388,(R (R Z7482 u16 16) u64 64),Z3388,Z3388⟩⟩,⟨⟨Z739,(R (R Z4739 u78 78) u102 102),Z739,Z739⟩,⟨Z1738,(R (R Z5316 u90 90) u91 91),Z1738,Z1738⟩,⟨(R u53 Z2725 53),Z6498,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3620,(R (R Z7795 u64 64) u111 111),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3877,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1053 117),(R Z4870 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2031,(R Z5530 u102 102),Z2031,Z2031⟩,⟨(R u121 Z2933 121),(R Z6961 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z328,Z4181,Z328,Z328⟩,⟨(R Z1205 u56 56),(R Z5005 u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2264,Z5738,Z2264,Z2264⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7353 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4520,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1554 32),Z5192,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2581,Z6238,Z2581,Z2581⟩,⟨Z3446,Z7567,Z3446,Z3446⟩⟩,⟨⟨Z811,(R (R Z4761 u78 78) u112 112),Z811,Z811⟩,⟨Z1803,(R (R Z5358 u90 90) u102 102),Z1803,Z1803⟩,⟨(R u117 Z2751 117),(R (R Z6566 u30 30) u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3680⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z3984 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1103,Z4912,Z1103,Z1103⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5554,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7079 u16 16) u111 111),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u68 Z371 68),Z4234,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5045,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),(R Z5796 u112 112),(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨(R (R Z3258 u111 111) u125 125),(R Z7435 u16 16),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨Z637,Z4586,Z637,Z637⟩,⟨Z1571,Z5224,Z1571,Z1571⟩,⟨Z2634,(R Z6330 u16 16),Z2634,Z2634⟩,⟨Z3527,(R Z7666 u64 64),Z3527,Z3527⟩⟩,⟨⟨Z891,(R (R (R Z4784 u78 78) u90 90) u91 91),Z891,Z891⟩,⟨(R u4 Z1838 4),(R (R Z5398 u90 90) u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2817 53),Z6666,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3782,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z968 u91 91),(R (R Z4812 u78 78) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1931,(R (R Z5453 u91 91) u102 102),Z1931,Z1931⟩,⟨(R u120 Z2895 120),(R Z6789 u16 16),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z225,(R Z4046 u78 78),Z225,Z225⟩,⟨Z1134,(R Z4946 u90 90),Z1134,Z1134⟩,⟨Z2180,(R Z5666 u102 102),Z2180,Z2180⟩,⟨(R u124 Z3084 124),(R Z7191 u16 16),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z440,(R (R Z4342 u91 91) u112 112),Z440,Z440⟩,⟨Z1447,(R Z5096 u91 91),Z1447,Z1447⟩,⟨Z2409,(R Z6042 u16 16),Z2409,Z2409⟩,⟨Z3353,(R (R Z7458 u16 16) u111 111),Z3353,Z3353⟩⟩,⟨⟨Z720,Z4692,Z720,Z720⟩,⟨(R u1 Z1663 1),Z5276,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u124 Z2694 124),Z6418,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3589,(R (R Z7740 u30 30) u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3833,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z4848 u78 78) u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2003,(R (R Z5493 u91 91) u112 112),Z2003,Z2003⟩,⟨(R u120 Z2911 120),(R Z6931 u64 64),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z301,Z4118,Z301,Z301⟩,⟨Z1166,(R Z4972 u112 112),Z1166,Z1166⟩,⟨Z2225,Z5712,Z2225,Z2225⟩,⟨(R u124 Z3100 124),(R Z7290 u111 111),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z523,Z4418,Z523,Z523⟩,⟨(R Z1495 u125 125),(R Z5150 u112 112),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6166 u64 64),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3415,(R (R (R Z7487 u16 16) u64 64) u111 111),Z3415,Z3415⟩⟩,⟨⟨Z752,(R (R Z4744 u78 78) u112 112),Z752,Z752⟩,⟨Z1762,(R (R Z5328 u90 90) u102 102),Z1762,Z1762⟩,⟨(R u53 Z2732 53),(R Z6534 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3639,Z7810,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3881,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1062 117),(R (R Z4883 u78 78) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2055 u56 56),(R Z5535 u112 112),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2938 121),(R (R Z6998 u30 30) u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z333,Z4188,Z333,Z333⟩,⟨(R u120 Z1218 120),(R Z5014 u112 112),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2270,Z5752,Z2270,Z2270⟩,⟨Z3203,(R (R Z7401 u16 16) u30 30),Z3203,Z3203⟩⟩,⟨⟨(R u68 Z577 68),Z4533,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1558 32),(R Z5199 u90 90),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2600,Z6258,Z2600,Z2600⟩,⟨Z3462,Z7580,Z3462,Z3462⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4768 u78 78) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1815,(R Z5364 u90 90),Z1815,Z1815⟩,⟨(R u53 Z2759 53),Z6602,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z3990 u78 78) u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1110,(R Z4921 u90 90),Z1110,Z1110⟩,⟨Z2149,(R Z5567 u112 112),Z2149,Z2149⟩,⟨(R u121 Z2978 121),(R Z7094 u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4254 u90 90) u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1313 u30 30),Z5056,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2348,Z5810,Z2348,Z2348⟩,⟨(R (R Z3263 u111 111) u125 125),(R (R Z7441 u16 16) u111 111),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u109 Z641 109),Z4602,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1594,Z5234,Z1594,Z1594⟩,⟨Z2646,(R (R Z6346 u16 16) u64 64),Z2646,Z2646⟩,⟨Z3534,(R Z7684 u64 64),Z3534,Z3534⟩⟩,⟨⟨Z913,(R (R Z4789 u78 78) u90 90),Z913,Z913⟩,⟨(R u68 Z1854 68),(R Z5411 u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2821 53),Z6682,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z924,(R (R Z4797 u78 78) u90 90),Z924,Z924⟩,⟨(R u68 Z1863 68),(R Z5422 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6716 u16 16),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4006 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1117,(R Z4930 u112 112),Z1117,Z1117⟩,⟨Z2158,Z5579,Z2158,Z2158⟩,⟨(R u57 Z3012 57),(R Z7133 u30 30),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4278 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,(R (R Z5076 u90 90) u102 102),Z1358,Z1358⟩,⟨Z2363,(R Z5846 u112 112),Z2363,Z2363⟩,⟨Z3317,(R (R Z7447 u16 16) u30 30),Z3317,Z3317⟩⟩,⟨⟨Z659,(R Z4653 u112 112),Z659,Z659⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5256 u102 102),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2661,Z6366,Z2661,Z2661⟩,⟨Z3564,(R (R Z7696 u30 30) u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3793,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z978 4),(R (R Z4819 u78 78) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1948,(R Z5463 u91 91),Z1948,Z1948⟩,⟨(R u120 Z2900 120),(R Z6839 u30 30),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z243,Z4080,Z243,Z243⟩,⟨Z1151,(R (R Z4954 u91 91) u102 102),Z1151,Z1151⟩,⟨Z2189,(R Z5678 u102 102),Z2189,Z2189⟩,⟨(R u124 Z3089 124),(R Z7198 u16 16),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z464,(R Z4352 u91 91),Z464,Z464⟩,⟨Z1473,Z5106,Z1473,Z1473⟩,⟨Z2420,(R Z6089 u111 111),Z2420,Z2420⟩,⟨Z3373,(R (R Z7471 u16 16) u111 111),Z3373,Z3373⟩⟩,⟨⟨Z725,Z4730,Z725,Z725⟩,⟨(R u65 Z1703 65),(R Z5293 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u124 Z2707 124),(R Z6453 u30 30),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3596,(R (R Z7763 u30 30) u111 111),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3861,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4857 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2013,(R Z5508 u91 91),Z2013,Z2013⟩,⟨(R u57 Z2921 57),(R Z6939 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z310,Z4134,Z310,Z310⟩,⟨Z1177,(R Z4993 u102 102),Z1177,Z1177⟩,⟨(R Z2238 u111 111),Z5720,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7300 u16 16),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4493 u102 102),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1535,Z5164,Z1535,Z1535⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6194 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3424,Z7515,Z3424,Z3424⟩⟩,⟨⟨(R Z757 u111 111),(R Z4751 u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1787,(R Z5338 u90 90),Z1787,Z1787⟩,⟨(R u117 Z2740 117),(R Z6549 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3647,(R (R Z7847 u64 64) u111 111),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3886,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1070,(R Z4893 u78 78),Z1070,Z1070⟩,⟨(R u57 Z2086 57),Z5542,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2946,(R Z7053 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z346 4),(R Z4206 u102 102),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1239 57),Z5023,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u124 Z2284 124),(R Z5768 u112 112),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3211,(R (R Z7424 u16 16) u30 30),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z587 68),Z4554,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1563 32),(R Z5211 u91 91),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2607,(R Z6306 u16 16),Z2607,Z2607⟩,⟨Z3495,(R Z7611 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z864,(R Z4774 u78 78),Z864,Z864⟩,⟨(R u4 Z1827 4),(R Z5381 u90 90),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6622,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3761,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z941,(R (R Z4802 u78 78) u91 91),Z941,Z941⟩,⟨(R u53 Z1877 53),(R Z5429 u91 91),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2846 117),(R Z6764 u16 16),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4016 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1123,(R (R Z4937 u90 90) u91 91),Z1123,Z1123⟩,⟨Z2166,(R Z5654 u102 102),Z2166,Z2166⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7151 u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4294 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1394,(R Z5087 u90 90),Z1394,Z1394⟩,⟨Z2367,Z5868,Z2367,Z2367⟩,⟨Z3331,(R (R Z7451 u16 16) u30 30),Z3331,Z3331⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z4670 u112 112),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u32 Z1611 32),(R Z5261 u112 112),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2666,Z6386,Z2666,Z2666⟩,⟨Z3574,(R Z7733 u30 30),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z35,Z3799,Z35,Z35⟩,⟨(R u4 Z986 4),(R Z4825 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1982,(R (R Z5474 u91 91) u112 112),Z1982,Z1982⟩,⟨(R u120 Z2904 120),Z6889,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z251,Z4088,Z251,Z251⟩,⟨Z1158,(R (R Z4959 u91 91) u112 112),Z1158,Z1158⟩,⟨Z2198,(R (R Z5691 u102 102) u112 112),Z2198,Z2198⟩,⟨(R u124 Z3093 124),(R Z7212 u111 111),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4374 u102 102),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1478,(R Z5129 u102 102),Z1478,Z1478⟩,⟨Z2456,Z6118,Z2456,Z2456⟩,⟨Z3384,(R (R Z7478 u16 16) u64 64),Z3384,Z3384⟩⟩,⟨⟨Z734,(R (R Z4735 u78 78) u90 90),Z734,Z734⟩,⟨Z1734,Z5306,Z1734,Z1734⟩,⟨(R u53 Z2722 53),(R Z6490 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3616,(R Z7775 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3874,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4863 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2028 u111 111),(R (R Z5525 u102 102) u112 112),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2929 57),(R (R Z6943 u16 16) u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z321,Z4169,Z321,Z321⟩,⟨Z1181,(R Z5001 u102 102),Z1181,Z1181⟩,⟨Z2242,(R Z5733 u112 112),Z2242,Z2242⟩,⟨(R Z3179 u64 64),(R Z7305 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4512 u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1551 u78 78) u90 90),Z5181,(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨Z2560,Z6214,Z2560,Z2560⟩,⟨Z3430,(R (R Z7530 u30 30) u64 64),Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z4757 u78 78),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1791,(R (R Z5354 u90 90) u102 102),Z1791,Z1791⟩,⟨(R u117 Z2745 117),(R Z6561 u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3674⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z3978 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1098 u30 30),Z4904,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5550,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2954 57),(R Z7074 u16 16),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4220,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1254 57),(R Z5037 u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u109 Z2330 109),Z5778,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R Z3235 u64 64),(R (R Z7431 u16 16) u111 111),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z599,Z4569,Z599,Z599⟩,⟨Z1567,(R Z5220 u91 91),Z1567,Z1567⟩,⟨Z2611,(R Z6318 u16 16),Z2611,Z2611⟩,⟨Z3503,(R (R Z7649 u30 30) u111 111),Z3503,Z3503⟩⟩,⟨⟨Z887,(R Z4779 u78 78),Z887,Z887⟩,⟨(R u4 Z1834 4),(R Z5388 u90 90),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2786 117),(R Z6642 u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3775,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z964 u91 91),(R (R Z4807 u78 78) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1913 117),(R (R (R Z5447 u91 91) u102 102) u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 Z2892 120),(R Z6785 u16 16),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4029 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1127,(R Z4942 u90 90),Z1127,Z1127⟩,⟨Z2176,(R Z5662 u102 102),Z2176,Z2176⟩,⟨(R u121 Z3037 121),(R Z7187 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4322 u91 91) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1406 32),(R Z5092 u91 91),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2406,Z5998,Z2406,Z2406⟩,⟨Z3341,(R Z7455 u16 16),Z3341,Z3341⟩⟩,⟨⟨Z717,Z4686,Z717,Z717⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z5268,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨(R (R Z2691 u56 56) u60 60),(R Z6409 u30 30),(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,⟨Z3581,(R Z7737 u30 30),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3808,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4843 u78 78) u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1998,(R Z5480 u91 91),Z1998,Z1998⟩,⟨(R u120 Z2908 120),(R Z6916 u64 64),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z4102,(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1163,(R Z4965 u91 91),Z1163,Z1163⟩,⟨Z2219,(R Z5707 u102 102),Z2219,Z2219⟩,⟨(R u124 Z3097 124),(R Z7262 u111 111),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z515,Z4402,Z515,Z515⟩,⟨Z1485,Z5139,Z1485,Z1485⟩,⟨(R (R Z2477 u16 16) u64 64),Z6138,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3390,(R (R Z7483 u16 16) u111 111),Z3390,Z3390⟩⟩,⟨⟨Z742,(R Z4740 u78 78),Z742,Z742⟩,⟨Z1746,(R (R (R Z5320 u90 90) u91 91) u112 112),Z1746,Z1746⟩,⟨(R u53 Z2726 53),Z6502,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3632,(R Z7796 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3878,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1056 117),(R Z4871 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2032,(R Z5531 u102 102),Z2032,Z2032⟩,⟨(R u121 Z2934 121),(R Z6972 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z329,Z4182,Z329,Z329⟩,⟨Z1211,Z5010,Z1211,Z1211⟩,⟨(R Z2266 u60 60),Z5742,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3183 u30 30),(R (R Z7361 u30 30) u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4526 u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1555 32),(R (R Z5193 u90 90) u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2582,Z6242,Z2582,Z2582⟩,⟨Z3455,(R Z7568 u30 30),Z3455,Z3455⟩⟩,⟨⟨(R u1 Z814 1),(R Z4762 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1808,(R (R Z5361 u90 90) u102 102),Z1808,Z1808⟩,⟨(R (R u117 Z2752 117) u125 125),Z6570,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3682⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z3986 u78 78) u90 90),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1104,(R Z4914 u112 112),Z1104,Z1104⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5557,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z7081 u16 16) u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u68 Z372 68),Z4246,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1302,Z5046,Z1302,Z1302⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R Z5797 u112 112),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨(R Z3259 u125 125),(R Z7438 u16 16),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u109 Z638 109),Z4588,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1572,Z5226,Z1572,Z1572⟩,⟨Z2635,(R Z6334 u16 16),Z2635,Z2635⟩,⟨Z3528,(R Z7672 u64 64),Z3528,Z3528⟩⟩,⟨⟨Z897,(R (R Z4785 u78 78) u90 90),Z897,Z897⟩,⟨(R u68 Z1848 68),(R (R Z5401 u90 90) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2818 53),(R Z6670 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3786,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z969 u91 91),(R (R Z4814 u78 78) u102 102),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1937,(R Z5455 u91 91),Z1937,Z1937⟩,⟨(R u120 Z2896 120),(R (R Z6790 u16 16) u111 111),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z228,(R Z4048 u78 78),Z228,Z228⟩,⟨Z1135,(R Z4947 u90 90),Z1135,Z1135⟩,⟨Z2183,(R Z5667 u102 102),Z2183,Z2183⟩,⟨(R u124 Z3085 124),(R (R Z7192 u16 16) u30 30),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z453,(R (R Z4344 u91 91) u112 112),Z453,Z453⟩,⟨(R Z1469 u30 30),(R Z5097 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2410,Z6058,Z2410,Z2410⟩,⟨Z3355,(R Z7459 u16 16),Z3355,Z3355⟩⟩,⟨⟨Z721,Z4701,Z721,Z721⟩,⟨(R u65 Z1689 65),(R Z5278 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u124 (R u120 Z2697 120) 124),Z6430,(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩,⟨Z3591,(R (R Z7747 u30 30) u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3835,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4849 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2004,(R Z5494 u91 91),Z2004,Z2004⟩,⟨(R u57 Z2914 57),(R Z6933 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z302,Z4120,Z302,Z302⟩,⟨Z1169,Z4974,Z1169,Z1169⟩,⟨Z2230,Z5715,Z2230,Z2230⟩,⟨(R u124 Z3101 124),(R Z7294 u16 16),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z526,Z4420,Z526,Z526⟩,⟨(R Z1496 u125 125),Z5151,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6170,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3417,Z7490,Z3417,Z3417⟩⟩,⟨⟨(R Z753 u111 111),(R Z4745 u78 78),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R Z1763 u102 102),(R Z5329 u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u53 Z2735 53),(R Z6537 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3641,(R (R Z7816 u64 64) u111 111),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3882,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1064 117),(R (R Z4884 u78 78) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2056 u56 56),Z5536,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2942 121),(R (R Z7000 u30 30) u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z334,(R Z4190 u90 90),Z334,Z334⟩,⟨(R u120 Z1221 120),Z5015,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u124 Z2271 124),(R Z5754 u112 112),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3204,(R Z7402 u16 16),Z3204,Z3204⟩⟩,⟨⟨(R u68 Z580 68),Z4534,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1559 32),(R (R Z5201 u90 90) u112 112),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2601,Z6262,Z2601,Z2601⟩,⟨Z3488,Z7586,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4769 u78 78) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1816,(R (R Z5366 u90 90) u112 112),Z1816,Z1816⟩,⟨(R u53 Z2760 53),Z6606,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z3992 u78 78) u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1113,(R Z4922 u91 91),Z1113,Z1113⟩,⟨Z2151,(R Z5570 u112 112),Z2151,Z2151⟩,⟨(R u121 Z2980 121),Z7095,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4258 u90 90),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1343,(R Z5058 u91 91),Z1343,Z1343⟩,⟨Z2359,Z5816,Z2359,Z2359⟩,⟨(R u124 Z3291 124),(R (R Z7443 u16 16) u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u109 Z644 109),Z4614,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1595,(R Z5247 u102 102),Z1595,Z1595⟩,⟨Z2647,Z6350,Z2647,Z2647⟩,⟨Z3538,(R (R Z7686 u64 64) u111 111),Z3538,Z3538⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z4790 u78 78) u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u68 Z1857 68),(R Z5417 u90 90),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2822 53),(R Z6686 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3758,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z935,(R (R Z4798 u78 78) u90 90),Z935,Z935⟩,⟨(R u68 Z1864 68),(R (R Z5424 u91 91) u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2843 117),(R Z6733 u16 16),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4008 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1119,Z4931,Z1119,Z1119⟩,⟨Z2159,Z5580,Z2159,Z2159⟩,⟨(R u57 Z3013 57),(R (R Z7136 u30 30) u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4280 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1363,(R Z5079 u90 90),Z1363,Z1363⟩,⟨Z2364,(R Z5852 u112 112),Z2364,Z2364⟩,⟨Z3319,(R (R Z7448 u16 16) u30 30),Z3319,Z3319⟩⟩,⟨⟨Z661,(R Z4656 u112 112),Z661,Z661⟩,⟨(R Z1603 u96 96),(R Z5257 u102 102),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2662,Z6370,Z2662,Z2662⟩,⟨Z3566,(R Z7711 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3794,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z980 4),(R Z4820 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1949,(R (R Z5466 u91 91) u112 112),Z1949,Z1949⟩,⟨(R u120 Z2901 120),(R (R Z6845 u30 30) u111 111),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z248,Z4082,Z248,Z248⟩,⟨Z1153,(R Z4955 u91 91),Z1153,Z1153⟩,⟨Z2190,(R Z5679 u102 102),Z2190,Z2190⟩,⟨(R u124 Z3090 124),(R (R Z7199 u16 16) u111 111),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z466,(R Z4362 u91 91),Z466,Z466⟩,⟨Z1474,Z5110,Z1474,Z1474⟩,⟨Z2421,Z6106,Z2421,Z2421⟩,⟨Z3375,(R Z7474 u16 16),Z3375,Z3375⟩⟩,⟨⟨(R Z729 u16 16),Z4732,(R Z729 u16 16),(R Z729 u16 16)⟩,⟨Z1706,(R Z5296 u112 112),Z1706,Z1706⟩,⟨(R u124 (R u120 Z2709 120) 124),Z6458,(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩,⟨Z3613,(R (R Z7765 u30 30) u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3866,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4858 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2024 u111 111),(R Z5521 u102 102),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2922 57),(R Z6940 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z315,(R Z4142 u102 102),Z315,Z315⟩,⟨Z1178,(R (R Z4995 u102 102) u112 112),Z1178,Z1178⟩,⟨Z2239,Z5723,Z2239,Z2239⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7302 u16 16),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4494 u102 102),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z5172 u112 112),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6198,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3425,(R Z7521 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4752 u78 78) u90 90),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1788,(R Z5339 u90 90),Z1788,Z1788⟩,⟨(R u117 Z2741 117),(R Z6550 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3911 u90 90),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1076,(R Z4896 u78 78),Z1076,Z1076⟩,⟨(R u121 Z2112 121),(R Z5544 u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2951 57),(R Z7071 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4210,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1242 57),Z5027,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2290 u112 112),(R Z5769 u112 112),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨(R Z3232 u64 64),(R Z7425 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4562 u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1564,(R Z5212 u91 91),Z1564,Z1564⟩,⟨Z2608,(R (R Z6309 u16 16) u30 30),Z2608,Z2608⟩,⟨Z3498,Z7641,Z3498,Z3498⟩⟩,⟨⟨Z877,(R Z4775 u78 78),Z877,Z877⟩,⟨(R u4 Z1828 4),(R (R Z5383 u90 90) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6626 u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z942,(R (R Z4803 u78 78) u91 91),Z942,Z942⟩,⟨(R u53 Z1881 53),(R Z5430 u91 91),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2847 117),(R Z6781 u16 16),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4022 u78 78) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1124,(R Z4938 u90 90),Z1124,Z1124⟩,⟨Z2173,(R (R Z5656 u102 102) u112 112),Z2173,Z2173⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z7171 u64 64) u111 111),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4306 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1395 32),(R Z5088 u91 91),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2368,Z5935,Z2368,Z2368⟩,⟨Z3333,(R (R (R Z7452 u16 16) u30 30) u64 64),Z3333,Z3333⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z4672 u112 112),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u32 (R (R Z1627 u16 16) u30 30) 32),Z5263,(R u32 (R (R Z1627 u16 16) u30 30) 32),(R u32 (R (R Z1627 u16 16) u30 30) 32)⟩,⟨Z2669,Z6394,Z2669,Z2669⟩,⟨Z3575,(R Z7734 u30 30),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3800,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z4839 u78 78) u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1984,(R Z5475 u91 91),Z1984,Z1984⟩,⟨(R u120 Z2905 120),(R Z6902 u16 16),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z254,(R Z4093 u112 112),Z254,Z254⟩,⟨Z1160,(R Z4960 u91 91),Z1160,Z1160⟩,⟨Z2207,(R (R Z5692 u102 102) u112 112),Z2207,Z2207⟩,⟨(R u124 Z3094 124),(R Z7237 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4382,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1479,(R (R Z5131 u102 102) u112 112),Z1479,Z1479⟩,⟨Z2459,(R Z6129 u30 30),Z2459,Z2459⟩,⟨Z3385,(R Z7479 u16 16),Z3385,Z3385⟩⟩,⟨⟨Z736,(R (R Z4736 u78 78) u91 91),Z736,Z736⟩,⟨Z1735,Z5312,Z1735,Z1735⟩,⟨(R u53 Z2723 53),(R Z6493 u30 30),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3617,(R Z7788 u111 111),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3875,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1032 53),(R Z4867 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2029 u111 111),(R Z5526 u102 102),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2930 121),(R Z6944 u16 16),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z323,Z4170,Z323,Z323⟩,⟨Z1182,Z5002,Z1182,Z1182⟩,⟨Z2243,(R Z5736 u112 112),Z2243,Z2243⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7306 u16 16) u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4514,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z5182,(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨Z2575,(R Z6222 u111 111),Z2575,Z2575⟩,⟨Z3441,(R Z7538 u64 64),Z3441,Z3441⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4758 u78 78),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1792,(R (R (R Z5356 u90 90) u102 102) u112 112),Z1792,Z1792⟩,⟨(R u117 Z2747 117),(R Z6562 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3980 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1100 u30 30),(R Z4905 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2123 121),(R Z5552 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2955 57),(R Z7077 u16 16),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4230,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1279 121),(R Z5040 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u109 Z2339 109),Z5782,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3237,(R (R Z7433 u16 16) u64 64),Z3237,Z3237⟩⟩,⟨⟨Z602,Z4570,Z602,Z602⟩,⟨Z1568,(R Z5221 u91 91),Z1568,Z1568⟩,⟨Z2613,(R Z6322 u16 16),Z2613,Z2613⟩,⟨Z3505,(R (R Z7651 u30 30) u64 64),Z3505,Z3505⟩⟩,⟨⟨Z888,(R Z4782 u78 78),Z888,Z888⟩,⟨(R u4 Z1836 4),(R Z5389 u90 90),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2788 117),(R Z6650 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3778,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z966,(R (R Z4808 u78 78) u91 91),Z966,Z966⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R Z5448 u91 91) u102 102),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u120 Z2893 120),(R Z6787 u16 16),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4032 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1128,(R Z4943 u90 90),Z1128,Z1128⟩,⟨Z2177,(R Z5663 u102 102),Z2177,Z2177⟩,⟨(R u121 Z3039 121),(R Z7189 u16 16),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4330 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1418 u60 60),(R Z5093 u91 91),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2407,Z6022,Z2407,Z2407⟩,⟨Z3351,(R Z7456 u16 16),Z3351,Z3351⟩⟩,⟨⟨Z718,Z4690,Z718,Z718⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R Z5270 u112 112),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨(R (R Z2692 u56 56) u60 60),(R Z6410 u30 30),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,⟨Z3585,(R (R Z7738 u30 30) u111 111),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3823,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z4844 u78 78) u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2001,(R (R Z5488 u91 91) u112 112),Z2001,Z2001⟩,⟨(R u120 Z2909 120),(R Z6917 u16 16),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z4104,(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1164,Z4968,Z1164,Z1164⟩,⟨Z2223,Z5708,Z2223,Z2223⟩,⟨(R u124 Z3098 124),(R Z7264 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z517,Z4404,Z517,Z517⟩,⟨Z1487,(R Z5141 u112 112),Z1487,Z1487⟩,⟨(R (R Z2478 u16 16) u64 64),Z6150,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3412,(R (R Z7485 u16 16) u64 64),Z3412,Z3412⟩⟩,⟨⟨Z745,(R Z4741 u78 78),Z745,Z745⟩,⟨(R Z1760 u102 102),(R (R Z5322 u90 90) u91 91),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u53 Z2728 53),(R Z6530 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3633,Z7803,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3879,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1058 117),(R Z4874 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2052,Z5532,Z2052,Z2052⟩,⟨(R u121 Z2936 121),(R Z6981 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z330,Z4183,Z330,Z330⟩,⟨(R u120 Z1212 120),Z5011,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2267 u60 60),Z5745,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7367 u111 111),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4528 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1556 32),(R Z5194 u90 90),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2585,Z6250,Z2585,Z2585⟩,⟨Z3456,Z7576,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z840 65),(R Z4766 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1813,(R (R Z5362 u90 90) u102 102),Z1813,Z1813⟩,⟨Z2753,Z6582,Z2753,Z2753⟩,Z3683⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z3987 u78 78) u90 90),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1107,Z4919,Z1107,Z1107⟩,⟨Z2136,Z5558,Z2136,Z2136⟩,⟨(R u124 (R u121 Z2975 121) 124),Z7084,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R u68 Z373 68),Z4250,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1310 u30 30),Z5049,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z5800 u112 112),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R (R Z3260 u111 111) u125 125),(R Z7439 u16 16),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨Z639,(R Z4594 u112 112),Z639,Z639⟩,⟨Z1573,(R Z5228 u112 112),Z1573,Z1573⟩,⟨Z2639,(R (R Z6338 u16 16) u111 111),Z2639,Z2639⟩,⟨Z3530,(R Z7677 u64 64),Z3530,Z3530⟩⟩,⟨⟨Z903,(R (R (R Z4787 u78 78) u90 90) u102 102),Z903,Z903⟩,⟨(R u68 Z1851 68),(R (R Z5402 u90 90) u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2819 53),Z6674,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3787,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,(R Z4815 u78 78),Z970,Z970⟩,⟨Z1939,(R (R Z5457 u91 91) u112 112),Z1939,Z1939⟩,⟨(R u120 Z2897 120),(R (R Z6792 u16 16) u64 64),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z230,Z4052,Z230,Z230⟩,⟨Z1137,(R Z4950 u90 90),Z1137,Z1137⟩,⟨Z2185,(R Z5670 u102 102),Z2185,Z2185⟩,⟨(R u124 Z3086 124),(R Z7193 u16 16),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z459,(R Z4346 u91 91),Z459,Z459⟩,⟨(R Z1470 u30 30),(R Z5100 u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2411,(R Z6061 u30 30),Z2411,Z2411⟩,⟨Z3357,(R (R Z7460 u16 16) u64 64),Z3357,Z3357⟩⟩,⟨⟨Z722,Z4702,Z722,Z722⟩,⟨(R u65 Z1692 65),Z5283,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u124 Z2701 124),Z6442,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3593,(R (R Z7753 u30 30) u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3837,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4850 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2007,(R Z5497 u91 91),Z2007,Z2007⟩,⟨(R u57 Z2917 57),(R Z6934 u16 16),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z303,Z4122,Z303,Z303⟩,⟨Z1172,Z4978,Z1172,Z1172⟩,⟨Z2235,Z5716,Z2235,Z2235⟩,⟨(R u124 Z3102 124),(R (R Z7297 u16 16) u30 30),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z532,(R Z4474 u102 102),Z532,Z532⟩,⟨(R Z1497 u125 125),Z5156,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6174 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3418,(R Z7500 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R Z754 u111 111),(R Z4746 u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R Z1764 u102 102),(R Z5331 u90 90),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u53 Z2736 53),(R Z6538 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3642,Z7835,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3883,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1065 117),(R (R Z4887 u78 78) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u120 Z2062 120),Z5537,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2943 121),(R Z7006 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4194 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u120 Z1224 120),Z5019,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u124 Z2276 124),Z5756,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3205 u125 125),(R Z7414 u16 16),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R u68 Z581 68),Z4550,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1560 32),(R Z5207 u90 90),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2602,(R Z6294 u16 16),Z2602,Z2602⟩,⟨Z3489,(R Z7588 u30 30),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z851 65),(R Z4770 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,(R Z5371 u90 90),Z1818,Z1818⟩,⟨(R u53 Z2761 53),Z6610,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z3996 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1114,Z4923,Z1114,Z1114⟩,⟨Z2154,(R Z5571 u112 112),Z2154,Z2154⟩,⟨Z2999,Z7109,Z2999,Z2999⟩⟩,⟨⟨Z387,(R (R Z4266 u90 90) u102 102),Z387,Z387⟩,⟨Z1346,(R Z5066 u112 112),Z1346,Z1346⟩,⟨Z2360,(R Z5838 u112 112),Z2360,Z2360⟩,⟨(R u120 Z3292 120),(R (R Z7444 u16 16) u30 30),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u109 Z645 109),Z4618,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1599,(R Z5248 u102 102),Z1599,Z1599⟩,⟨Z2649,Z6358,Z2649,Z2649⟩,⟨Z3540,(R Z7687 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z4792 u78 78) u90 90) u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u68 Z1859 68),(R (R Z5419 u91 91) u102 102),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R Z6705 u64 64) u111 111),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,Z3732⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29392 ok29392)
