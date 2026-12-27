import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s36626 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211591) (lf 738678303980027936) (lf 90117)) (node (lf 8412526037914533249156) (lf 810743593928343580) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5167996995) (lf 9298194943326812946490) (lf 5167996995) (lf 5167996995)) (node (lf 9076843046387410583718) (lf 8191075021639542636556) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1646745) (lf 3539315) (lf 999889283538468900) (lf 1646745)) (node (lf 34637904994343) (lf 123152819290140) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192777) (lf 1144034160576168026) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792662171728) (lf 6789095451536813932558) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1812127763) (lf 837765192095219717) (lf 1044938479991488568) (lf 1812127763)) (node (lf 6936804533563976614036) (lf 9298185929530488422446) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609976533143) (lf 124809334931478) (lf 122609976533143) (lf 122609976533143)) (node (lf 206715971371064) (lf 1044923084412551188) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 18143888236565) (lf 1008908580172857402) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216672815) (lf 1008918473160097846) (lf 69823216672815) (lf 69823216672815)) (node (lf 1827031) (lf 1022435875957178438) (lf 1827031) (lf 1827031)) (node (lf 3162391) (lf 7674638250666331865110) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1138823) (lf 3211609) (lf 6936804522011184791584) (lf 1138823)) (node (lf 1035923583015338118) (lf 981883680853491740) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124497688531386436) (lf 9298140910026889052236) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 811083) (lf 7674638245168773726220) (lf 811083) (lf 811083))) (node (node (lf 13624369291) (lf 3539325) (lf 7674692302657953431590) (lf 13624369291)) (node (lf 1071953480082833550) (lf 8043591159733843034158) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1761491) (lf 1135033558256975974) (lf 1761491) (lf 1761491)) (node (lf 2007267) (lf 7674638246268285353998) (lf 2007267) (lf 2007267))) (node (node (lf 10182836931263069331460) (lf 837768495663366196) (lf 1044942878306500668) (lf 10182836931263069331460)) (node (lf 93696104703966975552176150) (lf 7896044232040197341236) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564384969) (lf 1022420480244023328) (lf 14564384969) (lf 14564384969)) (node (lf 16980549821) (lf 990888684977258516) (lf 16980549821) (lf 16980549821))) (node (node (lf 10805797007) (lf 112159112429644) (lf 10805797007) (lf 10805797007)) (node (lf 5033730115) (lf 119854284357686) (lf 5033730115) (lf 5033730115)) (node (lf 123710025113761) (lf 6493893502061884063756) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277089) (lf 8191246163922941165590) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1220741) (lf 3490145) (lf 127554086748192) (lf 1220741)) (node (lf 15637815465) (lf 918836583665713180) (lf 15637815465) (lf 15637815465)) (node (lf 130306960629901) (lf 8265123247394833252438) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056363) (lf 1044938477038698508) (lf 2056363) (lf 2056363))) (node (node (lf 1215997189164187654) (lf 8925921308) (lf 990893084902883376) (lf 1215997189164187654)) (node (lf 3959857203) (lf 8043618181331607306286) (lf 3959857203) (lf 3959857203)) (node (lf 16443449541) (lf 1022435872064864268) (lf 16443449541) (lf 16443449541)) (node (lf 958565) (lf 1044953870335934478) (lf 958565) (lf 958565))) (node (node (lf 3825410071) (lf 1144013270325116980) (lf 122060555403326) (lf 3825410071)) (node (lf 94905178124558541550665770) (lf 8265105214304626065460) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029609626) (lf 1022420480646676518) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2089213) (lf 972858889278570516) (lf 2089213) (lf 2089213))) (node (node (lf 53328528777241) (lf 119854284357637) (lf 53328528777241) (lf 53328528777241)) (node (lf 15369609413) (lf 139646433361974) (lf 15369609413) (lf 15369609413)) (node (lf 811043) (lf 7674512144379207122956) (lf 811043) (lf 811043)) (node (lf 3457327) (lf 6494001596149522546714) (lf 3457327) (lf 3457327)))) (node (node (node (lf 335897) (lf 3457387) (lf 6936768495413189017636) (lf 335897)) (node (lf 12550758539) (lf 1144026463994478620) (lf 12550758539) (lf 12550758539)) (node (lf 14966939791) (lf 1135024762163953750) (lf 14966939791) (lf 14966939791)) (node (lf 16980484301) (lf 1044953870201716748) (lf 16980484301) (lf 16980484301))) (node (node (lf 3288604689) (lf 125351036682245) (lf 8191237171017337569328) (lf 3288604689)) (node (lf 33538930286613) (lf 8486466139891008454702) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232775721031) (lf 1022413882368851988) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800679) (lf 7674539170375017906196) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563942553) (lf 126450682740743) (lf 14563942553) (lf 14563942553)) (node (lf 68723570860085) (lf 9298194940028278063156) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364451415) (lf 1022439173015715888) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293449) (lf 6789122477532624715798) (lf 3293449) (lf 3293449))) (node (node (lf 11476983971) (lf 1144037459580928096) (lf 11476983971) (lf 11476983971)) (node (lf 5436416071) (lf 8265123232001670463546) (lf 5436416071) (lf 5436416071)) (node (lf 9003074085041039229092) (lf 6493947545257412608012) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473723) (lf 8191201130125690634266) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 155655) (lf 3375437) (lf 6789149504627947126816) (lf 155655)) (node (lf 56628003282983) (lf 963865983540641820) (lf 56628003282983) (lf 56628003282983)) (node (lf 1679563) (lf 9372080998813587701818) (lf 1679563) (lf 1679563)) (node (lf 1049465172316979368) (lf 7674584201973245181964) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1006739467) (lf 3424633) (lf 127558114115620) (lf 1006739467)) (node (lf 25841409253391) (lf 1135032458745249820) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101206733) (lf 9298185957018279116896) (lf 15101206733) (lf 15101206733)) (node (lf 974965) (lf 6493974567954688507918) (lf 974965) (lf 974965))) (node (node (lf 14161191059) (lf 963865986695086126) (lf 7969876246530466807864) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 9371981913024715604014) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571222) (lf 1022405086678351898) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007675) (lf 7674584206371291693076) (lf 1007675) (lf 1007675))) (node (node (lf 33537051025429) (lf 1035930177937129530) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685090993) (lf 1135019264605519926) (lf 12685090993) (lf 12685090993)) (node (lf 53332690018385) (lf 1022435876628267088) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293463) (lf 7674674279463350894614) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335435) (lf 3342681) (lf 990893083829141536) (lf 1335435)) (node (lf 3825541159) (lf 1135006070465789980) (lf 3825541159) (lf 3825541159)) (node (lf 12249124497688531337228) (lf 1008918474234003532) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1958125) (lf 1044931879968833548) (lf 1958125) (lf 1958125))) (node (node (lf 42333143965709) (lf 3441023) (lf 936839987327385638) (lf 42333143965709)) (node (lf 3288719377) (lf 9371756733043346669614) (lf 3288719377) (lf 3288719377)) (node (lf 14698602707) (lf 15571116155) (lf 14698602707) (lf 14698602707)) (node (lf 2023651) (lf 7674674275065304383502) (lf 2023651) (lf 2023651))) (node (node (lf 1237015) (lf 981883683739484212) (lf 990910677894496316) (lf 1237015)) (node (lf 3825655861) (lf 8486340042399976734772) (lf 3825655861) (lf 3825655861)) (node (lf 1008925627905540248) (lf 972865487086747680) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9335178535360133824700) (lf 7674674278363839266836) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14966595727) (lf 1144026463994478599) (lf 14966595727) (lf 14966595727)) (node (lf 14161600707) (lf 1035951066443415606) (lf 14161600707) (lf 14161600707)) (node (lf 15101305041) (lf 7969633027961332547596) (lf 15101305041) (lf 15101305041)) (node (lf 3162407) (lf 999920073622405142) (lf 3162407) (lf 3162407)))) (node (node (node (lf 188423) (lf 3424613) (lf 1044942876427452448) (lf 188423)) (node (lf 385067) (lf 1026922976333217820) (lf 385067) (lf 385067)) (node (lf 8707854109071898132620) (lf 9298140915524447191126) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194661) (lf 999876089398935564) (lf 7584194661) (lf 7584194661))) (node (node (lf 11745222795) (lf 102258473926663) (lf 7231970450385677025328) (lf 11745222795)) (node (lf 12550840499) (lf 837765195719196718) (lf 12550840499) (lf 12550840499)) (node (lf 14832672917) (lf 127558583681036) (lf 14832672917) (lf 14832672917)) (node (lf 7852564533) (lf 6789077440436839301140) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972893717) (lf 112155286749189) (lf 990906280519008326) (lf 5972893717)) (node (lf 94905178124557991190806554) (lf 9371909858729212428340) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709890977997) (lf 127558583894054) (lf 123709890977997) (lf 123709890977997)) (node (lf 3162371) (lf 1044942875622146068) (lf 3162371) (lf 3162371))) (node (node (lf 1297089471455658008) (lf 1135026961791287386) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 12027736542807803314182) (lf 8265060181606887161914) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1859747) (lf 1044916486805815308) (lf 1859747) (lf 1859747)) (node (lf 3473717) (lf 6936768489915630878746) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1187975) (lf 3375473) (lf 1044931881579446308) (lf 1187975)) (node (lf 4094042149) (lf 1035945568885194780) (lf 4094042149) (lf 4094042149)) (node (lf 1071978771065159878) (lf 8486511200076538052698) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 8523751535) (lf 5903624714399380570126) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805715087) (lf 8926396444) (lf 8191291214212866113584) (lf 10805715087)) (node (lf 93091568025198314593337364) (lf 8265123225404600696878) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232641470535) (lf 1022431474555158548) (lf 52232641470535) (lf 52232641470535)) (node (lf 7986798647) (lf 1044919785877618708) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738724379) (lf 138547525812278) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094074909) (lf 9372080995515052818484) (lf 4094074909) (lf 4094074909)) (node (lf 15101321435) (lf 1022431476971077688) (lf 15101321435) (lf 15101321435)) (node (lf 3260685) (lf 990879889018322966) (lf 3260685) (lf 3260685))) (node (node (lf 1351717) (lf 1144039658604183652) (lf 1351717) (lf 1351717)) (node (lf 5973352521) (lf 9298140900131284402234) (lf 5973352521) (lf 5973352521)) (node (lf 13208400242012121219142) (lf 7674539165976971395084) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3211583) (lf 999883785980330010) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 548875) (lf 3490125) (lf 1044926383752790048) (lf 548875)) (node (lf 88859811120682653817520134) (lf 1035923578652311580) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 8486466156383682871372) (lf 1663171) (lf 1663171)) (node (lf 909421) (lf 1044925282898968588) (lf 909421) (lf 909421))) (node (node (lf 5033385995) (lf 3187075) (lf 8191147093527231856678) (lf 5033385995)) (node (lf 91277957943849737030778894) (lf 1144040757645852700) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123709085556937) (lf 9371981940512506298464) (lf 123709085556937) (lf 123709085556937)) (node (lf 974947) (lf 990879888481452046) (lf 974947) (lf 974947))) (node (node (lf 12013756563) (lf 1026916381478387758) (lf 999920075904106552) (lf 12013756563)) (node (lf 34638441930791) (lf 837768490630168628) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777753) (lf 124809334964250) (lf 1777753) (lf 1777753)) (node (lf 2056379) (lf 7674593213570546450452) (lf 2056379) (lf 2056379))) (node (node (lf 33537319477261) (lf 1135009369739460666) (lf 33537319477261) (lf 33537319477261)) (node (lf 1548449) (lf 1026938369496236086) (lf 1548449) (lf 1548449)) (node (lf 1585320401457315920) (lf 1022439175700070488) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244315) (lf 7674692293861860409366) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597603) (lf 3473755) (lf 7674692299359418548256) (lf 1597603)) (node (lf 11342766245) (lf 117653515976732) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301381) (lf 1026932872743518284) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941675) (lf 7969822179145682452492) (lf 1941675) (lf 1941675))) (node (node (lf 79174300680324) (lf 119855693643783) (lf 127554489401382) (lf 79174300680324)) (node (lf 7583703081) (lf 1008901980485500974) (lf 7583703081) (lf 7583703081)) (node (lf 14698569875) (lf 1022401787203895308) (lf 14698569875) (lf 14698569875)) (node (lf 2056403) (lf 8191201123528620867598) (lf 2056403) (lf 2056403))) (node (node (lf 10256777044238889312262) (lf 1008905281637974068) (lf 127558114312252) (lf 10256777044238889312262)) (node (lf 3825639449) (lf 7896125296833490157620) (lf 3825639449) (lf 3825639449)) (node (lf 12765696389844703002650) (lf 127558583844896) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14093884496544902529118) (lf 846758097967349780) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14966513807) (lf 1008923973335646294) (lf 14966513807) (lf 14966513807)) (node (lf 11953832472922519257092) (lf 1035953265466703926) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123709622460577) (lf 5903624713299868942348) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375405) (lf 6789122479731647971354) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1237127) (lf 3359079) (lf 990906277968871456) (lf 1237127)) (node (lf 3959808043) (lf 1144016568389681180) (lf 3959808043) (lf 3959808043)) (node (lf 14027415695) (lf 1008923971792142422) (lf 14027415695) (lf 14027415695)) (node (lf 8389501029) (lf 7674737324360576057356) (lf 8389501029) (lf 8389501029))) (node (node (lf 1187857) (lf 112155286536199) (lf 990895283926171696) (lf 1187857)) (node (lf 12550824083) (lf 8043699246124900122670) (lf 12550824083) (lf 12550824083)) (node (lf 990910679371776148) (lf 1022431474152505358) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2007269) (lf 990874391325884436) (lf 2007269) (lf 2007269))) (node (node (lf 10268893333) (lf 119852807667717) (lf 1044953874765119568) (lf 10268893333)) (node (lf 1126003273486450858) (lf 981883682330198068) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 15101305037) (lf 1022420481317765168) (lf 15101305037) (lf 15101305037)) (node (lf 3416479) (lf 999920073488187412) (lf 3416479) (lf 3416479))) (node (node (lf 1319065) (lf 1026943869269082208) (lf 1319065) (lf 1319065)) (node (lf 127008023060679) (lf 9371864826031473524794) (lf 127008023060679) (lf 127008023060679)) (node (lf 13134604257418382426180) (lf 7305586270103599759372) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3473719) (lf 1044931880908357658) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1187973) (lf 3482023) (lf 990893084097576996) (lf 1187973)) (node (lf 7315169293) (lf 1008926169741606940) (lf 7315169293) (lf 7315169293)) (node (lf 1071978771065127054) (lf 8486529214475047567450) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 8523735087) (lf 666610814337318926) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879456909) (lf 138546786828295) (lf 1044953872617635888) (lf 11879456909)) (node (lf 103915996995749) (lf 9298140893534214635566) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610110882003) (lf 1022405086409916438) (lf 122610110882003) (lf 122610110882003)) (node (lf 16577781975) (lf 6789122476433113088020) (lf 16577781975) (lf 16577781975))) (node (node (lf 10404369013426366930962) (lf 139647037456438) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12685107381) (lf 1008908577555300406) (lf 12685107381) (lf 12685107381)) (node (lf 1843423) (lf 936852083230507068) (lf 1843423) (lf 1843423)) (node (lf 3260687) (lf 6936723451720333836310) (lf 3260687) (lf 3260687))) (node (node (lf 6778429477) (lf 1144040758115811430) (lf 6778429477) (lf 6778429477)) (node (lf 15638012103) (lf 1008908578629353530) (lf 15638012103) (lf 15638012103)) (node (lf 135805726957799) (lf 6125039685380314759180) (lf 135805726957799) (lf 135805726957799)) (node (lf 3547567) (lf 990906277566218266) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 7674638256163890004000) (lf 77978150488493595035746308)) (node (lf 783718705347707014) (lf 98959670804508) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14698504331) (lf 8265123241897275113548) (lf 14698504331) (lf 14698504331)) (node (lf 909411) (lf 6789194529629104635916) (lf 909411) (lf 909411))) (node (node (lf 13624254603) (lf 3416479) (lf 990893084231794726) (lf 13624254603)) (node (lf 792729753094504590) (lf 810743594062610478) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 6107619411) (lf 9298194966416557129828) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 7305658328797149446158) (lf 811059) (lf 811059))) (node (node (lf 29139004465171) (lf 1135002772669693998) (lf 972880879511126076) (lf 29139004465171)) (node (lf 34638307680279) (lf 1008905279020384308) (lf 34638307680279) (lf 34638307680279)) (node (lf 6510288969) (lf 1022408385615937568) (lf 6510288969) (lf 6510288969)) (node (lf 1711436586065756220) (lf 6936768486617095995412) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10478020867438799962124) (lf 1008918475643289676) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1450145) (lf 1144031961552699446) (lf 1450145) (lf 1450145)) (node (lf 15101321437) (lf 127558584352862) (lf 15101321437) (lf 15101321437)) (node (lf 3522845) (lf 972859988790198294) (lf 3522845) (lf 3522845)))) (node (node (node (lf 172037) (lf 3318163) (lf 1044938478380875808) (lf 172037)) (node (lf 11879653541) (lf 126450682740764) (lf 11879653541) (lf 11879653541)) (node (lf 121510062301325) (lf 9371981929517390020684) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958059) (lf 7674692288364302270476) (lf 1958059) (lf 1958059))) (node (node (lf 1171471) (lf 98964972404764) (lf 1044957170481479718) (lf 1171471)) (node (lf 11879702673) (lf 1135002771930923054) (lf 11879702673) (lf 11879702673)) (node (lf 14832787605) (lf 1022420478901846028) (lf 14832787605) (lf 14832787605)) (node (lf 1728691) (lf 990900779202691086) (lf 1728691) (lf 1728691))) (node (node (lf 963853893275631750) (lf 98964972896308) (lf 120960238354494) (lf 963853893275631750)) (node (lf 101716906541208) (lf 8486421107193269551156) (lf 101716906541208) (lf 101716906541208)) (node (lf 122610379350171) (lf 1022420480512458788) (lf 122610379350171) (lf 122610379350171)) (node (lf 115457101795695841518534718) (lf 8191201126827155750932) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 122056529363086) (lf 1135024762902249558) (lf 122056529363086) (lf 122056529363086)) (node (lf 125907840311491) (lf 126451354222646) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859683) (lf 6789068428839538032652) (lf 1859683) (lf 1859683)) (node (lf 3506477) (lf 7969714100451206758426) (lf 3506477) (lf 3506477)))) (node (node (node (lf 598023) (lf 3539303) (lf 999920074293493792) (lf 598023)) (node (lf 11745452195) (lf 1026932871938015260) (lf 11745452195) (lf 11745452195)) (node (lf 16040845521) (lf 9371972927815693402198) (lf 16040845521) (lf 16040845521)) (node (lf 1024109) (lf 990906276626694156) (lf 1024109) (lf 1024109))) (node (node (lf 5435957263) (lf 119855827861532) (lf 120958090723376) (lf 5435957263)) (node (lf 31339638579237) (lf 9298077843139431333934) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269854576788) (lf 720657310883774484) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 1040503) (lf 6493947549655459119124) (lf 1040503) (lf 1040503))) (node (node (lf 10805780629) (lf 123151745204231) (lf 127558114541656) (lf 10805780629)) (node (lf 1126002723126591642) (lf 1008905280094470196) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1826911) (lf 1022431476434206768) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 990876590483390486) (lf 3178761) (lf 3178761))) (node (node (lf 2617548835) (lf 123154362925152) (lf 2617548835) (lf 2617548835)) (node (lf 15503909063) (lf 8486466146488078221370) (lf 15503909063) (lf 15503909063)) (node (lf 134705812644037) (lf 8191029985643268849676) (lf 134705812644037) (lf 134705812644037)) (node (lf 3309881) (lf 846761396502233114) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1253521) (lf 3391859) (lf 7969840206738331500580) (lf 1253521)) (node (lf 11068532865973654683660) (lf 1135026961187029020) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 62127843418185) (lf 1035947768579670106) (lf 62127843418185) (lf 62127843418185)) (node (lf 2089199) (lf 990874390923231246) (lf 2089199) (lf 2089199))) (node (node (lf 7674638256168252850316) (lf 139647037456412) (lf 7674692312553558081592) (lf 7674638256168252850316)) (node (lf 101716973625493) (lf 1008901981559586862) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415303) (lf 1022420479572934678) (lf 135804250415303) (lf 135804250415303)) (node (lf 206716105818168) (lf 7674566191972782178324) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 12550627467) (lf 963872583899070522) (lf 12550627467) (lf 12550627467)) (node (lf 138551150198964) (lf 1135009369000722486) (lf 138551150198964) (lf 138551150198964)) (node (lf 17114587355) (lf 127558584074300) (lf 17114587355) (lf 17114587355)) (node (lf 3227925) (lf 8191102048734865047574) (lf 3227925) (lf 3227925))) (node (node (lf 125906229436579) (lf 139646903238768) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564335817) (lf 1026922977138868282) (lf 14564335817) (lf 14564335817)) (node (lf 128108608413863) (lf 720652910354235404) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227973) (lf 127558114033690) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 7969732118148251156512) (lf 155653)) (node (lf 1026919682161262724) (lf 95661135872028) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6107537483) (lf 9371981919621785370682) (lf 6107537483) (lf 6107537483)) (node (lf 9076870067985174806694) (lf 1044923083875680268) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1646761) (lf 3252619) (lf 990906278237306916) (lf 1646761)) (node (lf 26941189316623) (lf 1135030259721961500) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192721) (lf 9372081016405773746266) (lf 62128917192721) (lf 62128917192721)) (node (lf 1657386792662171696) (lf 693632412101591054) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10134659219) (lf 837765197128482862) (lf 936849882932035640) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 9371972905825460846638) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 1022439171270885398) (lf 135804116066455) (lf 135804116066455)) (node (lf 1024123) (lf 6493992585651732906004) (lf 1024123) (lf 1024123))) (node (node (lf 18143888236557) (lf 1026922978548154426) (lf 18143888236557) (lf 18143888236557)) (node (lf 1432179320012849198) (lf 1026932871938015286) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 17114587351) (lf 124809335324742) (lf 17114587351) (lf 17114587351)) (node (lf 3211543) (lf 8191147084731138834454) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204359) (lf 3227993) (lf 828750296527601696) (lf 1204359)) (node (lf 1384489) (lf 1008905279020367900) (lf 1384489) (lf 1384489)) (node (lf 12248998395249496195084) (lf 9371927886321861476428) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 811051) (lf 7969786150348663422988) (lf 811051) (lf 811051))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 7969840207837843128358) (lf 7453250302387237781643)) (node (lf 1071952929991475342) (lf 8264952088618760306734) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1794259) (lf 1144040757645934694) (lf 1794259) (lf 1794259)) (node (lf 2007251) (lf 990888684574605326) (lf 2007251) (lf 2007251))) (node (node (lf 12147925139) (lf 918833288956182580) (lf 7969930291925018607676) (lf 12147925139)) (node (lf 93696104730988573316399126) (lf 8043618184630142189620) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384921) (lf 87967574507552) (lf 14564384921) (lf 14564384921)) (node (lf 16980484317) (lf 1044931880505704468) (lf 16980484317) (lf 16980484317))) (node (node (lf 14966595739) (lf 1135019265209892940) (lf 14966595739) (lf 14966595739)) (node (lf 97322144410151951708749891) (lf 1135026961187029046) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123709890961617) (lf 6936615359831718608908) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326241) (lf 990906277297782806) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1351813) (lf 3514795) (lf 7674728328156437577760) (lf 1351813)) (node (lf 15637881001) (lf 963872580610506780) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898132676) (lf 8412697199984778100822) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1663147) (lf 936825693676224524) (lf 1663147) (lf 1663147))) (node (node (lf 96216999387275) (lf 3624108039) (lf 8191183127821809025072) (lf 96216999387275)) (node (lf 3959873587) (lf 8264979110216524578862) (lf 3959873587) (lf 3959873587)) (node (lf 14564237461) (lf 124809334849548) (lf 14564237461) (lf 14564237461)) (node (lf 958517) (lf 127558113935374) (lf 958517) (lf 958517))) (node (node (lf 5972893719) (lf 1144013270459334708) (lf 15571058750) (lf 5972893719)) (node (lf 94905178124558541550665754) (lf 8486466143189543338036) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224362949183415074970) (lf 137999849865254) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2089185) (lf 120956211675156) (lf 2089185) (lf 2089185))) (node (node (lf 53328528777233) (lf 119855693824090) (lf 53328528777233) (lf 53328528777233)) (node (lf 8412634141899923931268) (lf 1144052852273938486) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876195) (lf 7969660049559096819724) (lf 1876195) (lf 1876195)) (node (lf 3522863) (lf 747682204699901978) (lf 3522863) (lf 3522863)))) (node (node (node (lf 598041) (lf 3506539) (lf 7969786163542802956324) (lf 598041)) (node (lf 837765199679471754) (lf 981902372551442460) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14966907023) (lf 1144031961552912470) (lf 14966907023) (lf 14966907023)) (node (lf 138554371768524) (lf 999920072951316492) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 5436088337) (lf 125351036682247) (lf 1044942877501194288) (lf 5436088337)) (node (lf 31339638464533) (lf 963865985285799982) (lf 31339638464533) (lf 31339638464533)) (node (lf 65427317923927) (lf 1022418280415428628) (lf 65427317923927) (lf 65427317923927)) (node (lf 8523800663) (lf 7969687075554907602964) (lf 8523800663) (lf 8523800663))) (node (node (lf 14564139161) (lf 8926396470) (lf 14564139161) (lf 14564139161)) (node (lf 4094124061) (lf 9371981916323250487348) (lf 4094124061) (lf 4094124061)) (node (lf 1576329145255452762) (lf 127558583975984) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 3326217) (lf 720658407912374294) (lf 3326217) (lf 3326217))) (node (node (lf 12013854883) (lf 1144037459715145824) (lf 12013854883) (lf 12013854883)) (node (lf 5973286983) (lf 8412697184591615311930) (lf 5973286983) (lf 5973286983)) (node (lf 9003056068993060733092) (lf 6789095450437302304780) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3506491) (lf 936833390257618970) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548871) (lf 3391821) (lf 747685503234785312) (lf 548871)) (node (lf 56628540153895) (lf 981880382318559260) (lf 56628540153895) (lf 56628540153895)) (node (lf 13758980291) (lf 8043744298613848326220) (lf 13758980291) (lf 13758980291)) (node (lf 1049465172316979368) (lf 7969732107153134878732) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1812045835) (lf 3449251) (lf 6936768496512700645414) (lf 1812045835)) (node (lf 34637770711055) (lf 1144039658134208540) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027432081) (lf 9371972933313251541088) (lf 14027432081) (lf 14027432081)) (node (lf 958563) (lf 7305631307199385174030) (lf 958563) (lf 958563))) (node (node (lf 10403111059) (lf 981880385204600878) (lf 990906279579484216) (lf 10403111059)) (node (lf 9002857885867424645268) (lf 1135002771931398190) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076770979996205891734) (lf 1022413882771505178) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072827) (lf 990882087907393556) (lf 2072827) (lf 2072827))) (node (node (lf 33537051025421) (lf 102263507779642) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548473) (lf 1144026463994478646) (lf 1548473) (lf 1548473)) (node (lf 53332690018337) (lf 1022439175163199568) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326231) (lf 7969822184643240591382) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597579) (lf 3359067) (lf 1044936279357587488) (lf 1597579)) (node (lf 3288670245) (lf 1144013269854748700) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082885) (lf 9298167931624653324364) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941731) (lf 6936804511016068513804) (lf 1941731) (lf 1941731))) (node (node (lf 5167521805) (lf 3473791) (lf 972868784883220518) (lf 5167521805)) (node (lf 7583703087) (lf 918829986595913774) (lf 7583703087) (lf 7583703087)) (node (lf 14430134467) (lf 1022395190134030348) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 846754799432466446) (lf 2023635) (lf 2023635))) (node (node (lf 10256632912558071889926) (lf 1008905279020367877) (lf 8191327249606954909756) (lf 10256632912558071889926)) (node (lf 3825655849) (lf 837768494254080052) (lf 3825655849) (lf 3825655849)) (node (lf 1794139) (lf 1022435873407041568) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 7969822183543728963604) (lf 2089087) (lf 2089087))) (node (node (lf 10403111055) (lf 1144026464598868044) (lf 10403111055) (lf 10403111055)) (node (lf 8338874188302428700867) (lf 123152819290166) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890896033) (lf 990869992742436876) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227943) (lf 1044957169407737878) (lf 3227943) (lf 3227943)))) (node (node (node (lf 319495) (lf 3457381) (lf 990900780410650656) (lf 319495)) (node (lf 352291) (lf 1035930175722176540) (lf 352291) (lf 352291)) (node (lf 8707854107422429315212) (lf 9371927891819419615318) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389533805) (lf 127552744570892) (lf 8389533805) (lf 8389533805))) (node (node (lf 1171595) (lf 102263641554972) (lf 7305757426680649449520) (lf 1171595)) (node (lf 12148170915) (lf 9297996778346138517550) (lf 12148170915) (lf 12148170915)) (node (lf 16443482261) (lf 1022405085873045518) (lf 16443482261) (lf 16443482261)) (node (lf 16980549861) (lf 7305586274501646270484) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825475609) (lf 112159112134710) (lf 990910678565584966) (lf 3825475609)) (node (lf 103916399648923) (lf 8265123228703135580212) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832853197) (lf 828759095103651888) (lf 14832853197) (lf 14832853197)) (node (lf 3195139) (lf 990906277163565076) (lf 3195139) (lf 3195139))) (node (node (lf 1297089471455658000) (lf 1135026961925505114) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 98531217821732469624815622) (lf 8486421110491804434490) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 6493929530858903093260) (lf 1876069) (lf 1876069)) (node (lf 3522869) (lf 792718200973688858) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1253511) (lf 3408241) (lf 6936804524210208047140) (lf 1253511)) (node (lf 3288637453) (lf 117655261069340) (lf 3288637453) (lf 3288637453)) (node (lf 999913480043151502) (lf 1008926170815397978) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7584210991) (lf 6051198666989325418510) (lf 7584210991) (lf 7584210991))) (node (node (lf 11879456911) (lf 9060614172) (lf 1044949474571059248) (lf 11879456911)) (node (lf 93091568025196665124454420) (lf 8412697177994545545262) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232641372183) (lf 1022435872601735188) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986667575) (lf 6051252713483388846100) (lf 7986667575) (lf 7986667575))) (node (node (lf 50031738707987) (lf 139646432886789) (lf 50031738707987) (lf 50031738707987)) (node (lf 8389107765) (lf 918836583665713206) (lf 8389107765) (lf 8389107765)) (node (lf 15101321435) (lf 1022435875017654328) (lf 15101321435) (lf 15101321435)) (node (lf 3162383) (lf 1044923084546768918) (lf 3162383) (lf 3162383))) (node (node (lf 3557072931) (lf 126452763590758) (lf 3557072931) (lf 3557072931)) (node (lf 13490512069) (lf 9371927876426256826426) (lf 13490512069) (lf 13490512069)) (node (lf 13208400242012121219110) (lf 7969687071156861091852) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3244351) (lf 127553684095002) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 286739) (lf 3539277) (lf 6789194540624220913696) (lf 286739)) (node (lf 96218610196643) (lf 95665028186140) (lf 96218610196643) (lf 96218610196643)) (node (lf 1794251) (lf 963882477960216652) (lf 1794251) (lf 1794251)) (node (lf 893027) (lf 747674508118507532) (lf 893027) (lf 893027))) (node (node (lf 9597722763) (lf 3219847) (lf 1044931881713664038) (lf 9597722763)) (node (lf 97318524477583) (lf 138546787516444) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085556881) (lf 1135030259722092640) (lf 123709085556881) (lf 123709085556881)) (node (lf 974931) (lf 1044923084009897998) (lf 974931) (lf 974931))) (node (node (lf 14161240211) (lf 1035923580733145134) (lf 127558114279480) (lf 14161240211)) (node (lf 34638441930775) (lf 918833285130797108) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287348809) (lf 138003474497562) (lf 53332287348809) (lf 53332287348809)) (node (lf 2072701) (lf 990883187419037716) (lf 2072701) (lf 2072701))) (node (node (lf 33537050976269) (lf 1144016568994218042) (lf 33537050976269) (lf 33537050976269)) (node (lf 12416589985) (lf 1035945568885194806) (lf 12416589985) (lf 12416589985)) (node (lf 1585320401457315872) (lf 127558584303704) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277083) (lf 990895282181341206) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 7969840204539308245024) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 119852807667740) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323589) (lf 9371972922318135263308) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958115) (lf 990893082486964236) (lf 1958115) (lf 1958115))) (node (node (lf 918813498284261508) (lf 8926396423) (lf 990910676418101286) (lf 918813498284261508)) (node (lf 7583703057) (lf 1026916379263418414) (lf 7583703057) (lf 7583703057)) (node (lf 14564352197) (lf 1022405085738827788) (lf 14564352197) (lf 14564352197)) (node (lf 2056371) (lf 1044938477172916238) (lf 2056371) (lf 2056371))) (node (node (lf 10268893331) (lf 1026919680013271092) (lf 1044957171957874748) (lf 10268893331)) (node (lf 11511025036863824265240) (lf 8043699249423435006004) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12765696389844702937114) (lf 1022408385884373028) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 14093884496544902529086) (lf 7674692292762348781588) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 87971266216078) (lf 1026938371710943318) (lf 87971266216078) (lf 87971266216078)) (node (lf 11953940559313576148996) (lf 125351842578486) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15101272225) (lf 6051198665889813790732) (lf 15101272225) (lf 15101272225)) (node (lf 3391789) (lf 6936696432321592819738) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1368199) (lf 3408231) (lf 1044949473497317408) (lf 1368199)) (node (lf 3154468875) (lf 963882476215304220) (lf 3154468875) (lf 3154468875)) (node (lf 14966988999) (lf 9298167937122211463254) (lf 14966988999) (lf 14966988999)) (node (lf 7315693645) (lf 7969885229540465754124) (lf 7315693645) (lf 7315693645))) (node (node (lf 1140973581) (lf 112159246352412) (lf 8191201142220318539824) (lf 1140973581)) (node (lf 837768498751226002) (lf 8265060175009817395246) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1098999269854691476) (lf 124809334865934) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16443547829) (lf 1044917586854330388) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805780631) (lf 119855693643830) (lf 999920077514719312) (lf 10805780631)) (node (lf 1126003273486450842) (lf 9298140896832749518900) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16980386013) (lf 846773495223779376) (lf 16980386013) (lf 16980386013)) (node (lf 3514795) (lf 127558113984532) (lf 3514795) (lf 3514795))) (node (node (lf 1319057) (lf 1035951068523839584) (lf 1319057) (lf 1319057)) (node (lf 14430036163) (lf 8043744288718243676218) (lf 14430036163) (lf 14430036163)) (node (lf 13134604257418382426148) (lf 7674521151578461880332) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3522871) (lf 828746997992718362) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1253509) (lf 3506545) (lf 1044936279626022948) (lf 1253509)) (node (lf 11068532865974057386020) (lf 1026940568519524380) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 1071978770662473870) (lf 1026940569324912730) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114718439) (lf 7969660050658608447502) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940557) (lf 138547525812252) (lf 999920075367235632) (lf 14026940557)) (node (lf 103915996995733) (lf 9371927869829187059758) (lf 103915996995733) (lf 103915996995733)) (node (lf 122610110881991) (lf 1022408384944848918) (lf 122610110881991) (lf 122610110881991)) (node (lf 139654554501334) (lf 6936696429023057936404) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 10404369013426366930954) (lf 918836587491065914) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 16980091067) (lf 1026922976333217846) (lf 16980091067) (lf 16980091067)) (node (lf 17114603743) (lf 1022435875286089788) (lf 17114603743) (lf 17114603743)) (node (lf 3326223) (lf 7305658333195195957270) (lf 3326223) (lf 3326223))) (node (node (lf 88255274414891845003001860) (lf 1144040758250029158) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027399365) (lf 9298167921729048674362) (lf 14027399365) (lf 14027399365)) (node (lf 131407277777095) (lf 6493974566855176880140) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424579) (lf 990910675612794906) (lf 3424579) (lf 3424579))))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 7969786161343779700768) (lf 1138821)) (node (lf 8486285992611741450374) (lf 837768490630152220) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679437) (lf 8412697194487219961932) (lf 1679437) (lf 1679437)) (node (lf 1007727) (lf 6936768482219049484300) (lf 1007727) (lf 1007727))) (node (node (lf 10403045515) (lf 3441021) (lf 8191183122324250886182) (lf 10403045515)) (node (lf 1071953480082866342) (lf 6862999539014284247086) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 5839151171) (lf 1135032458745348196) (lf 5839151171) (lf 5839151171)) (node (lf 679987) (lf 7969741115451901263886) (lf 679987) (lf 679987))) (node (node (lf 83417800140907063963435012) (lf 1144009971790233646) (lf 120958896029756) (lf 83417800140907063963435012)) (node (lf 34638307581975) (lf 1135006070465806388) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288921) (lf 1022413883174158368) (lf 6510288921) (lf 6510288921)) (node (lf 1711436586065690684) (lf 792714902438805524) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10478020865789331144716) (lf 1008918475777507404) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 103366442483872) (lf 1008926169741606966) (lf 103366442483872) (lf 103366442483872)) (node (lf 123710025179345) (lf 5460875833932270125068) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178785) (lf 120956345892886) (lf 3178785) (lf 3178785)))) (node (node (node (lf 303109) (lf 3375457) (lf 936836688792502304) (lf 303109)) (node (lf 12416524453) (lf 7516635164) (lf 12416524453) (lf 12416524453)) (node (lf 130306155323533) (lf 1135019264605814860) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859787) (lf 7969840193544191967244) (lf 1859787) (lf 1859787))) (node (node (lf 1215980696489771014) (lf 98959536390151) (lf 6936804530807277813808) (lf 1215980696489771014)) (node (lf 97318457376912) (lf 1144009971319881774) (lf 97318457376912) (lf 97318457376912)) (node (lf 14832836805) (lf 76972458229772) (lf 14832836805) (lf 14832836805)) (node (lf 9224480056518695862450) (lf 990906276760911886) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253401) (lf 98963563118599) (lf 127557308121150) (lf 1253401)) (node (lf 1531963) (lf 918833287546896436) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 1022439172210409508) (lf 121510733373595) (lf 121510733373595)) (node (lf 17114783983) (lf 1044938477575569428) (lf 17114783983) (lf 17114783983))) (node (node (lf 122056529330318) (lf 1144031962157006934) (lf 122056529330318) (lf 122056529330318)) (node (lf 15369543875) (lf 1135033558256894006) (lf 15369543875) (lf 15369543875)) (node (lf 827491) (lf 6936642381429482881036) (lf 827491) (lf 827491)) (node (lf 3522861) (lf 990879889286758426) (lf 3522861) (lf 3522861)))) (node (node (node (lf 204817) (lf 3359083) (lf 127558114082848) (lf 204817)) (node (lf 12550791339) (lf 1035940071326973980) (lf 12550791339) (lf 12550791339)) (node (lf 14966988943) (lf 1035945569556414550) (lf 14966988943) (lf 14966988943)) (node (lf 893005) (lf 1044949472155140108) (lf 893005) (lf 893005))) (node (node (lf 2214731789) (lf 123151744991237) (lf 999895880608235568) (lf 2214731789)) (node (lf 31339638579221) (lf 9371864819434403758126) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 1022405086275698708) (lf 1761367) (lf 1761367)) (node (lf 974951) (lf 6789095454835348815892) (lf 974951) (lf 974951))) (node (node (lf 12416393365) (lf 123154362794038) (lf 1044957173836922968) (lf 12416393365)) (node (lf 1548349) (lf 9298167918430513791028) (lf 1548349) (lf 1548349)) (node (lf 53332690034775) (lf 1022435874480783408) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211529) (lf 6051252714582900473878) (lf 3211529) (lf 3211529))) (node (node (lf 11208532131) (lf 1135030259721961477) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 963872582355566650) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134705812644005) (lf 1044917586317459468) (lf 134705812644005) (lf 134705812644005)) (node (lf 3359035) (lf 7674692296060883664922) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1384593) (lf 3424627) (lf 990895283120865316) (lf 1384593)) (node (lf 1433647) (lf 1144034160575987740) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 9298194960918998990938) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718383) (lf 8191029986742780477454) (lf 17114718383) (lf 17114718383))) (node (node (lf 1204243) (lf 810743599364210734) (lf 7969840217733447778360) (lf 1204243)) (node (lf 134702591025317) (lf 9298167915131978907694) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441649815) (lf 1022425977131155478) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693418338862694456) (lf 7969714097152671875092) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 14698111115) (lf 981886982274367546) (lf 14698111115) (lf 14698111115)) (node (lf 34638576148527) (lf 1144016568389681206) (lf 34638576148527) (lf 34638576148527)) (node (lf 1827035) (lf 122052435230782) (lf 1827035) (lf 1827035)) (node (lf 3277077) (lf 1044926383081701398) (lf 3277077) (lf 3277077))) (node (node (lf 125906229469349) (lf 139647037456496) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638077641) (lf 9298185936127558189114) (lf 15638077641) (lf 15638077641)) (node (lf 9076870068535266394310) (lf 7674566187574735667212) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260741) (lf 6125057710773940551712) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 548869) (lf 3260743) (lf 990882088712699936) (lf 548869)) (node (lf 1026919682362613892) (lf 837765192095219740) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 6107521091) (lf 1135009369001164858) (lf 6107521091) (lf 6107521091)) (node (lf 128108541542600) (lf 6789140486433576091660) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7379454317793767374980) (lf 3375481) (lf 1044949473765752868) (lf 7379454317793767374980)) (node (lf 34637904994319) (lf 1144037459110920220) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396644407632368042000) (lf 8486529217773582450784) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 13577312605488510795824) (lf 990876589946519566) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403094675) (lf 837765197262700590) (lf 120958627594296) (lf 10403094675)) (node (lf 9002857885867424759956) (lf 1035923579323858990) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571270) (lf 1130525562327777302) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1040507) (lf 738671706910261268) (lf 1040507) (lf 1040507))) (node (node (lf 33537319477275) (lf 1026922978682372154) (lf 33537319477275) (lf 33537319477275)) (node (lf 1432213954964701238) (lf 1035940071326974006) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 2089183) (lf 1022439174492110918) (lf 2089183) (lf 2089183)) (node (lf 3227927) (lf 1044931880639922198) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597575) (lf 3277145) (lf 7674674284960909033504) (lf 1597575)) (node (lf 2751782949) (lf 1035926877187244060) (lf 2751782949) (lf 2751782949)) (node (lf 12249124497688531386380) (lf 8412724216084984234060) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 614443) (lf 990888684440387596) (lf 614443) (lf 614443))) (node (node (lf 1155085) (lf 3383707) (lf 990895283255083046) (lf 1155085)) (node (lf 1450033) (lf 810743597954924590) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 9372081023002843512934) (lf 1728707) (lf 1728707)) (node (lf 2007219) (lf 8191147080333092323342) (lf 2007219) (lf 2007219))) (node (node (lf 12147957909) (lf 918833289090400308) (lf 990906279847919676) (lf 12147957909)) (node (lf 1515577) (lf 8264979113515059462196) (lf 1515577) (lf 1515577)) (node (lf 123709622509721) (lf 1022425977802244128) (lf 123709622509721) (lf 123709622509721)) (node (lf 16980484285) (lf 6936804515414115024916) (lf 16980484285) (lf 16980484285))) (node (node (lf 10805764239) (lf 1144026463994478597) (lf 10805764239) (lf 10805764239)) (node (lf 13356277955) (lf 1144034160575987766) (lf 13356277955) (lf 13356277955)) (node (lf 15101305049) (lf 639588117061419020) (lf 15101305049) (lf 15101305049)) (node (lf 3260709) (lf 1044949472826228758) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1613957) (lf 3375461) (lf 7969876233336327274528) (lf 1613957)) (node (lf 8560118009301034123428) (lf 981886979388424220) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8117504253868195217548) (lf 8486484176279750525014) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224444023323630321834) (lf 972854491232059404) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11745239183) (lf 9060139036) (lf 1044936280431329328) (lf 11745239183)) (node (lf 3959840803) (lf 8412553062806469427246) (lf 3959840803) (lf 3959840803)) (node (lf 16443449493) (lf 138003474382860) (lf 16443449493) (lf 16443449493)) (node (lf 8389566565) (lf 1044957168870866958) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214797333) (lf 102263507337270) (lf 1044949475913236548) (lf 2214797333)) (node (lf 94905178124558541550600218) (lf 963869283820683316) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956382669815962) (lf 1022425978204897318) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072801) (lf 999880487445446676) (lf 2072801) (lf 2072801))) (node (node (lf 1297054836503805968) (lf 119854284357639) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1630279) (lf 7896125300132025040954) (lf 1630279) (lf 1630279)) (node (lf 1892579) (lf 990873291277369356) (lf 1892579) (lf 1892579)) (node (lf 3309873) (lf 990883187821690906) (lf 3309873) (lf 3309873)))) (node (node (node (lf 598057) (lf 3539307) (lf 990888686051000356) (lf 598057)) (node (lf 4093992997) (lf 1008923970718318620) (lf 4093992997) (lf 4093992997)) (node (lf 16040648847) (lf 9372081014206750490710) (lf 16040648847) (lf 16040648847)) (node (lf 1957999) (lf 127558113918988) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 125353386082332) (lf 7674737344151785357360) (lf 5436219409)) (node (lf 33538661720085) (lf 9298122879135705120814) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232775720983) (lf 846758100450377748) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800631) (lf 990876590349172756) (lf 8523800631) (lf 8523800631))) (node (node (lf 7969822190145161576596) (lf 9060614198) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8389107771) (lf 1135006070466281524) (lf 8389107771) (lf 8389107771)) (node (lf 1576329145255452758) (lf 846777891659677752) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3195149) (lf 7674566193072293806102) (lf 3195149) (lf 3195149))) (node (node (lf 12013887651) (lf 125353251962980) (lf 12013887651) (lf 12013887651)) (node (lf 5436416069) (lf 8486484160886587736122) (lf 5436416069) (lf 5436416069)) (node (lf 9003074083391570215076) (lf 6936669403027247153164) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522875) (lf 972862187813453850) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155659) (lf 3440973) (lf 7969741125347505913888) (lf 155659)) (node (lf 56628540203047) (lf 1008901980485435420) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698520779) (lf 8265105227498765598796) (lf 14698520779) (lf 14698520779)) (node (lf 128108541313192) (lf 990882087370522636) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1812062219) (lf 3473785) (lf 792724798043455526) (lf 1812062219)) (node (lf 61026049777679) (lf 126451354222620) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101206729) (lf 1035951067114553440) (lf 15101206729) (lf 15101206729)) (node (lf 958547) (lf 7674566188674247294990) (lf 958547) (lf 958547))) (node (node (lf 12013723795) (lf 981880385338818606) (lf 1044949475107930168) (lf 12013723795)) (node (lf 34638441930803) (lf 1144009971320356910) (lf 34638441930803) (lf 34638441930803)) (node (lf 9076798002144061472918) (lf 846761398985261082) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2089211) (lf 747678906165018644) (lf 2089211) (lf 2089211))) (node (node (lf 18143888187405) (lf 102263641997370) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685025441) (lf 981902372551442486) (lf 12685025441) (lf 12685025441)) (node (lf 53332689952801) (lf 127558584238160) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162395) (lf 990893083158052886) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335443) (lf 3391835) (lf 846764695037116448) (lf 1335443)) (node (lf 3825541157) (lf 102258474139676) (lf 3825541157) (lf 3825541157)) (node (lf 114912724082829) (lf 9371954907919625748556) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056429) (lf 828739301411323916) (lf 2056429) (lf 2056429))) (node (node (lf 5167620109) (lf 3506559) (lf 120957419634726) (lf 5167620109)) (node (lf 62125695688745) (lf 963865983540707374) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430134419) (lf 1022398488668962828) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 7674692289463813898254) (lf 2023603) (lf 2023603))) (node (node (lf 10256777027746147745798) (lf 1008905281503756340) (lf 1044953873422942268) (lf 10256777027746147745798)) (node (lf 3825655833) (lf 9297996781644673400884) (lf 3825655833) (lf 3825655833)) (node (lf 50033349713947) (lf 124809335013408) (lf 50033349713947) (lf 50033349713947)) (node (lf 69826975096895) (lf 990893083023835156) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14966546583) (lf 981902375437156438) (lf 14966546583) (lf 14966546583)) (node (lf 1613893) (lf 1135030259721961526) (lf 1613893) (lf 1613893)) (node (lf 15101304993) (lf 5534689831825006821388) (lf 15101304993) (lf 15101304993)) (node (lf 3260711) (lf 6125039693076896153626) (lf 3260711) (lf 3260711)))) (node (node (node (lf 581639) (lf 3506533) (lf 1044943975939096608) (lf 581639)) (node (lf 483371) (lf 102262098051100) (lf 483371) (lf 483371)) (node (lf 8707854109071898083468) (lf 8412724221582542372950) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194637) (lf 990899679556829196) (lf 7584194637) (lf 7584194637))) (node (node (lf 11745222795) (lf 112155286536197) (lf 7674692308155511570480) (lf 11745222795)) (node (lf 12148170899) (lf 9371783754641110941742) (lf 12148170899) (lf 12148170899)) (node (lf 16443285653) (lf 1022413881966198798) (lf 16443285653) (lf 16443285653)) (node (lf 2072821) (lf 7674521155976508391444) (lf 2072821) (lf 2072821))) (node (node (lf 5972959257) (lf 112155286749191) (lf 990910679236673616) (lf 5972959257)) (node (lf 103916399583387) (lf 8412697181293080428596) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353243) (lf 1022418282294476848) (lf 16980353243) (lf 16980353243)) (node (lf 3227907) (lf 1044949472692011028) (lf 3227907) (lf 3227907))) (node (node (lf 1297089471455625232) (lf 1144034160575987717) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12027736550504451858438) (lf 918836586081779770) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 59930162274341) (lf 6936651388628737638412) (lf 59930162274341) (lf 59930162274341)) (node (lf 3408183) (lf 7674638252865355120666) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1384583) (lf 3441009) (lf 828752495550857252) (lf 1384583)) (node (lf 4094042125) (lf 1135024762163740700) (lf 4094042125) (lf 4094042125)) (node (lf 1071971074081079438) (lf 9298167939321234718810) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 8523735143) (lf 6124985643284297842702) (lf 8523735143) (lf 8523735143))) (node (node (lf 14026940559) (lf 138546786828293) (lf 990910677089189936) (lf 14026940559)) (node (lf 101716973740197) (lf 8486484154289517969454) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151174) (lf 124809334915092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783975) (lf 6125039689778361270292) (lf 17114783975) (lf 17114783975))) (node (node (lf 50031738707979) (lf 139646903238710) (lf 50031738707979) (lf 50031738707979)) (node (lf 68723570810909) (lf 963872580610506806) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101321431) (lf 127558584041528) (lf 15101321431) (lf 15101321431)) (node (lf 3211535) (lf 7674584207470803320854) (lf 3211535) (lf 3211535))) (node (node (lf 6778331173) (lf 126452897808486) (lf 6778331173) (lf 6778331173)) (node (lf 14027399367) (lf 8412724206189379584058) (lf 14027399367) (lf 14027399367)) (node (lf 13208400238163494748198) (lf 990876589812301836) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3277119) (lf 990899680496353306) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 548883) (lf 3244369) (lf 6936768493214165762080) (lf 548883)) (node (lf 127005338443943) (lf 1135002771930857500) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663115) (lf 9298122895628379537484) (lf 1663115) (lf 1663115)) (node (lf 893003) (lf 7674593209172499939340) (lf 893003) (lf 893003))) (node (node (lf 10403029131) (lf 3375485) (lf 6936804525309719674918) (lf 10403029131)) (node (lf 96218744414351) (lf 139646433361948) (lf 96218744414351) (lf 96218744414351)) (node (lf 1008921229187940496) (lf 1144037459111051360) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974899) (lf 6936714440123032567822) (lf 974899) (lf 974899))) (node (node (lf 7748434236364146507923) (lf 95666438012974) (lf 1044957171689439288) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 963869282075590708) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288983) (lf 127558583795738) (lf 6510288983) (lf 6510288983)) (node (lf 1711436586065756268) (lf 1044926382947483668) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10477894764999764770828) (lf 963882479369502796) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1515697) (lf 117655261069366) (lf 1515697) (lf 1515697)) (node (lf 1585320401457250336) (lf 124809469722718) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375389) (lf 8191201127926667378710) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3539291) (lf 990895282852429856) (lf 1089541)) (node (lf 12416524455) (lf 123151745204252) (lf 12416524455) (lf 12416524455)) (node (lf 114912724033677) (lf 1035940071998275660) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056431) (lf 1044936278015410188) (lf 2056431) (lf 2056431))) (node (node (lf 112159649513604) (lf 95666437472284) (lf 8191327237512327004198) (lf 112159649513604)) (node (lf 11216124826914795094032) (lf 1035923578652377134) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564352149) (lf 1022413881831981068) (lf 14564352149) (lf 14564352149)) (node (lf 1859795) (lf 999877188910563342) (lf 1859795) (lf 1859795))) (node (node (lf 14429659287) (lf 1035926879268028468) (lf 972885277557686334) (lf 14429659287)) (node (lf 12416622761) (lf 8265060178308352278580) (lf 12416622761) (lf 12416622761)) (node (lf 12765696388194831515674) (lf 1022413883442593828) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14093884496544902398014) (lf 7969840197942238478356) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 999887088542466190) (lf 117656670568534) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 11953940561512800755716) (lf 1135032458745249846) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15101206689) (lf 6124985642184786214924) (lf 15101206689) (lf 15101206689)) (node (lf 3440941) (lf 720660606935629850) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1630343) (lf 3424615) (lf 990910676015448096) (lf 1630343)) (node (lf 3959775267) (lf 981896874993221660) (lf 3959775267) (lf 3959775267)) (node (lf 16040730823) (lf 9371954913417183887446) (lf 16040730823) (lf 16040730823)) (node (lf 893029) (lf 990900779068473356) (lf 893029) (lf 893029))) (node (node (lf 2214731791) (lf 117656804573212) (lf 1044938479454617648) (lf 2214731791)) (node (lf 1482805) (lf 8412634127599762243630) (lf 1482805) (lf 1482805)) (node (lf 1098997070428668052) (lf 127558583697422) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2007221) (lf 5903651739295679725588) (lf 2007221) (lf 2007221))) (node (node (lf 12416393367) (lf 123151745204229) (lf 127558114476112) (lf 12416393367)) (node (lf 1126003273486385306) (lf 9371927873127721943092) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 16980353229) (lf 1130506872374657072) (lf 16980353229) (lf 16980353229)) (node (lf 3547567) (lf 1044957169273520148) (lf 3547567) (lf 3547567))) (node (node (lf 1843361) (lf 1035951068658057312) (lf 1843361) (lf 1843361)) (node (lf 15503777987) (lf 8265105217603160948794) (lf 15503777987) (lf 15503777987)) (node (lf 130307766132933) (lf 7969669056758351577100) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178809) (lf 990893083426488346) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1384581) (lf 3539313) (lf 846766894060372004) (lf 1384581)) (node (lf 11068532859376584917004) (lf 1035947767908483100) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 1712209) (lf 9298185953719744233562) (lf 1712209) (lf 1712209)) (node (lf 1958119) (lf 990873291411587086) (lf 1958119) (lf 1958119))) (node (node (lf 14027071633) (lf 139646432673797) (lf 1044957171152568368) (lf 14027071633)) (node (lf 99517816152213) (lf 8412724199592309817390) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653084887) (lf 1022413882503069718) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986683961) (lf 720657308400746516) (lf 7986683961) (lf 7986683961))) (node (node (lf 12550627475) (lf 918836587625283642) (lf 12550627475) (lf 12550627475)) (node (lf 139100906021045) (lf 1035930175722176566) (lf 139100906021045) (lf 139100906021045)) (node (lf 14967070935) (lf 138003474776124) (lf 14967070935) (lf 14967070935)) (node (lf 3178773) (lf 7674593214670058078230) (lf 3178773) (lf 3178773))) (node (node (lf 99517145063587) (lf 138547391594608) (lf 99517145063587) (lf 99517145063587)) (node (lf 14564270277) (lf 9371954898024021098554) (lf 14564270277) (lf 14564270277)) (node (lf 135805324288199) (lf 6789122472035066576908) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178821) (lf 1044953871141240858) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 990888685782564896) (lf 1204357)) (node (lf 1035920284480454790) (lf 918833285130780700) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535388921925) (lf 8486484170782192386124) (lf 44535388921925) (lf 44535388921925)) (node (lf 909387) (lf 792710504392294412) (lf 909387) (lf 909387))) (node (node (lf 13624270987) (lf 3473789) (lf 1044936279760240678) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 7527082325669036064814) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107586627) (lf 1144039658134306916) (lf 6107586627) (lf 6107586627)) (node (lf 111830139851395718072385586) (lf 8191102044336818536462) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10182728842672787832836) (lf 1144009971924451374) (lf 999902477678002236) (lf 10182728842672787832836)) (node (lf 93696104730989123407855654) (lf 1144013269854765108) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691792317210438467608) (lf 828750299010629664) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 14020088513050675347516) (lf 7305703368091958116372) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10478020867438799912972) (lf 1026932874152804428) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1597507) (lf 1026940568519524406) (lf 1597507) (lf 1597507)) (node (lf 15101321433) (lf 5903597691702104670220) (lf 15101321433) (lf 15101321433)) (node (lf 3211553) (lf 7969876227838769135638) (lf 3211553) (lf 3211553)))) (node (node (node (lf 565253) (lf 3408225) (lf 972865486348337184) (lf 565253)) (node (lf 15637749925) (lf 138546787041308) (lf 15637749925) (lf 15637749925)) (node (lf 130306960629957) (lf 1144026463994773580) (lf 130306960629957) (lf 130306960629957)) (node (lf 1859755) (lf 990895281510252556) (lf 1859755) (lf 1859755))) (node (node (lf 9961448974183116652550) (lf 98965106622492) (lf 828759092620623920) (lf 9961448974183116652550)) (node (lf 1466419) (lf 7527109347266800336942) (lf 1466419) (lf 1466419)) (node (lf 16443482329) (lf 1022425976460066828) (lf 16443482329) (lf 16443482329)) (node (lf 2007157) (lf 1044949472289357838) (lf 2007157) (lf 2007157))) (node (node (lf 1677910037) (lf 98965107114036) (lf 120960775290942) (lf 1677910037)) (node (lf 34638710399003) (lf 9371864822732938641460) (lf 34638710399003) (lf 34638710399003)) (node (lf 9224371956933029675210) (lf 127558583877668) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1148555360443678942) (lf 891794094777942036) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 122056126677134) (lf 1008926172224684122) (lf 122056126677134) (lf 122056126677134)) (node (lf 13758963909) (lf 1144040757645852726) (lf 13758963909) (lf 13758963909)) (node (lf 843875) (lf 666609714825691148) (lf 843875) (lf 843875)) (node (lf 3359023) (lf 990882088310046746) (lf 3359023) (lf 3359023)))) (node (node (node (lf 335889) (lf 3391851) (lf 747687702258040868) (lf 335889)) (node (lf 11745452171) (lf 112157702848540) (lf 11745452171) (lf 11745452171)) (node (lf 16040730767) (lf 9298194958719975735382) (lf 16040730767) (lf 16040730767)) (node (lf 16980484325) (lf 990910674673270796) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288473613) (lf 123151744991239) (lf 127555160490032) (lf 3288473613)) (node (lf 33538661834773) (lf 8043744282121173909550) (lf 33538661834773) (lf 33538661834773)) (node (lf 52232775721043) (lf 1022407285298987028) (lf 52232775721043) (lf 52232775721043)) (node (lf 974935) (lf 6936669407425293664276) (lf 974935) (lf 974935))) (node (node (lf 14563877013) (lf 125353251864630) (lf 127558248792158) (lf 14563877013)) (node (lf 4094124085) (lf 9371954894725486215220) (lf 4094124085) (lf 4094124085)) (node (lf 69825498701915) (lf 124809335144496) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227913) (lf 6125039690877872898070) (lf 3227913) (lf 3227913))) (node (node (lf 11476967587) (lf 1135030260326170720) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 9298122885732774887482) (lf 1646665) (lf 1646665)) (node (lf 128108474179749) (lf 5903651734897633214476) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391803) (lf 7969840201240773361690) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646737) (lf 3473779) (lf 8191201135623248773156) (lf 1646737)) (node (lf 26941189349415) (lf 1026943867054456860) (lf 26941189349415) (lf 26941189349415)) (node (lf 53331750395921) (lf 9371981937213971415130) (lf 53331750395921) (lf 53331750395921)) (node (lf 1958063) (lf 6125012664882062114830) (lf 1958063) (lf 1958063))) (node (node (lf 1543675923) (lf 95666437537838) (lf 990895284463042616) (lf 1543675923)) (node (lf 103915996881045) (lf 9371954891426951331886) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415255) (lf 1022431474689376278) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693418338862694456) (lf 990879888884105236) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 14698373275) (lf 981886982408585274) (lf 14698373275) (lf 14698373275)) (node (lf 69823216705591) (lf 963882476215304246) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114587355) (lf 15571116094) (lf 17114587355) (lf 17114587355)) (node (lf 3293461) (lf 6936768487716607623190) (lf 3293461) (lf 3293461))) (node (node (lf 810740302977712260) (lf 1144052852743716988) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 15638143177) (lf 9371972912422530613306) (lf 15638143177) (lf 15638143177)) (node (lf 9076870068535266394278) (lf 7969714092754625363980) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342661) (lf 6493992592248802672672) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90119) (lf 3342663) (lf 1044925284241145888) (lf 90119)) (node (lf 1368103) (lf 918829986595848220) (lf 1368103) (lf 1368103)) (node (lf 6107521035) (lf 1144016568390123578) (lf 6107521035) (lf 6107521035)) (node (lf 128108541542568) (lf 6936714439023520940044) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1138699) (lf 3408249) (lf 990910676283883556) (lf 1138699)) (node (lf 34637770743847) (lf 125351842578460) (lf 34637770743847) (lf 34637770743847)) (node (lf 14027432137) (lf 1026943867859796064) (lf 14027432137) (lf 14027432137)) (node (lf 1657386792527724592) (lf 6125039686479826386958) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 12013707411) (lf 918829990421299246) (lf 999900278654746680) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 9298194936729743179822) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8191327264458147414166) (lf 127558583762966) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007707) (lf 7231862348601457147924) (lf 1007707) (lf 1007707))) (node (node (lf 15944730714125) (lf 1035930177802911802) (lf 15944730714125) (lf 15944730714125)) (node (lf 1432213954964668462) (lf 112157702848566) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1843297) (lf 127558584156230) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 6936804516513626652694) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204363) (lf 3293529) (lf 7969822190140798730272) (lf 1204363)) (node (lf 3288670247) (lf 98963563118620) (lf 3288670247) (lf 3288670247)) (node (lf 12249124496039062568972) (lf 8486511192379956658252) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 109412288176133264657432618) (lf 8191147079233580695564) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1946296333) (lf 3408255) (lf 8191201136722760400934) (lf 1946296333)) (node (lf 3288719401) (lf 9297969756748374245422) (lf 3288719401) (lf 3288719401)) (node (lf 1728659) (lf 1144052852273938544) (lf 1728659) (lf 1728659)) (node (lf 2056439) (lf 1044931880103051278) (lf 2056439) (lf 2056439))) (node (node (lf 810731505810817156) (lf 963869285229969460) (lf 1044949475376365628) (lf 810731505810817156)) (node (lf 31339772813353) (lf 8412553066105004310580) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101272217) (lf 1022431475360464928) (lf 15101272217) (lf 15101272217)) (node (lf 16980353213) (lf 828743699457835028) (lf 16980353213) (lf 16980353213))) (node (node (lf 14966595735) (lf 1144026464464650316) (lf 14966595735) (lf 14966595735)) (node (lf 13624713411) (lf 1026943867054456886) (lf 13624713411) (lf 13624713411)) (node (lf 123709890961569) (lf 7674485122781442850828) (lf 123709890961569) (lf 123709890961569)) (node (lf 3309861) (lf 990910675344359446) (lf 3309861) (lf 3309861)))) (node (node (node (lf 122887) (lf 3391845) (lf 990899680899006496) (lf 122887)) (node (lf 1400875) (lf 1008908577555300380) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 981902374027870294) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 120955674804236) (lf 1941613) (lf 1941613))) (node (node (lf 1187983) (lf 102258473926661) (lf 846773491130138672) (lf 1187983)) (node (lf 3959840787) (lf 8486340039101441851438) (lf 3959840787) (lf 3959840787)) (node (lf 16443482309) (lf 1022439170599796748) (lf 16443482309) (lf 16443482309)) (node (lf 8389566517) (lf 5903633724897170210836) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410069) (lf 102263641554998) (lf 1044953873959813188) (lf 3825410069)) (node (lf 94905178115550791936065562) (lf 9298122882434240004148) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101305051) (lf 1022435873809694758) (lf 15101305051) (lf 15101305051)) (node (lf 17047716064) (lf 127553281441812) (lf 17047716064) (lf 17047716064))) (node (node (lf 10625756950164750401552) (lf 119855828041818) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12027664485213765386246) (lf 8043699252721969889338) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1859779) (lf 8191020978444014092300) (lf 1859779) (lf 1859779)) (node (lf 3424565) (lf 8191102050933888303130) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79791760605869320014184452) (lf 3285391) (lf 8191147092427720228900) (lf 79791760605869320014184452)) (node (lf 2885984269) (lf 1026938369496236060) (lf 2885984269) (lf 2885984269)) (node (lf 16040845455) (lf 8412724223781565628506) (lf 16040845455) (lf 16040845455)) (node (lf 7584211047) (lf 1044957168736649228) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956877) (lf 126452897726492) (lf 990906279042613296) (lf 9731956877)) (node (lf 93091568025198314593337380) (lf 9371909855430677545006) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 1022420479438716948) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 8191048004439824875540) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269787) (lf 138547391594550) (lf 1269787) (lf 1269787)) (node (lf 68723570860061) (lf 1144013269855240244) (lf 68723570860061) (lf 68723570860061)) (node (lf 123710025195735) (lf 1022420481854636088) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244301) (lf 7969714098252183502870) (lf 3244301) (lf 3244301))) (node (node (lf 8338730055520019054755) (lf 1135032459349426276) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286981) (lf 981886980865081402) (lf 5973286981) (lf 5973286981)) (node (lf 1892455) (lf 693631312589963276) (lf 1892455) (lf 1892455)) (node (lf 3162431) (lf 120956614328346) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 286731) (lf 3457357) (lf 990883188224344096) (lf 286731)) (node (lf 88858040197222780681601030) (lf 1026916379263352860) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980235) (lf 8412679180088710447180) (lf 13758980235) (lf 13758980235)) (node (lf 128108407095464) (lf 8191093036038052151308) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 2885902347) (lf 3506553) (lf 990888686185218086) (lf 2885902347)) (node (lf 91277957943850287122169894) (lf 1135033558256893980) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101206673) (lf 9298194964217533874272) (lf 15101206673) (lf 15101206673)) (node (lf 958515) (lf 7969714093854136991758) (lf 958515) (lf 958515))) (node (node (lf 14161207443) (lf 1008901980485435399) (lf 990910677626060856) (lf 14161207443)) (node (lf 31339772796967) (lf 9372080992216517935150) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798001593970114710) (lf 1022420479841370138) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056411) (lf 7305658332095684329492) (lf 2056411) (lf 2056411))) (node (node (lf 33537319477269) (lf 1135009369605242938) (lf 33537319477269) (lf 33537319477269)) (node (lf 1548465) (lf 1008923970718318646) (lf 1548465) (lf 1548465)) (node (lf 53332287299617) (lf 124809335472216) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195163) (lf 846759197478977558) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597587) (lf 3440987) (lf 7231970441589584003104) (lf 1597587)) (node (lf 3825606697) (lf 112155286749212) (lf 3825606697) (lf 3825606697)) (node (lf 121509793849485) (lf 8486529206778466173004) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941707) (lf 7674674273965792755724) (lf 1941707) (lf 1941707))) (node (node (lf 81000833945388945089052676) (lf 3539327) (lf 999890383050096678) (lf 81000833945388945089052676)) (node (lf 62125695688721) (lf 981880382318624814) (lf 62125695688721) (lf 62125695688721)) (node (lf 14698569923) (lf 1022399588180606988) (lf 14698569923) (lf 14698569923)) (node (lf 2056419) (lf 990895281644470286) (lf 2056419) (lf 2056419))) (node (node (lf 84023517546404981246148614) (lf 1008905279020367879) (lf 999920076172542012) (lf 84023517546404981246148614)) (node (lf 3825639465) (lf 9371783757939645825076) (lf 3825639465) (lf 3825639465)) (node (lf 12765696389844703002698) (lf 138003474546720) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 69826438225983) (lf 1044936278552281108) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14966546575) (lf 1008923973201428566) (lf 14966546575) (lf 14966546575)) (node (lf 55530505183301) (lf 1144037459110920246) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101272273) (lf 5682263784414951669772) (lf 15101272273) (lf 15101272273)) (node (lf 3309863) (lf 6493974574551758274586) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1171591) (lf 3539301) (lf 7969930276531855818784) (lf 1171591)) (node (lf 3154468899) (lf 1135009369000722460) (lf 3154468899) (lf 3154468899)) (node (lf 14027415751) (lf 8486511197877514797142) (lf 14027415751) (lf 14027415751)) (node (lf 925805) (lf 1044942875085275148) (lf 925805) (lf 925805))) (node (node (lf 1433743) (lf 112159112134684) (lf 7969840213335401267248) (lf 1433743)) (node (lf 12550824099) (lf 7896125293534955274286) (lf 12550824099) (lf 12550824099)) (node (lf 1098999269854691524) (lf 1022425976594284558) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16980549813) (lf 7969669061156398088212) (lf 16980549813) (lf 16980549813))) (node (node (lf 5973155865) (lf 117656670355510) (lf 8191327260602071187536) (lf 5973155865)) (node (lf 102816351084699) (lf 8486484157588052852788) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053766861) (lf 846773493613166640) (lf 139103053766861) (lf 139103053766861)) (node (lf 3260675) (lf 990910675210141716) (lf 3260675) (lf 3260675))) (node (node (lf 10625756950164750401552) (lf 1144034161180262490) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14430052551) (lf 9298077849736501100602) (lf 14430052551) (lf 14430052551)) (node (lf 64328208785445) (lf 675616914080448524) (lf 64328208785445) (lf 64328208785445)) (node (lf 3424567) (lf 990888685379911706) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1646727) (lf 3457393) (lf 7674674287159932289060) (lf 1646727)) (node (lf 4093943821) (lf 1144031961552699420) (lf 4093943821) (lf 4093943821)) (node (lf 1071978771065159822) (lf 9371954915616207143002) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7449927727) (lf 6789068429939049660430) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805715085) (lf 138547391594524) (lf 8191327243009885143088) (lf 10805715085)) (node (lf 101716973740181) (lf 981880383795314734) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151126) (lf 127558583746580) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783959) (lf 6493974571253223391252) (lf 17114783959) (lf 17114783959))) (node (node (lf 10404224881745549475850) (lf 139646432886791) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 8389107741) (lf 981886979388424246) (lf 8389107741) (lf 8389107741)) (node (lf 15101321431) (lf 882808887701962812) (lf 15101321431) (lf 15101321431)) (node (lf 3244303) (lf 8191093041535610290198) (lf 3244303) (lf 3244303))) (node (node (lf 55528894308389) (lf 1135033558861054054) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564270279) (lf 8486511182484352008250) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563297027211302) (lf 1044919785340747788) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3350935) (lf 990900780007997466) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548899) (lf 3342673) (lf 792721499508572192) (lf 548899)) (node (lf 127005338427555) (lf 1144009971319816220) (lf 127005338427555) (lf 127005338427555)) (node (lf 14698504387) (lf 9371909871923351961676) (lf 14698504387) (lf 14698504387)) (node (lf 892971) (lf 990883186882166796) (lf 892971) (lf 892971))) (node (node (lf 11476770955) (lf 3391869) (lf 7674674288259443916838) (lf 11476770955)) (node (lf 131403384938639) (lf 1144052852273938460) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 9372081019704308629600) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 6936723447322287325198) (lf 811091) (lf 811091))) (node (node (lf 1220629) (lf 1135002772535476270) (lf 936852081955291196) (lf 1220629)) (node (lf 34638307680295) (lf 981883680853508148) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973401625) (lf 1022407286104293408) (lf 5973401625) (lf 5973401625)) (node (lf 14020088513050675347516) (lf 6789194534027151147028) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10478020867438799962132) (lf 981896877879017548) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1515681) (lf 1135024762163740726) (lf 1515681) (lf 1515681)) (node (lf 1585320401054597152) (lf 15571116252) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3490077) (lf 936831191234363414) (lf 3490077) (lf 3490077)))) (node (node (node (lf 106501) (lf 3162463) (lf 8191201133424225517600) (lf 106501)) (node (lf 15637749927) (lf 125351036895260) (lf 15637749927) (lf 15637749927)) (node (lf 130306960662733) (lf 9298194953222417596492) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958091) (lf 846753699920838668) (lf 1958091) (lf 1958091))) (node (node (lf 112159850864772) (lf 95666571690012) (lf 999920074696146982) (lf 112159850864772)) (node (lf 11879702697) (lf 95665028251694) (lf 11879702697) (lf 11879702697)) (node (lf 14832787653) (lf 846753702403866636) (lf 14832787653) (lf 14832787653)) (node (lf 1859763) (lf 990899679691046926) (lf 1859763) (lf 1859763))) (node (node (lf 14429642899) (lf 98963563118597) (lf 120959567183934) (lf 14429642899)) (node (lf 12416622745) (lf 8412634130898297126964) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825607806998102042) (lf 1022418281489170468) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544365527102) (lf 990895282047123476) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 122056529363094) (lf 1135024762768031830) (lf 122056529363094) (lf 122056529363094)) (node (lf 13758931139) (lf 1144039658134208566) (lf 13758931139) (lf 13758931139)) (node (lf 8302034753247350751392) (lf 6493920523659648335884) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3457325) (lf 7674566195271317061658) (lf 3457325) (lf 3457325)))) (node (node (node (lf 139271) (lf 3457383) (lf 1044953871543894048) (lf 139271)) (node (lf 3959775243) (lf 1008918473160097820) (lf 3959775243) (lf 3959775243)) (node (lf 14027382927) (lf 1026938370301657174) (lf 14027382927) (lf 14027382927)) (node (lf 8389501005) (lf 7969930265536739541004) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288473615) (lf 119852807454725) (lf 936845484885524528) (lf 3288473615)) (node (lf 33538930286643) (lf 918829989012013102) (lf 33538930286643) (lf 33538930286643)) (node (lf 1098999269451923604) (lf 1022401787740766228) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2023543) (lf 6125012668180596998164) (lf 2023543) (lf 2023543))) (node (node (lf 14563877015) (lf 123154228576310) (lf 999920078051590232) (lf 14563877015)) (node (lf 9224218816401005428890) (lf 8486511179185817124916) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1135030266232520908) (lf 1022425978875985968) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3383707) (lf 693636810148102166) (lf 3383707) (lf 3383707))) (node (node (lf 1335331) (lf 123154228707424) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 8412679170193105797178) (lf 127008023044291) (lf 127008023044291)) (node (lf 130307766132901) (lf 990874390789013516) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227961) (lf 8191183115727181119514) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1646725) (lf 3359091) (lf 7674692301558441803812) (lf 1646725)) (node (lf 11068532865974057385996) (lf 119854284357660) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 53331750395977) (lf 9371972930014716657754) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040911023) (lf 5903633721598635327502) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027202705) (lf 139646432673799) (lf 846777889176649784) (lf 14027202705)) (node (lf 103916265447573) (lf 8486511175887282241582) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881943) (lf 1022418280549646358) (lf 122610110881943) (lf 122610110881943)) (node (lf 206716105818200) (lf 7305631310497920057364) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 14698111123) (lf 963872583764852794) (lf 14698111123) (lf 14698111123)) (node (lf 16980091061) (lf 102262098051126) (lf 16980091061) (lf 16980091061)) (node (lf 14967070935) (lf 1022439173821022268) (lf 14967070935) (lf 14967070935)) (node (lf 3195157) (lf 990883187553255446) (lf 3195157) (lf 3195157))) (node (node (lf 125905424130211) (lf 138547525812336) (lf 125905424130211) (lf 125905424130211)) (node (lf 15638012101) (lf 8486529196882861523002) (lf 15638012101) (lf 15638012101)) (node (lf 135805324288167) (lf 6936696424625011425292) (lf 135805324288167) (lf 135805324288167)) (node (lf 3195205) (lf 999920073890840602) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3178841) (lf 1044931881311010848) (lf 1335429)) (node (lf 1035923583082487942) (lf 963869282075574300) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 44535388872717) (lf 981896876469731404) (lf 44535388872717) (lf 44535388872717)) (node (lf 909355) (lf 7305703363693911605260) (lf 909355) (lf 909355))) (node (node (lf 11476885643) (lf 3506557) (lf 846767993571999782) (lf 11476885643)) (node (lf 1071953480082866318) (lf 7896017207143898185774) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 6107586579) (lf 9372081021903331885156) (lf 6107586579) (lf 6107586579)) (node (lf 2023669) (lf 6936768483318561112078) (lf 2023669) (lf 2023669))) (node (node (lf 10182836929063844724740) (lf 98964972421172) (lf 127555965796412) (lf 10182836929063844724740)) (node (lf 93696104730989123407855638) (lf 7527109350565335220276) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272279) (lf 1022418281220735008) (lf 15101272279) (lf 15101272279)) (node (lf 16980549853) (lf 7674638249566820237332) (lf 16980549853) (lf 16980549853))) (node (node (lf 10805797015) (lf 1035940073407561804) (lf 10805797015) (lf 10805797015)) (node (lf 4765294659) (lf 1035947767908483126) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179297) (lf 6051171644292049518604) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244321) (lf 990900779739562006) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1155205) (lf 3473761) (lf 120957016981536) (lf 1155205)) (node (lf 12416589993) (lf 139646432886812) (lf 12416589993) (lf 12416589993)) (node (lf 121509793800333) (lf 9372081008709192351820) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056395) (lf 8191201122429109239820) (lf 2056395) (lf 2056395))) (node (node (lf 1215997189231337478) (lf 3624108037) (lf 7674674293757002055728) (lf 1215997189231337478)) (node (lf 3691421747) (lf 7896044228741662457902) (lf 3691421747) (lf 3691421747)) (node (lf 14832836757) (lf 1022431474018287628) (lf 14832836757) (lf 14832836757)) (node (lf 1024117) (lf 990910674807488526) (lf 1024117) (lf 1024117))) (node (node (lf 2214797335) (lf 1135006071070359604) (lf 999917870841004094) (lf 2214797335)) (node (lf 34638576115739) (lf 8043744285419708792884) (lf 34638576115739) (lf 34638576115739)) (node (lf 9224371956933029675162) (lf 1022418281623388198) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114833121) (lf 936830091722735636) (lf 17114833121) (lf 17114833121))) (node (node (lf 1318945) (lf 1026940570734198874) (lf 1318945) (lf 1318945)) (node (lf 15369576645) (lf 138546787516470) (lf 15369576645) (lf 15369576645)) (node (lf 811075) (lf 7231790286609372577804) (lf 811075) (lf 811075)) (node (lf 3440943) (lf 8191093043734633545754) (lf 3440943) (lf 3440943)))) (node (node (node (lf 598033) (lf 3441003) (lf 6789194542823244169252) (lf 598033)) (node (lf 12550758563) (lf 1135019264605519900) (lf 12550758563) (lf 12550758563)) (node (lf 13624729743) (lf 9371981935014948159574) (lf 13624729743) (lf 13624729743)) (node (lf 15906676941) (lf 8191327223218675843084) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957261) (lf 123154362794012) (lf 990899681972748336) (lf 5435957261)) (node (lf 33538930286629) (lf 8265105211006091182126) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106587207) (lf 1022408384810631188) (lf 48934106587207) (lf 48934106587207)) (node (lf 974903) (lf 693635710636474388) (lf 974903) (lf 974903))) (node (node (lf 12416458905) (lf 126452763508790) (lf 12416458905) (lf 12416458905)) (node (lf 33539064504349) (lf 9371972909123995729972) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825498701911) (lf 138003474677808) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260681) (lf 6493974572352735019030) (lf 3260681) (lf 3260681))) (node (node (lf 12013838499) (lf 1135030259721961479) (lf 12013838499) (lf 12013838499)) (node (lf 4899528773) (lf 9371909862027747311674) (lf 4899528773) (lf 4899528773)) (node (lf 9003074085041039229124) (lf 6125012663782550487052) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440955) (lf 990895282449776666) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1384601) (lf 3506547) (lf 936838887815757860) (lf 1384601)) (node (lf 34637904994347) (lf 1035951066443415580) (lf 34637904994347) (lf 34637904994347)) (node (lf 62127843418129) (lf 1135026961187209306) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856716849) (lf 6493947546356924235790) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1812111379) (lf 95666571755566) (lf 8191201146618365050936) (lf 1812111379)) (node (lf 134702322458773) (lf 1026916380069101614) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 1022435872735952918) (lf 118211661586583) (lf 118211661586583)) (node (lf 206716105588792) (lf 8191075026037589147668) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 981886983751221386) (lf 1008908580038639674) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 69823216705583) (lf 981896874993221686) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114587351) (lf 127558584139844) (lf 17114587351) (lf 17114587351)) (node (lf 3326229) (lf 7231916392896497319958) (lf 3326229) (lf 3326229))) (node (node (lf 1026913085091496068) (lf 1144052852877934716) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1663051) (lf 1035930176393625658) (lf 1663051) (lf 1663051)) (node (lf 8781695141208057757862) (lf 990879888347234316) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162439) (lf 6789140497428692369440) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p36626 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18323ecc8390fb148de24c84eea3a7147c8e952358bf2182a3abc7570f6120b64168730a137083484d520b8cd21cc2430c8610c4d478638886b9059e0b4490585448ea31d4444b482d8e0e228c45387570ea2225441691e10c2a1c6a8fcc7070806195c8fc52338e22096c1aa5231819e11ba917c3c1088520ae38387151056481a8e9c4a10a1120ae41587310eae1a248e9522d914a20aa903c7070a6614c430e92068e6f1c1439b519f8e22467a420c6e50e691c5638188a3114e1d5c3a88895105a1c523a9c75310811c5629985310c2a1a3438a522b8e561d1a914c6cd09a5489e19282a50735489625284a700650d663888358a4471c4439e450d8e2205f490145078a1a1aac28352218ce21c1437283810e65487e20a84110065487638287150f86486e38286e10cda1cca90cc2410c1517be2de85eea42f171433a83d90de2180a90ac2370462178210dc5c50b92086a909d1790e6148463ab885b0c4d20ce3a98832a41f2264416520d8832482e20b8032881f103c2058032a2fb45f4416520990aa22a2903c6930e6148162e385c90065480e25485770a89203e438880ea40302b421251ff8d0647f644b889910d5479e8b788688f7b193c8f386830f7a47ee4528868a3f3229c3a8882d11461d5c44a87150d1a14ba8fbc66923eb1c1439951f38cbe19128f8c5c30d9619742f051ef83c608828f6c0cf23d7096c14f51e9817211b23e1d1cd11451d563aa87c28f7f1efc42ac88b10a9479e12482ab051d479631c863506e60d4242ec85d0c4d478e313883110e221828f0c7070a5e1a3438c51df85860d028eec25105860d228edc64b23b31c0c38a51d7895214f2398c7050e61475623a8680a3a7225438a51d18a5e109441588a51011473e41591cd914a22523e0c8710f81472e10c86770439472602982190cee46623afc8670ebd0c2e021823103b60802180c3010d4a0c2a8e3c77711261e720b9c4a90a7d05c60b9800d02e1471606d81c4a387042408386baa1f70b241a842dd8d5a1ae428242dba3860b6c16e90faa3873cd416b8f2a89e313c427a86baa383407c117902aa0af415c1f49052a37f01040ad8084a35717e41f891aaa37b076c0ff51bb860a0c04369823d0c1546e636a8304a36f41241f290529a4b34941f08d26a36b19d42048644a357014c8d551b380a608d404251b1820a049a8d7c22f066546b6082815b024d46ae10e803107b546a602a83f10109469e2e2870d0dda1aea8d2c3fb0c1902c601f80b0a33308c48cc51a3801e000432a81f2a333014c0ed821c8fff22443ff44918922021238ec757112a1c728c4c7030fb61f8c3ab8753112a20cc29885330d1a185438e5171868e1a6c29a516387f60212309c6130e3a22543ab87db10ee0d04311869c8c27184c30b869d068221ec44587de986b128c2a3870f0ad246625dcc67d08e505ee0bb817b006527b645287da93d730d463c870f0b0e328c4f689eb22d2059c0bb817b02fa2ffc209857b22c645c42af8c5b23122c141bf867104a22ee48cac70505861b941a4918f0e654626067867d08de11cc1f683d30066172412c8645053e10dc15c8494a2e32a348b4817d17fe104c8b181670a9a45c28b1c57b0e1e458c8c4517199420d9c8b85189a34645028c0d19d0b2145f63a888a6a2d31c3c2bd84a323291506387857b0a81457e8af8544a2cf0f4c0194c35951a45a40b48bff0e22059c651855d0e0a1b6461a882d0ea2229c8b387310ce245f45824c3599461b64546916902d22ffc2ae8c3519421afc8c04c35951a45a40b48c3517fd45a66518a8d22d22ffc1b1855d0e0a093436c87dd22ea2ee23eec7050fba1f8c3a88753114e20cc398861d0a6545fe32d9188a2e3468c8c5516999462a348bf8757112a30d48b88ca0986b328c2ae8373186a45a28d1c37d177145fe2ae88a310561c1436c87310c3a45fc299816917fd468616483088bbf170c2ef519f86a60d5435286310e5146768b7883aa3371c3c25485752333104c29e51978e1e12a42ba9195882615128b8c70522e1464e2e183c10bc94646363865906d61c5a8c5c70523161d5c44a87190d121a3c39a8343231f229c8c6c8990fb9462e38287db11460d0c34a8734a31302b413c518785820d028c2c3f70c19460e382882b105a1d5c3a88895114e1c543088730a3031c148bf88a30eae225432c8714a2ff1c44382873122ce18743388533160a059c8bec25b06b145ae3828735114e1d4441684030cb645ec34b852ea2d31c448b58350986b1c443529169186a19842aa8728a2f71c1433882490e6645e631388a710bb226442e51778d7e195c38b517585860d1a8b9c2cf043945be45288a2a2d71c441a981670c721c1c8b58ca10cb245c444a8757105614cc8b78530a2e3196438d836f151945be30e870709321a343498c5b0e2a22543ab88a30e62328c377857f0e7945ae388835302ce18c4383916b0a66100c61a855522db1b34394516b84b62c144168751114e45ac3a08ca2a2d719c436c8730a2d31c2c651855d08061c1c8b388a70ea220b442e85330a5e059c34b8355048e096c58286710cb6189a8b3cbb90dca0b3c4f687350e620e043328b0504b6033c151829f046608728b2c5430d720d5a8b1c5590abe14f42548c5aa2c3150c8afc4af096200ca303c54d0a79181630280830c0d) (ReplayFast.packedGroup 6 0x492e8e791d8a48f0d9c38b924d068947762798528a3a312648e6c4030a5d46561e285e88a93152429e5175847208128b8c4030a65457e28a86f69f5b090430648a5903613b2235c63708d522661d283da91271d243a7489185a2491a445c70723a1184e3818612911300849384883880645c23dec2ab0f792206387915e90ff0df48ca487d8b7a4a7a43bc18f250d21c63848fac90df012493a48178b7a205a433c70523992196383924a90a30dec8ee48418e0a21022f6c5bd0bd90d1638483448ba316ec2e8411b8072046a2f4c5bd0bd107ce01d81f2876300f41d843b3807a0eca057c037015d04be024812e825b01240964131809204c2095c0490255047e01c811e817b011c05e40c1808e030205fc047017d08460258210841f012c1074121807204821dac03d0769047601c811c908f1c248ba43c9809a0f221e5c04d07950f1e02683c6879b01341e647358e0a1cd22f5c5bd0bd51ece44c87b29017226440548439132211a3f9c8a50fe520664528850900b229440c401990ce00623fdc8670ff51eb643387ac8f4b219c3d2476990ce1da23b8c8670ee1200e43388048e9b220c3a647f991061fe23d5c8830f551e1644187848ef3220c3bc47f19106200a3e9c7f10fa51f2e3f887ca8f771fc43dd47998fe21e6240ec8431039204642188108f2f210c3cb486190e22182424c87110dd0e8e44583a29073222c44447c791161f1a3fec88b10911fbe3f787fc90531fbc41448078fde201a3e2c8390f891ebe41c87ae8f4f20e43d3474b91261d2a3fbc8930fed1e3e449878e8e9322443a44837912220da3f3c8910fcd1ea644887a88d3b220434e486390fe1a7242fc87d0d391fce43b869c8c4f2194313476390c6189a3b0c85f0c4d0e8e3f983a280cf1d8c033475b8ec2019a3acc75b00cd1d3e3ac806680331d3c00c474d8e9a00623a5c74b00311f963f287f1115e1ce21a0c70906810d26384834886871c241a143478e120d1a38dc7030e3545de38191768e731c1439c45338e0e14ca29bc7070a6d14be383852e8a631c1c29845358e0e14d22e9c5bb0ba5136638784d8a4a715e492951ef80a647ba8e4c2312391472e02991caa55b03c4058516d8e1645b290ac5c3242947b633e91eca4071c3c90141738e1e05ca87dc71121f546f611891bca35b01048d651ab846e46aa8d8c04123614aae12191a4a5530254058421980a6086210ec05304390886029822087b701541ed473d8e1a1cf210fc053043d07fe02181fea2e7014c8b9453f8e1e14fa2a2c70f0a8914f6387853c8a871c3c2a146078e1e181a05ac03f0169079e2e481e68757171c1d541278082049a301c5c50c0504e60288138816700fc05940b7807e02da2f0c5c30bc1178e2e185e28c03171430045ff8b8a17fa2fec5c50bf917ee2e285fa83fb010c0fe420580860812100c0430401080e0218202878701141e143518e220d421a9c71106a50d56388835486af1c441ab51918e0646422f2c5c30bc91ca63858728a53b1c0c94e52998e064a628b2c70f22c9086e029821a8e931d2400c409d813a19121d4c3db0b8e0ea435d52a78d76045495152a58c7a098412f86bb095b12ac2568032a54718f431d80a324094a8684590bb062a3df294fc66d0bd54a76383870917d14a6e32a81f104e54a66383870519054a5e338866d160d49c6015841524e14a5625084d49e87391c7a1818d207d4a4e20a80cb01454a460c0818d1bd94a3e204846ea51b3d440c68e628e3b1c0c38e5249a2de21123edc5bd0cde1ba43ed47bf86fe1efa44bd249112d1f6e10685ea8f7f19c4399c7030e651d5e3ab87da851f1efc14751878d8a194438bc7030e2d1ede43887b69f5f3ebc77781871be51c6638187189f5b09448c34df19f5a37c40c38eeca39b12642b085308e671c5c8e68732a517158439850419e8e392c0c69040a5134a1c6fb81871f654a1e0c0818d1bc91c7638e87daa50b1c24128837b0681212e17387c9909621c43e4528383e234e2940c2251a911dae438884a8177011c448876b017549fe02380ba902f19b42f4475d91061d7403347a3902e071c3f787a2a4fb2124445889aa4f7207c3c0c8910f0121e644c88790d3949e60e39261a4c21e123bbc8930eed49de3cf81cea4eb03f40965273992e31b42b08c52a4e30f6c239526f87022b2a92ccb7924b22f0a936c2c105862c6a935c8a90f9f222c3e752698d9221ee445887b0d39208e4418822a4cf1e6c932c8910ed5498e411926191061e7a92fc8570fc149761bd8bc28ecb224c3b2525b86fa49661bf8ab8904b157462147cda31a1f323afc0670ebe209292bc8231106205292ac04f0545475e076808489b3104c8eb44d189a21a8c26c52538e1e19e4209873d0d5614f2928c3a9074a133a927c7e50fe220d28fdc70906fa210240dc88b1035181e251860690b7189c34091fb10b545c6384816922e1477e3f887e490af21c442b48a38e120df48ef473391461f6c38287330d2a0d02926c9ed1129492e24c855b0a5d492644c883ca40f1b8433687308e2b1c5490352478d4a0b3c26783b70065491633e8644a4871024221524187ee02128b2c40d0946152c2a151618e2245841ab9165059e0b44906478d91221e3291fc7a1247b1d7c03351618e22190c12f826122c11f5e44187d6a477229c3985239847a)) (q (ReplayFast.packedGroup 6 0x4c62a36c6bf142a1b04507865d0d1e1a2434686bd0aba1cd4453920f231a0d041ad87290a5e15542018a068a1b19a436c91f50e62157c2ae8a091416104c2868a0528d70df450154698cd21b64a1d91f4a8cf12249215465876e0eaa96cc8ab11521dac41c85d30df207a496c54638d5a0c0aa30c64b0e35517ea2688aaa8bb159c282545b8bba1352a2cc84310d54ece9d988a8a8af174ca2ad4510df1514e2508528a697192c9a554519086221aa27c79f038921d63dd8874a89b2124341544b8aba059c41554498dca280aa23d2490ba551168b78730a8871b1c1b08716a33b46743985441878a0eaa8b2c17d22c950fe8f38730a63315642af855d26322b72a1ec3c109ad4d8e3889362a877479c340543993d63232a1bc7db041a21643e98322a86b12540768472a8670a2c1075431827250be087810d0d75005600a800d24fe1dce1e388070ee550b606c80af0ece1fc41e3542b8cee0a6aa14c0fd023d11363148637088d1116226862f08891106220842f0c891e8e07187a30909509e167825f06ad509608d942386661f643be53fb87be0e7c08e93fb0761205640a8484a8431e04095541f806e037c3a7541d8baa10cc1e1541b8bea13e41ed541981b600dc02480fd0eb2505e3bb9412a82b0fec24a5413831a0472a08c0ff030204720f7c1ef07651b4e36985e4a81f201c3c54471873e0ec2235c46b08e13e8602680491f415036339873ca8171834a04c07f0a51501e07b8494a80b01e4294540388721252a00c12b0026083a959c40d25654a3e33c928ea7ff1a7c35584d2a7fb18a431b8448a7f71fbc3bf53f982c214a29fbc78110dd4eee32593baa7eb0cd41cd53f38d9e1ca2216c42d087619129f8c14901fa139c09744b38966130435d4779827a03f408e877924fd4fbe2d78494a7db215c42f53eb859a0ce29f4c0f3016d4f9e0798435016d1de63bc876ea7cb044435d53e381fa04729f0c48f0a510bfe11e802d23860bfc9efc5db04014f761188218a7b7177430753d989f604e29ebc5f50c154f562fc860ca7a7115c0dd53d181fe061c08e53cf812a02ca2ecc5d90c1d4f36044927f015e4f2e3b2876ca793022405e53c78d221a649e2d1f52787463c1a053c181e602ca9dfc4130af615128b3c4ad272a141409b9166a77b08e410053bba3fe47629c3d21f270d4ee609f93a102021dbc3c2812ca76f179c3055241808a49029dad23d00ce1e1c403812f002a0f1a9d9c8390df14ec62b0930ca75f157456e44ed8dba14542ad84eca24744ac891858d20654eb636a922509a94eae2af856118cd4ea636f86dd172d4e9e3f98884a74b49f42e853a381ae035480c53a1811a49fa9cfc0e301b23a229cec78502554e6e1f48d8ca73333f42728d8aa72f4074876858f21cd4e562568508a4131b8490d9209102d22661f58898a72720e4454539199de0b9469e482598b22094626538fa33a16529c6c36f27050676056819ca71703bc05b53898eee1e0a9c3c6750c894e1607380b685d31f1c17453838d7e1c629c0c403084d4dfe3388af8a6fb2d640f88c86a6f71b6439a53798d261874297537783d20eb42f253758daa1aea9b9c6750de20f642fd537187fa183a9b7c1f10d92174a9b6c2bf10f521c61b08870a6d71b6c43d53698c2e0d1a9b3c6d30d754d960f882e6a6c70b2495290faa6c30d2c35d535fa2fa14ca9aed1d90f861cd2982c67526094d6e36985dea6b3188429753578cae30a29aac6790e794d4e0498032a6a319ec39e534f8cb247629a6c67116094d2e35f91d8a5cb1b1c97251838cb20dbc1394715a3061c529a4c32916cd4d1e90487daa68b1bc42fe53438b7a1ba443d534185920d4a99fc26106a94cf612d9302a6770db43638718a6731fcc44a53378d2e218291fd23f03894cd63ae876ea6671afc958533185860d0a997d32f16ca0d7c602532f86da0d9c595532d846a087a995c36906de2d92994c20d213d4c9e2098606a64b134c26886d107854c8e25084d2a643473c299531f876e133a98cc4a326314c7603c8494a6370b241825319882614f298bc7770eb14c5630a91d8a6270b2435d5311849a0d1a987c833115a1cd2986c6d90d7e4c02985c6510d8a4762984c25f04c24892983c097016115262068548a60b0f64234530386e243ea980d1830a5e185430e92f8a5ff45bc297861d0e614bf601482d2a5f720cc29852f98e624bde453875123b1166e206865f07824b1c2cd8442a5eb144437b52f38946133a978c7c30e2d4bbe33b85faa53f152c25192c7253e0f041fe852902ba135a976c4a1099d4bae11582b481870974061829ea5d308dc10c52e7a41e14ba972c36d0e2d4b8e1d887ef00cd4b8636085d0a5bf1bdc96ec81911094b6e12d82a2a5b30c9418148639066218a95fc65d257d4b5e0b18528a5ab1b0437c52d384861832968c839105d4b3e14f82a104b20872966c15b024d4b2e12d8350a53f197c94f52c98b860f0426a87c5a386049a15ac75b0f8a0ad2963c4a30a964b161e084cea58704bc3c0874ea5831b442ef52bf8d96177a95ec5510782128428f86d1099d48be24484090cbe154491752bb8cbe48ba95cc489081211a295bc2b9056e021295ac40310c94ace2a584a30a794ac632b91d8a55f197c368929f8782177a943d1cf0e31491e1289246a4eb1afc938c65723a2) (q (ReplayFast.packedGroup 6 0x10de21b93eeaa8f039c05855458942143a22ec03f01de0212228c45108ba19129f7c3f927dd550e1ef839f078e0ec43fb880088cb15ec29e445f88be1194322554187ba01f43fa8471083602caa9fc4e7025954f607f82e302354f5603f808127a954861149520a7b70fdc9ed5263a4c61472185c5db061554ee3ad95398fb20ccaa9bc22d06260ccaa9ac22503b207caa99c243047617829c4d38902390016401923d000a0f1aa64c0e1299154c60e391c70239458e07b91629b5f00f41f3923c90ef21dc6d781851b75343e6878191030a32c2a97c4e71a0d54b66c9858b1b3154ae04d9204a77303549dc55299af2061468a4cdd99ba34dc6b382e519c5334606a8cd0aa4f0b840a3811aaa4b04f4a91c0fd025554861888332aa3f35fc1f28d8ca5034a0469e551d829a0514675551ba47a1dec08e55198f3a0712687cd0f030632e240ac75d1029545e9fb874eaa2b064466453bd8b8617249de551381ca035c6684ce78aaa0f0a66ed51319ce0b7c66e551385c20b8c69c54038b52500aa88c5c50b861812a87c4390165335ea87818f030a335aa87cce70302343aa85d50b0eb1543606d80e3197d542e3bb81209b23364465c818d19cd36460c78d90aa13008403480b2a9bf0be4a6f55079b1a163c6c94d91832232b2279c3ef09e5362e6c88d890b16362a6c8c58f0b1a3642674cceb0b1e33a2a82c80f084951a63249468aa071e5c3f155018286139493dc12d24f61472a66c151299953fea10879aa9bf170c2e494dea9fb009c05954fb827e04b2a7cc7fb0f0d53de35486b50a16114c28454f5818e11baa79c5c50b920872a78c169117b156c24c853089e717142e384f307b522e645c88bd010953be45a88b7010953b621894eb87e60f0aa6dc04129b553a669e8cef05c635b2a73c3f301e610d424a46098b861714037806d0c1153966968cc3031a060c67694b71a21500e0799402a9931d74a6454e387da11caa70c7a90e9d537e11d8200a9bb347c68b82e319b536166c28d9109ce340aa6dc105012a48129b4c89d112a21244f693690d0153663658728a9af19a436c91f4a9ab15842ae8bd4a9a72f4c2af8be0a46b0fc491a475f8ebe1472a68c6290c620a7aa67c1e305a54f660ab93d8a99b040c09354cb894e04e291ac237246913fe27f85030d7553263cf81cca98f08d410e54c58206054409c54c383b607f2a60c28b211513b624c84eca97f0b3c12f8350a97b056409354bb8c064ba42fd54b98bca08f42ef54b782ba46c2a5ace3f20fa09ac869519da33a164a440c051009e06f218bc317142512c60be84b1110128062518a00910305f4440835889631ae425848818c86097c1308880a9671b948fa5445a88a2212206c40d0a7952c611d8204a95f1bc49b154ad8b8a1bc49ba54ab89aa10fc269537589424dd2a54c6e309324c02a24d2f10e61473e8e785348a1b19e42c29222862f143450a864b2892282418b8a1709b2529c3a18a0ca94f1b74a4fc51528fb4764a3dd4991135512618b8a170afe5122a33c5e90dee0f142888504a8930c5c50b86ef26a928062098a00a54b0f1423a8468a517206444a51e1913a15a642486808963151420c91e0862f51ec5068317141615a420984b10d722802258c4130ad2280445a88b7095e12c40be835904be09840194a0182fa151218bd47b141a1d1450a864b09b20c5c8ec48438782197ca334317913a226c44a885722de280424b8843062e2842421c7110cd251ec5068745142a22548b792771412280435588b7116a210c35c92a5092e22742b6922d1092192c3408475260a0ffc29a816706b10c5e370831724352806a3d8a0d0cd21d1450a889522de49dc504856d113620e444e88490c961c1426c851f25f228442de86e125161544503840314064844123930314020ca437c52f987b21bc4282528b8cd21d1450a864b03aa47542db52778dc64a2a507c75d24ed210ea2492f90ab21a8c34f947b141a1d1450a8843186a282c2b08a090a3e14141e283d928f9210e32584d910a6215c4218751111a283c38b43178e0a13642de887d10f60c5c50152f9a8f628343a28a150c9619a426c944925f1283e26c86d50da2280450786f905be174aa3dd4490cd2527c39888a70ea24d2c50a850d86e61d0450b947b0cd21d14506850d291251bc503549f8abe527c504547b8e82285c3348745141a136431886470cc219745038a0f08f61a04981947aa94b02541aa54a382fa0d4aa50c54d22d9527e2ae8a0b293b12a4a4951b58b8a46d2a4dc8a9293320e437b5497a2de481aa4ad1df115e47d28c9c6d1232505ce2b38172a92705f49df5491a8a2174aa47c5670a9152363a28a148a1b1d14506886922de1432a45d4510ded52262aa916ca90f1bdca42d2dd0bd1520e8fa861f0681520637c947f907221b2a3ec817142151ee500886d03e21ff42e95479a4221ec2a3bc86110bd51d62e88421109b20444265473847a0812a35c2bf0fe5136635f8a1509b21d1450644d9a8d613643a08a16a8e319a4a37c64d08f61a02a36c24d068151ae35f8a14a6330a9434144d98d1a1af435f86c10d8628545078a010cba136450283750e5215342aa8a0b140e1574201852f106622b42868a1289b30934a3586bf142a1b04507865d0d1e1af4a368a0b0a9a1ca41ad834123be22bc9bd855909b2) (ReplayFast.packedGroup 6 0x42c7e48181028a0c9c03080fb0b46546c294804d09f6432a8ddc0d102163f240c0814500c203ec0768e9f008e546a193c15b1efa35446aa83dd064e432c17f90c907ce0f9486790cd02ae13ec9f0955682b73c646a88d5502b6432c17f90c923760f948669563027a0f9c867801d01f600bc1f290cd07e250a480a941723524fc43c387712836017c0168d511aaa4e847e48113022207f49b381fea82f0f94866805f027a03b40798e9f1c360224a0b876d24fd50a60b080f52aad4fc60b0901502c64fae07d812929f604ac26d91ab254146ee01691bb03f94f7e03c8338a7af01e422e80f51c36107c86651bba376176c2e58f191aaa35440ad90cb05fe432409e804900720184013801d05aa0b34a1483050ef61fec91e83b501a2106c8d480b302be386c06d9014a377056c86583f11e3204f402481290072018407d802d04020b5416694290eea1dec3c0923d27ae46ec2fc92a102554f5e00e80d12352057c9d6d01501c60354ab247f5804e008c00e802d27590bfe1f880270046007401685dd244a080416686d527ae1aea0adcf19027a012401c806101f6009c011801d005a00bc193815b219e0bfc86483f70bba552c912820105aa1b5408f84d329561dec2188e1b247a0f3606f90cc85ff139c09e802d073e0c2ca1482d50402172c1d982ff0fe90c2e273877505ff1ffc1e3415b864e056c78c802d07fa0bfc86493df079a0c2c10053df80460074068808502c642ec3f7c313218d0f362e5839f027a012401c806100ce1fbc1d9432787c60f7c86782ff2191056e78c813d009200e4030815b219e0ff417f90c9073e0f3427590d327be019c3f783270b960eca193c02d064e08029efc023003a03440428161202a4ede07180d5219a116c74f5263887243421e6c39f01f604bc1e5c78710060f1a193cf1902b6433c185c2cd07fa355436a83052b1252b430542ff805a177410082cd27d646e20adc13d01f600b49f887830eee056c86485dd04020b5408f415ba7e21e0c3bb813d079650a42e582d50401019609e804900c2009c1fd83f7219a4324a0f95411c350186016822300ca0c2c7be8061217608b483090d502b60fc41fe83f72196433c86482ff1e32563416a83270402172c1e542ff80c242ec86a822d20c208a48458223005a35446aa82fe82b7018485d90d5045a4184114908b044600b46a88d5502b60bfeacb82fe87970e7c9f894f9076507be0b0845c82b701840ad82cd2371056e011801d005a009c9128f1900c242ec86a822d20c208a4845822304024f7c2ee84d5043a168c03090bb045a418486a85dd2192172c011801d005a009c9128229211601946a88d550bce17e42fb90cb0d760e7c08883b31f921fd43f787ff0efe0f2ca0884db27f24052030d0d5004600740168027244a088c0178d511aaa056c78c806121960fc4ac8908b044a41840f786d505da17d4a0d945b0c1507beac9820127be516a0adc12302b50186011801d005a009c912830b1efa088c08b83cd05aa564c86784e700c2432426a93df0da20ce48308081276e07ba030c22300ca018402e83f72b26433c19c807902be4054931858f0b0e4334868843109290f3608b830b1efa0194030822301f6047c3ba959921924fac1e690cea7d70fdc6aa81632b121304ac993eb061252b42ee860aab3303ec030811f0ef61fec1858f7d00ca088c6aa839f2b1a0ecc86785cb02c656241fe95930c164faca5655978bee0872ac6c4e700c250a43ba87ff2b19565621f90d082b7056c19c559382c60ce20f7c39f00ca139c1e588010eee1fdc0f755918bf20872931d2630399563e2c7858b219a114c869558d80ca0e7c1e341ef80ca01840f79428aaeb061caba558b87e20f6aac4c1632b0f0ff4ac2c5a30a51560e0c38e1b01de55ee21f80b2a9ff53fc0e2430b84460c2c85d81552af5560627081a721a50c2e111802d1aa23554114822d2116418486a821d0bee50bc36a830aaafb060480a557b8672055486a82d502063c640858fc9044603ec011801d2af655f404281d3202955fe07780b0aafb018402e81812a33046c3bb9518aaf7019403080fb004e01f41f883fb07ee432c86690c9023e1dec3fd84710836107cabcc0b31c3555de087802d285e0bb49ef43cd84461e043ff80fb005a139c09783cd0bce082c10e908aaaeb022c057457f8dde15fc9aa5573872e42eaab8c3e1078d49e609f9279025955be1218084aadb107cab5d0d12ad312ec86455678fb21e22a91c13d2712548aab2d0cd2ac7115c74f555f81125566069927e8b4755642d990150a3e149c2c390d1097e168c25d85511e32433486480e307ca1e8c70d955f1efa55847e4818101fe54c2ab0c10b0271557e80a80fd2a6206047e493cf01fa012401c901500f6557c08f82d5039a1e6c3cf87810eba548c19383392175557e3bb879d03991e8e1f2841f031a1e8aaaec45721960e7c27583c6aab708f48d455598b66405428f8527028a04fc78c8f7d020604e229fc4a30a7d16c61fc85b10a51555e00e80230109077e0ef82d285f7006c010808485db0bec17686baaaab012491f43a7874e0f0aaa9c04d073e4b8aaa8c3fb2a9f16a424a5411828a5042aa6c097013219120e7c039039e1e743cf87770eba002408e554b8bba0f0aa61c2312985546e01c951aaa9300e40a483e92a35)))) (q (q (ReplayFast.packedGroup 6 0xb401e803b219241842ee81230401039e1f880fb00c2018c0828fc902063df422e9015005e041c08485a30b56386c071813f004600b493287810256564495091bf2742039c74f45a387ba0f8486a85a3219516ae0c1803701c604fcaaa45a39aa235541f283e921921de4867445d80c604240838023005e35446aa81590b4643342d5955708ba386c2ec83e507d20f8486a90c9219e432c3bcc4c128361aea2ecc1051f92040c7be80e91d3e022c01b80d10092018493f876f21a21d740a184bf219d16ae2d590cf07fa43522d5c5ab21960fc486a45ab80c6168c86685ab21920fdc86a45ab873e040c7be84e7028603eca9f940f2ae1168e03181590046007407a808507f64352031c06321a9126e0d3901488e3433407180d9202a069474f4401900e019a1e6c43501650ed6abd90d0875f14749fb881e8747386c93180b2864f114c23190cd01b23a7a17fce9f008e054e99a93a081df063470d90d1014f03cca874065a1160c6c86340639e32008c0318065028a052480a80a7219d019603191bb00ca03bc8308f190072018407d8023003a054c86783fd05fe0214ac280d101ce03cc26d8e9f219a4e244378f7d021613ec7e490cb011a0f8499a927e85ff03ec0ab81631efa42ec171811b0efa1f64a9b90c682b7046ca10877482a7018c8dd80651e32018407d801d023a1dd43bd87a90ff6056c17f841b2b2a43241f38daf08e20ed41d890cb0b96005c1f891a9246a182c84585e704224eb40a9815f25410bfe78c80652376018ca7e815b80c203ec06880f32a924332031cf1900ca46ec70d815b00c6433c0a483af01f604743bd806107460c9caab90cf0292036c06f80d3202a433417f8e9e875f018407d83dd07f60f34a8d43a381f6052408e877b2376018406883279b5e17648644063a376018407d8023003a0ff426090c900c63df409e811d0eea1e0419380852b0a034426d951b07ca4334a1494fb20290c9e09e806102c24fc480a90cb07be5062031c3fd2376018407d8023003a055c04280d100c6546c1ef90cb061713ecac2406382163f24045801d07fa008c0ab808500c605140a39015217650a49eb80e92b12433474f84db09f6432c1cf942c82b73c646a88d5502b604f40a481471efa433c85d9367285d056e70d80651e3203ec011801d023a056c06880db01be034c80a90cd1d3e0feca148085219e0bfe0a981331efa1dd43c080fb2a7d056e70d806501f63c6408e877b0eea1e048dd80ef20c200e4030802700460074016802f1a9e35446aa951b07ba056c17f954907ce0f8c86690cb244a0c2ca1786bb1efa04447e495910116422c0ec827100321004210880d0746126c096430b9aa2355435685f507b613fc22b8f7d1d3e02243bc42ff9e3201948dd80fb00c2546c08e87750f02433cab583dd01f600bc6a88d5507be0f9486590cd283650a4a1790151efa4faca7d84db2b1107be20d83dd0b960ebc1e190c882b746ec07d80612a360f7408e877b0f4a1da4011801d005e35446aa80af001e004404580891f923a7c085811302223df435d815b219e506c86583e1219a03b4042816321760b8c0f985cb0c1d056e07d8061023a552418590cd0267115c86540a787fa07ba032cf190072018407d802700ca04cc7be813d014e40540c0818d1f92386c86881130222056c86782ff21960c9c2d183e907ce433486484312781168e09e80490072018491e87a12b1e0732193c0d101c64f3c21c90cc85ff01241f184e72a7e1e1c3c5923d1052070c28e415ba02a04f4024803900c203ec01384bb2192056c86583df05fe02cc03c80d1247a168c3c3852909b653ea17fc3df083610e4aa980e32199056e6a88d55005e506c25e86ba814f3c6403281331efa04f40779061007201846a88d5502b63f24089811105fe386c86880a72aae034407a90cd064e433c2d38529097a55b425d86bb219213e41f2955321950c9e07a90cd01a204f4024803900c203ec1f4923d0ef6047c1719572814f3c64077806502663df417f8e1b21a204f40249061007203ec0b0815f219e42ec18082e3023e029c3bd430b87c60c2a053c061014e02b491e8daf07d2432486684310b56146459a42ff804e55fa0adc027030e55fc70d41338046042c7e48181030e405470d815308b9019603e83dd07e20fec1fe83f72196433486790c9029201947be810b026655f47e4406587fa433c1fb90c907e2432c1cf83fb219a0f7427380650ffe55c2099c03900c2009c0858fc9030e386c0d280b31d3e106c9fd40ef9e3200e403080270046056c7be810b1f920c9c099901502a64f8417f81871c36434422e80ef034a02cc21c958307e23a7c20d90cd2192432c9fdc0d92aa50bfe78c815b1efa4f848dd8133202a054c193806101f6009c011801d05fe546c86480d1010a46a41fd90cb219a4fec06f841b2af14f866a88d550292051c86790bb2aee4d9e27e9588a37700b49f042ff82b63df4099901502a60c9c78c806101f6008c6a88d5505fe490486580d1009a546a099c15b1efa008c00e91bb26ce43341fd813301094f86026804b21965644845536782b63df40858fc91e32038c9f090cf02ae0ff49b353e181c606040a280fb27c146ee78c815b1efa042c7e48181028a0c9c07d807d00f203448dd90cd26ce433c9f0c58f2a614d9e78c815b1efa) (ReplayFast.packedGroup 6 0xa5c04e478b8c5e11ba3c1c67d08d90ec60a7875c801700f43fc875d00160ec23bfc0f125511de631c864308e51dce17181208ed303cc21c93ce804b00941e146cf8482458a2f3c0a1013e19122ecc0f704820aea2e6c0f509290f3607983cc8b6b485410e45ab859600ca2d1c03103fd138e0ed93dc8983195c201842089370b0c19187cd068111c63889312876b0b2c166921e874347f43424327a5ca0afc99c430ba4ca1e0493f800d02550a8603e940485330a8431c829885ff16f43339210851b1974a6c4289a1f61b3c108c6310e51044e1b28a46821b19242e840ef84a221fa060c0b1088901962a181a30a79018e07e952280c304f49f1400f80c6020c03f830b09b603bc00783e3021a432a007c30b00ca003c7be81031e32018407d80c12196013427090d30226546c9db95812029044e0078f7d02063c640858fc90302126a060c065001e3df40818f190072042c7e4806101820bfc060806300ca003c7be81031e32018407d81132a36012c2d54113801e3df40818f1902163f240c081a5202903060078f7d08e20c2c19390d309ba138c22b8e9f21aa00bc0078f7d02163f24046805700c6020c18584db07b6179c03281031e3200e403080fb1aa6353c6a88d55046e08f412185f52116418485d942f03b20b8c35e811f02261dd43bd90c924ca1ea43a487a5018208441d09535051a0a2418785cd28ed0c2e032800f1efa040c78c803900c6020c03080fb076a432c08690d5046e08f4121830b2116418485d90cf00960b8c08f877b0efe48f441483270a3a434c2c490cd21a2500c70d845701a63a7a0f7c69f09a9043686a802f001e3df4087810d0b46433402f806502063c640858fc900c601ec07d8027046e08f4121908b20c242ec171830b219e047c3bd87690f4a54d40f7957507ce386c1e690c88617003c7be806300fe020c18543b5801e3df4031807f010635446aa83b507c60f7c86790c90982561427e942e876b018c1da85aba11608dc86a43b5809a0ed474f8065001e3df40818f1902163f2403080fb034a40540c090d12a364054031807b004e038c06d85ab21990ed60078f7d02163f2404690c705160ed406080170ee50ed60268065001e3df40818f190072042c7e4806300f6018401383b5078e0e7c86a90c9047a090c83090bb022648f43bd953d0162061c70d411380c601ec01380d901a6044a1dac00f1efa042c7e4808d009a01940818f190072018c03d806101f6009c40087ff0e961d3c1cf80d901a64324089d0cd079a386a032c00f1efa040c78c806300fe020c0a490cf026e5612007c06300fe020c00784db00ca050c0774065801e018c04184db00fe0194077d585219d039e08993e480cb003c024806300c203ec27384e52196434c1938453219a0fa40738fc9020a3c6401c923d0f0e04ac077823500c9071e04483b481df42ec00784e521a6139c8658453219a0fa40308049064e039c7e481051e3200e491e878701f61fbc09540e7801e139486984e72196018c22990cd07d2118c74f8327009204a403080fb27421dbc3c2875d025600ec830823b04624a82007c1c7001e433c0a180fb025a1e243d780ef01ce4054031807b010601842da90c70626435411b823d2116418424a81d90422179c1d1c6050213197c8c9400f81ce4054077806300fe003c2c085b0801f03ec08490bb0282018c09687870ee21e243ec87af07463a7c09480610bb23c64863831306660b8c8308231211650cc145800f0181176608281bc8747042485d814101ce405407d81a1025a3f243c1877707463c6425f90d0874703bc031807b004e4f441d145abaa1e386a1dac0d3015d03be86680ef0282071e85d810980c6090c86a40ef805e03bc78c81070212168c024806300f6018407d8027025a1e04a0f80b11c3503be03180fb10de1e0c3bb90d5047a090c0774133804e02c2077d0bb20c20b8c08f40e780920184017813f01ce3f240898111020a3c6401c80ef219a038c2d1951681df039c7e481051e3203eca7d813f004e03bc07d938881cf03eca7d87830f0e1ddc40193b91d3e039c866813300be0ed40e390c888bb076410743b588b65574869413381ce4334024813f01f653ec3c393b91d3e1e0c3bb8061038e432401e923d07be04ca0e3d0d10992504478c40e7809204fc07d94fb0f0e039c03080e324f2163c86790d12ad2054e01e83e52479039e031807b00c2009c017818103063c6470d90d1020e04241da80b3219210e401e90cd01c6168c91e406388ba405403181051f92054c867815d01ce071c74f81031efa4ee426d958482a7117480a81c71d3e035403181031efa04fc0828fc90092018486884c9219200f41f3815281cf117480a81c71d3e035407390cd00c6040c7be813f0092018407d83ed07f20fcc86590cf219254fc6d78786838f039c86680ed038e386c9319384838f018c07390cd0ef2433c2d590c902063df422e9015027e04147e4804900c203ec06d81830bb2071c6d787872a7e563c8654779804600740ae83f9010917662d590c9007a018c0818f7d08ba405409f804900c21e7c3d0875d1b5e0f74867815d2aad16ae03184c921a108061f7808481cf43540178063020e04242d1845d202a038c0818f7d027e012403080fb04021d3c3c080e7025a432c26d953f219e0574ac3420180c6)) (q (ReplayFast.packedGroup 6 0x1de42358409053e0feca035637ab620c44ada549584b252523f2c7e5069158d6428925f0fb558ce14c8237259d58c61b592f0a4c719a4931548ba9164eb2b17c237043d09c610695b484cf099c1388860ac5b1b64905562b90ce45f68be9276ac5319a493b56278bce05fab12c7070e624d664549359114d56261b1824d0c9e5622b11c54f233558861f68494ac3f0dfca6b47c983e24dbc3e482eaa78b0dfc3388251278958761558682ac370aaca2d56198ba60b6437c561790f620bc2975615819e19f491896138c860a7ab08c34713da2112a3bc8a7231a5032452c8a5115112be25794770a79583e33685ee8f7f0d9412686590f7d583632c924aac1709441a35227ab62489c34156098c922182a9bc1fd2a4654dab03c6a10b8646f41815605816a52cc04c8542ac071bbc35d56018e4e3972afecd732bf957fe0218041061157f6ae98e3a8af315e49aa55fb87b21bc433a94baabf30f64a5d55f78cda45e2afac3590d5a1cf2af9c0cf053157c623a9230a6b321ec90793588d3b1c1434e55ef8ac24c3c43355ed8ce247d2af5c6690c964bc2af4c0cf03754f1e3ef95e88d3b4f1c34e887b23be57a64549482a78f188c9e355e781720a42abcc57d02fa55e2911c6ef0b06488aaf2c409088d056e07e813d02b5578e2c29354ab3f179cacf4ddd83263772af0d55529751eeeac287bb106951ae36f946aabbf11d423555dd8dde19ecaea55db8d96576632e85e4abaf161499a55d58b061cf2817c045008617926fbcdf72062107c817536b8b7a4daaae9d54d0169574623a8424ab9f12242db5589ab120d1a906c2cb241955962b89564ab9b16ac35d55cb88f2283aae4c4750b6d571e07f816ea92b085ca4a55c58cbe111aae1c1871bfd570633e846eaacb1224ab255bf8592534aadec05300aa180aaddc6670d0556e644d8718ab6f100c21255b58cce1b6c2f555b38c4a094c2138037112556c636d86f8ab2316f4ac855af882648c2ad6c2ff10d156ae06280f8ab531b6c2f455a7815a38f21dcc03107725352ad2c5350c4a0d12ad1c09502fd568643a8684ab3f039c0bf559d8ad612baacdd0d12ac638f2accd3ad28b351643405597a45a14d2acac5352b27188443d55918dce21ea8cac8572329563e33986ed0bf955ee204957aab1b102422455898d3221829b6c6df26d9561e99c81b8ab0b02b432d82769e373c6c7e581871c39560e79b8e3d031a40d2ac0c193206955f61069516aaf71224237557986b218e4321873d0d561512abbc8490d0955d67ea9029030638caa2bc64928ad55ce0c781911b9155b62018534aad719249d694590d0555a63f98844aacb1024918556381e202daaaec6290c6e110a108c21106ad555602a83d70065554e31b8544a3c7478c29a554b81e64aa2a42d4850df155269078534aa8f206443455418cfa0a6aa9fd4bb0c6e0eaaa9ec051009e06eaa9cc3f12a6117de2da94c30bee1782a9bc60d0bc154c6a5c860d0bbd548ea6a808307ee07f42f055178db6199c2f592dd0df1543e3278276a9fb11142248045081d46162f091850bc953e62b894d9819e06e2a6ac5e5297207f2918c67d2461534e12d83589a1b32dca598d0c8c4f100c313886123be20c444152e7a4ee12642b092e7114d52ce04a80b4a8c71a7ca3154a58ed621242e982690d05525633b93190535523e12d90faa913031c23554818ca21b142e9520d8d720b349068544a8f30f542345477883200ca257c4af082e14f2990c40326424c2a248c493092151b69d994d6851f083414787daa8b719a4324945f29ad510e124929aa86f1b24a05542d8952523aa14c7050ce209441bf88610fc220c41a4869b0a695096155824928f209daa0fd4810d05507632a86c9281651449b7541b815a0da47035419816a025ca5254178702502ca09d39329ad503e1b582490556464494d87bb11414bc697891f490e3510c9268870a81b0b041ae946ca8170ca4a02c6df0df1073e0a281cea70f17149c351678b02459a964c6d12591224635c8890a2f31c148bc52638c96498a002c3e30009500e1169538a7f70514a9853f7828e50921d4c0550751222e201888aa5431b9495053f1a9aa534a9f5c3fd28154f963749436a78f18649e3459b8aa2166a94fc6d1253d1ef633587bca4f30b0c93c53e38cd252ca3b9c1470ee54f8606c927ea7bb050ca9f53db828a504a9e6c0d327994f5e36d92d4a1171bb48454d5382ae354a9e8c3fb28390a261ba82888b6305842d847f582461fd29e0c23d27b54ee61219592a76f0fdcaa553b5846e5642232c41308c94eb632492e0a7470ff4a0d539f81a64f229c4c23903fd4d9e06c93a2a6b703949cf52c78da24b1a43ec6e110f921be09e886e902f1b8440b48518e122142502c31714094ce60499546a66b1bb4a0651c98cc252220edc1db239146f602191bca62719f406782a2a5430df4a4a88a2a4f309341be8340a2f316f48bc921aa4c74bdca5945ab859a16aa792c18d1e4946ee0b48532a327493c1a351638a66432e8be8738a193184430b93c4a117160ca064fc9977e30141bd8b0a9efb08e40fe4d5587f609043074d5389fa04e26a7c3e901ca1d3a097c6d10bc5001602684e7276a00140018787025d207e04180810432201e01681388ff701240a1875c8ff307f49ad81fe8fdf160428347cd84ba) (q (ReplayFast.packedGroup 6 0x197c1dc529f8aba52a22cdd29f0da2166ab07c6e12c1d56be2bd95aea6df19549b751a9a3520214027846a8f4716343d152d98d824b62193c6c7064d5ab603d860e909719549b781f11095514632a936f28a24f5a946d28d20b1497e942925f04e15906161964125095aae417883510f6477c311834683c3078411056a9854a5612a82c4752a095a9e2a796a58cc24fcab51c1672d1540be32e902ead43033c5dc53f386ee4fcab4fc83d0b215a769269284ad37199c340569986f62aa2b49c1cb15215a3694587daa50b0b0c94255cf8ada573a9d3c5bb274e5a3ab3bc6f12ced59fe30396458c5e45b2b1ccc930aba31fa34ec3a5078514b6296869d0b0e48aaae8c0c701f154ce06781b2a94b11ec3268684a933128cb46546f8cd21a029bbc5870e8d4bd636883c125ea133a9aec163073549ee2ae935c8d3b14b4395869d0e8d348e0a1927a91a3012c0248322915f0aac580487f8daa133c26983bd2ba11a761be88d123f64ddc1be88d129ae22ac334852d0e1222bc126864f0d3a21fc544816d02d607546918861080648bc52f4d238a5a23b4478837d0b7e1704691537786fa23448fd88d10a5a22bc61a8a78915f0df445751fb8d7e498a691c7490f36072469148d191a214b4649852d186a31fc54986df02d20df4126964510fe1ce43368c61194245e628f856f2cfd458ea9983388b37166c95949df81ce0b4a468c3652d051a76360837d29ae229c8c688ab0cd2193ca52452da6ee45e48fd869d13be472429648cd8b024be2296c2c30dbe0df42ae94d7114e46348b1920f115a1d4c454883911562124334864f0a5a14bc8e683ff11a22334b4c851514a61a04341858108ea0aac9188a06a2f34ddc4ef91c90e8a47ec52b84030d3a19341be94d71156212433492e714ca45e4341540b8d86502a8bcc669049a0aac8bc8a0d039629fa9bbc37d0d3a535c45588490cd2277c3a291c92cfa47ec538946f14a947ee1be869d115f535c453918d2c891a764ef874523920df436f88af0d3a2a0452e855d23f6229c540855d241e473434b92b514d6100c3958709049a196c8b5885d142619b42c080cf2c711a76457874506fa1b7c161969326ee321c36082c30dbe0df4b498169049a59141b1949925421ce43ee869d0a2219b46288559092e4be4646537793be47243a286cd26ee30a2457c9df0d9a4724b3e8c1f14ee22bc63993778cba0934b2283630cb602b495087e10c3a203c3db842726ee45fa457d67d13be472460f8a770e8a31ac329824d2c8a0d8c056949925421f848ef861d101e22bc212858923f55a6636f85930b22120c24086ff2d2f0cb4195923e8a5b1a5c2968709049a5a563278860ad2705a42ae87dd22c55296a529278ad234eb4b4783ad0a22133ab47c6c10ded526636086df2c8a52643ef568d82ce4efab1cd63913d559c636094a4acbb0fd426b51638692187c3129162aba3049404253c7875a135a94bc6c10ca6174a864c35d06c6289a624c5150b21277e1ad89df2d061b7c16193c50b0e4f1c12692792542477c33688af23f6157c2ae90c918922bc40e58c7aa1930cec9e389df06b61b7c161837d21925a0c12692a124f21f8440791df115e47ec2af8559278a161c1bc866d252e285454781cb14d94a5e959870f0cda1874ae892972b5e072c23a9201186d4a5e94b95fb059652b2ae8cae5182a5744ad749dfa78e0d6c36f96832ce20d6c16193c515f62a0c12692792542477c33688af191e47ec4ef8c6d0ac2072c62949dfa4f2477c45791fb0ab2093495087e30f2e1f843db880f0cd218744ef89db05860df486493c50946104c95985451856059cb2e80ad22fe066c0cc8425084e08ac0a280e107ca0ad2b45c1d529f159c61ad927923be22bc8fd8559049a4a843368669186a5a0c9e396710ac23184250851f25f23282b38c35b2d064f1cb384739a3be22bc3f188330932158439c96898c3a14dab43c64305395a0e36f9682ad0b4c5c08f56838d7e228ab40c55d239959fe25092f8a78f0d6c1bb93c70d865a04b3ec4a32cf94f1e1bb835b06fa0b0c36f93c7107259fca0596818e8a093493c92a123be19a44578b5916a215748fd567f86b61b7c1be82c30d3a125cb3ec54d08c951a623d9468aba302b4ae8567b8d2e14d2b3cc1692ad956560b49594acef0f64287567198fe0934b3b565d849a59c4b2248a385860df4864871711465972b3bc669254159d61af8aa6a7bf01ec9ef56738c7252eab38c7572b0959be1b18a14acdb1bc41e88504a7db16f49f687da81df19c4077566b959a09c460155c98dee1a0428895c8a8830eb4a20566984e22a42b33c6f10a1159960c88e5ca44f199c91356638ce21964978566186d2597e12482ab2b09543e1288363015a0aac1a087572a1d597686492f09147225430f89ed11451ef610687bcacb70d8cac25659914e1d4498555f982ce19d4a1386f12bf11c7638e8340acaf1f1c173565587f654c2b29c33503fd594603c82baac9f0f4c1d5564d91364ceab25c051009e06ca174c2e91135592699e8ae8ac8f0ca4abe5477a8ee535a200c4012ae159161b19278ac8709349505641841a1f7c3e7831cac7f1b7c42a88392b6a0c4437c41cb8b02033cb1c40c580f6031496741c98392016c0e5563d8c964764b1dc89d1136215c41c9636ac7319f49b983d91772) (ReplayFast.packedGroup 6 0x262c44e889510ae45bc9108ac921960964b67444f86de30121d3c51f0e1e5334b63844f0a0d05ce28f8173285a12a41d3808107d646c4a2e84d28a8b156499a95530a921d0c5f8854502ce1b6c52687410afe4d546028bdb0d3e1ab45bb86bf0a2a4acc5e686572666227444d889f101e1edc41c87970df60c941948b2b015a0dbc0cd8199022e1634183842503d2189413c45458ab21512aa9c17d2af21ab435c9552ae8f301c4fd89f90961113e22a844f0c895d162c081b6ae870bbca56420180aa0802ba0c0e927be0e6ab9fc409076e593a9d8c2c9276115e625484132df5151620985450d5615e2b9ec2bf2b215cee1b29739849a0dfc33887328e731b8c39c5709ae4220cc1b1816908065ce4b3c85330e5e5c22b9cc24d06c61c1cb3c865b0d2e189ab9bc1672c555cd632c836f0e2d5aa612696a8ae670daca24518b86ce462ab98c18d1c6d5cbe20495c0ab43193433582ab2b425612ae6c3ed07b5106636a870f0c761064ae656418dd25902a67c5c50de20f6433a96770d76180ca1794ceac13105406584728c2716ecb0444298d2e1a2c34886990c25108e214861508455cb62e285c30c155cae32b95b6ae530bd426b5727ade22252b92c76b26dd4f0e8ef88a10e351cce39997250d1e4f0ab92d1f50d121cca865d6a121964c4a9f1c37d27c55c8e3258716a9071b94a41572186ca196412687e3113e05a438b868f068d4c460b49310ae3f1edc44e871aae3b1b542718219046a0c0ab8dc23d03fd5c66a13835306aa1a9435682d10c6218e413094d529760e940195717859e097c1ac5715871e47b2b89c3bb09ad5c461b991c8ad1345bc91684990ac25a2493b570f8cd25122980c4990ac24c02b86c1f11c0d5c2e04a8032a61f4c3c29942eb83d2045c17557098d361a3430f86110e395c16b828716ae0f06dc04d81baa9eb1b540218041060d52be24594f4a7931b5416495ff295d17f68de8603279217f2b82d24d068d5c0e1e284ecaaa7554c39e57018d3614c2b7fd24d230d457e36e915ea8cf1b6ca33527d8ca249f42e8435786e20d5a221c64308855bf633582ab27755bee33a83d92cee06ac23954138db2504ab74d6e90a915be6288968eadef0f1440b56f5a3aa48c29ebc89d1136215c41c887d06224f5aa09d4132d1d5086a1087d5235d5bceab28b7cade345bc91056ef87024bc2858c20d21615bb65f496eb8a5a2e8ab74c52d17754bfe91692feadcf100c97356e5980a14b45df56e38a5a2e22a2ec6a30d3e5172b70c52d14795b7e99e8316adbb1b64b1693932d1d5b6e126884691470d9445156d9854a0a7ab6bc57108d55b4e07f9519828a5462b07c3d5297555be37288a2a93f0dc4a51545f882615129e4c3f1047a183a9d9c64b2422487414093baa7630dc41a9528b8db6492e325947ca423192cada928b23b1432e1e282072c1d300e2b090cb10cd300636c93b32c592ffe41c968e97ef58b423d918097df19e42344be587de0f6a15ac2b5045e1be25ecc6570d261a2492591cc97970fecab7488b8eba1dbc9e4460788265a822a4c5490c0e4842421c65b015a222a303c8430a92181c5ec8bcb107a483c95a8be497972ffc2a48bcb17cb59f45f24bcb908611ec3038bd90ab63122421c84322de15243038bd90e82300c5ff8b298db2157c9054843979615243038bd9110a1554b5287411652300c36c85150d861bda2a4cc010a92192c5ff45498d7e181c5ec86dd0a92527c5f745498a921d0c601453d8946151c29e4549a7622f2c4218be5094615ac2a448438c0e2f642b0849910862fdc36293018dc64c029d8d3b1186a2f929d8c84317ee1b143038bd916eb158493848438c0e2f64421854717ca261e24c93b09087181c5ec8c3517ca158442192751795212e15f884a8c0f5b4c2c0860718022ffc2bf898718062fbc5ba86e50c961afca2f8bcb256647645f288950aba45bc905545f8c9611ec563d1e12665292e3a889898d7e4d3a303cbff0c0e10245e5864d08262f941ff8b750afe300c37296d3149626245f74a4b8c9a157423d87311156229c456880f241e1d4c21285330b2a060c525460797fe2dd42c0857f18061b94b69860717ca193ca2f8ac7246211d4b6b8bef0aba50ec39856d797fe193c4c4545f8c9e4884155945eadab0fb4a0380c50929261e5ff89871801467636c855d23394bde0b0808507de0fe423552118e8a2fba4c3c64b130d26263a2898798024bdc56386bf0afe300c2b787052da6261c4c491d9112a48b40ea8c3517ca033c33e95652d1606ec5e58167026a100c29a86972422091c14f92b7091a0f3c23552f7980215fc60192f724422dd297bc6bf25ed5b4e5ff86690cd6300caee8ac6ada300a4016817ead9f033c2c0841302f60f4c5dc56cd819e11b2b65d39324ed50063c287ab28015b26201865b015a10941f29380ad8f151c29f85b72d8b05648d85685829203fcb4256c3816a52cc1308356ad83009c03c812690c71c1c95a849910c55afe1b4884a8f270eac1e983d50de5006600c879302dd595e8c8836b03e2595c44d524584b64912b5ec09901695aee187936aa903520493ed27d26155ae64f6884688cb128c23256b782d2100cadb85330b1a0662b5ac8490fc15ace8e38120ad63134425283c2ad5f03f4a8d560788062182ac0c6b72c0d52a60c695808773))))) (q (q (q (ReplayFast.packedGroup 6 0x5d560819204aea703cc21c80b6ae8f013cbbc55cd8b8a171cae6570b815a3032941c1030082014490286330c76024c2374d7f8c6618f42e285c903420a7c1104d678b92171c01f970a843708cc149821a9a83170c2e482029a7f221c37b4d338f3a1ddc3b947fb8ff61dba67cd5111afd33de05f94010edd337e1ee97592a3d27ce04992ac93e30a8cbaf829e92d735b469e82df1af117b606a80e119990ad62e285c913e2337c15a85ed13e60874bba807524aa4a0a2f6c9f104f625ac2f6835b2ed90ad666f89f112d60ad4bb397630c6618f435b820706360c44151974719ee06ac1ac4cdf93e225ac2f682b52ece5d8c319863d06765d4c66f820706220a6c1c78d6699bf25ac2f6833b2ec65d9c15a975313e65d7c31989f10c7a0a7c1bc839b1ace06941898cf893e727c4319863d1a820a6a4f8ccdf0b9225ac2e18203056a5d9cbb183111a6e5d842e289f3056a5d9c31e86b72eca08341ac89f12eb9337e2e285c9044225ac2e18203056a5d9cbb1863d0d6e34fc699831319e60144baa8359299a5d7466f82e312815d56b4c81f12ea935061c78d40aeab2ff41bd8b02a5075d9c4b59283056a5d8cbaa8b2eaec35ddc55453bd8c6618f4027805305454a0e319863d0b8a46649de829a92df163c340496baa225d8cbb385c50b9225ac110896f056925ae15a97672ec618cc31e85c525060a6c14f91992eea4ce46b1896b04d63322941d763071e4a0a8fec68323fa5c8abaacd6d29d20c4cbb057478b862ff4bb185c904065dac59752838c6618f435b86a12b020c0cad5829a8bdb0ad4bb397630b8617142f683770c0a56044b7cd6d062235224b5cd371a7a0c44bba8d328bdb17242e18203056a5d9cbb185c50c0a35b41888d492ebe5d2c3938d96856b5d8c35b86a1056a56ac1c79769060617b45bd835d163917b62e18bb72ec61adc350830325050ad6a8885c5177a25ac4b785c3176e5d8c2e4977d17861b14baa86db1ada358cbbf82070442466413d974706b60e448c38d31113a226c0a580e110ae20e415a85ed07c61bdabaad77d178617145de977f0db65d52bbfd5111ac65d9c319863d053635241408abaaeab17145de86670b862edc10391990bd65d1c429835b2ea95df6a8886330c7a17145e08d6305562aec14d91991a7a5df4ba557478b862edcbb186b70d425d1a941d28316395d1e181974716395df62e18bb706ee07c458e575f8b8a1724119821ca4ab5d7c02986330c7a4954bafc6b72ebd5deea7a8940aef301042e485c701360414019471d849a1c72174c18105d15dde0f88b02aeeb17142e49773846e0872bb8c79b03895dbebb7836d06be3022bb7ca9706c22942bb6c6b72ea64b2c18b836915515d4eba98c0906ba2da2bb5c1f11a6d5da631e86b7071e0d42bb3c5c50b8618146be40bb811a02ec3cd576586f615241068accaec71adc1c5863d06a218cc1ca94c705360e5ca8885c51a9235e46b18d311afa27cc1408acd1576246c19e831b1a2a341c0859205012a545450b5761a99a341a9cdd39b1b2553b62e185c729d9531e2e285c9298d5d7ebae94d293e725c44f9820d12395d760ba817924095a66b4c8b2eaeb75d6c604836f14a15d6e1b28363152d5d66120972caeaf346c1348d20aeab1d448c3575386d60d9459757518b8617141219750a95752ac1e1575187ee182aba7ccb31a3609ac68b574bae96358aba6c22d045e34d2ba5cd3d04d235e221ac43507855d262e285c709f60f6aba3c36b25055b1e2a883c2a7ef0b8c9fb569f8dce17aaaefc55b18ed56ae2e185c927114f6e00693daaa57042ca9552df8db61b0496f85eaaaf333546be828b1a9141ee17082e320f54d8e36a95ff26c5525e06d8145031a0712993c56f0a0d475e1fc91d6a517401480e826b1bfd1e2e314878a958f23bc1b4893e92eb128491442e985d21c5a2cec1d32b55153e32b8ac6881b10344c0859d00aa013c2a7483d8d7e4a2a2a7c5af08d510362c3859d081a5b1c4c9440d8b0e01ac0378529292e26442ce883d12ea25f42a7840c92eb1674a4b8991107a1574b4f859d00a6014428886d70de215244a392070aaa22a485b8fa910720c5437f440d8952103241ec975292e26442ce80510a224c9c4be855d2af220f441d920f22de473490384972cee1522abcc055009e577c2c853278b3a4c9aa4bc59d00aa0144288949712fa55e4254850f0de2152435f928b131955e62c3955aa92f167402a804f2af225d4a4b855d13265bee33c840908e5525eabc89750b3a0154027851108d6102423a84730b2219e433a883b292e264ab63c06b00de5b1c29455798b3a0154027846b0b3a144423a95790ab615744bc89932d8f1bbcb4fc4a1074d55e6b4f920f0ea2473434692b0a92f525c2a4459d8b021674aadc06f00d614a2339c6730dda56f2a4fc3ef07f211a2a2ed2312b9a5a82a16c36d2e4507ce021955a8027047c00981f2a1970b24a4f453d8a7a157c2b08c6a8a7b31442ae8c4682e714f431d86430c5e147c2a384a902e50e9e02880550a1d05ce1d384d309a21b440b9454589121112258c5450ab25d1c865817d0ab22204258942d232e26d2a16c55902fa2204258855f186a275a865c5450ab2301cb3e8c05186a2fc42af8bdb149a113ca1690cb16ed50b638d865725662f32865c4a90826465cb7d8549131a) (ReplayFast.packedGroup 6 0x32d402b83991965024e0498cab011f035c0478cb48127073c1cf8caf2e8e32c4048c10100b5015e06d85ed00ae5434047c8e31991017622b8cbd09d6116c66340578bda015c4f98cd080b7016c02f83ca80af035402b975319a5015e02b8769009e359c01f8093240a03ec3b28d0080af2384027803f0126481407d85ed0436238c2e485c32712015c02d805f00ba073c01e86a90c6616e422d84571b32361c6838d491a2a34f4654839f1b1e0764677873d1afa060415a872d0e5e0e2408d87750ef61ffc3c687490f4a0f1c048808f234654d4274856110c2173c0b8833f10bd0e2667785c90b864e2469e82e529d20e246bc48e387f65d62470c093009e00fc90280fb014e1d921e5c3cb02591d96094805b00be073c22d84571b2a360c096839f079517b607080e30bda35046ac8093014e3572289c7650eee34420e7d51119f2073c25d8d96890b1604294430587c248f20e7ccf9039e0fdc2e285c3243233e40e79751090a0c1467c8d4529da170c2e381cf07ee0f0c21f950d0836132467389810b8a144c6c48ceb198235ac6a38d5b00720634117804b11c2362c67483e12eda3602470ca7d1b0a2a0a289ccf91a8a073c1fb83050b86171c1e1843f0992339c022863d0d6e1a842898d912e5a08f4183837906b201b4bae451399f23514a7681cf13020c142e188e31b0a29f428988e091c7171c2e18cf91a8a073c1fb8ce7130253b41828a831a4623862c78d588a270c1467c8d4529da170c2e381cf07ee0f0c21f950d083626044718a7d11c2362c2c78d69197e08bc67485130b02299a691c30519f23514a7685c30b8e073c1fb83c3087e543420d8ce7130223c44768a831b16163c6b48cbf045e33a4289858114d91216bba81cf890a088c0e785c30b9207fca639280890b12146c94ce999f23514a768305099254746748759031a1d94057800d2a3534469ed80ae890b0c140a68cf91a8a53b42e185c50b8e3634a8380e31a220fac44c83c309b6106c2424d11860a053467c8d4529da541c6888cc9254e3634071939b1b0e013401b8a0e9a23361c026830519f23514a768d8d01c6541c0a6939b099233bc01c8d10839f33e46a294ed27360c142e185c71a464a7c0e78d931b1a3324a8380e3099210fc67783c300720fac6c3804d1a231d7c3ac8d110eee359ca088d14a53f088c2e285c91ada08a410e8d48839f4a7c18280db19f23514a76939b254e13240e78ceea54f0c1467c818d099233ba94fc30519f23514a769506a4fb0f8c3af52579a2223528f4c04719a946fe115822f1a7a537c6b64d8f80a25d526a2d5111b2d1f2636487c8890b0fa424292570a39350607080db196933fe0a6813f19fd3496026804b1a89348e0a68d19829635aa668c0e319a134466c9952f1b0d0c16a8883051b2d1036518852d14850c16206951119f20e441cb839909921adc35083051a825d2a4c2c2691a791df60808d22881b33e469883f72eb25d44bbb8cf9081a332c6888d3107ee5cb468f8d1b045e349c0728cdb028e00e42e385c307ee0f0c02780450c7618ac2e48237047a346468b94dd0096261469584bb0892024c01980fb023e1dec3be923d2806349418a974919e1261628894ab130934462648d2c99db1ad435b877f0229330e12191be930b170c2e4971b2e9d26062e185c707ee5b1a486c5c90b8e013c04980330d6a1adc0d281a1022921fe3249598886b232c29688c4881b103467c887f0b86171c1f983c30b8a106c21a93cd0c0a332243fccf9017218cc31d846d0c6618ec2e297688ff704f4b5743b187c60ec22d0c3650e2d103667c8ced081a168469685c30b8e10fc1e1807d016d168605c86330c761684696440d99da02e467c86330c7647a420685a1a9da11b4a7680450c6618ec35a86b70b8a015444c92a308de13242808114881b02e4319863b0b86171cbb5846d07e603d41e1840d02c221fa206cd11017218ec319976b08da0fcc07a84730b42069c2068585056a18f435b83590b021ad42a18045011a243404282231b06330c6c78d01006e034caac83e30ff524362e185c7078618ac036927d27e624340b48979130226444c286c5253d24369de860900a62432206c63d0d6e0d6435a863b0a86011435486af0d42130c95380530c124ef42068d1102d22436abc890caed718f431d80a3008a1aa435a86b70d5e17142e486a100aa2264951813722ce130c95351e9817233e4319863b0b8a10d48f4976991321604237487f808a1ad403f806b10fe49f635a86a1077a134c0ac9557024d47a631d8cf9086a18cc8f444358b86171c1f9843499db02e467c86330c765da4bb5977d19da02541e6846e9b2b36546c184eb1a0133b605c8cf90c6618ec2e2927d033e11cc44c84db19da330c680886f0112034c3c3877124fd49f605c8cf90c6618eca76846e9b0b1b1493e4cfb9b0a5dfc27084e519f55dfe6c084eb19fd5df6bb580b919f218cc31d977708dd359e028810b1acd5ddea768d2caed733e4bbb94ed2ed55de6319863b08d95dde05c8cf90c6618ec2e2846d2edb160444c54ab8d6a170c2e386a107ee52aabb4ccf909925da4bb584c91b295dae0d18d2caed333e426484c301721aa4319863b0d6a17142ac8d2d08e6067c2848898aecf18cc23757658d521ad402880550a154d4e0279352aec70574bb0c3f90a51)) (q (ReplayFast.packedGroup 6 0x247c90d4935934e1b54670892d92ce14b499e898e923f230448f93330d3a514449f491f913a4f5c3b5936f123d23064f789350ed307c4a40460b8d8222a4b2c883922be182c4d684a119cd182eb2c84a319cd0b6e0f689d10d82269c36c8041008a26f4251899913ba4ac444d88390dee144426a86d5125a502c4ab41ed80e601dc4e881ed05b614a425085110ca61b044d386d90dee223444388850ed6215c3a8916f0ba64ac44ee86cd0c16274c2e286f112ae14b44bf81f108e224b2305c9a7240e205c43e847d8ab20e361e282070ed10b6e36089a705b64ac44c38895135e45bc25088cd13a6486c9eb895685b7269c02080450806277436684d5094226bc973866913ad07b61c689d10d82269c36c85cb0082011403a807703da11f430588c119d61bdc37c851105b6135436a86cd0d390b6e4d384a105b533ae4d3855d0db227440398041008a01dc44688850ed64bfc9b78497116613540e5852891834ad4968915e88fb269c4e8855d11820e3436086d919d65a0497f8833110a22b49038ced22be11f2676c9a70e5650e2675c9a70db227443958497093211f46738ce9a40e50e2673c8ab11521dac41c86c1008201149b786f70a221354459c6d50d9a24fa23ec9a726e60b6e4bb852d129d07b64d389d10aba23042e589e100e201d403b860f092a22cc47480ad05b6157436086d9008200fc01a8043240e22a44538e5b1c22372441c920f08ee11f48b881f103da5a1437b42db871a269c4e8855d118227d403a80770b96183c36086d90b761cac039804128724dcc29489b5267a0dcc431851506720b6c49c48c18ca619a423d943b2c590e364d3855d261a27449908167092e269c8fc92070d8249c41c68ce70a5a5c244604ce78a92072c4bb438d819e01cc020804500ee096ca69835523da1a9426a838d0a52334e2c081b893a3269c3958cd319ce2742669c9a70e56334c673c3930e8d338636c8041008a1afc999889b112a20e491686f722be144426a849709461284b4089ac99a727844d3899d0e562794334864d08f61a043a38869133245bc4df8ccd8aba58b24f0c9a70e5632b43a349a79302278466689a699a3010401f8045199533366568041007e01143a38ccb8aa2134465ec5af088932c60398041008a01dc65849e1930201d403b8cbd0726183c4f082d500e60104021807512da0ce419490731e5e0b9488087272225278603a8077197a0e4c3078ccd130227a436089f90c9a106c038803f199622343b58849252e1d144f0849508f6396c1358686999b26046664cbd997a26044fe86bf2562226c41c8ccb199b1b7c4b64ccb92821b5402080450dee1be4288832509aa1ae4bbd4cbfadf2135265ec98113fa1afc958889b10722604a05896c99631344a2984d69333128c02080450d9a2662657c0730082011403b84d1233614a2656c03f008a15543308409089532ae2dd9268995307c4a0d49f384da419a4c0c7432bc601cc020804500ee1a7c4c049998a9a135a4c1cefb1bfa061c7dc49818d561bbc29484d492bb1ae426b490d8d3e1aac26b48e19dfa570c7dd47a59b763bcc0c18edc8f1b052c7954769819e1de4989476593060e4c4c7472f92ba0e4c4b3472d8d7e529a38ec953065224a234ec967065224fa2f6c6590e39175e36094868b9f26542b089968b7326642ae89968b3f48f43f644b58082011428f84d087271b2c817429580a6013c3218637054507667d5859f096a37641c98295008e39ec0258f79046e175c7b7826b03b23e0a2cfc04b1ef23e8491a8faa896b011c99c8e7a8727012c7bc839323323dbc0238e7b05263e0c13593391bb10f2e1f5869c87273e8402583931ef10a567d0804b1ef20a541c9c5f91f550a567d0804b1ef20a5468280471cf6340c0f0845e852b011c73d804b1ef23e846828d03052a117a1c4c17505a2534a19fc2930466076607582ba82e304fca7f4133896a131435d40d1a6162922047c6e927d9017e36a8a1b0da22924a0e8a2c80bb1d14527405b80b601749f484392672017c0474091839e0eb435a86a1099d023e6ae80d719a5017602e805f8732017a02ec05d00be016c01f890d0121017602f805b011e0344099805c82371cf43a3405d82b21adc2e185c90d420174093809127120e34181408f80be016c047805d07260246a898ccd01b23562047c05b01a204ca02fc05b00ae017c0478d2701b203946658d1b00ba5d1c676408f80b6017c02b87691a59017e02d805f00ba06ca02fc05f00ae016c01380a71a59017e02b805b1a4e036499c8cca80bb00fc2e485c726a5016e02d80dd00ba017ca7b95cd011e355c67a80dd1ab6139c0e7839f01a6333404997470122342a049c1cf075a1ad435084d4811f017c4718057073234c202fc05f00b5017602d805d00bf037c02b8d2701ba0e646ac405d839e017402d80dd01a6333422b8d57073e33d402f845b1ac213ac1e39543100202a43bb8d5d00c212fc670405d8732016c06e80571a36015c4718d3080b7016c65e80571966017465580d70235017602b8cb308ae05c202dccaf00ba32b407e808f09d6073c1cf805a811f015c6598cc7011e06a4655408f81b2023c65f405d995e015c659809309b613ac2738cc71982167c02e8cab01b25d8c65f405d80ae32cc02e8171997e039408dc3991969024e0498cbf01ca) (q (ReplayFast.packedGroup 6 0x10c03a82ab03e20aec834427f872600d44f486c113f2192400d891b0cd601040218301064a25b415586df283d01ce3838626807f0b0ca8740358c2614ec1c9827f003601cc038803f008601d401a83390576173c1b986bd13ca24cc15583292176417c1378e188d7b09fc35e82ab00ea01cc19c803f008624e40f8832920d609b470246bd84fe4884454883907021b64a2d893906524b5201ac0350a7601d403b83930c1e0dcc35e807100360aec01f804320d238a413790d48d7b258c155827e806b184c13f86bd055600d235ec6d904fe262c49c84b506be23a201ac613003601c403a82bb00ea01dc29d83930c1e09fc01a86bd0eca24cc1bf94768d7b010ca2d906906fe07c449046138a7609fc33880350082010c1bb88b306020c9436c85cf12c61cbc36086490556507a2e7c27f006a0e04296898b2c361d9229dc03513ea09fc155803504fe173c29d88688b9f173c01a89f504fe19c434145cf806a193c4fa45b985ca0b8c71545458daa468229dd6f112cd12f6b40869322d512d616093c485cf14ec0bf427f84fe0b9c00d8035122e245433484bd06ea12d225ec01b04fe245433482e70daa010402191a1096b23f4b21890285cf1b5400d804100860d6c8d088fd0a5a240a13fc01b122a006c47d8035122e0e4c48881f10db200d400d891700e2010401f8043008a01dc13f835b2392241c1738db31e0e107c784954f1e150b9e00d839312221b24170945684ff006c01a89170cd21c1400d803f008609fc8e48907283622d213fc01b1332242c1c989110c9216ec039807100ea01dc1b9890329de09343138cad120d04be1b09738806b00d4389922a806b010401f804504fe134465e827f006a04bc3df86690d7e16e213fc12f1182247c01a87bf0c9619a42a888cf132e26542e7882b0dc620b40b4836d12e622cc491412f806a1b440978551097a0b9c4ce412f986a00d43df8041008a134425a8511025e1b44b6e8cd1133904be01f80450a8a173a01ad3330f7e22548b780350d7a1a24363891f118247dc309837f025e25dc4598926806b227442487bf0c9619a401a86d1123e230434182ab0c2500d601a889522de09fc48f88c10c2648844a7812f8f7e4884334812e8c271efc334801b12125b9c485427f912a45bc44e88490ed61efc32586690e0a006c36a88fb12664eb4a6b86830d02107413f8612806b161c4948c35113620e444e88490f7e192c334801b006a242c458892d0db2136c34186810dee1be415682af08f2053c3af492992521b4449a889522de226c41c801b244250dc48849358f7e19a4b7389290d461a7c44e8857129e147c8bc856d0a0a0f1440b895e925322548b787bf0cd2006c48f8928925b22548b787bf0cd2006c4964929918224a4496c90b135a48840974929912a45bc3df866900365b9c4849221129d1efe494801b122a19c43df86d5125a247c46089b52dce270a496c6d50f7e33844eb47bf8036010c4948915134204244f286c50f7e22cc4c5473386ca1cca494c6590036258c372891512720e0433886c72c6122ce02080430daa0dc48d048a3a416212e3e191da8ff704e40dd471d8dca228a2f2c043008a197c2f2469d8cd21a0a305c0490ff507b62519492825f1b8c39892770abe254c61a8956803b1b541c595fe803724b400d88b30da2182c4f381f10daa04bc47780ad00e600fc021807506721a74702401b83da1c742a3801d1252006c425471d825e196c49686bd0daa269c494893f113620e436c81ed0082011426884b50a2224d437d8c350e3924fe8c8871706ca2482494c93f125a1b4436a86bd0d4a04bc32d81ed25960d6c38b889d0ed630d4494936f137d24fe12d892d0d4a1a8c34f81ed003e01d449a851f25960d642b7850903560e3c14f91cb053124d649686bd134e04bc958889d0ed6261c36886d5124e4dbc4d9492d8c1624d4496893f0d86182c49a892d03da23044e4891f136e269c2b0869d180227d2496c92d134d24d60f688c1025e1afc49a894b23224e0c4948365267a25ea4a5c1ed1182269c36c8041008a226c41c86f70df2144419284d50d7253d438e4935934e1afc36c8041008a4ac444d8895107248b437b851109aa125cb51956c923f010402284a10a3e1352460c041008a128c2a384d6909705fcb45460b8e8a07b22a9c6692dcd04be0f689a70086011403a80770aa633444ce8393025e1b444d1860d13421afc33485b90a8e265c4c39179132916e636c8041008a134425a84d70a22265425186f72d96265a2a9c1ed008200fc0228ccb0d8216ec4d386d905ce144428f8553110a5a3a2a9c995134e1c148b78805186a265c2e78499246e1cd43f9831912950b9e3608041008a13442a38553132e268c4c3865123b2265444e84a110ae13548bc856d0d3e267cb7b850483db27840f689d1134e252c2968973267a248c17389a3057e15e619486c12cad0b9e0f689e11296269c2968973267a248c19489d10d8226642dc8c0113410b6e19482bf05cd07b60f689d1134e0b6c4a9852d12f64cf4a0e892885b701cc020804500ee128c4cc860b05b61b5426a85290aeb15d42bc919685b72664657860b09460b6c4e886c1118224fc56389670d3a212a460c9a70db24ccc670889b097a20e4466915f0df2253c19489268c1727444d386d903da0b6c30589351182) (ReplayFast.packedGroup 6 0x1c8c8924d7d8e4638f26b5c08126390c1e11e8243060d35a6326847b2d35212e4258b289acf4bfc44a4d61858232aa6aed65d09a5356e33686692699356617b94cc95375a641be8381153503fe07f93f69aaf0c0c16582189a8f2444a2749738626073493089729a831b642ae87309a6716540c195b69a5b187430c961692f734142ae92fa8e6f1a24349897a8acf0dc42b347358aba341439a873710664de2691c16710cd33de1138cf69a230c4c0984d0b84720c0a1a4c2c302d20d22682c55d115a4dea681ce4904de4202680c69b068533e62878b9499eb053ca9d4ced8806473c9584ceb818e074c0dd4ce78d9a1352670c65706de5c7c8bf4cd1a56a05a48c94ccb83a607440424cbd8e0e581a658c127005a07f2657c99d075532b601b803d1c9d300e32f87110c8a09841dc80329797540c1a349f98cae27e2563c65b270127f6b43878293f300dc01e938093eb1a6c1a349ef8076012ca70890893d30504189942082b70c540ad49e781c205c200dc01b1b1d279600d91d693c3006ca9549dd803649524ebc01b2eb9274e00d97188833006c20c4201803608024e8c01b2d9d272600d92f69387006c8d449bf803657820bdc01b02f512be00d84ae937b006caaa4491803612424dbc01b24190ed600d83b48b57006c2d546cf80361b3a4dac01b261126ce00d9386935f006c8b349ad80364e52256c01b0959269e00d92b69347006c9514891803622424d0c01b22c1267e00d921e881f006c207499d803648924ccc01b236500ce00d8032810b006c04249638ce2258a4cbce2521ce107c86f499584da09a46cf498f84da09a4704498b8d6a4f1c0e7492da81624b444249818ca21b0498593d7243925fe386960292f74a1c298497785424fba4b9c141025503ae075974092db1954b3849398cd624e2182c04d0609010e1f4804292230c6c488451381b6144a0b8c10102e10ec602683b08acf0b249b141738ace05ca4b3c6bf2df9258e3718c028d931b24b5f47c98caa1f22287c5810a1d257e38892448b4319642d0459d857216724abc6c72859254e20494ae929f1afc908491386f6590222ec0ff122501d620a807480e31b54038403587de00d2112c22508b9181e2bd8606895712acb27494b89565cfa4a2c6d5263511c636a847086071b5418143098daa0c220ecc04903b1185e30b95b28f4705143d149418daa4b6249fc7092b1124e63279424864f1c0c1934935806254fa2fbc69f0bed24ce360948a925b1b0ca3549298d864db23b3c6c128ad02be36c946c80231b0ca0b400582860012005c2fd2985001e20f800b0ece02bc003801100390c16071830480871624021492786de0dac5154923ae4e4ac2490d7251155247e10388fa923758b492493ac922f18a4317846c922b37fc828841f208d119e0a6814b0df5118623384610c89244e0c4952692230a041139400860f1b54183490b9216395c1f18e5092170f841f48e529007006c5e54771828e063469991c4878f1dc4401927f00220f1a484c22b050211721cfc39f07be0eca483c03701a61d3a1e6c3cd014e1342481c711059252b247ec07d00f6183247dc0cf0cfa4b6a287c01b0cfa1bc41ec86032d42582410b921f095a04dc28748ef87f2501a474c039006e36c2467c6dd11831454b4748b59072502a444c09b111122ce11383e9029e03943af48a1aace04c23abc47b256a156c916883b18911bf63278249055609ca309c2bf06520e4a1d7c02b005e05fa147c1430282443a066c09b02fe06bc95940a38daa0b341844077828604b203ac25d019a028a038c375234101163f191df1066228429a86150e35010e0a484e5075d010606c80be806b13ec9ec802f07b5007e1899524803b00f420f83e525c5006e309801b057a0074a7a401b80e21d5c362801b003e22d447e401f806a01c41b2875700e2461c44d8839003e0c943629404806b00d4038930b0ead00d6309828f128a1b7c00f832500e21d5c36285bb0e061b540208045113620e443d84970dfa144426a401f80e21d5c362828f0036007c48196fd1315007e309804300820c041ad80710eae0934459861300860104180835b00ea006c00f821900e21d5c36285cb006a01dc460891b11fa2454307958f230e58ec48948c180e21d5c362837b116b5bf44b148b3adfe0d023abc28f00361d5c481898b055619ac03888718d7e4eea3dfd285249a45da3abc75700e20d943df887110d622c44b193c3250922c6335961c90e301c43a8871a8f7f184c36a801b0086011448885e3003600d448d807500ee575c30647578cb201c2147c8b30c2501c630988b300e20a3c4d1801b122e263c12889670eae4a143f087b70f7e561447747bf80e2006c48b82ab13e91d5e038898f06c623ba2f2c24906c656143ab9284851f01c430986d50bca27d4038801b122e0aac03a80770c1e01c400d89170cd600d44fe8613003e01d4459898f0432259c128837b2b1e0a3c4f747659d4e437414590928e5f0aaca214613806a26044fc86130e5e01c401a89fd0c96006c48d866b23fe4642397c03500360aac48d46bd86f621c2313c2e31ff9184e01a89811281173e24c85348a7706340c08de087271b249b240718e8201c213fc6dd10c501c63a280710e4e1c846584071872600d44f489f90036246c03a80770c1e09fc4a0801b00e2)))) (q (q (ReplayFast.packedGroup 6 0x27c14f4013828e0b8c00945a38bba168c9db516b80920c2c93f80010e9d330e02a83f1198510fe21f93ce8a0306e428081b2a2cf17748de516380fe5942373c5bb05821c24373956926dd45863758a3ea22f19f4b664fb58cd2367a783c67d1e0d3b7e0b48347249e219a6f3cedf1f6a06346f341e383c60872880ca2f14c20df452050fb86f628fa7dfcfab06264452773cfd71dce0b8c7df50df85820b0c58e50818106125283fd07f1c8609ac86b507d8102049c6ae50778b7a199c4fa506b94ca1584538506795be15845745047849211ecad04cd1952a32046688c62a05f1b9437086e317253de61608f78a05b0dec1bf8b8aa0032f7c2ad8bea938752244e14fa1830e060c77a416583a20592169d70702fd07960f28263004e0b4a7c1c83b0b253de615f8b709edf0afc37296249e5f014c11b80849e0f033c9674eff8aba26fc45392069dbb45d4a0d4897901e483c3a988969d4f039c74ac6bb25fa05fa708d37d2835263e4c78e109c4f064c0c88efe891b123c24680849c1f383c2ae855f167d383e5a585611681340e5ae8b550ab62d22591d4b513e727cc134826f1c4d27ce4f98e0e926b340c88e403f96462ccc58b8aa1007e2d422f2c2ab0bc920364068df9205a064c77a480d926a063c4064e7b8352245a72bca351ca70e045024e519c7e3ce40c690369c9f29ec522837d14652c4602480fd06264b0a54dca9b1621386603e80830575384683b826b1c71368e1358e3a932b265474a826b1b45381606794d093eb0d8c4fa4de19bc22fd45d7837b15f937866f08ac307022dc26f0c37f06fa2ac26cfc1692c550c76372831c960720cc3cb8b029a67408c80082e31de92d7e0b4897a85f70becaab817e960702b432d96b693eb093432d807293c7196c65e49cf96460afc5b749bfa31a483c0b491bb0a6218944fa42118daa0b241ba821093571b1c1b0956e896b0d7c25a4943a0ea43dc1718f30926b5cc479848978806193423d8d330a650d16128837f068910662018536882f105c20c47938b2a225c38d47638d76133c1d681ce89bf1b7442a883926d617a426f86f681d703ac99e87631b161d041b98ba517822aec3a291c9175e2e2c1df864d080619ac38387571732240c5de85bd0d0221ac124885c81d71d8c075874116391d8e3a280eb1b161d041b989ab0ec62d545ae840316ce11ec49a86ad0f2628aa49ad2cb06a62aa40b387ca8f271d5c5a484a108f61934201870712863644a5f879306aa05e401989bf16c626f44e78aa9126a19ac1d683bb10fe2d7a4e7c9430a1d26fe32684030cce1a04435880b24011e4e123863904b6098455489bf055619ac5b195ad0d091d8e4d586df06e63644a5f8d8b0e824cf416490fb27624794123864304c2059c3c98c8113f632545868a95136a00cc056865b0ec6328c4818c63256a20c440789e327011d8e32d80ad08061c1c2de866f041a32f43b1885d106220444298533084a17bc2ac92a48f27091c326879315e62bf418b8707080611ec3ab80ad15ce56dc481880905fe2c223c9c66b0c9a098432186df05561e4c4e78c6f14f626d4019847b015a1a14436886b10aa202c138842318fa278e1d683d507551e4e335864d04c2190c12382c908360ad438384030f96278c23d89b5006611c45818c8b07761e4a581c5bb160526ae4d5837301d61d048e48b3c9b230b440ba835293571b7c1b994bf0e824cf414490fb27621c8c0ba91c904c2190c16486d5056a26ac61e8033136a193c2388d910776177ca5c83ab0bea0fc43064d91986630f456d891d10da22c2581c91d0ec125c623d87ca923b1b043fe88390ba61be40f4832506050efe5e08b8b08f62eba0ccd40700de0efa075c37303320b5448e83950cba4724a5f86cb0e8a1d04a91940701d6014c47c897113c62c0a075c373297e066432e86cb05aa548c48e8f7d0bc23eb4a6a83bb051a12dc3a082b50e1603ac35d82d1006609844d940eb86e652fc0cc865d0d960b54a91891d1efa17847d682410e8a4724a0386ad0be217d496583510576190c075846c993b3ce4171907c923b066432e8373239252fc365874505aa1d046f0825b04c25354a9183bb193a367c1a982d1006623e44d589fb13c624741b48d909b3f38140ba8d9e9c0b52fc4f18175006537860cc865d06e64724a5f86cb0e8a0b543a0835106aa0b44a6a9523077632746cf89e30d0d37665428a9508f629824f1c9ab13f611ec4f14d9fa97e197436582d502f200cc029806b11f225c48b18b0386d22c0a64ecd6b092a458c07a839a877f35ac3679407077e4afa581d0f9222e0c44850480d9dea06446de46c986521b7c37d468782f200ca309c64d08f61a1a0cccd8b0e82066463b8a7b06d2184a0cccd9f0d920ca436f86c30e822a2c1b48c9d0c9e1d041b987452392322c619847b080602b46c895b7160620344048813246620e4916879902ce1bec299858b03311b266cf87410dbe0ca40f882bf0ece1b2454a4d9f8e822edc3a083730caa1d145d791c9171628fc2018bc1015a11ec9b7884d909a1092427c70723c51f2e3278707049219ac155868510d6483cb3d885c8c274dbc42787cb0c262e926cac17d1341364612495a09b1f485410c410da8b204326c5c3730a87128c2a694a10c5e05f42a14d8381ea50526c0d577115535f63308d7d27d2) (ReplayFast.packedGroup 6 0x2fdc2aa8a548f4b23649e445fd91b22ca49108a63062e177e8f692cb0a1e23ec15b91728bbb06240c58db08ba34a243d24519850633da257c3e5000d09ce2968a9481a31d0454a40c980ba0324068852d1475034606482f103d2019413988ab109212bc068828d0e8a28d42aa9471145d12be02e852d01910bfe2aa96a484e7032403294d68397157453140d1947628dca6b86c10c92511a064c0c90e8228fa064c74501921c8c32e86ad0c5217f4330864705ea1d0435c86a5152a37645458a9109ae1b0433383ad0219032602e86df05ea0bc40f4870905961a9439487450e822a1454a8555294229846ec8a7b08061d5c53780c9151607ec12680d10bbe46cc30681cb2bf5034632683ad0bba108440482ff26e62a42064c64d0d721a94360929728ea1dac1d6888d197d01761648a4d059228b40688a4f06ee017452386b9059601943a08a510a32032202ec2c900ba03461648a2d04e62944372806501a222548b791f71499034625782c901a2291c35c86a50aa24c2c524810907825ca2257c2c90ba1034616486b905960194516827314a203244538751115220e437284af01a11f0e1db8032895f196425745d1a6662902257c6bf26661bdc93d8a410a224b1c52240c98dca57b44208a050abe174452140658592019451680c9140a0e041398a50876b08344a740c98592019452680c914860ed435f86c1149e29243a083770cba1d148e494a1148e29043ab8e4e876b019416480c914860ed4523874314a21d1452788cb05960b3435c84af130e393a1dac065059203245218a4d076a293c3a0837714a2146459443b580ca0b2435683b52bc629421dac06505920324521884b149903261648065145a1b7c52682cb0d72577452887c3149e1afc0648a470ba2228a064c06505921f0c52786bf149a192c1da8a2d11960b2c16686ad03aa218c064963d0a91140644d91da819319dc97789bd019245c42804863854a222c2a4886325dd222eb1f886d2b75218e2b781d5137a0f44b838135134d1f0e164806506ee1f0c3a28a468f870b240328a4d2bba294416586b910c50ed616480652bba294452682cb0d720ed43e18a4f06ee1d1452388638ba21464b1647c38a2228b436f86bf24951746aee8a51119615742e843b58592019452695dd14a219a446582cb0d720ed452783770e8a291c28c8d410ba329144e893be8a3322ac4249471239229021dac2c900ca577446582cb0d721ab438987470ade14242828135276a0fc44d395f282cb04d40b2433f8f864d3a177c40f088d0bb6325872c80cb0194139c6ad2bc5019616582cd0d720af4352920d06f60df447c8a1724222a14032835b05e60bc41bb8a97049a196413986df0d7e1c5cb82889d1136059c3b5883905de032401986f722be0bb42888a6f09aa0e9416e42ef8dbe06e4176ca970d7e2a1435c86a50dee457c2888a6f09a613542bb83ad0aae17440848a8a84e70e4403240ab87e61252032d21103324844906837d0592440454a864f049a02ac0e981bf06f6285c38486b9242a2a5c1398e4f29421534317806484e7376454a8a8508061d5c53782730b2a20ec17f969284e723e42ac83b524625884b5040aba42202ac0ccd1c90e8d02ae1649101241a0df436f837b142e4844542865b24322a5c6ec82ed0572558c139833d03320e5454a86df142e23e416582c9067e02aa0ccc2c922022a1447c82bd092a0fb40cc83b52cfa5a845458e4f0b0216ec360886314dd02ae47a88f7142e02ac06782ee867f0adc15283dd0a32269c309812510da21ac1808839241e07fc37b828d0d1a1534ab68e4e85df0bbc8128e8d1bf60cac196888a85df5a5c7548e2f273e09bc932906f0f360bd4a4b8f28815702ac7178dfb0622035470a833f1b4d09ceab18dd9152a2a1447a88f711f20a9432d824d05960b3435c82bd0c2621ac8c687b3068e09dc1398167015607a41ca8301024a269c1ee82ef07da46a41da807524010bbe818969721f10bb647c86b90d6e1ab435986a507364fd419282ef05da0cdc90f886d10721be437f86c10a222a2c26a865d23e246141dd92410cee030c2d5521f952a2a1416682c90d6e1acc6b48681152219940678e052cfa072cb13921d827206ca90cd211242b1c4c3a35211a41a0df41bd8a17152a1d1454b864b03aa53e40b3920d06fa093416482bd152e5d6c908520da41a28ea908d3c3068d48369068a3d147e0dfc5019211146a1afc36c884b114628c42ac9218a423483451e8a3f06fe280c46282cb059a1ae49088a33095f15ac2a384aea42328fc16492112aca4402908c6bf0cd2231435c86ad25625b9c44e889b146215c42878857107247fc51c520da41a1d1451a520d947e28ec1bb837f14060b2490692111462485490cc8c50596157451989d1136d485651f86692c5a22ac8e48a2f08f615a2908c8c50a2a157c59488ad0ea6164423a83b52461483651d8a3f0ab21604518851517ee4724880520591960d944795201875600ca8ffc66728cd277623d85691155200e4ee895e8ad319342b4415f82be03d440151e58586199c26f4733849a1cca8f1c9ed22de0b0c1be9482a3af1964b9d51cf849a0d9495051c5a68e48828d9c4a10a4213524f2c04f13c946a61f99406a34707740fe51a187d21df28c9c6a50d72133a8bac149029a053c77851718136)) (q (ReplayFast.packedGroup 6 0xdcc8e4828d0a9a1d14075831f169630645cd8ae9244222ac3db9660863f03ac1568669049e0dcc8e4828d0a9a0c7c58b8b3315424884326847b11562124196c2ab0d090c7e156824f097a0dcc8e4828d0a9a03ac18f832d065e2b445578d6928fe502a197d1c516fe35a443587b32cc10cb65768011173d0c7e1b994bf0d961974a6a80eb055a093c1b9828d0a9a52fc25e91c9075a0c7c568847b065a22ac40780ad08450cb659495fb15b90c7e1b9828d096e12ec156824f0a9a03ac18f8b292c5a48842ac92f917190c7e0758373051a15348e484bd049e0ab436186d9115622a441c832d063e14542af86fb17ee0ca45bf432d86e6230218fc7b72cc2302a156c24f06e60a342a6865d01d6170c5a88ba1055a2bbc91088b511510ab64e3888a849f0dcca5f91c90d961d1432e874101d6093c15694390b6a0c7c12d953706570adcaa0431f8cda16f41968167063e2b5c57c8d4106aa0e7c455431f865a059c336832b1a8222ac45487cf08022cec5c3832f063d100633685bd06aa0e7e12389e286572eac1c0922124d60caa196c66d065a0cbc201833117560e0457c43318aba4d7c6a0432f970e0e0456b432da43622a445387cf241e0cac2ae897b0a661a6c2018b3b170e0c7456b432b96b22eac57c831f857e0c76194820d06390ab6365865d06e60a34a5f82531b1e472413e8d9102f219d4143864329aa0eec019804f00aa01a42ff955108d90a1e33a871106a226cc35695bc84a7096c129427d86a60d5413e86ad0c7256f213ed23313a5093e1b994bf23921d1432e85c30802120c346849904fa093c59a899b181a0ca41438c27111657ea143c99b2afa222c569424f84fa120c24c868d080203ac334864d049e15a445594d724420a1cb1f886d28dd0a1e1b994bf0e8a1b2c32e82ac849f03ac1b986d904fa120c24c868d080252fc3a286cb0cba11e423f824f111a22ac9108287055b249412d82530b6a23ea143d5b128161bdc195832d125624bc3af424f81d60dcc36c864d04fa120c24f849d09321a6c34b868d080219a4a5f84bd0e8a19742e185cb101e212465e8247050e0cbc12782532bf62b7a129c373297e19742e18711259619dc35682d10c8a56f44cf424f88fe11e432686d90702488445487cf1072234418f824f055a1a72127c24f04a6185c01e8892863f0cb418f432f96ae2754445801115ed0c7e18f81430df50a1e42b880f0c9a17a4ab888010fee0e7c4a4427d8906126434b868d080203ac33486d906e652fc8e487450cba170c58c895912aa2e045c784030c9a146c55895fb17520a1c23c847f065e223442b8849197a56d413e95ba865f56c437b832f06621d7a143c64d0cd21c142b4946f115621b443594d710aa217414395b48a37256c4454483880203ac1b994bf097a47243a2865d0b86120c4ad8b191702146c4458ab08a3719a420192e7171e1c1413d851b2bf62ea228dc4030b7a02b41b489388907100407586690db20dcc8e487450cba170c2418b351262100c9738b4111162a8c1c095ed1156229c42b920f04e255b4afc8b568907120c23a840101d619a425e837323921c143a286cb0cba170c36182bf06523dbc2ac85610a36100c32684790efa218c4929233297e53540b383ad0a6a20c44a6c80f129302b49c0492595be2bdc460d4bf2bf5218e2de892c8efb1b641c095ed1152229c3e78839241e0c7c37d877d2ad9146e4cd8c0d1b2252fc4cf895f260a218c5694483880203ac334837323921d1432e85c309061b0c1948f6f0ac2146c4cd8c0d1b2252fc4cf895f15a657ec431d57d184d146e07586690ad22234a054483880203ac334837323921d1459a8569106222acab6922102ce48cc5514401880203ac1b986691a8222a441c88ab10ae1e948e4865d0b86120c1ff94bf10c61264a05895f0a35218e1b980eb23921e9420084830c4219a46a088a7241e22ac42b88a90aba1c14298892902ce24949198a9d13a609c459c451b96622a7413895fb1671120e07586691a82229c90788ab0aba14bc299869702ce0dcc07586690e0a0d541239694880303ac1b986691a82229c90788a9107222ac42b87a50aba472458986c308024b9c297853316fa125c0b39427246657ec2c08b8506a61ab48ff440181d60dcc3d291c90b86197438284bd0aba19a46a088ab109222a441c88a7241e22b43a98b130d86218c42b840506e6472432e85c307fe257c5558483090225244a680eb0cd21b64a5f88c10b26145428d8b7d2bf62e14ada85e904121002460c37323922c4c36180eb0db2163c37b4863989216545be81bf297e218c30a83ff244e2e144af95fa90c714bc299869702ce06140c1923312722aaa25ec74506e60a342a685fd0cba03ac2e1886311d628ec25e92211426222ea5f895f1b22267a25ec0eb06e61d14540855d2392297420188a7241e14cc0b3923314260e0425e48638e8a0dcc146854d0bfa47240758863143a1e94511486381d61d141b9828d0a9a17f48e486c310c628bc52b83290aba3002431c6c301d61d141b9828d0a9a17f43d28a35065202bc1b9874511be1b2c32e80eb067652fc72b92cb246653541688179077600ca3d2c66913ba35022fec74114f628cc372833b14e20dcc53b85fd115622a442b88392816288499e8a0504e229d43d28a630a2a157c4608a73051a) (q (ReplayFast.packedGroup 6 0x4fe469a835307ea527c0d2862f08124b042ab84d7132e518c0f490d720920bb24cbc5570c9e049c65880fb21ae0bb44cb8e8721c611ec89d9085221a44947d282df13d1438e529872d14bd3a1e51187691505265e74389971481435e7fc8e65031644c228cc1410a3143560c6818f1c350e8e78a83a2a12f0b24b615095a12a425c71e81831fbd425e0c290969ea73d4c0c68e649e433c8480e4e039e76380a76cc0491f3d14ee76c853b030636da834c181031a37a273ad0691ce93c86712818d1e411f0e20787c3195d0c7ea5f8d91063d42fe82891250322396285dc1911c4942a649890d093e318f44f8506583123eea82fc5ab23713e1636e86df0db62e4a0f1d19903c60c0a58fcb1f08f62c9276dd01905ca0b8482f4ed5a97e00ca28cc3150a313886794818d1c5d37ee710818d1e3d03fe79090651f9e03fc8604ddd81123e122eed2911dca060c6e245d19df2064c6fd425384a617442ee8ddd1da93b6629d8ed89bc7378c0c68eda9e7755cc720818d1e7542760c781911b811dee1af836d16f1047e0419408823306040c18dc881fb063408c8e671bb638d42c68972803f3c048db813d20563dac02480fd247a1dec3c3811f003e34ca837c13305e641ba84cc8991219425e0c88deca12b40d46ff818b1f753b466eb818d1da1424e5118a8306c2291a4edc51b1b4e4a3482d860b039a1e6c3d088370ac6159424c8535106220d442b91df13b615245d4885115ed276e333883d0bd245544ed8304940f281c23d8a0c9f9b4d747ff44f389e65de2533cf1f03123f32176ca7d15120bb45335039a0b639940c89130a04b3ccc0c08fda9c2b26748124d3fa072385477e48798d8621e469f5039ab0606440c78dc49c2b52a46ff4e03a0723c040c98e028dff414437f8ff0827b385409e5089830e37ea837c15d0f8941b60ab852929963572380c4811e951bfe0c08f4a8d131bfc3448700a0d306346d55061aac206ea824c6490d825244b4750258da25c4c0195019a0c242ec1718f189f7f2aac23d8ab09f0f3e1c87b831b212932be65780329f0b02f4141828521513dce58991c728213db60ab95608c4f3bbc31390129ec71b1cb914e99809a012c0238e989e2b0ff491c4ec7a57e0ff47b24dbf807200f401b8dbe90c738540e2879b106e1f9c28d84811d8e27741558da115ee0e1c7df856510c6158a763cf231e2a3e1272dc92f1b4f369c72d413d827a3b1c0a08ef09ebb088c10f851a9e9b012c0248f5c8ee701843b98f6c9b4f03846d34e5b9b4e039406e8dfa8ee344347a68e5b0ee242126d9c039007600dc6d949e38afe033c7b9460b9ec64552240c58d09023d443058fa8800f46dc80f90491c063dac4f180069ec716348ae4d3588d60fbc7b14cb5996a35441378d34a01322d43ef4fff87de4772746ce8d2225262e350898a90c712644314fd19fa2440c7cb831521513f467e88f8906223dd27e8c3130636425a7dcc313063642627c0c313063640220b8c31302e12576352895c888718c42214f7f811a266a7b9ce1922c614a27b2c60d0c0a08f4aec4f638cf211bc7b0c46b08220f6a507c03d01c6283a750c0491d41395e72b8f809c1f03847074f5ba66a19ec9674cbf997e383a78ac06101fa1dd49fd878101c621bc87284eb21d138560a28e1482433d847638f631eb63d7418882e302413b367b280631df124be49790529cd308ac1178ffe997f039465f4007a382182c00381411de212fc81440078c1601240038f1527de03b47668e69097e3a4278acef9097e4142766c2ab120d3b2676490ea9b973b24791860b1b96182c0038f7e925f24bc1f0904c9d930f948714ea9845a41a2507c3e5141d241e4839265273d3a86026804b1ee53a3611690889cef012473b43eb87d607ec1e5432f865e142a73bc0471ced3a2601c950a8f1b45d43c64e879fa2435419e90dc9cdb02249f043b3876636fa09ec147028a04f47b043b387ca0eca012c4d71aba00940424da79b4e036c0718e209b4f37cc06f90189b3b267c5dc496992d23a240698df281b3369c73680df01b23672736cdfb01a63a326d3c0db01c603546d34e5780c642fc18990d69c2b052c09f8ec89c1f4d9c9ad8ea09b430514b5981c492d3036c06a8da0923324644b480ef13fd37661fe85289a8f0ff496b4d038c961afc8fe4cf7a30e1b149d243078daa0c1c8d3860c813b097404e829c92bf3ca44af8ecc997f035c74643eb80aa0fac0424c27820254024bfc97f0c661cf259cc6f123312c4e0a281c4953b45542c7915893c70384072905293bb3d347808ed31e2a3d1c0728d4693ab035c06e8d9c93a71d1c2bf8528933749fc932977092f7068c3bc495f9dc224c479f495b85020a14736493981e61252498c10113d104860a39423024124be780860b1ed524ae1289704924b157c2ad8a7a91a3383c68148c187e211a2449c70d0e161d1a43bc37d06fe2aba400c62b0c76111a3bec0df0e9e4994aaf46179bfa062c7dc45b58daa0bd435d45698096011c743451b8a3615a4113909c8ad3431428dc229045e424a25ed00f045240a2241c2e105ca41b2200d6e1149d0e7e10083fd25dd0cbe0d68504865704f4189801f2ace0cca18fd33f00650ab6365865d2a724afa129c5d1032221da127c3730d961974a5f824f04b6094ca9b85b50655093e156824f097a) (ReplayFast.packedGroup 6 0x12ae20884aa925f19aca2642e98d8e0ba239dc581299d189e36093a6803b037c00e454f8cce153a030c38b00c1182e9ef92a8898b06eca9e810b0065079602680471d7103b60f280cd8cf21d1a030c0ed0722018406644b381c2038c87340cda6720332076c06101da131425981e50e8e18d4319873b20dd12ce1c8870b0986131429084b320de17147b28d9689ef013476c44b389ea383a228c6350c7e11ca0f2c7470dde575207fc3cb08d103b61c8858100c203b44c585210a46128407e8da72ba2114402780cf0afe02140db89e30e8e088c27e813709ae1c2c392837306ee12ccac694cf03be47bc0f28a07055603fc86c90c10622423a228c58108d613ec0da41e59fe23d2c7b9905081db14840f289d5092a03b406641e58b02262c2508391019a033c065857f036e13f44f1874706e6135c38581e48747160423584fb037904f63728a18819b06cc27b81b880c712047128ea303b24072030c57f12fe278c3a3872506e60ddc8cd85232362262c99c87470e16148404d81ab034206bc0bf802d01ce1bc427c845111fa5dcc30683a31e2a088c24a80cf00c203347a18f210556276a030cda7027a0184031862688a34ce406782631eba11446d38889228624bc3058de092ff0e446fd815d23621b5417984a102ba387c4ee858312fd37ee8cd8dfa9cb718ecbb34e578b0211aa70fc4f509fa06ea6fdc4a1131616042bf81bb13c61d1c08584fd1bf61c2c1bb8e949bf71c449b04dd18e220d2c4eb86ba9a670c4c1888f7693df3a449e68dfe8f3b1acc35b906e8e030aac57e45d38cfa584c3c1451381aa03847514479a8b2174a182c6d12879056e47a88bf0a5a231a030cdb3038a1e743bb87a10f3e3a8491f815b0e020c1423c80611e1e3cf44888eca80c31ddc03085131ba1056e0ad8dfa8e031c046e0826b1e11056e0e287a10f3a48fc18284791c3e144c78e41219cd23ff4116901280c70484031900b1dea34cc0ad902280c704f47c08ecd00c63bb47758ef707c227ba313cf5f20263bbc80b8627065510d621a88f8904b20949d595df191538862968b9c8d3b47dc8f3869c9c1f0ddca6681b69bf7395c78f4df3985a30642b08c0c853718a4318829a924b53140da41cb83962a144928a6e839741ac49281ca9bdf44bc7fb818520b137a6519852d1489378e6f18de91dfa06147724de99bc6063c8324de39e6e40d40c08fde9b97052c09f8f8c9b7347249c240c9860203248dc4da189c6088416583029abb0414a5b82c902fd32fe79b8f2d05be3c2a5f2c1451e59278e390874693bb1d1c1bb91b1299a06ca4edcde108f63efc56d837d1579275607a93ee8d0b50fc34249979b224ec40934969805202c2487d30706a923861fe95310c09236e5f9835f16b522267a9905a883f448420f8e40890312044b448639bc6060c0c08db88ee71dcc77090691f6d1dce3b99069030637023b9d0891df1158e2b190188ee3468c322470180c21dcc7c445dd8e0240ea29dc53b1f5d158e76d8f1705be3c0a240c0e113a910de0c98de88857061c0c48e3c870b3ba40c98dee85db383c65f42e385c60caa10fcff9030639920ecc089133503f62ee88e0819b41447a5818d1cb1007e20492ba800f19e42c282ed1eda1d0c675811f000e057425f81050a5246c41009253293e5824321930302fd001e33c85850e7a1aa499a82ed1eda33ac3a1870d070a001c1fc85b1092a10dc2948889037610243228163019e278c066839a800f0bb47b6858519d64aa41c284bb1b7e19e43a1933527d6047c69a80cf0342278c10f8da7000e102495992af08d208045f2813b02c600c41ce83af0736146c0ff8371003e1dc407e8dcb05560c5a07ec1d90ac60aac2408aa30a36158c07e82ab1e923724487801c83b33c8c0c68e28800f0bb47b6858519d64aa499a8d35034219e43a189e31b4e047c067821f070a12ec9f587410e5614442ab852b02fa104c234820117ca04ec0b1839d07360de416a81d9000e36844ee8f2283b3146c0ec842b20811c06721818d1e7d12067a3818d1c9510ae28d84810856158c7e88e21235e1f543f3838705023dd41958f108ac71634733818d1ea912061558afb107a2bda0eccda71d920764215901683b336fc6fd848108f616340ec92e321c112060e6879b0f3e20dc3ae856303b110ae7808f6b065640aa1c2c2ed1eda161467592a90cf21cf435486ab0d3e1d0c99a93eb023e1d0438685111aba24349fc8529111206ec09d8163019e278c1cd821f070a125421584330c8a03361a68263005a03321c2c51b0b0a06ec06793350cf21cf448688990d561a7c6ae888924a61b5c0b3872b132e369c8a183ff08120e1419d870902fe0de44ed80fb05aa396ca8c88630e023f4451a4385a286369c750851b1be6396c0e2879b0fce0e147e8848111b6572c52b4df39e42416c7688fb9070a1fac3c289112a4a3c4a6dbd0d1217640724f4c9e921aa36dc0c88f1893d340546f981931ddd265e2c2867908d24cd484c873c85db1614176874311020a8408f9339139206e22d9d3390cf211bc94796bc85db161433c82ed036e1d0c3a0873d02ae53148b485290d3e527c83684090aad112620486610891079602783b7096610cc2d581e508a10bb62c286790a2205842d98dd922d20e641c8839726aa1d0499a869f0d5a1aac36b811f0b62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c2c146845901ee0224046845b08a635540d683951d1a0014385808d03ca0a346aa801501a634fc8e48d6b235246c48c9830281a70a346aa8e8d051e1c2c046906f038a1e846d780d3083618b2069d4072352404c1ee8e4d1d6e09ec4834015a252599400a4005a0aa3a4481f90291bfe034c0024155872a47248d484d123260c0ca66408d81ee10b2044c239271246f415d81dd262500167b58313000a4132031c30b22d61d3c3b78003273900567428e4501b63a1476081d91c8900360068f3d272e00540d681b105da27bc7df94c5050a378c05f876d24ca1e3c3cd80631f763bf419e808d2b8d018e5898f171e9d00563a3800d1e7a00540d78463019e467c7df80631b724252031c06300ef3eec7a9833d1485018e9cb84b3038a1e6c3c080630b1e3e8c7f8877d2291018e48a84e309ed00560d98747001a27bc1468f3d1d720bb49cb8fbf050a02fc3b7891108ca003479e818f032200542c790bf21923d2a00acf4f21923972006c74708b2116c00681ad233e0e6ca6281551bc6005403b928b029a018c6d582ab04e501de7059128802b1c2c079400d88b6114c00690551ed23a4480e8f532096035c1f183c70f0e005403b400d88b6116422987470e16022400680f321290226232845b08a611643a3828d073602241e68d3f020a47248b686cd20323dccb688dcb099e1aaca5d92ab20710226232874707363aec22d8513038a1e6c93283cd011205340318dab132a0a14aaf8e46879b119404a90c9079905560aa828d0476201c0ff40f381e610b275dc28d047652c40ff82892da113de27b914d1f4e452c843813f07c200ec115923e9d734e5c17689ef1f7e0a1405f876f24ca1e6c0e28911a0aa3da40a18911201e46f479141c59ff20712742c14b027e3e2a044ce5d1f4e3afc0448f189b47382c83c8da3219d39e614282811d3539de5028a170a5a280a4f7cebb1d7d279e72c910b1fe241447d180db02e110b69f493070859266e4c3840c801b3fe40064915a0aa24547d3831b216524567d389e71fe5003628981c50f3649943c0891513364e840068ff31fde4f747ac49159d0a3afc73c8eb90efb04049ee463f851e18fc8288dff13de41547488e7720520fa401b891521121df2864c105012a52cc0bf94bf218222443e183b706a2114c2214ebb9d76163c74850c1a97e36440195001a7e2400285dd4c323464c4a722cda91baa391406a830b2ee1426687990ed0b164072847ce631cba162c6ff5089845a12f454e91672009421612c90818cfa0a7a7fcc14d027e3e9a6d5c48100c607143cd92651ff202fc1368daa8c7f0a3c06c81c50f364994840858f1f463aec31f910aa1033974aaf8ebe9c8b38c472283131ba941be06d80d51b5541b635584ce8a8359142a0506b949e0d745145069949a0d945494f51a0b2063c7a85065a1920da459550638dc61b94518505b924e2a5a81dd76f165e0d9c5b44361a65e289c5498361149940b607993cea04701f4b564a9d953a416a711c30b0f35382e7058e2304de418a705c26d04d2382a086c66702194066a689017a2da1d1a80acd6b27be420419c50139c32501a789cf1303224152805d76f145507d60fa8302853b085c14e4ffd86ca0dac50d4ff99c7a4e7c7574fe9adc62f3a777ceef149d3efe89e91390b1e40fa7d7c6d9288a1be27d2ca152cea2b2a76ec7df10721b245e14db798ce2d2c60c8a7103e23b746db4f8197c22f545e4855317e13dde334917d0a6d3dce8cf817902ea45b436691c9035e0a24a5f8033133a494426989171ebf35ac8d84f55a2da472431786291b72538c49c4f539ed2412c27390549ac31c246b04f498cd258aa6e5c3cb075e05fca7580cb122d0a3e6e5828f1ed13cfe89490350b1644ba79ed129206a163c8924f1f9e7a3c7c2c5858d22993cf682a90590b124142791d01d04d2401278fd1530b1e455a78ed12f0132569c0e54f19827e266a78bc14d0b1e3fc47bf8eba9e273974a598ff29e235a2444a4f0fa7e22fd2785c53b024208bc4314f098c7a1adc4eb83589e072c3c92e8c089a5f3fa47a281871c91026699c80b527d20264237444d81da1134acf4cc59a5e060c6624ed19da23da2139ca4d04e628ea73ace751d213bde5e3852d16fd3bd670b8f13031a403a5f6cc8b17da14b45d34eefadc22a5a776c0ad18593ba664a8bf10a5a2eaa76dca851cfb28d42968a469ce339c414082851cf939c674182831f85256e4ad8f0d050639c276ccadb205a2f42766c65901c13b2e32c86bc81c30934b8240dd81c2407406e8dfe81c3038406d8e249b0f5bb464143df839e0f7c6c34ec38652244a754c2c317553a8e027805508d53a8657c928517553a569428a3a9d0f2f9c5779285174139a697f883a9ccf0b0c1608b169ccb2f9c1be8ba0838f071c9e5939e9c3f0f4c019463f86260c2a316cec3279a39921d0c64b07425182030c38f00c103b6316863f088d018607680609bf726f4aa240ed8e4e03b26d0c10129f5365e2048bee9a232abc2ae8aba93bf1afc978479d89ea277c27841338f3a04ca257c0df095d175e36d85d693a327448cb479d8d4a1e7267bd32d1b411e360a2878c940f194467b42e781420b9a4f8c13f1a2122c632788b089e713cc72d49e18c6627c24eec22f1d51168e11e85a291df16bc47749db809e27824bfc57d2aa5) (ReplayFast.packedGroup 6 0x3482400c0fd0e4e094a3ddc6ad28611e3e5ea8bc923a22f823c3c66926fd085610a942a8efb20ccb90476d8aaa14c43dd8c2c8ec7184438d46478aaa02da31fcc9d21fd18b689784bf09ed16c66f38fa11bf206046de45199de237d40c38fb08a274a3439384f79ca2389c700818f1b8d112699c8252883f41840dc43ef8d7211220b0ceb121fe3e5486980d7214d02362d8808c81af035c28c40c3850a0a2c84840b3a396030a046c161011a3764059408d89ee4cd49fc83ef011a19e469a8bef0342190cafa408d89ee4fe41f79335000e2fc469a8d97019e1d045d58c2915f2324c04687be8167074c27b8ea301664fe408f83ef07ea27240d080cb2e2e14fc1c88d90816713dc75181d327f2047c4e481a1019e032c8b480b307ea14443a392bf0a2502ce1c88f0f03964fe41fa8747239202cc6f98363083e449a2dcc54d2cfd1506109829889ef16c427b45379fb23cc40c38e3689ef0e440d181a90ab2058428883991bb24fe4aad8fff07ea13dc2c28e7b258214dc6c894bf06aa098429fc99f195d14de2e985128a5f3d1c0c98e4a8a273ba45f68edb1bc25b742598fea89ef0e440d1857d0e8e139e2a68540897b2774839822b218912ce637816917e9117601c931708b9118e1f893d51e5d114e0e783ad100111264da835888875ac491444198832431a20ec6a10d6e1ad43b144199c6e09ac83a43cd847607f21e3c515167d05c66dd85b91c0d039e1fb8f2e8177192c9ab4091809a011c74540058122001405d80e7051a05c4b3f8825239245b46f98629039602641e394bf0512080c65488d0878f072c8e4916d0c5237cc78783631e3905c600280e7017605c4b3f80eb23920a3c6f7828d01d647241478167225e0da418d828916b10c6eb1686691156229c4b6920f017d05c68e4967f02e237bc542828f94ca2a0452b855314e105c676d8171225d02fe6268c67017e3092073c0bb000a039c18d83c7079a05e48608419083a53140dd80b102f243040ba94bf051e22443e183b706a2115c221428f8396059c6f9828f2b4d10660e584191a7d107603c956119d5106626883b728310f366ca80e6878f26840db81cb298a378a18dc0e70176001418d92331bde2a1451a83170702450218dc0e70176001489781671b2a0a3a031c99d263e00ca00ac015078e018a073c0bb000a039c18d853f1e1e49cc0e583671bc6249406781c51fbe05a4637837f22350c6e00280e7017637bc76d41ad936e46e2073c00508ca06b4787927303960d9c18d88d10daa44a481a8d75029a0f340bf810527fe039a1e6c087012a026c757906f24fe499c0e6431b800a11940d68f0f039649cc1b3816705821b1c76642ed8a7a32520e2d06715f906b605d912f08ca02ec002842d02e341647a88191020a568c73140d58d8e038205dc0bb1ee6001405d828d0ab205c42a091c922da1b3406a8647038a2fd463781ad1509071636c81c52c5a229c90781e518ce31348e88c2483cb22a441c88ab0ed6250435c9690838b2a045f88c6b035b0d8c0b48fde81ab0a348e4916d0d9a191c0d68bf518de2a140b480d4835b06b405290951db506b638286d9035a19a4b1688ab1152229c3b588491072483c5f680d30b761b049d696910d02125c20e887b0a5e399c4e741ad97e231446358b59190e4df424c835d049a35843da827882e306bc002855901760a342bd96d102e25a949f994b30c5218bc76d81ad1a7e1ae481c90232e3650541818cc308d905c6b68828d0406059c8e4916d296603540b8962d114e483c0d68497094e372c26892cd07360a94069956d1b6d06b63669229099e04146e5417195022d647088c2882ab1b04334962d180222ac192884926320e6a06acc5517ea31bc5ae8c2d19161b7424c84031ac220bc29b40bf8932106205dc005017e02ec91993b101aa4ce40d881c5212a2a145068381146903560d994c51bc62a0c0318170817702ec99c9095150a291c0d880cf02aa071205dc08d1fbe44a481a8eaf029a035405d81cc817f06bc0b38005035a0f346ca94bf051e44a481a8f931d5e446c0f2814d01aa0c6c18981cd214a43f43cd823524ca02fc10c428f851e0f1c99e836f05d90a3e5418a8514ca29c451a8063267a0a3c506442d95062a14532898714e10f360469129206a3abc88d814d01aa07343cd92651bc202fe13d80be878f0dbc00a408d811a0c2e1b7836317e50bb66368c53192e2eb457d828f8702258a0ecd09303b2236a0f2d129206a053481a8f931d5e035471181cc83b3424c1b3836d164905c68949035029a40d475780d502e1071622d846322723f9c89e8f9b226e139c8d041719fbe3abc7bf903482ab0dfc50641138a5a2e6a069cbc9185a14b45c0408d82262a0a044c395060501de36e8c5480c70dac511401595060da45ad400d842e4c4a002c0050e8e00348478f3f1e3e47248b6862f04da4264a03901307da5a82006c0051e3e3d543a340058e8e00340028f3d072a3efc00a81af0362118c99c919f212a279c03b858f01c63e9c7f98171221d00560028747051a00540d991c922da245c1e594c509a10056002800d1f7e0e5479e8747051a059c0d689ef051e011c00a80d9089218fc85f916d122e3c4c2c783e91ed240a41898063097a48d454e40158efe0032002c00d0e8e0a3422d80f7011200140aa81b2800b)) (q (ReplayFast.packedGroup 6 0x3de41758ac315be2be457d8af70e1218b44ab42eb85d62fc46498bab01761af2175cf790d860bac5b896470a910bae1758c8f24be2eb2175c7090d86255c05d86bd11362e3c26f8ba8851f153c2a4407780ee10b454282eb1b160dcc8e4828e885b01dc21682eb219601dc5418a8514ca1b8c51186c70c460bac46d86590d06072cb878a808d0745a4311c0771506288c5428a6502ce0bac0be8a711e224642175cedb00ef0bac03b80eb05d6188c9d882eb00ee31543118167219631bc64b836f0cb23254a30889d112a21ec424922d0b9e1874341462380ee325c32c891518aa0bac5ae916518de126431189171929188e3118baf0dd60c9a48bcc970cb24b9444e87b706de21ec94d91830f16322a310c6c706da1c5c19388950c42565a48ac07705d603ac03b82eb18aa07b46378557192e0dbc7768c2d192a193438d889d112a21ec40787b7245a09dcacd972b23a209241c784750ab2585457e4911894a4c7a483ce630e4e38fa448c6712dcd218e366854d25e51e1e1e087868ff71d449c147878da2535203bc2eb0e8e1fec03b8c5106ea523c3c390cb27625cdc635407785d61d1c3fd90cb06ea523c03b91c906ea4ec40b387870c9e425c431962b15be3034b858403171e0e0465d917a90c7193c57482ab1736213e1c0869c8ff71fec175874716820da41b9824f297e4724a0c8c4d04065c2cb8647fb85d61fec427874690071024401484f96b20dcc12794bf239250649be8203283630a23fdc7fb0e8e0bac3348373049e52fc8e494190406213c2b0849924ee22ac453920f0ed6473459a936f1849213e5a58c191952319a3fdc2eb1b161d1a3d1c55914011e3e36396ee85d71d1c1758bf5120e3c3c5f88bd517c21264334962d114e483c3c785552d4a2c943618f6f16e11e2e0f481088cff05a476f861f2c550bae48380770e8e023433f8c55096631bc24c82eb16ba0ddc8e48c2d2ada20d48ef8baf06c65b6a175c70906be0b04361876d2cf230b42aa824d068e1f7c3e38cab19160f0408482eb09a11db638496aa8cff241c2968ee917363ed45c74647893259e220ec6a9083918b626f889a8ba70b041618b188a53192c35f86692e46512444e889b10ae20e440b84e10ded1466a6684d489e70d9ca304461a15e1394855445b819e4acc0bbd1690c0e56bc0bb8d6b07da17343fd43458d020a9423a9614811b0d140468007150111264318518868b0d143a0808c87eb06dc0dc94c508910bb65f88c6b02d20bb21a2c08d000e324c35f9735000e314436e831b8a2251ea176d29d18a2324c5f88c6b0d7e0d9c24c82ed0efa14c2176cea90932156499a8c8d2b2256e20e2c1b308b606da089c6bf28f64e0a03bc6d900ed028635f849919d9026e160892a811b14443a3808d150a026c1b9808d1db5026e5408a650cd222448e4828d14fa0a3cb6e85592cfd02363a3809b0142023405fc373233d0236050809b0e8e0a8404684bf10021c9c48740a1811a0a843a3809b017e02841ad8555097e12ec0be8167023e1c8ca5f8369022601c44a28d470ff1044e075824f11a20c6c5ac40bfa5520dcc14494b71a7d028615087470aaa4f3c25f84bb013605f40bc81752ab6275c08f808d0e461c9ca5f80a10a26222c29f82bb1f990286aad803312ee37cc29f83d51bee4fac79d409b8e8e0a84046809b06b6472405080bf016e425205fc74701360d6c05091c90542023425f82ec81431d1c04d835b23920a8408f808d279e02841469371207102863a3854d075e12fc25d82a101360d6c8e493cf02ce25dc366870b011a1c8c0508513035e20342798ee91bc20d8c33e8bf5017e567a050c3631e1d026e04d81c50e8e1c2c150808d0142044c8e486612d4a0fd41a2880087eb0a8499c80b10366055ca66852913160fe41fa955d2a99044e08980b7212a0d160ae870b0e4a0ddc09394cd29ca00b401395330366098c23040a185420282176c0b704a507163a3808d054202840e296a5036e06e4a6693391001071615080a1022624949c28e0f2129044e05b8800814312fc393864704a5026e48396d10e8e1b3438582a1023e0234288809b035e028408986612d4a1024a5b81fd2552262c084958d089611641d6959f0dae3ba44998bec82270a8408f8977022652dc0ae93f30402245a089c97705424f3c366870b1e8634fc1c78725111213cc1d793eb0cea567c9d185d31bc10286483809b0e8e1c9c3918ee9120e06bc3a3855512ee13cc15093cf097e12ec2ac83af02ce1b34385808d014219f4327959f017e31545fa8c6f185a3bb412684990eda210c2018d0d0cfe213a05fc5110cd258b4b6e88ab114e483c8c6878f017e24fc96083ff274611b2050c0a117ea2bf461681131bee33940c68cb6814358b4453920f231a1e3c1a28ae910ce2b7a04dd6d10e8e0a8408f808d0142026cb5294b703fa4aa408493711111026e0508747054202349e7809b0c5a4a341bb94b681370a849e789770e8e023417681c5296e04149f9817f01361e2a0e2cd3f071e585479082ab038902861d796d10e8e0a8404684bb097e15543938977279e18b41768f0f1be637dc3d180a102271934335825100e6044c63747a399ca35bc6b887a3196d241eb3e874691b74ec400a40a1838a48c406780a1098922462a6855514e25b9c52b487b854a47b4380480799ae) (q (ReplayFast.packedGroup 6 0x320a1d0c7e3106605a439c8647187d0e1e5cb8bc315722e8c070c37f02d2258a022c0770e860112039c6bf0ded011603b83a100e6301c5e08c6306ce30d4640816909320114b6d4073874201dc039899317be01dc0ea864b0ae230d45f5849901c22b3406795652d1606ec5e881672da2042c20180ad2ada267c4189505246103861b7807717be2dec37581d50ae20384244922f0aa22ff42db91870a222ffc44d40e197a2518444e87b72cbd01ce0ea864b0ae230d40708b991376312c0398ae7019e5594b4581bb182e042cb688403015a5c844cf88110d3101ce61a8c4b02d20d9c32582510cd60dec92384290d8a01cc34840e1986a0e1cab2968b02ce13cc16183670c961afc07044f3974a2e2c24c877d2cf10e1e2798c35070d13ce61a81d50ae22e9424c8c35174a05a455d836728c2011444d88952c1620e491686952ada2e2c244922f0aa22edcb7c85b6874301dc1d084f3186a1c1a279c4f30a5a2e523a5c10b02fd14c61bf853089e730d435f83672ade4c045d043a180ee13cc61a864b0ae2075436c83a116da25e45e986bf23b6498c44e8381101e2afcab2968b2bd22f14b68810b080602b44cf8699abe210921d0c36f0a520e8433a85488743075461a86690ae2518444a916f24ee2dbc4be922115825a2caf496d1021605fc4cf917124620a9423a83a089e70d9c61a866909e6367c3a5867d0cea1a62279c64b06ce5ce42798895245a27b48f18aad171a5bcc12688828e9730d435f86691b3e1b8c0ea83670ae25c8caf5956f113a21dc3db95e929f25594085817f16fe5aa48b8470797b6261c5f346f98db60e32373c857071b199cada838d0bd11a6632597390d2f1b8c2948aec8d2331649178c168a6b1a5c34886990eda14d235ec52d15711a0e36c95ec8173059c05c8129037918b616088788c470a94add457d8ff6229a298c37d156d14062968b8c89c314b45be44df8d1e19fa1c3c6bf06ce4e0c16186eb06ce225417689ed250a2bca186d1f7114e1d449a542ed912a48b444d870309325652047c8390d861924b0c8caa80ef01dc3a08077011a29941c38a4715061afc4bf8a7109321c1caeb8a7f146a2a04176933d141a55f4047830d0f790e1e3a08a811506575c53f8667146a0b0c38486bf09be1402187d5472b750236046874100ed0bae27284e11f3d0b1e68095a4817705a417586150a65023603b808d017625fc1638c51192631ac36e84990d7e575c646830f16b20dbcb9a889d112a215c9168bab26060dc499e93b103c22be40b3866f041a14c42f784e121450c3e2de870309322eac494964c858f02ec163830f191e0e1c5d6933d15f610b6138954711610e1e2de807712fe31b43838c5309322d6c4968bac861f0b1c03b80bb0d7e192c7c285850cf20bb49818371267a4ec4321862d23b6227444d884910721be44388681064a0a9423a839b034211ba176c64b0d7e1c0c00a8717113a226c42b883905da502c5ab8b410cce56d4185d5b1061e137a176c84910ae2ea4ada88b1040e23ec55842c7abae01da162c65f0f0d076698189b508e102ee03b80bb03b22fcc5d6830b18a61b74636816919260b1457d85852bae033c64785bd0cce09344fa884718561f848ca96fa858b324c92f95d7191d076605d807703b209ec18582ed0c961afc3118717113a226c42b8839058a2f545f08b710932575c2a495b52d7656c2162c64b0d7e1c5c44a89ed11361cacaeb842d02d20b146278b8f2c7e4cc2162c717112a27b491684990b9e56943128407080a211cb82895912aa0e1c16282c70e961fa2216cc4118d247945cd42eb8e2e225491681690a6614c4312869b2e09076635f80bb00ee07641b38bf115860bac8ed41d98d7e07645f88ac30c961c5c175c89d10ae161499a8b7104e215220ecc2ed0d7e192c38b889d112a212491689ed0d061af434d82c302d22ac4ad295d7175210b44a740bb83b201dc046857d0176314c649933508b60baa230d5470d010bae6478bf3175a0b0c57d925f06f608349f2835b19ee118205dc0770afa4acc31180bb17aa2fc45e48b710dd64cd435f92b10a92226c333894f1072137c18786f8817701dc2be92b301764cd422d83670d7e1c5c44a89ed1d420d9c35f8717112a27b444e884910ae226c8b4816705d60b0c5588ba9248e174eada842d850256ea175d60b06862ac4b1f8af683b30bac03b81d90ba610b46298bf316b631b49d4849924da1b0c0b4876d2cf230ac2c295e32bae102434f945d191e0ee43738c88885b0bac03b81d905da188c35f9723113610b45ea8b2516e22f8424c8f792686575c2a4442d83b20bac03b82ed0d7e5c8c44a922d1136188c43d8169085a2d0458c86dd0932173c1619592885b22544f6922d11363de41a3861f0c4a10b429985cf0ab24cd4627487b83b21afcb91889b107201dc5a58b9b065256c4aeb8c688ba721ec2e982ec90f72fcc5ad8afb175a402494245d38d7e192cb91889b112a20e491689ed0ba62c94a058b708ba7174c341c6bd02d21a0cb828adf0c4a173a35ecae9250a2e6a341c251250a5c140b48b9a85d701dc0ec857d08b615f499a82eb0c2218b45f88c9316b22be435e8baa8c5b19ac3338af68c471c0c3848bf2885b20e4361940b09be2e3a175c57d25660bac5928b5b166a2a8c3df8b1885d715f499a92b30d86) (ReplayFast.packedGroup 6 0x20e436446bd8d7a2b2a33fc57b256512d63fd962c81c3161c9f886d917a62f143fd920a8133026444884b516a2038455244b58dc60d7c16084b50cfe2bba448cbe7179a224456440998abe161c3348b29115a1d4c04c851518922fdc58f8d9f1665026659488a9107219a42af86e30a2a1b0c3648bf716d612d404c487b97d6301c3ab8bd0813740ec301916902ce21ec63286bf1692318c5ef8ae70c96026a43dd03b10f630245b48b0f058214543618edd2c1521ee43d8b2f167a2aa43df8b1c90f74cec363889b112a20e44f6887b0582582c28a86c9157521ee36385150d922dea43cd3770c05217e8ea801e8c3f561430f96e68ec71d8c416468ba9664e2c345464786de191a421c36906c62cb206ac2c101a91fee45588a7112e22b20bbc57b019e05da3f4cbcf2cc22b2a3dec2c126211a6649386988f6b32048238c228f1f0a14790478782d212643b6c76d117911e632484788efb5ad46b4474b95e631f41068ba48e7312647bb46c5816a5b0405b4697a03a3f3c0c18e248c433cb4814818d1c65180e03b8745018d17fe7158f25204117660db94cd1001031e03b8743001f01dc006800f0ae20754a9e83711b224c0c130825f0066190c31e863905924cf4b8e80c70de60762063d53d07aa180c2ff847308d21aac06385d907564fd41cd83372481174e0568c2285d316f43378cbc801f003403b82e9001d085e70c8fac801f085c2e9856b253215ac0ea8571001d0d265d18c7b064f1b0cb23400f801e2d1c5b28aa716a658a416cc64f055624bc455400f8db2003c5728ab915e22c2c24c85612c520afc3619358801f003c5df8c6118fe0e0491084990ac20c9a007c6d90c420da4155800f06920b6434ac329172d0b661b486710932158493b88ab0f6e1bf436182d92c490d2634a838f21fe0d2487b4695a17a430c1a4c38106910c9e6bd83268c432e8c194838106d20aac00790f7071e42f22e9c56b19064a640ea85710ba6085e10b84f28ba72da45e18329194e319436e8499161e1a64155800f0ba635941c78d4a8ba70924327866b057e1b0c494885f0f6a32f434a8c3e801f0e541c593df001e0fd496692a913d10c9e49488a88643247c19042e9801a0c9c27986211ab60ba42e98987168a1afc54f93b31685174e363933b2602227444d889510ae21248b78d5b205e47d42e98691955a2b8cb1f8ae08ba748845ca8b930c96174a174c077001a13cc310856b03aa15c41748aa1162e47145a742e986da0ba4577869715b90ba6363836d0db21a44174852900222e32348cc79173e0e04af544f3a3da23ec1c782b709e5188603b800d0ad618843488aa916c62c741da8b668d234cec44e88570d22318c5738b9904e2317a348d33b11361b1c38184990d222c24b9e8aba8d23126499d889b0d8e1c0c36295910d211b1615f896717811a464b38ca28c43320463e8b5515e6199c1b682ab1a0513ce8b992ca864f01dc2b8800d09e6075410b856b26560ba635f82e918c62b8c5ca86d90702598a174c6bf05d24c045778ba1070219c432c86c485d31b745b38bc119020ca415f865909320c9c310816705d20fd41c58d1c89e7192c03b800d042e13cc1b786bf0e2e226c41c8691155a502c54f46918c960dbc35f8717112a45bc44e87b70e7248845a4940f2cc21a4239cc64b06de1afc38b889d0f6e2c54a079661172248bc5be42178ae20754a9e8389019e23eca7c821702f213141ea8d9c89e701dc325800d0d7e13cc98091d9113620e44b38aa928162aea397c89d0e0f212445844f38d7e15ac325836f0e2e226c41c84f30dd72abca058aa089e7192c35f836f0e2e22548b7889b107213cc910940b16a913ce335864b0d7e0dbc38b889d0f6e2c5ca079661173a48bc279456b8ad62802362c6e325e11a661b48b688d2b1bf439781e90212327a345c0b5016e4ce401380792439191e1b48b468a6b19dc14f44f39842308c5998ad116fe192c371836d0f1d10a62b895e90e9653e21d0c24d2b0a1ec491689ed1105011620189f506c6011214ec0cf0cfa13144f085e684ef193c155824904ed09662968ba082174b74ad8400d80ee1d14006409995a2367c56740458d1614d2006c0770e86011404c807718120a74ab28bcf17ba15c40ea968b2bd2042c1d084132b5e003412c945c874326445f496d1093215844cf95f110850a76022809900ee302414e8aca870f47145bc429d8ce22f742b881d5186a2fa42b0849924ee3014453920f239a2f3c244922f0aa22fec2db85112db9026603b8743013109662d4959c82f7096414e400d8c0e0f5402a968b02f60964006403587b600d41d781b4813301dc022809881df496c78140c18d56135204cc0c10cfa55940678c350ae20754b4595e9013254f4b6883af021613144cf917124620adc246815101dd0d262b08b9681df0e3c2d48d3e81830d240608551245e122461a857103aa16dc288838702d20e840778bc32c6a3292077c37f01de2efca098bb487432c3c5728b0116161584b6e438799062bc463a8c7f06fe504a060c571069212242a886752af6254c06580c1075a15c42448551245e30d40ea85b70a2210a40b483a1070e1af21d0cc65193e329c36e8932870f03bc9d48bbf12662ed21a4cc3506921af4587434984a210a41c38c6517863c0c1d08348870f14b41c34429add6)))) (q (q (ReplayFast.packedGroup 6 0x343c69046c9a1f23e4486686c91d591db60c18e3a8907120c2718e710312256a241c76d050a0b7e2418f0505be3c9a3b6c76d05c20b7c735476d9d020624737473f9d563e3c06b909e8e5b0a1474b46919fb63ccc0c38e38864f3ccc34883268dd708f40fe46e79e6a063471d46c981ae428234ac695030a063c77046959f6e062477c4691831a38e2345c57f0069191e69f8f431cea0e3c3c74623a14a446c1458eae8c3f533425f85088c2b409c795818d1c61174e1f4875e89a752fcb68445ba9823a7a221cfe11e72061c71f43f5830e3cda1afc1590f890d26a39823d0cbe1dc21a1c32708ea3c7c39390370b1240ca193d0510e4e40c2175c3ed0b9907de330880281374bfc7c14099937e229a01ac0990e8202642c2803501362d1c58a86bf0dbe575c5a291db168622744a78857041a0e3454f409b806a026404d86790b0a575c9aa86d703ee2c6c5b28b610c9e1454003842d154e033c279838d06f2210c42a912d10da188cb1941f78136196439640d5a50a49349c1403581321614aeb93550dae00d406a8c61172e1a5462e86c32afa56c457286e7111903562c295d726aa00d432386d72676227444a885713da07dc175832701aa2f6c3de8c4681ab192c1c68c450a9205a406a43278c8e0d241a18169171a2b74622925f188d0baeaeb858526aa1aac323809b0b0e4efc0b3845b068507deaeb933b113620e444e8849006a13cc0fb940b172907dea0588b1155900d62c293550dae575c04d8587064e0da41af81f7019e0bac08f955b0542272469a897707f200d4b7d435f86be16149aa86ab2bae026c2c393bf02ce116c1b4867f07ea187c60243f586d2174c30a87e90f66221a175c0cf06f216149aa86ab0d3e575c04d858705d6155c204928f28ba10c401783af09aa52f41fa42eb899e134c897912911325334175432786be1614aeb84f314024d5436b809b0a2a1b0c193855b22be221c442888f241e20143a988bd246e164c0b38129037e06da1afc09b0d8e140499d43438d8e4cec44d889513da0d24160960b0d220d0a1a4c549157e2db41da8bda83ef0d7c0fb868b0d86110c193caf1069231fa0fbc54903ee3014565832716f107de28a81f68d171b1c99d84431136225441c89ed0dd63a1c9428b9f06db145441e435f86da0d841af8fa50ef60c9c2a4461f977e2c2c7618ca08c2b0b042e9888d110e21248c6960b160e35a456c45d38d86457a280c89b1072457a0fbc6c3267620f444d889116ed031e36186c8813701dc39f80c68133026404d887881c31c1433882492425026e301858701362d245a2967d11a22cfcb1688a70ff62cc4b888b2106c626fa04dc603013659f407097110db207dc280889717b619a4327962d11561dac424936f0eda2f5a070d67d0136180c2e986d90a02157444b80e117b514062808bd28ba7093c1b9868b297e080c2e986150c3e304c60789212c59187ea0d81f1096a315a30acc0b1952310a2e9c5870aba20946548c0a89bf35ac20f409b8c0603ac631836917be0b04126967d189605a41a387e10fc61dac407884916064dbc60b809b18b10f1e36c86bf114507de2c3855d0a024fc20e1c4e11789026e162810903ee22c485d8ae68133026c43c80990c0659f41b4835b0abe1b8c0e1849925fe145441d85930b22061423a8f492c56219c832893d0ce220bca5f8d91154a206c4cf9703222d070e1b483c68133174c301809b10f259f42af86e3078e126497f88850a2a0264b8881c31656137c37b41c38dc6157c24c92ff107614542c987b10cd25b747a48d9f25ce060c59386250c2a1e2c13c40998c06026c37188792cfa174c1e3855f09324bfc41d85150b2607040e1859110121ec42c3861f013209ec42f86691b3e2c7a42fcb2b127624dc59d824d07425b24975917e8c3f1b8c2af849925fe20ec28a85930382070c40487b1049e0dcca5f868b0406217c49d893716765b9c056861f2d9219c49758e0690bf5b745fb8b36878f157c1e38b510cd22ca4b6e8bf70c9e22ac5a68b3310921db62aa885e8ba7180c04d88790eda1b0c28a855f0dc6174c301967d04b220d636187b58a2a1b8ca4d8b288f0f38845f1425984b22f9a3b6c24f06e659f4a5f820323921b0c28a855f0dc61a2c3b685d389324bfc2e9476d8eda307c6548c728edb5b745fb8c1a8ec71d8c24c8d668ba7221437b417786de210a04dc6030b0e026c0bb887901d6174c4688b55165e0d8c4df8169049a221c45e883523be0d1c347915e8ba703ac1b486030dba1b0c2e9855b08861b0c28a855522be2234447876b0ea64dbc2c88bfd08ea007a2e9c603013647241c78c810d86457c446876b10924dbc4588c7715e60b14067908482ef026c301887902ee2d5459e875716cd05de07586c306d2145436e870b056a161c2e9817710f6110c6408c230f6a11ec5798d7d0cfa574cafe89771c71174e2e98443015a2f42221c499088505de0bb80eb0d860da436e8587054202dc43d897705821db412688db0f0e308a46dc47b19a11db63938e5882ef03ac0bb44438582110a0bbc6c306d2145436e887b058205dc3c385d2888705a43b641778d9a1c2cb0080b5016e54243628029004e025c03e807b0e4a1c9c4d995370885026e33f967d0af62804301858702ee026a44bc369049a0b040b487dd068d09fe360827e9123) (ReplayFast.packedGroup 6 0xfa4820811913e21852004c823067236cc3ae851d0092002430a821d1f3106368208b111ed5060625081ef23a504862ee811913e221bc79441199bb60634769409188c617e447e401d867236cc6d38587006a136c09a81ab01f20464090801d07ee039c82b901f098e060427f876f01221d7c221903d209e0a1425e401d824206ac19c8db31b4e161c01a84db086e007425084d503021a7c368876f065e48d482984bd203e3a4c1429040897b0104749401d886e06ac2c384db03ce15a42628067073a20a428e90451bfa00748274119835600d408c84c709fe5b5a21ec3e9088639b473043f783ce13141d296d68233161c19c8da7039a1e7c0d580351b66136c25084d50d3e1b441978119246a12f40c08297852e3b220c0c82303021d7214bc1cd0f3e208c14b83dd87ba45141f39150852f53240c0c51d008e110a08cd53d03ce26ba009c03f1b4e1e3c0a4953d006a0cec34587470b4a161c26d81b72e2e06e409b8135299a094c3b985b10a760e2c19c84491e1614dc2c783f7052e128408c90571306147441388210f4e1ddc009968b0441004e29d86f10a0a0f2c2e580131dd609ac6d840138026401a08cc1cd0f3e208c08c851d0302370c0c18ee282330fa408c8ff4830306340c08dea852f3c24207843d052d163e2c3833b1b4e06dca6687730b6214ec29b8035026e5c5c25084d50d3e1a9428294d306b2088413089bc8a6f36cc2978df100960c441c187eb0fce1eac6a78909200514be0e685370f361f9c1c142978e2214bc12d82970c890fde1fb8f2f0b3a4ba21c1c28106220e0a29bc5371b6a060c76b4537831a06046ef452fabf6088227bc6950f79120e411875d0a3a012c0238e9a886f10dc82783e7208510de1f483e520890f761f486e686731e348ba87e885c71bc42508504843b08744b98ecf031a375210ecefb20060b8c7b3418796ee14c45e04149807e1e3c01a8187026e052499c95a30371052601f8379030e533434587470b4a05dc01a813500a2161c12981ab2da2036410e839b1efa0ce44d3825309b612840a486f107a20cba19cc03f06f2061ca668253006a04d409b821d07360b9c3c79305086d090e25086d11d4d0876a6683390486380a0a4cdb30b1e17fc0a48437134e0adc1ee821d0a3a2014411875f0f3e08b411481cd1ff510de70c8fad1c0510662a894b283bb40cc3b68fdc830f1a2c3a385a50f1e00d4283805506f200fcb8381b709ee5b440bf869f0d4e1aac354810503764ce4b8380350a0e154426a95e9079610dc2ea8e02807f00fc34585ad0e8e0e44055d1c9271500fe34585ad0e8e1c7c1c881d3006a061cb6280430d1616b43a3803f049e061c0cf83910f1e00d48e480ab09760f2c28340ab806a1e3c0c3819f072200fca5f817502f2077434585ad0e8e0e6438f8723072e02aa1dfc4ab006507763788dfa81575b1401a91b3297e093c1018f650156014c6bf888b044102ae1228ea3199500fe0c396c50d1616b43a3871f0722074c01a803f008712848e493ef0156135201fc78f007e0e64b0a403f830e1a2c2d687470e3e1c8c1c883990f1e010c25d81dd02c25b44a6a8203239200fa0eec1872da21a2c2d687470e461c7c02184bb29aa080c288839107320e5cb68819f03421a2c3a3870b037e00d425091c90832077436495fb077d0776b688d7f04421bc47534043806a1e3c1cb8187033e141cb6881a12d8a1a2c2d687470e3e1c8c3858391073206fc25091c909aa024c75383cb0de217dc02185d102c200fc2d1852e82c30da43bd403f8ba20da401f89f306c60772021c6c902c20e8c798911900863e3a1d1cde10b120efa0eec55d165d061e0ee81a5006a1a2c2d68747072247240c389d50745061e1c8868b0b5a1d1c8e4803509420774a66871f0f1e13540c3824f06a60f2c16e41878b5a074c1c8868b0e8e47240ee94cd0e3e00d425084d501560e643c796150b5a074c1c8868b0e8e47240ee94cd0e3e00d425084d5015606943c78399072e061c83285d11a5e3c6c348836310f22c7c2c484831585061e0c38de10a6d1a467a081891fc917461b18369153507763c78881072200d40ee84bb0ba212ac18f45d183ba12ec34585ad0e8e1c8c38f878f006a0e448e489d5097e0e5c1cc81bd094206fc06785110ba259dc29b88e10a5d17462e89677077d174634883690ba10efe6f083bf1ab6467443b8bc708f639920eec0350f1e0e5c1cc83910d1616b43a3870b0e4606f4250871f0a0e142422b86ad06a60774a5e802d004e217a43ccfe30316390a1dfced91bc20efc23d8c0706f62c3242fc0350f1e128428485070d1616b43a386a90e161c8c067843690873ba42ae8e64886f098c22f41dd806a128428486ad06a61bc43548507078a06f4440868b09aa04541d2845f019e032c01981dd086e14dc1b1854924120da459744379bc2061c5918da306d2162421b47e9a04e051c0a58efa888736a42218e8e8dcf0f948a341db89c6076c8f5458f8dce40ca27bd6d1135a04dc0bf434389ee0d0c2c685891bfa064c77d4443831a39ca1a1c3430b1e448a0c3c691088616247ee8e3b030e3cd20a4c7e91de6052481948058096011c74b47e9829a051479a47bda04a40c23c7c58100691e2e305839a8ef72d7458c852d16491746348843794ce257c0c48436864f0c9c84e85d08ee3)) (q (ReplayFast.packedGroup 6 0xd4004874706e6004ca66810502fe1604b8340138d1600243a383732da21c8438580350006552c1c5800100260184a72879d00b1004e34580090e8e1c8401a80012645002600180350ade16bc00494cd0039002601a8001000616bc004954b071e3c841c5862102ca3d0c2b7953d0e8a0de419d8711069605e44eb80130a0e06ac44483fb007239d432380671ba21bc4306823705323bd4188804315722a64555824b03d63382033c0011cea000c1fd833b1e863c8401a856f2a7a12b40eb80431dea123c7974043845e0c44a1983830f5a1fb201cc3fb02f20d2c1a6817509261244797823d03ce00cc25683b91ba21bc43024013806a15bc27f93d2801300d400186a30b5e1a7c19783ed0002573c1e993248007000401a80430006378ca6697448007010c0008003296e00e469f40038012010c00180010d1600d401c8d3f299a46c43a3808109420a348e486cd22c6133c1e183cb075e142c35692ca8013000400480431a7e004c84a40438012000c000868b006a010c03389e3296e0574a728747024e1c2c08384f10bb1029e81f81831c8d019e02194cd0012000c000868b006a1d1c38587210e4a0dcc0339744812339740c1905480cf1284267841d236204141d796d1010201fc03581fd29fa0f0c12186f12309010e004800300021a2c01a80fd0086278c03094e50e8e0e2c38583730942016427a8ea680b33d0c310928d10864d245e04043800600043458035008325d43a340098006000434580390012378c3a3803fa3921b1201cc0030d161d1c0048038802746b41cd400980061a2c3a3803506e64ce43c780088007000401a856f0a3e16da000c68b006a1e3c01f80010b521d1c393871f0006010400980f723923d7c021401d803a06ea020c0351002533425f81b5003b115c2834013800216a434587470e4e00fc8e490150735000e21c8939014e539c6b58027024e46ca000c03f0f1e1a2c01a80010e4e1c7c3a28003008254f42ec8013097e0c9c289880d003a12848e485230a42269c6f080910b1a06acb3b83a2803b000401f80030f1e004c39385d92a7a00d4a5f8d9102f201640194013800200fc001878f00821764393868b00265b4400e94cd020a0b4a00ec3950e8a0c9c1a1877b2392034c7be8161015a05c2009c001007e000c3c780410bb254f43938035049e52fc6c88179006612b400991b1003a187a020c003000200fc3c785d900ce000c00087450e4e00fc3c7868b008246b419380f12772380a078c80d068658546f040918e1612842358e5b09f23a9a033c00300021c9c01f878f006a093ca5f8d912a7a0e6c2ec92cd02f212b4019801300b312ec25540138e4e339c1d2832f0de21814701400380021c9c01f878f006a000c009953d01e252fc6c8890f012a10fc1df4041807e0004393839a80734724a594003806a00fc000872700061e3c009cdb9001306ec0dc81372b45000e3c5839b27be243a000c03f0f1e1a2c0008747267210640dc400182920024000838f04720162000c00902920cec34587470b4a161c01f878f006a136c6d3801329860004a6691d3036e1bc48d884c9010201fc09d860d0a3632b40018f4d20ae1d3c3af87e7204e403481e83832035000e28d81cd0f361e843c087e7007201047648fd102623e247ba83831f2d00060a4800900261a2c3a385a5007e1e3c000800280270e2c0094059a97e07f2001c0350b0e369c26d83392986016428d800320ae23a40904003867207343cd8781000600e40f78fd10262046201cc1cd0f3e019c3ae4003807200dc001812d1b59019e02580491ef5016601a93c10301010602c815307d244247ce89f1226900060048149007e00041cd8013a97e0f32000c149001200fc34587470b0e169400981ab03b6369c3c7953d1e121c4419d838b06960ce40208e9900ce146c00088e920ae407c3ae87eb0319000628d8e990672369c0e6879b0f3e4994000875d087a242c8758ddd1d79000601c80370002366c9f08dc080cf00d417193c128e608f430685db2365010619c80f9006a04d46d384db03e613fc28d84c71b7e02442b4905700ce1d3c80f882924ca1474020418da08240441c1902a8083110c81e904f1cf20102048c4c71b7e03e40f9851b0672369c0e6879f006a136c14b84828027369c19d97170a7616c41e694c303fa1bac19c8449044614bc47490571be2012c2cf83828013052434587470f1e00d4004838f1b22004ca6691d3024e0076356807f00f24b2c15d4013829200241c78d91297e00fc3c7953d0d161d1c2d2803504a605e40198091007e00241c7825303561a2c3a396d7007e00241c78253006a05246c894bf0f1e54f40bc8e1e8013052401f878f2a7a3c2401a87110d161d1c2d28013001253348d691b123a6141c0dd85510992132c1cd808100fe1bc41a6860d0bc6198c22f40098292004c0bc8175007e1e3ca9e80350d161d1c2d28009071652fc019801d01230f4c283401d8292004c01f878f0d161d1c2d28009071606ac00e83510c72190c237401d8d161e3c01f87470b4a05240098009071600d40bc953d297e1ab44d740099b6605e40ba8da72a7a3c2401a87110b0e136c19c839b069a0d2c00e850703020e9401981e70122474c37895e91eba002482b81219b4e3c040c6902a80130ce40e6879b0f3e1e04004812103df) (q (ReplayFast.packedGroup 6 0xf400d806b00d201b4037863d0d6e07bc11c8351007d015ebb2860900aa014492b403f8a720bea01ec6330036013c31d80550b3211ca00dc01b07320394a8880930036022402d86a90d6e56ac01f83952ea60b8c18183a3028e5734baf821b07be0e84ad5831f00ae073c01e875d0f3e48fc0e6858b049500fe00d80d92b560394a88809301121adc08d82e3060600fc18f975f074235e466481910455046e1ca801b8036073c1d6862b0b92036408d9511028a050c3fc80830aaa17320a2c0d90112046c07280ab00b6170c2e481430406048c14b85c90b8e00cc31e92928287039435b863d0236036400d805b0112544405583510e820ad41cb854d0d520e8c6bc8303028e0ee208dc0d90e4e046cba995111ac633241368d788237024ca888089003634c4072814c812712fc044c0890732022404986b70b8617241cb91b904065444ba540d980b6006c06c40938722022602d80930112050c08d95ab04dd050e319863b11c62304bac40898126170c2e493890236544435b8309039e0eb43bf97530486337c1ca8cdd1176022208dc38f01275444072811b01260ce208dc0e507360394a88809301ca544435b834d0612015c30582431af233bc68a93912da5039600d805b0e4e03663548633023502266bc8d311ada34f46778d1500ae0514116845c80b703941cc81e72a2203941a180890286079ca8880e50b8617241a584bf27120b8c35b81cf075a547c181975f07420364a66805b039e00f491f8d3086970e5407240898002079c07286b70111050e0f3951101ca050c1a1d5ab2ea609be6bc8d3d04de33220a1c0e503ce5444ad581cf075a547c0a186b706120e5466e88bb1a62015c0a28cef1a7a0e146b641438d6e170c2e4800127120c22072c0e50286156400d86330c7a17141a181bf069611d425f81a703521d04a7b829f056a1b6403b8d5b271e1cc21a5c0e50036544439383430156170c2e4839708a60d2c000820312d60e0a1a5c14301ca1c9c1a180ab034606a409189a2868703940a1834b2ea61c9c1a1839a8697006c0a180e52a221c9c25f8d31029b0534a9494db2a2a35e20a6c1cf1ac636346c99507237e053446e8a0e85a715241b28a8e8287050c0f3c72701c9050e2e185c50c0a5d2c049c6b70b861724049820281cb079c00dc5a90b4a006a06cc04b1a91024e16991b8803716b400d80d901ca16640498143299a1adc1a58089ab5602221a5c239299a1adc2e185c906860b8c18195812e360e841154343a9be0ce61a59511130a32d2115c1cf1b1a12bc66440e58b32024c14b85990672161ca888d931a2a36646138d0681b316642a883c2808f161c006401b8b0e170c2e280e501260d0c6ac94cd05fa006cba380d904561814a6284db008e5d7c940404785c60ce40e7803d1b263354023875e84575d1c06c82fd1ab20b8c19c8587039e00f411595112e9e07343cf91e90eb9006e31e801a8687024c2cc81b7052f5d1c72d414393b6396a072c09329b60e3c2cc928306860e2c2cc83c308361ad43548509028608ac07283390b0e073c01e86330d6e1abc2e285c70d424ae4ac583a9010653cc14b874f102a34543c08d2719fa36249cc8da087874e1472d43bf86ca17b21d1c3a31aed0ee6468835d27e10e8e663826f1a750e866b682291a910e161168e88870728745138a2308f636321a1c5c30b920bf41014145828a052c671421b8686086c692434daeae345a1a5ccb91a7209ac6a842d3839e0eb431585c904761fe2072c0571a4e039468d422b85a65d341158d36828733fc0a142e385c634646954343809a011c6674339839e0f941f38d88863f345c690826f1965006e949801a8497092c69540efa4b203bc93742e3829e053468f42d3ae9a35320a1cd2b028633c214bc04b009233ca125ccc1032235ca121c80719ae34240c48cda8473343c3b88cb30316342210ec5870ade0032102c363074107f633e89fc83e701bc034849483df00041bb81e78b0a1d1a0eec5f50c09075e36a87ba838b060c70b41b5914246ba0c6c3e52a75060635981112c4d05ce5568515156105c67f48c3e82cb077430b8191030a37aa060c69f018105868d191f304090576343831e806b00d422d40598dbe0162090c1211f0e3e3c18a909e82a70f0436884d482930aac56641478942187a09dced502fd04b61c2818903163722090cf8706260c447b841199f7234cc7c6410787160e5c69f40ff81fe052c5f240ffa052051c77e40f98d7a2c3a078d0fd1faa062c71940678942142a02cc6db177900d6140872c805b43dc39f90c6801315dc9594003a4b203bc78192211595000600080352336000c000868b0a9a1d1a001c03502e60006004800302b2049c011802d006a1284b6294cd00021a2c1cb8399072207542c09677037a1d1c067828d0442080c302824519961484021c3cf0a0d0106440831f06aa0f4c3bc40098f1e010400080030d1600241c88747051a00d42508521239245b436685cd0c5218bc07f84d6808300d400080090d16010201cc4452aba4ce4abd40139c7a0fd47ef400983aa000e0018009002653340e2401380020024009933901f9004e0048cd300690026001868b0012004c8d88039033235aa01cc013006a000ca5b94cd0ade0072009c0030012000469f868b002640b421d90168027122481640098d16) (ReplayFast.packedGroup 6 0x112001cd87075a2de460286df0c9a000c4048948800745bc8fb80030852009c0bc425582e20eb46048ca7178619340b4975b12920934b5c88088407161c00783ad056a136c2c382550216095c296820316fd095e97c825684ab19642c386bf23b222744078255058e14b44a48b86858f25245e6425584aa1afc16391d8856b161c26d82b51902308c4e6804b25f231f215ac36f0cb21c6c44e880f056a05a432c836f0e36227440782b5112a27b417396db17150b9e1b786590e360b1e4a6889c856b25245e8422b8002023c264822b06e2089c0ba94bf0a8a0cd40638259877607fa11cc0ad158d00f62c3803c84570dc484b8252844f0dc44a2420392a22e34025831c82bb0c6c52a40c7a97e0572054c53310ce100c60a408f8e86023c2a380a914ee29745498a950cae1afc4c391d914d622542b784a125f245bc1398a3b244213cc50940a9811e151c2c38001001e1fd40548c7f1876329c5df84030a5a3014481933d2606328458582470702196cafb40a98ade151c054810b018e30f40a3cb870a5a2f32085c2591901031e35f8179256222544f6922d018e0d9c0b482c7110614c41288b0c818f301c11c8ac8811f1d0c00d808f0a8e031c54b866904de15bc2508a3d08021c441018a29028e1b0c194941d15121b4494a86bb299a1bc42838a8f078a042a101c903267a2a3c2168a14818f023c2a385870002003c3fa84a1015205c46c38587001e15bc0638179ad160b9c91840c781f2031c97c96e91949031e201864d0b7a031c0b494292c6a2f0a063c387181102a625082270001023e3a180a90c96151c2c3808f14aa235c53d86bf0cd2476c44e8895109245bcb1694d70ab2031c26d84a1009628cc7278a7512461bc44818a0b0a0a52540a3838929a605e44de40c794f61afc8ed889522de535c5318e4f0d7e476c44a916f2c5a226c41c87cf113a21243258203144228cc36c86bf12460ca415f80c714161394190420380361fd40ec930306e204ec3558643244e0eac1ea8a74811f02a42c3808f09b615bc25086bf23b6226c44a916f056a056c101804b25f208aa15ac4a104871afc8ed889522de136c97c84f3062e090c5309221145d090e35f91db113a203c4fc804b1522248c51c420384062982115c2431521023e054831b0ae208ac047899b011e0ad420186bf23b622549168a6f2016173c0b3968b142e1efc51f408f8d7e476c44e8403112a48b43b5889b0e06023c4c38a31143e1afc8ed830d916a226a047ca6f1456126436e85cf011e059c54581b707de1b4428c422b8fea0c6c2a3822b06190c6e530898714a50c3635f830d092e33b40b3968b056a266c51f8a1706ca1efa186c6bf23b6100c36a8895245a1354a62899b14de173c0b381b6856b290c4c38a508457006c35f91db113620e444e88490c964cf40ec93b126060dc409d9227062e1aac0b382470c860eac1ea8a5b0cd60ce2054c743015200043fa85470b0e003c2b784a10d7e476c44a916f1136000425592f90276095c15a8c7d063a08aca6b42b580b21afc8ed889d10ae253c1c6874b10ee0c3212bc6bf23b622548b7889b16de2fac115926281531d0c00087f50a8e161c007856f094202a41a182558d7e476c44a916f113a215c44d864b25f20c6c02c94d704562e145b5838d06ce5ce45554227a60604ec321964e81531afc8ed889d101e000436a9295022e128426d87f50b0e0d0c4fc804b0d7e476c44e880f13f2227c3cb889513da45bc916889b107215bc26d858725f2016415a854906ce05a4b3c82c71106066c0cb849f093a095412b80a908ce07343cd88370e921594115896080971afc8ed889b10722274424864b107a253c2a795bb2b62012c113847f05c50ad635f91db113a215c0c882b502ce05a4b45966b16f504ee9d8837102f204ea1a1d3b126060dc40bc84d30c8600cc1e98cae8673100c325870323b633b499b889c863f4be451c410b8216092a185c6bf23b6226c41c87030cce0c2c4a7424b8db6092a18ed2f9173d051e35286ad028e4a5218dc6bf23b6226c41c889d1092136c32589a9134a4be461c8667107a253cadd95b111661a02171c14f0ba50ad620185331066227c9a5420b841617aa14bca330ac228c2143ca4514825b9c521426f94f2297cb738a6c8497199c2f44243a9ae08ac51c423996ee248c5e6422ba7c658fc2a440b3816e558c03d80b28437104cae04203a202535a0f3d2d31f5a0e6a059d385016a02dc14c8029016500e62448038839f158439c4143857e050a072c36301c9016e040805a80b31b6402c417b8cee05ea0c8d1f917b2482a0b1c7450bf905360b189d28127024cb124145898a06e20a1c3810639046ea5f828681cb204458140d992ca33e2049c61b1a5902263658ec680b7020c1cf40578cb21cca00dc01b1a8900fe2c08508807b15b4007401b8d521ad431e86b70b86172400d806f00da00f401f85a7097e4fe41d381a303fe160c1ac843503de0c24000403f807e1c9c00d806d0b92170c0ff803d0d6e015c1cb8303000100fe01e801b0c1201b40e783ad0d6e18ac2e4805b072e0e4400087f9060500f600d806b00de00f40448485003600f40448069004202c401f80568113182402a80510d521ad41d3955b19f626c4a968d3080b7006c2e185c511e6239447380570d7e4c2c36d831a807f))))) (q (q (q (ReplayFast.packedGroup 6 0xba6999889d05d22b8c23d854e85d30ba4623842d17190e9e28a834a8487000418b8989112a48b41218989113620e444e885708750d367238e250502385a121ca3314624ad4517415d8b0a19e4aeb92230e8613cc03b815d18fe2a4c5858bbf18c232841a680010ab60834337930325be078464d90b5216e4fac957855682bb19e4911874300ee575c279815d00020e9c121415d862e057451e43a78cf216144a984092446001c3a1850d0d5a01dcaeb84f30dae1aac34f930306e218c4130825f03c24c1c6c880630862135422394c5024a11d424395310c0a10fc02a8457010a06ec19a839928c607a42218ae5074e2c02221c64f0cd61d9434088af08832474436443f88e6013c6574431913210c46cb40638812112c44c8473009e018a121c24315b22e242168c368487193c9d8816708f6090c20187570f962b92121cba318f60f9c5784075848601d221ed21726e6408c797443b8fb6502c51244378aee16e2213c741150a109c73e44298e76485c9b982cb25d1109e03b842906161d042138a81150a28d491088ab10ae09c4a5f95fb14fd10a603b8741150a109c46f85df1cf9109e1b987411db510760568c188833100c0e744018d3e41b21f4c3e9029e1d6a1fbc00106150fd60008a9487df0b5400043ed87f63cba1f3c66b08c209c21c4c16916be3414349869b106646ec312861d0fc90d3628a8c9282ef05dc1a6423384660e22187c30f04e10e4e1b5839287cb12a420b920287bf0f4c60a874507850f4e38983c30b0e1d0c0078a52879b000c2db43c3835e526452981c3182a00040d790cb178a0d9c32c824d079a5c141618b7c835f294c0e18c1518160f4c0d78bc507860f6e1b39189049a5c841a388332e010f0e52981c3182a06bc5e2836718160f4c60685590aba305c99a8c1318222df49c18667107a0b0c2c49368835f070c2ab8c0b14a600046068c1527620dc4164933d09a62b3c1b781af225e157460b933516fa0f0c60941af835e5c7431143d394a600040b3816927622f121e6c1c30d7e30520e1c741182e1b6460981c3241622ac4248a5300020f345e2933d11622b3a1e6c74109c2305a0e1ca53181a157460580012196070a1e1c42d1821026e2ae809a877314b450c43a98b76216a1d3c51520910c2e73b857f0e82575c18543a38d7212e48dc43a187420e8c0c58fcb1eae3a0c06b8fc2805b014c016812111fd00b601a839700590e8e70e8dcf1b4a035c70943a19c5a062c7e9439f8316392a1c4c4e31aad0e1e37192770ac212644524383a0c64584537435986b2161c3a18745140a003c2a8838286bf0d94b3743598ae212241ac85b306bd0e1636d852886bf0cec1af43598ae20cec2a88489081211149fe83bd076e11a41ac835f86be15442c3800d0707147c0ea95ce86bf1364a468a170e3a280a1acd5d70afe0f6a1a6cffd20d50d2e35f947c86930d0c50b90fb14a10d0e0548a2d06fe280a19cc71302ee3ff219bd4c523710c86afd8b0882b7056c52040038e8a000a185ca1514262824508830b14050606424811c800716a4001401b803606020b0c01b02c1075e00d81d6863f006c1a4431d80360d7a18dc01b0f89076600d81d885cf006c2da40f3803603ca163c01b089904ce00d8132856b006cae942978036567a04ec01b01390a1e00d962684df006c60142678036179a12bc01b0f99095600d84708487006caa6423b8036117a115c01b09fd080e00d937483d7006ca1741c9803611020bac01b238505b600d864482d7006c35d411d8c9651ba07dc3ad0981028619a83370919023e1618a3e8117464451540038aa2000a00cc87716de488456040038e86000c04784b7003202842cc808b080209cc26d858725f203ec08e815b8a5a28ba08ec4db0b0e056c296804b063d03ee4638a4100961522050c019011e13242a38003014203ec0ba852d052d02865378a9714c229ec52880a10d7e059c0b5816d2562227454b865711ee23d42c38a952d16285c3358251197a16fc2e0874d0e921e7c3ba81c91a52336428b811c82eb05e4101817481f72934334828681530df47294019811e12dc2a380030152166400c80fb147a2a4ca7c92f9062e05762168a8e81f706dc09b823a8117161c54b8a61152a23d426d804b25f22a4200cc019011609bc3348a928117006410194f902ba1afc18b8923052d006694c83ad152e298453d80a10cae100c35f91d929f2227418b880f084e022c3db876b11ee23d419d83ad152a4ec49d6866b1456416c0dc97171516032c37e83bb04ce07ac01985bf01f60062101d06302f2080c453920a8153023c0018599015105d6334826e82e31a34aa440a982ea12dc264854702e202a411d8a93147a28a4361832925f208ac547957d062d08ee2c3823b09b6090c52a88d714ee012c97c8a7484871afc1218a5d1476248c1158a128487161c121423b952a2a5c1218a7a815305d40b380a102f219a413780a90d7e476c44a916f29ae08ac18b8381052d08ae12d91ed246213cc1c7862f023502a683180a9247505e653b8a93130e29aa050ca6f152e29840508a7a815305e49078203015229e2101c751266605720b8c37102e105e65378a9714c249d453d417182ea15144a280c709a608ec12c40038e8616640478547096e08ac10185471b0e05c412a80030a5a2efc334804582d2) (ReplayFast.packedGroup 6 0x23e44758669239e2312121c8f90ab254f40ea88df0aba23645008434846b086c47c88eb0cd2192c035806900da01bc46286e5046a4ec444088b90ab21b1cb994235886a086e475867311ce199c3898053009e086c45b867b05320a8c152825b240a340a10dc67311ce0ed446241c78cb25ce418541bba7fe4c8c26885050da20f2a0b9c6d92936535a0abc17326e60ff490b82370de219d4ade84a12cee055c0429489094259dc0ab93730de219d4ade83fd242e08dc042848b13ca4dc4a1a84510da2104420a816b03d602e401982cf0e7505ce9b983fd242e08dc37886752b7a149424689c282bb33dc0904153a1d643c42c490f4829b561443a94a4823f1d0400340d5800228ea062d69d0e3102e636a85ab02d5001e3a1857f00ee1614aeb857f00c6001c05c821b01aa03140a6800106c2047a0a6c0011499047e513830b0652244c54640c5818a03562bf80b9000e578c36b8063023e0d6c0a680d5172a145432c834a81ab161435f87030afe575c10d95e30dae1aac06a8549159216f4337865904921c64106889d10ae21842f783ff078a2fba06ac6bf058603541268ae30616196438c9705112a0bb40b389ed28be3a1a0a6c58507220d6c2bf95d70172086c00395e30dae018c5858c051f922efc65082510cde0834942849b0fc204a43e095e70375047e2c2857f2bae02e410d800700c633dc08f8b0b180a3f245df8ca1041a427c1b19068823f575c2c2857f0172086c67b80072bc61aac031811f029a15245ed8ac9041a054c853836f20d1053635f815d038e0534571415d85862c141bd83be829b0b0c12686bf0e06071c1af86590e325c1444d81672686517c24c8aee823f1afc5bb8b9506ca140438c40c58002001c51d40b9818a161400395e30d561ab4aeb857f0e86018c08f815d19ee02e40a681730a922f6c5bb8ac9041a14540a990b482e709341b28172838f0d941bd9328829b0fe4bb1814d237102e62c295e30dae575c2bf80630171057606284750b0a001caf186d70d56575c2bf806306b6057405ccb0b180a2efc6308ca1041a19bc05c969e82bb057412681738d7e1c6444d8895107227b40e381731d0e4efc0b3884722be2e520e3ce95061505ce4f6922d02d253c44238b9482bb1afc5ed85150e32227c3a9859102a712c42ad8be6823f0314003806300020c2c51d8a27149a3b2c54940c58cf2161400395e30d561a7caeb857f0e861c3406780c5073257a40dc841f1eda0572062c0cf1e0e57cc03f8235023e466420f839128c603cc0008a6b0a2a368a003d5e30b0a575c33c857f0e86018c386815304f6033c0b9821b000e3c1cb1980c52be6020c03f82352332125420f841b0722518c0798339000239040e38eb2800f16142bf95d70436033c00395e30d561a7c3a183992bd2107c0aed4c51ad60574b7d421b819e48c4b0a8f610732020420f41738b0a15fc33c95d72bc61a7c0a9864f02e6001c36b87430e12086c10bc38d10aa21b406782172b76091cb6c421b8e12033c5dd8c5d05861454121821b05d231ec30392b32da90ba628a84990eae189c61b8c99090e0f04148c65f2a61086e10d914f0ab631ea121c47508f65cbc61b42178b7a199c1c6885310aa217443683ff2de905ce0a985852bc61b5caeb80630a92199c327838d10aa21b41a295ba82a715fcaeb80630c9e054c15581730a920c3c148417382a615fc10b817304862e5a10bc15302e61614aeb95e30dae15fc0038153042e19ac32786ab0a2a090c5dd8ba305d24efc3f0888d147a059c37b83630d1e582a121c1530afe001caeb858506f6078412192b3151e179461b42178556156c28a90ef042e456a0b9c2ab0cd60d9468141538afe001c2c295e30dae1aacaeb874300c6054c32786bf02e615245708ab5058609341b297050e32059c44a945f245a2bb4a78830a82e71afc41e851502e62afc16185a12c760efa0a9cacb15722b9458387090586093428a8667062e0d7c1b68aa706160e9c57880450ab62b64895810905fa054a1d3d3bf2566059c56c877d068d0db616a83f6862f2c1c33386051602456c31384e90bad0ba642b88492b5235a434083c5171211d46cb42918a922db41b68b788487317463d85150ab644fa05cc2c306f609444298859231a1d543e98851052202e419141e185860dec128866b2c6a09c4106816727ca216409487552bce06f20aec89909a9018e28686ad12fe0574aeb84f30d7e0784325806302ce0d4c9d8835b00021c5c397831680c719e4911897f02ba090c0f080070d7e16144a984090a1a1d0c03b95d709e61b5c355869f044e0004981837123b618c4130825f260e364444f80630f2e10c4223843f09aa115c08b94c5037606fc1b78196844f192c35f831723b6227442b83a7146209c453441e18cf2488c28686ad0b0a1d0c03b95d709e625fc113816703c1089eb8b8353276208841c58001144e0c5c53b8a3b151a29ac194855b2135078635f867924461d0c03b897f03c229dc535960d1179078633c92230a1a1d0c03b95d709e61b5c4bf800103c22b8c5ca8c5b06de5a349c141e1a606078435f934f0a2a0dc435f889b112a20e491686fb117a0c945d0822706de531409042438cf2488c286874300ee25fc0ae95d709e61b5c32c824326064ec41238167074e19641e982e9188a316c570840312e1)) (q (ReplayFast.packedGroup 6 0x1484291937100c60864300407fa46659cc1aa403386e605cc01080330e161b3425086f102d60b3c03f92332bf501fe168834f023501c6041807f087900ce38586cd09421bc40b582d1059e240c1b991c90c5218c4391907d006601fc18d895d07960854a5d40338de2183c9a285fb043226f48b89232804300cc038837322da18c407586d902e647243a28741000202fc1a884270396058c0b382bd00421cc49058619150e29ac13f8a5c8043229c907802080e30dcca5f8d91018e01c491983530d5a0942038c3731b221c8c08d8741006600041c18745025e096c0b3817306e647243a280eb00ee00040b18093004100ce14493b102e60dcca5f8071020a4c0c3218261006501c616483732372594c0384033806613241ea835e812715744178833103622b46828731241619c457f8ab715c61b0428a849901260c6491b417386e64724075824f267a05cc0c7855d082a076435586d70382059c0108831105e20cc407881b115a1cc4905867126062b5c571830b1b22190c11c84ed288204ea0e0c3732682093a0c7c4150e8a01da0b9c373051a093c20881e9267a47243a280eb02e62ba463583e5084e1074124864f04ea1ec48b79221173505ce1b9828d049e10440f491c9212e4cf42e580eb0e82103c57789c51382307c53b86710492196c36c80ad082e22ac45687b70ea609d413c82a505520a9c0b983f7188e1454121859308ee06fc0e0818f1b220e6c3ac813b05f21fdc1ce83bb07650fde1b991c9081e307c53b80ad049e4cf457794bf212e197436680eb0e82240c6c78ba113d60e041068e1282e70fdc0b9441781d6103c36c824f267a2bbc33887410e6210540b94411abb61324038440f86e64724127933d01d61b64207962d082222ac3838ad0881f093c99e85cb01d6157c20782ab0c9e03ac34e8381171a1056127837307ef36441fb4411ac5a22ac4249470881f0dcc56e8aeb1b22093c1fbc13b077612aa1f2c2ab15d10f6e5a7936f18e1002618583db07ee002455f840f158614542088acb06ee2b241f28acd17ee472455e43e588220f921edc40f1586002455f855f07b510462078ac30d7e002455f85012719103e2c38009001a0c2a1edc11f159900260258acd00120f92025c04b00121d14565404b9592012c561800915960f6c4558ccd2cfa2b021edc00915961b342508ac309b61dac42b8849102e51c4aa18abd275a15548e48ac500c24b12025c00915961c2c2a486f109421b34214816a8013012c5618ac90c961afc38980091582476444a916f199a001c566400987b6002455e43db80962b0c564847b0a9e0f6a025c5871592136c4808359157a012c8bc854887f3055c46643e58e822b2a1edc5750a91094633a960e841319ac12883a882e7161c29e8c810ab6318a097c001039502be370837f2bda22ac42488570c9604bc35f852d049656d4add8173015e082415783d387c633d21e6c55f22be4e4c90343c38ada055a1dfca5f0e8229820abc3d902ad0ed62cc85a90b5a16941c641e58daa079205cc2c30681004600880b8874f00442ef43a18022159a1c6c01107990dee00883e48143004405040038022000a063c011018d06b600881ac8277004409d415f8022057a1bac0111995076600881d886db004429f4005802200121b0c01120bd0d7e0088cae8673004470a431780221f0a17dc0111b390bbe008848c84df004413742bb8022143a14ac011082d086e00893c883e700444e841b380221b3a058c01113690216008924080df00444d9406d802226ba034c0110959018e00889a680ab00444cf40538022103a028c011133900ce0088032809f0044042402d8022132409182ee80471c3437782028043161c45e853308060f0a008c04f00aa018c235801100020084164858500de018c02a804f0e8e0dd40f98350804300841c881b2804301b4034821b0576004401080b10b0a014c011804f00a215ec0bf81b3072e00b41d08363052a264a10dc063043507ce31c864308d901be008806b800200f410e85990511018e035806900da01bc031831706be07cc1b085812c46220419c82fa86c30c5c2c0953c86bf1d14031431780c60044000835f03e60c5cb5241b380d601a4027805100da01bc0d9953d0af60bea18bc31700c50d7e0008587001a16a41444345a3c21c6a031c063002200f40ea953c807b15cc01e4063802201ac034806d00de07cc031800706be27ec4ec898d13ee0d9c33f82fb138e0d142ae81690e6e1844416435f80c6001c1af89ff0cd226440f9840900aa013c1b08bb91102059c48c4361802216042bd89b91b3e272a1afc01106de018c32581f3004600841a2867f02fd0d1623a8011110215642c0964b011a06fc3c9406380c61d1a19cc01100aa013c000930312f64ec218bc55503e50c3e0b483da85db19a434242e98abe1cac5948ce8854739a42c84295920a0e044a3427b9b02535a121d1810e6108d637195ee8437015402782950f05004610d88f300221d0421a4011843623cc07583730022059c0be88d9046a54f40ea88df2392234c47584030cd20cc211ac8eb002205f446c8167043623cc0758f490b0223520aac64902a9004610d88f306e603ac035806900da01bc9d89233117223ac46280110615086e10d88f911d619a4325823502ce090c13d88cb02fa20ac46c427b8436) (q (ReplayFast.packedGroup 6 0x47c1dc8a2a8303289c61a801503521afc08f8a2b0db206c42ba8a251146476c41e889d0b1206020d8cc35002a06a435f811f1456212c50f41a9acfa28a20c6c409255e042418f8675019905f63a1801481df42bc86d82831d69029e0778f02814b029405341598d32416a019c03320d1052e9a0827c82671b0c16d407584ce01d2098c55d07110466374820a8207102ca3240638e22018a078c6b303ad016e03e805a81d31c2431640418b02010205dc3670175037e029826e81bb0d8c5bd40a7945a0d9451e40a586c60dbc5bc409186c64002026c99702fa0082024c6d5236614841de83eb05b900f608c803c80770b7c4a1403786ca3bba019c363089d004e36c837f0afa57b2005d3390066002c7dd80130002425417b8fd502960bf47de822d1bda036c16a803706661f5c3cf81cd0b0e00ec0f78ff680773eec68985590b1606dc7f981031aa604ca01bc00b212a00040198fbb00260bdc7ea82fd1f7a08b41798ded01b61b5401b8fe70296344c1898f5903625314115803b1fee136c7f78ff3009a162c93e400b806606947f38f5900160c4c048400b8002004c0ac80e9035200cc7fb81a501223d6402482d51bda00dc0a0800b09d613947f78ff308ae08042618ff104463fb406f818c80173d647f382d5064a050409887890fb246bc19995211f9e002c0e28fc481230e5c7ea400b845208b47e2800b1f7900ce05283910026029405394cd05e60bf4662803b00660e3c945403ba99a06eca6240338306029c0098cc503620294a6682fd048200ec17b9575006603c417986d50122423c1c7814b01ba07343cf83b11caa087c11591aa8327161c0f7908e81e303c41c59574814f02941c580a50722064c053838f0d2e55d41f7893081e308b40058240814b42540d2800105aa03c401980a5038b0a4c11940f1872e4252019c033072e000401981a5038a0b541cc80a581e2029411c818b2152446a01ec03d215907161c88032807b04647cd8315220900ce0008013212a071417b957500660c440534033838a004c000909505fa090417b9575045a0bcc66282d50066064c01e81bb0122053c19987d50f5208941c7869704d60d3201ed4c5002500ce09481b703de0874019803c838b07148074241a00a060c70641939bae060c7b440a59bae062c7c9401381fa02941c880130856062c6e240a59dca37b408b80a50326004c1c880fc8473375c7128ded1c8e24c4719421980a65712066c0cd01020862045c08b152d03361e0865f255e1b44a5c80cd03c30fec245804e819b0f0432f95e5267207842aa922f255e102410c83f1019908661e086d105210336066846c83c3197c36883c129724abc8d29242837713f41014163a99a1334179822b298900c60188258810b12840dd40778482021200ac077042a160c0b1830b002a291c540908b14fe078451a416382c6085600a8eda82c7577403b4015946a058c00a830b267a288c1869190802b28d45408711085a29fc00a82c9295a01da108c6ed03b100560b18a81055619ac21380151a05070641c87fd0daa5a4435c891c835f0dfc155827a831f1e8c39841738cbe200a0b1c4271505023e35f915f0d7e221c9078751011e29ec98a8864811f221c3a8933314c2459452888870ea24ccc530888502c61afc38186dd09b6166c54585bb011e1fca0b1c49914f6145436e8073110e1d44999867f14c1001e0b1840d000e29ba0b1c74102c5031e6c880c682c7103453741498ae200e208dc149180d02fe0008a5080ff15b41e192f880e3533427e93fe80c7129c168816a80670ed4108402180e200840b9837323921d1407587410db201dc031807f0c9e01dc01981af14c6310c00082c901271104a3840338abe0ba428a88ab2dba2124019407fa872311c63986c10799018e3a2807100ee0dcc6c880c7094a00848e480eb0e8215740319439240e229c379920f04aa000453592b514b9018e038802102e61d143a086f300fe2094031809280ff0dcc6c880c7094a095407586cd0e1601fc2ae81552dba246c18e8511075a339a038c173004218141b991c90e8a03ac3a084a10db236440638071017e01fc2ae811b12360eb4255411b8d8250e433692071f5e22ac45488571072205c2f586f7078a144408d8163259648cc356832e82c71dac2dd8ad7156e194c94b8311197a099488f411b8b7647145c386550806038203fc373297e18143a280eb0e8201fc110811b15f250e45d583812161046e3a280eb0db20dcc8e4864f0236058c5d482ab109d058e38291c5170222c412484032b59046e07587450cd216ec1b991c90e0a2ac4569941d08062a8c1649303123a091c3b040bf817e2e6c634941d16964714b2440bf817e50e45d091c515de523c086c00114ed02fe6c880c70db2193c05f8c1d173e51a4a38838110da2bb43fe933d07b502fe36084ab075a04344998589123501c6010817306e61d14049807118e62e74638842d074e2baa049c373190a2e9c643842d15ea01fea478001084d01c61b991c90e8a03ac38287410aba018ca1c8c310b7a19b490384030cb622ac4308331048e059c1aa406381d61b643348731115220e4455884906e64724a388b83185e4714a058ad5267a2cda019cc1b28e2319a010c173004201c4019870b0d9a008425086f102d60b44167837302e6031c1eb807f065e) (ReplayFast.packedGroup 6 0x18fc591833d02ee25a49c5930700be1c2c39491cb039101a60418f5b01e21d1c38581e300b7534433b817b0de20f4404e805b00d2141201dc397007502ce996881f0a421284b36403b807600041c881d101e206941cc80b30722067c01d81a703aa04a408f800106f60a649d8816f01de3f2c7388363001103be00093b106f605bc14c818b01de0d8c0e58189242e1524106908d1a863c3425082e704d241720e5cb6f16e215745bd418b801205a4557852d15e505be14c8fd91d56431c84f8283001205a490b874b155e356cb2141298722067c01d800128c61bc4094802903f255fc3028feb073e447a094c3910076000428184fd033e1b540d2812903164bb49f38e5682530e4401d80010d5a46e42818137033e06940d384c902521de4949836c82531bbc1c881d5015702ac3a340b3807600041c8812901662ce4a3140b382520e4401d8001033e069c0ea84a1035a0c0c16581cb09f602cc25f8300816700040c580b319ee52ec99a862927e61d1a059d35102de02ca0e5c1a702520e4401d8001094206b418182cb0d660e640d288cd04425344108806c835b08c4271919906ea016cb364129807600041c881d101e1038e0f092ba80770e440d2819f034e0e641cb821f01c604a4a6281ad007504a690184a90076190c31b8295053e138ca3140e381c60e5c1c881a703aa07440949107223a072c0e280f181e20cda0e5c2d505c253347a24129823e072a071c21f040e0e440d2819f034e075409481d30732069c0cf81a50722087c0ed90db044a392405b80e3228100ee0e294cd298600ea112c26d2239076e0ed890f126904a6094811f008200541128a51147e1b7c161832309421f441fc8857152256d4139421f83aa00541c881a5033e069c094839905320c2c077811f043e072c90b8041044a29445488a3f05864f92112c55d1bd1087e0cf9168842319f403a418b9fce391c0c5911a84172ecc105811f176d082e1058227112a08449a58bb4842308443a28ba68423089c44a8a37043e19a4112821100422e745b98d4102620dfc4558ab310ae16041144227946e087c8b78819044e2e9ca6b86690db258b46668559173a063c1164227a2de535c40c8a37043e15bc113856b045b2dcc1bf82291565089e51b821f0ade45bc40c82291566587c5b98021176a1afc113422985761be45d84227a3b6226c41c889d1092192c3348371044e08a45d3821b03aa489c5d8422986e20b24a5193b128962e72113c21f146d08969c68bb4843f00045c88669043e157c10e83c717062ed4b538b9d0042367c5b9421f8e562e9c3a2800e842308445c88a3700021d14b538b83174e08762af851517ed08462bb8a3700020ddc2dc420b800228da061c0c31d3a0a0475240a5814a157c9d742018c86098412f835e83af08fc68541c7a8aa4b820e2c0010279032e06780cb04c5027612e809d04ae0a7a0ddd07b20e20b9487e41b785d611ca06bd11521ea3eac85c80d71d8906c61da874682e7466c002416fad4a1d1a09fc39119ee3f42099c27308f604ae0ad8a60814b2bcc2ad8ae6803f029400f40f38db20794b16408b8116017423240a581e6112a045c08b14ee01743958669014a298c09f8a790e8e04cc0958149061648bc1d682ab2ad629ca099c6bf0cd21b64327944902660d94522413fad4a1d1409e8835002902960528a79004237a2052c72b0e261d1c95e851f14e61da409e86d5014a4bb452283ad06ca281a099c6bf0cd21b643278731289222ac1b58849027a4cf4458830a825755940e540a5a67a240c1858a33238a29d202ec54b00ba0294045c11f14f5017602e80a501c6022c0958551002a1afc9a7889d10ae4cf41858a3f011e29bc48187db15210176071833b011601740958551002a008c99e821103b24ec436b8167026620cc44f8988826722f41138a6a8117029408f813d0aaa022c44d8839281628fa095c5550255038e2aa80e30257029408f8a9681c7038c0528119823e2942071c551014a005420d8365023e4e0c047889d14de215c250858107f22a440668a8b1b0a550c1258272814b038c2a880150a960294519855d078e28ea080c015146619c435f833f1a81029607180a50616488452588a6814b038c32c86e50aa20054052854b0202046435f933d23b204f444d836b06520afc3e38133072607a40848a728233152c2a88015014a038c37281010aa200542ae86e501c61afc1e3930d0e2a1a6c0b397172b7e0b1409e8579150d040652286bf0aba228c52640e38aaa05cc05281b1061619c42aa8a4f0a9629e42a8801511da23c40718a6d147a15542a58a790aa2005439a88a9107222ac42b87db28162a3c481813c81c71b6439a88ab10ae341440e87530aba126411a92e70a2a13b4203840509de090c2c983e1027e0404071816f0f221fc43c2875d0792046409541b18aaa06c42aa8173952615540528a4f0a9629e42a88015199a22ac3b58555267a04f49b78173151106c60548a3c814b1554b70833b0e56155405280372d0502962a880150676152c2aa8a330aba02940e3938303522254003916f0576481c51c41a98dc61d8a0c0c4a107f1055e1ec81570fdd04f60c081a9143604f40108a28827b1afc0d48a1b144e0604510811f14564c048ed8a1f112a45bc09e91f7143202a415d84f2827b047c09e8a2a8353)))) (q (q (ReplayFast.packedGroup 6 0x15644df839b10d60a94add8c390cea099c143810506c102260268061186603ac32e806d06ee528404183af29665b4438983bf185a016c611816906c630f432793f30e1602244df90370a2621ac09184bf050e44ac332896e811330b42ad83df07f20a745c58c392c6a2b6a041c05b00c21c4c0268c33077e0d8c32e806d06ee5284611816927e630b47d980831fc2156c2c583df1fba0fe425d8088810701840268c330e260efc616806d06ee1974a50805b184605a41b193f301063f7428a858107bd020e32e870b097612fc04488010cea0ad2036c0610e2600041df4061809a1c2c330855527e600040c68a8a80b703ac02d404d81d601343a0805b97a203ac17f80be809b1d04389804d077e00040268c3d0c921c4c1df837700b6308c273854d02ce09341b18b8b0dbe211c0e087de80b71d14389804d077e05a461e8c2d00c2016c1ef4061a9e24b44467405b8c9212845c586df00b614442c086df0e12233461c963501662b6a02dc4db12665a3caa1888d10ae160412583f91871013602682ff07e9013633080eb0aaa47243a293f306b601b4295804d00b61284030922921be045c00087c90279013610a84b3009a2d72036c0010115016e02d851514de2d240b4804c80b716ec00081c514de0e0c24c80e8809b0b049b7824d06ba5842025c55d0ff50126129843909ed00f6004867107021cc45b581870ff62dba01ac58103aa0e4408f8199006a055c08f803f00020e5c1c881d500960c2c02681ed297e01242ab8221007a28fc0808a3c809b0c2c00a8349025604cc139864d009a21b4434885522de535cb348a3e809b09cc335832c809700d40ab81d507323c1cb0a80830b990126a4e8020807f047c01f4041a196008201fc0ab072210dc0108391015610dc01f8581030100fe02081d528720e44774804d072e00d41cc810b007e466402595f30091012e5e08c0706c60482024c04316ee471402540438a6204c201fc0ab07220e5c021805b0106013436a83990602518c0248245044200fc9f994d10342002a01fc4a1006a12fc01f40498c0a3d94264828c808700d41ba85210b02010a020c04d072202ac8e484a105aa0e5c26d803503aa0e640e881d3037e02dc2c085b900820c048dc804903d21ab402785cd0a1206b4111823d03f614440368363012602b404e847b17ea2fb436c9048813b37047218e2f0656374a049cbd11dee034c334919c80db024c0909133015a2dfc5c0855d171501061c880ab037e07548e4804d0b0216e40e980b7072e00d408b804100da02745c58bd10c9e1c241b186df02ae05740598c38813b196c23d809c816719f410b409d85aa0e5c1c884db006a0e640df80ad012603741b18beb2b6e204c4078799107e06542cb81670a2206f40ab8507019e115c09f40939c6e3734715803b1c3501b62598eed17ea2ebc0ca82c306c609345e5404183aa02ac1c891c9009a16040e980b709420b541cb84db006a0e640e8804100da02b404984bf099214242839667055a077471a8e291bb600ec72540938db219349f9828d17da07948fb8e051bc101b60df81d303a20e640ea803507220e5c055804d239202dc020864d0cd216042dc847b00be01b40ab809327e6381467b803d039606bc68840938db219342dc84a1097e132428485070d5a0ab4049878680db165441d916f2c59017e2ae84b4808347242c085b90e161b5416a84db1dee034c2ae804116461c8c25f84c902ae1fbc1e791992a62181402780d700b6032c11d404d872202ac8e48397006a07540e881d30192013405b858104e600548e4813301921284385839900be4fcc146806d2a8a080c17382eb00ca41fa036c27328c61bc48de860505360d2418582ab21b9017e06480152392128416a84bf09921424283966728c60ab417581dd237a0f747e8851b195a054c886915111860acc67a405b859607d2020cfa922824444879803b862605040da40358722017c0d2839900b60a6401d819f006a047c0208348806b01b402f81a50732016c14c803b033e069c0ea8001276202cc3a085b91bc2030c04e8035067a072c1c08c07242e1524138885510da47246b48bd0818737840048d11242e0df45848af3161a47240b48ed91ad2100c436886b02e258fa059c11f015707543a3406d834a0e6402d803b033e069c0ea8391072e030c14c830b00024ec408f80c300120c2c03685b90e8d01b6061806d06fa2bcc0b48fc706223f5a036caaf02d201b204ece711f820a2c73f406d86c63f8202fc1d10272017c00081a50732016c14c803b0722364408f834880bf07441c8839701e1016e1c8819f034e016c271805f00da4cd4996822119ee5c5c0e294cd0e8205dc31f406d80be016c0d381d50732138c0558b2280bf016c0d281a703a2074c08f805f2c5e17e41f6846a80bf016c01d81a5033e069c0ea839903a2074c02f80b31331017e271916900be00040e294cd025e0c2c2b19373050a08844b4899480bf03c49b98cf680b706940d3839903a2074c02d804f1332084c118805f00d304dc33e82fb053e13ec281825d00d9017e0cf81a703aa0e640e8813901e2009c087957f023e2c8c9df812e80b706941cc94d1033e48cc01d81a703aa07440e980831eb60e5c0348001038a533402f805b025e04e408793be80b7020c78385350c82016a02fd4c31dce) (q (ReplayFast.packedGroup 6 0x2432795bb0d020a9423a80cf03f9006600886d90e561c140858bc708f6193403088ab2c5a47dc00c8559057619f410b854880c31934008884928dd016e1bb91c900221cac030806500b6042a032c37723920044030851527e21b6424c92ff110a01945e68b77239a20bc419881b1a0a13bc189868880cb00449f886d906ee4724030849925fe1ec428a82a308ea026c3348f4925ce0e1c0c1818507fe0f1488b82770011018600893f117a62f6c25a81c280b708745e34059836e137a026c0b3001100a61b1855d01323332010c02100520bfc09e402980425c4401480218022013452e8059061619c436c82ab1162193c434869d22de0dfc520818f00410166026801100b6056c02d8059027a004402686d9049e2964517832914ba07c43b3405b83ee016409e80298d8600443a280150db21cac13985550116333445588a90ed620e49b7805b0a2a001c25092f50051016e36186d90ded01661bb933d239200440ad804d809a0164020824e80b359f43a28015002201642968a330e8a0054008872b0f4a09ca02cc011149a1e94522404d809a0164008872b04e501660088745002a1b64395866908f60164a34887f28e20eb44368869107245bcb478d410a22218c0108e4e80b30044014804d86e6150c0104029949214b451b4011809a00a4075874100b6004438586cd0e8a0054030967d0cfa005452887090c9a29ec3ab800709421cec2c08a9100b2085a030c0290e82016c18582ab0cd6013409e80eb14a20044a52886b231a0d24a06405b80520342026c0290e822a541bb805b0cba01343a280290e82004407594a1002a032451f8a7b066a0e543ab8007094216041fc8a911e0e10b4185405b86ee01343a280290e8200440758a51002a032451f8a8b064a1b7c161824d25aa1d9c446888703d221248c683090c2601941348340809b1d14008864d06ee00a43a080eb0e16294400a8709009a0a3402d8a7b099212e420187572bb60b9c003824d0de22a44ad68d6880b70ddc026854d051901363a2874100520054075801115160134b3e8a7a809b29443ab80070c9a1c2423d840304120c2c12683a90cce00c615d8a9080531d143a0802901d62fd40188011000200341bb85b9192a31bc02282050cce1c0415d8c90806300a40758581001900a6008874101d61c2c32d80ad0052301c1b1824d00621c8c393804d00b632040728169008a00043dc8de50cca09e414381e9020a028a02dc54d006101360758741180e004420d870b056a1994022854d190100c607587410052301c1b180110b0e106c018938b016e52cc9f480831fbe3cf40b482a123363202018c0eb0e8200a46038363002202b40418e3c8053004405685870e82106c23d806d006201340148d6b27d2016cbb08e5d0a2a316414683910325016e00880ad08f601b402680eb0e8200c48cd800106ee0a3402d40299cb2420c9c580b7296602d403d80790dfe00a40ff8cb105fa0a32026c07d055600443a087270e4603ac38594a1009a128403096d1075e000401f8581053a0fe408d8af320ee2c22030c04d002201d423d80ad00da00c425080110e8216041fc87270e465284ba9871f015a03ac000803f1002016c2649655011101363938723294201d4ba985870022106c6b5847b015a01b4018874101d60134bb080610112554407a81650a2a2f7c625836302d23792044ce41257e1324096406180ea161c008841b1ad65d843a087270e46528423d80ad00da00c4026807d05560a94ba9871f0cb603ac385800100c202240d1845907360a5c17c80c12782380a044c5870022106c6b59761015a1d04075870b0112241c72f83630a2a2f7a044c3af2da2161c04880a51c82360c14e407d80221d04393872301d6022203ac7270e3e1c8c008847b015a01b40188741083603ac38580930a9a02749c580b729660ad403e84f7099201d433282ab017e011463b80ab15e502fe08d8bfd015719dca98409d80da004423d80ad0e8203ac71c8e0906c60da45f58b2f0eae2f7c01f839b05f20c9a049c7270e4600443a080eb054a0226a50807480db004423d80ad0b0e1d0420d806d011215340498e591c4a23bc1c7839902e5024e9f4956321cd0226036801108f609a40008011015a0ddc6be94a080db07a4008847b015a196c20d870b00da1974aed83ad0846204443986810cca0ad4030800080db03ac008874100ea11ec056841b00da020e1bb800080db09a403680b727d2408c893407588f602b432d861310d6202c3d995b7084a2fac312965a80db07a4134898f1c7a3904811955080c30ddc00880eb0e16197414686d3075a132421180a3060220441cb887310021a04332828680b731dc5fe820b01ca0d8c12681690fc6211a026cc770eae3162018c64d0d8211e494b861d109900463a0874500c201b40088b8b009a30cc1cb805b0e260efc32e83772942308c0b48c2d049a0d8c42387e3106653c41ef84a10b020222008c05b00c21c4c0268c33077e197403683772942308c0b48c3d27e630b438583a3010609341b181bf012646e41808b8b0d5a07a40fd88470fc21f8c3db88330dfa53c456d83df0cfa01d400880310955024e1b1824d02d2045c0cb879513da211c5c5408380da0ddc0268061186619749f983a300b61c4c1df94a1184630f4075870b06c6193c04183af0112) (ReplayFast.packedGroup 6 0x1294a5f83950a3e15bc25583a507760b74282850727120c0c0384005818e00ac9568005004a01741db84450b5e0082012c005018e129401581ed1b2252fc02f830b05720adc91992cb0d4a357401080e50672149c012405f83da001402f85110706022c54a80e914c1022e1c181ed000a017c288867101a2022c0748a5481170e0c00294bf018e36440f6805f0a220e64074802b07be15841c38155078a29641dd836c80bf02b404e808b0131001606384a503da3644a5f8395073200141da80ab22c602e41dd938900bd02e620084d104aa049a02fc05f28c6076202fc13d024e017a055c0c71b2252fc055400580320012055c4a509e619f4067805507aa11cc23683ab020615c48d44085806a001a022c35b012202740008371008a0212052c3651d99023e0078007811e001a018c099011e001c03c86bf01c2093407787190616227444d889510ae20e44f68a3f017258dc018408f814a023c03c80ab013a034c051922f00ea010c1bf961a81a702ac04e808f014a106c61a808a8157023c052807906ca02ac61a8a770ac206a2055c0a500f2475c0478669239e015c0558043145d02ae04780a50cd2047cb738c351c9d029603c811f049a038404c808f0d7e03bc38c830b112a27b451f96a3108d023e08f808f00f2029435f83650e3222548b780152ade2ca451d408f811e0052045c0a30aa602da03cc0ab01e6022c528807908ea293433480d3007901e603c801503aa15c41c6808b14a203cc52080ab0d7e01e400a851f186a001c5ba8a4481e701e4079817d14a103ce03c80152aca0c2c33885710db202ac35f88c9118e4acc2a8922f148a052452483ad0ca2293448d89332ad621fc0e38561045e0abc17140af89120e32045c17d00f3046452680ab0d7e1b6403c80af01160032057c0ab0d7e02bc23d828e81a7047c05286bf23b6038444a916f113a215c08f812b014a1afc33486d923ea58b41a485590df200dc05780d281e3005c54840af8db202bc206857522f2291403c8014815f19a4b738a45186a087400a40a5823e0372039c0a5015e1b6433480b500e6471409e830b06523ebca42847d2a2d02be05286c3027a01ce39580b501ba4714b6f40178cd214b445f88c3147201cc43880af0a5a005a039c64b0a5a230c45f80af061621b445495bb023a58b415284750ab2585200bc2b1056603c408e86bf0db219a442a88392b6a56a403995b107c6053c1f48cf50e9e1ebc1b587ff041e0e1400b957081e31afc36c866910da21ac42a88390ea256a403995b123220f4a077c0e10132294435f8719112a27b49428a3e801b00345b540eb8b0e180a03cc55d114500365e68079023e2f448fd800d07020022006c11f17a201e407585490d7e0aec1ef87b5001903ae03c811f17a21afc8ed963b24c500360068a4081d319341a540e78e86301c04280e7186a2f9a073c3b50cae100c07386bf130e4ac45ed889d0a3e45e42b6880f0a9200d42db8b7708ea26042108bf9075a1b4497640e783aa06442ac8669076a195c36c86bf2562227444d884910725722034c54100d1023e047809880ef01dc07382988083151c2a88587001e0754032401180220102072c01103610386008975a806f004401b40dd80223bba06cc01102ed035e00896e481a7004416940d1802205e2065c01102b1032600880f8801f004400740a78022029a019c0110065030e0089638817f004464940b7802229e205ac011147902b60088a6c8157004452740a580222a3a051c01114bd02760088a92813700445b2409980222a5a049c01118c102460088bbe811b004458540898022329a042c0111809020e0088c7e80fb0044650407b80220de203cc011179d01d60088a8880db0fec0f340658022155c28f800280c3055c1e1921726e604d41c6823705dd017e0dd8cbe80b7147c1c6800308ea03ec976404d809a4e3444d8839113a212428f865900b607548bc8003170a19b45c386bf2b91016e9c6889f0f2e2274407836f0a3e02b4b958475071a06fc0ce8117076a0212026c51f076a28ec2b69179147207541c695cf08ea153c51740118e8a0042025c17503be05aa024c0491bc501161be9279231e2102021d56506b10106b728ca6807f0ed48cd403d8c960d12014c11f004300443a34019802201742ab4011802200040104011808200441bb802123920064296803d007e2e1c3278029008a3bda01fc03f002214b401083770db21cac1b180ad049a012c5d0855d02d2010c0728eff0fba0d1c44789eb0d1e457c06c404ba392153425196051c7901162a685b9051a1564079820a807f0044010805f043a14b41bb967d171a128401f86d90a5a0874022864d08f619a41b181af049a053455782a527ea0fe478340458ab2482c3fd8581171900f600880190a5a0ddc8e48021175619a401e85b90b02023201ec0110e56034c2968021008a2e6a00cc37723920044b3e801917922fc47c08b710c9a128400885810db21c141fc8549238a013200cc37723920084008805b009600640308bcd0806157436c872b06624c3c336803d057627aa030c37723922f3432d84030022157425086d90e56059c2c0803f07f227ac2de80e129b20022025c01106ee4724010805b003233340258b6b0942004403085490b020fe2030cccd1156212442b866910fa56a41388207078a))) (q (ReplayFast.packedGroup 6 0x94050839a802b00842b780130c9600140188a3f006a147c1c6933d06e211d4185821b07ce2a42009c013002a1d0c06e40158026001c01b857f0131004e08f8099002a004c327802100e630d436c80b7003211d4176856122f202b200cc005023e02641b88021297e01cc33a8d910ae2031c02a9478802b4cf4002c005061604f400f80150e5e3d8a00ac13d0046047c04c80150616009c16c830a802b005408f8021013201ccb8a8018804f488405a4005800a005200fc11f004e007c010402786d604f200fc11f019619a4382813d00e61b643619179015a007c03a85bb12da07c49b788ab0ece4124422873105ae13743f9402380ea507405a401f86b6047c06580730032004c32783b506b600540a58167003e30d405b401f8db2158420c81cf05da028c1ff84752575006600a92cb246619dca5f86a50d7204440b380df014630d403f80b7083202b2005c3b50015005603d80d9000201e40e282c1004a006400a8743000603743638f63112a27b4052940d02ce5a2c1a44019823e000406e800100f2008c0e289ab0d8e007c1608587004e28cc2ae8019225d009e03c800709524efc0b380a48047071400f8001147e02143638079000e031418580cf05763c1c03495e8803f00042c0800680370aac064401385560c2a008c0f7009d0036865813a8007004c08f8bc10006004c51d400380260034388811f0052161c00d801100d6000400782c90a3e080c0ea80032b9e1b5c02640138026000408f80290b0e003c28f800d0e220b2402094ad00d607549d88371071a552c03690388027047c54a8013005200342b8801101520c2c35f8683003e229c2a88039076e1d44063835b0045007e008892314b9004e0068005823e47b41c78004801b004c03c8011001a229c3a8938c801b004c0148b77023e301c91080430019004e01480270ade136c08f85870036004428f81d50006007c35f8273000205a41b393830daa227444d8895113e4c8c4078839245a1e5c08b805b0176066c0cb80db08ce07343cd88370aca004c0218146804f047c0148587011d007e36c86df1781006e0148c350e86161c00d800f14ed006e00d8027003e00440158c810dca19640168903267a29dc6ad8aef06de0e044ef402d804e0432015c01b004e128437782550219006e0138be7003600441b38a768037009c00d889513da29dc0138be700220d9c01595dd1d0d00ae0858027807e00a200fc01f1742047c2bb92b3140200445e08a3b170e2ddc01583670cae5ce455b86d5006a15dc38795e903e6181c165822a803f007c5d0401b8022461c8bb8c730036307a011c71900210036073800c803f03548658007008e2eac06a90cb16ee00440038b9508ca152c8b4811f0af6104c0b38bc10abe462c0c395af019e19f402c401ba45e102400d8109255e08f406686751126058200dc109003e00b42a8801b0972224c173401b804e00b401985510a96006400f80230022006c017842f2672033433a846f0ab20114635830f17e1011600886bf2706226c44a8839245a457c62380bb17b500be08481f90782197c36882c7043203b416684a703d6045200dc02d255e0fec23a85510a96006401380230782042432f86d1019a19d401784d527f2351c00d82f10089006e8dc801b009100be0668675005a4abc23a85510a96006400f80270cbe1b443588297005e0e8c0af8048805f07bc39e8020805b04240fc92af0782197c016830509a21ac4253805100a6112c04b91b51e2900b608481f9255e08f4091812500a6038a00fc3c10cbe1a9c01786390c86007c01786ab0d5a009c1e08033009604242a881f907824abc32f86d10042469c14888fd07f64c1c016404b8dae00440608511022500be35586ad021207e41e092af005e014c09187f5121a0ff42a88045860e0082017c6a70cbe05b495785f10199009e38892af0cbe011401385f5081217cc12a80b102d9009e01192af07821b441b8804b005e009c03181230fea0d8448685511a8d012e32f8109078207e40228711040201ba022c2c9021207e4957823d0782183478a83fb07e21fd410c8201062e02541ab40238046011448180cc808b008c2508109255e08f41e086d1008a135402586f10c1a0204658404b87821284368804509aa533438892af2592018c0b5806701020b3c14885f301bd011638884a102124abc3688f150de2018c0b582cf0cea037a011d2bd00424abc08486d10782008c022908b1e29011625092ed09aa039438686ef009500ae0088001038a01e451d89ab1529008e01592bd02124abc11e83c10da218348d982f500460082015d2bd21160082008c02b002200de395802080231d0c04480d7002202743a18089006e01140008091291e0e040464011802215b41da9141006f017401b80c3005500de00885590e86022401b86f10122035c03e84f3238a023201bc0110e86022401a809101ae018403e84f30742023404d922124d6050a008c091002200ae08f808880230044049805d010600ac05f8037011a0e046828833013a000469193b0806f004499e803680571cac2c3802a80bb0044865803780020272015c00f0139004608f8010804b047c002c00500f21c2400384a1072a00841da851f0ade09cc06e803707f2193c894911b21fa0d2437a80b301e1001601081ed000a0e64063894b00ca) (q (ReplayFast.packedGroup 4 0x67c1c6902d076a40e2008c0290002147c2b68007033e0e341da94cd0daa4bb41f981ab02a200fc31486350c7219940099303075e53ac00c8011003a115416e94ac80230bf40fd8011073500760148475076a1d0c2f081b311fa01dc036835b007a006c05390d880331b5417c83352e864612009c0070052147c2b6819f015d0026435875128c1001e014851f005207542b6801d0719000601481d500520ed4000801f01f9000601483b501d6001c0d584db00020b5499c8ed11a7e3d0c083838f0c4200ec7904007805230d403580070026002404a80188013007c003c029076a34fc0038029186a0ed407e96d1075e059c73a8d3f00d60e3c7a1838b1e42120414281450c42021c04f80bd0ede1f5c840822f00020b5401483b50e86006c00486bf014a0b0c07f8332803f00a4035958680330ebcb688144802f1a04a37866b0cce0c82009c029000e004c2c3811f0e22031c0028001001e0b249d89303002a000436a8587001e147c0209251264d005600280010daa06ac1158778800f0dc4003401380d60012003c001000b000c08f8021002a001c002933d06160aac3358371004a004c32581d507060e6c35f8325283d00560098015003201e400f83430576005a00fc015003201e433480570025006601080050ade00d428f838d06e2) (ReplayFast.packedGroup 3 0x5000600a40ea802900d600040dc8001001600a2000c0290e86161c00780110052000428f856d000e067c1c68475299a06ac0a8803f001a1c4435996d10012004c17740098c821c4401483b50e860d6c1c7829f1abe193c00d8009002d004e0eb93f4801b004401480010a3e15b4003819f071a0ed4a6686d525da00fc0828013122210cc0068286802700a4000851f0ada001c0cf838d076a533436a92ed007e004c1e594eb05ba0ebc00a9302802700a4000856d000e53340cf851f071a0ed436a92ed002200fc08283bb001a05fc14393d1002600040b19608802700a428f856d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36626 : (runProg 6 (evenMask 217) (s36626,get4 s36626 0) p36626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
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
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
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
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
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
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h22 h46 h52 h60 h64 h78 h79 h86 h91 h95 h96 h103 h106 h120 h124 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36626 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R Z7402 u95 95),(R u1 Z4 1)⟩,⟨Z914,(R Z4768 u78 78),Z914,Z914⟩,⟨(R u53 Z1877 53),Z5579,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2663,Z6790,Z2663,Z2663⟩⟩,⟨⟨(R u68 Z172 68),Z3841,(R Z7536 u95 95),(R u68 Z172 68)⟩,⟨Z1134,(R (R Z4885 u78 78) u120 120),Z1134,Z1134⟩,⟨Z2047,(R Z5834 u120 120),Z2047,Z2047⟩,⟨(R (R Z2880 u52 52) u64 64),Z6921,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4197,(R Z7695 u52 52),(R u1 Z398 1)⟩,⟨Z1335,Z5301,Z1335,Z1335⟩,⟨Z2233,(R Z6218 u46 46),Z2233,Z2233⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),(R Z7080 u52 52),(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩,⟨⟨Z653,Z4396,Z653,Z653⟩,⟨Z1571,(R Z5447 u91 91),Z1571,Z1571⟩,⟨(R u103 (R u79 Z2445 79) 103),Z6634,(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨Z3422,Z7232,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3726,Z7434,(R u65 Z24 65)⟩,⟨(R Z969 u91 91),(R Z4791 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1945 u46 46),Z5685,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2731 53),Z6823,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3879,Z7591,(R u65 Z219 65)⟩,⟨(R Z1180 u95 95),Z5200,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5864 u120 120),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2932 121),Z6976,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z466 u42 42),Z4258,(R Z7746 u52 52),(R Z466 u42 42)⟩,⟨Z1365,Z5331,Z1365,Z1365⟩,⟨(R u106 Z2270 106),Z6310,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u128 Z3197 128),(R Z7114 u46 46),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4498 u120 120),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u1 Z1666 1),(R (R Z5484 u91 91) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2489,Z6719,Z2489,Z2489⟩,⟨Z3472,Z7275,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3762,(R (R Z7459 u52 52) u95 95),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4814 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1970,Z5789,Z1970,Z1970⟩,⟨(R u117 Z2750 117),(R Z6846 u52 52),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),(R (R Z3990 u78 78) u91 91),(R Z7639 u46 46),(R (R Z307 u15 15) u39 39)⟩,⟨(R u57 Z1242 57),Z5227,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2176 106),Z6010,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u60 (R u57 Z2948 57) 60),(R Z7029 u52 52),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u4 Z554 4),Z4310,(R (R Z7791 u46 46) u95 95),(R u4 Z554 4)⟩,⟨Z1469,Z5383,Z1469,Z1469⟩,⟨Z2345,Z6410,Z2345,Z2345⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z7140 u95 95),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨Z771,(R Z4633 u120 120),Z771,Z771⟩,⟨(R u106 Z1755 106),(R (R Z5505 u91 91) u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6742,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3540,Z7320,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3806,Z7502,(R u4 Z155 4)⟩,⟨(R u117 Z1069 117),(R Z4848 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2018 103),(R Z5812 u120 120),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2787 117),(R Z6876 u52 52),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4025 u78 78),Z7664,(R u4 Z351 4)⟩,⟨Z1300,Z5280,Z1300,Z1300⟩,⟨Z2194,Z6122,Z2194,Z2194⟩,⟨(R u57 Z3010 57),Z7062,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4351 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1507,Z5410,Z1507,Z1507⟩,⟨Z2413,Z6482,Z2413,Z2413⟩,⟨Z3357,Z7191,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z849 65),Z4670,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1825 4),Z5559,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2608,Z6767,Z2608,Z2608⟩,⟨Z3594,Z7359,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3671,Z7412,(R u1 Z9 1)⟩,⟨Z924,(R Z4775 u78 78),Z924,Z924⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5586,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R Z2715 u120 120),Z6800,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u1 Z176 1),Z3860,(R (R Z7562 u46 46) u52 52),(R u1 Z176 1)⟩,⟨Z1141,(R Z4892 u78 78),Z1141,Z1141⟩,⟨(R u103 Z2058 103),Z5841,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u57 Z2914 57),Z6934,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4218,Z7707,(R u65 Z422 65)⟩,⟨Z1339,Z5306,Z1339,Z1339⟩,⟨Z2238,Z6234,Z2238,Z2238⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7089,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z658,Z4404,Z658,Z658⟩,⟨(R u96 Z1643 96),(R Z5452 u91 91),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2459,Z6654,Z2459,Z2459⟩,⟨Z3428,Z7242,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3732,(R Z7440 u46 46),(R u65 Z29 65)⟩,⟨(R u4 Z978 4),(R Z4797 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1950 u46 46),(R Z5689 u120 120),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2737 117),(R Z6827 u52 52),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z243,Z3883,(R Z7599 u95 95),Z243⟩,⟨(R u22 Z1185 22),Z5207,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R u121 Z2121 121),(R Z5947 u52 52),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2936 121),Z6986,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z493,Z4282,(R Z7759 u46 46),Z493⟩,⟨(R u60 Z1398 60),Z5335,(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨(R Z2293 u124 124),Z6329,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3209,Z7122,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z740 79),Z4511,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u65 Z1700 65),(R Z5489 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u128 Z2494 128),Z6726,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3498,(R Z7287 u46 46),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3778,(R Z7466 u52 52),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 (R u22 Z1027 22) 53),(R Z4820 u78 78),(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨Z1974,Z5794,Z1974,Z1974⟩,⟨(R u53 Z2754 53),(R Z6853 u95 95),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u79 Z321 79),(R Z3995 u78 78),Z7644,(R u79 Z321 79)⟩,⟨(R u121 Z1268 121),(R Z5231 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2180 106),(R Z6022 u52 52),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2955 57),Z7042,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4321 u91 91),(R Z7819 u46 46),(R u4 Z561 4)⟩,⟨Z1473,Z5389,Z1473,Z1473⟩,⟨Z2376,(R Z6442 u52 52),Z2376,Z2376⟩,⟨Z3317,(R Z7150 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4642,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R Z1788 u39 39),Z5525,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6746 u52 52),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3568,Z7333,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3826,(R Z7510 u52 52),(R u68 Z160 68)⟩,⟨(R u22 Z1087 22),(R Z4871 u78 78),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R u103 Z2024 103),Z5818,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2808 53),Z6886,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4034 u78 78) u120 120),Z7675,(R u68 Z365 68)⟩,⟨Z1311,Z5285,Z1311,Z1311⟩,⟨Z2200,Z6146,Z2200,Z2200⟩,⟨(R u57 Z3014 57),(R Z7066 u52 52),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z609,(R Z4364 u91 91),Z609,Z609⟩,⟨(R u22 Z1517 22),Z5417,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u103 Z2429 103),Z6510,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3376,(R Z7198 u46 46),Z3376,Z3376⟩⟩,⟨⟨Z864,Z4690,Z864,Z864⟩,⟨(R u4 Z1836 4),Z5564,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2634 u52 52),Z6773,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3608,(R Z7367 u95 95),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3677,(R Z7421 u52 52),(R u1 Z14 1)⟩,⟨Z941,(R Z4779 u78 78),Z941,Z941⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5675,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2721 53),(R Z6804 u52 52),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z193 1),Z3866,Z7575,(R u1 Z193 1)⟩,⟨Z1155,(R Z4897 u78 78),Z1155,Z1155⟩,⟨Z2067,Z5846,Z2067,Z2067⟩,⟨(R u57 Z2920 57),(R Z6942 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4230,(R Z7727 u46 46),(R u65 Z430 65)⟩,⟨Z1346,(R Z5313 u91 91),Z1346,Z1346⟩,⟨Z2242,(R Z6278 u46 46),Z2242,Z2242⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7101,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z666,Z4416,Z666,Z666⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5475 u91 91),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6678,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3445,Z7251,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3738,Z7447,(R u65 Z33 65)⟩,⟨(R u68 Z999 68),(R (R Z4804 u78 78) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1961,(R Z5694 u120 120),Z1961,Z1961⟩,⟨(R u117 Z2741 117),Z6834,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3943,(R (R Z7603 u52 52) u95 95),(R (R Z275 u78 78) u86 86)⟩,⟨(R u22 Z1195 22),(R Z5215 u91 91),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R u121 Z2128 121),Z5966,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2940 121),Z6998,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z518 u15 15),Z4288,(R (R Z7764 u46 46) u52 52),(R Z518 u15 15)⟩,⟨(R u60 Z1410 60),Z5354,(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨(R Z2318 u46 46),(R Z6342 u52 52),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3232 u64 64),(R Z7128 u95 95),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u79 Z749 79),Z4596,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1734 u42 42),(R Z5494 u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2498,Z6733,Z2498,Z2498⟩,⟨Z3527,Z7296,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3784,(R Z7475 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4825 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2007 103),(R Z5798 u120 120),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2758 53),Z6863,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z334,(R Z4003 u78 78),(R Z7648 u46 46),Z334⟩,⟨(R u121 Z1280 121),Z5250,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2184 106),Z6078,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7049 u46 46),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4337 u91 91),(R Z7835 u52 52),(R u68 Z574 68)⟩,⟨(R Z1495 u95 95),(R Z5393 u120 120),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u106 Z2385 106),Z6454,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3331,(R Z7167 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4650,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1799,Z5531,Z1799,Z1799⟩,⟨(R Z2581 u52 52),Z6757,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3577,(R Z7341 u52 52),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3830,(R Z7518 u46 46),(R u68 Z164 68)⟩,⟨(R u22 Z1095 22),(R Z4876 u78 78),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u103 Z2028 103),Z5823,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2821 53),(R Z6892 u95 95),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4043 u78 78),(R Z7680 u52 52),(R u68 Z372 68)⟩,⟨Z1319,Z5290,Z1319,Z1319⟩,⟨Z2216,Z6174,Z2216,Z2216⟩,⟨(R u121 Z3039 121),Z7071,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z622 u15 15),(R Z4368 u91 91),(R Z622 u15 15),(R Z622 u15 15)⟩,⟨(R u96 Z1527 96),(R Z5424 u91 91),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u103 (R u79 Z2436 79) 103),Z6545,(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,⟨Z3386,Z7217,Z3386,Z3386⟩⟩,⟨⟨(R u22 Z882 22),Z4706,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R u68 Z1854 68),(R Z5568 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2644,Z6780,Z2644,Z2644⟩,⟨Z3620,(R Z7384 u46 46),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,Z7428,(R u1 Z18 1)⟩,⟨(R Z964 u91 91),(R (R Z4784 u78 78) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1917 117),Z5680,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2726 53),Z6818,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3875,(R Z7584 u46 46),(R u65 Z208 65)⟩,⟨(R Z1176 u95 95),(R Z5193 u91 91),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u57 Z2095 57),Z5855,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2927 57),Z6964,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z446,Z4248,(R Z7736 u95 95),Z446⟩,⟨Z1353,(R Z5320 u91 91),Z1353,Z1353⟩,⟨(R u60 Z2259 60),Z6298,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7108,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z676 u46 46),Z4486,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5480 u91 91),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u128 Z2483 128),(R Z6702 u52 52),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3458,(R Z7260 u95 95),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3756,(R Z7451 u52 52),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z4808 u78 78) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1965,Z5701,Z1965,Z1965⟩,⟨(R u117 Z2745 117),Z6842,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z281,(R Z3986 u78 78),(R Z7630 u52 52),Z281⟩,⟨(R u96 Z1216 96),(R Z5220 u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2169 106),Z5990,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2944 121),(R Z7018 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4298 u120 120),(R (R Z7783 u46 46) u95 95),(R Z543 u91 91)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5358,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2325,Z6362,Z2325,Z2325⟩,⟨Z3237,Z7134,Z3237,Z3237⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z4616,(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨Z1744,(R (R Z5499 u91 91) u120 120),Z1744,Z1744⟩,⟨Z2507,Z6737,Z2507,Z2507⟩,⟨Z3533,Z7302,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3792,(R Z7483 u46 46),(R u4 Z147 4)⟩,⟨(R u117 Z1062 117),(R Z4843 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2011 103),Z5806,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 (R u22 Z2762 22) 53),(R Z6870 u46 46),(R u53 (R u22 Z2762 22) 53),(R u53 (R u22 Z2762 22) 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4020 u78 78),(R (R Z7656 u46 46) u95 95),(R u4 Z341 4)⟩,⟨Z1290,Z5256,Z1290,Z1290⟩,⟨(R u106 Z2188 106),Z6109,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u60 (R u57 Z3000 57) 60),Z7056,(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4343 u91 91),(R (R Z7844 u46 46) u52 52),(R u68 Z583 68)⟩,⟨(R Z1499 u95 95),(R Z5399 u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2401,Z6470,Z2401,Z2401⟩,⟨Z3351,(R Z7184 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z814 1),(R Z4660 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z1808 103),Z5554,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2600,Z6761,Z2600,Z2600⟩,⟨Z3586,(R Z7353 u95 95),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3835,Z7526,(R u68 Z168 68)⟩,⟨(R u22 Z1101 22),(R Z4881 u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2042,(R Z5828 u120 120),Z2042,Z2042⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z6913 u46 46),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z384,(R Z4048 u78 78),Z7691,Z384⟩,⟨Z1328,(R Z5294 u120 120),Z1328,Z1328⟩,⟨Z2223,Z6194,Z2223,Z2223⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),Z7076,(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u79 Z639 79),Z4388,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5429 u91 91),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u103 Z2441 103),(R Z6562 u52 52),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3415,Z7224,Z3415,Z3415⟩⟩,⟨⟨Z899,(R Z4718 u120 120),Z899,Z899⟩,⟨(R u68 Z1862 68),(R Z5573 u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2649,(R Z6784 u95 95),Z2649,Z2649⟩,⟨Z3635,(R (R Z7393 u46 46) u52 52),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,Z7406,(R u1 Z5 1)⟩,⟨(R Z915 u86 86),(R (R Z4769 u78 78) u91 91),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u53 Z1879 53),Z5580,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2665,(R Z6791 u52 52),Z2665,Z2665⟩⟩,⟨⟨(R u68 Z173 68),Z3854,(R Z7553 u46 46),(R u68 Z173 68)⟩,⟨Z1135,(R Z4887 u78 78),Z1135,Z1135⟩,⟨Z2050,Z5837,Z2050,Z2050⟩,⟨(R (R Z2881 u52 52) u64 64),(R Z6923 u95 95),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4198,(R Z7699 u95 95),(R u65 Z415 65)⟩,⟨Z1336,Z5302,Z1336,Z1336⟩,⟨Z2235,Z6222,Z2235,Z2235⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7083,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z654,Z4398,Z654,Z654⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5448 u91 91),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u79 Z2446 79),(R Z6638 u46 46),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3424,Z7235,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3727,(R Z7435 u95 95),(R u65 Z25 65)⟩,⟨Z970,(R Z4792 u78 78),Z970,Z970⟩,⟨(R Z1946 u46 46),Z5686,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2732 53),Z6824,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z225,Z3880,Z7592,Z225⟩,⟨(R Z1181 u95 95),Z5201,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5865 u120 120),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2933 121),(R Z6978 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4266,Z7754,(R u106 Z476 106)⟩,⟨Z1367,Z5332,Z1367,Z1367⟩,⟨(R u106 Z2272 106),(R Z6313 u95 95),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u128 Z3198 128),(R Z7116 u52 52),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u79 Z735 79),Z4506,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1680,(R Z5486 u91 91),Z1680,Z1680⟩,⟨Z2491,Z6721,Z2491,Z2491⟩,⟨Z3475,(R Z7279 u46 46),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3763,Z7462,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4817 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1971,Z5790,Z1971,Z1971⟩,⟨(R u117 Z2751 117),(R Z6850 u95 95),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z310,(R (R Z3991 u78 78) u91 91),Z7640,Z310⟩,⟨(R u57 Z1248 57),Z5228,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2177 106),(R Z6014 u46 46),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u60 (R u57 Z2950 57) 60),(R (R Z7032 u46 46) u52 52),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u4 Z555 4),Z4312,(R (R (R Z7792 u46 46) u52 52) u95 95),(R u4 Z555 4)⟩,⟨Z1470,Z5385,Z1470,Z1470⟩,⟨Z2346,(R Z6416 u95 95),Z2346,Z2346⟩,⟨(R u128 (R u96 Z3300 96) 128),(R (R Z7141 u46 46) u95 95),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨Z773,(R Z4634 u120 120),Z773,Z773⟩,⟨Z1761,(R Z5508 u91 91),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6743,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3543,(R Z7323 u95 95),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3808,Z7507,(R u4 Z156 4)⟩,⟨(R Z1070 u86 86),(R Z4868 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u103 Z2021 103),(R Z5813 u120 120),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2805 u86 86) u120 120),(R Z6878 u46 46),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4027 u78 78),(R Z7665 u52 52),(R u4 Z352 4)⟩,⟨Z1302,(R Z5281 u120 120),Z1302,Z1302⟩,⟨Z2195,Z6126,Z2195,Z2195⟩,⟨(R u57 Z3011 57),Z7063,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4354 u91 91) u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u22 Z1508 22),Z5411,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R (R Z2425 u15 15) u39 39),(R Z6486 u52 52),(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨Z3359,(R Z7193 u95 95),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z851 65),Z4672,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1827 4),Z5560,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2610,Z6768,Z2610,Z2610⟩,⟨Z3595,(R Z7364 u95 95),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3672,(R Z7414 u95 95),(R u1 Z11 1)⟩,⟨Z926,(R Z4776 u78 78),Z926,Z926⟩,⟨(R u117 Z1903 117),Z5672,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2716 u124 124),Z6801,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u1 Z180 1),Z3861,Z7568,(R u1 Z180 1)⟩,⟨Z1146,(R Z4893 u78 78),Z1146,Z1146⟩,⟨(R u103 Z2060 103),Z5842,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 Z2916 57),Z6939,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4222,(R Z7719 u46 46),(R u65 Z424 65)⟩,⟨Z1340,(R Z5308 u120 120),Z1340,Z1340⟩,⟨Z2239,Z6246,Z2239,Z2239⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7091 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z660,(R Z4406 u120 120),Z660,Z660⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5453 u91 91),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2461,Z6662,Z2461,Z2461⟩,⟨Z3430,Z7243,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R Z7442 u52 52),(R u65 Z30 65)⟩,⟨(R u4 Z982 4),(R Z4798 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1951,Z5691,Z1951,Z1951⟩,⟨(R u117 Z2738 117),Z6829,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u22 Z244 22),Z3884,(R Z7600 u95 95),(R u22 Z244 22)⟩,⟨(R u22 Z1186 22),(R Z5210 u91 91),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R u121 Z2123 121),Z5954,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2937 121),(R Z6992 u95 95),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4285,Z7760,(R Z514 u15 15)⟩,⟨(R u60 Z1403 60),(R Z5336 u120 120),(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨Z2295,Z6330,Z2295,Z2295⟩,⟨Z3211,Z7123,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z742 79),Z4512,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1706,(R (R Z5490 u91 91) u120 120),Z1706,Z1706⟩,⟨Z2495,(R Z6727 u46 46),Z2495,Z2495⟩,⟨Z3501,(R Z7290 u52 52),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3780,(R Z7470 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 (R u22 Z1030 22) 53),(R Z4821 u78 78),(R u53 (R u22 Z1030 22) 53),(R u53 (R u22 Z1030 22) 53)⟩,⟨Z1975,Z5795,Z1975,Z1975⟩,⟨(R u53 Z2755 53),(R (R Z6854 u52 52) u95 95),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),(R Z3996 u78 78),Z7645,(R u103 (R u79 Z322 79) 103)⟩,⟨(R u121 Z1270 121),Z5233,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2181 106),Z6042,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2977 121),Z7046,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4322 u91 91),(R Z7823 u46 46),(R u4 Z563 4)⟩,⟨Z1479,Z5390,Z1479,Z1479⟩,⟨(R u106 Z2379 106),Z6449,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3319,(R Z7159 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4644,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1789,Z5527,Z1789,Z1789⟩,⟨Z2560,Z6752,Z2560,Z2560⟩,⟨Z3570,(R Z7334 u95 95),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3827,Z7512,(R u68 Z161 68)⟩,⟨(R u22 Z1088 22),(R (R Z4872 u78 78) u120 120),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u103 Z2025 103),(R Z5819 u120 120),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2810 53),Z6887,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4036 u78 78) u120 120),(R Z7676 u52 52),(R u68 Z366 68)⟩,⟨Z1313,Z5286,Z1313,Z1313⟩,⟨Z2207,Z6150,Z2207,Z2207⟩,⟨(R u57 Z3015 57),Z7068,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z618,(R Z4365 u91 91),Z618,Z618⟩,⟨(R u22 Z1518 22),(R Z5419 u91 91),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u79 Z2431 79),Z6514,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3382,(R Z7200 u52 52),Z3382,Z3382⟩⟩,⟨⟨(R u22 Z869 22),(R Z4694 u120 120),(R u22 Z869 22),(R u22 Z869 22)⟩,⟨(R u68 Z1848 68),Z5565,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2635 u52 52),Z6774,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3609,(R (R Z7368 u52 52) u95 95),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3679,Z7423,(R u1 Z15 1)⟩,⟨Z944,(R (R Z4780 u78 78) u120 120),Z944,Z944⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5676 u120 120),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2722 53),(R Z6809 u95 95),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3868,(R Z7576 u52 52),(R u65 Z202 65)⟩,⟨Z1161,(R (R Z4899 u78 78) u120 120),Z1161,Z1161⟩,⟨Z2071,(R Z5848 u120 120),Z2071,Z2071⟩,⟨(R u57 Z2921 57),(R Z6944 u52 52),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4234,(R (R Z7728 u46 46) u52 52),(R u65 Z431 65)⟩,⟨Z1347,(R Z5315 u91 91),Z1347,Z1347⟩,⟨Z2247,(R Z6280 u46 46),Z2247,Z2247⟩,⟨Z3158,(R Z7103 u46 46),Z3158,Z3158⟩⟩,⟨⟨Z669,Z4420,Z669,Z669⟩,⟨(R u96 Z1649 96),(R Z5476 u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6682 u52 52),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3446,(R Z7253 u46 46),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,Z7448,(R u65 Z34 65)⟩,⟨(R u68 Z1002 68),(R (R Z4805 u78 78) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1962,Z5697,Z1962,Z1962⟩,⟨(R u117 Z2742 117),(R Z6835 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z277 u86 86),(R Z3959 u120 120),(R Z7623 u46 46),(R Z277 u86 86)⟩,⟨(R u22 Z1198 22),(R Z5216 u91 91),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R u106 Z2164 106),Z5970,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2941 121),(R Z6999 u52 52),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z520 79),Z4290,(R Z7766 u52 52),(R u79 Z520 79)⟩,⟨(R Z1415 u32 32),Z5355,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2319 u46 46),Z6350,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3233 u64 64),Z7131,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4598,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R Z1736 u42 42),(R (R Z5495 u91 91) u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u128 Z2499 128),Z6734,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3528,Z7297,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3786,(R Z7477 u52 52),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1039 53),(R Z4840 u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u103 Z2008 103),Z5800,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2759 53),Z6864,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4004 u78 78),Z7649,(R u4 Z335 4)⟩,⟨(R Z1282 u91 91),Z5251,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2185 106),(R Z6086 u46 46),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z2981 121),(R Z7051 u52 52),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4338 u91 91),(R Z7837 u46 46),(R u68 Z577 68)⟩,⟨(R Z1496 u95 95),Z5395,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u106 Z2386 106),Z6455,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3337,(R (R Z7168 u46 46) u52 52),Z3337,Z3337⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4654,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u103 Z1802 103),Z5551,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R Z2582 u52 52),Z6758,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3579,(R Z7344 u95 95),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3831,(R Z7520 u52 52),(R u68 Z165 68)⟩,⟨(R u22 Z1098 22),(R Z4877 u78 78),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u103 Z2029 103),(R Z5824 u120 120),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2843 117),Z6896,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4044 u78 78),(R Z7682 u46 46),(R u68 Z373 68)⟩,⟨Z1320,Z5291,Z1320,Z1320⟩,⟨Z2220,Z6182,Z2220,Z2220⟩,⟨(R (R Z3050 u91 91) u124 124),Z7072,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R Z623 u15 15),Z4374,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u96 Z1530 96),(R Z5425 u91 91),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u79 Z2437 79),Z6550,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3390,Z7220,Z3390,Z3390⟩⟩,⟨⟨Z888,Z4708,Z888,Z888⟩,⟨(R u68 Z1857 68),Z5570,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2645,Z6781,Z2645,Z2645⟩,⟨Z3625,(R Z7388 u46 46),Z3625,Z3625⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,Z7429,(R u65 Z20 65)⟩,⟨Z966,(R Z4785 u78 78),Z966,Z966⟩,⟨Z1924,Z5681,Z1924,Z1924⟩,⟨(R u53 Z2727 53),Z6819,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3876,Z7585,(R u65 Z212 65)⟩,⟨(R Z1177 u95 95),Z5194,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u57 Z2097 57),(R Z5858 u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2928 57),Z6966,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z461,Z4250,(R (R Z7737 u46 46) u95 95),Z461⟩,⟨Z1358,(R Z5325 u91 91),Z1358,Z1358⟩,⟨(R u60 Z2261 60),Z6302,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7109 u95 95),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z677 u46 46),Z4488,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5481 u91 91),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2485,Z6713,Z2485,Z2485⟩,⟨Z3469,(R (R Z7261 u46 46) u95 95),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3758,(R Z7455 u95 95),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1010 68),(R (R (R Z4809 u78 78) u91 91) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1966,(R Z5703 u120 120),Z1966,Z1966⟩,⟨(R u117 Z2747 117),Z6843,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R Z3987 u78 78),Z7633,(R (R Z303 u15 15) u39 39)⟩,⟨(R (R Z1231 u86 86) u120 120),(R Z5221 u91 91),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R u106 Z2173 106),(R Z5993 u95 95),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2945 121),(R Z7023 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z546,(R Z4299 u120 120),(R (R Z7785 u52 52) u95 95),Z546⟩,⟨Z1447,(R Z5359 u120 120),Z1447,Z1447⟩,⟨Z2330,Z6390,Z2330,Z2330⟩,⟨(R u128 Z3242 128),(R Z7135 u52 52),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z4620,(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R u106 Z1746 106),(R Z5501 u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6738,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3534,(R Z7303 u46 46),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3801,(R (R Z7484 u46 46) u52 52),(R u4 Z152 4)⟩,⟨(R u117 Z1064 117),(R Z4844 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2012 103),(R Z5807 u120 120),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 (R u22 Z2763 22) 53),(R Z6872 u52 52),(R u53 (R u22 Z2763 22) 53),(R u53 (R u22 Z2763 22) 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4021 u78 78),(R Z7657 u95 95),(R u4 Z345 4)⟩,⟨Z1291,Z5257,Z1291,Z1291⟩,⟨Z2189,Z6110,Z2189,Z2189⟩,⟨(R u60 (R u57 Z3001 57) 60),Z7057,(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4344 u91 91),(R Z7846 u52 52),(R u68 Z586 68)⟩,⟨Z1500,Z5401,Z1500,Z1500⟩,⟨Z2402,Z6474,Z2402,Z2402⟩,⟨Z3352,Z7188,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z840 65),Z4665,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1815,(R Z5555 u120 120),Z1815,Z1815⟩,⟨Z2601,(R Z6762 u52 52),Z2601,Z2601⟩,⟨Z3589,Z7356,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3837,(R Z7527 u46 46),(R u68 Z169 68)⟩,⟨Z1129,(R Z4882 u78 78),Z1129,Z1129⟩,⟨Z2044,Z5830,Z2044,Z2044⟩,⟨(R u117 Z2847 117),Z6914,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z387,Z4190,Z7692,Z387⟩,⟨Z1329,Z5296,Z1329,Z1329⟩,⟨Z2224,Z6206,Z2224,Z2224⟩,⟨(R (R u60 Z3075 60) u64 64),Z7077,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u79 Z640 79),Z4390,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1564,(R Z5430 u91 91),Z1564,Z1564⟩,⟨(R u103 (R u79 Z2442 79) 103),(R Z6589 u95 95),(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨Z3417,(R Z7225 u52 52),Z3417,Z3417⟩⟩,⟨⟨Z905,(R Z4720 u120 120),Z905,Z905⟩,⟨(R u68 Z1863 68),Z5575,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2660,Z6787,Z2660,Z2660⟩,⟨Z3637,Z7398,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3647,(R Z7407 u46 46),(R u1 Z7 1)⟩,⟨(R Z916 u86 86),(R Z4770 u78 78),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u53 Z1888 53),(R Z5582 u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R (R Z2713 u120 120) u124 124),Z6795,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z174 68),Z3858,(R Z7555 u52 52),(R u68 Z174 68)⟩,⟨Z1137,(R Z4888 u78 78),Z1137,Z1137⟩,⟨(R Z2052 u39 39),Z5838,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z2883 u64 64),(R Z6928 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4200,(R (R Z7701 u46 46) u95 95),(R u65 Z418 65)⟩,⟨Z1337,(R Z5303 u120 120),Z1337,Z1337⟩,⟨Z2236,Z6224,Z2236,Z2236⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7086 u95 95),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z655,Z4400,Z655,Z655⟩,⟨(R (R Z1576 u15 15) u32 32),(R Z5449 u91 91),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R u103 (R u79 Z2447 79) 103),Z6642,(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,⟨Z3425,(R Z7236 u52 52),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3729,Z7438,(R u65 Z27 65)⟩,⟨(R u4 Z973 4),(R Z4794 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1948 u46 46),Z5687,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2735 53),(R Z6825 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z228,Z3881,(R Z7593 u46 46),Z228⟩,⟨Z1182,(R Z5204 u120 120),Z1182,Z1182⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5868,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2934 121),Z6979,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4268,(R Z7755 u46 46),(R u106 Z482 106)⟩,⟨Z1394,Z5333,Z1394,Z1394⟩,⟨Z2275,Z6322,Z2275,Z2275⟩,⟨(R u128 Z3199 128),Z7118,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u79 Z736 79),Z4509,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u65 Z1689 65),(R Z5487 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u128 Z2492 128),(R Z6722 u95 95),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3493,(R Z7281 u52 52),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3775,Z7463,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1018,(R Z4818 u78 78),Z1018,Z1018⟩,⟨Z1972,Z5791,Z1972,Z1972⟩,⟨(R u117 Z2752 117),(R Z6851 u95 95),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u79 Z315 79),(R (R Z3992 u78 78) u91 91),(R Z7641 u52 52),(R u79 Z315 79)⟩,⟨(R u57 Z1253 57),Z5229,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u106 Z2178 106),(R Z6016 u46 46),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2951 57),(R Z7034 u52 52),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4314 u91 91),(R Z7806 u52 52),(R u4 Z557 4)⟩,⟨Z1471,(R Z5386 u120 120),Z1471,Z1471⟩,⟨Z2347,Z6422,Z2347,Z2347⟩,⟨(R u128 (R u96 Z3306 96) 128),(R Z7142 u95 95),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4635 u120 120),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1765,Z5523,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6744 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3550,(R Z7328 u46 46),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3809,(R Z7508 u46 46),(R u4 Z157 4)⟩,⟨(R u22 Z1081 22),(R Z4869 u78 78),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u103 Z2022 103),Z5816,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2806,(R (R Z6879 u46 46) u52 52),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z353 4),(R Z4028 u78 78),Z7667,(R u4 Z353 4)⟩,⟨Z1305,Z5283,Z1305,Z1305⟩,⟨Z2196,Z6129,Z2196,Z2196⟩,⟨(R u57 Z3012 57),(R Z7064 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z595,(R (R Z4356 u91 91) u120 120),Z595,Z595⟩,⟨(R u22 Z1509 22),(R Z5413 u120 120),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R (R Z2426 u15 15) u39 39),Z6493,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3373,Z7196,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z854 65),(R Z4678 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1831 4),Z5561,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2611,Z6769,Z2611,Z2611⟩,⟨Z3596,(R Z7365 u95 95),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3674,Z7418,(R u1 Z12 1)⟩,⟨Z935,(R Z4777 u78 78),Z935,Z935⟩,⟨(R u117 Z1905 117),Z5673,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z6802 u46 46),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z186 1),Z3862,(R Z7569 u95 95),(R u1 Z186 1)⟩,⟨Z1148,(R (R Z4894 u78 78) u120 120),Z1148,Z1148⟩,⟨(R u103 Z2061 103),(R Z5843 u120 120),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u57 Z2917 57),Z6940,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4224,(R Z7721 u52 52),(R u65 Z427 65)⟩,⟨Z1342,(R Z5309 u120 120),Z1342,Z1342⟩,⟨Z2240,Z6253,Z2240,Z2240⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7098 u95 95),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z663,(R Z4408 u120 120),Z663,Z663⟩,⟨(R u96 Z1646 96),(R Z5473 u91 91),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2463,(R Z6666 u52 52),Z2463,Z2463⟩,⟨Z3441,(R Z7244 u46 46),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R Z7444 u95 95),(R u65 Z31 65)⟩,⟨(R u4 Z984 4),(R (R Z4799 u78 78) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1954,Z5692,Z1954,Z1954⟩,⟨(R u117 Z2739 117),(R Z6830 u95 95),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u22 Z248 22),Z3885,(R (R Z7601 u46 46) u95 95),(R u22 Z248 22)⟩,⟨Z1189,(R Z5213 u91 91),Z1189,Z1189⟩,⟨(R u121 Z2125 121),Z5958,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2938 121),Z6995,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4286,(R Z7761 u52 52),(R Z515 u15 15)⟩,⟨(R u60 Z1404 60),Z5338,(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨Z2313,(R Z6334 u46 46),Z2313,Z2313⟩,⟨Z3230,(R Z7124 u46 46),Z3230,Z3230⟩⟩,⟨⟨(R u79 Z744 79),Z4590,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1712,(R Z5492 u91 91),Z1712,Z1712⟩,⟨(R u128 Z2496 128),Z6731,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3503,Z7294,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3782,(R Z7472 u52 52),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 (R u22 Z1032 22) 53),(R (R Z4822 u78 78) u120 120),(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨Z1976,Z5796,Z1976,Z1976⟩,⟨(R u53 Z2756 53),(R Z6859 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u103 Z323 103),(R Z4001 u78 78),Z7646,(R u103 Z323 103)⟩,⟨(R u121 Z1271 121),Z5234,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2182 106),Z6054,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7047,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4323 u91 91),(R Z7833 u46 46),(R u4 Z564 4)⟩,⟨Z1481,Z5391,Z1481,Z1481⟩,⟨(R u106 Z2380 106),Z6450,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3321,(R Z7161 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4645,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R Z1790 u39 39),(R Z5528 u120 120),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2579,Z6754,Z2579,Z2579⟩,⟨Z3574,Z7337,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3828,(R Z7513 u95 95),(R u68 Z162 68)⟩,⟨(R u22 Z1090 22),(R Z4874 u78 78),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R u103 Z2026 103),Z5821,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2817 53),Z6888,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4041 u78 78),(R Z7678 u46 46),(R u68 Z367 68)⟩,⟨Z1316,Z5287,Z1316,Z1316⟩,⟨Z2210,(R Z6154 u46 46),Z2210,Z2210⟩,⟨(R u121 Z3036 121),Z7069,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z619,(R Z4366 u91 91),Z619,Z619⟩,⟨Z1519,(R Z5422 u91 91),Z1519,Z1519⟩,⟨(R u103 Z2432 103),(R Z6526 u52 52),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3384,Z7209,Z3384,Z3384⟩⟩,⟨⟨(R u22 Z877 22),(R Z4696 u120 120),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R u68 Z1851 68),Z5566,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2637 u52 52),(R Z6775 u46 46),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3610,(R Z7373 u46 46),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,Z7424,(R u1 Z16 1)⟩,⟨Z950,(R Z4782 u78 78),Z950,Z950⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5678,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2724 53),Z6812,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3873,Z7578,(R u65 Z206 65)⟩,⟨Z1167,(R (R Z4900 u78 78) u120 120),Z1167,Z1167⟩,⟨(R Z2082 u120 120),(R Z5849 u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2922 57),Z6949,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z436,(R Z4238 u120 120),(R Z7730 u52 52),Z436⟩,⟨Z1349,(R Z5318 u91 91),Z1349,Z1349⟩,⟨(R u60 Z2248 60),(R Z6286 u52 52),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7105 u52 52),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z674 u46 46),Z4478,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5477 u91 91) u120 120),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6690 u46 46),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3451,Z7254,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3741,(R Z7449 u46 46),Z35⟩,⟨(R u68 Z1004 68),(R (R Z4806 u78 78) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1963,(R Z5698 u120 120),Z1963,Z1963⟩,⟨(R u117 Z2743 117),(R Z6837 u52 52),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z3982 u78 78),Z7624,(R (R Z279 u78 78) u86 86)⟩,⟨(R Z1207 u32 32),(R Z5217 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2166 106),Z5982,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2942 121),(R Z7006 u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z526 79),Z4294,(R Z7771 u95 95),(R u79 Z526 79)⟩,⟨(R u96 Z1431 96),Z5356,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2320 u46 46),Z6354,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3234 u64 64),Z7132,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4606 u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1738 u42 42),(R Z5497 u91 91),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u128 Z2500 128),Z6735,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3530,(R Z7298 u95 95),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3787,(R Z7479 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1041 53),(R Z4841 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u103 Z2009 103),Z5801,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 (R u22 Z2760 22) 53),(R Z6865 u46 46),(R u53 (R u22 Z2760 22) 53),(R u53 (R u22 Z2760 22) 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4016 u78 78),(R Z7650 u52 52),(R u4 Z339 4)⟩,⟨Z1288,Z5252,Z1288,Z1288⟩,⟨(R u106 Z2186 106),(R Z6094 u52 52),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7053,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4341 u91 91),(R (R Z7838 u46 46) u52 52),(R u68 Z580 68)⟩,⟨(R Z1497 u95 95),Z5396,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u106 Z2391 106),Z6456,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3339,(R Z7170 u52 52),Z3339,Z3339⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4656,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u103 Z1803 103),Z5552,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2598,Z6759,Z2598,Z2598⟩,⟨Z3581,(R Z7349 u46 46),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3832,(R Z7522 u95 95),(R u68 Z166 68)⟩,⟨(R u22 Z1099 22),(R Z4878 u78 78),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2030,Z5826,Z2030,Z2030⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6897 u46 46),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4045 u78 78),(R Z7685 u52 52),(R u68 Z378 68)⟩,⟨Z1322,Z5292,Z1322,Z1322⟩,⟨Z2221,Z6186,Z2221,Z2221⟩,⟨(R u60 Z3062 60),(R Z7073 u95 95),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u79 Z637 79),Z4376,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1533,(R Z5426 u91 91),Z1533,Z1533⟩,⟨(R u103 Z2438 103),(R Z6556 u46 46),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3412,Z7221,Z3412,Z3412⟩⟩,⟨⟨Z892,(R Z4714 u120 120),Z892,Z892⟩,⟨(R u68 Z1859 68),Z5571,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2647,Z6782,Z2647,Z2647⟩,⟨Z3632,(R Z7390 u52 52),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R Z7430 u46 46),(R u65 Z21 65)⟩,⟨(R Z967 u91 91),(R Z4787 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1925,Z5682,Z1925,Z1925⟩,⟨(R u53 Z2728 53),(R Z6820 u95 95),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3877,(R Z7586 u52 52),(R u65 Z214 65)⟩,⟨Z1178,Z5196,Z1178,Z1178⟩,⟨(R u57 Z2100 57),(R Z5859 u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2929 57),Z6968,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4252,(R Z7738 u95 95),(R Z462 u42 42)⟩,⟨Z1363,(R Z5326 u91 91),Z1363,Z1363⟩,⟨(R Z2264 u42 42),Z6305,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3183 u46 46),Z7111,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z678 u46 46),Z4490,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1659,(R Z5482 u91 91),Z1659,Z1659⟩,⟨(R u128 Z2486 128),Z6716,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3470,Z7267,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3759,(R Z7456 u95 95),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z4811 u78 78) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1967,(R Z5704 u120 120),Z1967,Z1967⟩,⟨(R u117 Z2748 117),(R Z6844 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z304 u39 39),(R Z3988 u78 78),(R Z7634 u95 95),(R Z304 u39 39)⟩,⟨Z1235,Z5223,Z1235,Z1235⟩,⟨(R u106 Z2174 106),Z6002,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2946,(R Z7025 u52 52),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z548 4),(R Z4300 u120 120),(R (R Z7787 u46 46) u95 95),(R u4 Z548 4)⟩,⟨Z1450,Z5362,Z1450,Z1450⟩,⟨Z2342,(R Z6394 u52 52),Z2342,Z2342⟩,⟨(R Z3263 u95 95),(R Z7138 u95 95),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4622,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u106 Z1749 106),(R Z5502 u91 91),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6739 u95 95),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3536,(R Z7316 u46 46),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3803,(R Z7492 u95 95),(R u4 Z153 4)⟩,⟨(R u117 Z1065 117),(R (R Z4845 u78 78) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2013 103),Z5809,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2784 117),(R Z6874 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4023 u78 78),(R (R Z7658 u52 52) u95 95),(R u4 Z346 4)⟩,⟨Z1294,Z5277,Z1294,Z1294⟩,⟨Z2190,Z6114,Z2190,Z2190⟩,⟨(R u60 (R u57 Z3002 57) 60),Z7058,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4346 u91 91),(R (R Z7849 u46 46) u52 52),(R u68 Z587 68)⟩,⟨(R u22 Z1505 22),Z5402,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2404,(R Z6478 u46 46),Z2404,Z2404⟩,⟨Z3353,Z7189,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z843 65),Z4666,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z5557,Z1818,Z1818⟩,⟨Z2602,Z6764,Z2602,Z2602⟩,⟨Z3591,Z7357,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3839,Z7528,(R u68 Z170 68)⟩,⟨Z1130,(R Z4883 u78 78),Z1130,Z1130⟩,⟨Z2045,Z5831,Z2045,Z2045⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6919,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4194 u91 91),(R Z7693 u46 46),(R u1 Z389 1)⟩,⟨Z1331,Z5297,Z1331,Z1331⟩,⟨Z2225,Z6210,Z2225,Z2225⟩,⟨(R u60 (R Z3076 u52 52) 60),(R Z7078 u46 46),(R u60 (R Z3076 u52 52) 60),(R u60 (R Z3076 u52 52) 60)⟩⟩,⟨⟨(R u79 Z641 79),Z4392,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1566,(R Z5445 u91 91),Z1566,Z1566⟩,⟨(R u79 Z2443 79),(R (R Z6594 u52 52) u95 95),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3418,Z7228,Z3418,Z3418⟩⟩,⟨⟨(R Z911 u86 86),Z4730,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u68 Z1864 68),Z5576,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2661,Z6788,Z2661,Z2661⟩,⟨Z3641,Z7399,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3651,(R Z7409 u52 52),(R u1 Z8 1)⟩,⟨Z917,(R Z4772 u78 78),Z917,Z917⟩,⟨(R u53 Z1891 53),(R Z5583 u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R (R Z2714 u120 120) u124 124),Z6796,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨Z175,Z3859,(R Z7557 u46 46),Z175⟩,⟨Z1140,(R (R Z4890 u78 78) u120 120),Z1140,Z1140⟩,⟨(R u103 Z2057 103),(R Z5839 u120 120),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R (R Z2885 u52 52) u64 64),Z6933,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4206,(R Z7702 u95 95),(R u65 Z421 65)⟩,⟨Z1338,Z5305,Z1338,Z1338⟩,⟨Z2237,(R Z6226 u52 52),Z2237,Z2237⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7087,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z657,Z4402,Z657,Z657⟩,⟨(R (R Z1578 u15 15) u32 32),(R (R Z5450 u91 91) u120 120),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2454,(R Z6646 u52 52),Z2454,Z2454⟩,⟨Z3427,Z7238,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3730,Z7439,(R u65 Z28 65)⟩,⟨(R u4 Z976 4),(R (R Z4795 u78 78) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1949 u46 46),Z5688,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2736 53),Z6826,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u22 Z242 22),Z3882,Z7594,(R u22 Z242 22)⟩,⟨(R u22 Z1183 22),Z5206,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5871 u120 120),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2935 121),(R Z6980 u52 52),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4278,(R Z7757 u52 52),(R Z487 u78 78)⟩,⟨Z1396,Z5334,Z1396,Z1396⟩,⟨(R u106 Z2281 106),Z6326,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u128 Z3200 128),(R Z7119 u95 95),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R u79 Z738 79),Z4510,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u65 Z1692 65),(R Z5488 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2493,Z6725,Z2493,Z2493⟩,⟨Z3495,(R Z7283 u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3776,(R Z7464 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,(R Z4819 u78 78),Z1023,Z1023⟩,⟨Z1973,(R Z5792 u120 120),Z1973,Z1973⟩,⟨Z2753,(R (R Z6852 u46 46) u95 95),Z2753,Z2753⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),(R Z3993 u78 78),(R Z7643 u95 95),(R u103 (R u79 Z316 79) 103)⟩,⟨(R u57 Z1254 57),Z5230,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u106 Z2179 106),Z6018,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z2953 57),Z7038,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4316 u91 91),(R Z7810 u52 52),(R u4 Z560 4)⟩,⟨Z1472,Z5388,Z1472,Z1472⟩,⟨(R u106 Z2375 106),Z6430,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),(R (R Z7143 u52 52) u95 95),(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨(R Z780 u15 15),(R Z4636 u120 120),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R Z1787 u39 39),Z5524,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6745,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3566,Z7329,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3823,Z7509,(R u4 Z158 4)⟩,⟨(R u22 Z1082 22),(R Z4870 u78 78),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u103 Z2023 103),Z5817,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2807 53),(R Z6881 u52 52),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4032 u78 78),(R Z7674 u46 46),(R u68 Z361 68)⟩,⟨Z1310,Z5284,Z1310,Z1310⟩,⟨Z2198,Z6130,Z2198,Z2198⟩,⟨(R u57 Z3013 57),Z7065,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z599,(R Z4362 u91 91),Z599,Z599⟩,⟨Z1510,(R Z5414 u120 120),Z1510,Z1510⟩,⟨Z2428,Z6494,Z2428,Z2428⟩,⟨Z3375,Z7197,Z3375,Z3375⟩⟩,⟨⟨Z859,Z4686,Z859,Z859⟩,⟨(R u4 Z1833 4),(R Z5562 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2613,(R Z6770 u95 95),Z2613,Z2613⟩,⟨Z3606,(R (R Z7366 u46 46) u95 95),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3675,(R Z7419 u46 46),(R u1 Z13 1)⟩,⟨Z938,(R Z4778 u78 78),Z938,Z938⟩,⟨(R u117 Z1907 117),Z5674,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R (R Z2718 u120 120) u124 124),Z6803,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z192 1),Z3863,(R Z7574 u46 46),(R u1 Z192 1)⟩,⟨Z1151,(R Z4896 u78 78),Z1151,Z1151⟩,⟨(R u103 Z2065 103),Z5845,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u57 Z2918 57),Z6941,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4227,(R Z7723 u46 46),(R u65 Z428 65)⟩,⟨Z1343,Z5312,Z1343,Z1343⟩,⟨Z2241,Z6254,Z2241,Z2241⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7100,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z664,Z4414,Z664,Z664⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5474 u91 91),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2472,(R Z6674 u46 46),Z2472,Z2472⟩,⟨Z3443,(R Z7248 u95 95),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,Z7445,(R u65 Z32 65)⟩,⟨(R u4 Z987 4),(R (R Z4801 u78 78) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1959,Z5693,Z1959,Z1959⟩,⟨(R u117 Z2740 117),Z6833,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z250,Z3886,(R Z7602 u95 95),Z250⟩,⟨Z1192,(R Z5214 u91 91),Z1192,Z1192⟩,⟨(R u121 Z2126 121),Z5962,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2939 121),(R Z6997 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z517,Z4287,(R Z7763 u46 46),Z517⟩,⟨(R u60 Z1409 60),Z5339,(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨(R Z2316 u46 46),(R Z6336 u46 46),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3231,(R Z7126 u52 52),Z3231,Z3231⟩⟩,⟨⟨(R u79 Z746 79),Z4594,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1724,(R Z5493 u91 91),Z1724,Z1724⟩,⟨(R u128 Z2497 128),Z6732,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3505,Z7295,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3783,Z7474,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1036 53),(R Z4824 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u103 Z2004 103),Z5797,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 (R u22 Z2757 22) 53),(R Z6861 u52 52),(R u53 (R u22 Z2757 22) 53),(R u53 (R u22 Z2757 22) 53)⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),(R Z4002 u78 78),Z7647,(R u103 (R u79 Z327 79) 103)⟩,⟨(R u121 Z1279 121),Z5249,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2183 106),Z6074,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2979 121),Z7048,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4334 u91 91),Z7834,(R u4 Z566 4)⟩,⟨Z1490,Z5392,Z1490,Z1490⟩,⟨Z2382,Z6453,Z2382,Z2382⟩,⟨Z3323,(R Z7163 u46 46),Z3323,Z3323⟩⟩,⟨⟨(R Z784 u32 32),Z4648,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u103 Z1796 103),Z5530,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2580,(R Z6755 u95 95),Z2580,Z2580⟩,⟨Z3575,(R Z7339 u46 46),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3829,Z7516,(R u68 Z163 68)⟩,⟨(R u22 Z1093 22),(R Z4875 u78 78),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u103 Z2027 103),Z5822,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2819 53),Z6890,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4042 u78 78),Z7679,(R u68 Z371 68)⟩,⟨Z1317,(R Z5288 u120 120),Z1317,Z1317⟩,⟨Z2212,(R Z6162 u52 52),Z2212,Z2212⟩,⟨(R u121 Z3037 121),Z7070,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4367 u91 91),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u22 Z1520 22),(R Z5423 u91 91),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u79 Z2434 79),Z6537,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3385,Z7212,Z3385,Z3385⟩⟩,⟨⟨Z879,Z4702,Z879,Z879⟩,⟨(R u68 Z1853 68),Z5567,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2639,(R Z6777 u52 52),Z2639,Z2639⟩,⟨Z3613,(R Z7379 u46 46),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3696,(R Z7425 u95 95),(R u1 Z17 1)⟩,⟨Z956,(R Z4783 u78 78),Z956,Z956⟩,⟨(R u117 Z1914 117),Z5679,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2725 53),(R Z6814 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3874,Z7582,(R u65 Z207 65)⟩,⟨Z1174,(R Z4903 u78 78),Z1174,Z1174⟩,⟨Z2083,Z5852,Z2083,Z2083⟩,⟨(R u57 Z2926 57),Z6961,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z440,Z4246,(R Z7735 u95 95),Z440⟩,⟨Z1352,(R Z5319 u91 91),Z1352,Z1352⟩,⟨(R u60 Z2252 60),Z6294,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R Z3180 u64 64),Z7107,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z675 u46 46),Z4482,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5479 u91 91),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6694 u46 46) u52 52),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3456,(R Z7259 u95 95),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3750,Z7450,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z4807 u78 78) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1964,Z5700,Z1964,Z1964⟩,⟨(R u117 Z2744 117),(R Z6839 u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z3984 u78 78),(R Z7627 u46 46),(R (R Z280 u78 78) u86 86)⟩,⟨(R u96 Z1213 96),(R (R Z5218 u91 91) u120 120),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2167 106),Z5989,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2943 121),(R Z7012 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4297 u120 120),(R (R Z7778 u46 46) u95 95),(R u79 Z532 79)⟩,⟨(R u96 Z1432 96),Z5357,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2321,Z6358,Z2321,Z2321⟩,⟨(R Z3235 u64 64),(R Z7133 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z4614,(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u106 Z1743 106),(R Z5498 u91 91),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2502,Z6736,Z2502,Z2502⟩,⟨Z3531,Z7301,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3789,(R Z7481 u52 52),(R u4 Z144 4)⟩,⟨(R u53 Z1043 53),(R Z4842 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2010 103),(R Z5803 u120 120),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2761 53),Z6869,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4017 u78 78),(R Z7654 u95 95),(R u4 Z340 4)⟩,⟨Z1289,(R Z5254 u120 120),Z1289,Z1289⟩,⟨(R u106 Z2187 106),Z6106,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2999,Z7055,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z581 68),(R Z4342 u91 91),(R Z7843 u46 46),(R u68 Z581 68)⟩,⟨Z1498,Z5398,Z1498,Z1498⟩,⟨(R Z2398 u78 78),Z6466,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3341,(R Z7179 u95 95),Z3341,Z3341⟩⟩,⟨⟨Z811,(R Z4658 u120 120),Z811,Z811⟩,⟨Z1805,Z5553,Z1805,Z1805⟩,⟨Z2599,(R Z6760 u46 46),Z2599,Z2599⟩,⟨Z3583,Z7350,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3833,Z7525,(R u68 Z167 68)⟩,⟨(R u22 Z1100 22),(R (R Z4879 u78 78) u120 120),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2041,Z5827,Z2041,Z2041⟩,⟨(R u117 Z2845 117),Z6902,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4047 u78 78),(R Z7688 u95 95),(R u68 Z379 68)⟩,⟨Z1326,Z5293,Z1326,Z1326⟩,⟨Z2222,Z6190,Z2222,Z2222⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),Z7075,(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u79 Z638 79),Z4386,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u96 Z1539 96),(R (R Z5427 u91 91) u120 120),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u79 Z2440 79),Z6558,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3413,(R Z7223 u46 46),Z3413,Z3413⟩⟩,⟨⟨Z894,(R Z4716 u120 120),Z894,Z894⟩,⟨(R u68 Z1860 68),Z5572,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2648,Z6783,Z2648,Z2648⟩,⟨Z3633,(R Z7392 u46 46),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3725,(R Z7432 u52 52),(R u65 Z22 65)⟩,⟨(R Z968 u91 91),(R Z4790 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1937,(R Z5683 u120 120),Z1937,Z1937⟩,⟨(R u53 Z2729 53),Z6822,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3878,(R Z7588 u95 95),(R u65 Z218 65)⟩,⟨(R Z1179 u95 95),Z5199,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u57 Z2102 57),Z5862,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2930 121),Z6972,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4254 u91 91),(R (R Z7739 u52 52) u95 95),(R Z464 u42 42)⟩,⟨Z1364,Z5328,Z1364,Z1364⟩,⟨(R u106 Z2269 106),Z6306,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u128 Z3196 128),Z7112,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u79 Z732 79),Z4494,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u1 Z1663 1),(R Z5483 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2487,Z6717,Z2487,Z2487⟩,⟨Z3471,(R Z7274 u46 46),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3761,(R (R Z7457 u46 46) u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z4812 u78 78) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1968,Z5707,Z1968,Z1968⟩,⟨(R u117 Z2749 117),Z6845,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R (R Z3989 u78 78) u91 91),Z7637,(R (R Z306 u15 15) u39 39)⟩,⟨(R u57 Z1239 57),Z5226,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2175 106),Z6006,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z7027 u46 46),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u4 Z551 4),Z4306,(R Z7788 u95 95),(R u4 Z551 4)⟩,⟨Z1459,Z5382,Z1459,Z1459⟩,⟨Z2344,Z6406,Z2344,Z2344⟩,⟨(R u128 Z3293 128),(R Z7139 u95 95),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z758,Z4626,Z758,Z758⟩,⟨(R u106 Z1752 106),(R (R Z5504 u91 91) u120 120),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6740,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3539,Z7317,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3805,Z7501,(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),(R Z4847 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2016 103),Z5810,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2785 117),Z6875,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4024 u78 78),(R Z7663 u46 46),(R u4 Z347 4)⟩,⟨Z1299,Z5278,Z1299,Z1299⟩,⟨Z2191,Z6118,Z2191,Z2191⟩,⟨(R u60 (R u57 Z3003 57) 60),(R Z7059 u95 95),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4350 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1506,Z5407,Z1506,Z1506⟩,⟨Z2407,(R Z6480 u46 46),Z2407,Z2407⟩,⟨Z3355,Z7190,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z845 65),Z4667,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1822 4),Z5558,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2607,Z6766,Z2607,Z2607⟩,⟨Z3593,(R Z7358 u46 46),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3840,(R Z7533 u95 95),(R u68 Z171 68)⟩,⟨Z1131,(R Z4884 u78 78),Z1131,Z1131⟩,⟨Z2046,(R Z5833 u120 120),Z2046,Z2046⟩,⟨Z2869,Z6920,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z392 1),(R Z4196 u91 91),Z7694,(R u1 Z392 1)⟩,⟨Z1334,(R Z5299 u120 120),Z1334,Z1334⟩,⟨Z2230,Z6214,Z2230,Z2230⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),Z7079,(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩,⟨⟨(R Z650 u78 78),Z4394,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1568,(R Z5446 u91 91),Z1568,Z1568⟩,⟨(R u103 Z2444 103),(R Z6622 u52 52),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3420,Z7230,Z3420,Z3420⟩⟩,⟨⟨(R Z913 u86 86),Z4732,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1871,(R Z5577 u120 120),Z1871,Z1871⟩,⟨Z2662,(R Z6789 u46 46),Z2662,Z2662⟩,⟨Z3642,Z7400,Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36626 ok36626)
