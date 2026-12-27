import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s21226 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963882479369502796) (lf 90117) (lf 90117)) (node (lf 12416524453) (lf 918833288486420532) (lf 12416524453) (lf 12416524453)) (node (lf 44535523106831) (lf 720657306387431444) (lf 44535523106831) (lf 44535523106831)) (lf 1711436586065756268)) (node (node (lf 13624270987) (lf 94566321848348) (lf 13624270987) (lf 13624270987)) (node (lf 11879702697) (lf 102263037739066) (lf 11879702697) (lf 11879702697)) (node (lf 122609976631495) (lf 120957016735770) (lf 122609976631495) (lf 122609976631495)) (lf 3211577)) (node (node (lf 954862087250813060) (lf 774706005782396958) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 34638710399027) (lf 119855223963738) (lf 34638710399027) (lf 34638710399027)) (node (lf 1892579) (lf 990893084097576996) (lf 1892579) (lf 1892579)) (lf 3482023)) (node (node (lf 34636696870927) (lf 810742497637990444) (lf 34636696870927) (lf 34636696870927)) (node (lf 97926681115941660810297348) (lf 990874390789013516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 202317522370608) (lf 981871589111578654))) (node (node (node (lf 1597587) (lf 8456355847) (lf 1597587) (lf 1597587)) (node (lf 11611234443) (lf 102259816349750) (lf 11611234443) (lf 11611234443)) (node (lf 6107603027) (lf 990882087907393556) (lf 6107603027) (lf 6107603027)) (lf 3383707)) (node (node (lf 96216999387275) (lf 116553870131228) (lf 96216999387275) (lf 96216999387275)) (node (lf 12148170899) (lf 102263038115898) (lf 12148170899) (lf 12148170899)) (node (lf 5973401625) (lf 127555965779994) (lf 5973401625) (lf 5973401625)) (lf 3260741)) (node (node (lf 1677910037) (lf 810734802667208734) (lf 1677910037) (lf 1677910037)) (node (lf 33539064504365) (lf 846758100450377748) (lf 33539064504365) (lf 33539064504365)) (node (lf 128108541313192) (lf 1044942877501194288) (lf 128108541313192) (lf 128108541313192)) (lf 3391869)) (node (node (lf 1297054836638056472) (lf 954857687458938924) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 127008023044291) (lf 990882087370522636) (lf 127008023044291) (lf 127008023044291)) (lf 2007251) (lf 981879285692973100))) (node (node (node (lf 1237127) (lf 119855089664007) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 119852807864374) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972369477) (lf 990900779605344276) (lf 48933972369477) (lf 48933972369477)) (lf 3277077)) (node (node (lf 5436088337) (lf 954875276826345500) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447573) (lf 112158508351564) (lf 103916265447573) (lf 103916265447573)) (node (lf 1126020867820241098) (lf 747685503234785312) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3490133)) (node (node (lf 14563877013) (lf 837756398820868126) (lf 14563877013) (lf 14563877013)) (node (lf 34638576148511) (lf 846767996055027750) (lf 34638576148511) (lf 34638576148511)) (node (lf 1941675) (lf 14899970110) (lf 1941675) (lf 1941675)) (lf 94567060045852)) (node (node (lf 1351717) (lf 95665967775790) (lf 1351717) (lf 1351717)) (node (lf 14564270277) (lf 122060555780108) (lf 14564270277) (lf 14564270277)) (lf 958517) (lf 918833288956182580))) (node (node (node (lf 1384593) (lf 86866653331484) (lf 1384593) (lf 1384593)) (node (lf 97318524510351) (lf 8322318390) (lf 97318524510351) (lf 97318524510351)) (node (lf 134704470204565) (lf 990888685111476246) (lf 134704470204565) (lf 134704470204565)) (lf 3260709)) (node (node (lf 3422773267) (lf 119855223881756) (lf 3422773267) (lf 3422773267)) (node (lf 34638441930775) (lf 963886876812034132) (lf 34638441930775) (lf 34638441930775)) (node (lf 1827033) (lf 127554086748192) (lf 1827033) (lf 1827033)) (lf 3375461)) (node (node (lf 33537051025421) (lf 954849990743326750) (lf 33537051025421) (lf 33537051025421)) (node (lf 1450145) (lf 16846143550) (lf 1450145) (lf 1450145)) (lf 8389501005) (lf 8926494748)) (node (node (lf 127005338443943) (lf 981880384600621102) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535388872717) (lf 999887087736193038) (lf 44535388872717) (lf 44535388872717)) (lf 7986798679) (lf 8456159239)))) (node (node (node (node (lf 548875) (lf 112159112527948) (lf 548875) (lf 548875)) (node (lf 15637881001) (lf 98964502855732) (lf 15637881001) (lf 15637881001)) (node (lf 1712209) (lf 120956211380244) (lf 1712209) (lf 1712209)) (lf 1720444884832141422)) (node (node (lf 81000833945388945089052676) (lf 95665967710236) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 797232803100295312) (lf 954865384040333370) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122609976533143) (lf 122056796831770) (lf 122609976533143) (lf 122609976533143)) (lf 3359035)) (node (node (lf 84023517438318590189256710) (lf 7527055295275178770462) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 32439015923739) (lf 126452159529060) (lf 32439015923739) (lf 32439015923739)) (node (lf 13134604257418382426148) (lf 122056797044772) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3424627)) (node (node (lf 122606352326807) (lf 94564711317548) (lf 122606352326807) (lf 122606352326807)) (node (lf 918844288368394372) (lf 846753699786342412) (lf 918844288368394372) (lf 918844288368394372)) (lf 974965) (lf 86869740339207))) (node (node (node (lf 172037) (lf 116556688949253) (lf 172037) (lf 172037)) (node (lf 12550758563) (lf 102261292744758) (lf 12550758563) (lf 12550758563)) (node (lf 6107586627) (lf 7674638249566820237332) (lf 6107586627) (lf 6107586627)) (lf 3260681)) (node (node (lf 783705509597364358) (lf 126450682740764) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1482805) (lf 112158508171340) (lf 1482805) (lf 1482805)) (node (lf 14564384981) (lf 122058944577562) (lf 14564384981) (lf 14564384981)) (lf 3211591)) (node (node (lf 2214797333) (lf 86866653528094) (lf 2214797333) (lf 2214797333)) (node (lf 68723570860077) (lf 972859989528608790) (lf 68723570860077) (lf 68723570860077)) (node (lf 893027) (lf 120958627594296) (lf 893027) (lf 893027)) (lf 3506557)) (node (node (lf 10805829785) (lf 981879283478380588) (lf 10805829785) (lf 10805829785)) (node (lf 1646665) (lf 990893082486964236) (lf 1646665) (lf 1646665)) (lf 2023635) (lf 94566926499884))) (node (node (node (lf 335889) (lf 126450683117573) (lf 335889) (lf 335889)) (node (lf 8707655931444491223180) (lf 963886874261880886) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 64327403610133) (lf 122060555845652) (lf 64327403610133) (lf 64327403610133)) (lf 3227927)) (node (node (lf 11879456911) (lf 112158642372636) (lf 11879456911) (lf 11879456911)) (node (lf 103915996881045) (lf 116556554731598) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510733455565) (lf 6936768493214165762080) (lf 121510733455565) (lf 121510733455565)) (lf 3178841)) (node (node (lf 50029859676187) (lf 7822338308443889827870) (lf 50029859676187) (lf 50029859676187)) (node (lf 69823216705567) (lf 103360737296444) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859787) (lf 990910679236673616) (lf 1859787) (lf 1859787)) (lf 98965106622492)) (node (node (lf 99517413499043) (lf 837765196524503086) (lf 99517413499043) (lf 99517413499043)) (node (lf 15638143177) (lf 675618011176157198) (lf 15638143177) (lf 15638143177)) (lf 7852564533) (lf 98964973010996))) (node (node (node (lf 1646761) (lf 1035914782559158300) (lf 1646761) (lf 1646761)) (node (lf 792729753094504590) (lf 8456732726) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 9002984002601856041108) (lf 120956345892886) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3309863)) (node (node (lf 12013723795) (lf 126452293746716) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 116556554862676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810649) (lf 999906880153747488) (lf 1810649) (lf 1810649)) (lf 3359079)) (node (node (lf 33537050976269) (lf 963857190132301854) (lf 33537050976269) (lf 33537050976269)) (node (lf 13356277955) (lf 639588117061419020) (lf 13356277955) (lf 13356277955)) (lf 909415) (lf 8926511132)) (node (node (lf 1384489) (lf 837768490630168628) (lf 1384489) (lf 1384489)) (node (lf 114912724082829) (lf 999895883829346318) (lf 114912724082829) (lf 114912724082829)) (lf 7986683961) (lf 954865384510095418)))) (node (node (node (node (lf 1204357) (lf 112158642372615) (lf 1204357) (lf 1204357)) (node (lf 3959791659) (lf 963869284760207412) (lf 3959791659) (lf 3959791659)) (node (lf 5436448841) (lf 6789122476433113088020) (lf 5436448841) (lf 5436448841)) (lf 14093884496544902529086)) (node (node (lf 774698310208405636) (lf 954862082686615580) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959873587) (lf 963872583295090746) (lf 3959873587) (lf 3959873587)) (node (lf 8191327264458147414166) (lf 846773490995822618) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3506491)) (node (node (lf 118208171548823) (lf 8486285987109820284958) (lf 118208171548823) (lf 118208171548823)) (node (lf 94905178115550791936065562) (lf 138001326563388) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 108203214782563297027211302) (lf 990893084231794726) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3375481)) (node (node (lf 999887088878010510) (lf 837764095402262572) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 56630151028807) (lf 6493974566855176880140) (lf 56630151028807) (lf 56630151028807)) (lf 974931) (lf 86870479323166))) (node (node (node (lf 1220741) (lf 117656066375685) (lf 1220741) (lf 1220741)) (node (lf 33538393350181) (lf 954875276826345526) (lf 33538393350181) (lf 33538393350181)) (node (lf 14295916739) (lf 7674692292762348781588) (lf 14295916739) (lf 14295916739)) (lf 3244301)) (node (node (lf 1140973581) (lf 102259816349724) (lf 1140973581) (lf 1140973581)) (node (lf 31339638464533) (lf 954875279644983372) (lf 31339638464533) (lf 31339638464533)) (node (lf 1794139) (lf 120960775290906) (lf 1794139) (lf 1794139)) (lf 3375437)) (node (node (lf 5972959257) (lf 86868129923102) (lf 5972959257) (lf 5972959257)) (node (lf 68723570810909) (lf 16846143514) (lf 68723570810909) (lf 68723570810909)) (node (lf 909387) (lf 122058407657532) (lf 909387) (lf 909387)) (lf 3408255)) (node (node (lf 2885984291) (lf 94566456524844) (lf 2885984291) (lf 2885984291)) (node (lf 5436416069) (lf 999902480764993548) (lf 5436416069) (lf 5436416069)) (lf 1859795) (lf 918829990421299246))) (node (node (node (lf 1253511) (lf 126452159528965) (lf 1253511) (lf 1253511)) (node (lf 1433647) (lf 981902372551442486) (lf 1433647) (lf 1433647)) (node (lf 119311307530389) (lf 82467533045782) (lf 119311307530389) (lf 119311307530389)) (lf 3522847)) (node (node (lf 14026940557) (lf 8456355868) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424759956) (lf 117656200593486) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967070879) (lf 990893083829141536) (lf 14967070879) (lf 14967070879)) (lf 3359067)) (node (node (lf 50031738740763) (lf 8486421095098641645598) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823216607263) (lf 972880880249536572) (lf 69823216607263) (lf 69823216607263)) (lf 9224444023323630321834) (lf 9060139036)) (node (node (lf 810740302977712260) (lf 963865983540903982) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5302214667) (lf 999881590177972238) (lf 5302214667) (lf 5302214667)) (lf 2023543) (lf 8926117942))) (node (node (node (lf 1812045835) (lf 94561624227868) (lf 1812045835) (lf 1812045835)) (node (lf 1450033) (lf 8043699252721969889338) (lf 1450033) (lf 1450033)) (node (lf 48934106587207) (lf 999913476552523798) (lf 48934106587207) (lf 48934106587207)) (lf 3260721)) (node (node (lf 83417800140907063963435012) (lf 774706000950558750) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825655861) (lf 981902374833176662) (lf 3825655861) (lf 3825655861)) (node (lf 1777873) (lf 999913477223612448) (lf 1777873) (lf 1777873)) (lf 3359083)) (node (node (lf 18144022454295) (lf 86869740912670) (lf 18144022454295) (lf 18144022454295)) (node (lf 14161600707) (lf 6124985642184786214924) (lf 14161600707) (lf 14161600707)) (lf 8523735143) (lf 783713205506916382)) (node (node (lf 3288670245) (lf 98964502659124) (lf 3288670245) (lf 3288670245)) (node (lf 121510062301325) (lf 122055320649742) (lf 121510062301325) (lf 121510062301325)) (lf 1693418338862694456) (lf 981886982408585274)))) (node (node (node (node (lf 1204363) (lf 8926494798) (lf 1204363) (lf 1204363)) (node (lf 3959775243) (lf 98964368818228) (lf 3959775243) (lf 3959775243)) (node (lf 14027432081) (lf 990879888884105236) (lf 14027432081) (lf 14027432081)) (lf 3260675)) (node (node (lf 918828891648401540) (lf 98964502642716) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3959840787) (lf 102262903701562) (lf 3959840787) (lf 3959840787)) (node (lf 9076798001593970114710) (lf 122058139172890) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3547567)) (node (node (lf 963853893275631750) (lf 7527082316872943042590) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 137451571470506) (lf 846754801915494414) (lf 137451571470506) (lf 137451571470506)) (node (lf 9076870068535266394310) (lf 1044936280431329328) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473785)) (node (node (lf 122056462221454) (lf 981879282807193644) (lf 122056462221454) (lf 122056462221454)) (node (lf 98531217785703672605851654) (lf 999887087601975308) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 679987) (lf 837764097616855084))) (node (node (node (lf 188423) (lf 117656200593415) (lf 188423) (lf 188423)) (node (lf 90673421238059478307651596) (lf 112158508154934) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430134419) (lf 936830091722735636) (lf 14430134419) (lf 14430134419)) (lf 3244303)) (node (node (lf 2214731789) (lf 102261292744732) (lf 2214731789) (lf 2214731789)) (node (lf 101716973740197) (lf 963882478899740748) (lf 101716973740197) (lf 101716973740197)) (node (lf 12765696388194831515674) (lf 6493992592248802672672) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3178833)) (node (node (lf 12416393367) (lf 7527109338470707314718) (lf 12416393367) (lf 12416393367)) (node (lf 12685107373) (lf 122056528912416) (lf 12685107373) (lf 12685107373)) (node (lf 614443) (lf 122060556173372) (lf 614443) (lf 614443)) (lf 3539327)) (node (node (lf 12013838499) (lf 95662746550318) (lf 12013838499) (lf 12013838499)) (node (lf 14027399367) (lf 990899679556829196) (lf 14027399367) (lf 14027399367)) (lf 2007157) (lf 95665833492487))) (node (node (node (lf 1253509) (lf 9060728956) (lf 1253509) (lf 1253509)) (node (lf 34637770711055) (lf 117656200593462) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510599237781) (lf 720658407912374294) (lf 121510599237781) (lf 121510599237781)) (lf 3277089)) (node (node (lf 1204243) (lf 117656066375708) (lf 1204243) (lf 1204243)) (node (lf 34638441930803) (lf 8322318414) (lf 34638441930803) (lf 34638441930803)) (node (lf 14967087321) (lf 999902482107170848) (lf 14967087321) (lf 14967087321)) (lf 3490139)) (node (node (lf 18143888236557) (lf 981871586225799198) (lf 18143888236557) (lf 18143888236557)) (node (lf 1548465) (lf 127555966099516) (lf 1548465) (lf 1548465)) (lf 892973) (lf 8926117916)) (node (node (lf 56628540203047) (lf 954858786970566702) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698504387) (lf 120955808727054) (lf 14698504387) (lf 14698504387)) (lf 974903) (lf 8926298166))) (node (node (node (lf 9597722763) (lf 954857684640038940) (lf 9597722763) (lf 9597722763)) (node (lf 3288703017) (lf 963872580610670650) (lf 3288703017) (lf 3288703017)) (node (lf 122610110881943) (lf 792721498568917018) (lf 122610110881943) (lf 122610110881943)) (lf 3473717)) (node (node (lf 810731505810817156) (lf 7822194193255813709854) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416622761) (lf 1035945570495938646) (lf 12416622761) (lf 12416622761)) (node (lf 827491) (lf 1044953871543894048) (lf 827491) (lf 827491)) (lf 3375473)) (node (node (lf 34636831121431) (lf 86869875327006) (lf 34636831121431) (lf 34636831121431)) (node (lf 55531042054213) (lf 999880490532110348) (lf 55531042054213) (lf 55531042054213)) (lf 8523735087) (lf 918821194462494750)) (node (node (lf 11879653543) (lf 837768495193604148) (lf 11879653543) (lf 11879653543)) (node (lf 8707854109071898132676) (lf 999917874062229518) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1007707) (lf 102262903357447))))) (node (node (node (node (node (lf 155653) (lf 963882479503720524) (lf 155653) (lf 155653)) (node (lf 15637749925) (lf 963869282075787316) (lf 15637749925) (lf 15637749925)) (node (lf 12322920481182758551622) (lf 792714901499101204) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 14020088513050675347516)) (node (node (lf 1155085) (lf 94566456066076) (lf 1155085) (lf 1155085)) (node (lf 11879702673) (lf 7896161328929044070458) (lf 11879702673) (lf 11879702673)) (node (lf 122609976631447) (lf 122056528363546) (lf 122609976631447) (lf 122609976631447)) (lf 3227961)) (node (node (lf 1237015) (lf 6641611579735509680158) (lf 1237015) (lf 1237015)) (node (lf 34638710399003) (lf 1035947769384976474) (lf 34638710399003) (lf 34638710399003)) (node (lf 1859779) (lf 1044936279626022948) (lf 1859779) (lf 1859779)) (lf 3539313)) (node (node (lf 34636696838159) (lf 810742499248603180) (lf 34636696838159) (lf 34636696838159)) (node (lf 117111747289283) (lf 720652908340920332) (lf 117111747289283) (lf 117111747289283)) (lf 1657385143260282928) (lf 981871589245796382))) (node (node (node (lf 1597603) (lf 116557158842452) (lf 1597603) (lf 1597603)) (node (lf 11745452195) (lf 954865381221548086) (lf 11745452195) (lf 11745452195)) (node (lf 6107619411) (lf 6494001592850987663380) (lf 6107619411) (lf 6107619411)) (lf 3178761)) (node (node (lf 96217938911371) (lf 117653515976732) (lf 96217938911371) (lf 96217938911371)) (node (lf 12550824099) (lf 963882476215320652) (lf 12550824099) (lf 12550824099)) (node (lf 5973385289) (lf 14764458010) (lf 5973385289) (lf 5973385289)) (lf 3293509)) (node (node (lf 2214797335) (lf 810734802801426462) (lf 2214797335) (lf 2214797335)) (node (lf 33539064504349) (lf 138003474448404) (lf 33539064504349) (lf 33539064504349)) (node (lf 128108541313192) (lf 1044949474571059248) (lf 128108541313192) (lf 128108541313192)) (lf 3416479)) (node (node (lf 1297054836638056464) (lf 8043744281021662281772) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 963880284776317062) (lf 747674508118507532) (lf 963880284776317062) (lf 963880284776317062)) (lf 2007219) (lf 94566926286892))) (node (node (node (lf 1368199) (lf 119855223881733) (lf 1368199) (lf 1368199)) (node (lf 103915460010125) (lf 6711525430) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933972369429) (lf 990906277163565076) (lf 48933972369429) (lf 48933972369429)) (lf 3326229)) (node (node (lf 5436219409) (lf 963882476215304220) (lf 5436219409) (lf 5436219409)) (node (lf 101716973625493) (lf 112158642569292) (lf 101716973625493) (lf 101716973625493)) (node (lf 1126021967331868874) (lf 990883188224344096) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3359063)) (node (node (lf 14564139161) (lf 837756400431480862) (lf 14564139161) (lf 14564139161)) (node (lf 69823216705591) (lf 846773493613166640) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056431) (lf 15571075134) (lf 2056431) (lf 2056431)) (lf 95666437472284)) (node (node (lf 55528894341157) (lf 837765193437495342) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012101) (lf 6124985643284297842702) (lf 15638012101) (lf 15638012101)) (lf 8389566565) (lf 954862085975212084))) (node (node (node (lf 1646737) (lf 954849988058529820) (lf 1646737) (lf 1646737)) (node (lf 97318524477583) (lf 8456536118) (lf 97318524477583) (lf 97318524477583)) (node (lf 9003002018649834406084) (lf 990893083158052886) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3309861)) (node (node (lf 10134659219) (lf 8322318364) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 963886876946251860) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827025) (lf 7674728328156437577760) (lf 1827025) (lf 1827025)) (lf 3391845)) (node (node (lf 18143888187405) (lf 954849990877544478) (lf 18143888187405) (lf 18143888187405)) (node (lf 103366442483872) (lf 15571116252) (lf 103366442483872) (lf 103366442483872)) (lf 8389500973) (lf 8321728519)) (node (node (lf 127005338427555) (lf 981880384734838830) (lf 127005338427555) (lf 127005338427555)) (node (lf 12249124497688531386436) (lf 990883187016384526) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 7986798647) (lf 918836587491065914)))) (node (node (node (node (lf 286739) (lf 112158508154887) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 954862085371232308) (lf 1400875) (lf 1400875)) (node (lf 5436465229) (lf 122055723008020) (lf 5436465229) (lf 5436465229)) (lf 14093884496544902529086)) (node (node (lf 81000834017446539126980612) (lf 98959670804508) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 8043744288718243676218) (lf 1466419) (lf 1466419)) (node (lf 135804653068439) (lf 792724797103849498) (lf 135804653068439) (lf 135804653068439)) (lf 3391803)) (node (node (lf 84023517546404981246148614) (lf 783713201815928862) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124558541550665770) (lf 126452293746788) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 107598678076771388835266596) (lf 990888686185218086) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3506547)) (node (node (lf 122606352326799) (lf 94566321930284) (lf 122606352326799) (lf 122606352326799)) (node (lf 954873085387358340) (lf 120955674509324) (lf 954873085387358340) (lf 954873085387358340)) (lf 958547) (lf 86870479306782))) (node (node (node (lf 303109) (lf 116557159055444) (lf 303109) (lf 303109)) (node (lf 12550758539) (lf 102262903357494) (lf 12550758539) (lf 12550758539)) (node (lf 6107586579) (lf 7969822183543728963604) (lf 6107586579) (lf 6107586579)) (lf 3293449)) (node (node (lf 783713206245908614) (lf 8321941532) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 31339638579237) (lf 112158642389068) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564368585) (lf 120959567183898) (lf 14564368585) (lf 14564368585)) (lf 3227975)) (node (node (lf 3825410069) (lf 954849988058726430) (lf 3825410069) (lf 3825410069)) (node (lf 68723570860061) (lf 138000520839194) (lf 68723570860061) (lf 68723570860061)) (node (lf 893003) (lf 122058139222072) (lf 893003) (lf 893003)) (lf 3539325)) (node (node (lf 1319071) (lf 981879285088993324) (lf 1319071) (lf 1319071)) (node (lf 4899528773) (lf 7674692288364302270476) (lf 4899528773) (lf 4899528773)) (lf 2023603) (lf 810743599364210734))) (node (node (node (lf 598041) (lf 8926494820) (lf 598041) (lf 598041)) (node (lf 8707709976289488486540) (lf 116554944118838) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12544308436063486623812) (lf 127558113984532) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3277079)) (node (node (lf 14026940559) (lf 116553870327836) (lf 14026940559) (lf 14026940559)) (node (lf 134702322458773) (lf 116556688949326) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832804045) (lf 990888685782564896) (lf 14832804045) (lf 14832804045)) (lf 3211609)) (node (node (lf 50031738724379) (lf 7896125284738862252062) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638307647519) (lf 882808887701962812) (lf 34638307647519) (lf 34638307647519)) (node (lf 1859755) (lf 122060556337232) (lf 1859755) (lf 1859755)) (lf 3624108037)) (node (node (lf 99517413531813) (lf 837765196658720814) (lf 99517413531813) (lf 99517413531813)) (node (lf 5302231115) (lf 5903633721598635327502) (lf 5302231115) (lf 5302231115)) (lf 7852433461) (lf 98965107228724))) (node (node (node (lf 7379454317793767374980) (lf 86869740339228) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1071953480082866342) (lf 918836583800078394) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 9003002017000365523092) (lf 122055857520662) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3457325)) (node (node (lf 14161207443) (lf 8456732700) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 116556689080404) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810641) (lf 990900780410650656) (lf 1810641) (lf 1810641)) (lf 3408231)) (node (node (lf 10478020867438799962132) (lf 981871586896986142) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 13624713411) (lf 666609712409772044) (lf 13624713411) (lf 13624713411)) (lf 1040495) (lf 8455946247)) (node (node (lf 2751782949) (lf 98961281433652) (lf 2751782949) (lf 2751782949)) (node (lf 121509793849485) (lf 990895281644470286) (lf 121509793849485) (lf 121509793849485)) (lf 206716105818200) (lf 963872583764852794)))) (node (node (node (node (lf 1335429) (lf 117656670355534) (lf 1335429) (lf 1335429)) (node (lf 3020251147) (lf 8486484157588052852788) (lf 3020251147) (lf 3020251147)) (node (lf 5436448785) (lf 6936696429023057936404) (lf 5436448785) (lf 5436448785)) (lf 3162371)) (node (node (lf 918813498284261508) (lf 981883680853491740) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3691405347) (lf 981886980059775034) (lf 3691405347) (lf 3691405347)) (node (lf 9076798002144061571222) (lf 936845484885409818) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3522875)) (node (node (lf 118208171532435) (lf 783713204902936606) (lf 118208171532435) (lf 118208171532435)) (node (lf 94905178124557991190806554) (lf 828739303894351884) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 131407277777095) (lf 1044936279760240678) (lf 131407277777095) (lf 131407277777095)) (lf 3408249)) (node (node (lf 122056529404054) (lf 837764097012875308) (lf 122056529404054) (lf 122056529404054)) (node (lf 56630687899719) (lf 6789122472035066576908) (lf 56630687899719) (lf 56630687899719)) (lf 974899) (lf 783720902088310828))) (node (node (node (lf 1351813) (lf 117656670666838) (lf 1351813) (lf 1351813)) (node (lf 26941055082509) (lf 963882476215304246) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 990895282047123476) (lf 14295916691) (lf 14295916691)) (lf 3326221)) (node (node (lf 2214731791) (lf 954865381221548060) (lf 2214731791) (lf 2214731791)) (node (lf 33538661720085) (lf 8043744298613848326220) (lf 33538661720085) (lf 33538661720085)) (node (lf 1558312547387064394) (lf 122060286918682) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3440973)) (node (node (lf 5973155865) (lf 1035914782559354910) (lf 5973155865) (lf 5973155865)) (node (lf 68723570745373) (lf 846764697520144416) (lf 68723570745373) (lf 68723570745373)) (node (lf 909355) (lf 999906882032795708) (lf 909355) (lf 909355)) (lf 3441023)) (node (node (lf 3422855203) (lf 94566456721452) (lf 3422855203) (lf 3422855203)) (node (lf 5973286981) (lf 120955674804236) (lf 5973286981) (lf 5973286981)) (lf 1859763) (lf 954858787440328750))) (node (node (node (lf 1384583) (lf 8456732677) (lf 1384583) (lf 1384583)) (node (lf 34637904994343) (lf 117654455762998) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510330785989) (lf 120956345597974) (lf 121510330785989) (lf 121510330785989)) (lf 3178785)) (node (node (lf 11879587985) (lf 116554944118812) (lf 11879587985) (lf 11879587985)) (node (lf 9002839869819446395028) (lf 1035947767908483150) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967038111) (lf 999900283083882528) (lf 14967038111) (lf 14967038111)) (lf 3391835)) (node (node (lf 50031738707987) (lf 918821193724297246) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685090977) (lf 120958896332860) (lf 12685090977) (lf 12685090977)) (lf 893029) (lf 102258473926661)) (node (node (lf 1368103) (lf 95665967972398) (lf 1368103) (lf 1368103)) (node (lf 6107521091) (lf 720654007852548110) (lf 6107521091) (lf 6107521091)) (lf 1040503) (lf 5234933767))) (node (node (node (lf 1812062219) (lf 837764092583575580) (lf 1812062219) (lf 1812062219)) (node (lf 3288719405) (lf 918836586887086138) (lf 3288719405) (lf 3288719405)) (node (lf 48934106488855) (lf 990910675344359446) (lf 48934106488855) (lf 48934106488855)) (lf 3309873)) (node (node (lf 83418980732527781374738436) (lf 6862963501421172195358) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825655849) (lf 981902374967394390) (lf 3825655849) (lf 3825655849)) (node (lf 1777825) (lf 1044949473497317408) (lf 1777825) (lf 1777825)) (lf 3457387)) (node (node (lf 18144022454287) (lf 86869875130398) (lf 18144022454287) (lf 18144022454287)) (node (lf 8338874188302428700867) (lf 6493920523659648335884) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7449927759) (lf 783713199668314119)) (node (node (lf 3825541157) (lf 837768491972378676) (lf 3825541157) (lf 3825541157)) (node (lf 130306155323533) (lf 999907978457432078) (lf 130306155323533) (lf 130306155323533)) (lf 206715971371064) (lf 102263507681338)))) (node (node (node (node (lf 1335435) (lf 8322138119) (lf 1335435) (lf 1335435)) (node (lf 11745468587) (lf 98964503035956) (lf 11745468587) (lf 11745468587)) (node (lf 114912656949392) (lf 999887088138846228) (lf 114912656949392) (lf 114912656949392)) (lf 3326211)) (node (node (lf 43433863667727) (lf 102258474139676) (lf 43433863667727) (lf 43433863667727)) (node (lf 92484965266054652776169490) (lf 102263037919290) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1777753) (lf 936852081955274778) (lf 1777753) (lf 1777753)) (lf 3178821)) (node (node (lf 963857191877664902) (lf 810734799580200990) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1126003273486450858) (lf 138003474399246) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 9076870068535266394278) (lf 990895283926171696) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3187075)) (node (node (lf 1318945) (lf 94564711514156) (lf 1318945) (lf 1318945)) (node (lf 98531217821732469624815622) (lf 1044923083875680268) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 111830139851395718072385586) (lf 94566926106668))) (node (node (node (lf 319495) (lf 119855693725786) (lf 319495) (lf 319495)) (node (lf 90673421238057828838834188) (lf 112158642372662) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698569923) (lf 120956211675156) (lf 14698569923) (lf 14698569923)) (lf 3260687)) (node (node (lf 3288473613) (lf 102262903357468) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740181) (lf 8486484170782192386124) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956933029675210) (lf 990882088712699936) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244369)) (node (node (lf 14563877015) (lf 837756397344473118) (lf 14563877015) (lf 14563877015)) (node (lf 12685058221) (lf 138003608764448) (lf 12685058221) (lf 12685058221)) (node (lf 109412288176133264657432618) (lf 122059078811710) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 86870344319004)) (node (node (lf 11476983971) (lf 954858784151748654) (lf 11476983971) (lf 11476983971)) (node (lf 14564270279) (lf 990906276626694156) (lf 14564270279) (lf 14564270279)) (lf 1024117) (lf 95666438127662))) (node (node (node (lf 1384581) (lf 86865042718748) (lf 1384581) (lf 1384581)) (node (lf 91277957943850287122169894) (lf 119853479051318) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311307415701) (lf 990879889018322966) (lf 119311307415701) (lf 119311307415701)) (lf 3178789)) (node (node (lf 1543675923) (lf 117656200593436) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796967) (lf 8456536142) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827037) (lf 1044938478380875808) (lf 1827037) (lf 1827037)) (lf 3539291)) (node (node (lf 33537319477275) (lf 86869740732446) (lf 33537319477275) (lf 33537319477275)) (node (lf 1548449) (lf 114355853721662) (lf 1548449) (lf 1548449)) (lf 8389501029) (lf 116557158711324)) (node (node (lf 88858040197222780681601030) (lf 8043744282121173909550) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698504331) (lf 122055320354830) (lf 14698504331) (lf 14698504331)) (lf 8523800679) (lf 8926494774))) (node (node (node (lf 11476770955) (lf 963864884028997660) (lf 11476770955) (lf 11476770955)) (node (lf 3288702993) (lf 981886979388588090) (lf 3288702993) (lf 3288702993)) (node (lf 135804250415303) (lf 846764694902669338) (lf 135804250415303) (lf 135804250415303)) (lf 3359031)) (node (node (lf 954846693886673028) (lf 8043555122140730982430) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12416622745) (lf 117656200904790) (lf 12416622745) (lf 12416622745)) (node (lf 843875) (lf 122060555943968) (lf 843875) (lf 843875)) (lf 3408241)) (node (node (lf 34636831121423) (lf 6862999537914772619308) (lf 34636831121423) (lf 34636831121423)) (node (lf 55531042086981) (lf 1044916486805815308) (lf 55531042086981) (lf 55531042086981)) (lf 7449731119) (lf 86870478929950)) (node (node (lf 12416524455) (lf 7822338320538517733428) (lf 12416524455) (lf 12416524455)) (node (lf 8117504253868195217548) (lf 122060555796494) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1007675) (lf 102263507894330))))) (node (node (node (node (node (lf 155655) (lf 981896877879017548) (lf 155655) (lf 155655)) (node (lf 12416589993) (lf 981883680853704756) (lf 12416589993) (lf 12416589993)) (node (lf 100949364581849158054887438) (lf 846758097832853524) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 1711436586065756220)) (node (node (lf 42333143965709) (lf 95661135872028) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879686313) (lf 954865382295502906) (lf 11879686313) (lf 11879686313)) (node (lf 118211661586583) (lf 127554086502426) (lf 118211661586583) (lf 118211661586583)) (lf 3277113)) (node (node (lf 47832447049751) (lf 783713200205316126) (lf 47832447049751) (lf 47832447049751)) (node (lf 33539064487979) (lf 1035947769519194202) (lf 33539064487979) (lf 33539064487979)) (node (lf 1859747) (lf 990895283120865316) (lf 1859747) (lf 1859747)) (lf 3359091)) (node (node (lf 10551816850382935736334) (lf 810742499382820908) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 117111747322053) (lf 792710503452590092) (lf 117111747322053) (lf 117111747322053)) (lf 202317522141232) (lf 86869740339205))) (node (node (node (lf 7158066364012550996100) (lf 116556554731525) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550791339) (lf 963872580610506806) (lf 12550791339) (lf 12550791339)) (node (lf 5839151171) (lf 747678906165018644) (lf 5839151171) (lf 5839151171)) (lf 3211529)) (node (node (lf 6420178585566483398790) (lf 119852807667740) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12550824083) (lf 981896874993238092) (lf 12550824083) (lf 12550824083)) (node (lf 5973385241) (lf 14898675738) (lf 5973385241) (lf 5973385241)) (lf 3342661)) (node (node (lf 3825410071) (lf 837756396002263070) (lf 3825410071) (lf 3825410071)) (node (lf 68723570860085) (lf 122055723606036) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638003880) (lf 122060556075056) (lf 15638003880) (lf 15638003880)) (lf 3441021)) (node (node (lf 1297054836638023696) (lf 963864886579478572) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1035937878814244998) (lf 990883186882166796) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 2056439) (lf 94567060504620))) (node (node (node (lf 1630343) (lf 119855693938778) (lf 1630343) (lf 1630343)) (node (lf 6936768500368374268044) (lf 8322138166) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 46734814781461) (lf 990910675210141716) (lf 46734814781461) (lf 46734814781461)) (lf 3162391)) (node (node (lf 9731956877) (lf 981896874993221660) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025317) (lf 1035940072937799756) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832853205) (lf 1044926383752790048) (lf 14832853205) (lf 14832853205)) (lf 3408215)) (node (node (lf 7969822190145161576596) (lf 837756400565698590) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638576082975) (lf 138003474677808) (lf 34638576082975) (lf 34638576082975)) (node (lf 1958091) (lf 990910678565584966) (lf 1958091) (lf 1958091)) (lf 95666571690012)) (node (node (lf 88253503491431971867082756) (lf 7896044228741662457902) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564335817) (lf 666610814337318926) (lf 14564335817) (lf 14564335817)) (lf 8389566549) (lf 981883683739484212))) (node (node (node (lf 1384601) (lf 963857187447488540) (lf 1384601) (lf 1384601)) (node (lf 96218744414351) (lf 126452159529014) (lf 96218744414351) (lf 96218744414351)) (node (lf 8117540287063797563540) (lf 990895282181341206) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3162407)) (node (node (lf 12013707411) (lf 8456536092) (lf 12013707411) (lf 12013707411)) (node (lf 30239992635415) (lf 981901275321548884) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826977) (lf 7969876233336327274528) (lf 1826977) (lf 1826977)) (lf 3424613)) (node (node (lf 33537319477269) (lf 963857188387471390) (lf 33537319477269) (lf 33537319477269)) (node (lf 4765294659) (lf 15571116254) (lf 4765294659) (lf 4765294659)) (lf 7315497005) (lf 9060712476)) (node (node (lf 783718705347707014) (lf 95665968152622) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12249124497688531386380) (lf 999890386271125518) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 7986667575) (lf 102263507501114)))) (node (node (node (node (lf 548883) (lf 112159246745676) (lf 548883) (lf 548883)) (node (lf 3154485291) (lf 954862085505450036) (lf 3154485291) (lf 3154485291)) (node (lf 5436465225) (lf 127553281146900) (lf 5436465225) (lf 5436465225)) (lf 1720444884832141374)) (node (node (lf 112711552835723) (lf 837768490630152220) (lf 112711552835723) (lf 112711552835723)) (node (lf 3691421747) (lf 963872581550260282) (lf 3691421747) (lf 3691421747)) (node (lf 135804116066455) (lf 91263626166298) (lf 135804116066455) (lf 135804116066455)) (lf 3440955)) (node (node (lf 84023517546408279848181766) (lf 7822203200455068467230) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 94905178124558541550665754) (lf 8456732772) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13208400242012121219142) (lf 999895885439959078) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3539315)) (node (node (lf 122606218043535) (lf 94566456148012) (lf 122606218043535) (lf 122606218043535)) (node (lf 954875284410613892) (lf 122055186137100) (lf 954875284410613892) (lf 954875284410613892)) (lf 958515) (lf 86869874556933))) (node (node (node (lf 565253) (lf 116556688949255) (lf 565253) (lf 565253)) (node (lf 1417261) (lf 102263037575222) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 990893083023835156) (lf 14430150867) (lf 14430150867)) (lf 3326217)) (node (node (lf 783713206178758790) (lf 8456159260) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 33538930286629) (lf 954875277900152908) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564368537) (lf 120960238354458) (lf 14564368537) (lf 14564368537)) (lf 3260743)) (node (node (lf 5972893717) (lf 963857187447685150) (lf 5972893717) (lf 5972893717)) (node (lf 33538661785629) (lf 103360737280026) (lf 33538661785629) (lf 33538661785629)) (node (lf 892971) (lf 122060556140600) (lf 892971) (lf 892971)) (lf 3359103)) (node (node (lf 1319057) (lf 981879285223211052) (lf 1319057) (lf 1319057)) (node (lf 5436416071) (lf 7969840193544191967244) (lf 5436416071) (lf 5436416071)) (lf 2056403) (lf 95666437537838))) (node (node (node (lf 79791760605869320014184452) (lf 8926511204) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707709974640019669132) (lf 116556554731574) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544308436063486623764) (lf 720658405899059222) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3293463)) (node (node (lf 10805715085) (lf 6711525404) (lf 10805715085) (lf 10805715085)) (node (lf 6936804533563976614036) (lf 981902372551442510) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510666338508) (lf 1044931881311010848) (lf 121510666338508) (lf 121510666338508)) (lf 3227993)) (node (node (lf 50029859659795) (lf 8043699237328807100446) (lf 50029859659795) (lf 50029859659795)) (node (lf 69823216672815) (lf 891816086956720188) (lf 69823216672815) (lf 69823216672815)) (node (lf 2056363) (lf 122060556402776) (lf 2056363) (lf 2056363)) (lf 8925921308)) (node (node (lf 6641602578041397330052) (lf 7822338317239982850094) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6107537483) (lf 675618013592076302) (lf 6107537483) (lf 6107537483)) (lf 16443416757) (lf 102263507337270))) (node (node (node (lf 1138699) (lf 86869874556956) (lf 1138699) (lf 1138699)) (node (lf 1071953480082866318) (lf 7822338323837052616762) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 9003002018649834291348) (lf 999907978994302998) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3522861)) (node (node (lf 1220629) (lf 6420241643651337650206) (lf 1220629) (lf 1220629)) (node (lf 93696104730988573316399126) (lf 1035944470984310868) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14832771233) (lf 7969930276531855818784) (lf 14832771233) (lf 14832771233)) (lf 3424615)) (node (node (lf 10478020865789331144716) (lf 981871588507598878) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14161584323) (lf 5903624713299868942348) (lf 14161584323) (lf 14161584323)) (lf 909391) (lf 9060728860)) (node (node (lf 3288670247) (lf 98962757828660) (lf 3288670247) (lf 3288670247)) (node (lf 130306155323589) (lf 999902480899211278) (lf 130306155323589) (lf 130306155323589)) (lf 206716105818168) (lf 963872583899070522)))) (node (node (node (node (lf 1138823) (lf 117656804573262) (lf 1138823) (lf 1138823)) (node (lf 3959808043) (lf 981883683135504436) (lf 3959808043) (lf 3959808043)) (node (lf 12396576851988690042896) (lf 7674566191972782178324) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3195139)) (node (node (lf 7527046280383705464964) (lf 98962757812252) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3691405331) (lf 981886981670387770) (lf 3691405331) (lf 3691405331)) (node (lf 9076770979996205891734) (lf 120958090608666) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277117)) (node (node (lf 711652314142883974) (lf 783713205037154334) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1126003273486450858) (lf 846753702403866636) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 135805324288167) (lf 120957419634726) (lf 135805324288167) (lf 135805324288167)) (lf 3424633)) (node (node (lf 122056529404046) (lf 918828890305691692) (lf 122056529404046) (lf 122056529404046)) (node (lf 56630687948871) (lf 6936696424625011425292) (lf 56630687948871) (lf 56630687948871)) (lf 811091) (lf 810742499852582956))) (node (node (node (lf 1613957) (lf 117656066375687) (lf 1613957) (lf 1613957)) (node (lf 33538393350157) (lf 981896874993221686) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698602707) (lf 999902481301864468) (lf 14698602707) (lf 14698602707)) (lf 3162383)) (node (node (lf 3288473615) (lf 963872580610506780) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025198314593337380) (lf 963882477154910284) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1558312547387064346) (lf 14899970074) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3457357)) (node (node (lf 10268893333) (lf 86869740535838) (lf 10268893333) (lf 10268893333)) (node (lf 11658900734476825231388) (lf 87967574507552) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 811083) (lf 999913479102660668) (lf 811083) (lf 811083)) (lf 3473791)) (node (node (lf 2886000675) (lf 810743594062610478) (lf 2886000675) (lf 2886000675)) (node (lf 5973352521) (lf 122055186432012) (lf 5973352521) (lf 5973352521)) (lf 1728691) (lf 95666437914670))) (node (node (node (lf 1646727) (lf 8926511228) (lf 1646727) (lf 1646727)) (node (lf 26941189316623) (lf 1035945568885194806) (lf 26941189316623) (lf 26941189316623)) (node (lf 117112149942421) (lf 122055857225750) (lf 117112149942421) (lf 117112149942421)) (lf 3211553)) (node (node (lf 14027071633) (lf 116556554731548) (lf 14027071633) (lf 14027071633)) (node (lf 9002857884217955877012) (lf 119855089664078) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610245099679) (lf 7674692299359418548256) (lf 122610245099679) (lf 122610245099679)) (lf 3440987)) (node (node (lf 50031738707979) (lf 918821193858514974) (lf 50031738707979) (lf 50031738707979)) (node (lf 1548473) (lf 138003474776124) (lf 1548473) (lf 1548473)) (lf 1024109) (lf 102263641554972)) (node (node (lf 56628003282983) (lf 954858785225736238) (lf 56628003282983) (lf 56628003282983)) (node (lf 6107521035) (lf 747675606019424270) (lf 6107521035) (lf 6107521035)) (lf 974951) (lf 116557158711350))) (node (node (node (lf 2885902347) (lf 918828887084204060) (lf 2885902347) (lf 2885902347)) (node (lf 3288719401) (lf 918836587021303866) (lf 3288719401) (lf 3288719401)) (node (lf 12618104419557713788950) (lf 999917874599100438) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3162419)) (node (node (lf 117110136283283) (lf 7527046288075924013086) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825655833) (lf 117656066490454) (lf 3825655833) (lf 3825655833)) (node (lf 1712289) (lf 990910676015448096) (lf 1712289) (lf 1712289)) (lf 3539307)) (node (node (lf 34636831121435) (lf 1035914784036143134) (lf 34636831121435) (lf 34636831121435)) (node (lf 1613893) (lf 6936642381429482881036) (lf 1613893) (lf 1613893)) (lf 7449927727) (lf 783713205641134110)) (node (node (lf 3825606697) (lf 8043618184630142189620) (lf 3825606697) (lf 3825606697)) (node (lf 121509793800333) (lf 990906276760911886) (lf 121509793800333) (lf 121509793800333)) (lf 1024123) (lf 102262903357445)))) (node (node (node (node (lf 1597579) (lf 8456355845) (lf 1597579) (lf 1597579)) (node (lf 11611234467) (lf 98964503232564) (lf 11611234467) (lf 11611234467)) (node (lf 1728595) (lf 1044923084412551188) (lf 1728595) (lf 1728595)) (lf 3416479)) (node (node (lf 81604190059559036492267526) (lf 112155286749212) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12550840499) (lf 1035930177198932026) (lf 12550840499) (lf 12550840499)) (node (lf 5973401685) (lf 120958896013338) (lf 5973401685) (lf 5973401685)) (lf 3195205)) (node (node (lf 963857191810515078) (lf 7896017198347805163550) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 137451504287914) (lf 122055320952846) (lf 137451504287914) (lf 137451504287914)) (node (lf 15638249672) (lf 120958090723376) (lf 15638249672) (lf 15638249672)) (lf 3219847)) (node (node (lf 10625473221738958618640) (lf 94566322126892) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 118210990497987) (lf 6789140486433576091660) (lf 118210990497987) (lf 118210990497987)) (lf 2023669) (lf 954857687928700972))) (node (node (node (lf 581639) (lf 119855089664005) (lf 581639) (lf 581639)) (node (lf 103915460059277) (lf 116553870327862) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698569875) (lf 122055723302932) (lf 14698569875) (lf 14698569875)) (lf 3326223)) (node (node (lf 5435957261) (lf 102263037575196) (lf 5435957261) (lf 5435957261)) (node (lf 103915996995733) (lf 981896877275037772) (lf 103915996995733) (lf 103915996995733)) (node (lf 1126021967399051474) (lf 999889287967440928) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3375445)) (node (node (lf 10805780629) (lf 7896044219945569435678) (lf 10805780629) (lf 10805780629)) (node (lf 103916332548268) (lf 138004279853088) (lf 103916332548268) (lf 103916332548268)) (node (lf 1958125) (lf 122059749982270) (lf 1958125) (lf 1958125)) (lf 86870478536732)) (node (node (lf 12013854883) (lf 95664222945326) (lf 12013854883) (lf 12013854883)) (node (lf 15638012103) (lf 990910674673270796) (lf 15638012103) (lf 15638012103)) (lf 958565) (lf 98964972421172))) (node (node (node (lf 1646725) (lf 837756396002066460) (lf 1646725) (lf 1646725)) (node (lf 91277957943850287122169870) (lf 119855089664054) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704738771093) (lf 999887088273063958) (lf 134704738771093) (lf 134704738771093)) (lf 3195173)) (node (node (lf 1812111379) (lf 119853479051292) (lf 1812111379) (lf 1812111379)) (node (lf 31339772796951) (lf 126452293746766) (lf 31339772796951) (lf 31339772796951)) (node (lf 14967087265) (lf 120957016981536) (lf 14967087265) (lf 14967087265)) (lf 3318163)) (node (node (lf 15944730714125) (lf 86869874950174) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515697) (lf 16846127166) (lf 1515697) (lf 1515697)) (lf 7315693645) (lf 119855693643804)) (node (node (lf 88859811084653856798556166) (lf 963865986091106350) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 720654009865863182) (lf 1679437) (lf 1679437)) (lf 8523800663) (lf 9060712502))) (node (node (node (lf 13624254603) (lf 981879282806915100) (lf 13624254603) (lf 13624254603)) (node (lf 11215841098488869093392) (lf 102261292908602) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441649815) (lf 87965091233818) (lf 119311441649815) (lf 119311441649815)) (lf 3424567)) (node (node (lf 7822230218758660702340) (lf 774706004037566494) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716906541208) (lf 1035947767908565082) (lf 101716906541208) (lf 101716906541208)) (node (lf 811075) (lf 127558114082848) (lf 811075) (lf 811075)) (lf 3441009)) (node (node (lf 17044242358287) (lf 810742496161595436) (lf 17044242358287) (lf 17044242358287)) (node (lf 97926090784102505085681668) (lf 6124994649384040972300) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16040911023) (lf 954849991481524254)) (node (node (lf 15637749927) (lf 8043699249423435006004) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898083468) (lf 6789077440436839301140) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2056411) (lf 102263037575175))))) (node (node (node (node (node (lf 155659) (lf 112159112331340) (lf 155659) (lf 155659)) (node (lf 15637815465) (lf 98964368638004) (lf 15637815465) (lf 15637815465)) (node (lf 12322920481182758551566) (lf 936830091722440724) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 1711436586065690684)) (node (node (lf 42334217805837) (lf 95665833492508) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686289) (lf 954865383906115642) (lf 11879686289) (lf 11879686289)) (node (lf 135804653068487) (lf 120957285203994) (lf 135804653068487) (lf 135804653068487)) (lf 3309881)) (node (node (lf 84022336846697872777953286) (lf 6862972508620426952734) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638576050203) (lf 119855224160346) (lf 34638576050203) (lf 34638576050203)) (node (lf 13134604257418382426180) (lf 120957285416996) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3391859)) (node (node (lf 88521357582479) (lf 94563234922540) (lf 88521357582479) (lf 88521357582479)) (node (lf 7822338331541218279556) (lf 828739301008424972) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 202317387923504) (lf 86870345089054))) (node (node (node (lf 106501) (lf 116556554731527) (lf 106501) (lf 106501)) (node (lf 11745452171) (lf 981886979388424246) (lf 11745452171) (lf 11745452171)) (node (lf 5839151123) (lf 6936768486617095995412) (lf 5839151123) (lf 5839151123)) (lf 3227913)) (node (node (lf 711647915559436422) (lf 6711328796) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 837768498751226002) (lf 1035940071326990412) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12691760790363645214744) (lf 120959432949786) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3162439)) (node (node (lf 5972893719) (lf 918821190502891550) (lf 5972893719) (lf 5972893719)) (node (lf 33539064438813) (lf 846759199962005526) (lf 33539064438813) (lf 33539064438813)) (node (lf 909421) (lf 990895284463042616) (lf 909421) (lf 909421)) (lf 3473789)) (node (node (lf 1297054836503805968) (lf 963864886713696300) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 8486466154191170060422) (lf 990888684440387596) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2023651) (lf 94566926483500))) (node (node (node (lf 204817) (lf 119855223881735) (lf 204817) (lf 204817)) (node (lf 8707709976289488486564) (lf 8456355894) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933972254741) (lf 999917874464882708) (lf 48933972254741) (lf 48933972254741)) (lf 3211543)) (node (node (lf 10805715087) (lf 112158508154908) (lf 10805715087) (lf 10805715087)) (node (lf 134702591025301) (lf 112158642765900) (lf 134702591025301) (lf 134702591025301)) (node (lf 14832853197) (lf 6789194540624220913696) (lf 14832853197) (lf 14832853197)) (lf 3424599)) (node (node (lf 32437673631771) (lf 918821190637289502) (lf 32437673631771) (lf 32437673631771)) (node (lf 69823216705583) (lf 846777891659677752) (lf 69823216705583) (lf 69823216705583)) (node (lf 1958059) (lf 122060556255302) (lf 1958059) (lf 1958059)) (lf 98964972404764)) (node (node (lf 88255274414891845003001860) (lf 837765194913890350) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638077641) (lf 990873291411587086) (lf 15638077641) (lf 15638077641)) (lf 8389566517) (lf 98964972994612))) (node (node (node (lf 1646745) (lf 981871586225405980) (lf 1646745) (lf 1646745)) (node (lf 131403384938639) (lf 126452293746742) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002018649834406036) (lf 999902481436082198) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3227943)) (node (node (lf 14161191059) (lf 126452159528988) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 981901275455766612) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832836817) (lf 990899680899006496) (lf 14832836817) (lf 14832836817)) (lf 3457381)) (node (node (lf 33537319477261) (lf 963857189998084126) (lf 33537319477261) (lf 33537319477261)) (node (lf 5570601027) (lf 6124958620587021942796) (lf 5570601027) (lf 5570601027)) (lf 15906480301) (lf 8455946245)) (node (node (lf 1035920284480454790) (lf 95665968349230) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249124496039062568972) (lf 990888684574605326) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 16577781975) (lf 102263641718842)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112159112544332) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3020251171) (lf 963869284625989684) (lf 3020251171) (lf 3020251171)) (node (lf 5436465169) (lf 6493974571253223391252) (lf 5436465169) (lf 5436465169)) (lf 1720444884832075838)) (node (node (lf 112711552868493) (lf 98961281417244) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959857203) (lf 963872583160873018) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571270) (lf 120957419438106) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3473723)) (node (node (lf 118207768879251) (lf 8043564129339985739806) (lf 118207768879251) (lf 118207768879251)) (node (lf 94905178124558541550600218) (lf 126452293927014) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 13208400242012121219110) (lf 1044931881713664038) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3252619)) (node (node (lf 87971601760398) (lf 8043618180232095678508) (lf 87971601760398) (lf 87971601760398)) (node (lf 1630279) (lf 127552744275980) (lf 1630279) (lf 1630279)) (lf 974947) (lf 86870345105438))) (node (node (node (lf 1155205) (lf 117656670470230) (lf 1155205) (lf 1155205)) (node (lf 26941055131685) (lf 112155421147190) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698586323) (lf 1044936278552281108) (lf 14698586323) (lf 14698586323)) (lf 3195149)) (node (node (lf 1187857) (lf 918836583665713180) (lf 1187857) (lf 1187857)) (node (lf 33538930286613) (lf 954875279510765644) (lf 33538930286613) (lf 33538930286613)) (node (lf 977398781112287384) (lf 122059749982234) (lf 977398781112287384) (lf 977398781112287384)) (lf 3342663)) (node (node (lf 3825475609) (lf 981871586225602590) (lf 3825475609) (lf 3825475609)) (node (lf 68723570810925) (lf 16846127130) (lf 68723570810925) (lf 68723570810925)) (node (lf 909411) (lf 120958896029756) (lf 909411) (lf 909411)) (lf 3383707)) (node (node (lf 2617548835) (lf 94566322307116) (lf 2617548835) (lf 2617548835)) (node (lf 5973286983) (lf 990895281510252556) (lf 5973286983) (lf 5973286983)) (lf 2056371) (lf 837765197128482862))) (node (node (node (lf 1187975) (lf 9060728932) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488437388) (lf 116556688949302) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12544308434414017740820) (lf 747680004065935382) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3490077)) (node (node (lf 11879456909) (lf 8322138140) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424759972) (lf 117656066375758) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967070935) (lf 7969822190140798730272) (lf 14967070935) (lf 14967070935)) (lf 3277145)) (node (node (lf 50029859659787) (lf 918821192113684510) (lf 50029859659787) (lf 50029859659787)) (node (lf 69823216672799) (lf 936852083230507068) (lf 69823216672799) (lf 69823216672799)) (lf 1663147) (lf 3624108039)) (node (node (lf 774711505958748292) (lf 918829989817319470) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 6107553867) (lf 990874390923231246) (lf 6107553867) (lf 6107553867)) (lf 16443408564) (lf 112159112134710))) (node (node (node (lf 1006739467) (lf 810742494416699420) (lf 1006739467) (lf 1006739467)) (node (lf 1071953480082833550) (lf 7896125300132025040954) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1761367) (lf 990906277297782806) (lf 1761367) (lf 1761367)) (lf 3457327)) (node (node (lf 46732801187861) (lf 6641602572536254922782) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 116556689277012) (lf 1515577) (lf 1515577)) (node (lf 1810593) (lf 990906277968871456) (lf 1810593) (lf 1810593)) (lf 3457383)) (node (node (lf 1302559) (lf 981871588641816606) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 6051198665889813790732) (lf 13624729795) (lf 13624729795)) (lf 909359) (lf 783713199668314117)) (node (node (lf 3825541159) (lf 98964368441396) (lf 3825541159) (lf 3825541159)) (node (lf 114912724033677) (lf 120955809021966) (lf 114912724033677) (lf 114912724033677)) (lf 1693418338862694456) (lf 981886982274367546)))) (node (node (node (node (lf 1204359) (lf 8926298190) (lf 1204359) (lf 1204359)) (node (lf 3959775267) (lf 981883683269722164) (lf 3959775267) (lf 3959775267)) (node (lf 14027432137) (lf 7969714097152671875092) (lf 14027432137) (lf 14027432137)) (lf 3227907)) (node (node (lf 918828891447050372) (lf 98964368424988) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3959840803) (lf 981886981804605498) (lf 3959840803) (lf 3959840803)) (node (lf 9076798002144061472918) (lf 120958627545114) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3350935)) (node (node (lf 7895918115861830975622) (lf 810734797969588254) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 137451571470514) (lf 138003474382860) (lf 137451571470514) (lf 137451571470514)) (node (lf 128108608413863) (lf 122056931262502) (lf 128108608413863) (lf 128108608413863)) (lf 3449251)) (node (node (lf 999887088878010510) (lf 963864884029276204) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 98530627489893313900199942) (lf 990879888347234316) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 811059) (lf 94566925910060))) (node (node (node (lf 122887) (lf 117656200593413) (lf 122887) (lf 122887)) (node (lf 90673421238059478307651620) (lf 112156897542198) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430134467) (lf 1044938477575569428) (lf 14430134467) (lf 14430134467)) (lf 3211535)) (node (node (lf 5435957263) (lf 981886979388424220) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025198314593337364) (lf 963882478765523020) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1558312547386998810) (lf 15571058714) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3457359)) (node (node (lf 10805780631) (lf 86869874753566) (lf 10805780631) (lf 10805780631)) (node (lf 12685107381) (lf 138003474546720) (lf 12685107381) (lf 12685107381)) (node (lf 811051) (lf 999917877149237308) (lf 811051) (lf 811051)) (lf 3506559)) (node (node (lf 11208532131) (lf 837765192095285294) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 127552744570892) (lf 13490512069) (lf 13490512069)) (lf 9224480056518695862450) (lf 95666438111278))) (node (node (node (lf 1187973) (lf 8456732679) (lf 1187973) (lf 1187973)) (node (lf 34637904994319) (lf 117656066375734) (lf 34637904994319) (lf 34637904994319)) (node (lf 134705007239381) (lf 6125039690877872898070) (lf 134705007239381) (lf 134705007239381)) (lf 3244321)) (node (node (lf 14027202705) (lf 116556688949276) (lf 14027202705) (lf 14027202705)) (node (lf 9002857885867424645268) (lf 119855223881806) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610177982622) (lf 990895282852429856) (lf 122610177982622) (lf 122610177982622)) (lf 3473755)) (node (node (lf 18143888236565) (lf 954849988058923038) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685025441) (lf 122058407960636) (lf 12685025441) (lf 12685025441)) (lf 893005) (lf 112159112134684)) (node (node (lf 56628540137507) (lf 954858786836348974) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698520779) (lf 78069486534670) (lf 14698520779) (lf 14698520779)) (lf 974935) (lf 119855693643830))) (node (node (node (lf 5033385995) (lf 94563234840604) (lf 5033385995) (lf 5033385995)) (node (lf 3288719377) (lf 954865381221711930) (lf 3288719377) (lf 3288719377)) (node (lf 119311441748119) (lf 122060555862038) (lf 119311441748119) (lf 119311441748119)) (lf 3424565)) (node (node (lf 117110136316053) (lf 774706002561171486) (lf 117110136316053) (lf 117110136316053)) (node (lf 11511025036863824265240) (lf 117656200708182) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 999920078052524192) (lf 999917875270189088) (lf 999920078052524192) (lf 999920078052524192)) (lf 3285391)) (node (node (lf 18144022421519) (lf 1035914784170360862) (lf 18144022421519) (lf 18144022421519)) (node (lf 55531042021443) (lf 990873291277369356) (lf 55531042021443) (lf 55531042021443)) (lf 8523735119) (lf 86865042718725)) (node (node (lf 11342766245) (lf 837768495059386420) (lf 11342766245) (lf 11342766245)) (node (lf 130306960629901) (lf 999913476015652878) (lf 130306960629901) (lf 130306960629901)) (lf 1040507) (lf 102263507877946)))) (node (node (node (node (lf 1335443) (lf 8926511182) (lf 1335443) (lf 1335443)) (node (lf 12550774955) (lf 918836583665713206) (lf 12550774955) (lf 12550774955)) (node (lf 5839167571) (lf 7231862348601457147924) (lf 5839167571) (lf 5839167571)) (lf 3514795)) (node (node (lf 81605370651179753903570950) (lf 5234933788) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12148170915) (lf 1035930177333149754) (lf 12148170915) (lf 12148170915)) (node (lf 5973401673) (lf 122058407641114) (lf 5973401673) (lf 5973401673)) (lf 3227973)) (node (node (lf 1253401) (lf 8043591150937750011934) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 1130500273425743892) (lf 1548349) (lf 1548349)) (node (lf 15638249640) (lf 122057602351152) (lf 15638249640) (lf 15638249640)) (lf 3375485)) (node (node (lf 10625473221738958618640) (lf 954857687324721196) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 127008023060679) (lf 6936714439023520940044) (lf 127008023060679) (lf 127008023060679)) (lf 2007267) (lf 963864887183458348))) (node (node (node (lf 1171591) (lf 119855693922394) (lf 1171591) (lf 1171591)) (node (lf 103915728511141) (lf 117653516173366) (lf 103915728511141) (lf 103915728511141)) (node (lf 1744981) (lf 127553281441812) (lf 1744981) (lf 1744981)) (lf 3195157)) (node (node (lf 3288604689) (lf 112155421147164) (lf 3288604689) (lf 3288604689)) (node (lf 99517816152213) (lf 981896877409255500) (lf 99517816152213) (lf 99517816152213)) (node (lf 1126021967399051466) (lf 6494001599448057430048) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3424597)) (node (node (lf 12416393365) (lf 8043618172535514284062) (lf 12416393365) (lf 12416393365)) (node (lf 34638576148527) (lf 846766896543399972) (lf 34638576148527) (lf 34638576148527)) (node (lf 1941707) (lf 122060286918718) (lf 1941707) (lf 1941707)) (lf 94566925828124)) (node (node (lf 8338730055520019054755) (lf 95665833558062) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399365) (lf 999917873928011788) (lf 14027399365) (lf 14027399365)) (lf 958549) (lf 837768495663366196))) (node (node (node (lf 1253521) (lf 918821190502694940) (lf 1253521) (lf 1253521)) (node (lf 91277957943849737030778894) (lf 119855223881782) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510330671253) (lf 990883187553255446) (lf 121510330671253) (lf 121510330671253)) (lf 3227941)) (node (node (lf 1812127763) (lf 119855089664028) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930791) (lf 8456732750) (lf 34638441930791) (lf 34638441930791)) (node (lf 14967054545) (lf 122056528609312) (lf 14967054545) (lf 14967054545)) (lf 3514795)) (node (node (lf 33537051025429) (lf 7896161313535881281566) (lf 33537051025429) (lf 33537051025429)) (node (lf 1515681) (lf 14898978878) (lf 1515681) (lf 1515681)) (lf 7315693613) (lf 8321728517)) (node (node (lf 88859811120682653817520134) (lf 963865986225324078) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921925) (lf 990879888481452046) (lf 44535388921925) (lf 44535388921925)) (lf 8523800631) (lf 8926511158))) (node (node (node (lf 11476787339) (lf 94564711235612) (lf 11476787339) (lf 11476787339)) (node (lf 11879702701) (lf 102262903521338) (lf 11879702701) (lf 11879702701)) (node (lf 135804250415255) (lf 936836688792256538) (lf 135804250415255) (lf 135804250415255)) (lf 3178809)) (node (node (lf 954862087049461892) (lf 774706005648179230) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1531963) (lf 119855089746010) (lf 1531963) (lf 1531963)) (node (lf 811043) (lf 1044931881579446308) (lf 811043) (lf 811043)) (lf 3457393)) (node (node (lf 34636696870935) (lf 8043591158634331406380) (lf 34636696870935) (lf 34636696870935)) (node (lf 97926681079912863791333380) (lf 675616914080448524) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 202317522370640) (lf 963857190736281630)) (node (node (lf 11879653541) (lf 918833288352202804) (lf 11879653541) (lf 11879653541)) (node (lf 44535523139655) (lf 7969669061156398088212) (lf 44535523139655) (lf 44535523139655)) (lf 2056379) (lf 112159112151116))))))
set_option maxRecDepth 524288 in
private def p21226 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x79602181e483cf010c0f343a5808a0e921d1c0450745073e01981ce897f17f425f44bd8bfa12f2261c5fd098512ee2fe84ba898317f42604097805e025a049c02f012506fe28281be86e7140c1b940ff806203fa07dc03101f503e601880f8815300fc05440ad807e02b26bcc0311af1045e02081168233010408c411d8082047208dc041023502ae01f80aa814b00fc05240a7807e029a04ac02f01290266017809881fb00c407e411580820452080c0310201146e280851a8a33140428c41cd806607320e8c03303a10e2601a8388870f00d41c3438d806a0e321c5c03507150c5e2ff8316863317fc18c431b8bfe0c6a6b0c5f51ac138ce2fa8e329bf317f46fc46138c26003a2a5c54b045608a42db8437886e10e40124e378ae2143a1b7c36f074938d604080a6846f157c0e182369c6717e42fb8b069c6310b42344e2f87760f041b94cd382ae058c5c54cbd997a306c1588cd29a7b2fc469e84011a7538b66408c5b02fa2f7a2f1c7970f260cfc3cc457589f615d42f181d90a1d1a262fa86889b3f170c2ad86038bea180a335c7010cd5356e1e78d50972331e4607815d172118162fa860499c308546ad4c3f884612d2344c6031b3e1a2235bc7010d6d2ede61f8bb702c6338263dcb89172a057463d4b8982ae058c5c442a7854e16da373c5fb042a0cfc1854679856a1b9c38086788e131c5c20e87089af735ec2cd4e2b8e021b9a70dc5710a19189e38786270099383e707804c8c4b013431281c48e0f1b9438b87248d931b24322c71b0c891b2e39187070b35067e0cf86499c36192231fc6cb0e3a18fa714c657034d389e06d81089c4b04ec08a4e23851e0a444f7467d8e2e19f2710c5c91c3f1c5c384c7090b351b3638786cc9c3b194c31ac71b0c69386e38786569c331bbc3474e17867e29a2317c71d0c5d38561a18347137d384e19483250f29384606a806a8c4b19743124629809a18a43674e0f8c4e1c3c35d465f8e1e197a706c84d109e01aa705c14300d518066a885c50a561802236c1f10389119623285a108d90dc61b8836908c538262fd83430c191b1e38b86c69c0f035c0354d7d8bf6052c6be4e058d321a4a377c7010ddd36be2fd83431b5d1cb62fd829106820c2a344c72d0d12182e2fb860b0b260c2a701cd750e3d3806138826a9bff176c2b886089bcf0e542864dcb9bce372a6fec5a30546118c1c180249bf70f0c0354df987ae10bc26484c09bef18a402646838e1e1a0a343c6dd0d0d37d621184749bd712a46f54df38ad61b426f8c6210c1137be2b586088de71bcc29d4dcf8bfe16d415182a51b9e130a390c43b0049187630e87209b63102c2c146218bf21cb439886210c3a1c7c3698db10a56181a6dbc5f9079a15846db4ded8bfe089418c46d18bf2379c3688dca9bd710b42494da78b4616d423346d18da2182431085891b4d37a639786d09b9717e425b84b50a62372a307c5770c1d18362ef860c9bcf17d439687310c42187438f86d3096e12d4295858b0c0137962b585df0c113776177827106c537262b18ddd0c1110ce218843300490c762ff831c892f17fc6e44491892e16a42484de38af217dc2ef834d0c1537862fb86011ada377e2fb85db0ae2182a288c4fb0a2137766b686068de31884378853a8db314ec38f872f0de1187e30f86d89bb715846ecc5f71baa18046ebc71f0c421b443968d669bab0f3c2bb85f70b12162c3048d710965374e39186d29ba30f6c6e7c3d9004935c66b886d29b9b1bb43994dcb8b2218226e4c43509aa130a6e3c5dd0c1137166df8dc38e4e1ad638086b49b831cd43044dbf8ab2102c1e5808707c936f62c08dbb8e421c8c37d4db99a9e1be26c6c5671b1936de398861d0da61cb4310871f0c02162c2594db58ad636ce2fb860a9adb367c39646ed8e2e1bb212dc20d04e6096a308cd6d0c2136c62fc84b30b1618126d7c291061536b610a8291062536ae2aa8da98bea1802304c5f70c11369e38f86009b4712cc1f28da30da136963968da38e5e1ac26d0c6d11b3f1cbc38f466f8e0219ba6cec0ad0156006402f81169b3707942be81e69b33010c0f2857d1b0118a637b86289b2f0da41d242d7806607dc0db81d0859b0b342d182d69b2b10d425e4d9381720672072c0e701ca16da18ac29d062936461dc841a9b1f16ac2da848e99f333e41da8cf2874f145c1de83a69b1b17fc10f85509b17050c1e48d8a874f010c1d34d8b808607ec0354d8983ea0bda6c3c21b0ace0f5c2a843a783ce008c1d34d858122024c6c1c567048d024601780908cbb1c7432e4d8183ee010c0db81e68d4f1c6c3534d7f882e01aa6bec3110b3212e26bdc7090e2e1a326bcc0e301fd35de21a85fd09860f641d24d758e5e1a226b9c5f70522177c1898d5f0c1535c630e87308a3f147c2614d6f8bfe087c19c83188d1717dc34586910c3a187c39886d90c1214c425b423b8aca08ea6b6cd5f061d35ae14e82d49ad317f41eb84c09acf17dc2bb83cf0c1216442594d658bee0d240a3832704220c3a6b1c151062535862e38563065e180a6afc7311abb1c8c345423b810e08ea6adc28f061535661e185229aaf17dc36886d30c42187438f87310c02149c30446b98c6a1c6c35c4d558b7615843014d5385220c426a8c5f9084212ca6a7c72f0e59147e21d843d0049147628e80690a3d) (q (ReplayFast.packedGroup 6 0x3b2a79acd4f1b651c0e33687028393093c12581c904420092799c32b0c0d3cc636e85809e5f177c4424f2d9a9e1822795c5c7064a180a794cdb90c11152e2ff854a9dfb36e42bf469d8b8a36a2087c01f0032043c77e40eb8232003607580e90b6d001e00680070802027c1cb863d8d3a18f2793c22303c60ff62be826a87f70ff429f83fa87ef0fdc1f5855085470a8c114831a9e4b04f407d4ebd84ce3af2791c027017a186a1f6c3ed07113c8628983a49e373c6c32d463386fa1a5c3194e1b87ae386a75ec5671d7936f62aa8dbc9e3f14fc2a7824687e70fcc20d4f1d83e600ac01c81251bed3c6e33281dc8597080c00f80e50596074278cc1f703c93c5e23e81189e2b12241d14f1380ca1492788c079018a029a305c6e50d1e1cd4305458f8b1e165c787cdb31abf357c1854dbd9b7a36a26fdc0351bf53c3635f85ec9e17173421984689e13149c6d94f078c561c42782c7070a0d3c0e06f81069e0301cc04f4eff8cc6188a506c5bf0b82283277ec43709253bee2d585b509253be635f87329def06bc0e24ef586663bce2b186069de305040804eef9ada181a776cd6d0c093bae09b811a9dd3031c0554ee78af236ca5eec17d17b93b9633b82b69dc703bc15b4ee1863a0a9408e4edf8b76181276ec41f1d513b6e2e28e269db3089418e4ed7879a0f9a76ac5d31b693b4e2ad8eb69da30a34175425d841a0972767c5d31d6d3b362e685b69d9707042844ec9838617242844ec7869e1832762c3511b69180621086008e030c943804e8186723a02761c5d51c3d3b0610d824a9d7f086c1364ebd8436154275dc4210969152e14e854b06293ae66b884b69d6f36a475acd6d1b693ace2a5831a9d63179c2db4eaf8a6a12ca756c07900493aae2dd8da89d53041423ac49d08e9112e24e844a9d4f04d408a4ea59b9a15d2751c29d062d3a8611583189d3f09c412e4e9d844a39aa74dc3311d33171c3024e978d7e17ba12ec09b0af6097274ac11d01d20c5a749c62b0e3d3a462dd8dfc9d1f153c1254e8d85220c32745c13b02353a26216846687070e0c2314e87828e0c32742c29d05a13a0e09b81148c03174c3004e81843e0c6a73fc29d0b6d39f62e985bb1aad39ee2ad85c31b5139e603f80ac9cef087c7354e75845208ac2194e7380f60242738c1c9048d39b621086009aef0f5c6bb4e6b866e0c526abcd57096614ac2988e6a8b97172c70f46018b8a18046ab84b30e6239b2737cd4f096639b629886089cd71824734c7310c3a36a2733cd6d0c0539960dc81cc8d831b043944e6386d20e8a730c6031c060c3272fc42d08c5028611380a104d939763948da89cb7374c2594e598b8a37f272bc37d0d2e013272ac5bd0a0d394e38b85eb0d861c42728c6bf0bd5393e17782ce9c9b18743894e4b82720452724c5bd0bd9391e136826f0446079a722c6c70da9390e33986229c8304fc07c4e3f844a0c6a71ec0e501f135462ae8d509c6f36843014e278ac6180a300cdd30c3a180231bc6150c6d0a0e322861a85030a0c140806a9c37132421784ba9bfb15846d44de79b4218126e4c5bb1b5b15846c28da39b4236a26cec0cb015536162118d7d879a12ca6bbc4c7097535ce1e784b29ac70a1c142806a9aa70f3425b4d5186f6141a670c0c9015530fe24e85ea97130f346a84739854a37f2397c5f91b451c8e2fa8dc88e3b0f346be46018bea180228fc5fd0a3d1c6e0178d848e2f17846f34715808a35da387c5fb1ac51c361a18d728e1713ec71b470582ca2e22380c5fb19c11bfe01c8e268def13ec70d46f58bee30fa236c02b08d9096e2b7825a8de701046ce46e9867e36b2306c5f70c190c3e2fd830e8a0f13e428340f1805203c2286c4fb0a19071e01581c6838b00ac0e2437f805a0dfa1bec02d06f90e0601683808117009c0454089804e0222085c0390215042601c8108821b00e408641078072041a04ec0370139027e01b809e83bb00ec0ee41df8076077a0edc03b03b503ce01480f28dc717ec6a94399807a0e621cdc03d07350e5e01e83968dbf1c8c371462b8e5e18aa361c72f0dd11ab639786c28cf71cbc33d46198dee1862350c6f70d41198637b86608ce31bdc338463b8dee18ea355c6f70d59185e38786168d3f1c3c34f46678e1e199a34cc70f0d5519b634c866c8ca31a6432846c18dbe1b02327c6df0c9d1b9638086f28dbb1c0437f46bf8e2e1c5233bc7170ced1abe38b86be8d4b1c5c37246978d2e1a9234ec6970d5d19ce36e86728cd31b7433446638dba198a30ac71d0c2919d638e869c85371c6c14d46138e36184a332c71b0cc9166e386859a8c5b1c2c2cd462b8e0a166a29dc6f50a750a6e33a829a809b18b402646238c56013230dc6230099003e30d800e8c33186400746178c2e003a30ac615001d18461a385790bee052c10a86108d271a4c34c87391b6538ee2b4850f89f6143a369c34902a20c342cc85f7061e14e42c985331b661cc439186d30971183e2fb860e861717ec18543138bf60c4a186c5fb06190c462fd83108c0f17d43034d558bea355225bc5f9096d12ce2fc84b2896b17e425a44b98bf212e2284c4f90a11142e27c850a86df01141b74e35807e38d2717c5031c5d38960208e249b3307dc6cc4d9b8086366a6cbc0451b2d38e62bb8dc69b2b17f46ca43158bfe0c521d3c1fd074d) (ReplayFast.packedGroup 6 0x3cea80dc3cd0971024e03d80928cf70bac33d8710a0331764456438d819e02621b5c36b0719405e46d90158bae12742f75013808a0e8401246c38d861be2808c24b1f7609a2807c24b1f763afa0cbc041007e065a806c5b5098112666c78e250931402e2fc84210d95394e2df8e52a0131344390453b879a14ec3728e050dae1c7272dcdc70846396c3984ecb8b7a154c7988ed504e21cd476582469e7b167479e4e71843a39c2118ce2b0dba142411885809e8715f47a1826aa00f089418a5005815a01fc18d411781c6045a801c55b0b8614226e8c5b505423744261443d897a12fc21e8fff87b600926bfc43b07b212ea20cc4191afd097e7988ed504ea09dc39a8fff0cde00ec01b825e8e5b180c701872ca0030cac19488789fff3b5439a8e2b1caa1ccc35f8f310ba63ff42f581331f4e1a146c44dcb8292372a7fecf0d1da93cc62b585531e623b527f6ce670e3e14cc7f645c98b923fda7a9c4351ea51a3e2fb8579042a0d1c372868f0dae0c4c2cc84b89e6f157c2e48ff71e6e3b225cfc087065a2e7a7fdc34d1df33fdc395cef91da919b6197820d04e6358411b866d0e55399e7338db28e033cac70187009ff30a3c1918e869e8b0a3c1908f449fef0bc47fac5d90bd93ace2ff8eb28e7316d439c4e698aaa39a27f7c5551fdd0df61d9837c81fb04fc07e4229845608a2754c5e51d511cbe1e6872e8d27177c349419f81be067a7d5c1231f553fce2e98fd8800f02dc003410f80b2043a753c0e31d4d0e562bb83948b1f14bc2c74edd8bca3b727bac2911ee9042e093810a8d4301043504fb182563ec27d7c0bb1f5d0fce06883f29ab3080c6ac43ed878e0fb2008c0f500210aee10082ba9f9b08247e64ff187860e227e4c1fd1f913bde0f58ef69cab154c72a4f21877a3c8238bc5730e2d3c561dc8f148e17176c38546ff82421bfa37bc5db0ded1ba62fd86e89f6f01e47db4261819209827cbc0c51f2d0dbe1dc836e9b3306dc6cc4d97876e365a349c3430d2636ba7bac21106860c2a734ce691ee93f761508fdc9fdf399c7ba40f3825a03ca7f6cd7506153fae0a584b69fd312dc6b88db29fcf149c2968f0e9c17081470541cd83fe0732163c13f02020b1c0724461876a030c30d445588aa11842db410b88e6037c08546b98d7210527f2c17316d53f8e29e8547048d3f8633886589fbf032c0544fcf81a23f3a7eec29f00493c660db8f189c2315841e683e28d4304dc708437d8d420df273fc5ff1cfd09be1e583e284d309bc2a3826897e72fe42398bf28a171c9c715850a81cf04f407d80e70981394e2f0849d1ca53f6e2aa8f2a9fb316ec7b64fd7842a1c327eac1af03b53f4e01683b11bed3f461dd806a9f9f0fbc0494f9d81a23e72648c0cb014d093e0ab8c90848b09142a0824e9e17017c17e40118032005c008801f1e151a8635084a69f9b050c17e4fcb87363ed41c04fc98a2e079a7e3c3b90745192632481a49f8b03347e1c3f501253f060a183c9095d3efe06380a6870f0da41db8386811302f41f080889f7b01c4044419f824605c40cf81088d0f1a1c3264fbb80f203140494791885e12f23c7c7910f1e01aa072c0e501f50b1616282b90b6d0aee15c81d081fb03f415d82c70b6d01ee03d807d0aa13de612c809c83ef07dc7bc4fb9830e3c427dbc0c501213ed633a86a89f670db41c64fb181ba0ac40784faf8466022a7d6c03b0c7f188c34382f681e703cc31f84a69f5707cc17082f69f5307ac0d781c69f0f02fc7c3426180fe09840544e63876e398a7d3c02d076637da5b5c07301391c163828b6b02b62dd27d2c12101b6041a005c00b03893e8e32080f29f4304d407180fa9f3f140428e4f9d87e2024a7cdc1af0c493e667c980fa9f2f01e40544f958aa63bf2364c1090d92129a7c0c1351f013e4e00c80929f23048c0844f8f8a7212e23a4c20303a11d1e21184b48e8b1d1c3a4806a8e871d0c3a2806a9f1b04fc0804f8b8e623e266ae830c9f0f189c7bf4e439c8609f27c2c2d704d5116622c8ef09f070f3c25b46298c52129a78bc13b1e2d3e0607180f88d431a843674f7f8cae06927bec0e3026a04627bcc1b7039909362b3824c8333010401f81988e43373c7bc42298a9e08a439084ba9ef70f5c26384be9ef33ddc18e4dcf8b6a373a7bbc54f045208ac28f4e979d2e1cca7bac5df1b653cb679687109ee7179c2a54f718a02179c766c42d1d993dbe2ee84231aad3db673386089b43108c6d0400f8d2e003a38bc4fb0e2d36866d48da11ae53dae6d48e4d0bd5397630f85551cb93da600f81e49ecf187479c4e538ada13ec7294f658d861c7a7b1c7270dba15fa797cf2f1111373e26183db1b9d3d8621a848e9ebf179c2474e298c4e38a27aece691c713d6e24b854f06393d6615685089e5f3cbc2b586090e62187479c88869eaf1c7c6a78dfe9eab133c6ca4f53899e35da7a8cd4f1e81394672887329e9f36cc299830a9e9b19dc35f8e1f056e110c2f745198bce14627a5c28d0c550e561ca8e391e931cd435b84029e8f35cc30f87290c0d3d16108830a9e8709c42c047378c3e1cdc7a0c56b1e7f174c3044efd8ad6174c77e8db29c9f1cd43998e2b0d7e14242f681c11c9d3cf62d582ce9e633cc439a46df8dbe1bea786cf0d0e653cee2848f370bd93ce62aa8eaa9e6f1b7c3894ecb9c56))) (q (ReplayFast.packedGroup 6 0x277c16d856f04b636f44d38271043e360a427cc3f0e221ab476e480d88da20342368b0d1ea621365638835a0762b7a406cf530b7e1554418880d1b5120c62aa85bf1ea636a439286771dc61c9c71584cf087e20c4500903f143520c62aa8da90e4a1afc3938e2b086a1764418884f109a3dda418c5090bda17ac0e082ef09363cf41668fa1092520363938e2b119240fc472446d901a41e476a87330d7e30fc76a87330d7e11b42e48af488db20c441a8ed50e6a38ac2ec85bf141e3a744ee8af520e63e5479885531caa3ff428483790526030c139827508da0bd477f4b098d7e19f42ec85bf05e20a342e490490bde0bac24d81030926179c584480da15241e47a984cf1daa1cd435a8e2b101a40fc3628ad8901b20244068f76a15341e47a98ed50e6a38ac463903f11c541e62df9054892f125c2a783188d9713440d581971bea1c840c98059023117a62df85e90d962a842aa8da90e4e1c9471586bf215241e453a50a99ea630fc54846cba14e42a453990ab0aae15ac36586fd0afd42ae2058a7e8d9742a48538a730d4a1b2a854cf53214e068454750a78b7e42527a8cda916533d4438f45e98b7e17a45948aa114ea37f43938e2b20f340fc54d4d358ad241e2594c5e90b7e3b5439a8e2b20aa29cc365d03f15311b162ab83cb08160f9469a8167209517a62df8f530d8a2a842f48a908d8b3d4c2df8ed50e661afc61f9055151d0b66082849d083e17642df84e11dba2ca436286ad0d961c4416c50a5865a420e1068273204d3b461788ed0a0731afc2df84f9210540c67f38e6685d310841744daf8e3e14cc6ba8dae9f1f40c481c8f8e89ab13542fe8dd11d613b8e2df8ee2a1471c946d54eb18a023ac228cc57d0a3142860af90329e6b1cc4784c61d1cf51cb6194872c8a5f17ac2bf858105ea0bcc23042e99e1214a42978f351b51074e0e982e89f673b743638fb2a13f15542fa85bf1b523a4c39387251c561afc7ad4fef8ad63fba836c14920da1822819c5bf20653a8e19b8ea2a01b0c6418b854f201942761398dbc8513017c14445359ba6108425c853520153a4e27c8e931cf53b8e178828d06623b8a840c041007e063a772cee50e493d368408ed49d6310d4758458f85e20d0c14885d30bf61a342c78f4ca13708d41f25099864e3dd2807c27f201d425e2b58692a0e7421476a44758bb21bb435f850f05be17b20d1d0731e81068620f8f4108ea1cca023c1a1008e068a23ac6c70d7e40541708474a12b174c849c5551b521c7c6a78deea123003408e4f43a0920b7c287422384463d0a70cc6e91c3215d2847c5bf0bd317a46d550558ad639a22bdc2150af53e3e0a58f8f06253abe6d487250e3e387c6f48eae9eb716fc82a4e4581fe37d615283169af704140a48df51c8a12d2387c341052217ec2108151211e12e429c85351af61c3a6e7c4d51b9e3d6a784c5f50d96387c39887251e110b6616c9014a11f0d04148815120611bd637a8d711b8d42362b58dc68b2f0c9c10885590b2d422e2bb90889e1f0d1c2bc82151e1d42260a383491f1636ca843c2730b010aae28482ab0bd9421627c85d30bee16fc39a87331c561afc841d0551c3d42063988d5d1e8915ee2bd83cb0de10ade21080ef0b7e0a3c0a58323056e12e429c85351af60c4283fc6190cb1151e2a3824a889b1c94357844c9e133c246d44fff9afe3ffc25d507b9a9e35d47a74fed8aee18222b8cd5d062114462b885109e570d24192828f1fce3fb479545e9a0f61c9215bc28f0b7e1b5436d861f0d5e19dc702844d056e0c442f485370c5941f61958604a0f71afc61f5079a09237742c0507786523b6a83ac7251cf53c7e1388f1e9f671ccc306436b86d63ecc261472d84221cb2759c6af0e4a37f232dc03300620b5208bc135022d0a662f38eb2852f0a6414b86130cb60712839cd711ab541c6210859b8bee166a837c71f1a9e3b5279acf350e3d1a36346906e8b37163c2cd8e1f1c0a41be3998f4e8b1f14dc2c7506d9ae23aea835cda31ab52e0e0b48b829e9717647a55033883e40ca834c41f08e93b0e27d8ec280f701ec04b50678a9216da2cbc5970621374614f8dd0a0cb102427b506382a2051c4704f4383c63d0a830cd5b1501417e0ae8b96a0bb03bc3e4505ba026363a82cc12b0899415e0a59020a0ab17ac2208e54a0a7055c22650518ad216027a6c5d9051a3d3271dc1d31c75143e2b485d50a1d413e715903ea09b104c05c85830a620f9269acd3909d634d2825d04b09de13ac678504b9a9613d467d444f805200b422750498baa17b2823c05f1f250a9e0108023054d4116205826ea08717542864c3f8b7e30fa80ac5bf2029112e20f844aa08315b481e503f86f639521fcc3d707f2138c7bd4c3f8bae30fa381c7030b053c4e0338f129e7713447bd46798ab2070c79d85090b2619e281ec40b0afd40ee2b6855306f6102c72a86df8dbe15fa81cc68d206f12e429a8e1ea06b052c4b7500f843640448078d99048d40ce24e844ca06317ec36a86db1c3e381429b83129e9b16fc7a6502f8446078c0df502d806600bc122502b828e054446f44758bae11d2814c5570aa62b022cbc5970dc9409e0438565047102560678094a04b07fc0e75023893a2bea810c421203f0f3c25c4db18ada36c27bbcf771b9e0c6a80ecc9719a205645d44f3b8aa6) (q (ReplayFast.packedGroup 6 0x260c3b88ff9098a20c447f40478686011c0a182e9032216f42df8bac83230644154822d06863b543988d5d0e661afc39a86dd0ad6176414885fb066a209c41288d502960c4c29685370432085c70f842b08523ff4309852e866b0d0c76a87310ad6176414884211402402c2cd87630ebe0cd429b84fd09fe1a54386815502a618620c8c3430bb20a440c885c105220d0c76a85d903221f2c39941919416280444b4143808e0d0c22282ff02860644174c5bb20a9064657281910b7a2eb20c8c2e911aa2094413822d06863b543988d5d0e661afc39a8e2b088a1764148819113ae2ff44b08ae9028e3cc42a98ffd1f2a3954584831305ea0bcc28480c30766085c312419191aa17641488f0f05b2051c0b0815f02b625840d584d11ef6306c7d081911f762e62174c8d506863b543988d5d0e6611142ec829106463fe4787896117fa275a023c3431daa1cc42b584450bb20a4417f8bff0b7e050c3878a0105d2402c43587630ebe14dc27e84ff03561c340aa81530c26194c0238b3497ff0d0c76a87311aba2ffc2dd90011fdd2ffe4cf909911a92ff633e8343052206ac2688f7b03a52eb657488d310b30cac42c47098d7e13e42de870917292eae7ca88dc90bf17ec10885590dc91a2e1a185d90522052c345885e9403052c5004b959caa2c241ba849b08c52c262de85ea943716f41184a018bf616fc2108f8e90bf0c4c29985391fd11dce07b806a8edf0f3c7f5473b9d721cea365cdd3096d1a3610d82468c5717047fb4445863e176442c868d088a18ac18f8343140215dc6d987311aba3a343b7885e8c570c7c3b94445863e176442c868d088a1b2c18f84c50ee60a443c884d10c56225a500ca0706762672365c5d9063e111434688590ee60a44262842f0d96134425e46cb863e18ac365476f863e3dd419d876f110124262f38d968c570c7c19d862b1101217e50a814b112d1116222831f10be21642b5869304220cec4cf48ed88162b2242cc5d910b1217e222831f0bb21a3450588598b761b12346c5c10d19213e0d78f1b038d20c62688790901b3e2c76a468d863e17641a182910d1a1f2e35f8ff68f0f052c80d458f829640da222c31f0b7e1cf41a185d9052211142c7833b20e226ac3b9c211212d163e222831f0b7e0d0c2ec829120e216fc39e858f14291dc650a8f4d13551dbe1a18e8d1eea052c4d5473d8bb21b1239dc5771b651b2e490908b140d18ae47f908b133911162df831f06861764148859b0b1e107c3628445141e15ac19d869304222692222c31f06b6111419d85d90b7e1b141a182910ad641cc3498211135d11167a984cf0bb20c7c2df86c506860a442cd841d0b1e3f9c346843f112e27fc2b58ed521121cd431586b5140e3d540c9840b09d635e461c844504dd1b1614883431fce180c6d790308a37179c2be851a8cf70184785446d934a097447f44118b0215fc23085ea8287050c2368343052241cc2088afe88db050c2368343052217dc2ec85bf082215ac8398ed50e661abc4718af5083e166c70f853721421c32315cb091241074e13f900f04360d8c29e826b05de074a2f4c34321323d1444b446d88220d0c148907315b20d0c76a87350d6a0a448398f53099e11b224bc8c71102155c20583cb1b62426c7ba446d91c61b14560443b89de3502208c34320f10b662bc8fd684bb0d3c7d941438286097416c8411152a068c53f44118bb239b42df85d9069e15ac49f81ab07f315546d487250d7e17b46ee8dbc873b089c051826c84bb050c12e82d9952e2a842df85551b521c7c6f49060852713fc149862a84bb16fc76a87311ba6415454a825b9ab629fa114c5eb0afe126c83241a184e609720a1c43f0bd2096c1518ea11bea08a43658e9503420b6442c885511d625e457d80250696041424e843b07b2279c74e8a1d01fe0bc40778bfd17fe050c71784ae85b31b2c33d85550bea3a546fa8ea1054616fc263839d07f236a439286771dc6284449187c90f960b621fcc7690eda21b446d82d9804a0b646bf439d898e15542df83150a8236a41fc87270e4a0dd471586c71caa28020d0c6cb069e429c0d089668453096c6fa8ea1054610fc21a84cf092e08a4236885910aa23ac4bc80251ffe0d2c27489e71d3a38fc50e80ff0b56363c17880ef09260e841ce8411022911b624b84cf086a37d475082a30b7e155441887690eda21b46d48fff06961c942748f2f08ea38fc82d88e88453125c267834f04521e1c3c58f768823019409c8523185d08a62b5834d069e125c7a985bf0aaa08a42088da90e4e1c9436e86771dc6246481e891a88230d341a78f53099e10d46fa8ea1054616fc42f8f2f0e7a1cec6fe8e3f004a3ffc39285ab09d211d424783a110d108a624b8f53099e37d475085bf1d3a39dc18a89090eea3cbc3b987710ede025c476820b045237f4199808709de13a42758727172a2eac5d6866b0822129481382791f0d096e236880d0d96096c4bc884f15f5096e12d867b8aaa16fc6d487271c561c9435f867b187e2bda33dd03f187e2ae212dc5550d9616fc12d867b1b521c9433b86c71dc6284476e89228cf717642df886d11b6226408282f1051a19ec80b425b8aaa1b2c2df8e9d1b521c94363825b140325cc76e8af684b715542df8da90e4a1afc393866f1c5617d42ec8f5b1d26142461f85ed0382) (ReplayFast.packedGroup 6 0xf4c74e8eb11b2e15fc2c085090946030c20a81f503661aec32f8617038a09cc3dc4305852e08c44cf89d50b720c347a08e9d06090c3654a8f411d621cd424e8e2b151e35447a98a72860b0a5c4cf89d5061a1cd47158297133e275481f85790dba154c2c082731cee0c12186c7330d7e1cd471589e1207e30fc4e78f5313b90c164d5899513163d4c236429793aa156c2e985b91d6e275479a829686030d441a6885a852f174c11886090aee15e4746834f14423a744dc4231808e0a5c49a82970462011c4ea855b1fe615dc49442978462174c4ea8349052e3ad46cf429786923b540238301069222ac0a38231133e1cd43988e2b0dde357418786d31aca0c342968219008e275415485b9207e141c284802d06ee0c14288870b03d60a5a182c9bf14ba262c51c831314c90c0611885d313aa13e42d08579042a0d1c6d987311aba18741878d9f0602051c8158d69118e157430588ce8603275411885d3068e15e46d987310c3a367c39a8e2b133e1684435861112da35a481f895284bf011c455423193aa267c11884a51d6108c64ea83011d5e3cc4180899f0b720aa44ea8eaf008e174c7a085530ad641cc7fe8f950e6a0c140fa8d89018608c412f86850ce209f275cc04712693abe023834912690c064cf89d51d720c047574eb98b72174c76989d49d5f42147a0499f933e275e4ea8f351e81267e2e6899f13772a1c0238a4c933f26ec2e689611cee174c2e68e9d13ae3b1439a86dd0af227544cf855f210d26ee2e989d50b9a26ec73d871f1a9e18242bc8eae9377174c4ea85cd0b72156c75b8351069e3a744dd4eb18ba63d0439986bf16113abe74e890c9d1b242c74e893a95d3250c74e89128d8b0ca4362460b8bee15dc1e5860a8b270cac0a38e670b2639821bdc55306f62ba472c4d878bba39b242fc4f90652217c3938d9e95d3370c82249d58b9a361c5758ae90b7217346c38e8d13aa292c74ac34d20a93a362e68d8714962bac0238e9d1509361e57490a71b0d3a1e4c48dbf1485393e1de82030a4939362aa869c9b0f36c46c34511807a00ec2884e3f9f420b32717ce4d1cb101f603e84c29ad3131c6b44ddd8baa15547b54da38aaa143c7b28da895d317345748da31b63168c6d7c337062d368e53084271531365e2e98f0d1e81361e53184271535274e2b6856f13a5360e45b842711492a7e2b085910b12368c6be4a9d953a15542dd8f51153d1cbe2b280870e5d35de3998f409ae710bc26284ba987310bc617c4d11aed2ffe1e785771cb52ff66b68e58975b102c6574b3583d63e6a561c06f013908fe11f81f695830f342b2808707ca0ec476b4a19854a0c72115c09704560c6a500c01900be03e203ec07d012d27fe2118d72909f400c3838e7a9063131441848359aea1b8a412c14b1aa51f2e1e686e48ee707ac42747718b8a41f2003c3ad000d043e028810e8e5b17f475845118bb61442387c55520510aee2af8ec8837306e415d470d8b7a393a384c02b1f59189617c86248d1b09fc34646e784660ad2364c0610a491a561a089148d171b5436d8e1f1c0a14dc188462584060b322f4c5630e5912f605f904c884f12f402385d90522109c20f8afb213e2bda213c5bf084e36ac39286bf187e17ec14885bf0bb2011c2138e93097a2bda213c5e9093a16fc02385d9052217ec2138b0c8bd312f40238afa87f315bc1fc459b8c26104225ec4bd0aae166c2df80470bd22c3483e87270dba410456d45e9808e1764148909f106912f625e8f53008e17641488ac7213e2b0a2cdc04711d6011c2ec8291213e239225ec4bd008e2c1c2ec8291213e2c02294c29106823a1a25ec4bd0a5114be6ad88d08a531764023829111d617ec56f90570dae1b547159039161912f62df85d9084217ec14884bd0a523aba25ec4211c3e428a24bcd5b12b5111614886e6884f13e47838b0887bf155c6d8438986d20e221c2c56b0afd0cd62ab8994862717f4280857d1b0d082e1a190548287049c364404786860ba40a18047087e1a2c3b1875f11c60d0c76a87330d7e1cd471585d9052217ec27c85bd1e623ff47ca8e551612387c06182f505e60ecc2118628832317342318467070a1dca0a1c34305d2011c1a18ed50e661afc39a8e2b0bb2050c2e6819111be10bc2628b9511c5074e2ab903c8323064402381430b9a0d0c76a87330d7e19f439a8e2b088a176414885fb0416051c189896d03560cd44f08aff03a6132c3844335828e3b5439a8e2b0e661afc18985cd0bf6085457f8ed50e6a38ac399856b09f2154c7ca8e550e121b9426583df15790c4e2e6842f098a2e5425e84d112e1082e0238143087e0d0c76a87311aba1ccc35f87351c56176414885fb062614dc10c82170416210441e8aff0b7a3cc47fe8f951caa2c2470f80c305ea0bcc1b383b30c521184213861284170a441a18ed50e6235741898df90bb23b5439a8e2b0e661afc2e684c5085e2e5456c852d0dba15ac81e8ac08323011c1a18ed50e62357439a86dd0d6a064446f842f098a233c26083d7092d06460a185cd06863b543988d5d0e661afc39a8e2b0bb242644d5842f098a2e544d74143828617041a18ef88287050c1a18ed50e6235742228291142a281c44b81910626082c50c8f951d96102c2b389fe832313140a3879109a224820a1c3431daa1cc46ae85e91102)))) (q (q (ReplayFast.packedGroup 6 0xcc430244998b561262338c4c50f2118de31b809e8ca301147e845f38af20f4a1bcc3790c3e20922e6c32f1ed9172e75080a48b3f05cc5f8459b8846407a2bdc5570ade09cc38190268a67179c29145318bba36ca288c5fd20ce130a252c4210b95105627c855b0db2367a208c71f0c0d0fe6295871e87a71a241e9858d1abd0f4e6d985890d110f462ef8f4e86f30ca42b182110d221ca40a586030b1a0c421bbc66b0e4e181a1b3c20905f907ee0028f1903ca07ec16741c5838a180a184c005006600c41694295800a0a7432d8f72845f24f4213892c838b380c18841b38e222c220c2c03b166901de03b84b881c3380c6cf407589f201d437c904080ef1b6c3288184800b00142e6807711ae2bbc070832b06662a2473b89a081c317340028077149e00142e68077038a2b9c4ea8aef1b3e1c9c71590030382156c2dc85070e3e35d439286bf0dba235c0708ab10bea20b441484f90b3e17642f68511045e2a2474e833713b206c42b781b313423c7c2c0422f8d7e17642f682f502960a441888e1f0a66086410b842b06ce166a0e2c9d50b9a01dc0028aef1b3e1c9c71590030382156c38f8d750dba235c0708ab10b42167c1eb8a4f0366276474e8a890a5230bc4b141b3836215bc22289a10b022a2419d8d8d04e23f8a0d8c56f210d03864ea85cd00ee00145778e7b0e4e156c36e9041159501d62fd857a800b01dc4ea84f9055216e4002885710a6154c03a8e33160e06cc25184a5038a15b41e780e10dae38ac36e86e50a1216042bf81b103e208ba0e2c00500ee2b7a0d9c077000a01d44ea85b915be2c1c2108e330aa6214c42b84f9055215b41e78d5b038a1b5c36a85f31c561b7437286af0a0e14242c0857f036206cc1bc81f3045f103c77f41c58e26374c0704075838a01dc002807512f23d4c57d841f187e1c443568ea914d107164ea8077109a00164ea8e7b000a17641e987270dba27542ad82950b0215fc0618e2b200607c400285d90b220c242dc850706f200ac39286bf187e1c7c6f486af0bea01dc27c82a903660ddc311866303621bc41e781c500ee297a0e2c0771ea629620d8c1f1045e06c40e2437790723d4c2084295800a17642c887250d7e1abc39386dd1c5601dc4ea85b903661f842ad85810afe030c80181f10a0e0de4015852d0c4e1aec20a41b3894a41642f94005861227542ad85b90e4e38ac283837706f2400c01587250d7e1b7438f852d0bea01dc27c82a90bd617b425284410a223a4c0d983f91b7a15fc06180050ce217ac2528c3f0bea1c1c1e88f53107100162ad857f0a22001414a8fd30d0a14c2383c5eb094a37a42fa83d10823356c42343d18afe030c01584110c46184c33183d1038a08bc3784671882a208470743f987a6109c03b856d13a63a7454043d380ee15b4523430993aa14b4338429b80c20292070cd5b160d01d63fa89d507a627543fa907513aa1fd473d85b913aa1fd42ad86a50a12070472a8377005a0fe4269852d0bea01dc27c85cd0b421674393871f0dba37a438385eb207217b424d84a503660bbc288849301c2109c14a829b14ea1ff46178a81152e15b41e7902108221b9403a861285370cdc71f40e193aa1fd4296855b0bea01dc27c82a90b7216843f08a3b185e297c52385eb094a1b742b683cf2042104437280e106120a6a383c71f1bd21c9c36e85f50b22176451d8c2f148e297c2b683cf0b021b9425c822f131a39dc456814b14590fe603b87b90fea1c1c52c85d90b723a7419b81ab07f2277a3fac0771b621b4a3dcc07713aa30fc38c86dd0aa61ee4534842715421fd474e89e68feb15bc2c082731cee26ca3dcc9d507a630fa395c42714bd1c2e2138a468e0f2a44370c42714b11b4e550842714d119c603b85cd156236c453a84271475197e2b7909c8abb174c2ae461784622a72308ce9d1221182e520804714f515763958b088a63144417b452da07e1c1c72c452b9a9e378a288c1f3200508e606180bd047101de7a089d51e6a01da1e9cf090e2501de03b85cd0b460f4a227ca95008e2972118c04714c901de227823100ee05bc4ea85cd0b7216842ce85110aee30bc0d58841107a3d042a98eb11b2e1cd424d84a3094a127471586dd15e23954284858109a6124c22381f31f0e044408980fb18351446227823100ee16846178ad4889f16e44ea823107ba068c21085d308da1b8435e86f90e22113c2f584a3094a154c2b5857f0b0214240f880c3082a1aec40d862688db37a473743d59ab635c47f643d39b5e26ea187c04714910c3653f8047148908c64ea85cd0b7208c47a085530ad63ac46cb87350e6204cc71586dd1ba63954284857f0b0200b40f989d7061a421481f8377088206cc4058abd096612d423083d501c2184a186c56b0aa61b742bf8581018638ac72a83b3005a2abc4138ae50c520c161e68e5a8463275c4ea85cd1e82154c2b587350dba15fc1188f410e6a38ac4ea89d70b4636bc25885b9061a40fc14bc047147108c64768aae80ef267c1828421052e08c42e989d50b720c3c3fc87f51e82154c2b58eb1210a365c39a87330e62129471586dd0d7e374c72a85091d7612cc1bb81f3036601dc070859a861f3d044cf830508420a5c2e985f713aa13e415485b90e6a1ccc3988e2b0dba1abc70f8dd3089e3aec5c484b31ab601dc070852b0a62) (q (ReplayFast.packedGroup 6 0x1e542ef834d0b8a1d74733466d88ae1b4476d871f1a9e378c3de866d0fb11b463e1866d104508de22b81b30da21ecc3ce87c30b8e08da368c1b300b2015c02d805d0b8a1814392871f0cee353c36882370f5a1eac7718742846f181438f8d4f0e4e19ac6f1820d04e61ef411b87d88da306cc3c88792849b00bc019821f06720932009c4570da21d6c3cd834d0faa1f3c0098d6f0f2d004e72c87270cd61e8c3de832f00251e6e3cd82e90f9e41bc72c479b88ae16ec2b58e690fa91d6e0d987b108ae1ecc29687b48da3115c0d9874d0f621ecc3d78e590e3e353c368474d88ae1d343f487cd0b8a3a523a6c555068e17cc19584570eb615ac2e28e690e991d5e07790328be70d1c2f946d19c121eb2235c3390489115e018802f006a115c232884d006200d422b846509361efc758880688af115c235879b0f7e15542b584cb0eae201440086d10bba37c40a583310fc61e8c3e044578f7e1f1426584571b1a201a3e2c7bf006200d4232849b1d621ffa3dfcb291d211e466f187968be708542f943d386520f4a009c1b30f5a083402d801303ca00c4017874d0f22021c813825316e11e8e0188033000a0cdc6b5479986760cdc3cc47a18b8a158471b8b888f3f15ac1a78e688f231d3407787bc8d8b177c36247818ad616023accd610e4e38ac15d465b800a0d5432d41b383662ca43ef41b38eb206cc2b18eaa8493016402b805b00ba1e420d9c1b30fbe09243ce8c130fd2011c3ea42498eb2092474e8c130f2a1cfc74d87250cee3b8c3cb475d86621cfa124c7df04920c7c52c875c84931d642dd802f00661e043cc821b04fe092430285670e4e1f8c82787f28f031f7c3ac85bb0ba617dc023879714b20cec30287bd0e4e1c9414787d91c5640e23b0c5551ed91d763f287988eb31f7c3ae87330eb11d7635f87a10f8e18ac3ed47598d1220621bccd4f0d1106ce3c0879f06f2359442581c3000a06cc3b0808700b200bc019805b05fa20ac5ce43798f3e00143c0822d036600bc01987a3067a0de448887f3173e1efa1bcc7d1098a1e7c00287810366016402b805b00ba1d643e283790e891d663ef87d1098a1e8c3c0822d0f3e001419e81b3005e00cc3ac883b173e1d723accddb06f21d623e8c781036615943cf85b9000a1e8c3eb871f1a9e27643e847d79ac2180c19487be8fa31f7c11685f70fa215dc1e58e390fd620bc1088e1308291f463e887de8f4708943cf85a306391e7e3cf87a10f8e17043cf87a10fbe20ac6cb47a19afe1f7a3cfc46b0f0206cc2dd879f0f42358476f87c506523a743f747a188d61f7c2e98031006a1c9435f85eb0bda126c17784690b6a0c2459a479f8fbe1e6c6ed870310251e6e0188035085a12a4234446b806200d421784c508d51e063ef85d3102e1e043d087a3098a35a43cd89d91c721e7a3c0c7df005e00cc10d8c1304fe2964124833b0a7e1e043eb84bb885e131426884ba8faf1f7c3f780470fad1e062e984c1107620fc3f787c50f0216f479544c1885e131426048178fbe06cc419884b1bb6205a419c1b3079a1f7c2b58e5b1abe20cc6ed88129abf00c401a87df03663ac424d85bd085a11a40028f411b2e36dc4154d518ad60c120d9c1b30fff357c40341b3806200bc01a8d510fbe174c6c6849b095206cc40087df1a9e38e43ff4d8d806200d423284c5100a20242ad8dd90ffd0ad6178828d056935b66b68e909aff1f6c0238e9d0fed35a679a842f0f4e1cd43998e2b0d7e16f40188035057617ac24d84691acb00143e347e5808e1e5a3e8c7e5008e1f423fac32f1fe51f7e3fa87df101e357e018802f006a35462658465109b13c41fd47df9aa21fd442a85bb1bfa1c9435f884d0bb21f7a426c7c9000a00c401a85eb0bda126c17784690b6a21326a8c8550b7637f439286bf0c561f7a6a5c4f91c412e7e0e18b9e9a0b108c7a34c1386722962602c17d18b92f7663e8bdd18b12abe60c905f19011fd63fa8aae96eb2dd46098159180930ae0978c2a966b1f5c17887c490571f6c17887c68feb1f7c4158e9d0f920bc414685bf044a1fd418c831f067221543d485630e0d2abe3ef882b084e1fea532ce2f187d296613f902c949313cc65849d9806200d425484649377032c6c843b7937606921c4c3b70711275e0c08b6a88bb3bc400280e488a3114422e85b69223244445e49d58ad6156c2e98def0e6a3fcc6cb8e2b1eb12446002888d0b72226c1788d968a0b00bc28285031221077e0d780490cd2198c0ef82f11f51274e0ac8fbc939f08246fd49bb9fc209f245ac8a3008e22d20a1c0df02851d563aa80470ea1268609384730c51267e73d8a7c932b037c0844911807e3ab2476c0191e49215e35f862a90a716046dd8604909b0c243e44841a0c640d4436483d82ae1c1a416c829143a27e41958898905320a41988323154120a647583251179209e40d88828da71b4c577450b8ab6170c2858e7a904b28ec558842714e9206e40d8aa1066622f240dc329064e23aa405c5690ada2b723fec28f064a0ad2290c06300c21482157c2af056234123fcc3311fe51fd682e87688fc3287447580ef15dd152e002865b0a951ee62aa8dd88f230cbc19987448e0f3b943014703884639f236cc5610b763d8c6fe46bb9a962fec2008d468d2316ec6ee439587960e52344c5771e7d10f66bf843c8d0b) (ReplayFast.packedGroup 6 0x8443fb88eb063e0a742da8805119230bc3e387f311c920162b683cb10be2392400c33b201d1ffe71c889e8ffb22ac45687fb8b7642523fbc7f70ff60d241a0c34111591fee436834310b51fde14e885d11360d3c45e43d384220f4a1e8cd751a9e0a441a183d08fe70f3c2b684148d27084419486928fdf3a946f1412d825a04c40998c10837306e42db842d053d1fae0b98c0485130194144472f88161cba3f4c5e511591f96138878083cf337461d8157194506f60de81e68fc722744648343115d1f7e19f88ac8fb7040c716817102ee2f623ecc841128906a664c8c0b056232220a2c1a902891f5e064806a8fab2f0465a815d18911f4602181fd00d51f3e0b4816718351f361a68f2e8f972ec461a816319b11f266998c35088e34da3e3c8e1116e0d0c45247c591e6263c0a48872846f0c9c11b47a58f4a26d41a889168f4b0d341a789028f270d14516835112491a564e58907069e26da319c3430d290d161a3833f068a24da310c14b0de9159662a817717b508de1088565046d16f64d7898913621e9402385bb132216f44d487a70f3e23f22dec9891362011c4c885df1d46260443f83310c423fb44cd457b8b820bc474b8688894b129436a447183ea38a21c5c5d70dda1afc761850d08e217aa1b6c5bd0d4a1afc28485ed03820bbc167420d841a15ea007c00f07010826101820905a50a7e1e1836d07150a0e167829f03c9042e01c810b075e0a0a044c08907c218ca2c4c5890b221e4a2a5c3370a95045e23c8189022d1f0e099863e8f8303b417782d08f7b16545ad8b4f060612e21bbc5151b0108ee2b0833306ee08ea3ddc5f90f951ede013802b005a00a46108b6f07ea307a3d7c5610f5d1ed61df841a8f671cd435b80e08f631c5c6e68e388f5f009c0168ed68a172144015802d0a16212239fc17f024a0b843b486871b11194612b873e8027004c328443d802610f20c8c0130321135600984d48e43004c39047ad80263dda3d5c0131b9d0a6600982988f53004c80947a78026402220cc01308311e8e0098dd08d43004c350479d80263f723cdc0131c15072600981c88f33004c73a4437802610da140c01305011e5e0098d628e73004c39c4433802610ca28fc0130a3d1e560098d8a804b004c012406b802601aa388c62b0cbe1c423c9cde7096916c62d885a90b5a1684848479180260f147034769824a041a2afc55f143512f62ab84bc894b17e4252445d828211722a5c29d0a9510562fa84148ce3133c33844998b6a12620c2c02b03091d762a990408eb7171483546798bca19e2070c40b01c11d362e387fc889716fc22547438b76368a090c5bd0cb503c609080f083d707ac7ea473f81663f92058c0b115851c360028e848e13001473f42cf800a0b3a16ac00505a90b4600282d08b9f00142e746f9800a1d22368c0050e19165e2fd85968d57086c808468583e21c2233cc4231af519b62e08678856f17e415b465f8b823d2a32dc5d31ff917c62e08ffa8bc7155c822423f859208fa078c0db01e1160600282d686130f84184452986660cbc44c43f987f237f2283c32b0a5111ae0b98bce88d304c409785ee88af31b42008c7085a70014169445188f23a2a1cbc14108a2117204fc1710211002631d86ab013e00241cb44418aa61554530441d86ca0eac1c040bd804e02f431144039f9e3e7423243fb8bfe0a747b843098172274a124c56d03671b7481e40e1879615b4201405d84ae095468a405b97ce2f8c1298bee80af09fc75f82691b323f8a01ac00505420b52019c127021100c60ae8fb0805f0b847d2401387f6004c145865b0611004e22b80570b8606cc01887ad0026197c3cb4013805e004a018c03108ae00d41948032806b00cc018801308ae0cac017873e8067015c22b8d9f0e4a1afc00982ef0b863fd2018c03108ae39ec02b403187f611ac3e685d900260bbc22b80570b86156c27c85f5000a00c401a87270e4a38ac35f8e1f083a141c2f88441093611a43f4401387f6115c02b85c308d606cc0188033059a004c3d7865f0f31004e1fd803300620b3419d831f08ae015c124805b0366004c3dd83fb006600c4166833b08d606cc2f1845700ae170c32f405b81c20c2a02cc5bb1b79015e009805900ae016c02e8e0c888b11142bcce031aa911ae3d183fa88af004c42a402f805e00cc1aa835d04890fee009881f0af21c9c36e84570e3e35d400988550aaa06cc3dd856f005e00d42bf846b0812102c1fd880e88d7004c42a85550b8e06cc3dd856f1b7a15fc235840b0ff6203c1478325042a0c442638769029621122bcc01310aa115c2e386850ed111ae00981b30f7609c413987a9005e00cc235453b856232e222bc0130f9109360b18157170901d62a98074849306cc10a82110f2508de2fc853a8027004c11b8031006609241ac835d059a1f1c2e080131ff61f6a124c013046e093413987a7205a0ce4124424d802608dc12684570df1093612682370af21602126c0130aae156440487a7205a0934124c2490fed14ae0028d6a88af14ac3ed42498ba60c7c11b80131e1e0a3c19d87c6846f06cc00987b684170c942f94013802616ec0d982370f5e082c3d642378e9a004e009824d03661e8c22b82490f560cbc11b4249802609343d184570cda004c12687a30492115e22b85550ad606cc3c987970f3a))) (q (ReplayFast.packedGroup 6 0x2e3e69f8c7502fe32ca41fc3c30fa11e4e1a587928b3f20fc0ba859e907f32940bd8bda84832e3c41f8c54812b0254120801b03992e3e0ba817118d52e261708768970b1e8c1684b839c3a06925bdc7330d7e1cd471586d10b6a2e525bac28906c526de4db8b3696e7320c0bf8c5c96e304c40918c72917716a423143219176225c190888096db0d3c1a4889a86033cbc1808b6c96df17744f4c5df1145257e2aa85591101240e475852911051b2648189e88d2b018c36446338c661a52117c22f12bd2db6436834b11590ee61df83b906e529ce1a4834f145525ee199897a93cb0ca43a9488d86520cbc4464297852e29ca12fc25f1175271e2dd8ece937b27944de8047138d2da62e98f2d0bd91bd62b586f4843b08740124b67987a34ac1588d08921b251449b842712c524164868905084e241a5adceb912852cee4f38e1715412c5e59b8159162d2cd655f8a71008e28d2594c0471149097e12f88ea902f2ca460d8b9902ba320a2d3c8170b4e094c12b8b668b4f169c5b44817902e057459a825304ae2f5259acbd704aa323240bc817184a09545e24b299652302c0ac8b789653058c0ab8b8c9647235c45e84271159215642a8b2302f205c46514b2398a605d46344ac39586332c05d8b96958702fc05c8ba6889f113c5834aaf808e388c78789be941717042df8a0a94b337546eb860493ab15546f948fd99f631dc0bb8bfa8df723444588047113d0eae1b283ab073515963de85650df5213647e884c813f037c04f487190e22cea42ec86d10ba011c42d4397872e14962d18524905f04a4417481f8ab6207a0d8c5590361027e091809e9273033449c42cd86760b324e9c557208120f62e3883c8b270d242c949a18b822752383c5c70e0d1b662b486d889ab001426a487196c205d4598484b9646274c59b480d869220321a8c35106921a52226c6070b8a11323a9c873008e21c236fc5df1115000e0018f908b67194c0ce45af85c20b7c62f45a784aa2e8a2d2c5a70b4a268404845258b5e16cc42545098dbe14220fec7670e96011c3a940a98a4a147403081fd07fa02a23aac7550ed9286e0238a5a8f0336d46dc87808a833e040c9453d8a7a150413549d9818202fc64949d382ae2cba4c4c9d3131230640ad8c089313274c0b2898893a730cc66b81571939272e65a8c4902ae33ea4e0cbc1196a056467d49b796aa056c59742ad986630b41568c20936b3ca42c149b19bea3a8c07c49af9ade39cc18c4911922233ea49ccf931e4923d647a8327127126a62aa8557118d26862b3823d0aa109361268b90933705740af8bae931f231c402c40b119d1ff60ad8157186d1f6e0ac8bba88d71ff4557405d900a1f6c2358e2c80b7017402d898f1a39244665a817118ed217e5f5815b17b108ae14e822a82cf217c0b38baf02b232720b3c15b02cd23f647e899b18190936488824d02b22dca4cdc163171d17be1518df50bdd264639f8d1a931f0964685498982be32024c0c79d05a120163ed8c528ffb334c604815916ed0bd617a87fd100a2e0c6004911849a300a481c323066228aa47ec15702b22dea425c397057a212a43fc2070fad059e0b38b8a90bf335c5cb81611901215662d8cdd02fe320202ec05d00b5214e61881571935214629f8e8e8a8f14f42a3484999de21246564845908a213660e8b9b02ba3212425c1411c7921260ab8c42908b334c625480b8ad6202a407c21106521fca29dcc0f0a76331a19ac5550ab20cd23fbc5551ec63a6216bc2d71a320b5c40747eb85c20b9c68845038fee1faa153c503054d1fae5ee87eb17a6060c626482b818620aa41fc17102f2329216bc1f103ea0b5c681483b907e348a407c83b05af0b5c407483f8762348241dc1f319fd20ce02181f900d520be0968c2a905703046664089876202223ebc03f0fad1fde3f587f702f605e45e446338c662702166c1cb05f20b32102c1ff040a0b322c3c03f018a01aa2c2c61d1dbd149e2c385270b09208e2aa85bb10a5207e6cf85c31e090fbe1f78ff0837b06f46c082d4833b04a40ce48198072268240bc25304ae2f0a39fc0df0e7d204e00282bf0b6d02561208094901f203c40981ed1a25204e68c880f83de07d4687480984be22ea382c26303cb07e40f2400b83e60b847d5867f0d02191432e800b020d1a1e34382f68bdf3a840124499854a126217ac7fd02ce1c12175c2f505d6049c2f74807810e3b5a402c15f02c22db23fecc7b16e91fde6288c7d02ee2f5a3f5c7eb030205d40bf8bca8fd72f740b9817117991ef637d87eb02e22f4237dcc830fd62f82306c427119515e614e88bb053a22e414e8307113622f479a860c860f0a7418385719136176445e88bb082b16ec84941458222051219fc119031d0c1e3fe83430fee06ac40288eb0b760cfc4448555053a16d414588d10ada15c44648c2f0f8e0f3c18384151106084440d81c4882b16d42d985ab0b5e086c2b3827f048e0b141b1430786060c1c20a88e48ae31ff41a187f7067e2224468856d0356201421388d711d6155414e840b079615c41818307106235543e387270e3e1eec6f48b5309d61ef22b8c3dd11d60a742da85b30b560a2c2d7857106c60b142bc888300ae3eec12245798422206c2bc83108ae309c413f83df11061bec108881b0ae120163fe834311a21ff41a1833b1106) (q (ReplayFast.packedGroup 6 0x85410b842703b508a60e9830f03a6078c1148a9d0b763d5c6d5422984520cac7ab8ede8453011c52a41d383c608c41148b0f15be2a842b9823b160e1c5c37686fd03a6394c57741d389a2386c0e98ac6847708ec2cd42298462078c1148a81153a0c3454b84d10b761c5c72986eb1512187470d8dfd14e90c364ff823b861a1b5a114c32b047608a41c585551a0a2c12114c229065608ec1c5cbc1061b1bbc38b42298656155440585d70b76180c39387250d7e0c3457681ab04510c362eb849d16122c2a114c6dd09a21314114423b8aaa202c2fa8add104220742f085bb1046180c39387250dde1b7435f838b0a1e14342bf90490bd60a3c14881ef0726030c250863e846308ec0f1823114fe1ec454e423183c608ec18687b1046108ee0f1880b07b22a743d8823a87b315541958ff28477371c398861d133d078e11d81e307b22bec5488af30aaa0cac2dd81c4880b15b4205875d0bc6107420243d9861e15541ec8a8b1bb229e21ecc32b07b2296442c8a5087b30cac51f8acd0686177c0a583d886f715544e88dd913b5078e0f18afb15220dec3708ae286f7155419585bb0c061c9c36e8ad109a2386c55c875d15ed078e0f1830f951e011c52b41e3861e29e42dd8a2503c60dec79d8a6e86f72a0c1bd8a8c83c71fb426884c50976386c21e854f0a8a29bc6fe83f90e4e271436e81e2861f0cac418830f0b8a1dc439e87271c56107c79d8a32883f40fc52943d98aaa15ac6da8e670e6216347c4431187a236ca16ec555138d0ade1e88db4847708ec18882b705ba2a843698adf0ada17940d58831160e052c1e7859b0dae1b5436d86bf1c0a1ba42cb89e7136609fc19d8363161a0bbc72442dd8bca17dc0238a7f0aee182439a87330e6238ac6e982dd13fe2a5216ec6bf0d8e179426883d9150e107c2df9069202a0b741708b5f1c3d0f6600284c5085e2e5454c42b78bca0adc1ec8a810aaa16ec6d08a9709a21134544849d1b561c9435f8b09153511362dd8e1b14ea37f439386dd08231d7454d43d9856e16ec213832b052217940d585550c0a1c9c39286dd0d7e0f642088ae7089a2b2a208c5e5052216ec195860507b217d439284250d7e1c9c36e8555084e20c4421884715ae15b420885eb0afe17b4250849f081e0bcc72b881f160110463ae8b0087b31c7c6f487250bea108c2c742b78bca0adc2dd83d917aa16ec2f28a77093a36ac39286bf161229f21ecc5bb1ede20c45ea860a862308ec2f2831107b22b7c5508a1d0da620a42088831160d0f660238a7f13ee15dc2e082f116d10c4611d831107b227e419885c70c0a1c9435f85c915350f6611d831107b11046211814b0d1627fa1ecc5bb084e0cac0d585550c0a1c9c39286dd0d7e0f64682841115ce11362688aea88230cac2aa8d050b76181439286bf10620f6e50b85c916010f6650485c915b50c461888e3907a33d9c398431186221c0c3cc87fd13e61f9c2688a3d0b8e3a6c2aa856b098a3fbc393843d069a1b7411189c28623179415bc29106560f441a18fe7082108ee11d82b714d228ac2ee8a451c721cd439987310d7e374c2cd8a5d062230fc52643119c560014262842f172a298215bc23b14d208ec51585dd0bee0f6411d81ab148a27bc7118a4d056e282c71c8323083e127452e87330e62387c26886af1aba14dc59c905306210f6611d8a6907b228aa155c6bf0b82154c1558d4a87b3177452287dd13de38e419187350e622abc36e8dd30afa166c52e84d11ae6131470d854f087a28e40f1c1e31c020f7a11dc44d04760f645168a4f0bae1dc424e87250d7e2c2453143d9979a288471c87310c3a3934511423b847628b411d832b0aaa0f645238d0514bd0f6600284d1098a10bc70d8a3b0bae355439387251c561afc5ca8a62847708ec5108e390e62374c30e89ff144e134470d8e91143d08ee19585550ad617cc310823b16e638e211dca41035613446b984c51c36065c29f83db07b210f44dc8a2f10021e744c3823b205d113636189eb089a27e454483310d91113636189eb08991b063609032889b0cac2aa89f1089a293a575c56d15d6175c3ae8229098e2ac24f5c5bb13d62f4c3fe8bd58aaa3d725e9c5bb147a3bb471c4a3d93e61b2453b49eb865617742dd89eb0aee1d824f5ca3d13d61b262aa844d883e03bc24e844c8d871b0c51686c3065620c43648a5e8d871b0c5e54bcd86562f2e2aa8bc98ad63fca542c5c50b862a123fec331065627ca3ccca0515ae29ec19887fc8d93155476f8d050e3e291c6a7908c8d870cac36445398aea1b0c0d844b59cd61e6438441c58c061c7c6f4814b096e12d429c85990389109627e84251c3d2f16361857e978736fc35a8bc18e4e3b7a1c1c43107051ae605b86b91e012eee0cc87208493155c124439588160e52345c28f0b8217ec345459b8296166a5cfc4230f0d2de62aa85bb0ad63db23fec5c70e7908ee10881c104751f6e3ed815b02be30723edcc0d02ca32123e7cca10ffa336a1feccef0fb632b20f0c1e107f91f2e3e587cf173205945bc425984ae096468640a19b3602825b9c5551ddd0f5e18e833c812717f429f854507ae024a120cb730482337a5cec96d127e0c9448f45cb9bda172a5c8cb9102fa05fc5e84b9b84363e125c8c18102f905ee0bd818119012dce1208b7282fb2fc4652817d18d5) (ReplayFast.packedGroup 6 0x49c0854621875e2062280c53d0d550f4e2b183d2878b140428e862116c5035e06b83c50f35188e0c38ea68c43136c7cf8b648c0b07d43e145f78912046a2f2c4c5098e3e620bbc177034917861958a851b55173e16183628b5f005c02880fa8b4316844944327864e0ccc4a145ad831a3a9a019c64b006516965ad89788b4324ec023895c8917122c7be459b82b22e922c7c019023915262198466865b0cb449045258b5614922a0c54105c20b7c5be8c4f02b2315a2a0c54105c62e8c66081591919150662c8b7f02b2314229dc5d90ba624da17ec331066623ba14bc695108901a6033806905f902b60568a010155093e14b8ac682cb2414139850482bf093c0af815b02ca300a127ccc9049e309a29bce47120914164798901008e23c2231cb9b03ed1166482890d069a0d1c4924163987a058c66f44178e562a5a201c67b01310fa67c08ef10202019c10d43b79a0e34741198bb2821f043c22c42a78fd616bc63141bf885a12440df84931212118a11dc23b13cd090e6938c9702c22ea211ec0bf076d086e21a84910926179c38a410f885a043a0f0c549012506fe2ce85a10925044e5d78537193902a60d580a9041a134c2c7820d09a61504054820d09a611ac10d84f106b20d540a28193210206540898fb700f23eec6b7823d04863f3c20b841907d23f7c0f081bf091a12141d2840310960a9a201c46b00f2100c2e7443d99ba05645d943eb977a056467a4373988a055c658433d876a0eb46a240038072194c32b86450006189a10dc20d09a602a427b84a91de2272a088cc4102ae32aa054c4eb09de10dc05485e502220d6406789ae822304441aa867b135d04461b18339087902a62778437067a1794054827f0c0902a610685f70bca044419e84ef086e086c054824306c5057e0af8c7885af166c2f040a9841a10dc277833d0bee010408981110bca086c7c084e9015104b61c48f5f0a3902a6106816f032a0d8c06280791f76141411e8fc307d61edc30281bf025a0ef40544185830a33b41d98ce2830b0ed41d88ce4825b0b5c096882b19e602fc4ec8157185104b6128812d045a06141db81a51076195c313803b06e63af4645815718450dce5958157163d0616128812d045a33e459e8ebd06e632fc65c853b03090dce721803b198906fe11e850500f2363c2d281bf06e516967dd8079018a099c75e85a50b5a123a302cf970329086e1aa867b05fa065410080790e36086c7cb45e58bee13bc21b8604825b20bc09685e48c0b3e0440b46039bd6043a19ec4ef086e0cf421ecfb703290cf6277833d0bee3e0421b87ca861f0c3c1c5843c8bef10dc2778192845308a454045e5999e04ac0978c168bc3214c66a443789a608321b9c025086e0dca0afc15f181d166e2cd815b02ca301a2cdcc7f02be30522cbc7db0f9d163e0c98f81131111667c08459092515de1da8628821f040407f8ef1021d15ce64f8c3502ba2ec229bc15d186514265368047146112962528d5a89770d0c522444d94362a4a21ec32b12f508ee11d89c8883b16ec1ecc55503890e5673d85bc861f0e2c18789f687170cb4191833113250dee1c585290662261219fc157178d0aae2a985088517332c64a8159174d08360e98ea303a6083479d8d6f05160aac19f837b079e15b41c58e5b09750e2e50e832d13650dee503832d13390cfe19983310aaa26146ec897c8557074c6b7820d1e760a2c155833f15f6283c4d28f410e6a38ac15d8af4867f0cfc52c8edf0e4e38ac50889a705762bda19fcedf0e3e353c7a08ad085573cec719833f055626cc50e8a6905e219b458642ab8846177484687350e661cc47158dd313fe281c1558ad8867f108c2aa8edf1a0a1c9c392871f1c56353c8468a090bae0aac56d428b85160cfc4d5832d14290cfe199833112fd0a2e1458b07142e3a6439286bf0c56297a145cbcb087908360e98ea303a635bc0d5833f041a37b417a89b1027e2dd2106c1ab1ade0cfc84087a7063e0d541bd820d15f62b445088ab9134e371474c420d883a174c19a820d1db20a2c1c58a591fda2adc1ec89a487172b3c5018aa3132e28fc043853686f70d541ac831f035642043d3837b0716108c19a83951a0a26cc3978ac6872b2b7c6e48aaa87171774211856b1b8e37c43988dd31afa27fc554433f812e02647db801900be0cfa1bdc3350716113419a837b044a107c76c8fbb05160e5471c87350e62092430e8abd1d3627f21cacad5140a0e54520853785e22e4c41e8b868977283c19689a4883b2bc44d18333083911365838ad7157e2f0c4d6441f8afa09b21bdc41f066a2f22106c33506f62b3c4ee8ab7041a26921bdc6070e4e19ac1bd89df1572420c4d3437b94b20dec5519083132d10765788acd13462f0c559438b90160e2c2f0841c887b26ac52e8a151e6e2bfa1cacaa5010e26621c5c80b083a0e2c5838ad5072a2af21c5cb7907162b5a20fc9ab13c22b541068abc883b2c1450987f916050ffe35e905287b336946df420d881608321c9c7ef14550e4670a8b3a861f0c8c1938982861b16ec2f5423b808e26fa118c047145d08a63858aca83c7370c2f141d383c6074c1148afb152220dc41c8ad115f2202c19584fb0bea15542dd85d50c0a208c39387250dde1b7435f850f0a1a15fc82485eb03da0e4420783ff0266188c37286290cd2))))) (q (q (q (ReplayFast.packedGroup 6 0x57e6dc904081cb237c463830511b101f64b68967060a254a02bc05700fa23ac46488d700f714b4472405780fa015c7d084cd00f613445dd80e507d2124426a8809071e3ce439387250e3e1bbc6a785bb0dee06ca072cbbb01da202479c87250d5e22d481980a19142011c459407b80ae3e8403e856b1352133426d807b086a0fa424984910ba2179c1c780a101ca36cc39a87310dde187479c86f711cd03965b68e9d0601028643588691e7216ec6f080e50e4901ee07684cd02be01ec79c871f0e42353c5b680a082bf21ac43288630d823ce203ec0571f42133426d815f00fa1e9c05481d3086a124c24884d50da617441c782090e4e1bbc0e78a67153a109c57641cf8ad2143203ec15f00ae136c7d084cd039e10d41f484930bce0904486893712ee01f474e81d91229073e0af805709b63e840e7824112f1073e0af805709b63e84076824112aa25a44b186c11cb1057e02b84db1f42064c02b84db1f4213340af843507d2124c24885d10bce0e3c12081cf126a25d402387ef15d1073e2dd8dab0e4e1c9438f86ef1a9e1bdc6da89511266086c1fc861082bf015c26d8fa1048203b40af896112ce40cc35e8d4f1c72256a0afc4cd01da1c84104822f0e3e353c39286af206638e44ab405780ae133426d815f0e422c8a0afc4cd00ae136c0af87a70ff620220d9ced5043622a20afc20102bd039642d847510d101ee46a88d904ba22aa02bc4cd09b6015c03d87a70152074c36980e50f96155441284d5063e3b7c3938229101606ca072c555104a020c11483cb08160f9435a8727041101ee02b807b09b60adc0e780e512190ade07280aa849b0e3c07040ab9246258c49b8979070a0cc4077828d0aaa1c1a03ec9790e8625da02bc07b09b6015c055807d015106f613f833b059a06f4280407d80fa133210dce0908ea2a72104c5e11dbd01f621a807d0676165a055c0ab01cb0b5c42640ab80ae02ac2668435109a01f42618fbb04fe151475f40ab8a76086c0e78099126a24842f88912813314ec20a4057899a08342e980570e420264055834f069228945118a1f17fa4232055c56b0dc203942c690891509026653980aa80af093412882b716b608bc10480570a0a0ccc779871f1a9e38e474680471251025e04c838d00c2025a02bc33b00ae3c4442642098ba615ac10442b78ba615ac74e820984121822126c5d30402086e5ad8459056d080639084cc839f0cdc14e852b05a2080474082a3039d082639987310d5e187479c86d681570b5c5db407d80fa2132050c56b1b6a14c44f4407b899a01ec26d82090156136c26686c716de15ac39080a084133e8424883bd043502ae03d84db099a093439080aa81cb0cac54286e0815708340558fa101ca090420140e5841a3e8412083c5000a17f410485a91e260392104c2dd0986174c2b586090e6a1b7410488510e1e1f92104c5d30ad61824398861d0e6a1b7419a82090afe0c9c47a86c31cb223e216ecfa104820cec18f85d3041102ae7d0810101fe3e34033806500be007c00c85230a3e38d42b284030ad61c84055836304e21c2a055c54f063e0d64372841f015508262b586090e621614104424d8d2a3c4c2f242098d16254a03dc4cd00f61e9c104824d1646024e40489a91e721c9c38f86dd1a9e024c16ac7e31da9093605484d50a39082626687a703a61b1c5b7856b0143202418886c710121f8c2aa8f390e4e1b74049d0410df501ee03d82090142133426787ad014201ec18f82d501250826591815f90ba20245b682dc81272c8c5e5880880f7133405084cf02be01ec1e28005086a1e8c17a84c30e5a024a03dc33706760d541ac807a8157116429d8db480f70f1400284350bfa1e8c261820905a61444396853f0a9e15141bb852104d601ec055824d0b3e169c29b438592460bc449b415f82be283405082d50da615546d587270dba2094820822885ab0594266415f899a028426782d502be0bd416bcfbb0b3d057e16b83850b7615540af8daa870b250c490896106461f2216bc7ad09990b5626680a1099e059436a8b5b063e1554303815f8e4e1c9436e86770d7e057c1c24165899e1c820afc6eb081624643158926814302843638b6f0ad618243988f670d55028626684db05ae028431287a3170a0bd439082d506ba3eec33681c102be100c5ad884f088a025c0b2444580ae26f44a08931129e0cac22240a185ae0c7c19b80a10dab167c788881681431b5420140979f76025c04c826900360282385c05916b51bae361892912363b8c4ab46e58e661cc4357861d1dbe1b5e49089670eae2582201c95512f225a4532896285af133436b82f505ae1eb47dd866d121a14ec2b586c30b7636ac6de871f04e2353c6d9845906c6015c20146e1a0de36aa049c52101251b6e4aa840b12b91b5e26687210dae19b440b46d7863e1b5a2cfc6db0b3e320c0c08be08db7167c66f422b9cee08aa36bc90d0dab14ec2b58b5b0b761d82364d02315dd1b1e47588db1192299446b416382c62ed2361c95b0816254a1a0c34111791aae46386ab11a919b67dd866c8d57155c39a87310dba18742bf8e59100919b633685648d171cd439886b50c3a3554435895b1b7e23fa336c11b208e04720bbc12302ed0e4617f83908017048c005463f82de1e4a313cdb7153e37ba175c5d905d5002e0bc800a8217) (q (ReplayFast.packedGroup 6 0x3de2f18ade81cb003c26d80e50b3e3eec40b40e588be028e1b584cc810b0cdc38640758bc62b5a02bc14920562a52008c88d10e60c94437400f810a003c02b84c5002223ac2b580e509a622ac4048075112e08bc74088811e6e238a03ace7707f63a7444088e70a72221a008c085001e015c26280a9041a0014008842d1c6203dc044824f089e083426980a900ea057c0b685e7091e0e7c1408f270f52089c051841e82bf13ec2b485d502be08dc0b58047148a3fb46b8876e82d7155c56f89b320820cec807827f0dfa14f43768e3a82bf155c5508a7f02be3fb203ac3cd047605ac0b685e7091e0e3c0c2814b072201d45348a450ba61cea03ac04715be01d45864185954228ac53f87b31bc505b630b8b0e82d70f342ab84fb02d6052c3478e1914d105ae1c98aa081133a8c0544085810a015c2628089029f1fec4704089810a155400780570112134c2dd8dab0e4e1c7c36e8d4f029e08bc0b580f30df637640a6416b8b7636ac39286bf0aaa3a040b683cf1bb205ac464416d911e227c2e488cc82d716ec6d587250cee1c9c36e86b50aaa234444c88ad1106102c1ef82f1051a14a437383e4829f16ec6d587270dba155475186fb1bb223240a6c75d11c903ce16a88c8811302142dd80f30aaa06cc04440f391921c0c46140899b5a236a042c08500ae003c0548555098a08342dd8dab0e4e1c9436e86bf01122cd407985bb023b36ac124872681e7182c56b40978b7636ac39386dd13a629ea044c3fb066e34d455d8ad30eba2bf2042c057001e02a4002855502de083471880ed0b7636ac394864f010a022404b832b029605b40b58027017203cc6ec823081e716ec6d5871f1aea37a439286bf10222aac51d83cf0bb21b8c25c8469042e0864215842920fe069204bca751bb229aa044c5bb1b561c9435f87270dba15541fd83371a6a2b146ec8aa6810b16ec6d587290c9e1c7c6ba8de90e4a1afc39386dd0d6e1ad405480051c6203b4269846f02de10fc1e68ea30f5e022404b832b02961e1c38e816d02d616442158429042a085c10c808508d2069432986550c6a184c33a809d080a208402387d2812f16ec6d5871f1a9e1c9c36e80a9000a38c407b842d0022155454e85e7091e0e841cf80970ad6376476a8a21069a270c2be828104460e74012409788222a02044c5bb1b561c9435f87270dba155434887430db24144824803b03da104c107400f80ae131421f800f012e237c475886b1e821cd42b589a9118e0f343988dd3096616543dd84b7085216642c5814f029a1ccc35f867d0dba1ad472d85d30ebe1d8c455834f05d6136c04484bd033e069c1768653036a184a04bc4c5012e23842dd88670f3e229204bc097135221b46ec8860812f136c2dd8dab0e3e353c04b8f411191025e2dd8dab0e3e353c6f48d85012e03cc31388ac81e710fc08e814f029a16ec6d5871f1bd2361439386b50f5e0f3439286bf0cfa1b743cf81cf011306142598cf719d233c421480f30112306c5cc8ea71f7615920e7c151117a1dac2ec814f029a0f3425e846902ea05c425981a71da21664214865311320bb430983fb03ae23a208ec5bb1b561c7c6f489d51f06234204bcf4111b501f62ea81ce801f015c26284db012e003c583844f12da2af403e842d14ba0d3c76a87350e661adc37786bf020a2c0c2f3848f049a2b52082c5750c56278474e8a1480fb25b47a087330cfa2bc42e98a5d020a0d3c7688ea31429003e719807d085a04744bc895303a62d6c007893483a7254c1e6856b0bce123c4ad86c3071e3d24344400f85fe155c2b587850f1210fc4ba87ef09f62ba4490822f0c561c447408719085610a447f8e2b0d6a003c3dd411d829204745638bad15bd04767a087311ba63e0c25b83cd155101f603e8149023a2b1c6548caf07c219b45c6411d8dea3d0455b8731079a1b2a04bc057098a025c08e81d312de0824262896f0b7636ac39386b5129a136c12e8ea31b7e08bc109ce8111f5074e02b8097023a155426285bb1b561c7c6ba821303a615ac2c9879f144d084e2dd8dab0e3e353c39286bf0e4e1bbc26282130ba61e7c7f68a408427297c1ed8e9d07f6278c2ba8b04823b131408e821a841324fc023892e823b13142dd8dab0e3e353c08e908d0f3e294208ec5bb1b561c7c6ba84db098a04740e9ca970a0e297a08ec5bb1b561c9435f867d14be04744f18e9d07b504765798a5f020a175c1a58ed1142e004408e820918e1025e02b84c5012e084c2dd8dab0e3e37a46a781d31ace251c2dd8dab0e3e353c6f48d6704ba0ade2dd8dab0e3e37a46a78d670b41097626d8ea3045e3b642dd890b07f224a2117c5a30b56043c71841d392aa074c0ec85bb1b561c9435f8ea3124624dc2e48972842705244ea85bb1b561c7c6f48f831aa62aaa107c1330aed074e2dd8dab0e3e37a46a9400f879a021c56082bb0426083c00783e6812f38cc0e985bb1b561c9c38f866b1a9e025c2e98db50e0616ec6d587250d7e08bc49e8343125908be751891d125a17244b240979bd225a44aa8423173e25147518d6f1246240404390a5122a37b404b8937070a0d54589865e83a705242dd8dab0e3e37a46e5874703a62ae203ec9790ad601f210dc7fb12dd082655f840b15ad080672e8f8283b305243ec41d3879a36b425b814912d106ce6ec8627117d) (ReplayFast.packedGroup 6 0x35bc27780f901221f5212ec04500820a4c248803f098e0a7c0cd825d102a1aec204904a84bb131c149825c853f010401f88fc852700fc02084f30ac90a3626d805c850715ac4da4281808a010469d8c6b08e634fa12ec045008231dc6a384731a99096e3b2876d0ad61554028804f00a601543a885df0eaa3a8c6b787450e82171c2e6424f8ba6394476a424d97662e9c1298ba4847715b41e5840b080d08de22f83f51271067e1a8819e84633a9c28141d983b211fc745410f857e0594087829e845f0a84168421f81c6087c08c422b8b3a22ea114c3b51e45089e17181231e05088e12285471735087e23f847701e508761e387d0843723b47df42198ea6220a10bc45717a1083e65a84e3195908262b78bc50ae9078e06f82e7020d0046187801083b3003471241c583f207120d3c4dd034d075e149861283a72adc55c8a3303a6252c76387310c3a39ec55a41d3841a230a0e7c00f09ed071678c8282837b15b437841b996de1fa446d41b584420872008c0110641002605b8401001106ce42088bd03b22a5a0d3c4d9001d021607680848343068444487df117906863e6889b068e22120cfc633068a18fc4a24097812e22ba0c2c89f0c1a22c2007c4eb001d05b60a4814b128505ae1e284b482cb0f144094163878a0e5a075c3c501d5053e1e281b8825b0f1422e410f878a1152082c3c5058d03f61e2870881ef0f1416240f3878a03f2072c3c51d9900361e2800c81370f141654087878a154203ac3c50b6d003e00784c700ea021c46f84c7029d022605088d6810f01d400784cb010e23ac46a85d307aa233a043c075001e132c0438601010e17146d5871f1bd214ba043c8d70aaa376446540778d7e15542e2856920a21d0c34890491d8607b401d84a30afe0b6c04d4075801e131c04380e500ea25b4044844e80eb003c263808701ca113c03b800f098e0394043807509b629741e285ff0ba62b547f687330d7e1cd4377866f069e041458185e701e6278474e82250afa043c1fb816281e72b540d089ab0ace0ce410f8ecb15fd0396072808700ee003c26580f302ca1cc46e9812d0ede2b2421380f682cb174c7f68db5097629fa079c08700ee003c2658f410e62374c04480f281cb01dc0a48087001e132c39b80e4825b096c54340f7948a356c52640f3892e2582072cf831d762b2204dc0c30f85021e3fd8077810e003c26580750da602242638b0712f2052426d84cb15de16fc2638b0714d2176403b8a1d0fc20bc414685350e26412458785e715be043c59284a480ef29a42ec89790b7e2c1c2108e331d3a0cdc14e89e705460d2c0fd8adf200a0f3c6ad809b163a2f9430f807705ca18b2055c3650735021e00784cb0b7601d42638dab0e4e1c94377867701562b9c0438ae7082e3a7419b89e314be15d414a8b048157003c26580e501e602a405540f38b7636ac38f8de91d4603cc6ad822881e715542dd8a8906560712072c4cb0b7636ac38f8de902923aec2dd8dab0e3e37a47c18aca810f285c7718a5e80eb003c26d84c7099601d43fd808715ca2bc424e8eb115fd021e106808712c2174c4b38421093a16fc37a846d07fe33da043c1490ad61bd42e9906d15c101d610680870b7601d45738af3093a175c6d587250d7e2c24580407580ea25a484789628147001449140758b7636ac38f8de900e9021e3648b0715f625e433c8a6880eb052475d874715c5003e03a800f06ea021c0518b2310123ce4393871f0d6a353c07985e30df5028e0078087070e133403a80a301ca133c7b084910ba2179c3d38fa10206105446a886b1156239c2df834f1bbe1ccc33e86bf1da2225c04282ef2091039604384cd0f4e028c03a8b6f010e003c1ba84db01ca236446a886b093a112c67b86bd1a9e1ab46da817920d103963fd80a3801e021c266807506ea235c46480a302ca236a051c5bf11d63acc2254097808e2272043c00f098a01d41ba8087012e237c4d488c7079a3d0439a86b5131e0f8a04bc3750ff6021e47588c90b7636ac0f188d080eb003c26d80a309b6039400784c5010e05ac03a84c5041a113c127845308be025c07b8047025a37a43b78a44825b0dd435885e3148903de227837501ee1ac42f18a7e81ef37a46a78d6714fd025e12780a906ea2a84534814b0aae025c4d980f71aea1ba411d81bd071204b428c40f786ea1ac407b40978296206c4038211106a1ac203ac37500ea05b42dd8dab012e1c9c02386b5146a178c520416d86ea16ec0b6832b07b105b62dd85551b5637643938e2b1caa29f204bc09714e101d60b68abf0b7636ac39386b500e905b62dd8185065605b46e18daa830b3b7c39386b5083a05b653a85e3150105ae2d2816b0656251415b893e82d70dd476f87270d6a05ac15b8208810f003c26280e5010e05b473b80a882db39dc0b6815f030a0cc449189170f4a0ba20b6ce7702be05b40c2c91312f224842f8893482db14ec1ba8edf0e4e1c7c35a8d4f1bde05ae4aa896f0db638420afc3391bd9021e00784c501ca0dd40af80a9010e05ac19688fe82d702a417e40878152021c0b5896d12a623fc4908935066a201c42b86b282d702a42aa8edf0e4a1afc0b5892f0c56247a0b5cedf0e4e1ad40548a5911ee201c4a3415f801e117c0af408792aa25e44b78edf120215840438dc31dad057e19b822b05e9))) (q (ReplayFast.packedGroup 6 0x2d1c10681f502561d2459f4031800202747418019003e00847758137165a3a9c5908b110c822d6401a8b47041a1d2459f8031162a3f145a9403588720d9c01a80f70bce356204ec001005700ac0fc400182de01145a18001169e030c0258b2d16ae06240c68b3316322d245c18650807b11bc731402b88a22d5a000c00100472d4426f8b5680030efc0228b43009602d459980d5004600047538b21040e00ac09c8b47013a02fc01e83af08e100ae5998ea71642081c00b80cb165a048458c40238052009c5908b15026a034400b400196b202d4599804516862c440c38001168206ec5a68023033a07d40f88b47167e04e40db86f906ee053c0754023962213ec014802b0a16071c5908b3f0a2a008c0878748833b00f40b780bf009613f427d8df70c361964353839b08de3df459082070339071e01383ef162906ee1b48f2107da06ea000c1ed000106ee7e4851703760dbc04340d5808a2d0c05a8b3300c201940f480d516b208745a08001030f0ebc04ecb4d06d23c545ab400182de02fc0258001038e2c62000c03b09fe13ec12a81dd0cca199c30d86390002027206ac06500c201145a18187022902d61df8045168604dc35080d5016a3a0c0c3cea7030e2d1c0e48b58830f2c8400c84fb09f22d64101821d167e2d04158877304a209540528b18816b2cb40f48137008a2d0c27f84fb030e2d2458c80b504ae275c31c866703ba2d0441f8b5881a7066c24d81f8808b034c02281f8840f055c59641f9801e2d4a09dce63169904860b9828c808b034c02584ff09fa04ec1e08b59040e21fc0228b19019e00dc58a802700de07e408c8f7d01b22c8417a8121087e12ba0fcc47916ad034e069813703f2005c1038b5883f30f0c5ac41c7831a2d5a0afc3b3025104ae27f84f90562071a094c4fd09f2111c1c04117818202fc5a78b4303f2065a025c1171666048c59381291642038c0978b4702622d44025811f162213f427d84f91efa087c78b846f087e116c5a68fcb1695045e1af8b47026604ac0928b5116422c9c08b8b56829b1afc3528005172a16d41b6411d841609cc08e82a1029a376c4528047116e08d443e815f114a1f345d54235823a09cc10582a1029a376c45283cb0ada011c45b85bb0aae36ac82a87270e4a1f3435a86dd0cee3a741f28583112608d411982b4829b09cc0a682a191d6174c7f687350dba1d74471411d85420474475820b055620c414642ab91560d3c7ca88e28543047413988d52076238a0a6c5bb1b561c9c36e814c823b16ec08e8272853f36ec3ae42738df623442e9820b0aae35bc43b82731e5e3a74447889f1e6e2332139c2730505082e205820b11a10a4e1498d9484171efc40241db916a236a0e1c1c3055507562a986d0837b13b40074191852a30ca0c2c5f9079e06f2090c6191f4502f60ed866901790216177808481433e04301404f811a013a04bcab10142273404b8e9d0a11025e5188097129227ec178834f02422ab2050ca310142011c53640a181420cdc14e8a310bbe378c3998aad0aa60db2050c9fb0be228c203ec5db068e3b9c39a86dd0dde155410585bb008e01f42879051049e196c0ea8277075e1f0a04bc0a9118101ee050809711d601ec2aa8f5311c21d6c468407b812e0284475807b1191025e04b8185099e06420c2c1850ba602842df849b0bd6237c7b38712830b061405085d30b7e126c4678e511fd9061630080a0812f12a459181850142025c12f85d31ea60a667368d82830b12a412f818509522c8c0508e5906f21c7a050c4a911ae12a4050849b0aba234a050c4a90ba6126c45080a10f9a3a74465857b11210a36146886a852b136c149c4eb09de13a40e7428d8ff621b2140c00516f50976148830a802b00542a541cf802a073a0d3c015034d06d600a81b4801f0054007425b802a17ba06bc01501ad085e00a854882d700540b5420d802a26020e4c015139d065e00a8790832300543904183802a0a52035c0150321016e00a87aa80ab005414c4053802a1062028c0150f35013e00a81c8808b00546fd4043802a1e5a020c0150e7100fe00a8432804b0054012401780d6005601f8045002e010c020801504b60144027805300aa08343bf877b0f161e3c71c86bb0f721cc43c1861d098a36ac2e2877c80870054028804f00a6015402181830f1d010e020825b041a00543bd801500821dfc26b8f410e6a1ccc36e86bf008630fc3be4043802a37e44e9877880830114020805b032e010c248419784b612a42d784e109d213cc4e5405b8356134c0cb4043802a1e2c2aa8051009e014c02a84cf0f1e1e0c6ec877a802f060c00a804f00aa016c0218775002e085a02dc183002a1e2c0288053009e01543c787830f721dea021c04f00aa106c021803f098e3d4c02d8271002a0144029804f00aa060c3c7877f0bba1e2c2aa84090505085e00a805100a6013c02a81830f1e1dfc2ee878b0aaa1024021803f04d209c414141999ec6181a0c1c25b086e066200bcf530835005600b8015007e0104146401789ca005600a8293007e01045c8828118aa0a4c022803f03062fca00ac055009e005420d804500820a4c248803f1006205410b840b17ee060c69e4015808200fc12e8015002e05f662a8bdb030605f200bc25b0292051c3f84015809e096c0288041007e159400b80151d46) (q (ReplayFast.packedGroup 6 0xa2c056825104ce21542318c87046608f201ec1ef03e607d46478c87047e3252018c013006100ee0fa8c968063029c34a8cb6803f32d4009c01f06b600840098ea7031a2702009c01f06b6215402280df087a004c1f5812706aa407401d8b89172e191432981a506b22b0a009c013003e0d6c0108355203a00c4009801f06b60084022843d06b22b0c14585250282037c42a901d17121cfc32682a90ce602a407c803d04a2099413e822d07ad00f600c829b1ed100ee00f83590026007c1ad8021008a00e480e812501be215421e8b890c96191c317803100e20564322822907fa00ec024802705c20a2c5618faf02160f744dd8cea8077032c164823f03ee2b0c1168fa70116339c1ee87b4806307cc0fa8049047e0a2a00fc02102ce031c09e80310c4600ec05480f9005600642728361014a007c111838b1a7100ee15480310026007c13181c480630d7c0b3401380260d7c010803b0026188c01e82a906c2007e1218031003e05844c88d2e805f00bc68a403d86b6004a017c2a718d20b8c6944013807600840b3804d0582407400982df0879004e017804d004200ec0b382c900920b0480e81f3057a2c5c154803d008a3e84025801307d604cc17b867f0d02199432e81eb1dee0d6414582330499012e7be8020807b040c21b8192805f008401d816705824074164804903e60aa47538855008a150401e802e807700847c0805102ce013442a80450076037c025806700ca047c0a0813f07d640742a081ef0ed2192c32283590ca63e0442a80a90eee0a2c56184611bee0ff424f81a5125a138c67e85330141012e0108f8100a2011406f804d007621540b380a9020203e403680af019603241fe828b03da0d5480e81250a82041c3bb864b0c8a3f4c23083eb08b6012a036c0190152029a028c0210152031c09e802b01f213941ad83610032029429e8ec1061e34e2017c0211766056466e862318d2058469782c11a5204941648d0703e60aa406f802b005e0d5c19d82f7076e19fc3e28645028e041a026c59b1985012e67381591771012665d8159174101165c0815918b500c60188b80807b037c17081250d0e2e2201acd250e7e34b2018c16118c900be0638e350982039a016c16d12d900ae063813d1d4603e400c82a51db20292011c149028e0d3c513402188d600841ad8113133605845bb402198122e2c076808302d2044c1ad846a803f2e045d38b8b17661cfc5d44009875a0022009c47f01c90006010802300262d2c58884fb00562d441e080010052142c590814108b604b42f384ae8003007c5998b4f00022c9c59680df02e200b458c8073005d00b6596802d00da01c458a80c5002600c45a5402d803e2ccc0008b2702e2037c0098b4b0072012c27f84fd0c2a19540168b15018a01e4018cfc316a500b60ac8d92805700ac5968001164e05fc5a4402b81a62ccc0098b4b00022c9c01c804b09fe13f40158b2116a6117c11b8f25165a2c5406c802700e21854323802d021100be05b8013169600045938039009613fc27e86150062191c2008109007a2d32015c01316960004593802b005d00c627f84fd0c6d00be0008b2701b600a40098b4b007213fc27e86ff0c8e18540368b531f8a2c540388b2c805b004c5a58001164e00ae23784730275004e27e84f9002600845a883b302be0dfc1c08b2107ba10fc5a9802b169e0f8458a8939001d00ae0108023837a2d4a010c4e916a5004e00983b1169e0ecc0114013803e2ccc34d864500022c9c0108b51005600bc5908141002602fc060811716862d3c5a08b2d01ae089c5a34013805e2c84016869700422d440008b270072012c0268013168607d40f681f1168e2d045ac8b3f0f2a0b0c33d401380022c9c01c804b0d2e00b402681e900422d440178b210282065c5a7801316321f5c1e48b58802700845a8802f1642050400f8b330d3e18c434d86a7005a00c45a68013019e2c541848b2c806313f427d8048805f00b434b801f166600ac0108b510d3619143538001164e00e402584ff09fa13ec06d861300da1bfc2378045009a00d40188b19168601bc58a80cf005e2d1c06b8051169e0eec5a6804988020e62017c001164e00bc5a44045803e2ccc34b86430d46198c0008b27009202fc05c80c116862c545a7820701ae03c45a382a916a604ac1f88095167d00d60008b2700561bfc2378039009601340188b43169203240008b271f4a036c5c482e7168e2d043ca8b5880632c440fa81ed03e22d1c5a08b59167e3f340db85811f820ddc15c803f00e900ae0008b2702f22d22010c69b003e2ccc596864500022c9c025809f02e211bc2398b4d1692078c5a083a716b1004e34b86a300022c9c01c804b09f613e41dd801303d201340618b43106601440ff8b41168e077c59f401f89ca2d5a000cb57003e04dc0008b4b09f606242fb8ea71dd611445a68b2108de2d441d780ab1f6a04a200fc001169600b427f84fd166600ac0b7801f16422d5c0c68b19165a00dc059807301ba055c30985b2803f00ac0b78b3300022d2c58884fd09f613e40718f7d08de2d5c23c818d0916120c2448b5116322d245968b4d076602cc03980ab0d521a6433a863907022dac3288f79087e09445a18b411af203cc0e2400180023a9c0228b43013a04dc7758e83006219845ac8019003e00845908b11006a) (ReplayFast.packedGroup 6 0x170484a40598ad6011c3a5874f115235dc02c85bb0d7e412417785d3061a04cc2b586ed20860ebc28781ef0aaa01f4023827100ba390c0618efd011e0d2418f836303560a3202ec27904f616ec2e9856b0ab21bb435f9043061a41241d787f50f85012e2708e1a808b17244b8404380660c7201dd0191cee0a5419d88eb0ab6170c591814d214500de005802908d500ce1128e78805305bc753805c803f01e41564009895a12ac0214007852a32d2001c0030192138c27284e1034e134c267800b17be33bc67a8c81076a001c62d848919d610044ac80c512b5001e00184e5034e138c67784e119ea0ed40058bdf016e00dc64084d3003e03242378127000e26540a18ceb0c9610fc24384810c762dac0048989183200a41ac8067199500260828cd11e3a33f465d809b02ca03fa001c0c909c6139427081a709a611bc00f803b063e056c0258989195a32c405b8ea7076a04c462980071956121c24080450ca6195c00186450d9a042408684a701b20bcc21f80f3192d001e0048007006500ee26981a70016032427184e509c2133c23780b30076122475380d102220cf41b980c117b230242008449088625644ad895d0b12355a060c157178e10044ac895b0f421ae201dc46f09a6069c27084e509c6032405980c116e2035401d80d3196103560058c53179e31940d283590ca6318463486350ca100ee1da8b710182002c06a8bd9193a01141ac8355000600ec64a40d58182034a059c00b041e35245fa8849026202cc7538c6f01a719244ca40d1801611bc2448ea7022221241d680d302ae31140688bc681a70eb46588bd901a304c425380090d9d03260d3800b09ca069c269805d019e3a9c06440cf97be01745ec8ea7067d03260bd81e6818b100435c862712b902fe73d8972817b262c05e898d0d12261a05ec7310c3a0e5205dc11d117d02e66598c4702ba2efa05ac09f10e902be47082d91149025e08e8096810b1fec4b78085014725542dd85551b521c9c36e895d0eba25ca042c5bb0aaa36a439286bf0e4e38ac49b853b0146258c48680850519028e21784c912e617240518b94810b16ec2aa8da90e4a1afc33b86af0e4e1bbc7718923000a0a7474e89150aea25dc39689692066021480a40ad899e0a4a047c55503310146047805081572e440be409596522382038c0710129029e2ae844c813f01d443c409d808e0252049c11d1189022e049808a812b298c04e89ed013e28a414780951262229c19181471019025604a809d814e1c7c04e88a6814f353c3448a42813f27b404f87310c3a229c74d8a60813f298445380a9126227b41988e9b211a1c9c38f8a530d6a37a46e58a5b0ce23d4c2678a4b146e0fa4077819106723a1a04eca6108823ccc77a8a291cee16f204ac0a9114d005e17d82f9002d023e12c8be504a62fa2046c05301170474464408796da0d02041c6771dc60a32040c0a900ad01e61578d010566349a03ac88300de22044af80739bb221da038c5d305023d02037cdf911c221f446f85bb0ad6174c2ac86091eda1cd42af88dc80db18ac456403f800a0e0c2b380051ce200fc11081b501ea085a01fc5671ce2091c12581cb011a023c01f806a80af015c44b406784ea09dc6fb4057913222542e186df2125014668b8d1f04aa2fc2026c37b1205012e005885e809305bc0cf4045816605da01ec4e70379000e09180028073226c4458325115500be153802e806b0c5c1528e8280633a9c1178e82805b097c4f28826804f319c64f817f1a61007e0058b2f003e26dc58d801f166e05cc2fe854d0a8617fc1ac8b5d04da2d1412b89070296243a00fc5ff163615342a1836106b62d745a2826d16aa060412b8303120d002e0058f1100163edc00f833b0151007e005801f004e3504005801f004e00b465a40278316009a016c00b003e02a401682a9004e062c63b836106be00d2013c0a91f6e3eec2b38026805b3edc7dd85671f72009e4c48f9704fe173c346401f9e22002a009c0570059002e009801f1902008400580a902ce0b0464b812f0592321c0f98b8b01720aa40b7802705ee1a0c7bf4027803e059c00580a9002600841608c9719460b8462985ad1969007e005818b003d006e25481be8017004c010800b0036323c01c8c9503da2e2c05d8ea718a6009c018801d003201fc792843f1dd209ac65b8f21195613cc3108cb080730d84005401b971629247538c53018e04f427a8cad024e32dc3e8883f077a329c65583e106ca11cc1be843f0435002e00980211d4e314c5c58c8102ce006c15482c90582321c64b8039007a0a2c119800b194500f61318ce08073004c010816700360b0464b82c9190e0aa45c58b2f1d4e323c0228cb102c606bc62982e303e6320405c8123007213c4656803d075a0ec46558ca708f6398a022cc53191e0b8c0f98b8b190202e40918039004e012465680cb1b3a09440f586650c360ea425180a71b3a0074040807f008901260d781f3076a00f605e868504a2338464a401b80262e2c64080b902ce00840138031003a0064040807f1c8203e407f8c9700ce050421f8cb1007a006c7538c53024600e40568045195a15dc310846f074632aa022c039165e18846558fc7074a11bc28d85130c52021c1d983ed194d006e010801302ce00c400c8e41192e00f400d8b8b19023a9c62981230e0a)))) (q (q (ReplayFast.packedGroup 6 0x1c7538240800f3c440198007000200b400080ad000a003c744846b007600a612f80890ba60a62003c0071e2200d401e846b0066006c6b78029054a0a7408a8e4b00ae01947328b67197a05d40d440299ade00a4242848d192203f403f83d7063500d60198007039e11f40144033806a00040198ee1000d00d600382951e2211ac0258e9d0de500b614a80050036076448840298932010a009ca191d05004619d83390001001e120819300350006000801b000e004401a801100023c4401681a7000e006c2818f8103ce006c0bd80ce8023001c01680010036004402288168023001c01680010036069c01b400789ca001c1ad8c9f005a000400d8d31004e06047c08bed1e2215ca003c029035a0d84008831f09ca001c00981e10081004e4288040800f00b400080070036051c0a48013066227d2020c295097d00a6020831f005a00a40d381668053010418f802d0002006c78881a700522622020c001003600d4000801b008201167c082408083205c01640398b3e006a01acf110b3d00be1ad8c82805b00b42b88057051e000400d8039010e097c2e385551d32398438f88410ba641ea000c0a90096134c054804b000206ac040831f04be1bec2b6807b039e10243fb4001806a00bc00080a90102012c00e81ab015a097c74c85550e3e0d8c03480450432010437d4045809606ac03d825f1d321c9433b81cf003a15c40d5825f06c60bbc3a681c1048a0fcc0d5825f003a15c41b182ef0e9a07040ca82450d1a3e5a020cd750ae208447a281850f8d00d605484d3009500be054805d010100b6056804a803700b401a807d006a00bc056801b00e100d601a802d011e00bc265828d006a00b40018973017e1c9c715804106ea3952020c4a91cbe08ac2328005014100d604c802c805f00bc016803512c6248c49b8f3901061c9201ac035005900be016802f006b02140168071034601b2017c02d00f200b4154896312de108479c87270dba1e342fa872500ee25dc35f86af000a243414e833700ce01544b4402d8b4a24d44bc802d1e82248439986bf008900b617f8979126a177c14e8ae9066e0d3477381d512e1007e1ad8034803b011c004801d003e15c403a821100de097c01686fb0fe60274472401f811600760238df5054600241ae82951bda0a24812801d1e7a05aa00ec05701f2007a004c04700120a5413f8f2f050e0a1400e804b0ae2068412f842d0aaa1c0402b806b011500760238009052a09fc1ae82a304b6013c7408e7703ca007421885a30b56369c0208f8106e2125401788ad114622946a8889c809f016c027404786ba011a027cdf506c2013a023c295008d013e6b7831904c208940c782890231011e023804b1bea4034027805300960a8c08c81e5005e0232027c0470096013c3868057054609fc0e6801e80a7011c025804f00a5023645088a3115622946c388ac80a70194025870d00ae0a8c0e8801e809f37d472280fb200e39dc144404786c2011c7d0804e808f01ec26980ad06c2073c0a2804700a6023404980bb0346025a023c1ff040a007c02b40398ae220b4023803881370bfc0164095852a025418f8f1102cd0256277800a803306ac0638e830032029200dc09b0036001404a401b852a006a04ac5a30b72027c04a80a31342253a051c56d0816376c4b587f70386084c5ce409f92aa25cc14f8dfc8137026c4a9401b89523a2414680031d4e006a04dc9790d12092439a408f92d201c44b985c30aaa3684042407d814601f40388e390e62374c4ff808f00f2253204ac9191bb6247a047cd6d1c7101f62aa807112d2074c03e8e7b12c901f620583cb0e4e1c7c35a86b70dba353c13783e5047603841ef860f1bfe095c058863d075501e6258808480e301c44ad8dab0e3e353c4ae8de5125101c62dd895a80db24ac4ab85df07a23fb2027c4d30325012e02581da807723ac002804b03b615c42dd803b1106209c1088e270e4e1c9438f86ef0d7e35d4456825d1e860c1c474872d11a2238440788e48097012c038803b009623ac2b880571fb61c9435f806c804b159c738804f0049012e2ee856b04be15540258fd880e301e4038807d023a231c0378bff119d01f6038807900fa15c42ee856b06521c8a03ec43f023a02d203cc25f00e215c403c88790ad61a4c4504079843215c403885c520ee1b1438f8d4f0ffd01c62b88883104e23ac2dd8e270e4a1afc39386dd0cd611bc0dc82110ac61dac3b38c3f061a17b446b84a1093e22b417980710c3609ec11c852680e323ac2dd8e270e3e35d4392846f037208443b587670bf60a442f486e3084a0a3441888e10846054c0aa81d680b309c401f404b809622c444d85d9117a017402b85790aaa0c7c3dc88b7015a076c71c86d11171012e2aa808b065201f437d804b00b201c45918601011101c6045805d00ae0c7c265803b008e01c202cc08b00b230e404a405983fa022c02e8b230112011c02c8d830e9e0c4c0d0807880971bec0fe808b065201f402e8057063e0a34043808f00962c8c023874f00f1012e14684cb00960a1c1b0827f050a00246708f2f00d610b421785b109ae1ef4057404b89960a34043803f0936012c05388e0811f16ec0a8820080fb02f4213809e80f3174c2dd85551dfa196c3c0824f081e1034302403b80762392033d0330f82405202ec25f1052) (q (ReplayFast.packedGroup 4 0x3a7c01f400d84be00044758337053a174c7a081d511c500060008d6f00ae003400788830eb22392007c56b001e00344af8ff2801b015c0068880801f006400f804d0026003a00fcd6f000100660008057001e02b46b7832f0aaa21f4039804c8027015c197831f000235bc14a887b0e06403443e400f800235bc026856b1102174c471855f1b8100364718f371155001e00380131d4e003c0068f11003d0036003800d003600640c0843a8033001c2778bfa801f004c006800700360a546a0818117f6003c00d40138036004c00c80268027001c00d80ab018e004c24d800d063e172c04a8001063e15c4025830309223bec1af82cf1c9e350a00fc4ef0fa9004e003801b09e62e3c7538013000e13cc006801b01723c445fc81811a7d004e00384f3001a006c69f818117f2003e0098086801b001c00d800d0156003c0158295003e021c6a0401f81560a54005400f803600340558f11000e06b40cd8ca5005e172c14a8021010d0036003800d003e0002006c007001e3a9c7518005005a0d8400d8eeb1d0603a400685e700460d4c1698d8104d20124652402d800e004c000801900470d7c018401986b6001a009c019044a004a007c00f0bfe17f400d8b611662008c0d9400f8bfe15c42fe801b16c22cc41a481b2800f006c43880390036) (ReplayFast.packedGroup 3 0xf4c6d982190e620044004861d011600fc34e808880270014000829d09a606ac03d81cf1d3a0cdc00a8f2f003a0a8c18a825b0b520d8c0fd854f0772005c0658050801f0014269800d0aaa000401d88ad035601ec0e78e9d066e10247978183041223a2002c001000a15c46b78e9d066e3cbc00788ad110614e40c188e8801f006c2e98f2f1d8a1cd436e80ad001a04740d880b51cda21f2002c07b000202b414a801b001a0bfc01d856b06920f4c0078f2f000a00a410c808b085a119c1c180f5002209fc012400f80020bfc01d83491daa1cd4337800d0ad60f4c03d80ad052a15542f98215063e00a410c86fb0116))) (q (ReplayFast.packedGroup 2 0x18c14a80cd0b0e2624006801b000e000c08d8502801b10dc0ca800980223eda002c1ab000d0006002804b1d460002002c00d0aaa00040028295015a134c007856b002615c40d5807b039e174c20480090f8e022c7368ff30506022418f80590135002603d8005001e00042e980130ae215ac14a800d0aaa) (q (ReplayFast.packedGroup 1 0x13940024003801a003c14a898908d6001c001800900360044048858f0a05002614a846b00122622006c29513120034235400f835a0a5414b805f00c2) (ReplayFast.packedGroup 0 0x82950016001400180070462006a003c005086e0652001c003000b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21226 : (runProg 6 (evenMask 217) (s21226,get4 s21226 0) p21226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h46 h47 h52 h56 h60 h64 h77 h78 h91 h95 h96 h103 h112 h114 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u112 (R u96 Z3300 96) 112) 128)
  have u126 := (R u128 (R u112 (R u96 Z3306 96) 112) 128)
  have good : Claims4 f s21226 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4478,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1010 68),(R Z5362 u127 127),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1984,(R Z7053 u77 77),Z1984,Z1984⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u65 Z214 65),(R (R Z4766 u78 78) u126 126),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1213 96),(R (R Z5541 u103 103) u127 127),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2226,(R (R Z7303 u46 46) u77 77),Z2226,Z2226⟩,Z3582⟩,⟨⟨(R Z492 u78 78),(R Z4920 u127 127),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1448,(R (R Z5827 u114 114) u127 127),Z1448,Z1448⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7518 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3830⟩,⟨⟨Z719,(R Z5082 u114 114),Z719,Z719⟩,⟨Z1736,(R Z6760 u46 46),Z1736,Z1736⟩,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4090⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4551 u103 103) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1059 117),(R (R Z5420 u91 91) u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u57 Z2089 57),(R Z7091 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3341⟩,⟨⟨Z310,(R (R Z4803 u78 78) u91 91),Z310,Z310⟩,⟨(R u121 Z1271 121),(R (R Z5586 u126 126) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u60 Z2252 60),(R (R Z7360 u52 52) u77 77),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3637⟩,⟨⟨(R u4 Z548 4),(R Z4950 u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1505,Z6129,Z1505,Z1505⟩,⟨(R (R Z2715 u114 114) u120 120),(R Z7665 u52 52),(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,Z3874⟩,⟨⟨(R (R Z781 u32 32) u48 48),(R Z5156 u127 127),(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨Z1805,(R Z6802 u46 46),Z1805,Z1805⟩,(R u121 Z2933 121),Z4158⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4643 u126 126),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1114,(R (R Z5456 u91 91) u103 103),Z1114,Z1114⟩,⟨Z2138,(R Z7154 u46 46),Z2138,Z2138⟩,Z3417⟩,⟨⟨(R u4 Z352 4),(R Z4839 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1326,(R (R Z5696 u114 114) u126 126),Z1326,Z1326⟩,⟨(R Z2346 u77 77),(R Z7414 u95 95),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3713⟩,⟨⟨(R u68 Z587 68),(R Z4973 u114 114),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1565,Z6409,Z1565,Z1565⟩,⟨(R u117 Z2741 117),(R (R (R Z7791 u46 46) u47 47) u95 95),(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R Z3980 u78 78)⟩,⟨⟨Z864,(R (R Z5221 u91 91) u127 127),Z864,Z864⟩,⟨(R u68 Z1859 68),(R (R Z6878 u46 46) u47 47),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u60 (R u57 Z2950 57) 60),Z4266⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4740 u78 78) u103 103),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1158,(R (R (R Z5497 u91 91) u114 114) u126 126),Z1158,Z1158⟩,⟨Z2182,(R Z7234 u46 46),Z2182,Z2182⟩,Z3493⟩,⟨⟨(R u1 Z404 1),(R (R Z4882 u78 78) u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1347,(R Z5759 u126 126),Z1347,Z1347⟩,⟨(R u128 (R u112 Z2486 112) 128),(R (R Z7459 u52 52) u95 95),(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩,Z3775⟩,⟨⟨Z660,(R Z5019 u126 126),Z660,Z660⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z6592 u47 47) u95 95),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,(R u53 Z2761 53),(R (R Z4042 u78 78) u126 126)⟩,⟨⟨Z950,(R Z5290 u126 126),Z950,Z950⟩,⟨Z1937,(R Z6943 u47 47),Z1937,Z1937⟩,(R u57 Z3013 57),(R (R Z4367 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4506 u126 126),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1016 68),(R (R Z5372 u103 103) u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2030,(R (R Z7064 u46 46) u77 77),Z2030,Z2030⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z250,(R (R Z4783 u78 78) u127 127),Z250,Z250⟩,⟨(R Z1231 u120 120),(R Z5550 u127 127),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2233,(R (R Z7317 u47 47) u77 77),Z2233,Z2233⟩,Z3589⟩,⟨⟨Z515,Z4925,Z515,Z515⟩,⟨Z1464,(R (R Z5855 u114 114) u126 126),Z1464,Z1464⟩,⟨(R Z2582 u52 52),(R (R Z7536 u47 47) u95 95),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3837⟩,⟨⟨Z738,(R (R Z5096 u91 91) u114 114),Z738,Z738⟩,⟨(R Z1761 u114 114),(R Z6769 u77 77),(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u57 Z2914 57),(R Z4115 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4585 u127 127),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5425 u91 91) u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2100 57),Z7112,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3355⟩,⟨⟨(R Z330 u103 103),(R (R Z4808 u78 78) u91 91),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1288,(R (R Z5661 u103 103) u126 126),Z1288,Z1288⟩,⟨(R u112 Z2269 112),(R (R Z7374 u47 47) u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3644⟩,⟨⟨(R u4 Z557 4),(R (R Z4955 u91 91) u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1509,Z6213,Z1509,Z1509⟩,⟨(R u53 Z2722 53),(R (R Z7701 u46 46) u95 95),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3878⟩,⟨⟨(R u96 Z790 96),(R Z5166 u114 114),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1818,(R Z6835 u46 46),Z1818,Z1818⟩,(R u121 Z2937 121),(R Z4186 u127 127)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4673 u114 114),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1125,(R Z5464 u91 91),Z1125,Z1125⟩,⟨Z2152,(R (R Z7167 u46 46) u47 47),Z2152,Z2152⟩,Z3425⟩,⟨⟨(R u68 Z366 68),(R (R Z4848 u78 78) u127 127),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1331,(R (R Z5715 u103 103) u126 126),Z1331,Z1331⟩,⟨Z2379,Z7424,Z2379,Z2379⟩,Z3725⟩,⟨⟨Z603,Z4992,Z603,Z603⟩,⟨Z1569,(R Z6533 u95 95),Z1569,Z1569⟩,⟨(R u117 Z2747 117),(R Z7833 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R Z3988 u78 78)⟩,⟨⟨Z895,(R Z5233 u126 126),Z895,Z895⟩,⟨(R u68 Z1864 68),(R Z6901 u77 77),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z2955 57),(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4746 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1176 u95 95),(R (R (R Z5508 u91 91) u126 126) u127 127),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2186,(R (R Z7261 u46 46) u95 95),Z2186,Z2186⟩,Z3505⟩,⟨⟨(R u65 Z427 65),(R (R Z4897 u78 78) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1363,(R (R Z5777 u114 114) u126 126),Z1363,Z1363⟩,⟨(R u128 (R u112 Z2492 112) 128),(R Z7465 u47 47),(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,Z3784⟩,⟨⟨Z669,(R Z5028 u127 127),Z669,Z669⟩,⟨(R u65 Z1689 65),(R Z6722 u95 95),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u56 (R u53 Z2807 53) 56),(R (R Z4046 u78 78) u127 127)⟩,⟨⟨Z970,(R Z5313 u91 91),Z970,Z970⟩,⟨Z1954,(R Z6979 u47 47),Z1954,Z1954⟩,(R u60 Z3062 60),Z4382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4511 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1032 53),(R Z5389 u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u56 Z2042 56),Z7071,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R Z3237 u47 47)⟩,⟨⟨(R Z275 u78 78),(R Z4789 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u57 Z1248 57),(R Z5558 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2237,(R Z7333 u77 77),Z2237,Z2237⟩,Z3595⟩,⟨⟨Z526,Z4932,Z526,Z526⟩,⟨Z1472,Z5914,Z1472,Z1472⟩,⟨Z2639,(R Z7584 u46 46),Z2639,Z2639⟩,Z3858⟩,⟨⟨(R Z753 u77 77),(R Z5109 u114 114),(R Z753 u77 77),(R Z753 u77 77)⟩,⟨Z1771,Z6781,Z1771,Z1771⟩,(R u57 Z2921 57),(R Z4120 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4613 u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1087,(R Z5444 u91 91),Z1087,Z1087⟩,⟨(R u121 Z2117 121),Z7131,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3375⟩,⟨⟨(R u4 Z335 4),(R (R Z4815 u78 78) u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1302,(R Z5671 u127 127),Z1302,Z1302⟩,⟨Z2295,(R (R Z7388 u46 46) u77 77),Z2295,Z2295⟩,Z3671⟩,⟨⟨(R u4 Z564 4),(R (R Z4960 u91 91) u114 114),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1519,(R (R Z6284 u47 47) u77 77),Z1519,Z1519⟩,⟨(R u53 Z2728 53),(R (R Z7738 u47 47) u95 95),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3882⟩,⟨⟨(R u1 Z817 1),(R (R Z5182 u114 114) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1831 4),(R Z6845 u47 47),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u121 Z2942 121),Z4206⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4701 u126 126),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1129,(R Z5473 u91 91),Z1129,Z1129⟩,⟨Z2166,(R (R Z7179 u77 77) u95 95),Z2166,Z2166⟩,Z3467⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4858 u78 78) u103 103) u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1337,(R (R Z5724 u103 103) u127 127),Z1337,Z1337⟩,⟨(R u112 Z2431 112),(R Z7440 u46 46),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3733⟩,⟨⟨Z615,Z4997,Z615,Z615⟩,⟨Z1573,Z6549,Z1573,Z1573⟩,(R u117 Z2752 117),(R (R Z3992 u78 78) u91 91)⟩,⟨⟨(R Z914 u114 114),(R Z5259 u103 103),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u53 Z1887 53),(R Z6914 u47 47),(R u53 Z1887 53),(R u53 Z1887 53)⟩,Z2999,(R (R Z4326 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4753 u78 78) u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1182,Z5524,Z1182,Z1182⟩,⟨Z2191,(R Z7280 u47 47),Z2191,Z2191⟩,Z3548⟩,⟨⟨Z461,(R Z4906 u91 91),Z461,Z461⟩,⟨(R u60 Z1398 60),(R Z5794 u126 126),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨(R u128 (R u112 Z2497 112) 128),(R Z7476 u47 47),(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,Z3801⟩,⟨⟨Z706,(R (R Z5045 u114 114) u126 126),Z706,Z706⟩,⟨(R u65 Z1700 65),Z6735,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2817 53),Z4054⟩,⟨⟨(R u4 Z982 4),(R (R Z5326 u91 91) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1965,(R (R Z7006 u47 47) u95 95),Z1965,Z1965⟩,(R u60 (R Z3076 u52 52) 60),Z4392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4546 u103 103) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1043 53),(R (R Z5406 u114 114) u126 126),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u112 Z2071 112),(R Z7078 u46 46),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3323⟩,⟨⟨(R Z280 u78 78),(R (R Z4798 u78 78) u127 127),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u57 Z1254 57),(R (R Z5575 u114 114) u126 126),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2241,(R (R Z7350 u47 47) u77 77),Z2241,Z2241⟩,Z3620⟩,⟨⟨(R Z543 u91 91),Z4940,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R Z1497 u77 77) u95 95),Z6061,(R (R Z1497 u77 77) u95 95),(R (R Z1497 u77 77) u95 95)⟩,⟨Z2660,(R Z7641 u52 52),Z2660,Z2660⟩,Z3862⟩,⟨⟨(R (R Z757 u77 77) u95 95),(R Z5140 u103 103),(R (R Z757 u77 77) u95 95),(R (R Z757 u77 77) u95 95)⟩,⟨Z1788,(R Z6790 u47 47),Z1788,Z1788⟩,(R u57 Z2928 57),Z4134⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4619 u127 127),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1100,(R (R Z5452 u91 91) u126 126),Z1100,Z1100⟩,⟨(R u121 Z2125 121),(R Z7139 u95 95),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3385⟩,⟨⟨(R u4 Z345 4),(R (R Z4820 u78 78) u114 114),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1316,(R Z5679 u127 127),Z1316,Z1316⟩,⟨(R Z2320 u46 46),Z7399,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3689⟩,⟨⟨(R u68 Z580 68),Z4967,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1528 96),(R Z6337 u47 47),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u53 Z2735 53),(R (R Z7763 u46 46) u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3886⟩,⟨⟨(R u65 Z845 65),(R (R Z5211 u91 91) u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1851 68),(R Z6859 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2946,(R Z4247 u126 126)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4732 u126 126) u127 127),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1146,(R (R Z5480 u91 91) u127 127),Z1146,Z1146⟩,⟨Z2175,(R Z7193 u95 95),Z2175,Z2175⟩,Z3472⟩,⟨⟨Z387,(R (R Z4874 u78 78) u126 126),Z387,Z387⟩,⟨Z1342,(R (R (R Z5741 u103 103) u114 114) u126 126),Z1342,Z1342⟩,⟨(R u112 Z2481 112),(R Z7450 u47 47),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3739⟩,⟨⟨Z654,(R Z5004 u103 103),Z654,Z654⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z6561 u52 52),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,(R u56 (R u53 Z2757 53) 56),(R (R Z4006 u78 78) u103 103)⟩,⟨⟨Z935,(R Z5276 u127 127),Z935,Z935⟩,⟨(R u117 Z1914 117),(R (R Z6928 u46 46) u77 77),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u60 (R u57 Z3003 57) 60),(R (R Z4346 u91 91) u114 114)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4758 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u56 Z1195 56),(R Z5533 u103 103),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2222,(R Z7295 u77 77),Z2222,Z2222⟩,Z3568⟩,⟨⟨(R Z487 u78 78),Z4911,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 Z1431 96),(R Z5810 u127 127),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7481 u52 52),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3826⟩,⟨⟨Z711,(R (R Z5056 u126 126) u127 127),Z711,Z711⟩,⟨Z1726,(R Z6745 u47 47),Z1726,Z1726⟩,(R u53 Z2821 53),Z4076⟩,⟨⟨(R u68 Z1002 68),(R Z5339 u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1971,(R Z7028 u47 47),Z1971,Z1971⟩,(R u57 (R u53 Z3122 53) 57),(R Z4415 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4480,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1012 68),(R Z5364 u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1998 u47 47),(R Z7056 u77 77),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R Z3180 u64 64)⟩,⟨⟨Z228,(R (R Z4767 u78 78) u127 127),Z228,Z228⟩,⟨(R u96 Z1216 96),Z5542,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2228,(R (R Z7304 u47 47) u77 77),Z2228,Z2228⟩,Z3583⟩,⟨⟨Z493,Z4921,Z493,Z493⟩,⟨Z1450,(R Z5830 u126 126),Z1450,Z1450⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7520 u52 52),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3832⟩,⟨⟨Z722,(R Z5086 u126 126),Z722,Z722⟩,⟨Z1743,(R Z6764 u77 77),Z1743,Z1743⟩,(R (R u56 Z2883 56) u64 64),Z4092⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4566 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1062 117),(R Z5421 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 Z2095 57),Z7095,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3351⟩,⟨⟨Z321,(R (R Z4804 u78 78) u91 91),Z321,Z321⟩,⟨(R u121 Z1279 121),(R Z5654 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u60 Z2256 60),(R (R (R Z7366 u46 46) u77 77) u95 95),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3639⟩,⟨⟨(R u4 Z551 4),(R Z4951 u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1506,(R Z6156 u46 46),Z1506,Z1506⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7676 u52 52),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3875⟩,⟨⟨(R (R Z782 u32 32) u48 48),Z5157,(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨(R Z1813 u103 103),(R Z6809 u95 95),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u121 Z2934 121),(R Z4166 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4645 u127 127),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1119,(R (R (R Z5458 u91 91) u103 103) u114 114),Z1119,Z1119⟩,⟨Z2140,(R Z7159 u46 46),Z2140,Z2140⟩,Z3420⟩,⟨⟨(R u4 Z353 4),(R Z4840 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1328,(R (R Z5697 u114 114) u127 127),Z1328,Z1328⟩,⟨(R Z2347 u77 77),(R Z7419 u46 46),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3716⟩,⟨⟨(R u68 Z592 68),(R Z4977 u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1566,Z6453,Z1566,Z1566⟩,⟨(R u117 Z2743 117),(R (R (R Z7794 u47 47) u52 52) u95 95),(R u117 Z2743 117),(R u117 Z2743 117)⟩,(R Z3982 u78 78)⟩,⟨⟨Z882,(R Z5224 u103 103),Z882,Z882⟩,⟨(R u68 Z1860 68),Z6888,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2951 57),Z4274⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4741 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1161,(R (R (R Z5498 u91 91) u114 114) u127 127),Z1161,Z1161⟩,⟨Z2183,(R Z7244 u46 46),Z2183,Z2183⟩,Z3495⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4892 u78 78) u114 114) u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1349,(R Z5760 u127 127),Z1349,Z1349⟩,⟨(R u128 (R u112 Z2488 112) 128),Z7462,(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩,Z3776⟩,⟨⟨Z663,(R Z5020 u127 127),Z663,Z663⟩,⟨(R u96 (R Z1653 u95 95) 96),(R (R Z6694 u46 46) u52 52),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,(R u53 Z2762 53),(R (R Z4043 u78 78) u126 126)⟩,⟨⟨Z956,(R Z5291 u127 127),Z956,Z956⟩,⟨(R Z1945 u46 46),(R Z6967 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 Z3014 57),Z4374⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4507 u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,(R Z5380 u126 126),Z1023,Z1023⟩,⟨(R u56 Z2033 56),(R (R Z7065 u47 47) u77 77),(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R Z3233 u64 64)⟩,⟨⟨Z251,(R (R Z4784 u78 78) u91 91),Z251,Z251⟩,⟨Z1235,Z5551,Z1235,Z1235⟩,⟨Z2234,(R Z7320 u77 77),Z2234,Z2234⟩,Z3591⟩,⟨⟨Z517,(R Z4926 u103 103),Z517,Z517⟩,⟨Z1469,(R (R Z5856 u114 114) u127 127),Z1469,Z1469⟩,⟨Z2585,(R Z7574 u46 46),Z2585,Z2585⟩,Z3840⟩,⟨⟨Z740,(R (R Z5100 u91 91) u126 126),Z740,Z740⟩,⟨(R Z1762 u114 114),(R (R Z6775 u46 46) u77 77),(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R u57 Z2917 57),(R Z4116 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4586 u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5429 u91 91) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2102 57),Z7123,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3357⟩,⟨⟨(R Z332 u103 103),(R (R (R Z4811 u78 78) u91 91) u126 126),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1290,(R (R Z5662 u103 103) u127 127),Z1290,Z1290⟩,⟨(R u112 Z2279 112),(R (R Z7379 u46 46) u77 77),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3645⟩,⟨⟨(R u4 Z560 4),(R Z4956 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1510,(R Z6248 u77 77),Z1510,Z1510⟩,⟨(R u53 Z2724 53),(R (R Z7702 u47 47) u95 95),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3879⟩,⟨⟨(R u112 (R u96 Z794 96) 112),(R Z5170 u126 126),(R u112 (R u96 Z794 96) 112),(R u112 (R u96 Z794 96) 112)⟩,⟨(R u4 Z1822 4),Z6842,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u121 Z2938 121),Z4190⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4686 u114 114) u126 126),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1126,(R (R Z5467 u91 91) u114 114),Z1126,Z1126⟩,⟨(R Z2157 u46 46),(R (R Z7168 u46 46) u52 52),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3427⟩,⟨⟨(R u68 Z367 68),(R (R Z4849 u78 78) u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1334,(R (R Z5716 u103 103) u127 127),Z1334,Z1334⟩,⟨(R u112 Z2385 112),(R Z7430 u46 46),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3726⟩,⟨⟨Z609,Z4993,Z609,Z609⟩,⟨Z1570,Z6537,Z1570,Z1570⟩,⟨(R u117 Z2748 117),(R (R Z7837 u46 46) u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R (R Z3989 u78 78) u91 91)⟩,⟨⟨Z901,(R Z5234 u127 127),Z901,Z901⟩,⟨(R u53 Z1874 53),Z6902,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2956 57),(R Z4312 u127 127)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4749 u78 78) u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1177 u95 95),(R Z5521 u103 103),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2187,(R (R Z7262 u47 47) u95 95),Z2187,Z2187⟩,Z3531⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4903 u78 78) u126 126) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1364,(R (R Z5778 u114 114) u127 127),Z1364,Z1364⟩,⟨(R u128 (R u112 Z2494 112) 128),(R Z7470 u46 46),(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,Z3786⟩,⟨⟨(R Z675 u46 46),(R Z5030 u114 114),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u65 Z1692 65),(R Z6732 u77 77),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u56 (R u53 Z2808 53) 56),(R (R Z4047 u78 78) u127 127)⟩,⟨⟨(R u4 Z973 4),(R (R Z5316 u91 91) u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1959,(R Z6997 u46 46),Z1959,Z1959⟩,(R (R u60 (R Z3073 u52 52) 60) u64 64),Z4386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4518 u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1033 53),Z5392,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u56 Z2046 56),Z7072,(R u56 Z2046 56),(R u56 Z2046 56)⟩,Z3317⟩,⟨⟨(R Z276 u78 78),(R Z4791 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u57 Z1250 57),(R Z5560 u114 114),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2238,(R Z7337 u77 77),Z2238,Z2238⟩,Z3596⟩,⟨⟨Z532,(R Z4935 u126 126),Z532,Z532⟩,⟨Z1473,Z5985,Z1473,Z1473⟩,⟨Z2645,(R Z7586 u52 52),Z2645,Z2645⟩,Z3859⟩,⟨⟨(R (R Z754 u77 77) u95 95),(R Z5113 u126 126),(R (R Z754 u77 77) u95 95),(R (R Z754 u77 77) u95 95)⟩,⟨Z1773,Z6782,Z1773,Z1773⟩,(R u57 Z2922 57),Z4122⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4614 u126 126),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1088,(R Z5445 u91 91),Z1088,Z1088⟩,⟨(R u121 Z2119 121),(R Z7133 u46 46),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3380⟩,⟨⟨(R u4 Z339 4),(R Z4816 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1305,Z5672,Z1305,Z1305⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z7389 u47 47) u77 77),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3674⟩,⟨⟨(R u4 Z566 4),(R Z4961 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1520,Z6309,Z1520,Z1520⟩,⟨(R u53 Z2729 53),(R Z7745 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3883⟩,⟨⟨(R u1 Z819 1),(R (R Z5192 u126 126) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u4 Z1833 4),(R (R Z6852 u46 46) u95 95),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u121 Z2943 121),Z4214⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4729 u126 126) u127 127),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1134,(R (R Z5475 u91 91) u114 114),Z1134,Z1134⟩,⟨Z2167,(R (R Z7184 u46 46) u77 77),Z2167,Z2167⟩,Z3469⟩,⟨⟨(R u68 Z377 68),(R (R Z4862 u78 78) u114 114),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1338,(R Z5727 u103 103),Z1338,Z1338⟩,⟨(R u112 Z2434 112),(R Z7441 u47 47),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3735⟩,⟨⟨Z618,(R Z5000 u126 126),Z618,Z618⟩,⟨(R u96 Z1644 96),(R Z6553 u46 46),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u56 (R u53 Z2754 53) 56),(R Z3993 u78 78)⟩,⟨⟨Z917,(R (R Z5267 u103 103) u127 127),Z917,Z917⟩,⟨(R u53 Z1888 53),(R Z6917 u77 77),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u60 (R u57 Z3000 57) 60),(R (R Z4327 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4754 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u56 Z1186 56),(R Z5530 u126 126),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2198,(R Z7283 u46 46),Z2198,Z2198⟩,Z3550⟩,⟨⟨Z462,Z4907,Z462,Z462⟩,⟨(R u60 Z1403 60),(R Z5795 u127 127),(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨(R u128 (R u112 Z2499 112) 128),(R Z7477 u52 52),(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,Z3806⟩,⟨⟨Z707,(R (R Z5046 u114 114) u127 127),Z707,Z707⟩,⟨Z1706,Z6736,Z1706,Z1706⟩,(R u53 Z2818 53),Z4055⟩,⟨⟨(R u4 Z984 4),(R Z5329 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1966,(R Z7019 u47 47),Z1966,Z1966⟩,(R (R u60 (R Z3078 u52 52) 60) u64 64),(R Z4398 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4547 u103 103) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1053 117),(R (R Z5407 u114 114) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z7079 u47 47),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,Z3327⟩,⟨⟨Z301,(R (R Z4799 u78 78) u91 91),Z301,Z301⟩,⟨Z1256,(R (R Z5576 u114 114) u127 127),Z1256,Z1256⟩,⟨Z2242,(R Z7356 u77 77),Z2242,Z2242⟩,Z3632⟩,⟨⟨(R Z544 u91 91),(R Z4941 u103 103),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1498 u77 77),(R Z6088 u46 46),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2661,(R Z7648 u46 46),Z2661,Z2661⟩,Z3866⟩,⟨⟨Z758,(R (R Z5142 u103 103) u114 114),Z758,Z758⟩,⟨Z1789,(R Z6791 u52 52),Z1789,Z1789⟩,(R u57 Z2929 57),(R Z4146 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4626 u114 114),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1101,(R (R Z5453 u91 91) u127 127),Z1101,Z1101⟩,⟨(R u121 Z2126 121),(R (R Z7141 u46 46) u95 95),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3386⟩,⟨⟨(R u4 Z346 4),(R (R Z4824 u78 78) u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1317,Z5682,Z1317,Z1317⟩,⟨Z2342,(R Z7407 u46 46),Z2342,Z2342⟩,Z3691⟩,⟨⟨(R u68 Z581 68),(R Z4968 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1537 96),(R Z6340 u47 47),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u53 Z2736 53),(R (R Z7779 u47 47) u95 95),(R u53 Z2736 53),(R u53 Z2736 53)⟩,(R Z3974 u78 78)⟩,⟨⟨(R u65 Z849 65),(R Z5212 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1853 68),(R Z6870 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u60 (R u57 Z2947 57) 60),(R Z4250 u127 127)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4736 u78 78) u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1151,(R (R Z5482 u91 91) u114 114),Z1151,Z1151⟩,⟨Z2177,(R Z7198 u46 46),Z2177,Z2177⟩,Z3488⟩,⟨⟨(R u1 Z389 1),(R (R Z4875 u78 78) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1343,(R (R (R Z5742 u103 103) u114 114) u127 127),Z1343,Z1343⟩,⟨(R u128 (R u112 Z2483 112) 128),(R Z7451 u52 52),(R u128 (R u112 Z2483 112) 128),(R u128 (R u112 Z2483 112) 128)⟩,Z3741⟩,⟨⟨Z655,(R (R Z5010 u103 103) u126 126),Z655,Z655⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z6577 u95 95),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,(R u53 Z2758 53),(R Z4010 u78 78)⟩,⟨⟨Z938,Z5277,Z938,Z938⟩,⟨(R u117 Z1917 117),(R (R Z6929 u47 47) u77 77),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z3010 57),(R (R Z4362 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4759 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u56 Z1198 56),(R Z5534 u103 103),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2223,(R Z7297 u77 77),Z2223,Z2223⟩,Z3572⟩,⟨⟨(R Z488 u78 78),Z4913,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u96 Z1432 96),(R (R Z5816 u126 126) u127 127),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7483 u46 46) u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3827⟩,⟨⟨Z713,Z5074,Z713,Z713⟩,⟨Z1729,(R Z6746 u52 52),Z1729,Z1729⟩,(R u53 Z2822 53),(R Z4080 u103 103)⟩,⟨⟨(R u68 Z1004 68),Z5353,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1972,(R (R Z7031 u46 46) u47 47),Z1972,Z1972⟩,(R u57 (R u53 Z3123 53) 57),(R Z4418 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4482,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1013 68),(R Z5365 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2000,(R Z7058 u77 77),Z2000,Z2000⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z243,(R (R Z4769 u78 78) u91 91),Z243,Z243⟩,⟨(R u96 Z1219 96),(R Z5545 u114 114),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2230,(R (R Z7305 u52 52) u77 77),Z2230,Z2230⟩,Z3585⟩,⟨⟨Z512,(R Z4922 u91 91),Z512,Z512⟩,⟨Z1452,(R Z5831 u127 127),Z1452,Z1452⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7527 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3833⟩,⟨⟨(R Z731 u47 47),(R Z5087 u127 127),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1749,(R Z6767 u77 77),Z1749,Z1749⟩,(R (R u56 (R Z2884 u52 52) 56) u64 64),(R Z4113 u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4581 u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1064 117),(R Z5422 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 Z2097 57),(R Z7098 u95 95),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3352⟩,⟨⟨Z328,(R (R Z4805 u78 78) u91 91),Z328,Z328⟩,⟨(R u121 Z1280 121),(R Z5655 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u60 Z2258 60),(R (R (R Z7367 u47 47) u77 77) u95 95),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3641⟩,⟨⟨(R u4 Z554 4),(R Z4952 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1507,(R Z6157 u47 47),Z1507,Z1507⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R Z7682 u46 46) u47 47),(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩,Z3876⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R Z5163 u126 126),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R Z1814 u103 103),(R Z6814 u46 46),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u121 Z2935 121),(R Z4168 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4646 u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1123,(R (R (R Z5462 u91 91) u103 103) u126 126),Z1123,Z1123⟩,⟨Z2145,(R Z7163 u46 46),Z2145,Z2145⟩,Z3422⟩,⟨⟨(R u68 Z361 68),(R Z4841 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1329,(R Z5701 u127 127),Z1329,Z1329⟩,⟨(R u112 Z2375 112),(R Z7421 u52 52),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3718⟩,⟨⟨Z595,(R Z4978 u127 127),Z595,Z595⟩,⟨Z1567,(R Z6480 u46 46),Z1567,Z1567⟩,⟨(R u117 Z2744 117),(R Z7823 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R Z3984 u78 78)⟩,⟨⟨Z885,Z5226,Z885,Z885⟩,⟨(R u68 Z1862 68),(R Z6892 u95 95),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u57 Z2952 57),Z4282⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4742 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1167,(R (R Z5501 u91 91) u126 126),Z1167,Z1167⟩,⟨Z2184,(R Z7253 u46 46),Z2184,Z2184⟩,Z3498⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4893 u78 78) u114 114) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1355,(R Z5766 u126 126),Z1355,Z1355⟩,⟨(R u128 (R u112 Z2490 112) 128),Z7463,(R u128 (R u112 Z2490 112) 128),(R u128 (R u112 Z2490 112) 128)⟩,Z3778⟩,⟨⟨Z664,(R Z5023 u114 114),Z664,Z664⟩,⟨(R u1 Z1663 1),(R (R Z6702 u47 47) u52 52),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2763 53),(R (R Z4044 u78 78) u126 126)⟩,⟨⟨(R Z964 u91 91),(R (R Z5302 u114 114) u127 127),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1948 u46 46),(R Z6968 u47 47),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u57 Z3015 57),(R Z4378 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4508 u126 126),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1027 53),(R Z5381 u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u56 Z2036 56),(R (R Z7066 u52 52) u77 77),(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z264,(R Z4785 u78 78),Z264,Z264⟩,⟨(R u57 Z1239 57),(R Z5553 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2235,(R (R Z7323 u77 77) u95 95),Z2235,Z2235⟩,Z3593⟩,⟨⟨Z518,Z4927,Z518,Z518⟩,⟨Z1470,(R (R (R Z5862 u114 114) u126 126) u127 127),Z1470,Z1470⟩,⟨(R Z2634 u52 52),(R Z7575 u47 47),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3841⟩,⟨⟨Z749,(R (R Z5101 u91 91) u127 127),Z749,Z749⟩,⟨(R Z1763 u114 114),(R (R Z6776 u47 47) u77 77),(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u57 Z2918 57),(R Z4117 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4587 u127 127),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1076,(R (R Z5430 u91 91) u127 127),Z1076,Z1076⟩,⟨(R u121 Z2112 121),(R Z7124 u46 46),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3359⟩,⟨⟨(R Z333 u103 103),(R (R (R Z4812 u78 78) u91 91) u127 127),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1299,(R Z5666 u114 114),Z1299,Z1299⟩,⟨(R u112 Z2281 112),(R (R Z7384 u46 46) u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3647⟩,⟨⟨(R u4 Z561 4),(R Z4957 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1517,(R Z6253 u77 77),Z1517,Z1517⟩,⟨(R u53 Z2725 53),(R (R Z7727 u46 46) u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3880⟩,⟨⟨(R u112 (R u96 Z804 96) 112),(R Z5171 u127 127),(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨(R u4 Z1825 4),Z6843,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u121 Z2940 121),(R Z4194 u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4690 u114 114) u127 127),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1127,(R (R Z5471 u91 91) u126 126),Z1127,Z1127⟩,⟨(R Z2159 u46 46),(R Z7173 u77 77),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3428⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4853 u78 78) u103 103) u114 114),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1335,(R Z5717 u103 103),Z1335,Z1335⟩,⟨(R (R Z2399 u78 78) u126 126),(R Z7432 u52 52),(R (R Z2399 u78 78) u126 126),(R (R Z2399 u78 78) u126 126)⟩,Z3727⟩,⟨⟨Z612,Z4994,Z612,Z612⟩,⟨Z1571,Z6541,Z1571,Z1571⟩,⟨(R u117 Z2750 117),(R (R Z7843 u46 46) u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩,(R (R Z3990 u78 78) u91 91)⟩,⟨⟨Z911,Z5248,Z911,Z911⟩,⟨(R u53 Z1879 53),(R Z6908 u95 95),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2982 121),(R Z4314 u91 91)⟩⟩,⟨⟨⟨Z175,(R (R Z4750 u78 78) u127 127),Z175,Z175⟩,⟨(R Z1179 u95 95),Z5522,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2188,(R Z7275 u47 47),Z2188,Z2188⟩,Z3534⟩,⟨⟨Z440,Z4904,Z440,Z440⟩,⟨Z1367,(R Z5782 u127 127),Z1367,Z1367⟩,⟨(R u112 Z2495 112),Z7474,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3787⟩,⟨⟨(R Z677 u46 46),(R Z5034 u126 126),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u65 Z1694 65),Z6733,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u56 (R u53 Z2809 53) 56),(R (R Z4048 u78 78) u127 127)⟩,⟨⟨(R u4 Z976 4),(R (R Z5321 u91 91) u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1962,(R Z6998 u47 47),Z1962,Z1962⟩,(R (R u60 (R Z3074 u52 52) 60) u64 64),Z4388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4520 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1038 53),(R Z5395 u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2052 u48 48),Z7076,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3319⟩,⟨⟨Z277,(R (R Z4793 u78 78) u114 114),Z277,Z277⟩,⟨(R u57 Z1251 57),(R Z5564 u126 126),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2239,(R (R Z7339 u46 46) u77 77),Z2239,Z2239⟩,Z3602⟩,⟨⟨(R Z540 u91 91),(R Z4936 u127 127),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1495 u95 95),Z5989,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2648,(R (R Z7601 u46 46) u95 95),Z2648,Z2648⟩,Z3860⟩,⟨⟨(R (R Z755 u77 77) u95 95),(R Z5136 u126 126),(R (R Z755 u77 77) u95 95),(R (R Z755 u77 77) u95 95)⟩,⟨Z1782,Z6783,Z1782,Z1782⟩,(R u57 Z2926 57),Z4126⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4615 u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1090,(R Z5446 u91 91),Z1090,Z1090⟩,⟨(R u121 Z2121 121),(R Z7134 u47 47),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3382⟩,⟨⟨(R u4 Z340 4),(R Z4817 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1310,(R Z5674 u114 114),Z1310,Z1310⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R (R Z7392 u46 46) u47 47) u77 77),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3675⟩,⟨⟨(R u68 Z574 68),(R (R Z4964 u91 91) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1526 u32 32),(R Z6313 u95 95),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u53 Z2731 53),(R Z7756 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3884⟩,⟨⟨(R u1 Z823 1),(R Z5193 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1836 4),(R (R Z6853 u47 47) u95 95),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u121 Z2944 121),(R Z4230 u114 114)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4730 u126 126) u127 127),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1135,(R Z5476 u91 91),Z1135,Z1135⟩,⟨Z2171,(R (R Z7185 u47 47) u77 77),Z2171,Z2171⟩,Z3470⟩,⟨⟨(R u68 Z378 68),(R (R Z4866 u78 78) u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1339,(R (R Z5730 u103 103) u126 126),Z1339,Z1339⟩,⟨Z2440,Z7447,Z2440,Z2440⟩,Z3737⟩,⟨⟨Z619,(R Z5001 u127 127),Z619,Z619⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z6556 u46 46),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,(R u56 (R u53 Z2755 53) 56),(R Z3996 u78 78)⟩,⟨⟨Z924,(R Z5271 u114 114),Z924,Z924⟩,⟨(R u53 Z1891 53),(R Z6919 u77 77),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u60 (R u57 Z3001 57) 60),(R Z4330 u91 91)⟩⟩,⟨⟨⟨(R u1 Z192 1),(R Z4756 u78 78),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u56 Z1189 56),(R Z5531 u127 127),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R Z2212 u47 47),(R Z7284 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3553⟩,⟨⟨Z476,Z4909,Z476,Z476⟩,⟨(R u60 Z1404 60),(R (R Z5805 u114 114) u126 126),(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨(R u128 (R u112 Z2500 112) 128),(R Z7479 u46 46),(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,Z3809⟩,⟨⟨Z708,(R Z5049 u126 126),Z708,Z708⟩,⟨Z1712,Z6738,Z1712,Z1712⟩,(R u53 Z2819 53),Z4056⟩,⟨⟨(R u4 Z987 4),Z5332,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1968,(R Z7023 u46 46),Z1968,Z1968⟩,(R u57 (R u53 Z3110 53) 57),(R Z4413 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4549 u103 103) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1056 117),(R (R Z5417 u126 126) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2083,(R Z7080 u52 52),Z2083,Z2083⟩,Z3331⟩,⟨⟨Z302,(R (R Z4801 u78 78) u91 91),Z302,Z302⟩,⟨(R u121 Z1268 121),(R Z5579 u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u60 Z2245 60),(R (R Z7358 u46 46) u77 77),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3633⟩,⟨⟨(R Z545 u91 91),Z4943,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R Z1499 u77 77) u95 95),(R Z6089 u47 47),(R (R Z1499 u77 77) u95 95),(R (R Z1499 u77 77) u95 95)⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R Z7656 u46 46) u95 95),(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩,Z3868⟩,⟨⟨(R Z779 u32 32),(R (R Z5146 u103 103) u126 126),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1793,Z6795,Z1793,Z1793⟩,(R u121 Z2930 121),Z4150⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4641 u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1110,(R (R Z5454 u91 91) u103 103),Z1110,Z1110⟩,⟨(R u121 Z2128 121),(R (R Z7142 u47 47) u95 95),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3390⟩,⟨⟨(R u4 Z347 4),(R (R Z4825 u78 78) u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1320,(R Z5685 u126 126),Z1320,Z1320⟩,⟨(R Z2344 u77 77),(R Z7408 u47 47),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3707⟩,⟨⟨(R u68 Z583 68),Z4970,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1551 u78 78) u126 126),(R Z6344 u52 52),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R u117 Z2737 117),(R (R Z7784 u47 47) u95 95),(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R Z3976 u78 78)⟩,⟨⟨(R u65 Z851 65),(R (R Z5216 u91 91) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1854 68),(R Z6874 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u60 (R u57 Z2948 57) 60),(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4737 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1153,(R (R Z5486 u91 91) u126 126),Z1153,Z1153⟩,⟨Z2178,(R Z7199 u47 47),Z2178,Z2178⟩,Z3489⟩,⟨⟨(R u1 Z392 1),(R (R Z4877 u78 78) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1344,(R (R Z5746 u103 103) u127 127),Z1344,Z1344⟩,⟨(R u112 Z2484 112),(R (R Z7457 u46 46) u95 95),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3756⟩,⟨⟨Z657,(R (R Z5011 u103 103) u127 127),Z657,Z657⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z6588 u46 46) u95 95),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,(R u53 Z2759 53),(R Z4018 u78 78)⟩,⟨⟨Z940,(R Z5283 u126 126),Z940,Z940⟩,⟨Z1924,(R Z6937 u95 95),Z1924,Z1924⟩,(R u57 Z3011 57),(R (R Z4364 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4760 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1203 u32 32),(R (R Z5536 u103 103) u114 114),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2224,(R (R Z7298 u77 77) u95 95),Z2224,Z2224⟩,Z3575⟩,⟨⟨Z490,(R Z4915 u114 114),Z490,Z490⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5823 u114 114),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7484 u46 46) u52 52),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3828⟩,⟨⟨Z716,(R Z5077 u103 103),Z716,Z716⟩,⟨Z1734,Z6751,Z1734,Z1734⟩,(R u117 Z2845 117),Z4084⟩,⟨⟨(R u68 Z1006 68),Z5355,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1976,Z7042,Z1976,Z1976⟩,(R u121 (R u117 Z3148 117) 121),(R Z4419 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4490 u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1015 68),(R (R Z5371 u103 103) u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2001 u47 47),(R Z7062 u77 77),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z248,(R (R Z4782 u78 78) u126 126),Z248,Z248⟩,⟨(R u96 Z1222 96),(R Z5549 u126 126),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2232,(R (R Z7316 u46 46) u77 77),Z2232,Z2232⟩,Z3586⟩,⟨⟨Z514,Z4923,Z514,Z514⟩,⟨Z1461,(R (R Z5837 u126 126) u127 127),Z1461,Z1461⟩,⟨(R Z2581 u52 52),(R (R Z7535 u46 46) u95 95),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3835⟩,⟨⟨Z736,(R (R Z5091 u91 91) u103 103),Z736,Z736⟩,⟨Z1760,(R Z6768 u77 77),Z1760,Z1760⟩,(R (R u56 (R Z2885 u52 52) 56) u64 64),(R Z4114 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4583 u126 126),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5423 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u57 Z2099 57),Z7108,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3353⟩,⟨⟨(R Z329 u103 103),(R (R (R Z4807 u78 78) u91 91) u114 114),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R Z1282 u91 91),(R Z5658 u103 103),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2264 u48 48),(R (R Z7373 u46 46) u77 77),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3642⟩,⟨⟨(R u4 Z555 4),(R Z4954 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1508,Z6193,Z1508,Z1508⟩,⟨(R u53 Z2721 53),(R Z7693 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3877⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R Z5164 u127 127),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨Z1815,(R Z6825 u46 46),Z1815,Z1815⟩,(R u121 Z2936 121),(R Z4182 u126 126)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4647 u127 127),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1124,(R (R (R Z5463 u91 91) u103 103) u127 127),Z1124,Z1124⟩,⟨Z2151,(R Z7164 u47 47),Z2151,Z2151⟩,Z3424⟩,⟨⟨(R u68 Z365 68),(R (R Z4847 u78 78) u126 126),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1330,(R (R Z5707 u126 126) u127 127),Z1330,Z1330⟩,⟨(R u112 Z2376 112),Z7423,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3719⟩,⟨⟨Z602,(R Z4991 u103 103),Z602,Z602⟩,⟨Z1568,Z6493,Z1568,Z1568⟩,⟨(R u117 Z2745 117),(R (R Z7827 u46 46) u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R Z3986 u78 78)⟩,⟨⟨Z888,(R Z5229 u114 114),Z888,Z888⟩,⟨(R u68 Z1863 68),(R Z6897 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u57 Z2953 57),(R Z4306 u126 126)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4743 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1174,(R (R Z5502 u91 91) u127 127),Z1174,Z1174⟩,⟨Z2185,(R Z7254 u47 47),Z2185,Z2185⟩,Z3501⟩,⟨⟨(R u65 Z422 65),(R (R Z4896 u78 78) u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,(R Z5767 u127 127),Z1358,Z1358⟩,⟨(R u112 Z2491 112),(R Z7464 u46 46),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3780⟩,⟨⟨Z666,(R Z5027 u126 126),Z666,Z666⟩,⟨(R u1 Z1668 1),Z6718,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u117 Z2789 117),(R (R Z4045 u78 78) u127 127)⟩,⟨⟨(R Z967 u91 91),(R (R Z5312 u126 126) u127 127),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1949 u46 46),(R Z6978 u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u121 Z3039 121),(R Z4380 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4510 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1030 53),(R Z5388 u126 126),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u56 Z2040 56),Z7070,(R u56 Z2040 56),(R u56 Z2040 56)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z270,(R (R Z4788 u78 78) u103 103),Z270,Z270⟩,⟨(R u57 Z1242 57),(R Z5557 u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2236,(R (R Z7328 u46 46) u77 77),Z2236,Z2236⟩,Z3594⟩,⟨⟨Z523,Z4929,Z523,Z523⟩,⟨Z1471,(R (R Z5868 u126 126) u127 127),Z1471,Z1471⟩,⟨(R Z2635 u52 52),(R Z7576 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3854⟩,⟨⟨(R (R Z752 u77 77) u95 95),Z5107,(R (R Z752 u77 77) u95 95),(R (R Z752 u77 77) u95 95)⟩,⟨Z1765,(R (R Z6777 u52 52) u77 77),Z1765,Z1765⟩,(R u57 Z2920 57),(R Z4118 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4598 u114 114),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1077,(R (R Z5443 u91 91) u103 103),Z1077,Z1077⟩,⟨(R u121 Z2115 121),(R Z7126 u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3373⟩,⟨⟨Z334,(R Z4814 u78 78),Z334,Z334⟩,⟨Z1300,(R Z5670 u126 126),Z1300,Z1300⟩,⟨(R Z2292 u124 124),(R (R Z7385 u47 47) u77 77),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3651⟩,⟨⟨(R u4 Z563 4),(R Z4958 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1518,(R (R Z6280 u46 46) u77 77),Z1518,Z1518⟩,⟨(R u53 Z2726 53),(R (R Z7737 u46 46) u95 95),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3881⟩,⟨⟨(R u1 Z814 1),(R (R Z5181 u114 114) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1827 4),(R Z6844 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u121 Z2941 121),Z4198⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4692 u114 114) u127 127),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1128,(R (R Z5472 u91 91) u127 127),Z1128,Z1128⟩,⟨(R Z2161 u46 46),(R Z7175 u77 77),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3456⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4857 u78 78) u103 103) u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1336,(R (R Z5723 u103 103) u126 126),Z1336,Z1336⟩,⟨(R u112 Z2428 112),Z7439,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3729⟩,⟨⟨Z614,(R Z4996 u114 114),Z614,Z614⟩,⟨Z1572,Z6545,Z1572,Z1572⟩,(R u117 Z2751 117),(R (R Z3991 u78 78) u91 91)⟩,⟨⟨(R Z913 u114 114),(R Z5256 u126 126),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u53 Z1885 53),(R Z6913 u46 46),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R (R (R Z2998 u114 114) u124 124) u126 126),(R Z4322 u91 91)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4752 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1180 u95 95),Z5523,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2189,(R Z7279 u46 46),Z2189,Z2189⟩,Z3540⟩,⟨⟨Z459,Z4905,Z459,Z459⟩,⟨Z1394,(R (R Z5788 u126 126) u127 127),Z1394,Z1394⟩,⟨(R u128 (R u112 Z2496 112) 128),(R Z7475 u46 46),(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,Z3789⟩,⟨⟨Z705,(R Z5035 u127 127),Z705,Z705⟩,⟨(R u65 Z1698 65),Z6734,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u56 (R u53 Z2810 53) 56),Z4053⟩,⟨⟨(R u4 Z978 4),(R (R Z5325 u91 91) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1963,(R (R Z7005 u46 46) u95 95),Z1963,Z1963⟩,(R (R u60 Z3075 60) u64 64),Z4390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4530 u103 103) u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1041 53),(R Z5396 u127 127),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u112 Z2067 112),Z7077,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3321⟩,⟨⟨(R Z279 u78 78),(R (R Z4797 u78 78) u126 126),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u57 Z1253 57),(R Z5565 u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2240,(R (R Z7349 u46 46) u77 77),Z2240,Z2240⟩,Z3613⟩,⟨⟨Z541,(R Z4937 u91 91),Z541,Z541⟩,⟨(R (R Z1496 u77 77) u95 95),(R Z6016 u46 46),(R (R Z1496 u77 77) u95 95),(R (R Z1496 u77 77) u95 95)⟩,⟨Z2649,(R (R Z7602 u47 47) u95 95),Z2649,Z2649⟩,Z3861⟩,⟨⟨(R Z756 u95 95),(R Z5139 u103 103),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨Z1787,(R Z6789 u46 46),Z1787,Z1787⟩,(R u57 Z2927 57),(R Z4130 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4617 u127 127),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1098,(R (R Z5448 u91 91) u114 114),Z1098,Z1098⟩,⟨(R u121 Z2123 121),(R Z7135 u52 52),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3384⟩,⟨⟨(R u4 Z341 4),(R Z4818 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1311,(R Z5678 u126 126),Z1311,Z1311⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R (R Z7393 u46 46) u52 52) u77 77),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3684⟩,⟨⟨(R u68 Z577 68),(R (R Z4965 u91 91) u127 127),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1527 96),(R Z6336 u46 46),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u53 Z2732 53),(R Z7760 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3885⟩,⟨⟨(R u65 Z840 65),(R Z5208 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1848 68),(R (R Z6854 u52 52) u95 95),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u121 Z2945 121),(R Z4246 u126 126)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4731 u126 126) u127 127),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1137,(R (R Z5479 u91 91) u126 126),Z1137,Z1137⟩,⟨Z2174,Z7189,Z2174,Z2174⟩,Z3471⟩,⟨⟨(R u68 Z379 68),(R (R Z4867 u78 78) u127 127),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1340,(R (R Z5731 u103 103) u127 127),Z1340,Z1340⟩,⟨(R (R Z2453 u103 103) u127 127),(R Z7449 u46 46),(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,Z3738⟩,⟨⟨Z653,(R Z5002 u103 103),Z653,Z653⟩,⟨(R u96 Z1646 96),(R Z6557 u47 47),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u56 (R u53 Z2756 53) 56),(R Z4002 u78 78)⟩,⟨⟨Z932,(R Z5275 u126 126),Z932,Z932⟩,⟨(R u117 Z1905 117),(R (R Z6923 u77 77) u95 95),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u60 (R u57 Z3002 57) 60),(R Z4338 u91 91)⟩⟩,⟨⟨⟨(R u1 Z193 1),(R (R Z4757 u78 78) u103 103),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u56 Z1192 56),(R Z5532 u103 103),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z2219,(R (R Z7287 u46 46) u47 47),Z2219,Z2219⟩,Z3566⟩,⟨⟨Z482,(R Z4910 u103 103),Z482,Z482⟩,⟨(R Z1415 u32 32),(R (R Z5806 u114 114) u127 127),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u112 Z2502 112),(R Z7480 u47 47),(R u112 Z2502 112),(R u112 Z2502 112)⟩,Z3823⟩,⟨⟨Z710,(R Z5050 u127 127),Z710,Z710⟩,⟨Z1720,(R Z6744 u46 46),Z1720,Z1720⟩,(R u53 Z2820 53),(R Z4061 u91 91)⟩,⟨⟨(R u68 Z999 68),(R Z5338 u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1970,(R Z7024 u47 47),Z1970,Z1970⟩,(R u57 (R u53 Z3116 53) 57),(R Z4414 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4550 u103 103) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1058 117),(R Z5419 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u57 Z2086 57),Z7087,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3337⟩,⟨⟨Z303,(R (R (R Z4802 u78 78) u91 91) u103 103),Z303,Z303⟩,⟨(R u121 Z1270 121),(R Z5580 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u60 Z2250 60),(R (R Z7359 u47 47) u77 77),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3635⟩,⟨⟨Z546,Z4944,Z546,Z546⟩,⟨Z1500,Z6124,Z1500,Z1500⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R Z7657 u47 47) u95 95),(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩,Z3873⟩,⟨⟨(R Z780 u48 48),(R Z5155 u126 126),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1799,Z6796,Z1799,Z1799⟩,(R u121 Z2932 121),Z4154⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4642 u126 126),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1113,(R (R Z5455 u91 91) u103 103),Z1113,Z1113⟩,⟨Z2136,(R (R Z7143 u52 52) u95 95),Z2136,Z2136⟩,Z3413⟩,⟨⟨(R u4 Z351 4),(R (R Z4838 u78 78) u103 103),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1322,(R Z5686 u127 127),Z1322,Z1322⟩,⟨(R Z2345 u77 77),Z7411,(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3710⟩,⟨⟨(R u68 Z586 68),Z4971,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1564,Z6361,Z1564,Z1564⟩,⟨(R u117 Z2740 117),(R (R Z7788 u47 47) u95 95),(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R Z3978 u78 78)⟩,⟨⟨Z859,(R (R Z5220 u91 91) u126 126),Z859,Z859⟩,⟨(R u68 Z1857 68),(R Z6875 u47 47),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u60 (R u57 Z2949 57) 60),Z4258⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4739 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1155,(R (R Z5487 u91 91) u127 127),Z1155,Z1155⟩,⟨Z2180,(R Z7223 u46 46),Z2180,Z2180⟩,Z3491⟩,⟨⟨(R u1 Z398 1),(R (R Z4881 u78 78) u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1346,(R (R (R Z5752 u103 103) u126 126) u127 127),Z1346,Z1346⟩,⟨(R u112 Z2485 112),(R (R Z7458 u47 47) u95 95),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3763⟩,⟨⟨Z658,Z5012,Z658,Z658⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z6589 u47 47) u95 95),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,(R u53 Z2760 53),(R (R Z4041 u78 78) u126 126)⟩,⟨⟨Z941,(R Z5284 u127 127),Z941,Z941⟩,⟨Z1925,(R Z6942 u46 46),Z1925,Z1925⟩,(R u57 Z3012 57),(R (R Z4366 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4762 u78 78) u114 114),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1210 96),(R (R Z5540 u103 103) u126 126),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2225,(R Z7301 u77 77),Z2225,Z2225⟩,Z3581⟩,⟨⟨(R Z491 u78 78),(R Z4919 u126 126),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1447,(R (R Z5826 u114 114) u126 126),Z1447,Z1447⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7510 u52 52),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3829⟩,⟨⟨Z717,Z5080,Z717,Z717⟩,⟨Z1735,(R Z6755 u95 95),Z1735,Z1735⟩,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4088⟩,⟨⟨(R u68 Z1008 68),(R Z5361 u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1978,Z7048,Z1978,Z1978⟩,(R u121 (R u117 Z3149 117) 121),(R Z4470 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21226 ok21226)
