import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s27480 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3506559) (lf 90119) (lf 90119)) (node (lf 15637815465) (lf 1135033558256894030) (lf 15637815465) (lf 15637815465)) (node (lf 53331750412361) (lf 5534689832924518449166) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488510992464) (lf 972867685640241188) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1812062219) (lf 15033171975) (lf 1812062219) (lf 1812062219)) (node (lf 101716973740181) (lf 1022395190134030348) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076770979996205891734) (lf 108861181181966) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1040507) (lf 12617220156) (lf 1040507) (lf 1040507))) (node (node (lf 10182981059645284720644) (lf 819754093865517108) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9224218816401005428890) (lf 1022420479841370138) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1585320401323098192) (lf 7231844335302459260950) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3375405)) (node (node (lf 2214813719) (lf 1135009369000886330) (lf 2214813719) (lf 2214813719)) (node (lf 4899528773) (lf 15235530942) (lf 4899528773) (lf 4899528773)) (node (lf 1080992019110461608) (lf 972862188082102298) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3211609))) (node (node (node (lf 1335435) (lf 12080021511) (lf 1335435) (lf 1335435)) (node (lf 11068532859376584917004) (lf 15033172052) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 132506252353681) (lf 6789095451536813932558) (lf 132506252353681) (lf 132506252353681)) (node (lf 958563) (lf 855785096081768496) (lf 958563) (lf 958563))) (node (node (lf 1171471) (lf 16107233392) (lf 1171471) (lf 1171471)) (node (lf 31339772698647) (lf 15234859020) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159866687640) (lf 675621314140225556) (lf 123159866687640) (lf 123159866687640)) (node (lf 139105000128700) (lf 13154091076) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 1677910037) (lf 1026919677798547508) (lf 1677910037) (lf 1677910037)) (node (lf 16980091061) (lf 1044959918857977888) (lf 16980091061) (lf 16980091061)) (node (lf 1892579) (lf 101165136543766) (lf 1892579) (lf 1892579)) (lf 3473719)) (node (node (lf 11476967587) (lf 9371972912422530613306) (lf 11476967587) (lf 11476967587)) (node (lf 15638012101) (lf 118753900331096) (lf 15638012101) (lf 15638012101)) (node (lf 1941731) (lf 96767761055776) (lf 1941731) (lf 1941731)) (lf 3440993))) (node (node (node (lf 188423) (lf 13691297868) (lf 188423) (lf 188423)) (node (lf 11879645328) (lf 126458199326806) (lf 11879645328) (lf 11879645328)) (node (lf 14698569923) (lf 999887087736193038) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 855787295641927736) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 12482723886) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651925158) (lf 15234875406) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126021967331868826) (lf 7674638249566820237332) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3416479) (lf 14899937368) (lf 3416479) (lf 3416479))) (node (node (lf 14563877013) (lf 9372026952319524274228) (lf 14563877013) (lf 14563877013)) (node (lf 13356277955) (lf 124805710577702) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229092) (lf 972859989058846742) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3547567)) (node (node (lf 1026919682161262724) (lf 8265123241897275113548) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 981896882577490058) (lf 7674512144379207122956) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8389533805) (lf 882793494069411872) (lf 8389533805) (lf 8389533805)) (lf 3309929))) (node (node (node (lf 1384583) (lf 688133) (lf 1384583) (lf 1384583)) (node (lf 12550856883) (lf 126458870415456) (lf 12550856883) (lf 12550856883)) (node (lf 119311441748119) (lf 828740402936217614) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443547829) (lf 972878680756518968) (lf 16443547829) (lf 16443547829))) (node (node (lf 1812111379) (lf 1008926169741606958) (lf 1812111379) (lf 1812111379)) (node (lf 101716906541208) (lf 1022401787874983958) (lf 101716906541208) (lf 101716906541208)) (node (lf 12839492374438441812044) (lf 114359142055956) (lf 12839492374438441812044) (lf 12839492374438441812044)) (lf 3178773)) (node (node (lf 10805797013) (lf 119858981978166) (lf 10805797013) (lf 10805797013)) (node (lf 918844288368394372) (lf 1022424879901212728) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8781695141208057757862) (lf 855780696558796826) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3539279)) (node (node (lf 3825541159) (lf 119852807913550) (lf 3825541159) (lf 3825541159)) (node (lf 130306155323533) (lf 6936768482219049484300) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211047) (lf 127554087092256) (lf 7584211047) (lf 7584211047)) (lf 3252619)))) (node (node (node (node (lf 548875) (lf 8926117934) (lf 548875) (lf 548875)) (node (lf 483371) (lf 17046683726) (lf 483371) (lf 483371)) (node (lf 62127843418129) (lf 666610816350584846) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507191877809) (lf 96768163708966) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 13624254603) (lf 1080989263820882020) (lf 13624254603) (lf 13624254603)) (node (lf 101716973625493) (lf 1022405085738827788) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348821) (lf 999917874062229518) (lf 53332287348821) (lf 53332287348821)) (node (lf 2089211) (lf 13289111622) (lf 2089211) (lf 2089211))) (node (node (lf 1237015) (lf 8412553066105004310580) (lf 1237015) (lf 1237015)) (node (lf 499771) (lf 1044959918455324698) (lf 499771) (lf 499771)) (node (lf 123710025179345) (lf 87970996813846) (lf 123710025179345) (lf 123710025179345)) (lf 3522861)) (node (node (lf 157232310468630) (lf 12482936890) (lf 157232310468630) (lf 157232310468630)) (node (lf 5436416069) (lf 15235317828) (lf 5436416069) (lf 5436416069)) (node (lf 1080992018976014504) (lf 10335518746) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3359067))) (node (node (node (lf 1597603) (lf 12214902838) (lf 1597603) (lf 1597603)) (node (lf 26941189316623) (lf 15435874388) (lf 26941189316623) (lf 26941189316623)) (node (lf 1080987069898653840) (lf 7674539167076483022862) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 974947) (lf 846773493143404592) (lf 974947) (lf 974947))) (node (node (lf 79174434898054) (lf 16912449543) (lf 79174434898054) (lf 79174434898054)) (node (lf 105015777091751) (lf 1022405085873045518) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794139) (lf 693635712649740308) (lf 1794139) (lf 1794139)) (node (lf 1720444884832141422) (lf 118760544075846) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 2214797333) (lf 117659824472116) (lf 2214797333) (lf 2214797333)) (node (lf 139650796044470) (lf 1022420480512458788) (lf 139650796044470) (lf 139650796044470)) (node (lf 57731139018789) (lf 103364159832086) (lf 57731139018789) (lf 57731139018789)) (lf 3359035)) (node (node (lf 12013887651) (lf 138550948364346) (lf 12013887651) (lf 12013887651)) (node (lf 8560262142083443769540) (lf 15235481688) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958115) (lf 828750298540867616) (lf 1958115) (lf 1958115)) (lf 3375461))) (node (node (node (lf 1237127) (lf 1135019265344110668) (lf 1237127) (lf 1237127)) (node (lf 131953274978448) (lf 138552827412566) (lf 131953274978448) (lf 131953274978448)) (node (lf 51133264076821) (lf 90169483231246) (lf 51133264076821) (lf 51133264076821)) (node (lf 1859763) (lf 999902483717783608) (lf 1859763) (lf 1859763))) (node (node (lf 10805715087) (lf 639022) (lf 10805715087) (lf 10805715087)) (node (lf 9076653868811560468630) (lf 1022405086275698708) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555817045) (lf 7969822183543728963604) (lf 53332555817045) (lf 53332555817045)) (node (lf 3547567) (lf 15571075176) (lf 3547567) (lf 3547567))) (node (node (lf 7969822190145161576596) (lf 102266795671606) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 14161600707) (lf 104465416609840) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 10067083286) (lf 1892455) (lf 1892455)) (lf 3162439)) (node (node (lf 88859811120682653817520134) (lf 123158993305676) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388872717) (lf 999881590043754508) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 108862389141536) (lf 7315693645) (lf 7315693645)) (lf 3506539))) (node (node (node (lf 1384581) (lf 138547525812308) (lf 1384581) (lf 1384581)) (node (lf 12550824083) (lf 139653010145376) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 846754801445732366) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800663) (lf 14899675192) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403094675) (lf 1135026961187029038) (lf 10403094675) (lf 10403094675)) (node (lf 11585104750433446281242) (lf 1022418280549646358) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 140202699612375) (lf 14899380244) (lf 140202699612375) (lf 140202699612375)) (lf 3326229)) (node (node (lf 12684845205) (lf 126456051843126) (lf 12684845205) (lf 12684845205)) (node (lf 1026932878649892996) (lf 1044959920468590648) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454243941) (lf 101165404979226) (lf 62129454243941) (lf 62129454243941)) (lf 3342673)) (node (node (lf 7046766629) (lf 139646433132622) (lf 7046766629) (lf 7046766629)) (node (lf 8707800064226900869260) (lf 7231952416195958210572) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735143) (lf 7674638258362913259556) (lf 8523735143) (lf 8523735143)) (lf 3375485)))) (node (node (node (node (lf 1204357) (lf 1105966) (lf 1204357) (lf 1204357)) (node (lf 102266058326154) (lf 14362001492) (lf 102266058326154) (lf 102266058326154)) (node (lf 101553901350691461298487312) (lf 6936651389728249266190) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132506789224625) (lf 101166210285606) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11476885643) (lf 15301927012) (lf 11476885643) (lf 11476885643)) (node (lf 134702322458773) (lf 1022418279878557708) (lf 134702322458773) (lf 134702322458773)) (node (lf 103971162662587912732344344) (lf 9530212366) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 68727329366109) (lf 14899724380) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 118209782161559) (lf 8043699249423435006004) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389107771) (lf 1022418281220735008) (lf 8389107771) (lf 8389107771)) (node (lf 123709958062288) (lf 855780696290361366) (lf 123709958062288) (lf 123709958062288)) (lf 3457327)) (node (node (lf 1318945) (lf 117660227125306) (lf 1318945) (lf 1318945)) (node (lf 7047094345) (lf 124809469542470) (lf 7047094345) (lf 7047094345)) (node (lf 892971) (lf 7969732118148251156512) (lf 892971) (lf 892971)) (lf 3490139))) (node (node (node (lf 303109) (lf 12483338298) (lf 303109) (lf 303109)) (node (lf 11142328842871013425166) (lf 17046683732) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 5839167571) (lf 6789122473134578204686) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 12752126000) (lf 811059) (lf 811059))) (node (node (lf 1187857) (lf 17046757502) (lf 1187857) (lf 1187857)) (node (lf 135802102669463) (lf 1022420479036063758) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765696388745191309338) (lf 720657310414012436) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 140204310257855) (lf 999917878491414608) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 5972959257) (lf 123157382692916) (lf 5972959257) (lf 5972959257)) (node (lf 4094107681) (lf 124805576359972) (lf 4094107681) (lf 4094107681)) (node (lf 107598678076771388835266596) (lf 12751912982) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3506491)) (node (node (lf 88255274414891845003001860) (lf 1135019264605536332) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6107553867) (lf 127558584352872) (lf 6107553867) (lf 6107553867)) (node (lf 1859787) (lf 846764697050382368) (lf 1859787) (lf 1859787)) (lf 3506533))) (node (node (node (lf 335879) (lf 131950455947342) (lf 335879) (lf 335879)) (node (lf 3959857203) (lf 9298167939321234718810) (lf 3959857203) (lf 3959857203)) (node (lf 102762974726248130400632852) (lf 6936768483318561112078) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566565) (lf 12752191544) (lf 8389566565) (lf 8389566565))) (node (node (lf 11879456909) (lf 123151745450030) (lf 11879456909) (lf 11879456909)) (node (lf 3825639465) (lf 1022418280415428628) (lf 3825639465) (lf 3825639465)) (node (lf 68725718605909) (lf 7674692292762348781588) (lf 68725718605909) (lf 68725718605909)) (lf 3227913)) (node (node (lf 12550627475) (lf 12214452278) (lf 12550627475) (lf 12550627475)) (node (lf 55531042054213) (lf 1022431476434206768) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563297027211302) (lf 6789122479731647971354) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440973)) (node (node (lf 819747502366670982) (lf 125358016593996) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 100344827885064449117683724) (lf 7231844329804901122060) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 893005) (lf 972865486616985632) (lf 893005) (lf 893005)) (lf 3408241))) (node (node (node (lf 1646737) (lf 1135024762163740677) (lf 1646737) (lf 1646737)) (node (lf 33538930286629) (lf 138553766936676) (lf 33538930286629) (lf 33538930286629)) (node (lf 118211661586583) (lf 104463134851086) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 107764756545596) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 1144039658134208558) (lf 12013723795) (lf 12013723795)) (node (lf 105016045559979) (lf 1022431474689376278) (lf 105016045559979) (lf 105016045559979)) (node (lf 139653010940122) (lf 7231817313704694988822) (lf 139653010940122) (lf 139653010940122)) (lf 3326231)) (node (node (lf 12684894349) (lf 918836584202731578) (lf 12684894349) (lf 12684894349)) (node (lf 98530627489893313900199942) (lf 1022425979681292348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282160193960214593576) (lf 104463940157466) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3473749)) (node (node (lf 11342766245) (lf 14630469710) (lf 11342766245) (lf 11342766245)) (node (lf 44535523106831) (lf 103363488743436) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735087) (lf 828752497564123172) (lf 8523735087) (lf 8523735087)) (lf 3473789)))) (node (node (node (node (lf 1204359) (lf 1035926879402246196) (lf 1204359) (lf 1204359)) (node (lf 4094042125) (lf 1035947767908483156) (lf 4094042125) (lf 4094042125)) (node (lf 132506252353741) (lf 7674521152677973508110) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367919390896) (lf 12752044070) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 9887797105876965343236) (lf 15436128358) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9002839869819446395028) (lf 1022431474018287628) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509769) (lf 5682272796012252938260) (lf 123709622509769) (lf 123709622509769)) (node (lf 14020088513050138345532) (lf 8560181070686570725444) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 7896026202252887867526) (lf 1035926877187457076) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8389107765) (lf 1022431475360464928) (lf 8389107765) (lf 8389107765)) (node (lf 123709555343520) (lf 6936804516513626652694) (lf 123709555343520) (lf 123709555343520)) (lf 3424565)) (node (node (lf 15100813457) (lf 9298140900131284402234) (lf 15100813457) (lf 15100813457)) (node (lf 14564270279) (lf 124808529150032) (lf 14564270279) (lf 14564270279)) (node (lf 811051) (lf 855780696961450016) (lf 811051) (lf 811051)) (lf 3342685))) (node (node (node (lf 1351813) (lf 112159246417996) (lf 1351813) (lf 1351813)) (node (lf 7583703087) (lf 123159664394326) (lf 7583703087) (lf 7583703087)) (node (lf 6107586579) (lf 7305631307199385174030) (lf 6107586579) (lf 6107586579)) (node (lf 2056437) (lf 118759067680816) (lf 2056437) (lf 2056437))) (node (node (lf 5435957263) (lf 1144013269854748718) (lf 5435957263) (lf 5435957263)) (node (lf 105015642742935) (lf 1022435872199081998) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066907) (lf 7674584206371291693076) (lf 122610245066907) (lf 122610245066907)) (node (lf 1148555360443547838) (lf 14899871824) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12416393367) (lf 9298185932829023305780) (lf 12416393367) (lf 12416393367)) (node (lf 175925887434784) (lf 1022424878693253158) (lf 175925887434784) (lf 175925887434784)) (node (lf 134705812644005) (lf 107762206408726) (lf 134705812644005) (lf 134705812644005)) (lf 3408193)) (node (node (lf 125906229469349) (lf 13690896460) (lf 125906229469349) (lf 125906229469349)) (node (lf 14698520779) (lf 639588119074684940) (lf 14698520779) (lf 14698520779)) (node (lf 1663147) (lf 122058542678048) (lf 1663147) (lf 1663147)) (lf 3457383))) (node (node (node (lf 598057) (lf 138547391594574) (lf 598057) (lf 598057)) (node (lf 12282405043) (lf 131956025983066) (lf 12282405043) (lf 12282405043)) (node (lf 12618104419557713788998) (lf 999895883829346318) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7852564533) (lf 107764488110136) (lf 7852564533) (lf 7852564533))) (node (node (lf 14027202705) (lf 139646433132590) (lf 14027202705) (lf 14027202705)) (node (lf 101717040857256) (lf 1022435872601735188) (lf 101717040857256) (lf 101717040857256)) (node (lf 68725987057741) (lf 104463537504276) (lf 68725987057741) (lf 68725987057741)) (lf 3195149)) (node (node (lf 14698373275) (lf 12214501430) (lf 14698373275) (lf 14698373275)) (node (lf 97926681115941660810297348) (lf 1044959919931719728) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108608413863) (lf 7969714100451206758426) (lf 128108608413863) (lf 128108608413863)) (lf 3359055)) (node (node (lf 1035927981061849222) (lf 131955086458956) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724082829) (lf 87970325725196) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484325) (lf 1044923081460252704) (lf 16980484325) (lf 16980484325)) (lf 3359091))) (node (node (node (lf 7379454317793767374980) (lf 1135026961925505114) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 64324987297813) (lf 139653412798566) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 882783598464761870) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 114361826410556) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 1144046255204073518) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 1044959918186889238) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555800657) (lf 6051252714582900473878) (lf 53332555800657) (lf 53332555800657)) (lf 3522847)) (node (node (lf 103364831690900) (lf 102260219166778) (lf 103364831690900) (lf 103364831690900)) (node (lf 8486466154191170060422) (lf 1044959920737026108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404841) (lf 882790195534528538) (lf 132506789404841) (lf 132506789404841)) (lf 3473751)) (node (node (lf 11879653541) (lf 15301640270) (lf 11879653541) (lf 11879653541)) (node (lf 12322920480632667160590) (lf 114358605185036) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 17114718439) (lf 103365099356196) (lf 17114718439) (lf 17114718439)) (lf 3383707))))) (node (node (node (node (node (lf 155655) (lf 3539327) (lf 155655) (lf 155655)) (node (lf 15637881001) (lf 16107044942) (lf 15637881001) (lf 15637881001)) (node (lf 62128917192783) (lf 5682263785514463297550) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992432) (lf 122056797290532) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9597722763) (lf 15033491552) (lf 9597722763) (lf 9597722763)) (node (lf 103915996995749) (lf 1022398488668962828) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798002144061472918) (lf 936826793993306126) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007707) (lf 14899707964) (lf 1007707) (lf 1007707))) (node (node (lf 12147925139) (lf 100067638165556) (lf 12147925139) (lf 12147925139)) (node (lf 9224227823600260169882) (lf 1022431474957811738) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12986944727638820388896) (lf 7674566193072293806102) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3391789)) (node (node (lf 2214813711) (lf 963872580610719802) (lf 2214813711) (lf 2214813711)) (node (lf 5436416071) (lf 2056382) (lf 5436416071) (lf 5436416071)) (node (lf 8855486620552901755048) (lf 999917874867535898) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3227993))) (node (node (node (lf 1597579) (lf 12080701492) (lf 1597579) (lf 1597579)) (node (lf 11068532865974057385996) (lf 1135030259721961556) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 1080987069898653896) (lf 855768601125404686) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 958547) (lf 101166881374256) (lf 958547) (lf 958547))) (node (node (lf 3154255887) (lf 1135039056419192944) (lf 3154255887) (lf 3154255887)) (node (lf 11437512781245968695334) (lf 1022398488803180558) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 119311374549144) (lf 999881590580625428) (lf 119311374549144) (lf 119311374549144)) (node (lf 139105000063164) (lf 14899773508) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 2214797335) (lf 12080283700) (lf 2214797335) (lf 2214797335)) (node (lf 138551150198964) (lf 15235022880) (lf 138551150198964) (lf 138551150198964)) (node (lf 1859779) (lf 855787293360226326) (lf 1859779) (lf 1859779)) (lf 3522871)) (node (node (lf 12013838499) (lf 126456320278586) (lf 12013838499) (lf 12013838499)) (node (lf 14564335817) (lf 124809066020952) (lf 14564335817) (lf 14564335817)) (node (lf 2056429) (lf 6936804522011184791584) (lf 2056429) (lf 2056429)) (lf 3473761))) (node (node (node (lf 319495) (lf 13690830855) (lf 319495) (lf 319495)) (node (lf 16107577512) (lf 9298194958719975735382) (lf 16107577512) (lf 16107577512)) (node (lf 14698569875) (lf 87970459942926) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 7674692312553558081592) (lf 2023635) (lf 2023635))) (node (node (lf 5436088337) (lf 1080976068271767598) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651925142) (lf 16845488142) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967331803290) (lf 96766955749396) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3449251) (lf 127557845188696) (lf 3449251) (lf 3449251))) (node (node (lf 12416458905) (lf 138550545711156) (lf 12416458905) (lf 12416458905)) (node (lf 13624713411) (lf 1044959919260631078) (lf 13624713411) (lf 13624713411)) (node (lf 8707908163813707907236) (lf 999917874599100438) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3227973)) (node (node (lf 1026919682362613892) (lf 8412697194487219961932) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1679437) (lf 81373255860236) (lf 1679437) (lf 1679437)) (node (lf 7584194637) (lf 999906880153747488) (lf 7584194637) (lf 7584194637)) (lf 3359083))) (node (node (node (lf 1646727) (lf 1089620) (lf 1646727) (lf 1646727)) (node (lf 12282388643) (lf 9298194964217533874272) (lf 12282388643) (lf 12282388643)) (node (lf 122610110881991) (lf 999900281875922958) (lf 122610110881991) (lf 122610110881991)) (node (lf 138554908639412) (lf 118759604551736) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1812127763) (lf 1026940568519524398) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 1022405086409916438) (lf 1531963) (lf 1531963)) (node (lf 123710025195735) (lf 118757188632596) (lf 123710025195735) (lf 123710025195735)) (lf 3195157)) (node (node (lf 10805797005) (lf 123157516910646) (lf 10805797005) (lf 10805797005)) (node (lf 8412634141899923931268) (lf 1022431476971077688) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076843046387410583718) (lf 96767358402586) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178833)) (node (node (lf 7046766631) (lf 126450682986574) (lf 7046766631) (lf 7046766631)) (node (lf 130305886822541) (lf 7674638245168773726220) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523751535) (lf 6789149506826970382372) (lf 8523751535) (lf 8523751535)) (lf 3449251)))) (node (node (node (node (lf 286739) (lf 131950321729582) (lf 286739) (lf 286739)) (node (lf 3959808043) (lf 1144052852273938510) (lf 3959808043) (lf 3959808043)) (node (lf 101553901350691461298487368) (lf 999880490666328078) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 132507057856721) (lf 855785095410679846) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10403045515) (lf 15301640197) (lf 10403045515) (lf 10403045515)) (node (lf 134702591025317) (lf 1022407284762116108) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106603545) (lf 118756785979406) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056411) (lf 13960200272) (lf 2056411) (lf 2056411))) (node (node (lf 5838921751) (lf 102266661453876) (lf 5838921751) (lf 5838921751)) (node (lf 8389107771) (lf 1022407286104293408) (lf 8389107771) (lf 8389107771)) (node (lf 123710025179297) (lf 6789140491931134230550) (lf 123710025179297) (lf 123710025179297)) (lf 3359023)) (node (node (lf 157232310468622) (lf 1135009369000935482) (lf 157232310468622) (lf 157232310468622)) (node (lf 5973286981) (lf 1022431477910601798) (lf 5973286981) (lf 5973286981)) (node (lf 909421) (lf 14899429402) (lf 909421) (lf 909421)) (lf 3391835))) (node (node (node (lf 7158066364012550996100) (lf 918836587491065914) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142049619144025096206) (lf 1135033558256894036) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 1080987069898621072) (lf 693632414114856974) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 974931) (lf 103365904662576) (lf 974931) (lf 974931))) (node (node (lf 79174434898054) (lf 16912539772) (lf 79174434898054) (lf 79174434898054)) (node (lf 105015777091735) (lf 1022407284896333838) (lf 105015777091735) (lf 105015777091735)) (node (lf 51133398212635) (lf 6789122476433113088020) (lf 51133398212635) (lf 51133398212635)) (node (lf 1720444884832141422) (lf 122059078991942) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 3825410069) (lf 9298122882434240004148) (lf 3825410069) (lf 3825410069)) (node (lf 17047216314) (lf 1022425978070679588) (lf 17047216314) (lf 17047216314)) (node (lf 107598678076773038304280644) (lf 972881983183716374) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391803)) (node (node (lf 8338730055520019054755) (lf 139650460008506) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 15235530844) (lf 1663051) (lf 1663051)) (node (lf 2056431) (lf 999900283083882528) (lf 2056431) (lf 2056431)) (lf 3391845))) (node (node (node (lf 1368199) (lf 119855827861582) (lf 1368199) (lf 1368199)) (node (lf 131953274978448) (lf 139652339056726) (lf 131953274978448) (lf 131953274978448)) (node (lf 48933972254741) (lf 7305658328797149446158) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 103366441533496) (lf 1728691) (lf 1728691))) (node (node (lf 11879456911) (lf 138546787237934) (lf 11879456911) (lf 11879456911)) (node (lf 1515577) (lf 1022407285298987028) (lf 1515577) (lf 1515577)) (node (lf 53332555817037) (lf 828743701471100948) (lf 53332555817037) (lf 53332555817037)) (lf 3383707)) (node (node (lf 1269787) (lf 9297996782744185028662) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 1022424879364341808) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 1044957169407819798) (lf 57731273252903) (lf 57731273252903)) (lf 3293511)) (node (node (lf 100616656707747) (lf 9298167931624653324364) (lf 100616656707747) (lf 100616656707747)) (node (lf 51132727140365) (lf 82472767504396) (lf 51132727140365) (lf 51132727140365)) (node (lf 893029) (lf 936836689597956128) (lf 893029) (lf 893029)) (lf 3539307))) (node (node (node (lf 1646725) (lf 1026938371845161046) (lf 1646725) (lf 1646725)) (node (lf 6863008549520194945170) (lf 126459138850916) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804250415255) (lf 999902480899211278) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800631) (lf 127555697705016) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013707411) (lf 15033172014) (lf 12013707411) (lf 12013707411)) (node (lf 11585104750433446215706) (lf 1022420479572934678) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1144037465621479638) (lf 127553281785876) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3162391)) (node (node (lf 12684845197) (lf 131953610063926) (lf 12684845197) (lf 12684845197)) (node (lf 1630279) (lf 15235219512) (lf 1630279) (lf 1630279)) (node (lf 57731273498665) (lf 846761398515499034) (lf 57731273498665) (lf 57731273498665)) (lf 3375445)) (node (node (lf 3825606697) (lf 14362001486) (lf 3825606697) (lf 3825606697)) (node (lf 1062963875027697804) (lf 7674674273965792755724) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7449927759) (lf 792723700545093668) (lf 7449927759) (lf 7449927759)) (lf 3391869)))) (node (node (node (node (lf 1335429) (lf 138547391594542) (lf 1335429) (lf 1335429)) (node (lf 2885984269) (lf 1135024762163740756) (lf 2885984269) (lf 2885984269)) (node (lf 101553901350691461164236816) (lf 855766402102116366) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1085498367919587536) (lf 855787294433968166) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13624369291) (lf 1135032459349426276) (lf 13624369291) (lf 13624369291)) (node (lf 6936804533563976614036) (lf 1022420478901846028) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691760790363645214744) (lf 1044957168870948878) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 14020088513050675347548) (lf 1556572) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 118209782145171) (lf 112162266251316) (lf 118209782145171) (lf 118209782145171)) (node (lf 499765) (lf 1022420480244023328) (lf 499765) (lf 499765)) (node (lf 1013431976446263456) (lf 792716003963699222) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3506479)) (node (node (lf 270353) (lf 9298122885732774887482) (lf 270353) (lf 270353)) (node (lf 7047159881) (lf 1044959921408114758) (lf 7047159881) (lf 7047159881)) (node (lf 909411) (lf 738678305993293856) (lf 909411) (lf 909411)) (lf 3539291))) (node (node (node (lf 565253) (lf 12483354682) (lf 565253) (lf 565253)) (node (lf 11142328842320922066958) (lf 1144052852273938516) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 6107603027) (lf 6936696425724523053070) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 107763951239216) (lf 679987) (lf 679987))) (node (node (lf 1140973581) (lf 981883680853491758) (lf 1140973581) (lf 1140973581)) (node (lf 105015642841255) (lf 1022425976594284558) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584816600607743361050) (lf 999887088138846228) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140203773386943) (lf 118761215164496) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 5973155865) (lf 9298167918430513791028) (lf 5973155865) (lf 5973155865)) (node (lf 4094042145) (lf 1044959919126413348) (lf 4094042145) (lf 4094042145)) (node (lf 130307766132933) (lf 7969876227838769135638) (lf 130307766132933) (lf 130307766132933)) (lf 3522875)) (node (node (lf 99517145063587) (lf 963882476215369804) (lf 99517145063587) (lf 99517145063587)) (node (lf 6107521091) (lf 15571116136) (lf 6107521091) (lf 6107521091)) (node (lf 1859755) (lf 103364830920736) (lf 1859755) (lf 1859755)) (lf 3539301))) (node (node (node (lf 204817) (lf 638981) (lf 204817) (lf 204817)) (node (lf 3959873587) (lf 125358956118106) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726246480931749908) (lf 855780695753490446) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566549) (lf 7674728341350577111096) (lf 8389566549) (lf 8389566549))) (node (node (lf 14026940557) (lf 131948912214062) (lf 14026940557) (lf 14026940557)) (node (lf 11511025036863824265240) (lf 1022420479438716948) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 68725718605901) (lf 7969840197942238478356) (lf 68725718605901) (lf 68725718605901)) (lf 3260681)) (node (node (lf 14698111123) (lf 1135007169977630774) (lf 14698111123) (lf 14698111123)) (node (lf 55531042086981) (lf 936845487771353136) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777095) (lf 855771900465643546) (lf 131407277777095) (lf 131407277777095)) (lf 3457357)) (node (node (lf 1035920284480454790) (lf 9371972922318135263308) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100344827939109294114947084) (lf 7674566187574735667212) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175177957) (lf 999917875270189088) (lf 16175177957) (lf 16175177957)) (lf 3457393))) (node (node (node (lf 1384601) (lf 1008926172358901850) (lf 1384601) (lf 1384601)) (node (lf 33538930286613) (lf 139653278580836) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804653068487) (lf 122058542530574) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783975) (lf 999907981544439868) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161207443) (lf 1135033558256893998) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559963) (lf 1022435872735952918) (lf 105016045559963) (lf 105016045559963)) (node (lf 139653010940118) (lf 7674539171474529533974) (lf 139653010940118) (lf 139653010940118)) (lf 3408159)) (node (node (lf 12684796045) (lf 8043699252721969889338) (lf 12684796045) (lf 12684796045)) (node (lf 98531217821732469624815622) (lf 1022435875286089788) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404901) (lf 122058542628890) (lf 132506789404901) (lf 132506789404901)) (lf 3490133)) (node (node (lf 11879653543) (lf 1135026961187029070) (lf 11879653543) (lf 11879653543)) (node (lf 12322920481182758551622) (lf 936853185493598220) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7449731119) (lf 7674692301558441803812) (lf 7449731119) (lf 7449731119)) (lf 3506557)))) (node (node (node (node (lf 1335431) (lf 1080962875541815348) (lf 1335431) (lf 1335431)) (node (lf 4093943821) (lf 14630469716) (lf 4093943821) (lf 4093943821)) (node (lf 123709085556881) (lf 675618015605342222) (lf 123709085556881) (lf 123709085556881)) (node (lf 1085498367650955440) (lf 118758396592166) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 13758472331) (lf 15436144742) (lf 13758472331) (lf 13758472331)) (node (lf 9002857884217955877012) (lf 1022435872064864268) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509721) (lf 5903633724897170210836) (lf 123709622509721) (lf 123709622509721)) (node (lf 114852565098911132447113276) (lf 114362363281476) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 963870386017198214) (lf 12080234548) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12685107381) (lf 1022435873407041568) (lf 12685107381) (lf 12685107381)) (node (lf 827491) (lf 855785094336938006) (lf 827491) (lf 827491)) (lf 3522869)) (node (node (lf 123156108083344) (lf 123157785346106) (lf 123156108083344) (lf 123156108083344)) (node (lf 15638012103) (lf 124809469624400) (lf 15638012103) (lf 15638012103)) (node (lf 614443) (lf 7674638256163890004000) (lf 614443) (lf 614443)) (lf 3318163))) (node (node (node (lf 1613957) (lf 963882479503720524) (lf 1613957) (lf 1613957)) (node (lf 7583703087) (lf 9298167937122211463254) (lf 7583703087) (lf 7583703087)) (node (lf 14698602707) (lf 7674566188674247294990) (lf 14698602707) (lf 14698602707)) (node (lf 2007267) (lf 11811913776) (lf 2007267) (lf 2007267))) (node (node (lf 2214731789) (lf 918834384642424878) (lf 2214731789) (lf 2214731789)) (node (lf 135802505322647) (lf 124804099964942) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245001371) (lf 738671708923527188) (lf 122610245001371) (lf 122610245001371)) (node (lf 1148555359906676926) (lf 127557308317776) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 14563877015) (lf 9371972909123995729972) (lf 14563877015) (lf 14563877015)) (node (lf 175925887369248) (lf 1022425978204897318) (lf 175925887369248) (lf 175925887369248)) (node (lf 128108474179749) (lf 999907978994302998) (lf 128108474179749) (lf 128108474179749)) (lf 3473729)) (node (node (lf 810740302977712260) (lf 1135019264605585484) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13758980235) (lf 999877191997177868) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023323630321834) (lf 12751994912) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3506535))) (node (node (node (lf 79791760605869320014184452) (lf 117656804573268) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550840499) (lf 138553095848026) (lf 12550840499) (lf 12550840499)) (node (lf 12618104419557713788950) (lf 96766553096206) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7852433461) (lf 108863999754296) (lf 7852433461) (lf 7852433461))) (node (node (lf 7674638256168252850316) (lf 1080981565829988398) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101717040857240) (lf 124804502618132) (lf 101717040857240) (lf 101717040857240)) (node (lf 68725718556749) (lf 12751896596) (lf 68725718556749) (lf 68725718556749)) (lf 3244301)) (node (node (lf 120409073868947) (lf 1135007169977679926) (lf 120409073868947) (lf 120409073868947)) (node (lf 97926681115943860034904068) (lf 15235153968) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 135805189808295) (lf 720660608948895770) (lf 135805189808295) (lf 135805189808295)) (lf 3408207)) (node (node (lf 1384489) (lf 138552156323916) (lf 1384489) (lf 1384489)) (node (lf 112713566560397) (lf 7674584201973245181964) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 10738171936) (lf 15906676941) (lf 15906676941)) (lf 3391859))) (node (node (node (lf 1138699) (lf 1026943869403299936) (lf 1138699) (lf 1138699)) (node (lf 93091568025198314593337380) (lf 138554572243056) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571270) (lf 999906878945787918) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781943) (lf 999917877149237308) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 16912449582) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 1022405086678351898) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555800609) (lf 6789122477532624715798) (lf 53332555800609) (lf 53332555800609)) (lf 3195173)) (node (node (lf 103364831690892) (lf 1026922976333381690) (lf 103364831690892) (lf 103364831690892)) (node (lf 1035945575462789254) (lf 12617277500) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132506789388489) (lf 999907979262738458) (lf 132506789388489) (lf 132506789388489)) (lf 3490135)) (node (node (lf 12416524453) (lf 1135032458745249870) (lf 12416524453) (lf 12416524453)) (node (lf 1712209) (lf 9395994636) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 104464611246116) (lf 1974385) (lf 1974385)) (lf 3408255))))) (node (node (node (node (node (lf 548871) (lf 1105925) (lf 548871) (lf 548871)) (node (lf 1400875) (lf 1135039055815114830) (lf 1400875) (lf 1400875)) (node (lf 53331750412305) (lf 5903624714399380570126) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488510795824) (lf 127554355527716) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403029131) (lf 1135030260460388448) (lf 10403029131) (lf 10403029131)) (node (lf 103915996995733) (lf 1022399588180606988) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798001593970114710) (lf 114358739402766) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007675) (lf 127555966140476) (lf 1007675) (lf 1007675))) (node (node (lf 12147957909) (lf 837768491972378676) (lf 12147957909) (lf 12147957909)) (node (lf 1548349) (lf 1022435873004388378) (lf 1548349) (lf 1548349)) (node (lf 1585320401323098144) (lf 720658409925640214) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3440941)) (node (node (lf 2214780943) (lf 981886979388637242) (lf 2214780943) (lf 2214780943)) (node (lf 5973286983) (lf 1022425980218163268) (lf 5973286983) (lf 5973286983)) (node (lf 1049465172316979368) (lf 122056126201882) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3277145))) (node (node (node (lf 1335443) (lf 1135006071204577332) (lf 1335443) (lf 1335443)) (node (lf 11068532865973654683660) (lf 15301640276) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 1008921229187940496) (lf 7231817309306648477710) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 958515) (lf 855787295105056816) (lf 958515) (lf 958515))) (node (node (lf 5301739535) (lf 16912449541) (lf 5301739535) (lf 5301739535)) (node (lf 105015777091763) (lf 1022399588314824718) (lf 105015777091763) (lf 105015777091763)) (node (lf 1008925627905540248) (lf 5903651739295679725588) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1139548161054703804) (lf 127556503011396) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3825410071) (lf 1135006070466052148) (lf 3825410071) (lf 3825410071)) (node (lf 140200551866551) (lf 1022408385884373028) (lf 140200551866551) (lf 140200551866551)) (node (lf 1859747) (lf 846759199492243478) (lf 1859747) (lf 1859747)) (lf 3277113)) (node (node (lf 11476983971) (lf 131953878499386) (lf 11476983971) (lf 11476983971)) (node (lf 15638077641) (lf 124809469689944) (lf 15638077641) (lf 15638077641)) (node (lf 1941707) (lf 855785095008026656) (lf 1941707) (lf 1941707)) (lf 3490145))) (node (node (node (lf 581639) (lf 13691314252) (lf 581639) (lf 581639)) (node (lf 131953274978448) (lf 131955757547606) (lf 131953274978448) (lf 131953274978448)) (node (lf 981902380672499858) (lf 6493992582353198022670) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023603) (lf 7969840217733447778360) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 13690830894) (lf 5436219409) (lf 5436219409)) (node (lf 9076626847213796245654) (lf 1022399588717477908) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126020317460381850) (lf 7231952420594004721684) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3482023) (lf 1818716) (lf 3482023) (lf 3482023))) (node (node (lf 14563942553) (lf 139650057355316) (lf 14563942553) (lf 14563942553)) (node (lf 14161584323) (lf 15235072038) (lf 14161584323) (lf 14161584323)) (node (lf 9003056068993060733092) (lf 118757322850326) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3260741)) (node (node (lf 1368103) (lf 119860458373196) (lf 1368103) (lf 1368103)) (node (lf 51132458688525) (lf 5903633720499123699724) (lf 51132458688525) (lf 51132458688525)) (node (lf 925805) (lf 107762877497376) (lf 925805) (lf 925805)) (lf 3391851))) (node (node (node (lf 1187973) (lf 688135) (lf 1187973) (lf 1187973)) (node (lf 12282388627) (lf 131956428636256) (lf 12282388627) (lf 12282388627)) (node (lf 135804653084887) (lf 101164599672846) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023543) (lf 122058139467832) (lf 2023543) (lf 2023543))) (node (node (lf 3422773267) (lf 1080983764853276718) (lf 3422773267) (lf 3422773267)) (node (lf 33539064487963) (lf 1022407285433204758) (lf 33539064487963) (lf 33539064487963)) (node (lf 140202833862875) (lf 122055723548692) (lf 140202833862875) (lf 140202833862875)) (lf 3227925)) (node (node (lf 12684894363) (lf 8486529194683838267446) (lf 12684894363) (lf 12684894363)) (node (lf 1026930679425286276) (lf 1022435875017654328) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870067985174806694) (lf 6936804518712649908250) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211601)) (node (node (lf 3288670245) (lf 688206) (lf 3288670245) (lf 3288670245)) (node (lf 1062963875027697860) (lf 792710506405560332) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7584211023) (lf 6936768495413189017636) (lf 7584211023) (lf 7584211023)) (lf 3187075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 376837) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550758563) (lf 981902372551442516) (lf 12550758563) (lf 12550758563)) (node (lf 101553310987325458780586000) (lf 81373390077966) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507057856689) (lf 7231952430489609371686) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11476787339) (lf 15301910628) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025301) (lf 1022408384273760268) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287332425) (lf 122055320895502) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056379) (lf 122060287754328) (lf 2056379) (lf 2056379))) (node (node (lf 84023517546404981246148614) (lf 9297996781644673400884) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094124085) (lf 1022408385615937568) (lf 4094124085) (lf 4094124085)) (node (lf 123710025113761) (lf 6936714444521079078934) (lf 123710025113761) (lf 123710025113761)) (lf 3408175)) (node (node (lf 157232310435854) (lf 1144016568389894202) (lf 157232310435854) (lf 157232310435854)) (node (lf 7047028805) (lf 1022435875957178438) (lf 7047028805) (lf 7047028805)) (node (lf 893027) (lf 127553684439066) (lf 893027) (lf 893027)) (lf 3440987))) (node (node (node (lf 106501) (lf 1080966174076698682) (lf 106501) (lf 106501)) (node (lf 11142328842871013457958) (lf 16107044948) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 8855446076609772716176) (lf 84671925010446) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 974899) (lf 104465416552496) (lf 974899) (lf 974899))) (node (node (lf 9664848006) (lf 17046683653) (lf 9664848006) (lf 9664848006)) (node (lf 135802505339063) (lf 1022408384407977998) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765696388745191374922) (lf 7231844334202947633172) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 210015244730486) (lf 14899789894) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 5972893717) (lf 8412697181293080428596) (lf 5972893717) (lf 5972893717)) (node (lf 17047216310) (lf 1022431475628900388) (lf 17047216310) (lf 17047216310)) (node (lf 107598678076773038304280612) (lf 104463671722006) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440955)) (node (node (lf 1351717) (lf 9372080998813587701818) (lf 1351717) (lf 1351717)) (node (lf 5302231115) (lf 127558583386204) (lf 5302231115) (lf 5302231115)) (node (lf 1958091) (lf 101165807632416) (lf 1958091) (lf 1958091)) (lf 3424613))) (node (node (node (lf 1630343) (lf 126452897726542) (lf 1630343) (lf 1630343)) (node (lf 1466419) (lf 8486511200076538052698) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 747675609643401230) (lf 51132995510293) (lf 51132995510293)) (node (lf 9224480056518695862450) (lf 104465953423416) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14026940559) (lf 117653516222510) (lf 14026940559) (lf 14026940559)) (node (lf 3825655861) (lf 1022408384810631188) (lf 3825655861) (lf 3825655861)) (node (lf 68725987057755) (lf 101165002326036) (lf 68725987057755) (lf 68725987057755)) (lf 3178761)) (node (node (lf 6107127819) (lf 918834385179476022) (lf 6107127819) (lf 6107127819)) (node (lf 8338874188302428700867) (lf 1022425978875985968) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798918) (lf 14899396630) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342663)) (node (node (lf 127005875314855) (lf 8486529206778466173004) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132458639373) (lf 693631314603229196) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389501005) (lf 999913477223612448) (lf 8389501005) (lf 8389501005)) (lf 3285391))) (node (node (node (lf 1253521) (lf 1035945571099918422) (lf 1253521) (lf 1253521)) (node (lf 1482805) (lf 9298194966416557129828) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 103363622961166) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798679) (lf 122058542907452) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 1135030259721961518) (lf 14161191059) (lf 14161191059)) (node (lf 94905178115550791936065562) (lf 104463671779350) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123160269373654) (lf 6789095455934860443670) (lf 123160269373654) (lf 123160269373654)) (lf 3211543)) (node (node (lf 10805747853) (lf 138550679928886) (lf 10805747853) (lf 10805747853)) (node (lf 47834057990211) (lf 104466221916220) (lf 47834057990211) (lf 47834057990211)) (node (lf 62129454227497) (lf 103364428267546) (lf 62129454227497) (lf 62129454227497)) (lf 3391829)) (node (node (lf 7046832169) (lf 1135024762163740750) (lf 7046832169) (lf 7046832169)) (node (lf 1062962225558880396) (lf 828739303424589836) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449927727) (lf 96768029491236) (lf 7449927727) (lf 7449927727)) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 98964972617780) (lf 1597573) (lf 1597573)) (node (lf 4094042149) (lf 1144031961552699476) (lf 4094042149) (lf 4094042149)) (node (lf 123709085556937) (lf 7231799294908138962958) (lf 123709085556937) (lf 123709085556937)) (node (lf 1085498367919587504) (lf 103365233573926) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7453250302387237781643) (lf 1135032459483644004) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424759972) (lf 1022424876948422668) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691792317210438467608) (lf 14899331086) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 14020088513050675347516) (lf 1818814) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 819738705199775878) (lf 9371864822732938641460) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8389107765) (lf 1022424878290599968) (lf 8389107765) (lf 8389107765)) (node (lf 123709958062240) (lf 999895884366217238) (lf 123709958062240) (lf 123709958062240)) (lf 3522863)) (node (node (lf 794657) (lf 8412697184591615311930) (lf 794657) (lf 794657)) (node (lf 13490512069) (lf 15235334214) (lf 13490512069) (lf 13490512069)) (node (lf 909387) (lf 7969741125347505913888) (lf 909387) (lf 909387)) (lf 3195229))) (node (node (node (lf 1155205) (lf 1135009369739460666) (lf 1155205) (lf 1155205)) (node (lf 1450033) (lf 119861129461846) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 855771899660337166) (lf 6107619411) (lf 6107619411)) (node (lf 111830139851395718072385586) (lf 108863462883376) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214731791) (lf 12080021550) (lf 2214731791) (lf 2214731791)) (node (lf 105015642841239) (lf 936826794463068174) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765696388194831515674) (lf 87970862596116) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1148555360443678942) (lf 122059750080592) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10268893333) (lf 8486529193584326639668) (lf 10268893333) (lf 10268893333)) (node (lf 3825606689) (lf 15235055652) (lf 3825606689) (lf 3825606689)) (node (lf 130307766132901) (lf 882787996511272982) (lf 130307766132901) (lf 130307766132901)) (lf 3350935)) (node (node (lf 125905424130211) (lf 981896874993287244) (lf 125905424130211) (lf 125905424130211)) (node (lf 6107521035) (lf 6493893502061884063756) (lf 6107521035) (lf 6107521035)) (node (lf 2056395) (lf 972881983854805024) (lf 2056395) (lf 2056395)) (lf 3408231))) (node (node (node (lf 335889) (lf 1089614) (lf 335889) (lf 335889)) (node (lf 3691405347) (lf 126458467762266) (lf 3691405347) (lf 3691405347)) (node (lf 1761367) (lf 7674638246268285353998) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 7969876246530466807864) (lf 8389566517) (lf 8389566517))) (node (node (lf 11879587985) (lf 688174) (lf 11879587985) (lf 11879587985)) (node (lf 101717107974313) (lf 1022425976996937748) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332555767885) (lf 846758099980615700) (lf 53332555767885) (lf 53332555767885)) (lf 3293449)) (node (node (lf 12550627467) (lf 1026920777310175286) (lf 12550627467) (lf 12550627467)) (node (lf 97926090784102505085681668) (lf 1022435874480783408) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777063) (lf 7231844337501482516506) (lf 131407277777063) (lf 131407277777063)) (lf 3490125)) (node (node (lf 8486322021408760414342) (lf 8855473095452583051340) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344827939107644646129676) (lf 720652912367501324) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980517101) (lf 118757993938976) (lf 16980517101) (lf 16980517101)) (lf 3482023))) (node (node (node (lf 1646745) (lf 14630469637) (lf 1646745) (lf 1646745)) (node (lf 31339638464533) (lf 131956831289446) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976533143) (lf 12751847438) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783959) (lf 108864268189756) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013756563) (lf 16107044910) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276699) (lf 124804636835862) (lf 105015911276699) (lf 105015911276699)) (node (lf 139652943790294) (lf 693636812161368086) (lf 139652943790294) (lf 139652943790294)) (lf 3473695)) (node (node (lf 846764701211852940) (lf 112162668904506) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 963880284776317062) (lf 124807186972732) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108608659657) (lf 12751945754) (lf 128108608659657) (lf 128108608659657)) (lf 3408215)) (node (node (lf 12416524455) (lf 15033172046) (lf 12416524455) (lf 12416524455)) (node (lf 12322920481182758551566) (lf 12751831052) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16175194343) (lf 7969840206738331500580) (lf 16175194343) (lf 16175194343)) (lf 3539325)))) (node (node (node (node (lf 1597575) (lf 12080021509) (lf 1597575) (lf 1597575)) (node (lf 11068316686594471133196) (lf 1135026961187029076) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 132505178579089) (lf 999881590177972238) (lf 132505178579089) (lf 132505178579089)) (node (lf 1085497268139327664) (lf 14899527718) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 13758505101) (lf 1135033558995271782) (lf 13758505101) (lf 13758505101)) (node (lf 9002857885867424645268) (lf 124803965747212) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159866687688) (lf 6789077440436839301140) (lf 123159866687688) (lf 123159866687688)) (node (lf 139105000128748) (lf 118760409858116) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 963870385950048390) (lf 1135006070466002996) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 139100906021045) (lf 124805307924512) (lf 139100906021045) (lf 139100906021045)) (node (lf 843875) (lf 828744800982728726) (lf 843875) (lf 843875)) (lf 3408183)) (node (node (lf 2617548835) (lf 8855464078357723643962) (lf 2617548835) (lf 2617548835)) (node (lf 14027399365) (lf 1044959922079203408) (lf 14027399365) (lf 14027399365)) (node (lf 109412288176133264657432618) (lf 792721501521838112) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3375457))) (node (node (node (lf 1105927) (lf 1008918475777507404) (lf 1105927) (lf 1105927)) (node (lf 925745) (lf 8486529212276024311894) (lf 925745) (lf 925745)) (node (lf 14430134467) (lf 7969714093854136991758) (lf 14430134467) (lf 14430134467)) (node (lf 2007251) (lf 14899609648) (lf 2007251) (lf 2007251))) (node (node (lf 3288473613) (lf 100060793061422) (lf 3288473613) (lf 3288473613)) (node (lf 135801968320663) (lf 124809469083662) (lf 135801968320663) (lf 135801968320663)) (node (lf 120410684874907) (lf 6936768486617095995412) (lf 120410684874907) (lf 120410684874907)) (node (lf 9408965512754617893054) (lf 122060286951512) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10805780629) (lf 126455917625396) (lf 10805780629) (lf 10805780629)) (node (lf 1597507) (lf 1022431475763118118) (lf 1597507) (lf 1597507)) (node (lf 134705543946405) (lf 936831192039817238) (lf 134705543946405) (lf 134705543946405)) (lf 3506497)) (node (node (lf 1026913085091496068) (lf 8486466156383682871372) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14698504387) (lf 78074720927756) (lf 14698504387) (lf 14698504387)) (node (lf 1941613) (lf 7674728328156437577760) (lf 1941613) (lf 1941613)) (lf 3539303))) (node (node (node (lf 1187975) (lf 119855827861588) (lf 1187975) (lf 1187975)) (node (lf 12148170915) (lf 139652607492186) (lf 12148170915) (lf 12148170915)) (node (lf 12618104419007622332438) (lf 6936804512115580141582) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980549861) (lf 936849883737489464) (lf 16980549861) (lf 16980549861))) (node (node (lf 1204243) (lf 14362001454) (lf 1204243) (lf 1204243)) (node (lf 833265998702641304) (lf 1044959918052671508) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 12839366271999406669900) (lf 107762072190996) (lf 12839366271999406669900) (lf 12839366271999406669900)) (lf 3260685)) (node (node (lf 120409073868939) (lf 117659958689846) (lf 120409073868939) (lf 120409073868939)) (node (lf 125907840311491) (lf 16845766704) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394310) (lf 999887088541499418) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457359)) (node (node (lf 2751782949) (lf 139651667968076) (lf 2751782949) (lf 2751782949)) (node (lf 130306155323589) (lf 90169349013516) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484301) (lf 1044957170078908448) (lf 16980484301) (lf 16980484301)) (lf 3424627))) (node (node (node (lf 1006739467) (lf 15033171973) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025196665124454420) (lf 139654083887216) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8191327264458147414166) (lf 107761669537806) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577650871) (lf 118759872987196) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182836929063844724740) (lf 17046683694) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9224227824150620029082) (lf 1022407285701640218) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555735073) (lf 6936696430122569564182) (lf 53332555735073) (lf 53332555735073)) (lf 3260709)) (node (node (lf 103364428988556) (lf 1080966172667134010) (lf 103364428988556) (lf 103364428988556)) (node (lf 1035945575395639430) (lf 15235252284) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789388457) (lf 936833391063072794) (lf 132506789388457) (lf 132506789388457)) (lf 3539287)) (node (node (lf 15637749925) (lf 1144039658134208590) (lf 15637749925) (lf 15637749925)) (node (lf 53331750412365) (lf 14899314700) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856913489) (lf 12752027684) (lf 62129856913489) (lf 62129856913489)) (lf 3441023))))) (node (node (node (node (node (lf 155659) (lf 98964972404782) (lf 155659) (lf 155659)) (node (lf 385067) (lf 16912449614) (lf 385067) (lf 385067)) (node (lf 62128917192781) (lf 7231790287708884205582) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192074449) (lf 6936768496512700645414) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11476770955) (lf 1035953267681312868) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447573) (lf 1022401787203895308) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777753) (lf 972855591012335630) (lf 1777753) (lf 1777753)) (node (lf 2072827) (lf 13154893892) (lf 2072827) (lf 2072827))) (node (node (lf 810731505810817156) (lf 837768492375031860) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4094124085) (lf 124804905271322) (lf 4094124085) (lf 4094124085)) (node (lf 1585320401323032608) (lf 999887088273063958) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3457325)) (node (node (lf 1812127759) (lf 1080966172667183162) (lf 1812127759) (lf 1812127759)) (node (lf 7047028807) (lf 124807723843652) (lf 7047028807) (lf 7047028807)) (node (lf 1080992019110232232) (lf 1044919782925369370) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3342681))) (node (node (node (lf 1597587) (lf 1080963975053443126) (lf 1597587) (lf 1597587)) (node (lf 11068532865974057336844) (lf 1144039658134208596) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 1080978823225868432) (lf 7305604285601620901902) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1007735) (lf 7674692308155511570480) (lf 1007735) (lf 1007735))) (node (node (lf 5301985295) (lf 16912523388) (lf 5301985295) (lf 5301985295)) (node (lf 101717107957911) (lf 1022401787338113038) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159866572952) (lf 7231817312605183361044) (lf 123159866572952) (lf 123159866572952)) (node (lf 2089087) (lf 114362497499206) (lf 2089087) (lf 2089087))) (node (node (lf 5972893719) (lf 1144013269855010868) (lf 5972893719) (lf 5972893719)) (node (lf 12819316918) (lf 1022418281489170468) (lf 12819316918) (lf 12819316918)) (node (lf 1876069) (lf 999902481436082198) (lf 1876069) (lf 1876069)) (lf 3309881)) (node (node (lf 12013854883) (lf 9298239979323086733370) (lf 12013854883) (lf 12013854883)) (node (lf 15638143177) (lf 1044959922616074328) (lf 15638143177) (lf 15638143177)) (node (lf 1941675) (lf 7969822190140798730272) (lf 1941675) (lf 1941675)) (lf 3514795))) (node (node (node (lf 1171591) (lf 1135019265209892940) (lf 1171591) (lf 1171591)) (node (lf 16107577488) (lf 9298239994716249522262) (lf 16107577488) (lf 16107577488)) (node (lf 51133264076869) (lf 7674584203072756809742) (lf 51133264076869) (lf 51133264076869)) (node (lf 1859795) (lf 846777891189915704) (lf 1859795) (lf 1859795))) (node (node (lf 9731956877) (lf 1135019264605519918) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651826838) (lf 1022401787740766228) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 7674674278363839266836) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3514795) (lf 15570108508) (lf 3514795) (lf 3514795))) (node (node (lf 14564139161) (lf 9372080995515052818484) (lf 14564139161) (lf 14564139161)) (node (lf 13624729795) (lf 846773493613166640) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 122055857766422) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342661)) (node (node (lf 56628540203047) (lf 9298140910026889052236) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132727140421) (lf 675616916093714444) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389501029) (lf 7969885240535582031904) (lf 8389501029) (lf 8389501029)) (lf 3457387))) (node (node (node (lf 1253509) (lf 1106004) (lf 1253509) (lf 1253509)) (node (lf 12550824099) (lf 138553498501216) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 855787292823355406) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800679) (lf 12348784696) (lf 8523800679) (lf 8523800679))) (node (node (lf 10134659219) (lf 14630469678) (lf 10134659219) (lf 10134659219)) (node (lf 11585104750433446281258) (lf 1022413882503069718) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 140202833862871) (lf 9932865556) (lf 140202833862871) (lf 140202833862871)) (lf 3277077)) (node (node (lf 10403094669) (lf 125356540198966) (lf 10403094669) (lf 10403094669)) (node (lf 1026932878448541828) (lf 124806918537272) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 828747000005984282) (lf 1908841) (lf 1908841)) (lf 3244369)) (node (node (lf 3825541157) (lf 138546787287118) (lf 3825541157) (lf 3825541157)) (node (lf 936861435992506508) (lf 96766418878476) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584210991) (lf 855780697229885476) (lf 7584210991) (lf 7584210991)) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 1089582) (lf 1138821) (lf 1138821)) (node (lf 12550758539) (lf 1026938369496236116) (lf 12550758539) (lf 12550758539)) (node (lf 101553901283135817486237712) (lf 6789077437138304417806) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507057660081) (lf 8560118003799113007142) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 13624270987) (lf 15301640199) (lf 13624270987) (lf 13624270987)) (node (lf 103915996881045) (lf 1022413881831981068) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287332377) (lf 1044913185855602702) (lf 53332287332377) (lf 53332287332377)) (node (lf 2072701) (lf 14497071192) (lf 2072701) (lf 2072701))) (node (node (lf 100615582834835) (lf 9371783757939645825076) (lf 100615582834835) (lf 100615582834835)) (node (lf 68723570860085) (lf 1022413883174158368) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709622460577) (lf 6936768487716607623190) (lf 123709622460577) (lf 123709622460577)) (lf 3440943)) (node (node (lf 157231907782670) (lf 8855401027962940342330) (lf 157231907782670) (lf 157231907782670)) (node (lf 5973352521) (lf 124807858061382) (lf 5973352521) (lf 5973352521)) (node (lf 893003) (lf 855774099891585056) (lf 893003) (lf 893003)) (lf 3473755))) (node (node (node (lf 172037) (lf 12482723845) (lf 172037) (lf 172037)) (node (lf 11142328842871013457934) (lf 16912449620) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1728595) (lf 6493974567954688507918) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 122058542809136) (lf 811091) (lf 811091))) (node (node (lf 9597698182) (lf 17046741118) (lf 9597698182) (lf 9597698182)) (node (lf 101717107859607) (lf 1022413881966198798) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696388745191374874) (lf 7969714097152671875092) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 210015244730478) (lf 127556637229126) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 3825475609) (lf 119858847760436) (lf 3825475609) (lf 3825475609)) (node (lf 4094107697) (lf 1022435873675477028) (lf 4094107697) (lf 4094107697)) (node (lf 107598382910851810972958756) (lf 122058542596118) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3473723)) (node (node (lf 6778429477) (lf 13690847308) (lf 6778429477) (lf 6778429477)) (node (lf 6107537483) (lf 1859676) (lf 6107537483) (lf 6107537483)) (node (lf 1958059) (lf 855787294031314976) (lf 1958059) (lf 1958059)) (lf 3457381))) (node (node (node (lf 139271) (lf 131950321729614) (lf 139271) (lf 139271)) (node (lf 3691421747) (lf 123159932829786) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632900) (lf 91268994875406) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 122058542874680) (lf 2007157) (lf 2007157))) (node (node (lf 10805715085) (lf 119852807913518) (lf 10805715085) (lf 10805715085)) (node (lf 3825655833) (lf 1022413882368851988) (lf 3825655833) (lf 3825655833)) (node (lf 51133398294605) (lf 7231970434992514236436) (lf 51133398294605) (lf 51133398294605)) (lf 3211529)) (node (node (lf 6107389979) (lf 112162400469046) (lf 6107389979) (lf 6107389979)) (node (lf 1613893) (lf 936845486160740400) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 127553416003606) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375437)) (node (node (lf 127005875298467) (lf 8855464088253328293964) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939109294114947140) (lf 855771899526119436) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1024109) (lf 114359947362336) (lf 1024109) (lf 1024109)) (lf 3375473))) (node (node (node (lf 1384593) (lf 14362001413) (lf 1384593) (lf 1384593)) (node (lf 29140480991253) (lf 131956697071716) (lf 29140480991253) (lf 29140480991253)) (node (lf 122609976631447) (lf 972881982646845454) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798647) (lf 12752224316) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 15301640238) (lf 10403111059) (lf 10403111059)) (node (lf 11585104749883086422042) (lf 1022425977131155478) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1144037465621479638) (lf 855768601662275606) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3227927)) (node (node (lf 12684894357) (lf 139650191573046) (lf 12684894357) (lf 12684894357)) (node (lf 56630687948871) (lf 124807321976892) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807456308923179341512744) (lf 972881983452151834) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3424597)) (node (node (lf 7046897705) (lf 1026940568519524430) (lf 7046897705) (lf 7046897705)) (node (lf 1062963875027648652) (lf 101164465455116) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8523735119) (lf 7674674287159932289060) (lf 8523735119) (lf 8523735119)) (lf 3441021)))) (node (node (node (node (lf 1138823) (lf 98965106884660) (lf 1138823) (lf 1138823)) (node (lf 3288637453) (lf 1008926169741606996) (lf 3288637453) (lf 3288637453)) (node (lf 132505178579145) (lf 7305586271203111387150) (lf 132505178579145) (lf 132505178579145)) (node (lf 8892402629997261095088) (lf 104464745463846) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1155085) (lf 15435874309) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759956) (lf 1022425976460066828) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691792317210304249880) (lf 127552879132686) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 14020088513050675216444) (lf 15570813032) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 963853893275631750) (lf 981883680853704756) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1024061) (lf 1022425977802244128) (lf 1024061) (lf 1024061)) (node (lf 123709957996704) (lf 96767089967126) (lf 123709957996704) (lf 123709957996704)) (lf 3375413)) (node (node (lf 15100813465) (lf 119859250413626) (lf 15100813465) (lf 15100813465)) (node (lf 14027399367) (lf 1022435876628267088) (lf 14027399367) (lf 14027399367)) (node (lf 909355) (lf 6936768493214165762080) (lf 909355) (lf 909355)) (lf 3277149))) (node (node (node (lf 1220741) (lf 112159246368844) (lf 1220741) (lf 1220741)) (node (lf 401455) (lf 9298140915524447191126) (lf 401455) (lf 401455)) (node (lf 6107586627) (lf 7231844330904412749838) (lf 6107586627) (lf 6107586627)) (node (lf 2023669) (lf 114361021104176) (lf 2023669) (lf 2023669))) (node (node (lf 3288473615) (lf 1135006070465789998) (lf 3288473615) (lf 3288473615)) (node (lf 100617327796375) (lf 1022431474152505358) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245066955) (lf 6789140490831622602772) (lf 122610245066955) (lf 122610245066955)) (node (lf 1148555360443678910) (lf 13959397456) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10805780631) (lf 125356405981236) (lf 10805780631) (lf 10805780631)) (node (lf 175925887434800) (lf 1022413883576811558) (lf 175925887434800) (lf 175925887434800)) (node (lf 134705812644037) (lf 999906879482658838) (lf 134705812644037) (lf 134705812644037)) (lf 3375425)) (node (node (lf 125906229436579) (lf 1008918473160163404) (lf 125906229436579) (lf 125906229436579)) (node (lf 13758980291) (lf 7674485122781442850828) (lf 13758980291) (lf 13758980291)) (node (lf 2056363) (lf 104464342810656) (lf 2056363) (lf 2056363)) (lf 3424615))) (node (node (node (lf 598033) (lf 1105998) (lf 598033) (lf 598033)) (node (lf 3691405331) (lf 9298194960918998990938) (lf 3691405331) (lf 3691405331)) (node (lf 48934106488855) (lf 792711605917188110) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564565) (lf 882806688208945208) (lf 7852564565) (lf 7852564565))) (node (node (lf 14027071633) (lf 138546787287086) (lf 14027071633) (lf 14027071633)) (node (lf 101717107974297) (lf 1022431474555158548) (lf 101717107974297) (lf 101717107974297)) (node (lf 68725987057749) (lf 103364025614356) (lf 68725987057749) (lf 68725987057749)) (lf 3326217)) (node (node (lf 14698111115) (lf 1035927976699134006) (lf 14698111115) (lf 14698111115)) (node (lf 97926681079912863791333380) (lf 124806381666352) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288167) (lf 7674566195271317061658) (lf 135805324288167) (lf 135805324288167)) (lf 3539277)) (node (node (lf 1035927981128999046) (lf 126457528238156) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 114912724082885) (lf 999887087601975308) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177933) (lf 122056528855072) (lf 16175177933) (lf 16175177933)) (lf 3506545))) (node (node (node (lf 1646761) (lf 14630469639) (lf 1646761) (lf 1646761)) (node (lf 33538661720085) (lf 138553901154406) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804653068439) (lf 7969876223440722624526) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114783927) (lf 936852082760745020) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161240211) (lf 1135039055815114798) (lf 14161240211) (lf 14161240211)) (node (lf 105015911211163) (lf 124809469149206) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 84672461881366) (lf 1843297) (lf 1843297)) (lf 3490079)) (node (node (lf 87971266199692) (lf 9298077849736501100602) (lf 87971266199692) (lf 87971266199692)) (node (lf 1035937878814244998) (lf 124809469460540) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132506789404873) (lf 7969876230037792391194) (lf 132506789404873) (lf 132506789404873)) (lf 3424599)) (node (node (lf 15637749927) (lf 1080989262411497550) (lf 15637749927) (lf 15637749927)) (node (lf 12322920481182758518798) (lf 107761535320076) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 17114734831) (lf 846766896073637924) (lf 17114734831) (lf 17114734831)) (lf 3359103)))) (node (node (node (node (lf 1204363) (lf 12080685108) (lf 1204363) (lf 1204363)) (node (lf 11068532865974057386020) (lf 1035951066443415636) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 132506252353737) (lf 82472901722126) (lf 132506252353737) (lf 132506252353737)) (node (lf 974965) (lf 6936804530807277813808) (lf 974965) (lf 974965))) (node (node (lf 918813498284261508) (lf 16107217008) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1499191) (lf 124809469067276) (lf 1499191) (lf 1499191)) (node (lf 1008925627905540248) (lf 7231799298206673846292) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1139548161054703804) (lf 122058944774212) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1253401) (lf 1144013269854961716) (lf 1253401) (lf 1253401)) (node (lf 16980091067) (lf 124809469231136) (lf 16980091067) (lf 16980091067)) (node (lf 1876195) (lf 999900282412793878) (lf 1876195) (lf 1876195)) (lf 3424567)) (node (node (lf 11208532131) (lf 125356808634426) (lf 11208532131) (lf 11208532131)) (node (lf 14564270277) (lf 15235416144) (lf 14564270277) (lf 14564270277)) (node (lf 1958125) (lf 999895885037305888) (lf 1958125) (lf 1958125)) (lf 3408225))) (node (node (node (lf 122887) (lf 13690830853) (lf 122887) (lf 122887)) (node (lf 7583703081) (lf 125358687682646) (lf 7583703081) (lf 7583703081)) (node (lf 14430134419) (lf 720654011879129102) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 127555160834096) (lf 2007219) (lf 2007219))) (node (node (lf 5435957261) (lf 12214255662) (lf 5435957261) (lf 5435957261)) (node (lf 7010591510958326464662) (lf 1044959917650018318) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126021967331868874) (lf 7231916391796985692180) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162371) (lf 14496268376) (lf 3162371) (lf 3162371))) (node (node (lf 12416393365) (lf 131953475846196) (lf 12416393365) (lf 12416393365)) (node (lf 4765294659) (lf 1022435873809694758) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229124) (lf 114359276273686) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3522881)) (node (node (lf 8412526037914533249156) (lf 117661435084876) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14698504331) (lf 7231790286609372577804) (lf 14698504331) (lf 14698504331)) (node (lf 7584194661) (lf 7969876233336327274528) (lf 7584194661) (lf 7584194661)) (lf 3260777))) (node (node (node (lf 1253511) (lf 123154362794068) (lf 1253511) (lf 1253511)) (node (lf 12148170899) (lf 125359358771296) (lf 12148170899) (lf 12148170899)) (node (lf 122610110882003) (lf 855785093800067086) (lf 122610110882003) (lf 122610110882003)) (node (lf 16980549813) (lf 114361557975096) (lf 16980549813) (lf 16980549813))) (node (node (lf 1543675923) (lf 1135024762163740718) (lf 1543675923) (lf 1543675923)) (node (lf 101717040758936) (lf 15234924564) (lf 101717040758936) (lf 101717040758936)) (node (lf 12839492374438441861196) (lf 108861583835156) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 3326221)) (node (node (lf 981886983751221386) (lf 9298122883533751631926) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 125907840344261) (lf 1022420481854636088) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394278) (lf 87971265249306) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490127)) (node (node (lf 3288670247) (lf 117653516222542) (lf 3288670247) (lf 3288670247)) (node (lf 114912724033677) (lf 7674593209172499939340) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 14899478560) (lf 1957999) (lf 1957999)) (lf 3539315))) (node (node (node (lf 1812045835) (lf 15033475168) (lf 1812045835) (lf 1812045835)) (node (lf 101716973740197) (lf 139654889193596) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571222) (lf 999907978457432078) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1024123) (lf 122058407903292) (lf 1024123) (lf 1024123))) (node (node (lf 10182981044251920580612) (lf 1144052852273938478) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227824150619963546) (lf 1022413882771505178) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332287299617) (lf 855771900197208086) (lf 53332287299617) (lf 53332287299617)) (lf 3309863)) (node (node (lf 103364831641740) (lf 12482887738) (lf 103364831641740) (lf 103364831641740)) (node (lf 1646665) (lf 16845865020) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461640) (lf 114359544709146) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3178841)) (node (node (lf 12416589993) (lf 15435874382) (lf 12416589993) (lf 12416589993)) (node (lf 62127843434573) (lf 127552744914956) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129454063665) (lf 882795693092667428) (lf 62129454063665) (lf 62129454063665)) (lf 3473791))))))
set_option maxRecDepth 524288 in
private def p27480 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19fc7c08483128a246c27289311046207c1d58fb509760ee47ce8913060a17341fe86991fca0fd27f6c91b0be622d27f2c7e91f9f1fe43ac45518a3a15427e6c4db12453bee2d8864709893b863f48fe48a9b0dbc2a64483890622d23e2c0cb01551abe2b486028d4b0c7c34681591da912ae0ff82e089071a042f886af09060c1434087eb063e250c2e78fe4890712ac35284828d5f1b043fd86ae8d4b12ac0a585f10d023f3a255c5f10d021a347f9892f1fea3fb44a18ee10d4a18fc32e8301126e1abc102851b0ff61b042e5878b0f8a12ac7e64ee19fda250c77d86a70d1a169c7704fed9fea3fcc7f64ffb862e3fe611b833a9fef0e8403c4ff58be21a0435787fb0d821e2c7f9892f124610cc7dc84ac9fe7208c40f8f9d8d1a3b4c1808ed504ce09a47ce4ff19eaa016a769c68d0b7208341078ed29fdf029c64a4fed9f4224ba7ecc7c50fda1d6a7c0cfd912863e044978fa11d891c9e3cd872688b710d422d4feb8ab216127f4c6cb0e013f9e32282fa9fb30c7c7ec4fe18f8e16727efc5f70d693f667c0892f0d1a3e1c4898923099e3b127b5cf6b0d413e060ac8f809f37042c6a64f818d1a3e041df84c29f033e044a18fdf0772244c2e6881f10463e6c3468fd906020c147f086cb0fd219fc7f2cfad0d293f867ef891b0b5a1a347c089430cfe1fdc7f089291fc63f0c4a24fe38cea1ad27f0c7f71fbe16b43468f8112863f6c4a286b50c8613027efc68d09853f761b78eac9fb719fc33486ac9fb31a342dc820d1da13e6e346864b04ce09a47cd84c69fab1a347ea84c09faf1a340ac84c3098216e47eac64b06053f4e36087ea9f031a3426184c10b4a18f47c04fd187fe1812255c4ab0b393f3e35787fb0d821e2c7e6c683124610cc7dc84b49f971fe43c44fc98bce22d27e3c6810d5d3f160ca85069f8717bc3574efb8d1a3bea7e0c5f70d753efe33f85cf062e08dc34c8fbd86763eee3f587ed0e711e9633586ac8d8f1b1c3d24fb98762246a7dbc0a712353ed626684d9125e0ee44894fb381de0472250c48908b5127624e807509413ec67af870a848f08041204243848e01bc121448382b224ba23ec4830c8611f27d7c7150d02199c2f486aa9f5b194c4914fab83ee07c42a04fa98a4214940e94fa78d961f0c2ce4fa58b3a08b43e287ed0e193e8e2ce87e90ff21f0a3c8c6c70f213e8626889229f3f1fb43c54f9d877e3e6e1de802a9f330eec1db802a885310a43c54f9781260d2c07b802a9f2b08f43014f938a4614940154f91924617744a186530d293e3e33486a89f1b1fc47c5c7d50ea53e263468f8712260eb41ff85c50d4218fc180892302b20d4c49784cf079d3e1e2ee86a29f0b1fac3f687d09f0710cc26784ac9f030c7c3524f7f8bc61aa27bec23d0c093dee28f865d0bb215027bcc2390c091c567af87f68d931b2438a4f778e1e1ede3f187b69ec7081c7b142db85b616722a8c36f0aa13dd63ea878e9ee716743c787d50f8d3dc612982e69edf166c1fa4f6d827604527b5c63d097d116621884588b5716b42d584be8d531a043544f6989ae248a7b3c7890ff21d3a7b2c14705c1358605780ad011603240658d991a2206046b04f63847608b27b0c7891ebf1fe43f447118faa1c427aec7110faa1ffa7adc0af015a007c03681169eb3039c08341d1809607427abc05b0e4a3d563e686d29ea7099432680f305853d461a083769e9f012c2aa81d2853b00e40f8819f037d0a4e149863f05393d3602581f303a13d2e15682de9e9310ec26040eb81da03ac3264f4784b60bea7a2c1150cfa045a7a1c397084d3d06097813318793cfe286861888cb117c232864c9e7b00dc09f80789e7715641cd8f269e73067c0de81bb0cc20a5a79bc19f03793cd60fe85849e6701341a383749e630bdc0d282109e5f3b3c1bd8f2d872a0e5c1f24f2780963c9a795c04b03ea01e2794c3b90b753c9e0ea802906f111b6239846d0c993c96026839b00f137866f085ff1b9d3c8e29086890ce61932790c16102ca0a6a78fc16d02e20a6a37dc7e70df53c6e0f88f1a9e3b050c0cd4f1b8096067c0ea4f19809607cc0eb47498fca1d2278bc41500f11cae39587ed0de53c5633f8f1309620ba43c486250d961fa434d4f138cfe1ca439886cb0d8e1fa43c884af0962188c2c7869a9e23029c0c54f0f8c6612ca786c6870bb2197434f4f0b874a01e22c6c58d0d361fa436587290fb20b9c2cc86348b1b16342c8863505ce3c263ee87e30e593c1e036849e8f931d542ce86c70f913c163fc87289e071fe43ce44298d821fea211c42300e210a2768ced1098d3c061fe85069dcf146c32c85cb1dcd3bfe16683389dfb1224280453f8a3e14fa77dc2fd05fe18fc2d386a49df319f43264ef7846a087a77ac68b07721312779c6870bba0ee4352863d09891cfe364873e9de3053c177418982160622777c6550b9e0c6434a4ee585d218947724eed8ff63bae3f6872a9dd309441734ee7835e14c2772c2eb0b221a52771c6810f121e2c36586c10fd21fec349858b0d513b86180826106590b6e3f687c485b30b6c03982d89dbf1a0c21984d109593b76341814f05d53b6e39b8ed98ff21fda76bc3170d313b56262864b06013b4e2628ed18882110c0154ecf868e0df2766c6770d793b2e1d6836f07e516060368073049515fe2bf80770b01) (q (ReplayFast.packedGroup 6 0xd32057c047015d15962908564822f012408b41198092046208ec0490239046e024811a815b011c05640ab808e02aa04fc035013d041e01b8106822b012408a45418a3e15022a2c51f0a89158e29085628ac314842b0455f8a42157a2aec5210ab906ee01c81ba838700e40e141bf807206fa0e0c03903810d8e01d836286c300ec1b0436780760d9a1b2c03b06c90da601d836885f71a3417d42fd8d1a0bf217fc68d05fd0c0634683009ddf19fc77745438a3e150a2a3c51f0a8d1a8e34386a28d3f1a1c34f469d8d0e1a7281dc0472075266633f89989a0300e46804efb8d163bea7d4c04b1f513f667ec859ca09f086410a8bdc8d7f06546dd400d8d7e0032826c50b093d412e0c18c5a815302a4046808f0b75412664b81831b19411e47d823b14f541162d9820f041a1934821c43d087e00aa703cdb31cf213fc73e4d0f9c0e387c1508d0ea08336cc72583351c5540fe1a583c1003e111281ec17f02f2021404f503b819a40e21a3c34706ed40e604780aa93331a0c3428998a06f0ee426382f70b7540d62e581af043d40ce1d683fd07e9356e19a8dde9aab31d41148e189a03018400d81be986f30dc68081871aa934166ad8d05030e30fa818ced90f513fa628e85ed0cde40c23f5c20b1fd11b0e36187eaa063071c2a74fe98be21fde33f87f68e533fa4394502f8ca2171c34ac67f0d291c1e3ea8706a05b37e466b82751c95378e1d88ede8f7b142c0cd4723849e0b3428d85ed0cde071c6f182a30ace1c8c2a787410f7940ae1058f0e8d2f19fc34b4ee984163ba2814c5f50c293d7e1928e0c8fef1a547af87f68ebb1f543ae5027832a0ce27d7c67f1f5e1a52811c1af2045382e1668e0a9f133e24810502584120c2478750238cb2146c2e58237040e0c4c296821f0e0b1eb43f18704a043093c16682a2a03f16bc30c501d8e221cba80dc38f142d3c2678486348e171fe4385501983ba2d0a50bca1700b5383e0328069048138362fb86b69bc700e401d8de31c1e14a470650178bea157a80acf050e6d404e13082c0a02313c4807c1951bbd1ebe3ea87aea01b1a24346832a8da31f84368805a9f733ee402d500b8f5a1f8c3f746eb8fca1baa804c20b1ee540060a190008fb71fb43ed86348da71b4c02d4a518f021b8e3f386e294470e2c24b4a178db21b3a4dbc4cd136d270650b84db138126de26984d1136d272e52890091396133c51150098992132c4dd4a5194a2271c26a8a1ca00f108403c471f8fc61c7a3eec7e30fba18d23c1c7e10f0540163b286d98fce1b62801c1452003035403c4fff81ae01e2484c31506162422369c6d301fe1f343734ff5870a3f9624b8f5580b63d543c24fb99f721b427e6c7831f731f843b34fb59db60cda7c8c14700f13e0676f86530b1e1a4a781c2eb0e6612d23c4c43b06920dd2215c0d7033601d4215475984d2099c7cc47338e661d043c946cb8d1219cc2fc86b689071a143d243d38a0e3c0c3c443d18b4e0f4448583d3125e120c365894289070f4c497868307a2242c24189451f023fd418287590bae3f3448987e90fd63f941d787f90fda1e243cf8fb48eb33fd418283d3125e1a0c2de893f1f72134c48985db1f2224dc3f8891b0a361f541d885e50eb13ee67fa830507a624bc34185bd0d321fa43f587f90fda1e243cf8fb91f693ff62c08fc581aa066a7dac3d3125e1a0c1e8890b090625147c084ad086a24a4273891b12623ed47e24ff5862e22d47fa893f0476090c7154ff587a2242c24189451f02175c4898fe51fcf0c5c7404ee19fce1ada3bbc7e30eed0f4e1e8890b0b4e0f4a1e8cee11286177448983d1075a246a3e1c4891d7d0f4677089430412176449b851b0bba244c2ea893f0d0a16f448d85e507fe16743e187f90f521d3c3e786051246195c1a98531042e0f423afc7a70ebd3fce06c80789fdb1d043994fe589a6136449784e512613e2639087b98faa1ee2770c6850b7a0c447708f889f9b16f42eb85d3122624dc3288fcd0d353e263858209116a246c7bcc5f3014e3dd611b822e8fef1fdc39486ab8d021aac31682e69ee31fe43fb86a89dc31fe47704f699e0a1fa2787c6851ee13b5e342814f1dba0ba42cd8f0e9d9710d425644b18d0a053c2584b9580ee092a3e3c2090ff21ca476e47598f8e167410388b48ea7090c71846cb8bb224dc2ea893f0bba244c48d83b10d060c7c7c489230ea63dd47c146c5863e1a3435146a59f2616ea1e9c3d312863e04411881f0d4a12ec18f8f9c8d4b0f4c35289428d871fb43cf43d3890625147c084e512623fb45ca8f791ed2120c4a28f8109ca24c448d8fb50b7a167c33f83d3127e1b0c48985db126e194434986c18fd61b043cf8fc48d87120c4a28f8109d224a448d83ad0d8a1b2c3ac83f31d960dac49e86730d851b1633f87e91dad1b0e2ae85670c021f3c365875907ea029c45a43d3890625147c084e51262246c7da85bd0b3e19fc27489290bae174c4898937075a146c32886930fd21fbc3f886cb0d861b143ac87c30f5a1d4c1f98ecb0b3a0f4c1b5893d042619cc29685670ab93ed620183fd127e175c4894b95890625147c084e91252246c41185210a4624f41be836f17293de67f68483128a3e04274892912361394498868d116a029c7da85bb0bee17e449f893d0b82100c1b783f70eb21b2c3e78f789f6b) (ReplayFast.packedGroup 6 0x436289dc5cd0d3144e60778116a26f081c872513590021fcc7e386ad0b16187c3495133829e1fb286cc30b21b144c633b83250d6d44be2d783028fdb0c2c3f6512d84163b72895c2610c9944963c987911fda20048925129874e1622296c1af0cb214b2893c59b05dd44967e386ad0b2e18b41775123861e1f52890c5f11f8d447e3298696a23b197c34f511b84c6074a3efc20b0fbd0bb60a782eca23310cc257511786a614c288ac32d2221444e18d8f46a2230c6c877510f84b641147a34eff862a3bfa849c18d212644361d885f307f1442e0538c42a213029c1d68233220f1b242ce51058d26440e38a86aca203411418046a58d721aec32286a4a1ff19e432650fd8cc214fa878c6550b9e43c287dc083005543e63388a44a1ef173483d50f5826a0452879c1c7045943c618c869aa1df096c17e4ea98be63aa2876c20f05fd43ae2b3855ea1d3195434b50e784120c4478750e5814e17cc11750e38ca628b2870c07700e6129a86fc0a70be640ca250c4310941116e08586710912116a86ec10b0ce2116a86dc3b1014e17cc1fa50d99e260ba286bc13b02351c6e38d86348d4b16bc17d415d82ba056c17b86a4a1ab051425380710335434e11b8336a1a3050c16f4eab88ae3aaa216c06d0859433e12d8296a19b3b647e150cb826e0452864c1591f39431e32990a8a18b056477a50c38612430610482eaa17f096c32650bd8ca6122485dc6970d8614127dccfb9081d19462e386510d2542e604680aea16f0ca474a50ada15a1eaa771c4331dc542d61dc84bea1670d141b050b18ce617e435a50a98b9e42a2856c79110021ab2771c65309a23b4477184ad0ff642b2857ced9095a42b62ca86a8a1570564180509f8aba158c2cf8fab213e0742854c3170d29429e38a8694a14b1fa476c8fc6a147068c0dd50a18ee61fca84fc19f0a8142761a08374a1371a547b482e88ee317242448657086213541a9844f079e3e2c3b850998bf219cc2b2855d03ee162284bc1990a3142560c08d30a1270dac0848480a12307dc0e8508f86aa42363a3805aa11737546e484571a1142262ed835f0a7d3e061a98f8098ff029c63f508782720452842c147094d420e10185868f770c6c18047b5876210d43da87bb1f3e1d7c3bd84b507f2061c22e5081828e128a83fc08b015d3d6e2e48f5a9f03133c7c087aaa0fb34c422b8e8ea0f73d8434d4ed19f3e3f4c7685079863e0c9a83bc10d0dd61b3283ac08b0f8941ce04580aaa0e3169434e506f89960ebc3e6506d89964172835c4d71d7d41a62e68692a0cf3d8434b50659ec21a4a831c0cd01593bf626b8efca0c3177434e505f886a134c82ec3af0959416e32e85d90d3941666c581811a9940de0ca8504a00307e40e145838402160a7f0c4331f070ec42564f81889e1dbc3c64f6b81de04527b1c4e31ebf10ec25f4f5b86a614aa79cc20b05dd3cbe10085869e07032c0564ef189a23b42754c2070f81386e70d854b1d513ba61a083788f570ebc3d54ee58d1a40da770c6851e053b560fd82dc8b1b19fc2c640a9808e02a2768c67f1f013b2e3458ed08ff300e479c47ed8cfe3b922a6c66d0a991f9e3458f6a8fcb1a2477047e3809a3cba3f0c68d1da91f7e3428ef08fb31a247af47d58d0a3ba23e9c1ff20011f363418eca8f97179c7b147bf80923d6a3d2c6810f491eae3418f8285d71a14175452b8a3614aa07ec02f01f906c601881b086af00cc1ab435580660d521acc03306b102660168098821b010408641c980860722080c02f02010d6e019835a81ff00bc07f4373808a0dca1b8c04506e11ab634086ac8a9f14742a747038fda1c0a3b6c7ed0ed91e9e3f687aa8daf1fe436b47458f9a1d1237ec7cd0df91b763e686dc8e871f343df47418fc21d0a377c7e10ddd1b963f086e48e371d0438d47098e821c2237cc7410df11dee3d3877a8ee71e9c3b947558f4e1d5237bc7a70ded1f063ea8fe08f5b1f543e947198fc61c623b7c7e30edd1e663f187ac8e6b1cd43cc47478e6a1d1a3c3c7350f0d1da639a87688e9b1cd43a6479b8f361f0237fc79b0dfd1e563f38794801b1f9400646358fbe18d236bc7d90c6916763e5859c80b71b5c02d46d58daa016a367c6cf00b51b36366805aa0af200c3545055829e0ba4319868105d6166c31685970d521fec3c5c7ed0f1612d27e1c6811f850b9e34282e685df1a1417742e98d0a0ba2176c68505d91a4e33f86928d3719fc34d46998cfe1a6225ac683096912b634184ac895f1a0c25744b38d0612ca296c51b0a5914be28d852e8a63146c2984347809a0d1a81cc04720713db60248f6c9c1b1a2470647c5808e1f1280bc521202d1e2602687889f831a247e04fdf8d123f7a7f1c6891fc53d160248f44a0a707c40e84fab8a3e3eaa7acc0371eb13d460268f509f6701247d94f878d0e3e1a828c5ef1f1d3d263458f489e8f1a347a34f3783e23cda798c0911e613cee0fb8f3a83a7012c0e941d5809607520ecc04b03b10de6026837886fb01341be4377809a0dda1bac04d06e90dee026837a9d9f013476746b98d121ae235bc6890d6d1aee34486ba8d6b1a2435a46bd8d121af2766c6891d99075e02581d6837b00e40de44c38d16130a260c68b09810c0e3468302898f1a2c26344bf8d1612fa262c68b09891a8634386a0835714940d5434d8a46))) (q (q (ReplayFast.packedGroup 6 0x276480cc56913ad2cce5ac90191665493e098812915b149360a084a6a497031405b8ab6a49309dc490524785422402922d24515a609c4565524584e609d4594517585b245d416f4b5983d2078c5924b438176030c54c4b37966e2d640ef8b42966f07b40f18b369dd30e64774524395aa115c562524180ea01dc17051a78a3e14845168a29944a15a4514516b927a24dc2b4893e962b14a458a4feb8c82191c290852306ee12027f4c44d12413e261d385849eab3d5427f84fd17453d565cc84fb172d3cee28f852306c93ba6290852308c60de25d2c2cb066d2da63378fe9038e3e225b0c2a115c52d6e5998add04ea2da257bc39d06c9223e593852916c121965918b6b066a2d6a410cb91174a115c57b453d83e6074a234c15702a600aa16ed0150675069e02081a7183d0a467aa8490834f011464081a705ba19842348c8b0a7a0e6c1ca8c97052231f229ec6610086313c0228c8108f231f429e8c970523223c4328c4908960a4460642dd808a320416e846919150b767ac8c0d008a3204432844b18fa0e547ac8c0d008a32041a082dc8ab7035c212453d83ee3faa23cc34106c911c63a2878485bb069c0218c4f05ba31944328821089609d463e8c490a7a0d92234c13b08d20ade1cc84a2834f069c62181370086313c0228c8115862b0415b84710ab60fbc08a44718086313c0228c8115862b048658027004a03c40ea847100ee0de215bc1a7188604dc0218c4f008a32045618ac105720af415b82af1ea611c408b41a78086313c0228c8115862b040d384711dd211e415c8c7488f301146408ac1034e2b0c0218c4f0ab60fbc08e847188e211e432641a78086313c79d82b7034e469c8b58c64a34f0cd47a68c5a9e7707cc0fa8f2798b60cd46324ee98086313c0228c8115862b047748c7d1e4e3c6c79d8c490a8a325c447c529111d3c9e79382b9057a0abc7a981169e4f01d403983791e4e0d2415e91a6a47f07d40ea523d9e8a469c08a4f59826a3d6291dc19f037548e6133820d05f542462b290910ab948de2a381fd0a7d48d606880d907d148ce2eb841d019e0faa918c0c920e548be30786090b7548b61dc84c29d9716e4106820f1d9548ae1928ecca4531754913c31d223943de82f84d321ed187685386a88c3718742cf861aa44b175c20c86128a9b14742a65223826e045a910c64b09723b4c181521f8d263d847c1521da1523e147ca521b89d21af290cc39706f5485e09c811a9f3b12e47ce512b8d1a44aa90ac4e31e91484e2b485e11f2948460fc8240a41f138c85a520d8d52165c173520b847a087a904c26105f53e562e28f94a40f0f3c1fd8612a40b15cc2fa8612a40717dc7f143c5878a088a8c3cfa70e011c6e8c3824f0e3548063d7878e8eab1d543d851ff89ca1ad28fec1fd038547ee1d08368a3f3053c8a451f78d1219dc8fac2590c9947ce10482e6a3e319ec32651ef8a620d3c1f647a78f4e1f428f6c14523d7035c0cd51e984be040c14b51e78ad214aa8f2c655061e1a528f1c15908763bd2887c68d221d478626b86530d25477e15a8f6c87df03cc078864c87cf0fbc2d283e6a3bb099c1068300a3b70e0419f80ff237e0d5216ec13903ea0abc16e51d9805a02fc36645338a660f741b145538aa60dda303c60b0c0e16ea8ebc289020d47562e985848e9b19842a346f18e9a1bc28e9c0fb04ea112c14c8920a3a317e435e474786aa1d1c36f51cda39a161a8afc07722bd473e03b91cd80e6127a8e5c5fb048547260a2819aa38f39e41978e5ea38b0e6c1bd51c38b3e16b41f551c180ea066a8dfc7470dd146f60a284a49d9317fc76451bb847a17ec71e81951bbe13dc7fe51b98b82195418a8694a36f1eb439d43e187b20f842dd42c783ce00c402081251fe10afe1638645057d46d600e8078943f031c50f46ef8dde04328d9c0f50c9946c606680aaa35f037c07f51ad8a7206fa8d5c53b0b1146a615882a70c99469e15b864ca34b452c07f51a38a760d928d0c0e101fd467e23a8374a33b1b8c07f4007800e02628cdc08d0155466629b8364a32f020c06380aa8d573b6478286aaa32b192432082c4a3271a148c791918f821cbc3ff86aaa31f18a4318918d8d52462e77682e6a3130a5c14d81fb0379461e12782cd04f5461632984d70d2d460e06a8f1c9fef00ec7fb51818a760da2526c3170d1a1a1c486c3130612243250fc083013d28665268a1f099a2862526c4d709a229328bfc43b08fd45f652f8489144945ee32b8659124545e631682e69b3702dc05a8d9a985f04fc14382e08823030c05c8c2e8817102c02b8410a2ef2c645788185156d45d609f829aa2e72e3459f854b174d45c622480fea01b032c80680a88f370aac08d45718daa1e6c2b8516f80de01b4170516d855645ae09c82dea2d3173c3298694a2cf0c5c18489a8a2cb251432d8a30a2c7082c1175161810602aa8afc07505bd3ba61ca8ee88e57082c788872b05d5457634682611df111462188450a2b704dc08d5159819202b2376c0fd0dc61bb28abc1871869455632f831d04b61a7c2d38300a2a70984192912f22610bfe17e82ff0c8a16bc35b515184c20c9417e514f891214128a6c5c9222d452e36e86e6a293094418382e8a28f146c32b87dca28b0d242225143875e0f528a0c489145944fe82282faa27b0ccc87250d9829e) (ReplayFast.packedGroup 6 0xe541a085db06c14d2e4a282cd12dd4d260a08106a68f01dc25153458276045a47cc23d046e23e2730ce611996112c72b534381b2092a1a5c34b08893f567ea85b909854d0618f8f0c8aaf48ec2ab85409f573eac0e9533f8b8a088a99ec02308891c863348a108547071c151822d0e221c8299dcdfd04362fd299cc5670c05023683f80af011a0c0299bcdb31ada4cd60c18c6ca20f17cc11b8207220d05761dc85d702b94cce3c48f33098947362f391cca6634cb423484c10986110c997c3bf00554cb622083bd097d4cae01c8069006e019c16f8292a65345d414a532780520d249764f1788363c5a98ed31d0d29441e1d8910721c94c962ea8e0d0c6e1a7a98dc3070b7e4c6c39491f29397178c189823d13954c8e18982372643081c81a531fa26216bc904531d9ed23c3a98dc1af0412482a98cc30b0d2a1fa4782866b1e1e165c30e5317829e3f1c35685970b2a18ac77046af84761aba96fceef0e2a4482967c5f1014e4b3c354520f8876483a8f2c26106011f9e35185a50fcd461e8c38222a00f107c8035123a3ca3da489151f384a20c348f951098be64422880c68d220144fe346913e82bb1a340ae51b5807646d2238c38b08e1124e0968492a4f30e0493c4281827e0a0285ec4d72179411634690449ac3011c6b04f858b823e128e6c5c125bd3ed61848fb4a33b3ea48ce518f874e47322c9c593231d4c5634791669f03195c7c047f983e21fe2976c5f925d90d561c98354a5e30e749784fff80923ffa113c12b044d3d3e0fb8f4e9da313447685313873e128a981c0d126054ab60fe92ac837f07f40df4533874a14ca2a9c39b0aa53cbe1d28f2ea23b0c8488e51ad83fa46b2145c14505154a1609a9284a4eb142493a51ab83fa46aa955c1f72555156e287855aa3af04fc8eb454d8bd615328efc0f123bd48162e99204a33f0e5c8cf519987424662988c1f90379366e05c8d9a88230314208479b82721e6a3ecc6770fb1069e01f81a688f30e5423c530f873e3cea8e8c67323a14c361cb8346a0a7067c8294f51872a3d4279bc0391e6d4bb6339909098c706146315209864a482212fc25f25d94c2e3988791096529460968a50a31b3fb43fa8696a11315ec844458b8b1616448c653098cf61592983c3a7094d3e460ff8f90a60b0d8c011809ea60707e4125530183f206ea38ec7db0e3a0a8a97fc2a91e994ba627c92e8a5730d8495c8364a5fb0e8c25152fb8bba1a7a956c3a125594be602081270da143f60dd90fd03794bde03b807104814bd60669072a3030e848c041bf8a7606fa8dac419084246d41b0517181c204b48b843558266125a002c0330e821b4400283548f2f1b743cb52f38786109284cd0990afd4bc601d80d307be01e400e8362a583034c9604f0b84023c2a977c093012216ea797c6111e5d4bb612e802aa5d70334212415b82b600aa7ffc1371ffd4ba61c48447078e11c62388354a5cf19d470650bf8d1a42fa972c15502a23e4a971c0cb01514b861d683ce9f0b08f48548f850c094b7e11d8602a5bb0e5c1bb46278c52189c2ce45e18a3a17847d352db8d421a8c32f83d0a5b3200c7e352d78986131421d84f2a5ab04dc96a8117088612fa967d2cf0315479e2df91e6a5ab04dc969d26122721312968c43b09d212fa967c6f710014b362fa855ca35f04848d752cb88ea045a964c13905560452963cff10f0a1252962c6d9251d4b0e0138374941f14a450752c187be027a8d9c0f723654afe1e592bb80fa4aea95ec07300de066a95dc0b301314ae62ed8540a56f00cc1c48ff0a56b0e6403c52b38a1a066a958c39d07be0d82826c399028a118c8264a1780fe02fc50b9294a55f007c05551f1828a129a378c10d0de20dca8cec02503a2074c13291f08927124c8ce8780a55b14ec2c2447188e21242955c55903a94aa61cb8374a54f051c16f52a5828e49fa951c3a106c94a8606480aaa53f051c94ec3a709454a6e1cd8374a5330d041ca8360a52f0e7c24f5295817e0f2404c529387960262948c0bf07964a3e03f8098a51b080c03c528b828a03240cd528987de045a15dc2b505761932943c39906e94a160738116a5070ab4152864ca50319dc35c527f84060b82145c3a30a1e1292135c011003201e20d1c1a304d5005e007801700f109fe145827f0c9949f61e68098a4f701b403884a68ab70e8c2ad40078ece1d9437286d9000e03f293cc045067e423a146c2030b090a060838281051a1932043c087011216ea93bc46724dd49d61d1813b08ce127a8d1c3a1234548ee0f8923aa4e70ae47a646d3805e1b4a938c02f025a0e3c369526f827644e2936c3070fa93ed610486aa939719ac1668fb50d5127061a28366936f26dc4e589c109ae13644da49b7936e272a935c0e1089a476a1ecc0d307b2022404f422781c209d407e421d843a164411351ab874246aa14ec53905391bfe09d8467022d072637f81c8a4d301c4037836524cf00a40df526581c2498e096844914a303fc5288490a4c311bc07981169edb03bc7b6525f86f60df4038925d804602aa783c0711e0d496e0ee819d036149662eb83eca13b0e5484e4f0b81b23c2a922c03307163fc2566cacd0a962b525afc45715f12c9e9228b2716be09dc5684ab7816a2ada92bcac9025a2c6a92ac273025603f2929c3a3094d494629091a706a6)) (q (ReplayFast.packedGroup 6 0xc448738f690d3551a62fa9468a91318f42d284c4a7d704747d993eaa90f017c083548583fe3cf22abc6370aad15862e985730ac143fe21d90fea90718f425f52998c6e38322b0d2990ac152061cb8424a8ff0fbc08e54698ba651a2a3ec14b1de951ee1059466a8f3082418891691ed20b9aa3bc68504124db61d6936c9f1f10a47c754758cbe0c7488754738a4215fc5d9547188764572a37cf050f5151b63c782350eba18641fd90daa8d71fec77591f2a8d315cc30a54678be60eb47d353cb87624f2a29fc5d30a7d51961ae834ca65f4cb499784bea8c71fec7e98eee9e133c248f95169862245a23eac30f0fa951860bc817f010a057aa2fc1f3048941a626d9068a727098c9c9545d9fc616b496845418cba1502a2dc67509d23f7aa2cc6750c9950961939424a8af3ed438054558baa1a728c9c5d123254d4e9f6935285070a0c32654539dd64f6416d545189d23d22879c207046e43caa27c43b09d2131aa26c1590602512e2dc84c4a89300e401b829aa32717bc1d69192a88f090c71250d39f76434aa22cf0523e5486e33a921a9a2334446cc54438cbe1a827d2c51d0bda071c7d251258baa1a7a257c14f224a12baa20c2d91ccd481e2e48353075e17dc2ea87ab0f1e1ebc7c592071eb550fe2ea86a2a40f159c903543d8f221eaaa1dcce71d7e112c75054398bde1aa22ccc6810b314c662c593189efb17147be520d8be21aa280bc67b202d18d61dc92d68b33164c31a87dd1fda1ff490645938b32164a8c6d12527451f568c687d492670c5c1898932a86f05ac1f554359cfa39c42258cd6a867173c18b861ca8630e8479d542f8c7a1212a16c1f3048150ae1958e949de70c7c0ac8ef2a8530c7c864542787724b42a12c67509d21ae25cac071172935166ea8c8b030a3512a11c5dd0d89419626890651bc550860538c90a83f00a4108541d87d60fb4a0dc41706c950663c98fed2185505e0a783b104160c2477054159f760ce27f1c4e91fc5504e33b86b6a8231c447ba540fa0c631b2a06c159064a4442a05c7332231434e18b90d2a81331c469681851b6d4dc69b4940726e21e4c19986f91e21501e1d88e60a80b0e741b45403a3664bbc0af540186120b9a9ffc3131c514ff61908f0ca7f713247f053f984b2041416b8296a7ef17e42ae46038476180a9fac39f06d11f263e492e0a7e73bac81253f18f5a1e8a9f7c2370bce18129f6c03b0072151a9bec51f27d94d4e9a9937ca7db42fc12d843d22024df40aa81b7208511ee33a847a9f0303240544da588663e0262fcc5f1b494fae2218ef4a7d3082c7bc53e788324f962eb93e387720faa9f0c67d20894f7e09c84aaa5334a6429f53dd9ec2194220ac3eb082a0fb29edc25f0c993dde2188f76a7b3166431882e68f77096c3dd53d787221b429eac63d09894f4e1a992e0a7a30fec7c253cf9ed242a29e6c18719193b5e185865309a23b5c34b53cb8be61f027abcf5705a543060a590c0a79348544df4ed78fd23c147e5830b1dad4f1e025804d0ac94e4611d85e7273a4e448b153c58d2a1fa47828fcb1daf134476b53c389a23f8450153c1a0ce3f829dfc237226d4ef6268911891cb08dc47253a789a2194c2e693a6a777060c256859b045d4ee618290c8a76f067c0e947cb8bf21f2a9dac31b21914ece0ac922ca763056490a53af866a36da9d6c0e101f94eae017803308a54ea62ed8542a4570984192912f24554e9e34987e9274b3f2c3d553a3829e4da27bbc51d1eed4e860a784b30e6645229cfc3ff25c117f61a986570a360ebc26785c30f5e3e2c3e08f5b0bfa0f3a9cec20b05d542263309088a737172c3d787070a56088c1a7809707cd4e662258dd08a57172c29547558eaa450a9cbc2d7020a04440a447f98ff20a4a9cac43b0c99450e2679142a7270994015539183060cea2b1c67b0ac543ae2ee911c97d32fac1e38be88f97179c38887ad0f9643ac7ca4f778cda1f722a7c22d1eee153a875c1c521d54e3e2fc86730abd4e360748106a7171a143c687930fba3fb42cc82eea7130e7c1b044b3899e12ca730c14f1dc11ed61b787b50a99347e27293309a37346c68f8e609ee7133c1d78f72a70f053c9c05385847a0cea9c1c7310f224e069b48a06a6170c24104930aa67b4cf40af537f82be03a40bf530b8866053c26783af26163b729bec74d26f215029bdceeb2185105620a8364a6f30e841b05377804e057a72ec30912ed2fb672e83c917d93ca62eb8f288a63133c2984d13a6ea12aa62bcd9d18ae0614689537580e601b4120536f8a364dba9b9c0d1013d3dce7b984b2a6e343949b48f9f0e194dbe2e59106a6db17443e04e5583fe0902635c33318d536ae07792c89a373984224844d1ca9317e62f81851a3531ae693818518d5318e6318daa9a3f33142238cc898c7318c68f536ba6ca41ca9b4c43326cf0ec425a4fd18bca3f42688cc53030a34429b2c06f00da0b7a9b1c943059a25b21f1c4c10986192c2dc830087b70f6c1f185baa6c3147433781c70e3914c632b83530a6212ce21983af096538867208e2106663692298d2010a614d7e9648115020a0a5a9aec59f26b716b41f2434386860d9a9acc1ff05bd180e2f38602a6af05fc068903ca6ab31a46d881851a494d4e0db802aa6a30d0c1b0534f865a0bf202dc05b0ed210329a6c5410a8a) (ReplayFast.packedGroup 6 0x171c1f98fe70c9e18f43608989201253244cd8efd1f633ec44c850098b8e41944cb4a298c7a4312360cfe707e610ac360823b014e18fc18d808d0486316a360c66b0b8e193c31e88d51452171c26b86c09f6313a485a46018cd610ac2e3867f07e63f9c28d863d0c023ec45168a652992296447a8de3076217cc8044fb1885619ac2f2921f014e08be105830b047640bc7d8822ea43f1804335842b0b8e0fcc7f3864f0c7a2354514d06511d65324473460188563f9c90f8a2d11aa100c2f2866b0cc218dc053820b0c02159c1fb8a288c03171c30087cf0e1644da90fc66b0856171c26b921f0d83100c36091e0a43f23d4a83842a9dfb100c8f086c31df91ed633687b48857197c215921f14b510ae32f8a2f14f60fcc7f3863d2992299c50391bb032a100c2748a49093a1224759842b1ba9487e32f866b14f616fc28d88fb140e2246341910687e7197c1f988fb0cbe0fcc5038a7b0bce276c1ff83ad014e0fd43b086c9226d0fce1f98a2d112226e27c6c0d9084d224632789e50bca1e661ff8f848ea33e349cf43f3a43e22447f3866b0cc20fcc26b8751138a0d4c2038ea1280a3ada3a8c4d70ca21fcc36387f11f161ebc27b85c708461d444d784031d723bf427489be8ea30d4c2038f5b29763a6c2b3856908f24fdc4ff43f3a43e19ac2e38fe725c2272426d835313ea4e7c2f283ff075a1d443a787991f9e3d6c2b3856907e62982970c8911fce4b8426d85ab13894b867f3921f112219ac2e3939113e227142f283ff075a0d4c97087510e9e1e647e78f5b0ace15a452a83f387e64fda9c8c5ab1fcd487e448866b0b8e3f9c4ec8a5909b6487c3f88f8b140652ec2d58a64a43f136c328866a912319ac2e3864f09a222444ec835327861e3c3c887af1f161fcc8a6914304361a6a448c66b11221344219866b0ca21fc438887ab277a3b7c2ca88c504724eec7df4fe79462197c53f93911356487c52e84d106363f9a90fd391135618f48628a310cd627741a9865f14fe136c53e85bf20d21fc47c5921ea7b3136c7ad900b0d354e4632f8a7f14fa19ac185902f0fe21fa43fa87111e0a1cfc9c888fca43f4e7c504502b8866132490f48ef91aa279420193ee912313449ee466b8cc223bca7e8661062e542c3f48f051f9628943358a53225a22444cf466b8cc2081ca7e83172a161fa4782902b14e619ac4b3863d281a267c9ce93d9029619fc77a89d10b9a519c4fc502b8cc253f4327902b263353843fd502b9f8627e2335d4fd062e1984a7e8a25205619aca8687e91f962246446889113f2378c9da8a528cd71984a7e864f14e619ac3f490a88cd719ac3308ed90d5217bc4fc502ba9fa1984327899f061640ac539866b263140ae33094fd133e0c2ca8687e91e0a40ac477550d8cc22894a7e864f0c7a41a48c2869713a2297c26894c914a5434e86990a8aa17193c85494fc8b130e6c0fe8588a177065418590ba898f13a426355098f1e1d7488644c78c7e18f418d8159060216e4263550789ae54160ca8fbeaa0717dc8ff5501a43e164411945ab8c7a18dc27285ab23fd53fe233849ca9ab4dd47e247a3a9aa1e8a16ed0c3061208dc16e54fd8cc2197c53854fb86124c5a8e6c7f10f5a4732a7cc435029e12d21eac56914e1084e10983d48ee30ff41d68770a4031eac900914ca06f4fec7e5879d099240da780c1951e0153de11d8fd0a9eb035412554f38116057a946c3a5251953c664a81851a9953be7e394ed9da21feaa75c1a5058953a62f18fc6a9cf0ee4a2754e5834a0742a71c0d1049553867e990a8a9bf052c3dd4f83886a3e0aa65c5d72995537606f86d2a79f4f3c81254db875e1f027bdcf7b2476157aa39c51f28e5513618f944ca22f195c88b4f298d163ca2a5cc68b21fd453632b914ca0d3194c8344f5b8cae3d6a296c5cb0a59420e1d390828fc30c7c0ac83010c7e52e43f051d38596474aa6cc5d70c29535e09486d291e7237c479836f119553563ae90dea9a71724a5d54d189ca534434e948b0c6e16b48ff54d189ca167c2d291ff299f190c25f53f78ce64fdaa66c41907d60f9c8e183b725464892a65c4190c314d6e20c94950a22065c9ad50e78b9e439aa64c4e5216952de03a94b6a69b414c9a654c7834a0762a62c32128850d1e1a392d0a98717649f654bb86a652eaa60c5730a8533762238cdca97f1ca417354bd80da10923e4c3ad0f9152ee1fe92e0a973169434f54b780da109a7b4cf69205518062f284030c0152d61d68fd887ef17e42af93f7038a0dac11983f70ebe1c4aa59cdb5030a31baa58c4e7240552be77593f384160b9a7e8c5c31fa1120e9f98482a95b0e4c14853f3a7e61fea13dc30704f5449e7758f9f224d52ae7338e5f09fa36b2a54d3651e39529e1fd8616a94b100c30254a38bde4db2893d1270969528628d85c90d0a17c410587c0a93f1a1410485c50f814d6e25185d708320e9c1cf935b244915862fa8560a62f41547769316a8ef51dc39750718982130c31e9070a93b05040bb531984a64c62a4dd499028e1452a4cc51525fa145aa4bc0e92691525620c851687e70dac1f95137847244daa49c09b07760faa1aec5db1f320d74015447f8cf211fa08cc13502310d761ae83e4a923029c886548f8ba652363309352a1ff148487f548ba9061a72a43c25305dd006600c9486a1cf)))) (q (q (q (ReplayFast.packedGroup 6 0x19840a58ef5137e52ec4f546619e0a4e7446e44a18cc21a6c04680e513ca135c250469b811a27d2330c4c7011a19ac07285c70cfe146c327863f0cc21abc527899b1452272426d83ad0dea1c8434d87f11d5223aa390c30521551bd633f820511d6519c18b87e90d351abe33084c70cd603942e384d70ca21fc43f98f8b0d8e52ec357899712ea18f40ca914f1f611abe33580e50b8e135c32887f11f1652eca8388c507e6175c072866b09ae19443f986c7098e17dc0ca914f11ce18f431d88dd09d23b9490d4661898e0234072863d143628844c486612a0a2352330c4d9218a26e2263c08d0cd603942e3867f0a360db426383b10cc2194475487f08cc3131c046866b01ca171c32788d5205623aa32fc20b2795131e04680e506da12864fa950511910db626684d1144102361f985f701ca19ac3278637296247fc046836d13e1023633583f301ca52c42e3867f0a36023425084d1220e2352250c6510fd23f2c6f18f8314210d4626884d313710236327866b07e6039431b85f723fe52c4330863f146a0c5c1a889970fb20c6c04688e712c2029c11b810b18a230449ba811a88b7378c268907a86db171c4f289eb1192134411b8207062e43dc34d89af0fe21064912856727350d4650d85c70cfe146c1888351138a136c1d6869b0fe23aa44734351862208242fb85c70bae106430c94cd046a025c11187010e16439447342efa71612d2072c3f30cbe18dc1778a7f01ca540c32f8351135223ec1778a7f145e0fcc31b8a67032a0db45248e0d064a25b4338810b09421df437c818d014e281a1b6c65f06a226a407282ef098e29fa1a8c65f11f6082c34280e507e60bbc53f85f7145e19ac28d863d0c6e47fc5038a670be60d44a3e89db06a6172426a86ae86a30654184872a81cb197c52d80e51352053c47d820b145e10cc9b88a0681cb197c52d83f305de29fc51780e52962299c1a89037140d0d4632f8a5b07e60bbc53f94b114ce23ec5178487140e4fec1a8878f09fe1d7486d43518c7a18dc05393fb0f1e1e4c3ae86f92125039632f88fb07e60bbc53f85f7145e22a445285fb0cd6193c31b8a491c1a0c944b6810b06a2299c7ef8a07014e0394243836d031a1bd4379875d1f3e436c88687ab07f60dac1b789db14ee14642eb85651e7e0664a16436d8d06146c0c8814d13b61724883414d88321462072c0a7021619c421986830a36369486e87790eea1df43ae8f9f0fb61be486d910d26d2039412a818d01860e0c1b6814d001a1d8c2094351821619c421986830a361324244819508b636943ba877d0eee3e7c3b687db0df21e847f091190f9a113c0728255031a140c0a683b306a200340518763081d18b603891c085df197c50382ef14b623ec340936f0cd50bbe32f82ef1352229c45593b48c3b161430d42ef8cbe23ec30e863d0e420bbc52486690d5a1ffc3fd87111dd618b452d947d05d6281c89e92ce8c5b197c1778a490cd21ab43fd8f9f270e28ba177c65f11f628bc1778a5b029e1d54356862d27061f7a3aac65f145e1fec7cf938085df197c30e872111f618f4a3e920f140e299c1778195259d0bbe31682ef1fda200c89047218cbe276c32f866b11f61c84503444f8862113a390c3ad29421ffc890445388660d4c26784528ddb037c09086ec889f122422747158d0217bc1d691908d5f0ff43e4461d8cbe081c47d442b86a61d548a643f388560fcc335865f0d5e28bc5168a1b0bc61c5430e87210b8e27943e090cd0f9d1f064f288d5047623bc7e88a21241e26e230ec9890cd6197c51785c710c6219c32793b90c391c561f986af145a178c335865f145e0c2c852902e8d5f197c3e0871514ce1abc1f9866b140e100c2df8fc30ffe1eb49f788fa8f97122452447c18f821c5433586af0b7e18f43e591e120d240bc4e48ef502b20c2c4cd47cb87e61abc2f190a48f831c54357866b0b7e10ac32f8a5b149e47843f48ed90f811c5621587150cbe296c1f986af0bc619ac7e387fb1fa60c5c81747c188560fcc3a8d12111cd1c561f986af0cd61f043e58715205e1fa476c866b0cc2448474f47158cd61c543a887cb0c7a3b8c0ac830b1df91d462df84db06a61d448344e9f91ba483c2718f63118a0d0c26d83531d3d3bf64c8920f12e93b8e77a93c88f971c542f1866b0b7e193c33490510c3a1fec7e990690f96210442293b5061625d23e5c63d0cd6193c2df85e30cd2187486293148f830fcc35787150cbe1f04524865f20a21ffc388913711f51f0632f866b0cc2483c2718f6313b60d0c1a98ea28e2b1b043fd8fd30cd6197c503885710aa40bc9da830b12fd1b0689088c88d5f280c36087e91db21aba360c42b14b2228444f865f14f619ac81793b506162692357cfc307e518063348ee288570fcc335865f0c9e1804357842b029e463450346af945e27941858fc30e2a40ba300c3f30cd6197c3278601131210ac4d446018c0228bc4f293191f851806340851b085629ec50385bf0bca3f0c1d887ff0ff61f047cf820529be4da2215c5c720ca3b4450187fb29d10fce335863d0c6e3f9c1f9842b0b8e180436089e5140627d4a6489f109a219443f887ad1192179c35787cb13fd1b06300842b032a279426b8fbf11911806335842b0b8e193c3608a2d0c02419452c46018c021b044d28a2907e51b06300866b0856) (ReplayFast.packedGroup 6 0x4bc7ab45c18b821a525b6c3ad13e92d26003899b168f082c47545898e62001c4cd83090fe623ac93693f3126218948548a6708b7175488e42218bde27d210fc1fd03790816133820d0605001e102896308b6162411082cd12622f84102800708b6162411082cb12c60b34498808d052a06b44758237040e477471581f9037a3c3453385cf043e1c043858b468443116c0038589060216cc2d785a711d608dc11082050d1a2d244988b6d26ca39547158be1800e0c042d38317223a299a5b6c68d000e0814110845b11d608dc2c483010b4e16bc2d98b4912622db418b915514cd2db63468007040a088422d88eb046e162418085a70b5e16cc5a48931011a0bf470f8da323d24b8c9af8d96969309b418982d91aca387c6d192e3030631722c4c00708b623ac11b8221040a258c134825b12620b6418982cd1aca387c6d193750302045468c445b91d60c6c498831f14ce19541028963059a434a110c20512c60884533831f08b624c416c8313059a392a22dc00722a908860c888eb1d961f02102c00711d608140c88221064a4544888831f0b11088622d88ea840b081400388eb046e081c441887f16920c7ca149151149e29a42f8912114421ffc3fd84330e0e1c447cf8f75030612d4754817b0b1e025c1104b49800e23ac1038261110621fc5338317169224c4046831b0f764f848a88a3914d217c47ed8d6d0ffe060ca084b4991d608dc1038eef0fe21c445a3d0e513e9081647582050fb2116a2c4ca67126219543e0445b94d217c411b888310fe0fcc5339429149e3f1c51087fb10063e7c39f87ab0676272418990eb12610fce2f88ffb0f821cdc30f8f70840b23ac11b82431b41001e0038159149d001e003831f14ce0c6c4988655060a173c4fa845b1441001e00383f314d2052c102932514ce173c76f8b6d0d0623ac88389f4859f319c6d781851a450816532823d040a24c41899446840b299411e85c50d06444c4758243040a179c7128b49062e299c87589c91ee62882003c15502a20fcc5348683110621fc17b82f305ea0c944b188eb040e08dc0038a65048617141678c3306260c5c4988a67011a43ac4e483af1f4a29842fc86731e464c9c015858903560a543fcc1f522e90b3e0b082cf062624c4205c08d05360a5c0fd90d0859f258c205806d26ca0454167440b9e3a066c70f8137059a343c3fc8930800f0fcc53488eb046e0c944b182f505e605442fd8edf287e299c619816302c2001c78e819b026e4dd4167cd0f1c3e1fe41668930800f173c11b868301624d9406a80d7168e387c7148be1197a389c88382cd059e134c003840a986730cc771907320ea4d948204ee39b2e4b2408a93752081365e694818518d930ce47582371b2e41d46194edf86260c5c498922914cd30ce61980a713e93a7e10382371f490fce1f98a671d960c5c74f4ecb8ca6288274fca670b9e429c74f43f387e61c0418f8f0d14be3b2c498932311d53b2e18f94429d533c3452f81af288624c22a8c5eb0aa13a7e7e189f49b4b1a2c9ca4c518412500236bc2530cfe1b5c3f48694982329a42448a4a9453023401c8037053116260db858892a70efc1dc948c8b133cdc2b285890abd23be2b9909f269a157a458cc651a4206146d647eb8bca487232fc685029e0ec432f872f0f1e1faa455c51b0b9252d481948a9829e0ec478886f31f3e3bac3f5c4b50c663ce23e6c2f71d951f260ca87c1a1523eec7fd47a1814e54247f0477d8d0a51ea3b6c32b1d0d1d8e7ad93a50f511d560d082108e4b175c20c83b907c91c862dc83e48deb38cc2948dec8d83034412046af86160baa34dc4e70d69194626886508d27260424189528cd73f2c8574429a7f610a4a1c466182b2512c3dd459b8616268a263cfc312fd114624484508427166c10940e5840e0b6a046c0e50c9e4c64200808c895f134476f8791226910067e186c087e723ac76c9120811b0fcc04688af116226ac20093b514b910060468a310cd603942e3864f09a21a4c04680e514621fa47e58de314110fce046866b01ca171c327830b07e6100451893c514b912867e386ad0b2e45e2200c0e506161284072830b0cd640bc20087e91db213443a844a1a62e286a200c0e50cd60c2c81787e91e0a3b642e3864f061610042cb8fc688031fdc17385ef0c6612bc4f843f381ca0c2c046866b205e1fa476c83f311fa3f0c46443f381ca19ac185902f0fd23c1404685c70cfe146c327863d04161fac9ce814b1dea2774a338a08811b19ac072808d09420fcc185902f0fd223ac78284a1011a0fcc33580e5098e293c18585c70cfe146c31e820b273a052c77a89c928ce27d21f9c4c70802286c072866b09420c2c81787f30d8e1fa478283f30bee18f431d86611e520814a3e82ea8cc326e426c8f0113c91006072866b0942131c330887510ee09b432789f1061640bc3fa873f032a0ce419d81eb09ae1fcc36387e91e0a141c85d8401080a123c7f8872505a60824787466189420394185866b205e1fa478283f304da193c33090c1061640bc3fa873f032a0ce419d81eb046a135c3f986c70fe23e2c2fb85c729ce513c34d883f108626bc28390bb080210142478ff10e4a082498e82d28d370eac2d285c706a64f641e78567294d198625080e5061619ac81781950fe61b1c26b914f0fe23e2c3f485c70c7a)) (q (ReplayFast.packedGroup 6 0xa3c52c822b09ee08b453a86730bf23f8c50185f3014e15244ec8423075a0ff4455903307ee29bc3ad87610aea1b2411981c50aca0dd401180af156a174416d4549851e29641168a750bf23f8c522822b09ee28b424e914124da24fc875906b14f508b6105822b09ee152450180a7045a07142cb8a450b321de43dc854d093a4504645925f1c3516665018a450cda0dbc1158a2d228211622cbc28f28ba2962116c28f14b2280c05385ed04661c3c3db822d28ba29121fcc13922710a3e47a822b145a1324147859d134a0c7c1fc89d921d624fc121823727fd0fe6516822b09921eac7e5879d07f11636936872926450fe61158f0114050c760ca8efe851f08ac53d84cd0463541447a422b863a29ec147893f0456001c1fc8a5906be08c44d28307262d08c618e8a7b051e24fc3ff870704623c3447a932314dd0c761158a2d000e0fe452c94ed06bd0a3e0468a2d000e0fe452c858d134a0c7497d89d9051e1eaa2c6ca2d000e0fe452c90eb26162762147c791045620041af423184560c7c53d946306bd08ae47a8599000e29f42f089a5046225ac87c828f0456029c501428f800e29f42f089a5046225ac51683f914b207140e38a750ce617e42b28a0306d617cc2c687a109a229ea115ca2d000e08c44b5828f046e08aa147c00707f22964387870d0e3e3e7c7e990210f5624fc4ec808d1de21a6a118c325051d08ae118859704551a6e8308a7a8b33280c2cc80070bc2269453e88f509ce19d41fc8a590d06029c2f98a2d0d361ae4858859f064a29d44b5851d0cde071c354893f244e29ec3298de309a21e3c38895008d53093c32d82cd0e39166600383f90b3229622f0c00707f229642cec8f51406505c2ccc43314590b9618882090be20b922c9c2d91ca1163647a905b14de508c4ec85c907f229641d7851b0d06081c2ce87092646531449f43f98b3229ec1fc8a7d0b1a280c2f784e3148a19a4450889f2852269435487ff0b262f8449f45938d0243ac4ec82090612164ca51459987f229f42c68a030bde138c522866921c650ca2c6c58d02960fe453e8159134a0d7c9bd87fa8b1b0fe453e84c3242a130491685a50b72291431e8a2d13b2280c33494390ff63f4c8348a7b0d3e0c843f0893f17c226921fcc3f9140616b427291ff28ba42c43218677148a29d476784c112d60dbc7d9810b1a750fe6272932d1ec6130c52290b1140629d41be836f11ea280c83f8c7e851f1a9c33b828f0f1e1d742c68a4514061ae435b86cb11ea13942ef8a7514b20dbc05383b107f1163633b855189ce1ae22a0c0ab20e643b21bcc18318e50d7e7e18a02851f29f41af89a5051e0de4272814f14b10de635c8a7c851f0a3c53e435f94fa0d7c0a5828f851e1ae21afc20511ea0d7c8e886bd245629d42d7896b03b2071c181825b127e0b64705435f91ea280c27380a7048608dc62987bf1ac10a3e27384e5148a2964501843526cd0a1e2b98540845f0e5c1bc422d8cda1542111c08d0d1616c41df93da839f10c43348598800f001c4cd81cf14ce416c52f85cb0446272411691f3035e1cbc3d79117144108b60e78a6712620c8496d4223839e299c5a38a4f20b6297c2e58007133617747c390eb0772418444089310c7a47cc0d78ef50e5e05ac3d791ee839f27d447581cf029608b43978711044508b6003899b04161aba111c00727d2266a0e7c223126202340e74223800e266c5a38a4f04460ee44e485cd224623aa111cb47149e1314510863d039e24c4003899b04430944a3c41cf9d96073c0c887c111d5073e003899b062208242e7822d1866073c1108b47149e0ee452f84410b9e001c4cd8311041227d447580a70be608dc1178f7514ca1c342eb87030446025ca0e42219442001c4cd8311044108b65a38a4f000e266c441887f08763d2477a84c513ea13a44e483bd077e29a412f94b90e2a147453041cf9d96001c4cd83111442073c110c9c909b6447c3f485cf000e266c188858d0efa27d20e7c00713360c446198b47149e220c4a981cf00421104321864b0bb6026ca49817b02ee0fb41fd828f250a0a1c1af92b913ea4f3c4b182c511d63eac2f985731f0a29920e7cb47149e1104221842f1472173c003899b0622220c43f802b036e17842ed82210a8e42740e78963023a042c33886d7064e2bb20e7c9f5045a1dec47580af014e073c530866d06de117461381811871073e2fc81cf26111786441887f168e293c2218441005606dc510864b0b9e001c4cd831104121a144e49353291e136c2d38a6521ce447c0d589630fd2073c5b685e114c1254e22084430b4a254a619cb47149e3bec003899b0412220c43f8ef5098213144e483bd077e27d4279825f23ee3c8c4b18a611e1e14742f5947697c347cc7769050968f27d41168791000e2d1c4cd4b498416439480e8edc968f4e8c5104881a23a24c432d8a2090fb026c1f647f78a36171c7d1902e8c4f189ca1c458d8c5e188431486310b191df63be88ea8e7b148428f85848443173c003899b061629a41108a69000e266c5a382e48b13082418882e58fee0b94312918a85cb1aa430f87f6845b08b4398800718a2266a116c731000e266c11682e5218508b62c48a65169217142c48a65000e266c3eb873d0e26220443e88eb04a609442f3823b0c064fbc19d833722c608b41c881e30172) (ReplayFast.packedGroup 6 0x4f402980b101422a7497487bd15351d960418a89016204f49598a9e8107020c05d80b51502418c5a1408381061d940589160810714944bd85210a7a02d40418a6f156602844bd8583157e149428f9311155614a4556854b0a3e14845354ab78096299c7c8887e954f02841a78a210a96227a041c0830f8a25ea537c5210a464b722c1c3a50b050dc619f837092f729bc8cb897a94b32acc7748abc949f452c9474a3987063fc2516c3871fe102865c4930f0141280628f8525166e4c4459946cfa58a1b3a4fdc1ff049127ce1018ff693c701245534883871e10347e6849081432e2444180a092f7030405d8a8e9233115c14840a18142064428c891892a74454194491981423d54003484d808a010c59d47958f2a2e3a3bdc12f16c91d960618ab68c5b2e9c5af8b928c23020c045817c882b09b47ac40a1814210522cdc2031e79105620a8b8888f316a428f85a10a4215fc4a98618882b2b048cb877a81432e242d485b10c92147c2d085210a4a148c31d80a11ea211e479d8367254601dc1ce856b0b361054912884d02e206f414d9241164e45aa2cdc62d171115ae5ce83f11725137e28591c888f314847a88b1707e21842050cb890a3e028426f8479162d137e5c488831712147c29192a3109a24642d886470b66192428f852115da2e4c56a84df14720f0c0b181710f8213145b883010eca15ac2cd8a008ecb27ec188897a8ad700bc1c880b9007e15a42b58fb9024204b45778b8d1722142c3b249198a3e11e45c546178dba4aea050cb89014218444418617109b05b426f4617a862220c1b58ad70c921484292863b0c2e14f4527884d16c61edc596829904ea2462426c521109a2b5c01d87d3073e2e5c51689e28c2f16a42d0861713e528b62248b9893e72e7428f852113fe29a44fc49e182425372482c1370335160e28f85210b0518464418b188b0718442c14761855e28b2050c0a1163a02843b08b888f2b2e8c22b8af48ec30fec3b084de8c5b18b479d47618b66192428f85250c76058c3e0817102da0c045ba8adb2312147c29281c10f2a2cc2050c3fb070602e401f8b890b42028459184df02c605b45638a3929261d8479d479584ee2414188891c8ec300ec28f85250a46018c03b83a1073e00ac0de8b09160a037457e812d089207a436944df8b62147c2d085230ec102862d886470296131426f80a1099a135c4f040a189be13e432385b10296131428f8525014227bc4f98a59122e07040d7930f165d028626f84f909ee16c41fd85a1099228e41f589e70c8e16c40a584c501421f043ca4a398a3e148c1b3479594ca2c6c58f876588ce13b226fc51f0a4628e40a58383017216cc32485a10c7610343b28795162a0c14180869f062e137c0a78980962b02e4040840d0eca1b6404c81870ece1b940a583fb0b6619249878b1506022c4c5bb8a9315d62dbc5b9832b019e04dc0cd917109ce4a145694b158b62147c2d085230ec205c458d917102e62b22576c51f08f12b865cd83f1172129f609b9138938f271c0a7897694c719043238049009a120252bc5b10b4218ec53e4a199432298c51584c914ad29f60b6816f07da29f2566c04721f52ad60a083a309492a9e0738f92952b039c37f4a7d8d3e26da117c5210a4608ba53ac04303c61b3a537c0b501822aba534c56903892996532818103062a92533c5210a4a07cc0ea4a6194c22c42532cae3030e2aa2530cb611619297e5668adc94b3147c29190eb06cd293e5278b8a948b291458b4a4f973a152c59e4a45961a152c5904a3987860d9a516c5210a4a48fa510cb850a522caa501cb2f08962b2a4faca951536112c54149d997662e242948b34939321f459047c38f862d52440c5b30c9222024d2c52d133751bc8f94963874e254a432c5a90b42185430c88650e53080c394495384021cf249fc5a10c761a7210acb0f042a2c4a3bdc77b1e7524c65708aa7030a2bea47ac3a70e7923ae0f98fa8915716a42d086149143143c8f6489f964a14a459c4883873a3cea440d2e5060121fe29085250a7a465243ecb15161521462d885a110f911a6292852308d11f0e567844b16951f062d0863b02e21a7a3dccb3516d609d456f446988d23bea3dbc51f0a4a4c423d0cb6b06622c8a3cbc20904a20cd4a5f90348efb2cc42948b868ef716c428f85a10a460e743b0c3eb06cd1d6e13982751bed1ca61d2873c8e3f169c2d786148e3b0234a24910e8e1f035472a46d78746401c25346c99ec24612357cddb1d7e13fc75b46a989fa13ec759469b846e08f440545e1a7263be22ced455084d16666488d49030a376a2cbceb91d5a0fc464a449f80c6017c24f45758bf219cc9e3454d80be018c25140e58b9e039226ec44901321e5c26e454997be2fcc5f582a903ea0742211c049009a12121fbc851109e00aa1d9c04d08761a2c32690ff0a463e4c035837686bf0ecc25a428f88ae3532118c3331cdd08b607390f48457013495a41c5913e228411584f7051e29640e289a5045a2764a1491e314f628b424e8a4509ae1f0a116c1c5134a0a3c52c822b1142227ca148a7b09b208c20e2c3f7038a29f4115905b14de280c1af87ff045a3e2c51684231f0e2762211c4d529a50fde5168a7b22d21fa476c81c506be29f2116c32128d624fa0e2c8f5038a1cbc388820b1ef2280a0e2c20b0d0a))) (q (q (ReplayFast.packedGroup 6 0xeca60490786a6136c41049019e0a3b64250489f807200ec2ed8546911f38cc1e48be690ff178c7ca4821a1e2402c7734817808227823e1c3b924b1150e2e985428eff0c6c081474b86a606bc6ff46f1808241da316c5d30a8d156e0c38d068207040c99544719aa6455c67f43e99b824e6465843b3825e3322117c67522fd085628d8fa70e0240d20e4c67d011a09646d241c186a63b9a0a9c65d2985040e046825928910156066839724ba0dda029c1952179002e04180a10c8e192428f85250c76002c0298ae302da058c0b88af5158a03e4575844d03922a9405b805515ce2be49888ae51e3e14a4924405580a602e405b8af10b062b9a029c00b010602c4029816d00aa2c6405c916115510156041800b00a605b402a816715f62994292851f262202841a7816d0b06272432481670b6605cc1808b130b4218ec34f852111d607245378a450206268c49a830f14d901560058053010605b40b9851f0a4a2c3c05b8aa90392040c0e082151615014e00580830142014c0b1816b15922c742268055161e02dc8cb8aa880ab020c5898ac901420d3c324851f0a4a18ec98883e916160a6c2388aa880a7002c04186470c9203e40e4862d0c8e192407c8055001600d402980b10b62147c292863b02e21f042628153017202dc117850f07460ecc9888583156e3c7c2ad8187160d156e050834f0a4228644db83c310a23e4c0268a5f009a028406f844d23b6205c5b8827716550ece0c38afe82a719242d981710602191c2d884c501421f040e480530a3e14945518abb01be11340a99311155e492c28789b70786476c52c41538142072455d844d02e22ac43e086490c763c7c1d98aaa80ab002c05085b30c92147c292863b00aa4c441f4855b0de205c43e08f1f0602054c55c8aa315622aac22583b384ee241c188892482a71924005805507d2156c37881710c76149428f93111e3e028405c822f0b06054c5d38ad9165e2dcc5d1852904ee3fa2117c1871605054e292851f262202841d9822f0b06054c56d8acb24862b742238a0e82a702841a7851f0896054c5c98b7116562884924415381be054a378c0830c5b299457d455b8a4a147c98880a1069e18ec041864902c605ac58d8ac916162aa4589829b089611c613b80b912422c642c189c887d3002c05886470c92072483980f880ab020c02a8b0f16362b2406280df163229bc58b815388ae054a02ac00b0b62191c32481630f82131407c81c900aa0fa455c845708e10fa622a80b9016e2d445aa822f08ae2d3202ac05707d211c405c80b716a20ecc02a4471955e2acc238924a87d3191c02b864106d6120402a80b71546037c0a98ab8839300d429285231599054e02b80a10896124a02ac0a1069e2d5456787c316ae037c5288a13099a2832005c153017a156c44783b3045e002c5a68ae716aa115c050834f0b6216841f6876516ad002e447855b076608bc1f48083016202841a7851f0a42160c316800b053e299c78e8ae316362c845228b1708ae28f43db887c801723ac316888f0b06156c1d9822f07d2020c029805700aa02c4050877f1e3a2c6c5868a45162e0cfc22b83730de21d2c00581c88eff18b41f4808301623c74571462d911e156c1f480830efe21fc5338583076608bc3db851f0a42259c4b4895d154e18b23bfc87f14ce29843bf8fc48767190432383b309011dfe43f8a670b0601d409e8feb0f6e08bc410889f0142192428f863b15e62be45628ae515d21dfc8e9489f913e24040858a109203028428f8a0308962b749218529147d227e5b282a1167d2086050851f0a422404501889f22e620845d349018c9218ec14c851f0a4225544ab8901154e2d6a44fc0a10896490c4ae488f8ab60fa40a980bd017e020c05880a10c9218ec58c8af116a22e5c4758b3d1e3a2d8c43f82a1033604f456b87b70532112c59682751201208629489648ab702c41f491c90ab51dfe050834f0a52227c44782a115c9156e0418b2287d3054c04183e90ab6143c2848b1e8ab702fc5cf43e982a602fc320864707d212045378b9e87d3054c05e80830142156c1f4897b13661dfc571850d10421d9457a49b38142148458d8b550a1a160c4758821174645cc1e689bc92f702841a787bd8b6216841f6477f89ee02f4041805300ae028428f85210f7a2c3c58b858311d60cfc22b8a4506e626f451e874906a61dfc24847bd814214344108765175d0fa62ad8153017e02841a785b10b420fa45788b8b172e115c5cb80a117321d961e684471365156e290852306f9054e5428153153e020c54480b10a1a2a6405c8a8120e6156c5434471845e0ece1cb8fea82a711c454b85210a460df42388a97150a020c54480a1069e19042d886490b4218ec2ad8a8702ca0fb454e869f136e054c0ab83b28ab702c40c380ad150111c63b280a1067e2a140418a8900a60d3c54f855b1532031454788eb151a25ec3de84f70a162a744fa8a9b078e115c238497b95062a14050834f0c9218ec0a181450f6e2a4443f89f515160a6413a92468f7b020c3de8a888ab72a7c0418a890eca014c02b80b10a1a156c1e191c9150a2a0c06f80a1069e27d48ed455b950a2a0c06f80a1069e156c4fa8a9b08ae124a3b2ca8501062a243b28457153e2a6c2858083151204f43dec0b103351d96050833f0eca2a6454f80831512) (ReplayFast.packedGroup 6 0x53444568f87060a09f4779882e84fb09f4875881c8a5f14bc3d392128a5f16fc297458b8cae479a2b4c305043914be01880330ad214ba13ec20904a200b4018802f23e61cbc39687070e32089413e861f0b15280e21993aa93c71b9c002400f801e278a4fac00f25c92206007888088d3003c23446d7801e1b5a111c00f044508ae007822a8bc3003c2f047cd801e1f324f0c00f28510d76007835c9393003c99749bd801e51d24d9c00f27c125ee007937c92d3003c9da4965801e347a4aac00f26ad24d60078f169243003c998415d801e057248cc00f200d23be0078ffe84bf003c12f48af801e3e42453c00f2191228e0078f0a913f003c9104899801e3e72449c00f2201223e007913e911b003c8214889801e411243cc00f2079218e0078f968fa7003c3e94759801e1d6242cc00f1da521560078f98909f003c7c94847801e3caa420c00f1e4900ae007802a80f3003c03c4831824e2462416cbf1042e37e21e0c0930781203e0078881101d20ae344945890530c6c14a4827833e4c4487e85d32605207e00783a31fe5206e2fa88ee8c07195c3014723808a1c8a1e2c14307891c7612d871c8f2f0c243cb47f78cfe1fda2c8c5c927a5084e2c882128f6b194c832415b8122056a229c65708a517ae2f587b48857172421545318b9214c22a8c08d1e410016090800486e30e041b8422f89d208ba21bc6750aa10d7e21b835e902b02349fc4813811a433a407c08d217d202e04691e8901302348fb4295811a0a5214dc08d05350a5e04682968cc702343314807811a46b231cc6390c7618f431b82808fd7175ca6647d7811a3c7a13dc25104f51f5632a87d48fa3171490545fd8d0617f23ccd3af1c591dfe20f91b48ef300cc93c40fda4a20282008c00f074e0804801400581be03f2000c3c9000a1b6c04c8001001200423afd26124790a76046829c8e9b0abc8434723818628e222ec43508ba44343ae87788e07360464381871a811bd66a4818719211b3e0c18c1a8d371a6c26684c910d11a6e42e84d710f1152622680df0242476a2a3cbd51b960f246e0454580be01740cd454389f237320adc00f041a056a15ac2b50c990a66046829887ef119c86b43c5a2de066a1ddc2ab05b10d6609c92612352045408d847707dd0bc63af87d684f315e48144245801e4a32114c02d0d9d054e19f838106b1040e0a0931281cb142c253406b857e446c16140698ca6286a033c6551f5901961c483911d3100ee513858d11b100e66dd83351ca100de0038489132100d629e82c4802b008c1dd949315ee0fb2009c5770c25004601983c90712423a007c80f002220c40098207046e1bd418b800f205e2232007c00f0fd21fd4782873f05ce0cdc12682cb1451004e00980390076003c04685450ace1d342e9889f040e08dc37a83170b9e004433f882d1056179c178921d0fa218847e9870301ca0f1434c4013807200ec007874d0ba608dc37a83170b9e004c00a93cf0d2a209c3fa82590e7e2e945144015807200ec007874d0ba6438c37a4013807200ec007808d0a8a159c11b86f5062e179c178921d0fa21894a5740118efe003e0a98065001e00e40348067020602ac01a8249006e159c0088813114621644238955047601ac4494011806a210440781030022179c32a8934802300dc2b3895500ca01a40338249001e02ac08180110026005401c83f711121a6c035c1af014e311201bc067038a00dc0818153114e47348dc403780ce040c0a988131016202432a87ea806b019c0328035007601a403580370492223a01bc03700ce213c11d880880d700dc033884f101208ec032806700d20924033806500d60f0c2138e36806f00dc033880b0bca040c0a988130caa1e6201bc067006e0ffc0e2403780ca019c034824500d60f0c213800f0156040c01a80370a86085c1148bb6806f1744103806500ce01a412285f3075a01ac1e184270206054c01b803916a633046f48b4f04f209dc16d936d0fa21fc43028695114508a601b8035002600e45e08bdb17c609d411485488a87019c032806b0786109c00780ab0072029c623423984724c82081c0671036201c11d806500d2092400780ab102a029c62d4067903e040c45780390076151c2a1806900ce0b8437a88551132004c0e9880f111a171c391882910c6448c41848638cee0c948094855901e0c54490888d205e1fc438393228a8f01a403382e10dea203c2b38547204622322a3c80f0caa019c0088013007200ec03485d31242151c43181d3113218dc31f8b6910520b141608117064a52c4418800709ae1f5237ac8a702a7383c37a869b02a600d401c87019c562f9c10d8dec8deb50fc0a9c321063e20c44078153111a163440f44b1875e132c25846ab8baa17dc30a4603899e481a081c103038a53a408181c5101e08ec3558153111a01940348249007200ec2df87ff0f5a1bd430146ab90aa229a178c03900764fb42a285bd2671085635587008207085442a88a7103e0c8408142159c1e203c11b82070be2215434080390626259433388a70d0e054c2ea888d1132172c2c681af0a4217d410a88311bca379c1d582f10b7525964078855241a1ffc3839323114e054c446495786a63a724aac03900764ea249ac03500764f441f3485590aa218a490c5d31241215686387e91db23f0c42a49218072)) (q (ReplayFast.packedGroup 6 0x2db675b8e3b0bfe3b1a58acc37162a060c0c08c1496d338ec661844d1c652d9682586909697465c574cae9169630b40c28cf696872d0c0bb4b6396be1a440c18c8496c3010c5958be71c66388c6b181e1142d2d2e0c18181183d28366818c3b030e355a3a0c7411ac51b3e5a58a0d0d9e34125afcde11b412ade55b8c92810b021404f4211864e084413194ea96b716842d883e490eb0a5c43a829281f3192432380f896ab097c14b411981ce04625a9cd9d1b620cbc6d44abd80822af25a7c077169d2d46038806d0945161e1d38587169f01cc2514b4da68e4a9a5a5ca0d19e916065ca858109452d1e9968b188f331e647264b43a32e11c2065c20101952cfe15c81d495f745bc404936495af2b5c57d4b3d87320dea1b1c39f06c525461668950811f023c0574b3b9c5e0cd46dc401784d6005c0af4b39a7e2181259bcb39166e334413a8df296732cdc139827119710f561ea8a76966f37bc66382771c852cb60228043007e312a427c021109d2cae0178033005a2efa592c195000d2af60228abc963f07ac0f28cb695f72bec64d812519552c660119376962f0bd43264ae595ca367a032c38300c9213e012815e8e43169c390406b8cee01aa07cc0f9109d2c265818cbf16123312581d1af16052c56612818519e110460608410958f2b1c2084b13830235ca581cb0302012b5e0948ad695cb2b9468a4ac7818a2b1a587c6e90e6a1382586c0330da21b6c1e6927d0012423a585d2ef00552c261978cce960f012c0f9807896072c0c68582771a312c0e13982751a192bfe064890495fb44e46b14ac99b42316c0c28d168e8336840c08d1686b731d46dd81851a6100061e4929500021b6c2b6874106b52a265448ac8876728841d94a8d951a001a56ac0c315a91c661c4871895f704ac094812119f5032e02380ca95ef005c04f4a899512060c0c08c009513326c0c38c0488e311c45444af39b4238ac1988e2295df2bbc75d83871d4d2bbe1c883831d5d2bb60fc81ff05252ba66af8c43030e3422573c55b15912b960c28c5895c732140c28d3e956732cc5598c0a95af04bc0918c9c818f011c063807895ab02d464244119b36104462a45b5873a16d2557c197033201e22dac0d3155d168e2d185b507d52b2e11a8aca959f34846b4818718c92b366bf8dcf030234fa565d04106660cbc6d64ac9980632940c28c98958f02dc61d45758b0e15d403c4395809a0e5403c4ac5830a33ca55ec03f182d2aee06f810c906301044184ab99a9e061464b4ab7830a352a559c18519452ac60c28bc8955f005c9604aad8a4a168432490fd053128b60228a2c955711d408e4aa9828a4a5a553c3c724d5285e1c48a16954b0e2419f871895470ae408a42b59eb2023415a4a9f9c22077c7114a9987c2027a54bc5bb0976500a548d1bf02a52a3e0f793d6936709844d94a8d838a101c20189ae95170ebc7304a8999de354c0c28c2288e311c40c1818118250ad623082b48ab72a1c2ad818118392a1e6ae855b1881253609586d28ecb0f34223876502162532536ca6d150e2fec1e38bf6950f0f241e58ea09503316c6b181871a2d29b674d8bf9079a3ada530cc5b07e238d252fc1e703d637b2416c38900011c06380904f105929668e38e3685db13241764a3d864e1b2a51cc08d0a4219ec8fa42458286035c1224283811a0a0a172c5cf05c928a618a9184892b049c22b8494944304b409881331955286629d8f36941f0fbc91147db81be124a3cbd05303ee1e5a2adc1830ab51dd66fd8e4d04ea336222cc51d0cda1224218836f0fb61dd422c4a0d821234140c081851855230e6de83cd17a5032e0658078915b36b473184ff1cbd22963ce850485db053ca0582ec9137012c0fb8078912f0824a4346919ac635fc2ff8d8c8077249c01d898c8b1f163c31186910959222e0ac8859060521d612e81bc90c302bc056802100de0742429c325250120be6a6879b1cd10b9e128830705cd088e1de82228d87141c3618698839f196c12881ce885b01d4216481d9e6e203478d480fa78e226a406c5730a7d20168bd89370cb628923fbc34506c91e9e26280ed020d1e5e382829504ba07423abc0df24a91d3e01680bd1fe11d1e05f928e8e334a541e4874685d70824a4f872f05d51c5e11e823711851006a1e84008e0b096414a465783f20a52200c8010801187e10485e3047a515c99f45bf8be61fda2c5c1f1276d15a608282988a5f021c04f41cd839a15e480b427b8cb206bc3cb827b288a1c5a295c68329b5144ea5b851284fb108484b421d8636203a10ac215062e087443a88610ca6134450190a1223d087610a83170b9e201444b88610ca63ebc456827d09ca2594437932d0042214c1be880d015e087213ed45d115908761b78c7e842b218444b88a5042a21d40168031006609f429581c5047a171410e883f0856450c44587571e1a1c242b4421d805a00c40198f8720b60c14445821d0e0a162a295c8ad005a00c401985f70a5e20fc8308f87244a532c82d864f060a159c11a888b0a561c1410e452f805a00c4215905b111509f62f4821510ea00b4018803304fa20fc2e8842b2286222c3a78f0d1f6a14ba13ecf87060a09f4297c31f105d085610a85d50bb20714297888a842b534445685e90b7e20fc35185d1005a00c4182831f105e082410a82248b7f) (ReplayFast.packedGroup 6 0xe9c1d1861a8eb30e7c3ac485f81420e341c08b92907b217c43d835310792b5e7f692d8959b06546dc4acb832a375a474cc8d03063612361c5cd09b20ff4361459591d23662257ced1095e1fec2ca8fc68b1f1a642c786968d931b249fd4ac58cd61e7255ec5ef0ba208248f987151fda18a482b437986f235ca55dcf0315d12ade7628eb909fa377a543c5ad0b3e50da532cdd71a8e0614646428398ea34c40c38d7483470a0c0d143738e920dca159c2b329c920b649f882d175d293ea788dde8bf317e41f349fb83da3aea416c469136d026e05f882c802b026c00a43b382520eca24ac385092925ee06a921091c3048455d42878baa0a1a46bc3b728c9234609b8fc4919f0c6c4bd459da0c21672114c0bb045122166488ddb03063622238c32908e121ce47088d111ae1334467469b8d36217c44284d110e523b631b942e807300e471848e9979e085c6c748e191c2132426b88e891c3238426888ec91872d7c34881831e4d1de605f8a4e8bf3416c1cf8ba527e9161e6a68d8b030e32522a3cb3b1c9d14de29b85468b032fa41e583cd1ca515d691d90a3058114de29b88c28ab707e4213442d99aa332c1388cba884f21d40e14409a0b2377a15bcddb04d72f641e68dc480cb40644e8405b958a127402d814104d601940b6949880cb1274135805b0282526402d814109460e7c2fd826b2162161c97e849d167a058494284f722b22db45c3869100fe0192145c5f917c908fe5ca8dda80b7016c09d92fd047e09ac02d813b21ae19dc35a931326b908fe02d813b25fa09ac216805b268a08fc00f80cf013d016e8e5855b074609ac11f805b051642c42fd8b3d232e109c57283c30b0e0f7c15b8ddf03da0304204455b84d608fc02d90b10bf6145c8c791970ae91026204816b18d6377a204c6cf15ce156c5438b15025235ec226877880b708fc06785fb00b627ec11f80cf04d642c42fd805b210647242878eb91d9238f202dc5fb0b0208fc067814502c6472427b850f04d642c42fd8587047e465c13590b1167a2ddc5b68eb900b61134251839f1d4a17fc719405b96ee3ae434880e11c7a016c2ff81eb1cd5016e0178abd15de299475c805b08121b4a52cc16b15e5016e2cb805b083702e40628c5a85173c1c0698516847f0a2c09d8a59047d0a2e562828b04d608fc24e81770a2e106c839949b15ca356c631428b847e05141458b60856f2adc6ee423f958a17ec11f83a316a2109a11fc23f0f7e09ac85885fb0b0e0adc11f8b5120e62b32216c517093908fe15b826b216217ec59e842d027649bc86b931325020aac59582b9165a161c5af8b77025208fc5b1442d84d642c42fd85870aea0ade8ac828b04d60514251839f056e29b42cb89ae817b02f405f8e36881b1ae435d8645225d01965c88b8715c60f2c04c86df0ed201942cb840c87b740748b1426b84d60f6c0b3842d07b6050452cc4a325fa2f4a3acc3a307cd17e6714821b1bd510b6135927707b605045a890730bf610b40b084a3074e2d3c5df45398bf6092229bc3cb078e2f42208cd971b650f6e29b91970bf609ac5e483a7094a14dc93b8689093a15345a78b51253e161c27285090e7a44a436585f90ce605ac5db83c30bb6092c29c83db07ca3ccc2088ad714b21d645b28b0315962da2581cb031612330c66f8b1f0ef12d960d38b6514be22c23accddb196a34246e485491b890f6e1ed909d1e62159229cc5db235614e439083e523662a5c1a587590c992ede5a8826b010a14da5b2c6e7256e2d9258bcb51013d14de1358bb7162e09ac2fd8bc9074e161c25286cb02fe0bcc5ea85870ce617e4290868907ce14dc84e8bc08a6f0f9c2ed853727c6500a5eac50909392f4e1cf83e6979309ac93b849d169e2d442858509177f17ec5e44b1784d617ec5df849d09ca2c649438b1720b62f4c5e0c3a721312c5e24e850b04d62efc2fd842d0d122c5c3588bd5074e11e45e0808d23662d2c404832697ab09ac5e9c49d0bf610b45a89073169e142c93b8bc9849615d25e0c32302fd2c5e24e8b1704d52efe24e850b04d605fc1798b17962e2ede5a89072962f142c5db826a95731ac458b457596be2ae456485ff0ae92ede93b835a976b02d405d8bbc96cb31f40c28d38969712e499e4ae3817e031405c8bb48aeb2b8c6e7426b8aea1274285850904d64a140a084a3073e2d2c1f34345868a11125b0d31307cd09ae2ba849d0a1614245b09197169e17eca71809d16961bfc09d826b074e2d921edd30f07b52e961f385dd20b60fac1db836496c31274285817694cb04840958d20847f299411f833517de396450b8d6894cb2d84704493194ca24c25d1c32302f12b1e6a78d170bfe34fa208c411158d2e6e1508e50958b17ec2c04a0d941a2e6c0c18ac4973730a40c08c18972b0ccc74046b38d6616ea5c8cc851afe061c69f46f58dea3622579cacb15e52b365af869103022b343a085ff1a9d15d62fd8b910aea05045ca84a2970b2e146dd4b918aea050494e849d0a1617ec2168b6517132d440564b8797ce2ffc2ff8bf8970b42546ba4b7796ee330a2bac5fb0aea12745a7850b29c605da2bac5fb085a12742858b51169e17ec0bb919716ca0e9c2ba813b15d12d965af8b6316ca17fc82444a58a1646f2216c3a30a1210b42524b7799d617fc6704b71830631d25b7c14f2135))))) (q (q (q (ReplayFast.packedGroup 6 0x22bc21086410a121ad432383a306ee4bf43db8b07090a1bec7ac821d11d50dde32086490a4214940a0813b0f6e00d453386fa801f16c42d085210a4616cc1bb85b30a121904050834f0c8e2b442268adf02824bf42428851001d16ce28485b10c8e12fc2d9477b8ec251ca3b2c5210a3e15fc04a896310c91d86290851f00ca273c53489d48b07160c2d485a10c262ebc050834f16b611a42d9c0fd28e5160e04a85a90a3e168429089630c3215fa240caf9030a2afa14cc447053103f628f852107aa469c07e84db09a2270a14cc3c7137102562d485a10a42149428a85190f7209f420c841f012a139c14c9285090224c40b481670b061854a42853d232a1e843b244819e06219214cc0950a3211a43dc85a90c92147c2d08525175e0a6444085830c2a4c442d942998a321ee420c885b143a19042d486b70a2a139c5378a2b0c92147c2d085210a4a0c144358615109a3c0c3db853d166612043cd8299100a284450d89b921ee28ba240c0a10066002c4988ff1161a05ac3738a83235e2a1204ac51908d21ee428a8a6f0c8216a432386490b421d8427a8481026a08b47ac891905aa02542c1829503f2185204ac16902e6025443245838b061ca457947618a3211a43dc851514de190432384f508aa12045d7885b143a17ec51585a90b4221ac30a884d0f6e02840198b2317522ecc3bd8083188e1d845ac486b8b0621923dcc0a1175e24e456846fb814200cc5918bb3168a1ee4041886b071a1bec53a477b8ef60284019834f16462dac5d989d90106319c2b848af81b20e8c4574ad3840630ba568d1a728e523ae1958b808b670a6c47540958b6216cc0078f03012920e6531804d0092028428f883b107a20e43ca4a93878e2e7a484c0a10a3e24247f48ad29273111c5d4476581422dcc5758a930eca2dd2418c4471061216e42d80a092130284594852916f123ae2d0863b0d3e02841a7851f16fa2b7c59a89d9121209dc49c486b825204bc568484d91d6213242dc447089a2b6241dc0a10a3e20ec42d835310d528ae5c680a0921b0c5c486477b96221dec58d4a1da49e495a4f3ca1d13ce28ac2f58a12986307f414a4b11826604c4588481d811a012c40e825f052921b62a5886c8e7b018c030873c83ef07dc1624c17908e0ff45f44c0f8bee3232047c5f70bae42e40474c01982e262a423c84713d52a7e6008a9e8d671a3417b86b2811f023c2dd4ae795ce303c618818719f5303e0c18181181d326e94c9454973738645cd8d30941b1b3c58a83c7141932667408e7d09f239e2649d3d50d39323630d91d50c312e361c0838b17191f0ea0d87c298ff13b497384f098e719f416243779e5a0dda2ffc5ff1d6528b60f18a2c98df4d0c03b8f8c98cf079c0f78e0498bb390469182a11c2531665da894d17b117fe2ff8ec298ab3554718427984f20742625c5a7203d09e613c81d8988f13eca564c45826604ac6694c41847a0712619cc33124525464a8891a9877037c3784a218bfe104a1d9c3b31442369c095812f195d30e666982751be930de73d84571a4d30ce166895898530b344ae4225835e172c1124c2785b2391259cc23d0b8a2ce2612c4071671308e7fc8edb24192ce659c8506914b19ac45248478912279225acad727e50b2621a84b485870b241619241108d308628e85ed0a55195632a8928983b17b487943eb8832175c1f54c1b925e0b344b04c199d8a33a42268ea294f7096414c43d587aa29ea60bc48312b530563c887f32275304e2e786948c3b187430c4c11859a093c9b04267841a099c0d54c0b8b4a16b43094c058bfe3aba589cb131b71300e80685d5048530060f081eb1c1125365da80b3188502de0f580b712992ffe0468bd128fd227e44f84c4969736a465882751b251f2e3e58a2e884f03dc5a5427f884e09fc0e142bf83f60afa5fdc1fb03752fe65f484d9177d2fa65f489be97ef248c244892897e70a24170457b8afa15ec03c4bbb977636d2434c39d2165212606b8f1c907320e4434883909aa21225f5c259052d20e626b84d910712f5e8d8802325512c4e5eb8b1319dd2fa624489b88d531aa46d74231846238c25f2ce83066638f25ebc1811a5d2eee6b7818318dd2ac65eb8ab117752f8e6398d2f030a36e25f0c0e900550d9e1b4836700ee499a5efc44d19c52f6e05d80b517712f5606f94d697a71954329892697a302348fa4bcf81a602125e4c8d5091223725e0c39d072e0d323aac1b30529021e2dd80870ea92efe4ed84d5145d2d8e5d78ba909f62c8a566cacd000d12d62f18f8f09692b365668bbe89fb13f45b14acd914e2b325dfc4ef16752ede6dc8e8d09f63a425cacc11142a2e462448a30959b13cc1958acc8b83194c2e046af8612262a2a1c5430d5d2cee59d8ec48b13173c2c44b6396c6375a20bc41d082e01e25b2c07529792d8e75a84ff1d792d8674784fb1b751aa6710832f1b31150e3548dd509f2373a27ec4fd0a86374a27ec4fb09fa3ac25afc0d30a5d2cee6ef84fb1d81131e76c8901098d2cae2d285ad0c311ee6050834f166a2d143dc89d924b52c7e1f086188c3b17d443d861c96172c2c50d84cb13712c2e26484d5138911e62d485a108f2184a584c14709552c0e6a393cd1b092a660698a9895df213c58c80ef16152b9e6768c21030a3542572c5cf21352b8e1d192ea90f7) (q (ReplayFast.packedGroup 6 0x8f486187d1066e181419d81e7072204bc11441cf922626fc18381cf137110e608e80f10f7108ce184830c831f10cc45240c1876217cc053912d0416053c5a488a90e5e1cc477080c10e221d7437b84390466524486d818f03be0e0c09186f0861b06549c242ed8412094418682ec905b17d42b98f7a9057172c0d7872f0ace1c1c77b86aa904f133418590670959203e2f28fa687bb148c16c43d787ba0f5c23c4809a4de293a3efc07d00791f0631f82c08f7b023499447b9845a485c14b47b7a6ea4c449ac82948f43174c2bd86128f2b1614309477d861a2af23bdc9771362505c46347658636204a3b0c23d11c91d7e10587df0c6214aa3a4cc371ce51cf697a8a4e8e530b140a4889a8d67053c78a400b80161aca303c00b0c0d023e005808e8df7002c7c046b58016300a13fc00b04fd0aee00582ba8d37002c5ff464d80162d7a324c00b17a1021e00580868c8f002c577464180162a6231dc00b163d068e00581a28c5b002c944461f80162bea15ac00b056917860058a968b77002c507452f801614ba2d9c00b0ebd0d6600583588b63002c41541c9801607222d4c00b0bc116860058da48b3b002ca014583801651c22bfc00b25dd15ae0058f288a53002c9714525801646ca291c00b25050a0600582808a43002c91743ef80160fba28fc00b247912d6005912a893f002c4044485801645721f0c00b07c102a600580a881d7002c075448180163d4a236c00b08d91196005846488f3002c2dd446980161932211c08d036e18b21f6c5a70b5e184a1eac11d0236007c03680aa8737002c3448ab8871b447c89d89b886f33ecc1ad437786f236e21b9c00b05760ca21b8c39b0f1100f61c4803c86db30a449442799e9a09e2115c391144108762f884b483d3227c7ea41d589ee2e5208fc097129903e6184861e8143142457140018712000204ac08d119d01ae0178a1680670e8c2ce400f8d9601aa005c00f00c6017c01984a70066003c00580a1069e16c428f85a10c76108c04a869f0f8205bc0b283ed10b63bec422883d0996217204ac00f084600cc00580a1069e20e434d87bd02c63bea019c00f0e7a0134023800b0b5216c4323851f0b42148401980950a16143c5d784bf0a4624fc3098ac107aa1d8457084d31095025627b800f090a0872007c00b01420d3c2d885a1001e2ebc04a87c107da047a04ac00b012a0514007925308d22ebc00780a1069e2d6c4db4095975e003c00580a1069e16c42d08469012a03e207ecb0b000d03e607c8baf10b6003c1b640f988d22ebc007800b01420d3c52b40958f82001c1f68b0a810704dc8f5400f801602842d485a100662ebc0078baf006611a400580a10b4218ec041809501f2111c42d8a9b02de05841e6869f11020dc207cc033014207544dc40958ace002c0cb80330c92147c29287c102da05c407e885b11564c443eb84ab164e248a041cbaf0142020c5d38447001603e41e38b9d0a1a2ec2041cbaf006611a400580a10a3e148431d857f28aa02540f4822b02de05844408083088e0dc65828b73138e0c2c268897284572ebc04a81e910b603e20f4c0a103ab0f3455040f9806626e204acbaf0066002c234863b0a42147c2bf9455014219240b6816302e2216c4408083078e2e7c3948b7d052e2432041c971137626d4185814f160100f61e480bf252a40142094033801602841a78b5b0a1e10643dc400f8a1e003c3098a930ef5003e290851f0afe002c28783a708f1002e050834f0a3e1484292808300c2012c026873d001629145908887037a21f2005c0830e7a017c0308063001e02841a785a10a4a00cc003800b09f643f4253873d009a012c050851f0a422cbc8b98529110d002e041800f0846002c22a849e8067020c39e8049008e1202005c73d009a217c024800b009600f4050803315ea2d045c78bad0246078c19f854b06e61b32041c00f01420d3c1bb809516b60e8c926809501420d3c428837716b60e8c3de83c30106003c2d085250c76075487084a70ace43f40a3813b155a03e44fa816b0d3e2c9c486890883ab028487084a711ea04ec56e8af90a922ec47748b92823f160c0034083963a020c1bb800f0142127493d90e108aa23d4003811f00f208ac1d18b8f17322eac022833f29fe2bd409181d5008a02845d6838d00660d3c1fe83c906e22a743a486cd03da07a45008b57104e2cc20eac0a1175a2c74041834f0b42149487e80a1071a00cc1a7877d16620d5c0f4908c823f028447a8bad071a00cc2908525023e05040a3813b15b62d9c57a80df03de1bc414f82a103aa2d021b6ca2f06da15aa2c1c469161515ae2348a1a86ef003c5b18006812b20b4007c6410c8e003c04a84850a120dda291c73d1761121627b80a10a3e18ec21184850832211443384db06a6515444a448588461cf4026804b0092028432085a9140212148d3844722e6203a242c85f001602840198ba715f220c45c9442394c61cf4026804b009214845d68b41171e1e544364095801e1cf42d485a10c2602521bbc4230a990876050834f16b61cf4026885f0092002c025803314c620ec3ca8845078e28045cb8b8b10622bc204ac00f01420d3c5ad8049008e2ebc04a8761078e45da04ac047009a02841a78b5b0e7a2e7455f83c70ad620da007c93f0eca160c04a8baf001e29bc2d085a90c2a) (ReplayFast.packedGroup 6 0x2a7c099804302110266059802d013104260168137000224148f580b1019238dc62d8099a0364afa004c0e7021100060008d170012026471c812d1986039c0998e2302134b2471840999c6200240008d1723be0264942879b198604ac71140998012000468b8b5d08d61184234808d1eb2330c09583bb1c45002613f80090aa901ee8cb8be6801338f40008d170012330c13f81611ac6121c71d84f7250a143422a81b91c6e0e3c0b6849117ce1e041e580bd2589002613f8e3d0002345c03d81391c76112401784f716ba14341ac8e37071e04246b1917101c24994371800908aa2f9c911811b004a0abc704804301321b4c53a81dd1c7e201c6f641098a1a38dc71d84490566042203dce3b0892388c03d91711ac6049c13f42b3a462106a093c10104e6059471541098002345c53e8455026e03bc71d84f70a1a4b2c71b923114c2220c1e582a680f709fc711807b17ce38ec22484f70dd21e1c1aa8e3f0dce1bf40008d17026e033c0848127074a23bc44d81db03fa38246f6804304ea496c92285271c660f7c98241278212000468b81371c4601ec5f38e3b089213dc374878706aa38fc373802f16ba38dc1c7835f08aa488c08d9197034e3fc454f8a5f05720a7415e8480821301ec5f382b31c6e02668cb841a80f7002404582b31b41002637487870dce1b742438e3b0002345c27b8e370a320e3c1e5813706be1d1c22a8afc800309fc15983951986000405e8590800313dc15984ff1c76147c71c8395198638dc6b180011c6a00240b68be700fe026436d8783092900261e5859080030acc27f8e3b1c6e04240008a81232e4a845f3807b2525000627b82b309fe38ec28f8e39072a330c00080091c6638dc1c781270db61e0c24881b92139002671b838f024e042422392e9092200245408781232e1b645f380bd24f9000671b838f024e358c22a84571c6a05b45f380bd00fe0f2c04c86df0ed242742098e33088e1c64000833d253638fa2c8c16d17cd0e5671d859f09fe358c71d812101c60acc71b84f701fe1b9c36e851f1c720e3c528845508ae38d484e8e33078e1d1c5f380cf232e106c2c8839489ff13fc2e2c161198513fe71d82b31c6e48c462d85c50242037c27f45c582c2330c71d859f8892155671c851f8a1638f227fc2a705eb469495f42b38a1a38f2153c16317cd06e671d8e39088e38cc71c8b5d0116368409e82a71a2e039c1168f451eb219240b7846f087a1444718839d11de4b241b281b90e090a9e0458da102c2358c09e8e3b08aa042409380e3150238f471884e7054e42e495091971c6e007c03d8be7020e02f41e587bb01320ca436d829f0ddd0a9e286827f811636820d1c2a920a5022e0458191159241fc3a0412988c64272045ce3d032a167c71c808b08aa11bc23b84751c6a1554661802f04fe0e14022812903460a442248e3a84ff02ec05a8be7232e316a0d1c08b08de11dc27f8d630aaa0a9c5ae81db0b8a388c54f81ef14be067c71f829d0a3e11a40888f4f0bd60bd415985e1034614d413f45eb832200e22e2c2a716ba04e41ac874d011a38240f1927f1c7d15565ae85c489ff167c04584751c6a11dc2378455054e2d7471892c90aaa13fc66185c5845a19247ac44ff8306316c71c85c509fe17aa2e2ce39025217142f5d0631c6d155671181db153e07bc52f819f167e0ae471f855521211716061802f070a0114963408b811638dc831859f1c72022c71b85eb250a0a9c08b8139198604740d38c5b016a38c415c8a9f032a17122f5c38b070a38cc71a8341233d171601781291c7611247f2408b9c62167c71c838f01860a9c08b81391c464a14661802f00da01cc08e812903220ae47048a9f00863fc4373808b18b6060c6b18a590186330c01786d10db62f9c2e0d2bf1c75022e6618129015600840458d63044e4eb46f6826d03750a9e07782a68b3f38f493b86ff054f358c00f8183015e316a094cb5d026204bc09181291c72388c68b8cc3045a039c94282b1054e18e423084688b23017c0398075155d0e5609080df102e03fc0ed86e9072a1e1c5118e328adb13c459d455d832222c419884108907120c4df800d0cd2276c356830b0ff63f4c8c289b88907157424187fb129e3bac2b681c9122649b4462456d861227142ae87fb1dd641522aecfc3135d153e2e787b489171b3c179935487b73d643238176866f19bc19b43b59346260c4c285eb12f10dd6068921086bf112424843378bda071c2a742c9989e0a8460f4257838e387212ad0e507621e2c386422989ca2c64273837483270f6c9f940f986161702032cf670b21003600680f9129e098407c9341137e19a41148f7f0ffe1eb4383887f0ace019433d8193011a244c4e893231189064e18f86870d3e167c2d387e1060205442ae914508d100364df822901f24d04006842f086210d40c989cb1225064e12d944d136900364df866904523dfc40086f70ff63e7c3fe87770ffe1eb42f180f90d0217144e58913047a21fc302839113a226e48a3884513c245540a5825704aa2714421883f13a226e4164835f0ada43740c483b5001a122c0c986cc845303e40e7c1c5063e50fa07cc975039e03e488e85d5038903e64ba8229137e19a47bf88030e7e1fec77587ff0f5a1c1c42180f8845326fc3348f7f0ffe1eb443f40f98bc61714184820901f2))) (q (q (ReplayFast.packedGroup 6 0x24bc27281590986214c85885cf0756240c49e8e9f1169054e08f8153263e22d4481819d23ba06c449486710216246c053845d06d60dbc976893c8363240c45a84e7216224f40ec8256833b22d408f819d09ce41fc7f7891a833b052c4948435116a081c11b82551235054e182811f0d1a0f440a99153116a08dc000824326ea17dca58811b0a5224a457481270332244c12082012449054e182811f07a20bcc21b86cb125224f4093891312361f8c1b78e88824f417c2698c14823f22d4003811f024e250c4a2819507e5049e4a2882313c2508c49789230802244a08fc0071046047c4f0831f284624bc786892312262c2c49b85c90c0607140ca81238bce08ec612411f823e048c092c2370001048e00381951e063edc621411f823e071411d8ffd0001047e0038943023e1a341e885f70fb21bec09184e9125e246c26694208247240c494915b02163edc60f411f832a214c8dd8903038a480c494810b1bbe456c6a6410d899a038e0a78f130f8e1fa43f640c9925242f4491407b9fda200c03d408b8b9e0c5c04587e91db201ea045c0670d2901ee89088b480c7370c63d81851a6d01860a784b10e66225a02fd34f0651017610483af029e0c24545862f05d501366dd8b711ae9012e067819a8093432c8ad867507dd006607790ca802f146428b8465253d002600c8017001231b40248ae906b60bcc419401b870a498a00cc08b18ca017478e804d190200246368165185a012460f816f181a324400c8c94802f0024636804d1902012460f801702de05946068c91185a32542a2801989ee14342858c8519160e0c22b9264802f0124171808b18ca017c02e806100c62ba4527835b002e12e416f808b18ca017c0308ac3055a19241704009862e0024621801902da30340248c1f003653146488163009a320402f805d00c2018c57b83c30a9231f42da8309106a1eec1208c4b003b411c000401b8012310c00c816d181a0c140458c6500be017400d806100c62fec57b8c491f0e09dc18b8824803300745de808b18ca0064144821b1891006600c801d977a0c140458c65009a32040258c4f00be006c606821b189201ec00e8d01037e3c3464b854b1daa158c40c83151139007600e806306ca30340248c1f04da001437387430096313c10d8c4902420024621804d190201840d385270a76325c0f1854b070e1d3c2b780010bf653d203dc049183e2ef410d8c49009a320402e801b00c231f41c0833f00f609b404680050dce08643a281bd0002149c1ab824b0792203429f8f2f190901ee10d8c491a0231f40248c1f0242037c0268c810a4e01ec04cca9101fd002604c80091892018400d81ba801302640248c1f02460134640804b189e017c030803103ba038c63e80c90032303400486e70b6a1c8c64240e38192038c60680990031038e0248c1f009a320402f805d00c2018c57b83c3021902660268c810092307c02f805d00c2018c04c8c0d01c62ed456a85b515ee0f0c63e810d8a923242071c26d0092307c04c8c0d000a1b9c3a2802f02460134640804b189e00745168c9701c631248d18c7d021a149c03d8152821b006c03081bc81c709b40248c1f0132303400286e70dfa00bc091804d1902012c627805f00c2069c0ee819d043606c43918ff1177a149c642838125e231f204cc08b18ca0a2462480990193086c5de4099809206440b38ae88117012c0248c1f0592049c0dc808b01323032045c217177a00b40268c8100be0074030810d1886047c045838707020e0c1c28c9718fa321464591a3189203243bf93068117049c0258049189e307c092808b01c60cc4616816918d904365de8127009601241648c4f03c2307c092805f034e05bc0b08c6d185a038c64a810d0dd60cbc0008fc50a1a142c6428c8b071e476210bc16d02e6085c62141b98036018413681b903763122113c32f0001085e1988c6c8373012413a8271181a31b40b7813d82d22ba2093c049183e01346408457191611542a640c980ba018410b82490001026637688e08117078415086f080f71134648400984ee0012000c0990002022c6d0807b00122a04064813d033501ee0458da100120264540807b1986022c6d080090132358c54080c90002472471d8e3922e21b9c83186dd252238da04cce3d1c7602640938e35011636840048d170002058466181b91c6e0e0c1138c5b251638e422b844909f22942113ce3b011636840048d1702c2330c0b18be7037238dc090809900020bd422490d51c7106e60458da102c2330c71d8099024e38d40048d17114238e41c284570892124a04cc08b01323682093c08b1b4202640458da1054e38ec0458da12462316c0b08cc30372112471c8463024d06e60458da10012345c090800101fe0bd43738e370dba035c1cb92f32575049e0458da100022aa45b44109819e4722058c28508d102660048d1701c6037c2e28d6280130024661813700022bfc0d38c5b1c62241495e91eb019e45b471b8be71c4604ac0588d631ed638ec15c8a9f013249ec71c40b1826e000457f890523d638dc62d80cf17ce02c436d85c0816300246618e3100024af48b68e230256241409b91eb1c6e02c457f81a7005e1b94547822723424eb471f8ded04da2da429d9268801300247118b5d01ce04dc7189223045a3d140b682b505722f9c71c8e3b1c12) (ReplayFast.packedGroup 6 0x1e043c280030dc63fc4168810088a70aec193430f861e289a132c67b04ca11a2032c4cf00ca3f82215cfc31eba4efa0c2cbcb177a06145ec42ef84120c248c942b38762053c32f862f0c4218a431882ee8477029c11d85e508060acc3e7870b1f9e3dbc872435385660d4c3e743e59276416c4a3428994e6416c53f42259342416c4d6409782fa114c144852b012e10642eb83e5013a2cac1238c0a812f0a240be830f0a560d3c2158f87060a175c36280970a361a0c112891f121e0ec42e58209117217cc11b9186844b3e1c1828ee70f661c24991822504122302215c53109a2251c77387b30e1210aa298c531128e153c48f45318a36208450588ff0b962242295c17d08a60a2429387ea88a7001c1878453095213c45658527257a070c70181af00f5114e264800688574c8c47f43538d060ec440743198e6e08ca187c52704260c644c68927061e171c128865916dd0c6649381cf14660c644f483b111b2081c2df421386a628ca0bec9dd0a4e05f401d8213079f06bc900417d93ba084c0be81cf1466134c87887f10e0e4c8c46c417d8426241c0d781c10a6210ac3d887b30296025c3b9870908a64c8c07d88ff063e05f21a9c1cf0075084e48a85c9124e133c1a983af0a361eac3b192010f1e1e442b38f8b0fe60f3c1fd82130a5617f42ef89410b8219444a345c18baa184a2dac99b038116ae0e581aa8b530cb47a3459f8a5207120e7c529039d166e56b91f28b2303549a185188b1f518429281788af7132c003456f8baa1ad4054861883c7473c0f1849f1ec9158e266858e8aab0aa438244b5a6fe05ea045c19501150afe5b291ea83e307c415f436584c212d4162819f06c9153626484d512210ac612c808d250a18b415882968a973c0450445498cfa19222a2c489146900de27b80368a7f03ac083453ba96e1462294c5fb047a0f6a009c5f5083e004a16dc3bd0989064e1d680a70be6082c34282370ba24efc0c9870d0c620b6a28fcc4b048a1c7a281c3d719190f6e1218000819b16bc2d380a9819a02a210ec251060e0872004c00907b5140600487a0848b002412244ff801215ea0f4c00903d112c60048acc892b0024323449380122d52248c009155d121e004888a890300244f9446b8012207a008c00900211186004859a88bb002436b442380122592111c0090445107600485a8883700244b44417801227821aec00906b9104e00489c887ff00244de43f5801226ca04ac00901290fce004893487c3002449043d78012246212fc00904bd0f4600488a68777002445143ab801222621cac00911250e1e004888e86df0024446436b801222221b2c00910c50d5e00487d2867f002442c43158012215217fc0091e7900ae004802a80f3002403c42f189da002418d871c84f300243e6856a83fb0f8427e415d976e001a0adc31b0012096c0ad815d25ce17dc33a808d11261a249ba920308da44c418a93590aca1e5c9fb415b801217dc898825b011a175c34486150c320e9420e815b240619d444485b1112611b423c863b07ae10f42bf8863084607f440e82950aca3cd20fec009040643442cd817e82b700242fb94cb0bae185430c83a504f23f0470686cb05fe1f9432191c503fa0a3446b815b18fd09e62fb94cb0bae185430c825b22620234344827908d21ac417881fd0406434419ecb3b000d07f6004825b052e0a540fe8105082d0bc60f18ab5052d09e600485f72996190c7ef889909d90576004825b0bee44c42eb815d23ba0c0413c93750f6e16e49ac8285052a07e41208417246a4ab4309415d80120bc412d808d0bae17dc34482f702ba11e41db83150ce63c8c2928444862b1a242fb85d705ee11e41db857f04b644c400485d726ea4d6414b829501d207e40158241082e06dc038879485e3096c2fb91311c1a1b2c17f87e52472190c04880090f6e4dd4844935906f60a5c46b8be085d717dc23c42e7958a1402147cec1051e3ab216fcbe51bbd0b4e9b18c3309a2306a166c6c70a050b2611e8000856b134c3594047840e3082004c8571022011c053800885671794a5242ad876218943198826854f05eca4b817e8513090c47c8000850b15cc9c7427f859a01ea138c23711b5034e069809e806f00dc4c44257a30a001a124cf690d2d085e1738f0f05a5078e8e792a683bb196c7bb41bf89ca130c26085ad0c8647fa0dcc5f70ad5067605394f705e206720d8c7a31e0106762f283ad07fe0fd20a9c4df1d1d048e116817c8193100c2f28b388117170c091407b8192250c1e889230116242c3518305041201ec4978433280e246a03dc0c912860f44351869d0c7a0c1403d894502a6248c49b808b121616aca2e80071252246c0ca877112263bd445a814b0e5501ee0a9893700f6244c2e4808b1216146c064894307a21a8c18282090e2a246a03dc07b0116242c06489431f0e4184182863d20aa430ca3e892e82a7032482d89428193022c48580c9128a246c08fc5ef0b110326064811f125e1394a2e932d216224a41be891b1fba24f2064c08b12160c2c00380c90296054c7f687f503390326045890b0616001c064894512021fa40ced1851245032600381950116242c185811f125e514406441538116242c9ce88b4823f022c485830b029e1f1c3f491331f423c4a045c3d10d8a250c08f808b1289047e08f867f02a6)) (q (ReplayFast.packedGroup 6 0x2861d686850416437c2f98fd8813317341d782b480fb0c240c9406b847a09c202fc5a706bd0126344804880b316dc06640578f864f92027cce704e6399a008c01107761442018c6370f8100be08a811b087e03c42d840279c2e34b41508e4c8007009c00180bb1b65000e01380031a5200bc63680b3030e017c5f8402fa32e009c5f880bf00d5009e0028027193200c40018411009e39d41cb802709ee035c21283c3005e00c463680031a52014466b80df024203fc0c386e71ada1b7495d8098809f00bc0028e7d000634a422b838500a21f6c66b4031804e00140018d2922b236cc70392f5009d009e0188051000a015c0138e7c80af001473e80031a52014466b80df02422dfc52880ff071e0e2c1c9838506821b8473c8e711d0a39d429986eb0aa6238414f82d11c2a0a8472580a9048a1042018c0051cfa000c694805119ae037c090804108aa115c73a802f01fe1b9c018924500ad00c60018d2900a2335c06f8121005e03fc3748787000a39f402c8496805f001473e8051004f067c66b4005804e02846d980bb09ee000c694805119ae04840178041082206046b68e6f1d0601f483a8e7900023a0405b80b9066a1b447f88bd51c961d9c373844d028e0014738826d073e00c49528df91d0a07ec11580c707962fc205cc0a11b66000c69481811ada01f473c8e8307060e2473a81291ce102de0ef81eb03ca385472581a31bf10286013850b1d0502660b18bf0804f028404c8e79000634a40288cd701be048401380b72462058c6368bf105ea3a0205bc027000641fc2084027800634a46b68027030236ca050c0a1164a36ca050c05119ae3a042268e71073e47c204cc0991ada000c6948187281d0266450807d80064bd4208405180a20584013cd6d000634a40c3802680d7418c73c405f82c635b202bd09d1ce101466d980031a5201446d9800302f603a4208907500020cd472591d70e0101460b3804f830235b2001c0031d05009e8ac8c6c8007000c02f8e4b00fa35b4013850b08ce2a5437f8cd70256413473a804524ea39e4028804f02122fc2028ce4b03c207ac0f781e71c2a38ac74282cb1bf1013e0358aa91ce1009e0018051004e2fc405f8056804f0144013804f1ce9009e0018137232e4b2c636802701720b1a027c04f1ce2000c02f8e4b00fa05b46b68cd71cfa3a040998aa700af015c73c404f8006017c725807d00a205b46b68cd701c239f47408449009e38ac8b886e90f0e04dc02b8e79193202e41aa8c6d1d0a0e8406540578a1a020a027ccd7009e015c05b8c6d0c224a82028ce7d000601445f8816d1d02335c224807d1ada335c070805f1c9604cc0508e75008a0e1436981eb03ce03947158df91ce2156c2938098814301f46b680e10006033c02f8e4b026604dc8cb8391034e1b4c0ed81ef10823a12028c05f1c9639f4099807d1ada000c09b80511cea11d41c892cb250a009c06e8cd7233e39e40738531079239c405080e50da5039e84e943480a301f46b6802d00be392c73e8133000604dc9308b7f008a0e140288ff10dce039c66b91711d01039e94283df0459014603e8d6d00fe017c7258003026e07ac0f7829d01ca38ac7428051077639e203ec05f1c96000c53e927702c2115423a8e7d188a335c73a816317e248c46368e8100fa02cc22480e701063a0473e8e7919320f2c1f8888281cf39f41c2804519ae00bc7258c4509ee14341488e7901ca014202fc00316fe0d6431f8e6f22da1e6c1558dab257a139c02f409b855e07d43a6802503a1014673894351549000e6d9800300a2129473e4051a4ee014454a919702e9014693b93368007000c23185351cea000c6d980bb1c9604bc1cc8e7d0722156484e8bd7232e4a1473894351cf22fc407380510135156629a8e75073239f41c88db3000602ec0d3928501cd0e6629a8e750732000c96186fe8a6b36cc29a92771ada156472581830dfe31b400f87c5066a00022acc00308c514d600192851cfa0e146d98045000602ec07384638f3639ba073ccd71cfa039c0cfc4491d01039672581e701c9039e6d9802f1c960cd471581311fca392c0f081e71c2a37e40cf92731cdd03960728df88007118c07384671cfa11d473a8db30176000c252c4fb1d01000e7258cd71cfa0e146d9813108aa000c7404463894a118c6b644a5894a36cc8cb9334894b039c0ba84639b5639ba05dc0bb016a2fc48cb8c6c81cf04d4073846f16fe04541efc5491eb10a7609a80e716fe07840f781e71c2a3a146fc829d0b650e461c78341058f467c73c40e59c9607840f78e1514323a12050c045213a39d2018c39f01420f7c01840a1a10a142473c839107063a1473a8463253d00c669482c708aa051c66b8031073e12940728db3014214d40ed81e500f238ac068817e8a6b34a40908c3b053e4dac20840e5828e0392252c147073e03940bc43df873e49dc23384a502f2119c08142c7873e0b1c0a084a2858f0e7c2528db30142420466b81ad1c9640b416389e28143030c05d80b51cf22fc463683df01410fc61f8923118d9087e29a821e86830e141c58e75068239c2165c19f0ab20b2c72592ff1cdd156614e81f916fe03b48ce42cb8596007c0138493247514c63bc91a08a57271426889da86bf16bc29742d18682154c29992ab0ab206949868478800700bc224835f14a2) (ReplayFast.packedGroup 6 0x9da158c8e7085627c211cc07b133e0c4c2f18fc70ffe1c1c11c88c0855f26bc21588c4855b44e4942817684bf097c1f48dbf089232b214ec99523e61cbc38888e3277e27ba14ac07f00790a465958c4b0baa04c2145c20907621a048f994531fda1fec31340ed83920062002c00509ca03b2140c6432991098e0fc8574833b192c13180f5082506261298435029e449c379818882470674091425f87d2111c2268cae8033138c9d89425216d0016271828b0a2e138c00c8f630b4a4cb490a8157276205840b28281000a1a8c486825f08150a2e00c85fb09c6483c14581990a1e3d0c23e428b9ec640ec2718019149d0a06271932d087611fc23e92dd0a2100662fd84e3241e485400c8f6d0a263daa035c06b000109de33e85a084eb0c5c3574273a77e2302138c31b02c2086a135c06d020d096e11b88d2847f3f4c609421b84b6102a107c2d914ca0b4c63140b1811a02c20ded1fd200218520d9c0e9050105f60be8a7280c3294c0308966835726e417689c482eb09743aa409986160262076c05b0a29005e076817510f6096c005861b011a1a340d58297028e005c98341ab82824c1c0a084a308ca145a0bac0ed0016096c046868d02ea06ac2328ab7000d06ae0ba849d01d905d6076825b0016145c139825b0d1a0234232813596a20902076c00b0151035e1038336815314642a1800680b3148c953400b8152002c02c82770962145427a83ab0cc102a612d80a9083e124413982a106021c7c28f8c308153035c8f58f1d0539002e054800b0cee19cc321825b02b6016413b80ed026a03a409c86b124323d1c91c85b9041e0a4438f802b069a50148c0821a8273145419e4135801619dc12d829726ca02a40ad887881db002c33b80a904b617dc0ad868d0602169c148871f0c9a0e94579936508c205d2054c00b0cee096c2058161020a0c048ee91eb05220bf42d3851f0e3e0ab4618849080171a34046825b08d2002c1d58fde8017056c346808d04b611a443480590016169c2e9860f0602482407b844500520d2407682a101522bca076c1bd0f7902a602c843902b62f3c12d827703f60a84054800300020ccc845826b137d02a611f828a80170164046868d01da002c09c862c801703b4046912502b61a3412d84690bee016400589b7109204d40548a64826b0164046815b0d1a096c23484ed00173f7c706903f0a1a002c098820f04e903b6346808d04b611a40ad912500b2204c07684450696008c098829101a604d40d989b6826b04d40d581b39fbe143457941ab96ca47ac0bd413585ee05843cc405984b6023402c85b102b619d41ca836b241204d40d5881302c209c457941aba6ca07ec8af90d105fe21e209ac25b011a0a543fc81aa80b30abc12d8059060204d413b808d0d1a15242c182b3056a06cc15842b587ae47ac2b6800685671a342a4825b06023d1c2aa81ab83560ac60aa836e855f16a402cc291011a0fd41968058855b01dc1d2839d21fa3d2c14a4059a1de083c106836f0b7204d412d815100562f0402c80d7054201e202cc20f041a43bc0a8802b02b204d404683f51ed6016412d836f0b721a34156842108320f5c06982af08da1c7c01c848106990abe6888c6b055e07ec35442af9a2231ac2ca42ad89e208c46ef42a182c215440fd82968523096c06c8273048104d612d808d026a0dac33c820f041a0dbc1fa85b900da01cc14890ef053a050c8ba8e550e3e4ab40a8802b069a11cc16f4291826a02341fa832c826b01b403a825b011a1a347a38301026a0a4419682550cfa15541b2858b0a4251a479b429184b601d40368135052216a209ac25b06023d1c6d5813510250a76082881284ef096c13b8297028e0a6c0fd845c84ef050422e825b028209dc14e871f040630c214ec14107460a8414e84a28543096c1808f4702c201bc0a0827707460cb412a8af2853b52c4253429184aa31ca13bc27308d509d6069817a84e707fc32b427181b2484212ac2d505ae01e2122ccdb04ee37f2115c3e70251086e2be87bc8417059418141f58bba0ee4a1f93e702d6324a0f3c50d0c362e1c0e241e5978609d45ee41df8eb637c413b8e4683b7050c76a41d1809e000a0cfc19f1cfd068e26d84d31435067e67282731cc9067600c822d02fd04fe09f938c832733f45e2821b19f106066008a7e82631a2417540e781ce50ea097c7931fda41544ba412b82fa274a094ca6d137104860988ff4822b146c28e89cc82130bcc57440ff8662000a078c15915d1039e2248cdc81cb52cc69540dda7120d841ce8510819b0ac421c40cb89b6286a063c4cd055a436202ec20104fa090200ec4e7018e0ebc00e805d11be2304a7c814f28310176065805d09ce007406383af135217dc14f80cd10e20304a0b8307085e127c49540cd856616f4105814f086a53e4a3682548197139c00e80c713da232c4c0843504160c24545405d89ce007406383af0196017450288cb1302170c2f394f90f1e1e4c7f6875e80bb139c063801d019a23dc46085e500b9033627380c7003a032c21a819d282e269a065ca4713da237c4c985c3056500763ec82430039031e4d889bf118e029c21a877b22a61f64192907f0486411c62940bfa26a12bc3c889b920ba1734311862b220902ee191890d000502e62b2929b0abd02de8fd94050c3502ce046852317d5)))) (q (q (q (ReplayFast.packedGroup 6 0x113c1a7872107ce4d74275849d03f907d613681f3825e00ca0f3c26d0cd204bc8568032839b04bc2a28a1a838347cc03d412b8cba1764095412f8012001ca62807b03820734a628195082e0c4c097897f03e6071420181e683e7509c1dc85dd082e00242fb8037093a3e1c82d8c93037a05944cf81af1b2104be1dc85dd082e094409781c503723e1c82d8c9302d60054a0f805683cf17947be91b7061907360048007032a070431a814b082e07344d582dd11f90736a62807b082e07344bf821d119107360048007032a531403d81c10c6a052c20b8fc30ff6200477586f72292062c05388c08383105ca628009039a0b2c00381e703e6070451881f513110706004800703e6065418984d503ee1e740e08f01229e152c4f5897f01b2166c2f489fe8383002400381c103e707cc4ba41f79e0a131c8f989aa838313543d4879d03823c044fc41f3890627720f3c009000e06542ea84170bee516c82d943f056a06f418281e503ce25d44e8858d1189079e00384d504f6001c26a85b523e627e451f873107fa45f416641e5944a26244d28209105647ca0e6c1c5082e0734027897512fe170c11d88c0839b0734a628009000e04bc11982510e761eb47e48f7c839b002454641c3832a308a0c2c4d909ae26e209ec08d00f500ee2038195007504d6128812f98a24054119412b905a155c2b040d98cf220b2032c1cf1319013e00480068077132c1e9906c806700cc4cb831f039900ce0e182e3009d002629480090389004e0a092fc8013531401d94d128aa18dc2ea85f70026108434384190a5e1b147ef850d0012326c2b78065296200cc31f905b0d56107ca1f907901b204ac56982a902ee08a42b2412b827a1ca206cc28d03ee1612032c01300765314a68868701b2090c2ea943f0bee515464d84190d8a18dc31f942d0a5e3f7c286800920f23954162401380ca090c032803b20b61754a1f94b10bee1704100812b0026124409a8518825716147c483a10a3205bc0b880e704550196294803b05220712019c50900764bf45a894b7006618dc7ef403b807650fc2cf403ba98a0194097851920b607949fa831f060a04ac01d807b03e65314032812f0a32079c7b281e520b605ac50f818522520714a7188c2830b1b040c241e780ca04bc28c905b03ca4fd418f83050256531401d81e702d601ec0f9ca6d12ea0a2c4e841e780ca04bc28b8519169e119c03780ad15d10796032812f0a2e146418f94c520b6177483080150bf205ac04e81e5169e02ac2338519169e01cc31f863703ce0cac01c82c305b1079e58481f318e611c20f2c065025e14642fc809d048204bc03285190bf205ac18f812b298a00ec82d81852252079a097c06520b605c409787eb03ca2e920f3c1c50d22053c11c412f863e0c14095803b03ce26e40978975274626ba0f3c17100ca416c0f382b514d9079e536836903cb01dca7a8c41000104aea62803b20b6025c49d831302560c7c001412b8076531482d80971342082449d8313061e10cca0389fc80cb5314032831f039a01ea032d4c503ca106401d905b0d1e019404b812b042608949d083e480cb079420c83fb0076416c0f38975133e25fc032898883cf0794a1f83050832531401d905b00f6079c144828b935e172c2f7828a851316d40fac2ef13c9079e4e882ef13f107960e2803b298a416c0f3868f03ca08e47c38305262e00ea0f3c3010389039e073943b17be3a720f2c097051100ee01d82b114b9073618980028387163447341858baa1872027c29d125900ee82d94c5009e1754a2a803b20e24cb4a4585ad037a004497a81e70a2a202408bc3bf0b7218fc00c849b07ae073498688ed022616ac01540118a2e14445958c0b028a004201dc4e3009e50fc2ea803b059607d4a62905b082e003408b94050842143416382b705a205a483982df030a0f343b64185830a0fe41568bef00e6070c0f242df8b320fe41568e6700e60cd4120800085a314342ea943f058e5314649817720763d6457442c782d60f64649427b93121d2c4cf411789c607d400685d520b6045c28c8b4f026a187208bd43f0baa05940b882df1925013e01d811703ce138c286804e83cf41c40b287e6809f07d4006905b0596531413d816502c2058c3f38a6d00060da48fd836700ee490459b94f5009e0f2c0f3427b83ea003482d82c702e209ec34e85a5098a2704536427b8c7a0b7c26241178076416c0fa82d104f648540bb800d232e045c28c93f5141a4d1400f8b16822f0b440bb9197242a07d406994b7003e045c574427ba0b600ec0fa82d105d6138c00682f520b600ec0fa82cb082e0b4417584e304f60c0663782c884f7003417a9405179e0adc13d8987133a263c4be81c10cd240c4a1c427b8efa09ec4fb42f585ea146217fc58117da395a17ad3f516a221e40b58a6c85d7105ca1542d185a241c40b487e685a353147ac905b03ea138c00682d1271a0b1c3d3817305be40ec57442df868629b2168c1410a750b2ea62807a83eb07d42cf42c78d425224351403b858e531420b905b00760b2c168890f03821ecc384932311810b4682d803b0b6a247c03e88b885970b1c20b905b134227f403e88f0858f1a3c14494c500f6277420b905b1f0e17741dc8c9302d61fac4d5931b03890ad61b492f7016d09de12187610001067690a84e3033a) (ReplayFast.packedGroup 6 0x3ecc0ec8b9b03c64d9472a83d10a82315413a8bc91d7d040e08186b10cee18dc0e381d5009200bc039806d048200e20eac1c702061ac433b86730c8a2e6c78d8829049e39420e3c67705b24d9478e831b002e08ea081c06b0cee18dc0ca810b1bbe01246a640d7a17241fc181406b8cee19d4035810306da0c6c16685f7047e19dc3398675045607540f482250a3a025411b8207038e07c406b86830ace48944df85d122120882081c6770ce619d4081822b03aa089411b81c700024dd478c93591c21040e33b86730cea257452088dd046e081c081423f8cea07f433a82d10caa19dc1b68317204e08fc39c42d18cea07f418d82cd862e000a0cec19d00310b2ea49835c8547351c7558ebc82070a8c31290d280a301440cc8f0680a305b408191c90a1e05bc1f38051058f29b418b82048587098417e423b84760f6a065c3510196271215bc3a7028e01e215ac31b07c50ace0b582ce8563112403242a38bda19bc15141f586120c5c0fa4181896e088a004c0090301083e004820e853b0024169401d80120072148c0090a550a360048692851700244f3428980121f2a143c00917f109ee0048bbe84ef00244864275801221ca139c009174509be00488f284d30024499424f80124d8a11dc009208d08e60048998846700244a5422b8012257a114c009116d089600488de844300244f6421d80122472109c00914e1081600489da83fb002452441f7801226a20fac009132507ce0048a5a83e3002451b41e9801228ea0f3c00914ed0796004896c83bf002447d41dd801229fa0eac0091485073e0048a2e839b00244ad41c38012284a0e0c009124906ce004898a835f002433141ad867e08140f48303077a0efc134802a8357002472e418f8012459a0bec52902eb52c40e2413d81ce04a209ac6bb0d7216b4a67412f844201ea095c1df085903ee0e482d517d61c1494281f102ea108c076c3d10655036633b9502819305ec0bf8427036502ee2459408812f418c8ac8518812b05640df408b84fe22fa032c00904e9018600480ba809f00245048a3114fe153c52e404780120c8a01dc00901da4ec405d40338012281a006c3ef268900260068033146200340e7898913ca0c24104812f14360024003803b21d60c8422d89b916f607142e8823d06a500ee03d8309025e286c004800700ca073c82d81e4806700340978a1b29f6063a006c0330012001c00690eb00f60bb482d9423133e146c2e5897f11222302019c00d21d604bc03d81fd00650036004800d000e5314097803b1222153448b81b1116500ee097905b0065003601d8061012e002400380470af6003402780950fb2237404581c4812b002424e812f03aa13bc760404f8076018404b831f0012001c023804f064a0254136934102f9025633e831f04c201ec09e809506d629cc06482b2809f19f413082fd07fe0e1c0a5865d09661e4c39f807b06260f3c53987d9061a071201dc03b009d01ae121806a80770024023857b075e10cc256878f0f261c447f6803b08b601ec8f9827312fd03260d6920080c35314030403b8076071204bc401008d018603d8047009e0f3c189812f0006416c18f8061133d02562ec809480cb0c240e681c4808f0b2c004800700ca196c21984c9008e07140ca80c9135d011e189800d137e0c7c04b8b7b13ae011c2e589af1122231204bc683012e27743ec894f1822231204bc3130cce070c462406592ea00241768006808f09b406c89d0801b013c00681c1059604d40238065025e03ec5858455001212742fb826d0baa149c0de86a3060a0c7c0f28489012d03ee2fb826d0baa149c0de84550012508c7c3849d060a079424484c9012f06bc7004065808e09b404b81c0808f0c4c0e0804700ca09b453993411356094407d8a790d0645945188459141103ee13684350d061154004882d050e45945188b91093a199433d81ad09922e8438d896e80cb09b40328673105a28944e8942303cd019622a8009093a10d4341806520c2508c82d864f133e28948be8a6b04a213245d0866d1e11019609789d11e1a0c7c0d58974808f070483787931fda1e343b7878f09960f0c189806501f604ac786831f23e617444d18047118104ae1e184cb20de1e343b787931fda03ec22a8009093a17dc2e8878f0baa09b434181bd144a20148be8a6b08a20774023825104de230418f8df481f71154004849d0bee1754136812b037a2894402917d23e611444cf80fb063e1f6461c8c2680cb070483783c304da1a0c03281f30cf620b453941f3838241bc2e8878f14f2011c47e406584da07cc3c98fed0f1a25bc53c824f204a077403241f3825629ca09ac04f03820b2c0f981c5039e04d44c441f388aa002424484c9093a3afa0f3c2ed133d07363e38318838307040e681f721d607ca0e6c1c108aa04bc00481e703ea116c15a892d1222286c0e6849d12ad07d6097827683cf07d40e0c1c103ce07f40978a1b04a209b4342859f025629540ee872d23e507f632e906083ef43ac03d41e78bb2447403d41c1825e07da006c04f025e00340e081e703ef4d044cb41e7a68219a44c4842912fd070633486ad0ff63bac0e093fd001b531403d8669001a51ac356400d809e00340c7c1cf1311003633486a708aa04bc0048687091210c432d81e7001a07d4264818f05ce19ac0c883fb0ed6)) (q (ReplayFast.packedGroup 6 0x71212dd2050389095670681c484a73f7c0e2424b9e7e0712123c573038909162bc81c4848715dc0e2423f8c1e071211ec60d038908c630581c4845718240e242218bee071210cc5d70389085e2e981c4841310640e24203883e07120ffc613038907c630d81c480bb0174a6541ed980a3a9a0f5c4fb1ccd043618b810c83b7059415041c189760f020ddc1590569017e2db805e82a7080c15b413f8b22092a047c689011d02fe1e184d3017d040e2ed81b7059504060f586d503d61c9c1048216818b135c32983170d2e1fcc36381950a0a123c28387f50e7e0cec19c81eb018a040a07ec10120fe03f45274101881203f61558e6881ab00a400140cf8cd2030202acb611d25010683e8e88805300a47818040805300a46dd83311ca204fc0468b8306b60d6474a4029860a010409f816115da336c0b18bf51d2603541368317005213dc2488055019e0f2c1e68e8b073a3a1a067c9b90892054c74a40559d260f0c3ac8e8f025a11245878100805300a40b080cf19b6058c5fa8e930082035409f83051e3a234407e8e51101634c41e1875729e61b9c30b8c74805300a40208161019e336c74980d5062e0f8426f8e8f08920c240d9402982c2033c66d8e93027e0c140148021092601541588e8e827f04fc0b081ba827f36ec1988e51027e06ee13b80cf80820c1491c80cf037639441988dbb02c60104980933a83770c1402080cf247207fc0dd933b01a23952067c23510261d4c387801680830004020821917e901061108305046236ec0a1804b038202341368305046236ec1108001062e13dc06780551d1e050c5c1816d19b6058c0968e931aea4eb422480e10dd21cd42708e9506b214346988e8b008203141e392711d0e07b42408e968383088418282311b760154747831703b605b47498cdb089207020edc221060a08c46dd80551d1e0c5c183816d03e2336c0b181db1d260b0c22481b28443089c72841fb8ce2253a0a2c35b24ee013202ac22b03f643542858145044212441cf870f10f6306402a422ba1aa143c115849906ae1244101861b0b3d08ae11e823f054a05141158b4f05c108ae86a81990fae08aa11fd0d50a163a5211ec1451699015602a8000847735ac692818718d108ce7e2861a8457095416a824107460e7c3ac887b000229b438b4225862e0c24119422183f62fca10fc289000d014e18b8052841f106c105c8fd03ba2f4c18b8c130fe21c449df8a08840f059400141fd86222b920f8c245000507a614091fe80bb0174912418d864a022a081c1030f3e141c1c781e90df2194c8c293a70d921fbc207876f0ece280c36892f9007e06320f4c7930fea158a0f1c31721d21fd439f831c83af0754138911482f7186c10f8618826b05b40b88bea81f33bbc03d40c183fa03045258135132216240608a4b0bde27aa060c17b029604d44c881fd11ba0c2c9ce872f0e22030414f8a3d183a2902060c17b026a26440fe830b11ba052c9ce87310dee030400381951e2227aa060c8dd02f6052c09a899103fa0c2c9ce8fed0fea03e44ae886f01b2030451a40f9826a26440fe81c501f228420bdc135132207f40bd895d04a6075a0bdc17b011a1a2414f867711ba08dc00093750c5a07a40f18a3483d306fc7e28aba83c7237409a899103fa0c2c43780c1818227aa0ebd479142105ee03d8135132207f40bd8a35037e001c46e87d509ae28420bdc07b026a264412881fd21b21344508413591ba05ec0ca81fd062e3fec09a873882f7001c0bd8a4b03fa23742f881d7083628d4a778a1083af2374003817b149607f496f807a82f707f404a8a3513d6153c50841359fa607f48c28a1082073e7c7e98562811710dc2cf85f71c1a504c04587bf20fe45645c240b182ee05ec0588106811710dc0818e930232022c322816502c2102c14e85928117139409a406ba71a05fa02ac23d04b5009e33a8677004e022c35880550a2a435c28b873d0811015602a808b0cee19d48ad86b1004e01ac33981d7083e143c1bd828e83af022c33b86750d62009c33981e3246209c416c81d70a21078e013819900aa022c35886770ce619d40e387bb05b214448ac81d7967a165c4a88e68838f312c12383ec80ab022c02a86770d62009c04a827105b239a414e8ec480ab022c33b867522b61ac4013806b0ce6071c02d8d4d1b160a3c0c38c9500aa14420e3cf9b12d500e691890750071022e33b864501ae19d4045811986f20132045c08b004e191408c850d01aa090c120820107da082c17d411982321032045c6770cea071c01c915b0c8a035c0eb80011ca208dc04541d784e20a0a0e3c64501ae19dc33a82d9242e0d6c1389110823305943524103809a456c141402f8c3e2bca013c007004e00bc081867700d612244ac41039d821ac4747402f8cea1272013c675093a071c03586770cea009c0858f9b1d8220bc08c921709121d946194027838e00bc01381030cee19cc0f481e3257a05940eb831718b907a633b82d906361a920f1c64501ae071c7eb86770ce62e6ca639113041d009e0e38fd7020619dc339864522220c0c16c94c7004e0766266804989ae286a017c6770cea18dc024802f242e01cc03682410a8d075618d8016838f040c33b8643038e075426c84cd09ae26e48628a1a83ab0c6c13f9440838f1ac433b86730cea190c322923905fa) (ReplayFast.packedGroup 6 0x8e40ba8689093e11a41268a6d12ea26e44df811505d210c40fd872d0fba194c102402f80b2005404586b1001e1a240b594610b1e03d407b808d001e022c284817524de213c358802f161206bc12d8035064d00be0b58221059600bc0424059802a003c4278167011605a425a809306022c6434482210afe085c1b1850901d253cc0ba926f02821ac402c9311020e109c064849f00c614dc07f82fe80c726fc2ae8193021608940014059802a14240f880db02a62bca01bc2e1094500561298013864e022a007c2210d12003c04591ff03d205d427280d90c6e191432180370a2a2d3c5a88059037e435c99680dd0a2e41cc0098c631566018c5328019089a0a5c4dc816b002900de110800f23fe190c322863701b206fc0b0816508160254272808b0d12006413b83dd1c9100561e68ab0801f00dc0508087230600540b284e914fa4af40b08073044202a400786b70c8a03ba054c037014200540b280730972023c1274087806e0054050816502ae4af40b084b909d2088405480e5093e0a5c24982930c8a097443a808702f6486446b82be81cb01cc13b8015040e00da054c61f1e39021e14e8874806f028400a84e90446088405492f5006e504c08c40378142005404384e9097201cc34486b1006e1a6c02340378142005411180a925ea001c27484b900e6052c6a28289006e023c5fb806704a207f2047c49f064d021e11180a109d2005425c8073000e021c24f843901524bd419380e5059e0c5c1444087849e01ce0ac80158142005420d808709d2088c14080070032023c039915b159d023e8ac90631159005600a80a109d2001c0478185032a0c5c1c687f30d8e141c60b8504811f088c05084e9043e001c13d8ebe802b028427480870d1208640dc808f1dea18f4325864304aa001c0398327257a53542dd82c50422069400a82b103a5021e043822128260aa433b8223000e050c03990630151050e11081431092460c78e92bd038a01c430f82fd06e21592098c2870261021e0d081b929524d948cd80868343088c003936522be3c74212854282bb05740d084491a6a35e40c38c78834334cc63b81871aed05766038c9f030e329a04dc7030896328460481871951021e003807395d2068405084e9044608843449285013601cc5dd8289108e0c5c0ca86c317d208641dc93eb035a09cc0bb808714f501ce05084e904420ae408d815d00e6539415241a18342110416d41a195d20284274804d0f36088405c815d250a088c1be8177256206541d98b2d04be06846e38da71b2a32bc61e8d591b7e37440f080e10702476c36984d9014609ba0d0c84722162f220aec2230a8504c64238be903622f22050c253014204c41198221064e057205cc6730171057690d8ecd16260f541bb41318142088c26084c3245a3d2422183bf2446001c9508b03050e360c6a18187191103be205824e8143088c11080a10d7a3b343228027045e03bc0ae8161081609dc73640ef800e059427e92f517c50286117828502c205640ab83e102ca02840d081a9061e0a6c1e240a1850a058c117815902ae0c441778165257a0584077800704460c641e28f1d21a2127c03884bd21661e2409885bd014201940fa82a309aa135c0d540a196f650d43a489b9119a277c050898286330a140ac815702ca05849968493049d0c4611091eb10920a94187c5b9299e0842152c2a516c90a160038223167508be07782531f6503be11182210d12486c21d822f08f603bc187807100da3dac55182bb035e0a141a3430f8442486c111822f087611ec0038689120a0c3c0ac948308a50c3e1dc948109f9088e24e843b09d2088490d867524f60c3c15290d506220c6418e83bf0446027c153431da5a2127218cc49d1ebe0bcc24e843b0446011a188d45109390c3e24e84e9087616e425f430d808e2552169c04710f10b469b9817684ff3c0c13f429d811a0b42129c67704a509fe81d82e284f308d45a9833326a9032e06581f3040a133c0e7424f84ee000a119c0270a52094a06fc2d3179e07c200dc0df08ae13e400d405380a64bd416c8a4f00c20a040ac84f4825f139419540538a324a940a384ab03e1006600c8951049e0c5c6198067053a4f0460d401992a209fc1278317003230cc0978529004e08cc8ff800700a606541b686c309d2486c13c894e825f09fc619824f025e252200cc07b061a4d2c619824f12a200647e180070ff63f4c514401980f6093c00c836d28c64142186cc1b269630cc257824e846714a411041c58466071202ec05d0389071e0e381c482f705ec0e241d583aa07120ebc1d70389036606c81c4837b06f40e240118022071208bc1170389002e00581c4837306e40e241318262071200bc017038902de05b81c486170fb40e24309a7ce071209fc5fb027d0c1e28181c482b7056c0e2427984f20712142c28503890c0e28081c486030fac0e242fd981e071217ac60703890bbe9f281c480af015c0e2408f811e0712176d2cd03890bae60581c485cf13fc0e242e396560712170c87b03890b7e2fd945e84fb09f40e242dda02e071216ac45d03890b4ea6c81c485a3206c0e242cd8e4a0712165d4cb038905360a681c485874d6c0e242b78fd6071215ad49503890ac6a3481c4854b15ac0e242a1a44a0712147c3d703890a063ec81c484eb14840e24271a466))) (q (q (ReplayFast.packedGroup 6 0xde038807500ee00dc420802f0022142c28684e309ca1a2c20d8051008a0cac0204045811a4a141ac813502790106141919714da01044df4037805e01d4008850b0a1a138c27283a9008a023420d804922b200da028c9531d0e3a2c74782991d250126345922324c24b4c08d82651d9d011601780710022142c28684e3008a488c942801f013e04f2022c0110a1a142c017804924822b3c0228018809301d40389039232e1e9c09e404580221434285802f075201d4038801d09c6139414180450f4e04f40b880ec808b16b4767867b0abe0b7c164402f80220e84271909d00ee01d400e850b0a1a1a2c25484f7005e0f440018277019a04fc0008ac70bfe07b422b81f4805f0dfc03b807102de05c429c8b8716ee2db43488001017a038403f85ff03da1374224812d008a0f2c4fd86d2803b0044285850d003a00bc1e8817102de04f401a83a125ee07c201ad0b326a21312017c01d005e004428684e309ca06640cb82e703e20bac781832b25aa0a0a017c01d0022143427184e50d1600d401781970252465c0b8800304ee033401bc32b050500be017816d0022007401a850d02de0b1c001402f803a00bc01ac34313821312017c0110a16039a00ec15902ca0072010c06500050076008812f01a90046008801d28550046294801d00420f8499681971fae05640dd93b30982130c31e85ad0b4a004406e828f246e0cb40de81cb04cd0076010819707c2004c04a817d037e016c00e851102c2000c13b825d0aa2076c0db83f300ca50140734021804206749968f6307c2145c28a849b035e14a408b81b505a900861f080210a2e46c40178a4e800b0ca40028012805f0f8401293450a29008e01185290025008e017803503e600d40038023032a00cc45481de806b001c01a802f004604344b0810d062e065424f842f143601a412b84d70fde1fa43f987f50ede3c14363873f27560ce419d84d7021a0c5c0ca89f110ee42ec283848f091a10140804035800e008c017803500f6043447380490fa900d60f98195006a08a4454821c806b053c0ca91f90e621bdc0c58033014e077a011c023005f14a400740238a52008c003802f006e06540288997032a00d4028c317064a0064a0a80f8806f00bc0118007032a0c5c2948037064a056c0c29505117a1b0c45d40378046001c2948997006b03144c4402f8046001c18b802f006a265c4bf86c9131100d601382f10d7100be011800700ce0c5c3e488e711921b2446a4023800e07dc01981df03ca029c0ca832504c2035c61a94d5046e314a00ec1bf09ca059428a401580ce1a5a009c013031a00541198175003a008c1fb822d1f66047428c814d02ee007c069402383aa063416c8019116100760c68175044202b47818861015e01c4037806d004602e418340158116004c119818d02ea08840cb819922b64564285850d00ba0c0c0e3802f00a2006416c801d002a058c01b803480a30c6c10d401d82ea004c0cc82330a160634110805d0a1a071c017915922b6006416c801d02c600d484e8d21199a396c731801b1cbd00de0d789c1073500d668d8034805f45640c6915b02c21eec00c801d85b22b3a00acd1d18c2061c6b34013811600bc0cb8199002605b40b08015006e00bc009816d0332065c0c88175001e088450d803d1372068c0e181b30312073400e8252806f00bc0cc801302da065c0078221006e00f414881a3099e07ca01ec20906060ada01bc02f0332004c0b0816d032e022c00ac32702ea014494284f7001e0884344867704a6143404b8303035e03ac29f849f068a005401b8c7919060a545dc40378102061c69e8bc7007a34d200acd79179a30ac3ef8d7c8027005401781970332142c110850d0606003c009803700ba142c0cc80e7048201dc1b4403780ba26e450d89890132073a01ac2ff1371004e017808b002607c4286803680270884165802f0332065c17391fb006a01642b3800f002605d407389b91436134c1454013805e06640cb803504420b2c0458175001e1a2400a86b10496143410b81f10ace01640098097035e47ec316806300be05942139435016609da031ca1b00ca0ed4071828a80bf026c0ae4059848a090c03c403784a60c9a01ac17511424a740f8402f802a00bc01a8177232e05e404586b102ea003c1108689006e0a8402c80d1008e0b4402f852f011a008c0448275042e146400683630d9e2a2458a8a0d089a26e202cc2a103e2034c0238023003e111434d8ae8806f1a24110808b002a00bc01a803702ee465c0bc86b102ea011c046805900da18b45744059811a0b2c297823100a714640068ae8806f05dc10086c0806b00bc0ba928515d205d478190630a32050401b402f802a003c01a8167005e1464344814d163207040458169096a024413a81750d621a240648af2806b00540ba802f006a0534045822100a6109c0474053861a037c023817e806b022c00a86b10d12003c110802f0a3208c42ce814d011a18fc24a817504fa146458c81c105ea02440af80e904060c9c0298728805f00d402c8015005e05fc0078509109e022c35882210d12018c0bd8047011a1494a7980db02a629ec1934063808e08f4046859c806b016400a802f02fe05d40078b19250e14240a5808b0d62088415081f103fe0c3410b8363084e023411081ff042e4fdc1508305001e) (ReplayFast.packedGroup 6 0xaec16e8215008f15c429381ae8063011c13b8c691ad6060c6d84025803e04e4012826d00c10096294801302b20064007801d08ea19f4176846f090a00dc02e8031004a083429e405d802600dc179805d02ce0dd4095405d85e6004c00c8159003a0444136806a804b004c0ac8019003a19f4130803704da0bec13181690ee9007e009801f08ce3b1200fc013268a03cc00f8025027644e4942803704da0ab41689301013a3bd45a592af003a23a201bc26d27bd004e01b801304da344a01bc001006e0174762850d0b310176294800f03e100de136801322de02b2009c037002609b48cb9159015e02b40bb801f04d500de83f8013802609b401b804704ee4d5201bc0370175004e009805e80b725ec0954013800214a40cb805d0a1a0a3c0098b0303f2016a02fc52900ba25ec007830b00be059437a405f803209b409581610476479413b405d800214a4007805d00be14340f8405f80ba004c5818161033d0176367940918ae09e4179802a80b705840954037862e015a00cc03704da00642c940598a52006c000403388ce4b4c00e400f84da003c29485670066199c02c81e7048e084c81181de80b314a401986670ace3bbc3f887e90f5e3b642968fc313fe091c4fc403380b200ca02ac31700a901668818eee80a714a4000868d041208649f183d102b243148cb81710c7a190c029404d8a52013400040098f56002202bc0170067077c215803280ab4c5c257898880a31e942508948809f01244cb82e511cd01162948044809b0074161404ba32e0aca007c00f041501260078a5c808b003c0eb4041801e013a004c00f001100de007832c806b003c194402b801e0caa011c00f1355007600784f4802f003c0ee400b801e28c2003c00f142900060078001001613cc00b841b03920ca40039159003a059406a401d801e13cc96b828308ee0602003c00f001613cc00080170836072419486bf000d005e0078001001613cc21d868b0a52001c00b801d0c6a008c13f8ae908ce11dc2a1803716ca0f6408980b08047003c000801d25ad00860078034803b003c00b800b0002001c0ac8157065602bc0a28054802f000400b815902ca093a00bc00f000214a431a82bf002e05c496b802b077a4de41754017803a000a005c001002e00847a4800f002e000401090d50c6a002c00340218a5205640ab816502c2058c5a3800307c209dc12e85510926435401081b72306039c02b80b6801704c476040018046003c2788e95001e13c48ac8041001e0114294832b065a002ca6a800105c6000c04182f30b0d01160078529065a0cac00594d50002000c179858704e22412020c00f09e2009c15f8eb922b201045fe83cb1d8901060258163026e161a011c00f09e2005e8078006801714a418d800b002e2054a6a819b05c609c2009ca6502ca2c0a007c0230a52003c0f98023039e008c009871303be4efc01940138026132401187911fc200ca009c5290026001a011c5290026001c294800f03b20104022802302b60c6c013800b07fa0c5c73b40238a52003c0ec802300f501164f28529001e03144f840418a52003c02089f113ca3b5c4bf402383c6008a020c0410a52003c0ec804500d2008c18b824911cd011606380418a52003c4cb854f131100ae1f3802a806f006416c8dad03d6398a015ca6d004f081401382af13b9009e4dc85290026003c00380c51389000600084f1065e00ac1e28e68803b007413b83d1004e089c13494d52021009e01383c505b200ae27880fd1d29009e2788e68803b0074294801329aa0c5c18981250451007613b8529002609a400e915105b20064013822d02f1009e573919720c60a9c456401d803a09dc0aa8151006e48e401585290026003c01382210d7a13b421e907f149a0b6400c8c5f02463dac555806d013e086418a88d708f206bc17c836a806f09dc192801905b20bdc0a881550a52004c1348221149a00dc0bf81232692150c97a88b0806f1904a55402f8612006a016c51724ee146200ec29f0045006e00e802f034e006c00884e30d16004c27b80410a3201149428049011a0d6401b8bcf09723ecc62c83730d3628e474982bd243238646dd8bf51ca2336c7478e8903c200b422481208093011400884e3250a010413e801b05a501160178011003604bc1ad4041805e006c008812f028900be00e801109c6025c2848b51005e01248398aba805f0074008919709c62d3c5a882e120e6527403c401b8022138c00d802f0a120104024804507a1012609d84a325a60e9c175402f812e0044271802f0036146434580f1009208ac11f864d26ea0ab2024c001046e077a022c109028900be008802f09c6033c35687fb1fa6106c07c40418022138c5c44037883600442718013250a05dc8cb803586560132017c0131412277410789ab00fa23f200dc02f02b20044271850d0a1600bc0b18161027a427425c8a7d09ca1a2c0b2800304ee006c059832880373a4c66d8d311d1e3a2400d8e8a805f0044285850d09c61a2c0178035032e011400183d104ee0334008850d0a1600bc01a8037008a0f4409e9197050600442728329005e124401a80110a161434022800301f609da01bc02f092200442719333006a142c28684e5250a05bc1e88003008209dc07d8328805f0044285850d005e00dc02283d1049d01160b781710279)) (q (ReplayFast.packedGroup 5 0x32003c057062e001c01381a30b9a010405f80150d31001e0038057003e011401a8e93009e134402a800a800f14a4000820900ae0c5c003800500060024007819902e2470c01e400f800214a410c820929260ad428c8467015e2ba2004c0010a520864104949302ca05ac15a851906020f9c2d1845f076e0bac8cc841c800f001c0f980070092033c35687fb1fa601a4854400780ae001c02693a7004d001e003804d004d001e18b80bf024e001a002c0570a52000400280090022142418b849b032e01b400d800300a60864a498309015605ac01040098002002400f80050282051c3b2849b0182013c3008989023e2792004c01f000a051c0a087650092002c76b8022800b003c03d8001000a065c08282d70292043c12c8569272e205403a8009003a1452004c5290002006c18482cd0412040c0b587f71de900160008197003e0414004841b031e0012004c5290002009400b81970032007c0ea814d03e6009c1468fc30ff63e7c0044025800214a40cb8019003e041418b8025000a07540a6802709a6013a002c5290002106c01d801b061200149f5804b16850096000801f0032065c0008529004a0c5c0ea814d071a1fa476c8f0500a1009602080010a52053400d401f801e01ea00cc00f00f600040cb813b0282051c3b28035170a00e41ad40138002058c016804a801b0004294868b00760c2477a817302e2190c5a1800d0299003e189826d00c200043468019001e00ec1e8801f01a2004c0b88241169e146200fc0010a5200ba009c0010a52017a007c5290002004c007801f0b5a0a84065401f8a52000400c9375001e007c0128027054214a4000830100062a1c0b88abb0a2e00cc28c402580260f0c065401f8a52000400982090195006629480010026003c0f8820900b2032a00ac7e91db21d4402440138032004c00a82ab1d250056009826d1eb20744000801f20c60054012803105e63b1428688848063006400a801f004a0984243801904da1dd491d82c10cfa00747484025800200ac7168e4d066a36dc2868e90803f14a400781f1002b007c1368025060a064411a80571f7a0052012c013003e00dc02d84150025007e0008529003e003c0098037003209b47818139004a00c4346937524c2010c6d48dd91ba230fc0f78133007e36dc15c82bb05ba085402380a501462322021c0010a52007c09c8013001e09b47818025006200649ba92610d1a00dc02e8c61191e321c7a081ef18e20ae415d82dd189a0854021804717b6030c641805f841208fc115864c808f14a41c9804680bb000429480130032003c01f8183016a359c6c38d711b0207bc09983930572) (ReplayFast.packedGroup 1 0x2948001000e004401d800500360c241dc919725a6007c046841b0056000c014828280070004294801b0612082401580030026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27480 : (runProg 6 (evenMask 217) (s27480,get4 s27480 0) p27480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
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
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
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
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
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
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h22 h31 h32 h47 h60 h64 h78 h86 h87 h96 h103 h106 h110 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27480 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3885,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1015 68),(R Z5745 u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2035,Z6884,Z2035,Z2035⟩,⟨(R Z2880 u64 64),(R Z7557 u110 110),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4663 u60 60) u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1317,Z5954,Z1317,Z1317⟩,⟨Z2239,(R (R Z7021 u64 64) u128 128),Z2239,Z2239⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z7765 u64 64) u110 110) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z466 u14 14),(R Z5317 u106 106),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1498,Z6254,Z1498,Z1498⟩,⟨(R (R Z2475 u47 47) u64 64),Z7194,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3527⟩,⟨⟨(R u15 Z706 15),(R Z5540 u103 103),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u4 Z1822 4),(R (R Z6590 u31 31) u47 47),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2714 u124 124),(R Z7388 u110 110),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4303 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1099 22),(R (R (R Z5771 u60 60) u106 106) u124 124),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2076,Z6921,Z2076,Z2076⟩,⟨(R u57 Z2916 57),(R Z7634 u31 31),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z281,(R (R Z4712 u60 60) u124 124),Z281,Z281⟩,⟨Z1349,(R (R Z6026 u64 64) u128 128),Z1349,Z1349⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z7049 u110 110),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R (R Z7814 u64 64) u110 110) u128 128),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z5376 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u78 Z1545 78),Z6342,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7247 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3577⟩,⟨⟨(R u65 Z843 65),Z5576,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1860 68),(R Z6673 u110 110),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2738 117),(R (R Z7433 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3760⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4502 u60 60) u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R Z5808 u60 60) u124 124),(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨(R u121 Z2126 121),(R Z6943 u47 47),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2936 121),(R Z7688 u31 31),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z5232 u60 60) u87 87) u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1389,(R (R Z6098 u64 64) u128 128),Z1389,Z1389⟩,⟨(R Z2344 u110 110),Z7112,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3331,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z587 68),Z5414,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1689 65),(R Z6434 u110 110),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2608,(R Z7283 u110 110),Z2608,Z2608⟩,Z3620⟩,⟨⟨(R Z915 u86 86),Z5680,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1919 u103 103),Z6742,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2755 53),(R Z7464 u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4577 u60 60) u106 106) u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 Z1274 121),(R (R Z5844 u60 60) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2219,(R Z6988 u110 110),Z2219,Z2219⟩,⟨(R u121 Z2981 121),(R Z7723 u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5285 u87 87),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6170,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2374 u14 14),(R (R Z7162 u64 64) u128 128),(R Z2374 u14 14),(R Z2374 u14 14)⟩,Z3412⟩,⟨⟨(R u78 Z679 78),(R (R Z5485 u60 60) u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1760 u106 106),Z6502,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2662,(R Z7334 u31 31),Z2662,Z2662⟩,Z3688⟩,⟨⟨(R u4 Z978 4),(R (R Z5709 u103 103) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1966,Z6819,Z1966,Z1966⟩,⟨(R u53 Z2807 53),(R (R Z7488 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4210 u87 87) u103 103),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 (R u22 Z1032 22) 53),(R (R (R Z5751 u60 60) u103 103) u124 124),(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨Z2046,(R Z6897 u110 110),Z2046,Z2046⟩,⟨Z2895,(R (R Z7577 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z208 65),Z4678,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1328,Z5970,Z1328,Z1328⟩,⟨Z2243,(R Z7028 u47 47),Z2243,Z2243⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7781 u31 31) u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z493,Z5334,Z493,Z493⟩,⟨(R u32 (R u22 Z1502 22) 32),Z6286,(R u32 (R u22 Z1502 22) 32),(R u32 (R u22 Z1502 22) 32)⟩,⟨Z2485,(R (R Z7201 u64 64) u128 128),Z2485,Z2485⟩,Z3534⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R Z5548 u60 60) u106 106) u124 124),(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨(R u4 Z1831 4),(R (R Z6626 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2718 u124 124),(R (R (R Z7394 u64 64) u110 110) u128 128),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4358 u60 60) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1135,(R (R (R Z5780 u60 60) u106 106) u124 124),Z1135,Z1135⟩,⟨(R Z2080 u103 103),Z6926,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u57 Z2920 57),(R Z7648 u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R Z4723 u60 60) u124 124),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1372,Z6042,Z1372,Z1372⟩,⟨Z2295,(R Z7064 u110 110),Z2295,Z2295⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7826 u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z5387 u60 60) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6362,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2576,(R (R Z7256 u64 64) u128 128),Z2576,Z2576⟩,Z3589⟩,⟨⟨(R u65 Z854 65),(R (R Z5584 u60 60) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1865,(R (R Z6686 u64 64) u128 128),Z1865,Z1865⟩,⟨(R u117 Z2742 117),(R Z7440 u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4508,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z5814 u60 60) u124 124),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2149,(R (R Z6958 u64 64) u128 128),Z2149,Z2149⟩,⟨(R u121 Z2943 121),(R Z7694 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R (R Z5265 u60 60) u87 87) u103 103) u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1393,Z6110,Z1393,Z1393⟩,⟨Z2349,Z7123,Z2349,Z2349⟩,⟨Z3339,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z595,(R (R Z5428 u60 60) u124 124),Z595,Z595⟩,⟨(R u65 Z1700 65),(R Z6457 u31 31),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R (R (R Z7289 u64 64) u110 110) u128 128),Z2613,Z2613⟩,Z3642⟩,⟨⟨Z941,(R (R Z5690 u60 60) u124 124),Z941,Z941⟩,⟨Z1937,(R Z6761 u47 47),Z1937,Z1937⟩,⟨(R u53 Z2759 53),(R (R Z7473 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4584 u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1280 121),(R (R Z5851 u60 60) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,(R Z6997 u110 110),Z2224,Z2224⟩,⟨(R u57 Z3011 57),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5290 u87 87),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1470 u31 31),Z6190,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2439,(R (R (R Z7171 u47 47) u64 64) u128 128),Z2439,Z2439⟩,Z3420⟩,⟨⟨(R u78 Z684 78),(R (R Z5500 u60 60) u124 124),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1764 u106 106),Z6526,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2667,(R (R Z7352 u64 64) u128 128),Z2667,Z2667⟩,Z3696⟩,⟨⟨(R u4 Z986 4),(R (R Z5716 u103 103) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1973,Z6831,Z1973,Z1973⟩,⟨(R u53 Z2817 53),Z7506,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4244 u60 60) u87 87) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1070 u86 86) u87 87),(R (R (R Z5758 u60 60) u106 106) u124 124),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z2054,Z6907,Z2054,Z2054⟩,⟨Z2904,(R (R Z7587 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4684 u60 60) u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1334,Z5986,Z1334,Z1334⟩,⟨Z2264,(R (R (R Z7033 u64 64) u110 110) u128 128),Z2264,Z2264⟩,⟨Z3175,(R (R (R Z7791 u31 31) u47 47) u110 110),Z3175,Z3175⟩⟩,⟨⟨Z529,Z5355,Z529,Z529⟩,⟨(R u22 Z1509 22),Z6306,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z7229 u31 31),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3540⟩,⟨⟨Z758,(R (R Z5556 u60 60) u124 124),Z758,Z758⟩,⟨(R u4 Z1837 4),(R Z6642 u47 47),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2725 53),Z7406,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4410 u60 60) u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1154 u31 31),(R (R (R Z5787 u60 60) u106 106) u124 124),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u57 Z2086 57),Z6935,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2927 57),(R (R (R Z7659 u31 31) u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z334,(R (R Z4728 u60 60) u124 124),Z334,Z334⟩,⟨Z1377,Z6062,Z1377,Z1377⟩,⟨(R Z2319 u47 47),(R Z7078 u110 110),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3256,(R Z7834 u47 47),Z3256,Z3256⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z5400 u60 60) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1618 32),(R Z6386 u110 110),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2585,(R (R (R Z7264 u31 31) u64 64) u128 128),Z2585,Z2585⟩,Z3595⟩,⟨⟨Z888,(R Z5661 u103 103),Z888,Z888⟩,⟨(R u53 Z1885 53),(R Z6702 u47 47),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2747 117),(R Z7449 u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4540 u103 103),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u57 Z1242 57),Z5821,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2159,Z6972,Z2159,Z2159⟩,⟨(R u57 Z2951 57),(R (R (R Z7704 u31 31) u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z5270 u87 87) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1405 32),Z6126,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2354,Z7131,Z2354,Z2354⟩,Z3353⟩,⟨⟨(R u78 Z631 78),(R (R (R Z5461 u60 60) u103 103) u124 124),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1726,Z6470,Z1726,Z1726⟩,⟨Z2639,Z7296,Z2639,Z2639⟩,Z3674⟩,⟨⟨(R Z964 u87 87),(R (R Z5695 u60 60) u124 124),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1947,Z6785,Z1947,Z1947⟩,⟨(R u53 (R u22 Z2763 22) 53),(R Z7479 u110 110),(R u53 (R u22 Z2763 22) 53),(R u53 (R u22 Z2763 22) 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4613,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1299,(R (R Z5860 u60 60) u124 124),Z1299,Z1299⟩,⟨Z2230,(R (R Z7005 u31 31) u110 110),Z2230,Z2230⟩,⟨(R u57 Z3015 57),(R (R Z7747 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5302 u87 87),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1475,Z6210,Z1475,Z1475⟩,⟨(R (R Z2451 u79 79) u103 103),Z7180,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3430⟩,⟨⟨(R u78 Z692 78),(R Z5522 u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1787,Z6542,Z1787,Z1787⟩,⟨(R Z2692 u60 60),(R (R Z7366 u31 31) u110 110),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3712⟩,⟨⟨(R u68 Z999 68),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1984,(R (R Z6847 u64 64) u128 128),Z1984,Z1984⟩,⟨(R u53 Z2821 53),(R Z7518 u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4296,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1090 22),(R Z5763 u106 106),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2070,Z6911,Z2070,Z2070⟩,⟨(R Z2909 u128 128),(R (R (R Z7604 u31 31) u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4698 u60 60) u124 124),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1338,Z6006,Z1338,Z1338⟩,⟨Z2273,Z7037,Z2273,Z2273⟩,⟨(R Z3182 u64 64),Z7801,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z543,(R Z5368 u103 103),Z543,Z543⟩,⟨(R u22 Z1518 22),Z6326,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7238,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3566⟩,⟨⟨(R u78 Z799 78),Z5564,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u68 Z1853 68),(R Z6658 u110 110),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2732 53),(R Z7425 u31 31),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3749⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4476 u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u22 Z1186 22),(R (R Z5799 u60 60) u124 124),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R u57 Z2102 57),Z6939,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2931 121),(R (R Z7681 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z5207 u87 87),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1384,Z6082,Z1384,Z1384⟩,⟨Z2334,Z7089,Z2334,Z2334⟩,⟨(R Z3260 u128 128),(R (R (R Z7841 u47 47) u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),Z5406,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z6418,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2601,(R (R Z7271 u64 64) u128 128),Z2601,Z2601⟩,Z3615⟩,⟨⟨Z905,(R (R (R Z5669 u60 60) u106 106) u124 124),Z905,Z905⟩,⟨(R u117 Z1905 117),(R Z6727 u110 110),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2751 117),(R (R Z7458 u31 31) u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4546 u103 103),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u121 Z1265 121),(R (R Z5832 u60 60) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2210 u47 47),(R Z6979 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2955 57),(R (R Z7711 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z5276 u87 87) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1442 u96 96) u124 124),Z6150,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2362,(R (R Z7141 u31 31) u110 110),Z2362,Z2362⟩,Z3373⟩,⟨⟨(R u78 Z635 78),(R (R (R Z5470 u60 60) u106 106) u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1736,Z6486,Z1736,Z1736⟩,⟨Z2649,Z7302,Z2649,Z2649⟩,Z3680⟩,⟨⟨(R Z969 u87 87),(R (R Z5702 u60 60) u124 124),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1954,(R (R Z6792 u64 64) u128 128),Z1954,Z1954⟩,⟨(R u117 Z2784 117),(R Z7484 u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4644,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1308,(R (R Z5867 u60 60) u124 124),Z1308,Z1308⟩,⟨Z2235,(R Z7012 u110 110),Z2235,Z2235⟩,⟨(R u121 Z3039 121),(R (R Z7758 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z436,(R Z5309 u87 87),Z436,Z436⟩,⟨Z1490,Z6226,Z1490,Z1490⟩,⟨Z2465,Z7188,Z2465,Z2465⟩,Z3467⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z5532 u103 103) u106 106),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1815,Z6562,Z1815,Z1815⟩,⟨Z2699,(R Z7373 u110 110),Z2699,Z2699⟩,Z3721⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z5740 u60 60) u103 103) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2003 u47 47),(R (R Z6873 u64 64) u128 128),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2843 117),(R (R Z7530 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3886,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1016 68),(R (R (R Z5747 u60 60) u103 103) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2038,Z6885,Z2038,Z2038⟩,⟨(R Z2881 u64 64),(R (R Z7561 u47 47) u110 110),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4664 u60 60) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1319,Z5958,Z1319,Z1319⟩,⟨Z2240,(R Z7023 u110 110),Z2240,Z2240⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z5324 u60 60) u124 124),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1499,Z6270,Z1499,Z1499⟩,⟨(R Z2476 u47 47),Z7196,(R Z2476 u47 47),(R Z2476 u47 47)⟩,Z3528⟩,⟨⟨(R u15 Z707 15),(R Z5542 u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u4 Z1825 4),(R (R (R Z6600 u31 31) u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2715,(R Z7389 u47 47),Z2715,Z2715⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4304 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1100 22),(R Z5772 u106 106),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R Z2077 u103 103),(R Z6923 u31 31),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u57 Z2917 57),(R (R Z7642 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z289 15),Z4714,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R Z1363 u31 31),Z6030,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7050 u47 47),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R (R Z3208 u110 110) u128 128),(R (R (R Z7816 u47 47) u64 64) u128 128),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5379 u60 60) u106 106) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z6346 u64 64) u128 128),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7248 u31 31),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3579⟩,⟨⟨(R u65 Z845 65),(R (R Z5578 u60 60) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1862 68),(R Z6674 u110 110),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2739 117),Z7434,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3761⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4503 u60 60) u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R (R Z1230 u86 86) u87 87) u96 96),Z5809,(R (R (R Z1230 u86 86) u87 87) u96 96),(R (R (R Z1230 u86 86) u87 87) u96 96)⟩,⟨(R u121 Z2128 121),(R (R Z6945 u64 64) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2937 121),Z7691,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z5254 u87 87),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1390,(R (R Z6100 u64 64) u128 128),Z1390,Z1390⟩,⟨(R Z2345 u110 110),(R (R Z7117 u64 64) u128 128),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3333,(R (R Z7848 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z5415 u60 60) u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1692 65),Z6442,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2609,(R Z7284 u47 47),Z2609,Z2609⟩,Z3635⟩,⟨⟨(R Z916 u86 86),Z5681,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1924,(R (R Z6747 u64 64) u128 128),Z1924,Z1924⟩,⟨(R u53 Z2756 53),(R Z7465 u47 47),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4578 u60 60) u106 106) u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 Z1276 121),Z5845,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2220,(R Z6989 u47 47),Z2220,Z2220⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z7726 u64 64) u128 128),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5286 u87 87),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,Z6174,Z1447,Z1447⟩,⟨Z2428,(R (R Z7166 u64 64) u128 128),Z2428,Z2428⟩,Z3413⟩,⟨⟨(R u78 Z680 78),(R (R Z5491 u60 60) u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1761,Z6510,Z1761,Z1761⟩,⟨Z2663,(R (R Z7342 u64 64) u128 128),Z2663,Z2663⟩,Z3689⟩,⟨⟨(R u4 Z980 4),(R (R Z5712 u103 103) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1969,Z6823,Z1969,Z1969⟩,⟨(R u53 Z2808 53),Z7490,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4238 u87 87),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1038 53),(R Z5752 u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2051,(R Z6898 u47 47),Z2051,Z2051⟩,⟨Z2897,(R Z7579 u31 31),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4681 u60 60) u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1329,Z5974,Z1329,Z1329⟩,⟨Z2246,(R (R Z7030 u64 64) u128 128),Z2246,Z2246⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R (R Z7786 u31 31) u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z5337 u60 60) u124 124),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u32 Z1504 32),Z6294,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2487,Z7204,Z2487,Z2487⟩,Z3536⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),(R Z5549 u106 106),(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R u4 Z1833 4),Z6630,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2721 53),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4374,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1150 u31 31),(R Z5781 u106 106),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R Z2081 u103 103),(R Z6928 u110 110),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u57 Z2921 57),(R (R Z7651 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4724 u60 60) u124 124),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1373,Z6046,Z1373,Z1373⟩,⟨Z2304,Z7071,Z2304,Z2304⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z7827 u47 47) u110 110),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z5388,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z6374,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2581,(R Z7260 u31 31),Z2581,Z2581⟩,Z3591⟩,⟨⟨Z859,(R (R Z5585 u60 60) u124 124),Z859,Z859⟩,⟨Z1871,(R (R Z6690 u47 47) u110 110),Z1871,Z1871⟩,⟨(R u117 Z2743 117),(R Z7441 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4524 u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R Z5815 u60 60) u124 124),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2151,Z6964,Z2151,Z2151⟩,⟨(R u121 Z2944 121),(R (R Z7696 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z5266 u87 87) u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1394,Z6114,Z1394,Z1394⟩,⟨Z2350,(R Z7124 u110 110),Z2350,Z2350⟩,Z3341⟩,⟨⟨Z599,Z5429,Z599,Z599⟩,⟨(R u65 Z1703 65),Z6462,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,(R Z7290 u47 47),Z2623,Z2623⟩,Z3649⟩,⟨⟨Z945,Z5691,Z945,Z945⟩,⟨Z1939,(R (R Z6763 u64 64) u128 128),Z1939,Z1939⟩,⟨(R u53 (R u22 Z2760 22) 53),(R Z7475 u110 110),(R u53 (R u22 Z2760 22) 53),(R u53 (R u22 Z2760 22) 53)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4600,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1282,(R (R Z5854 u60 60) u124 124),Z1282,Z1282⟩,⟨Z2225,(R Z6998 u47 47),Z2225,Z2225⟩,⟨(R u57 Z3012 57),(R (R Z7732 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5295 u60 60) u87 87) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1471 u31 31),Z6194,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2448 u103 103),(R (R Z7172 u64 64) u128 128),(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3422⟩,⟨⟨(R u78 Z686 78),(R (R Z5503 u60 60) u124 124),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1765,(R (R Z6530 u64 64) u128 128),Z1765,Z1765⟩,⟨Z2670,(R Z7358 u110 110),Z2670,Z2670⟩,Z3707⟩,⟨⟨(R u4 Z987 4),(R (R (R Z5722 u60 60) u103 103) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1974 u110 110),Z6833,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2818 53),(R Z7508 u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4246 u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1082 22),(R Z5759 u106 106),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2056,(R Z6908 u31 31),Z2056,Z2056⟩,⟨(R Z2906 u128 128),(R Z7588 u31 31),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z219 65),Z4686,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1335,Z5990,Z1335,Z1335⟩,⟨(R Z2266 u60 60),(R Z7034 u47 47),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3179 u64 64),(R (R (R (R Z7793 u31 31) u64 64) u110 110) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z535,(R (R Z5360 u60 60) u124 124),Z535,Z535⟩,⟨(R u32 (R u22 Z1511 22) 32),Z6310,(R u32 (R u22 Z1511 22) 32),(R u32 (R u22 Z1511 22) 32)⟩,⟨(R Z2502 u110 110),(R Z7234 u110 110),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3542⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5557,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u4 Z1838 4),Z6646,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2726 53),(R Z7407 u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4412 u60 60) u124 124),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1155 u31 31),(R Z5788 u106 106),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u57 Z2089 57),Z6936,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2928 57),(R (R Z7666 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z5200 u87 87),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1378,Z6074,Z1378,Z1378⟩,⟨Z2320,(R Z7079 u47 47),Z2320,Z2320⟩,⟨Z3257,(R (R Z7836 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R u4 Z566 4),Z5401,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1620 32),Z6394,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2598,Z7267,Z2598,Z2598⟩,Z3596⟩,⟨⟨Z892,(R Z5663 u106 106),Z892,Z892⟩,⟨(R u53 Z1888 53),(R (R Z6710 u64 64) u128 128),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2748 117),(R (R Z7452 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3783⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4541 u60 60) u103 103) u124 124),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u57 Z1248 57),(R (R Z5825 u60 60) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2161,(R Z6973 u31 31),Z2161,Z2161⟩,⟨(R u57 Z2952 57),Z7706,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z5273 u87 87) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1418 u60 60),Z6130,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2356,Z7132,Z2356,Z2356⟩,Z3355⟩,⟨⟨(R u78 Z632 78),(R Z5462 u103 103),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1729,Z6471,Z1729,Z1729⟩,⟨Z2645,(R Z7298 u31 31),Z2645,Z2645⟩,Z3675⟩,⟨⟨(R Z966 u87 87),Z5697,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1948,Z6787,Z1948,Z1948⟩,⟨(R u117 Z2780 117),(R Z7480 u47 47),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4624,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1300,(R (R Z5861 u60 60) u124 124),Z1300,Z1300⟩,⟨Z2232,(R (R Z7006 u31 31) u47 47),Z2232,Z2232⟩,⟨(R u121 Z3036 121),(R Z7751 u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5305 u87 87),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1476,Z6214,Z1476,Z1476⟩,⟨(R (R Z2452 u79 79) u103 103),Z7182,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3462⟩,⟨⟨(R u78 Z695 78),Z5524,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1789,Z6550,Z1789,Z1789⟩,⟨Z2693,(R (R Z7367 u31 31) u47 47),Z2693,Z2693⟩,Z3713⟩,⟨⟨(R u68 Z1002 68),(R Z5730 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1998 u47 47),(R Z6850 u31 31),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2822 53),Z7525,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4298,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1093 22),(R (R (R Z5765 u60 60) u106 106) u124 124),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2071,(R Z6913 u110 110),Z2071,Z2071⟩,⟨(R Z2910 u128 128),(R (R Z7626 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4700 u60 60) u124 124),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1339,Z6010,Z1339,Z1339⟩,⟨Z2275,Z7038,Z2275,Z2275⟩,⟨Z3183,(R (R Z7807 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R Z544 u79 79),(R (R (R Z5370 u60 60) u103 103) u124 124),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u78 Z1532 78),Z6330,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7239 u31 31),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3570⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5569 u60 60) u124 124),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u68 Z1854 68),(R Z6662 u47 47),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2735 53),Z7428,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4480,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u32 Z1191 32),Z5800,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 Z2121 121),Z6940,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2932 121),(R (R (R Z7684 u64 64) u110 110) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z5210 u87 87),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1386,(R Z6086 u110 110),Z1386,Z1386⟩,⟨Z2336,(R Z7091 u110 110),Z2336,Z2336⟩,⟨(R Z3261 u128 128),(R (R Z7842 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),Z5407,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z6422,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2602,(R Z7275 u47 47),Z2602,Z2602⟩,Z3617⟩,⟨⟨(R Z911 u86 86),(R Z5670 u106 106),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u117 Z1907 117),(R Z6728 u47 47),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2752 117),(R (R (R Z7460 u31 31) u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3791⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4556 u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 Z1268 121),(R (R Z5835 u60 60) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2212 u47 47),(R (R Z6981 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2956 57),(R (R Z7717 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z384,(R Z5281 u87 87),Z384,Z384⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z6154 u110 110),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2365,(R (R (R Z7144 u31 31) u64 64) u128 128),Z2365,Z2365⟩,Z3375⟩,⟨⟨Z644,(R Z5471 u106 106),Z644,Z644⟩,⟨Z1738,(R (R Z6490 u64 64) u128 128),Z1738,Z1738⟩,⟨Z2659,(R Z7303 u110 110),Z2659,Z2659⟩,Z3682⟩,⟨⟨Z970,(R (R Z5705 u60 60) u124 124),Z970,Z970⟩,⟨Z1957,Z6800,Z1957,Z1957⟩,⟨(R u117 Z2785 117),(R (R (R Z7485 u64 64) u110 110) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3835⟩⟩,⟨⟨⟨Z175,Z4652,Z175,Z175⟩,⟨Z1310,(R (R Z5869 u60 60) u124 124),Z1310,Z1310⟩,⟨Z2236,(R Z7013 u47 47),Z2236,Z2236⟩,⟨(R u121 Z3040 121),(R Z7760 u47 47),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z440,(R (R (R Z5310 u60 60) u87 87) u124 124),Z440,Z440⟩,⟨Z1495,Z6234,Z1495,Z1495⟩,⟨Z2467,Z7191,Z2467,Z2467⟩,Z3489⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5536 u103 103),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R Z1816 u103 103),(R (R Z6565 u64 64) u128 128),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2704,(R Z7380 u47 47),Z2704,Z2704⟩,Z3722⟩,⟨⟨(R u68 Z1010 68),(R Z5741 u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2030,(R (R (R Z6880 u64 64) u110 110) u128 128),Z2030,Z2030⟩,⟨Z2859,(R (R Z7535 u31 31) u110 110),Z2859,Z2859⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3962 u60 60) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1023,(R Z5748 u103 103),Z1023,Z1023⟩,⟨Z2039,Z6886,Z2039,Z2039⟩,⟨(R Z2883 u64 64),(R (R Z7566 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z206 65),Z4668,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1320,Z5962,Z1320,Z1320⟩,⟨Z2241,(R (R Z7026 u64 64) u128 128),Z2241,Z2241⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7768 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z478 78),(R Z5329 u103 103),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1500,Z6274,Z1500,Z1500⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z7198 u110 110),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3530⟩,⟨⟨(R u15 Z710 15),(R Z5543 u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1827 4),Z6602,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2716 u124 124),(R (R Z7392 u47 47) u110 110),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4308,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1101 22),(R (R (R Z5776 u60 60) u106 106) u124 124),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R Z2078 u103 103),Z6924,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z2918 57),(R Z7643 u31 31),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z290 15),(R (R Z4721 u60 60) u124 124),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1368,Z6034,Z1368,Z1368⟩,⟨(R Z2293 u124 124),Z7053,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3209 u110 110),(R (R Z7817 u64 64) u128 128),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u4 Z554 4),(R Z5380 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1592,Z6350,Z1592,Z1592⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7253 u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3585⟩,⟨⟨(R u65 Z849 65),(R (R Z5581 u60 60) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1863 68),(R Z6678 u47 47),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2740 117),(R Z7435 u31 31),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4504 u60 60) u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z1231 u86 86) u87 87),(R (R Z5811 u60 60) u124 124),(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨(R Z2131 u106 106),Z6947,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2938 121),Z7692,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z5255 u60 60) u87 87) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1391,Z6102,Z1391,Z1391⟩,⟨(R Z2346 u110 110),Z7120,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3335,(R (R (R (R Z7850 u47 47) u64 64) u110 110) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z5416 u60 60) u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1694 65),(R (R Z6446 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2610,(R (R Z7286 u64 64) u128 128),Z2610,Z2610⟩,Z3637⟩,⟨⟨Z917,(R (R Z5684 u60 60) u124 124),Z917,Z917⟩,⟨Z1933,Z6749,Z1933,Z1933⟩,⟨(R u53 (R u22 Z2757 22) 53),(R (R Z7467 u64 64) u128 128),(R u53 (R u22 Z2757 22) 53),(R u53 (R u22 Z2757 22) 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4579 u60 60) u106 106) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u121 Z1277 121),(R (R Z5847 u60 60) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2221,(R (R Z6991 u64 64) u128 128),Z2221,Z2221⟩,⟨Z2999,(R (R Z7727 u47 47) u110 110),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z404 1),(R Z5288 u87 87),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1453,Z6178,Z1453,Z1453⟩,⟨Z2430,(R (R Z7167 u47 47) u110 110),Z2430,Z2430⟩,Z3415⟩,⟨⟨(R u78 Z681 78),Z5494,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1762 u106 106),Z6514,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2665,Z7343,Z2665,Z2665⟩,Z3690⟩,⟨⟨(R u4 Z982 4),(R (R (R (R Z5714 u60 60) u103 103) u106 106) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1971 u110 110),(R Z6825 u110 110),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2809 53),Z7502,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4241 u60 60) u87 87) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1067 117),(R Z5753 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2052,(R (R Z6900 u64 64) u128 128),Z2052,Z2052⟩,⟨Z2898,Z7580,Z2898,Z2898⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4682 u60 60) u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1330,Z5978,Z1330,Z1330⟩,⟨Z2253,(R (R Z7031 u47 47) u110 110),Z2253,Z2253⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7788 u31 31) u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z517,Z5338,Z517,Z517⟩,⟨(R u22 Z1505 22),Z6298,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2489,Z7205,Z2489,Z2489⟩,Z3538⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),(R Z5550 u106 106),(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R u4 Z1834 4),Z6634,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2722 53),(R (R Z7397 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4406,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1151 u31 31),(R (R (R Z5783 u60 60) u106 106) u124 124),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2082,(R (R Z6931 u64 64) u128 128),Z2082,Z2082⟩,⟨(R u57 Z2922 57),(R (R Z7656 u31 31) u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R (R Z4725 u60 60) u124 124),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1374,Z6050,Z1374,Z1374⟩,⟨(R Z2316 u47 47),Z7074,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z7831 u47 47) u64 64) u128 128),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z5391,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z6378,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2582,(R (R Z7261 u31 31) u110 110),Z2582,Z2582⟩,Z3593⟩,⟨⟨Z864,Z5586,Z864,Z864⟩,⟨(R u53 Z1874 53),(R Z6694 u110 110),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2744 117),(R (R Z7443 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4536 u103 103),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1235,Z5818,Z1235,Z1235⟩,⟨Z2154,(R Z6967 u110 110),Z2154,Z2154⟩,⟨(R u121 Z2945 121),(R (R Z7701 u31 31) u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z5268 u87 87) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1395 32),Z6118,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2351,(R (R Z7127 u64 64) u128 128),Z2351,Z2351⟩,Z3351⟩,⟨⟨(R u15 Z614 15),(R Z5444 u106 106),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1706,Z6466,Z1706,Z1706⟩,⟨Z2634,(R (R (R Z7291 u47 47) u64 64) u128 128),Z2634,Z2634⟩,Z3651⟩,⟨⟨Z952,Z5693,Z952,Z952⟩,⟨Z1942,(R Z6775 u110 110),Z1942,Z1942⟩,⟨(R u53 Z2761 53),(R Z7476 u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4604,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1288,Z5855,Z1288,Z1288⟩,⟨Z2226,(R (R Z7000 u64 64) u128 128),Z2226,Z2226⟩,⟨(R u57 Z3013 57),(R (R Z7738 u31 31) u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5296 u87 87),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1472,(R Z6197 u31 31),Z1472,Z1472⟩,⟨(R (R Z2449 u79 79) u103 103),Z7177,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3424⟩,⟨⟨(R u78 Z689 78),(R (R Z5506 u60 60) u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1776,(R Z6533 u31 31),Z1776,Z1776⟩,⟨Z2679,(R (R Z7361 u64 64) u128 128),Z2679,Z2679⟩,Z3708⟩,⟨⟨(R u4 Z989 4),(R Z5723 u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1975 u110 110),(R Z6835 u110 110),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2819 53),(R (R Z7511 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4270 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1087 22),(R Z5760 u106 106),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2067,Z6909,Z2067,Z2067⟩,⟨(R Z2907 u128 128),(R (R Z7596 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z225,Z4688,Z225,Z225⟩,⟨Z1336,Z5998,Z1336,Z1336⟩,⟨(R Z2267 u60 60),(R (R (R Z7035 u47 47) u64 64) u128 128),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R Z3180 u64 64),(R (R (R (R Z7795 u31 31) u47 47) u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z540 u79 79),Z5362,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u32 Z1513 32),Z6318,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7235 u47 47),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3543⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5560,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u68 Z1848 68),(R (R Z6650 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2728 53),Z7418,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3743⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4416,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1182,(R (R Z5793 u60 60) u124 124),Z1182,Z1182⟩,⟨(R u57 Z2095 57),(R Z6937 u31 31),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2929 57),(R (R Z7672 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5205 u60 60) u87 87) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1379,Z6077,Z1379,Z1379⟩,⟨(R Z2321 u47 47),(R (R Z7081 u64 64) u128 128),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R Z3258 u128 128),(R (R Z7837 u47 47) u110 110),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u68 Z574 68),Z5403,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1623 32),(R (R Z6398 u64 64) u128 128),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2599,(R Z7268 u110 110),Z2599,Z2599⟩,Z3613⟩,⟨⟨Z894,(R Z5664 u106 106),Z894,Z894⟩,⟨(R u53 Z1891 53),Z6719,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2749 117),(R Z7456 u31 31),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4542 u60 60) u103 103) u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u57 Z1250 57),(R (R Z5829 u60 60) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2189,Z6976,Z2189,Z2189⟩,⟨(R u57 Z2953 57),Z7707,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R (R Z5274 u60 60) u87 87) u106 106) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1422,Z6142,Z1422,Z1422⟩,⟨Z2359,(R Z7133 u110 110),Z2359,Z2359⟩,Z3357⟩,⟨⟨(R u78 Z633 78),(R Z5467 u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1734,Z6474,Z1734,Z1734⟩,⟨Z2646,Z7299,Z2646,Z2646⟩,Z3677⟩,⟨⟨Z967,Z5698,Z967,Z967⟩,⟨Z1949,(R Z6789 u110 110),Z1949,Z1949⟩,⟨(R u117 Z2781 117),(R (R Z7482 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4637 u60 60) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1302,(R (R Z5863 u60 60) u124 124),Z1302,Z1302⟩,⟨Z2233,(R (R (R Z7008 u31 31) u64 64) u128 128),Z2233,Z2233⟩,⟨(R u121 Z3037 121),(R (R Z7753 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5307 u60 60) u87 87) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1485,(R Z6218 u110 110),Z1485,Z1485⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z7184 u110 110),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3464⟩,⟨⟨(R u78 Z699 78),(R (R Z5529 u60 60) u124 124),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1813 u103 103),(R Z6554 u110 110),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2695,(R (R (R Z7369 u31 31) u64 64) u128 128),Z2695,Z2695⟩,Z3718⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z5735 u60 60) u103 103) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2001 u47 47),(R (R (R Z6855 u31 31) u64 64) u128 128),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2833 117),Z7526,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4301 u60 60) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1097 22),(R Z5766 u106 106),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z2072,(R Z6914 u47 47),Z2072,Z2072⟩,⟨(R Z2911 u128 128),(R (R (R Z7631 u47 47) u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u78 Z269 78),Z4704,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1340,(R Z6014 u110 110),Z1340,Z1340⟩,⟨(R (R Z2289 u106 106) u124 124),Z7042,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R Z7811 u64 64) u128 128),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R Z545 u79 79),(R Z5371 u103 103),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1533,(R Z6334 u110 110),Z1533,Z1533⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7244 u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3574⟩,⟨⟨(R u1 Z814 1),Z5573,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1857 68),Z6666,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2736 53),(R Z7430 u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3758⟩⟩,⟨⟨⟨Z88,Z4488,Z88,Z88⟩,⟨(R u32 (R u22 Z1197 22) 32),Z5802,(R u32 (R u22 Z1197 22) 32),(R u32 (R u22 Z1197 22) 32)⟩,⟨(R u121 Z2123 121),Z6941,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2933 121),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z5211 u87 87) u103 103),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1387,(R Z6090 u47 47),Z1387,Z1387⟩,⟨Z2339,Z7108,Z2339,Z2339⟩,⟨Z3263,(R (R Z7843 u47 47) u110 110),Z3263,Z3263⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z5409 u60 60) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1659,Z6426,Z1659,Z1659⟩,⟨Z2606,(R Z7279 u110 110),Z2606,Z2606⟩,Z3618⟩,⟨⟨(R Z913 u86 86),Z5675,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u117 Z1914 117),(R (R Z6730 u64 64) u128 128),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2753,Z7462,Z2753,Z2753⟩,Z3792⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4560 u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u121 Z1270 121),(R (R Z5836 u60 60) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2215 u47 47),Z6982,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2977 121),(R Z7719 u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z387,(R (R (R Z5282 u60 60) u87 87) u124 124),Z387,Z387⟩,⟨(R Z1444 u124 124),Z6162,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R Z2370 u14 14),(R (R Z7151 u64 64) u128 128),(R Z2370 u14 14),(R Z2370 u14 14)⟩,Z3376⟩,⟨⟨Z645,(R (R Z5478 u60 60) u124 124),Z645,Z645⟩,⟨Z1744,(R (R Z6492 u64 64) u128 128),Z1744,Z1744⟩,⟨Z2660,(R Z7304 u47 47),Z2660,Z2660⟩,Z3684⟩,⟨⟨(R u4 Z973 4),(R (R Z5706 u60 60) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1962,(R (R Z6805 u64 64) u128 128),Z1962,Z1962⟩,⟨(R u117 Z2787 117),(R Z7486 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4661 u60 60) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1313,(R (R Z5870 u60 60) u124 124),Z1313,Z1313⟩,⟨Z2237,(R (R Z7015 u64 64) u128 128),Z2237,Z2237⟩,⟨(R u121 Z3041 121),(R (R Z7762 u64 64) u128 128),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R Z461 u14 14),(R (R (R Z5311 u60 60) u87 87) u124 124),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1496,Z6238,Z1496,Z1496⟩,⟨Z2469,Z7192,Z2469,Z2469⟩,Z3493⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5538 u103 103),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1817 u103 103),(R (R Z6566 u64 64) u128 128),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2705,(R Z7384 u110 110),Z2705,Z2705⟩,Z3724⟩,⟨⟨(R u68 Z1012 68),(R Z5742 u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2032,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2032,Z2032⟩,⟨Z2865,(R (R (R Z7538 u31 31) u64 64) u128 128),Z2865,Z2865⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4190 u87 87),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 (R u22 Z1027 22) 53),(R (R (R Z5750 u60 60) u103 103) u124 124),(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨Z2044,Z6893,Z2044,Z2044⟩,⟨Z2891,Z7568,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z207 65),Z4676,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1326,Z5966,Z1326,Z1326⟩,⟨Z2242,(R Z7027 u110 110),Z2242,Z2242⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7775 u31 31) u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z5330 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u32 Z1501 32),(R Z6278 u110 110),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z7199 u47 47),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3531⟩,⟨⟨(R u15 Z716 15),(R Z5547 u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1828 4),(R Z6614 u110 110),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2717 u124 124),(R Z7393 u110 110),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4354,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1102 22),(R Z5778 u106 106),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R Z2079 u103 103),Z6925,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2919 57),Z7646,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4722 u60 60) u124 124),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1370,Z6038,Z1370,Z1370⟩,⟨(R (R Z2294 u106 106) u124 124),Z7060,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3211,(R (R Z7822 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z555 4),(R Z5381 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z6358,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2560,(R Z7254 u47 47),Z2560,Z2560⟩,Z3586⟩,⟨⟨(R u65 Z851 65),Z5582,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1864 68),Z6682,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2741 117),Z7439,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4506,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R (R Z1232 u86 86) u87 87) u96 96),Z5812,(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R (R Z1232 u86 86) u87 87) u96 96)⟩,⟨Z2147,Z6953,Z2147,Z2147⟩,⟨(R u121 Z2942 121),(R Z7693 u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z5256 u87 87),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1392,Z6106,Z1392,Z1392⟩,⟨Z2347,Z7122,Z2347,Z2347⟩,⟨Z3337,(R (R (R Z7851 u64 64) u110 110) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z592 68),Z5417,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1698 65),Z6453,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,(R (R Z7287 u47 47) u110 110),Z2611,Z2611⟩,Z3641⟩,⟨⟨Z935,Z5685,Z935,Z935⟩,⟨Z1935,(R Z6760 u110 110),Z1935,Z1935⟩,⟨(R u53 Z2758 53),Z7469,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4580 u60 60) u106 106) u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1279 121),(R (R Z5850 u60 60) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,(R Z6992 u31 31),Z2222,Z2222⟩,⟨(R u57 Z3010 57),(R (R (R Z7729 u64 64) u110 110) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5289 u60 60) u87 87) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1469 u31 31),Z6186,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2433,(R (R (R Z7169 u64 64) u110 110) u128 128),Z2433,Z2433⟩,Z3417⟩,⟨⟨(R u78 Z683 78),(R (R Z5496 u60 60) u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1763 u106 106),(R Z6518 u110 110),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2666,(R Z7349 u110 110),Z2666,Z2666⟩,Z3691⟩,⟨⟨(R u4 Z984 4),(R (R Z5715 u103 103) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1972 u110 110),(R (R Z6828 u64 64) u128 128),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2810 53),(R Z7503 u31 31),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4242 u60 60) u87 87) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1069 117),(R Z5755 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2053,Z6906,Z2053,Z2053⟩,⟨Z2901,Z7586,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4683 u60 60) u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1331,Z5982,Z1331,Z1331⟩,⟨Z2255,(R Z7032 u110 110),Z2255,Z2255⟩,⟨Z3158,(R (R (R Z7790 u31 31) u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z522,Z5339,Z522,Z522⟩,⟨Z1507,Z6302,Z1507,Z1507⟩,⟨Z2498,Z7228,Z2498,Z2498⟩,Z3539⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),Z5555,(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨(R u4 Z1836 4),(R Z6638 u110 110),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2724 53),(R Z7402 u31 31),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4409 u60 60) u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1153 u31 31),(R (R (R Z5786 u60 60) u106 106) u124 124),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2083,Z6934,Z2083,Z2083⟩,⟨(R u57 Z2926 57),(R (R Z7657 u31 31) u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R (R Z4726 u60 60) u124 124),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1375,Z6054,Z1375,Z1375⟩,⟨(R Z2318 u47 47),Z7077,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R Z7832 u64 64) u128 128),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z5394 u60 60) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1617 32),Z6382,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2583,(R (R Z7262 u31 31) u47 47),Z2583,Z2583⟩,Z3594⟩,⟨⟨(R u22 Z882 22),(R (R (R Z5660 u60 60) u103 103) u124 124),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R u53 Z1879 53),(R (R (R Z6698 u64 64) u110 110) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2745 117),(R Z7444 u31 31),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4538 u103 103),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u57 Z1239 57),(R (R Z5820 u60 60) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2157,(R (R Z6970 u64 64) u128 128),Z2157,Z2157⟩,⟨Z2946,(R (R Z7702 u31 31) u47 47),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z5269 u87 87) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1400 32),Z6122,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2353,Z7129,Z2353,Z2353⟩,Z3352⟩,⟨⟨(R u15 Z615 15),(R (R Z5451 u60 60) u124 124),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1712,Z6469,Z1712,Z1712⟩,⟨Z2635,(R (R Z7292 u64 64) u128 128),Z2635,Z2635⟩,Z3671⟩,⟨⟨Z958,Z5694,Z958,Z958⟩,⟨Z1945,(R Z6784 u31 31),Z1945,Z1945⟩,⟨(R u53 (R u22 Z2762 22) 53),(R (R Z7478 u64 64) u128 128),(R u53 (R u22 Z2762 22) 53),(R u53 (R u22 Z2762 22) 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4609 u60 60) u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1296,(R (R Z5857 u60 60) u124 124),Z1296,Z1296⟩,⟨Z2228,(R Z7004 u31 31),Z2228,Z2228⟩,⟨(R u57 Z3014 57),(R (R (R Z7740 u31 31) u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5300 u60 60) u87 87) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1473 u31 31),Z6206,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R Z2450 u79 79),(R Z7179 u31 31),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3425⟩,⟨⟨(R u78 Z690 78),(R (R Z5507 u60 60) u124 124),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1782,(R Z6534 u31 31),Z1782,Z1782⟩,⟨Z2689,(R Z7365 u31 31),Z2689,Z2689⟩,Z3710⟩,⟨⟨(R u4 Z990 4),(R Z5726 u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1976 u110 110),(R (R Z6838 u64 64) u128 128),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2820 53),Z7516,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4276 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1088 22),(R Z5761 u106 106),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2068,Z6910,Z2068,Z2068⟩,⟨Z2908,(R (R Z7601 u31 31) u110 110),Z2908,Z2908⟩⟩,⟨⟨Z228,(R (R Z4697 u60 60) u124 124),Z228,Z228⟩,⟨Z1337,Z6002,Z1337,Z1337⟩,⟨(R Z2268 u60 60),(R (R Z7036 u64 64) u128 128),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R Z3181 u64 64),(R (R (R Z7796 u31 31) u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z541 u79 79),(R Z5365 u103 103),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 (R u22 Z1515 22) 32),Z6322,(R u32 (R u22 Z1515 22) 32),(R u32 (R u22 Z1515 22) 32)⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z7237 u64 64) u128 128),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3563⟩,⟨⟨(R u78 Z797 78),(R (R Z5563 u60 60) u124 124),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u68 Z1851 68),Z6654,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2729 53),Z7424,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3746⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4472 u103 103),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u32 (R u22 Z1184 22) 32),Z5794,(R u32 (R u22 Z1184 22) 32),(R u32 (R u22 Z1184 22) 32)⟩,⟨(R u57 Z2100 57),Z6938,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2930 121),(R (R Z7677 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z5206 u87 87),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1381,Z6078,Z1381,Z1381⟩,⟨Z2332,Z7084,Z2332,Z2332⟩,⟨(R Z3259 u128 128),(R (R (R Z7839 u64 64) u110 110) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z5405 u60 60) u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z6402,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2600,(R Z7269 u47 47),Z2600,Z2600⟩,Z3614⟩,⟨⟨Z899,(R Z5665 u106 106),Z899,Z899⟩,⟨(R u117 Z1903 117),Z6725,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2750 117),(R (R Z7457 u31 31) u110 110),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4544 u60 60) u103 103) u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u57 Z1251 57),Z5830,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2198,(R Z6978 u110 110),Z2198,Z2198⟩,⟨(R u57 Z2954 57),(R Z7708 u110 110),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z5275 u87 87) u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1423,Z6146,Z1423,Z1423⟩,⟨Z2360,(R (R Z7136 u64 64) u128 128),Z2360,Z2360⟩,Z3359⟩,⟨⟨(R u78 Z634 78),(R Z5468 u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1735,(R Z6478 u110 110),Z1735,Z1735⟩,⟨Z2648,Z7301,Z2648,Z2648⟩,Z3679⟩,⟨⟨(R Z968 u87 87),(R (R Z5699 u60 60) u124 124),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1951,(R Z6790 u47 47),Z1951,Z1951⟩,⟨(R u117 Z2782 117),(R (R Z7483 u47 47) u110 110),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3831⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4639 u60 60) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1305,(R (R Z5866 u60 60) u124 124),Z1305,Z1305⟩,⟨Z2234,Z7011,Z2234,Z2234⟩,⟨(R u121 Z3038 121),(R Z7755 u110 110),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5308 u87 87),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1487,(R Z6222 u47 47),Z1487,Z1487⟩,⟨Z2454,(R (R Z7187 u64 64) u128 128),Z2454,Z2454⟩,Z3465⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5530,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1814 u103 103),(R Z6558 u47 47),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2698,Z7372,Z2698,Z2698⟩,Z3719⟩,⟨⟨(R u68 Z1006 68),(R Z5739 u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2002 u47 47),(R (R Z6862 u64 64) u128 128),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2834 117),(R Z7527 u110 110),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4302 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1098 22),(R Z5769 u106 106),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2073,(R (R Z6916 u64 64) u128 128),Z2073,Z2073⟩,⟨(R u57 Z2914 57),Z7633,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4710 u60 60) u124 124),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1341,(R Z6018 u47 47),Z1341,Z1341⟩,⟨(R Z2290 u106 106),Z7045,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3206 u128 128),(R (R Z7812 u47 47) u110 110),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z546,(R Z5372 u103 103),Z546,Z546⟩,⟨(R u78 Z1536 78),(R Z6338 u47 47),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7245 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3575⟩,⟨⟨(R u65 Z840 65),(R (R Z5574 u60 60) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1859 68),(R (R Z6670 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2737 117),(R Z7431 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4501 u60 60) u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u32 Z1200 32),(R (R Z5804 u60 60) u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2125 121),(R Z6942 u110 110),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2934 121),(R (R Z7687 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z5219 u60 60) u87 87) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1388,Z6094,Z1388,Z1388⟩,⟨(R Z2342 u110 110),Z7110,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3317,(R (R (R Z7845 u64 64) u110 110) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z5412 u60 60) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u1 Z1663 1),Z6430,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2607,(R (R Z7282 u64 64) u128 128),Z2607,Z2607⟩,Z3619⟩,⟨⟨Z914,(R (R Z5677 u60 60) u124 124),Z914,Z914⟩,⟨(R u117 Z1917 117),Z6740,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2754 53),Z7463,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3797⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4564 u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 Z1271 121),(R (R Z5840 u60 60) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2216,(R Z6983 u31 31),Z2216,Z2216⟩,⟨(R u121 Z2979 121),(R (R Z7722 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5283 u87 87),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z6166 u64 64) u128 128),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R Z2372 u14 14),(R (R Z7157 u64 64) u128 128),(R Z2372 u14 14),(R Z2372 u14 14)⟩,Z3380⟩,⟨⟨(R Z651 u79 79),Z5479,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1750,Z6494,Z1750,Z1750⟩,⟨Z2661,(R (R Z7306 u64 64) u128 128),Z2661,Z2661⟩,Z3686⟩,⟨⟨(R u4 Z976 4),(R (R Z5708 u103 103) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1963,Z6812,Z1963,Z1963⟩,⟨Z2806,(R (R (R Z7487 u47 47) u64 64) u128 128),Z2806,Z2806⟩,Z3841⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4662 u60 60) u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1316,(R (R Z5872 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2238,(R Z7019 u47 47),Z2238,Z2238⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7763 u47 47) u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z462 u14 14),(R Z5312 u87 87),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1497,Z6246,Z1497,Z1497⟩,⟨Z2472,(R Z7193 u31 31),Z2472,Z2472⟩,Z3505⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R (R Z5539 u60 60) u103 103) u124 124),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1818,(R (R Z6568 u64 64) u128 128),Z1818,Z1818⟩,⟨(R Z2713 u124 124),(R (R Z7387 u64 64) u128 128),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3725⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z5744 u60 60) u103 103) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2033,(R (R Z6883 u64 64) u128 128),Z2033,Z2033⟩,⟨Z2878,(R Z7542 u110 110),Z2878,Z2878⟩,Z3884⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27480 ok27480)
