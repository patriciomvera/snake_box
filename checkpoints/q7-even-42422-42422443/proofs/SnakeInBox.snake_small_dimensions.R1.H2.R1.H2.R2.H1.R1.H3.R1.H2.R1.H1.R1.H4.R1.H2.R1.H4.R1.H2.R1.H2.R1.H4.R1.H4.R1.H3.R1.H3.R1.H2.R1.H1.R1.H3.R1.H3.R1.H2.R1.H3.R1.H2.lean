import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s23634 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 125353386082380) (lf 90119) (lf 90119)) (node (lf 11215841098488869093392) (lf 1144039658134208588) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332287348821) (lf 140747555176470) (lf 53332287348821) (lf 53332287348821)) (lf 1720444884832075838)) (node (node (lf 11476787339) (lf 11543347244) (lf 11476787339) (lf 11476787339)) (node (lf 12819325099) (lf 90166597746724) (lf 12819325099) (lf 12819325099)) (node (lf 16040911015) (lf 1153022671488221232) (lf 16040911015) (lf 16040911015)) (lf 3473719)) (node (node (lf 14564139161) (lf 954865381221548086) (lf 14564139161) (lf 14564139161)) (node (lf 5436416071) (lf 122056796831756) (lf 5436416071) (lf 5436416071)) (lf 7449927759) (lf 3457383)) (node (node (lf 12416589993) (lf 14362001484) (lf 12416589993) (lf 12416589993)) (node (lf 101553901350691461298454544) (lf 855766396733407252) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 7852564565) (lf 12080685108))) (node (node (node (lf 1597575) (lf 1026937272199315540) (lf 1597575) (lf 1597575)) (node (lf 3959857203) (lf 9298194958719975735382) (lf 3959857203) (lf 3959857203)) (node (lf 1558312547387064394) (lf 882802288551657504) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 141304291885296)) (node (node (lf 1187857) (lf 98967723868206) (lf 1187857) (lf 1187857)) (node (lf 4228309039) (lf 124806918275128) (lf 4228309039) (lf 4228309039)) (node (lf 892971) (lf 140749836877880) (lf 892971) (lf 892971)) (lf 3547567)) (node (node (lf 1297089471455625232) (lf 117653516156982) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5302231115) (lf 855761998686879758) (lf 5302231115) (lf 5302231115)) (lf 1657386792662171728) (lf 3424627)) (node (node (lf 12550758563) (lf 139651802185806) (lf 12550758563) (lf 12550758563)) (node (lf 14698586323) (lf 828759092217905172) (lf 14698586323) (lf 14698586323)) (lf 7986798679) (lf 117656670355510))) (node (node (node (lf 188423) (lf 1026940570734198874) (lf 188423) (lf 188423)) (node (lf 33538661720085) (lf 17181925388) (lf 33538661720085) (lf 33538661720085)) (node (lf 1144036915530088654) (lf 140750776483872) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3293453)) (node (node (lf 1543675923) (lf 95663954690094) (lf 1543675923) (lf 1543675923)) (node (lf 14161600707) (lf 138003609010238) (lf 14161600707) (lf 14161600707)) (node (lf 1958091) (lf 999913479236878398) (lf 1958091) (lf 1958091)) (lf 3244369)) (node (node (lf 125906229436579) (lf 113262180548666) (lf 125906229436579) (lf 125906229436579)) (node (lf 12249124497688531337228) (lf 140747018076174) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 141303419117745) (lf 3408255)) (node (node (lf 129754184655012) (lf 14630518874) (lf 129754184655012) (lf 129754184655012)) (node (lf 14295916741) (lf 122060286918676) (lf 14295916741) (lf 14295916741)) (lf 17248985305) (lf 1026922978682372154))) (node (node (node (lf 1384583) (lf 1080990363466727526) (lf 1384583) (lf 1384583)) (node (lf 93696104730988573316399126) (lf 137998776107030) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1859747) (lf 1153025969217847332) (lf 1859747) (lf 1859747)) (lf 3195173)) (node (node (lf 963853893275631750) (lf 12080382004) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1630279) (lf 17181925598) (lf 1630279) (lf 1630279)) (node (lf 8389501005) (lf 1153040265822011472) (lf 8389501005) (lf 8389501005)) (lf 3440987)) (node (node (lf 1035923583082487942) (lf 8855364999165921312826) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 122609439662223) (lf 122055320633358) (lf 122609439662223) (lf 122609439662223)) (lf 2007251) (lf 1035922481221517356)) (node (node (lf 131404458762415) (lf 138553901154406) (lf 131404458762415) (lf 131404458762415)) (node (lf 119311441649815) (lf 792716001816215574) (lf 119311441649815) (lf 119311441649815)) (lf 2089211) (lf 15436144742)))) (node (node (node (node (lf 286731) (lf 138547391594572) (lf 286731) (lf 286731)) (node (lf 132503030849705) (lf 8855419053356566134862) (lf 132503030849705) (lf 132503030849705)) (node (lf 12691792317210438467608) (lf 7969876227838769135638) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 141304358887615)) (node (node (lf 9887652990688889487364) (lf 119858310889516) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 68723570860085) (lf 140752723410980) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892581) (lf 999903582692556848) (lf 1892581) (lf 1892581)) (lf 3227961)) (node (node (lf 1532043) (lf 1135009369000722486) (lf 1532043) (lf 1532043)) (node (lf 5973352521) (lf 936845484885409804) (lf 5973352521) (lf 5973352521)) (lf 7449731119) (lf 3391851)) (node (node (lf 3154485291) (lf 15435874380) (lf 3154485291) (lf 3154485291)) (node (lf 131955422773448) (lf 140747554865172) (lf 131955422773448) (lf 131955422773448)) (lf 2007269) (lf 98965106819124))) (node (node (node (lf 1335443) (lf 1135023663390621780) (lf 1335443) (lf 1335443)) (node (lf 12148170899) (lf 9372081016405773746266) (lf 12148170899) (lf 12148170899)) (node (lf 1794259) (lf 855785088431357984) (lf 1794259) (lf 1794259)) (lf 3514795)) (node (node (lf 5435957263) (lf 102266258800686) (lf 5435957263) (lf 5435957263)) (node (lf 140200551866543) (lf 104460248924220) (lf 140200551866543) (lf 140200551866543)) (node (lf 909355) (lf 999917876880801848) (lf 909355) (lf 909355)) (lf 3260741)) (node (node (lf 11476967587) (lf 981902372551442486) (lf 11476967587) (lf 11476967587)) (node (lf 6107521035) (lf 6124994650483552600078) (lf 6107521035) (lf 6107521035)) (lf 1657386792661942320) (lf 3449251)) (node (node (lf 33538393350181) (lf 125358553464916) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430134467) (lf 936849882931986452) (lf 14430134467) (lf 14430134467)) (lf 2023655) (lf 9060483126))) (node (node (node (lf 1237127) (lf 1135026961791287386) (lf 1237127) (lf 1237127)) (node (lf 101167217918116) (lf 140754333843470) (lf 101167217918116) (lf 101167217918116)) (node (lf 139652943757518) (lf 140751984590880) (lf 139652943757518) (lf 139652943757518)) (lf 3178773)) (node (node (lf 14161207443) (lf 9298194936729743179822) (lf 14161207443) (lf 14161207443)) (node (lf 55530505183301) (lf 1022435875822960708) (lf 55530505183301) (lf 55530505183301)) (node (lf 2056395) (lf 140752388079678) (lf 2056395) (lf 2056395)) (lf 3408215)) (node (node (lf 8412490009117514285188) (lf 12483035194) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12322920481182758551566) (lf 747675607495917582) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 958547) (lf 3539327)) (node (node (lf 26941189316623) (lf 138553095848026) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443416773) (lf 792716001010778134) (lf 16443416773) (lf 16443416773)) (lf 16443449529) (lf 13825531982))) (node (node (node (lf 1384581) (lf 1144052852743716988) (lf 1384581) (lf 1384581)) (node (lf 1405154423310975000) (lf 138003608682518) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 107598678076771388835266596) (lf 7674638259462424887334) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3260711)) (node (node (lf 1677910037) (lf 138550545711156) (lf 1677910037) (lf 1677910037)) (node (lf 113812943986883) (lf 122055320256524) (lf 113812943986883) (lf 113812943986883)) (lf 16980517101) (lf 3318163)) (node (node (lf 3288670247) (lf 9298113878533520130106) (lf 3288670247) (lf 3288670247)) (node (lf 8191291231262545068174) (lf 1153025967741452302) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2023635) (lf 837765197128482862)) (node (node (lf 105015105872015) (lf 139654889193596) (lf 105015105872015) (lf 105015105872015)) (node (lf 118211661586583) (lf 1153018271696814102) (lf 118211661586583) (lf 118211661586583)) (lf 1711436586065756268) (lf 16107233392)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954876379760590926) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 797232803100295312) (lf 9371972926716181774420) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564384921) (lf 1153035863883120662) (lf 14564384921) (lf 14564384921)) (lf 9445881521099734106334)) (node (node (lf 5301985295) (lf 131952938975276) (lf 5301985295) (lf 5301985295)) (node (lf 1423205656064065580) (lf 1022424878693253158) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1974501) (lf 999913478297354288) (lf 1974501) (lf 1974501)) (lf 3391803)) (node (node (lf 14698373259) (lf 14362001462) (lf 14698373259) (lf 14698373259)) (node (lf 1646791) (lf 14898659340) (lf 1646791) (lf 1646791)) (lf 17114718439) (lf 3539307)) (node (node (lf 3959775243) (lf 116562057658446) (lf 3959775243) (lf 3959775243)) (node (lf 1080978823360086160) (lf 114354578259988) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 16980549813) (lf 98965106982964))) (node (node (node (lf 106501) (lf 117656804655190) (lf 106501) (lf 106501)) (node (lf 1482805) (lf 9298194966416557129828) (lf 1482805) (lf 1482805)) (node (lf 1794261) (lf 14898659360) (lf 1794261) (lf 1794261)) (lf 3211529)) (node (node (lf 3288604689) (lf 117659421818926) (lf 3288604689) (lf 3288604689)) (node (lf 139650796044462) (lf 114355853721660) (lf 139650796044462) (lf 139650796044462)) (node (lf 109412288176133264657432618) (lf 140750642249788) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3375437)) (node (node (lf 12013887651) (lf 1135024762163740726) (lf 12013887651) (lf 12013887651)) (node (lf 14698504387) (lf 7674521152677973508110) (lf 14698504387) (lf 14698504387)) (lf 132507191877809) (lf 3391869)) (node (node (lf 90673421238057828838834188) (lf 139652204838996) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1744981) (lf 17180360724) (lf 1744981) (lf 1744981)) (lf 16577781975) (lf 138547525812278))) (node (node (node (lf 598033) (lf 126452897726560) (lf 598033) (lf 598033)) (node (lf 134152566751396) (lf 6644269076) (lf 134152566751396) (lf 134152566751396)) (node (lf 193520556703776) (lf 7010555471708161441828) (lf 193520556703776) (lf 193520556703776)) (lf 3293461)) (node (node (lf 10182836929063844724740) (lf 837768493180338228) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 97926681115941660810297348) (lf 1022431477910601798) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941613) (lf 1153035866970128452) (lf 1941613) (lf 1941613)) (lf 3539287)) (node (node (lf 1368103) (lf 138550948364346) (lf 1368103) (lf 1368103)) (node (lf 114912858300559) (lf 7010555459613533536270) (lf 114912858300559) (lf 114912858300559)) (lf 974899) (lf 11543814188)) (node (node (lf 91277957943850287122169870) (lf 16107044960) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12618104419557713788998) (lf 122055857274902) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 1777849) (lf 14362402902))) (node (node (node (lf 1646737) (lf 95669054717996) (lf 1646737) (lf 1646737)) (node (lf 1531963) (lf 6644269088) (lf 1531963) (lf 1531963)) (node (lf 16443547813) (lf 999900283486535718) (lf 16443547813) (lf 16443547813)) (lf 3522863)) (node (node (lf 2214797333) (lf 1080962874132234292) (lf 2214797333) (lf 2214797333)) (node (lf 127008023044291) (lf 17180033036) (lf 127008023044291) (lf 127008023044291)) (lf 16980484269) (lf 3514795)) (node (node (lf 3825606697) (lf 1080966172667281466) (lf 3825606697) (lf 3825606697)) (node (lf 8781650092016033906830) (lf 999913476015652878) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1859795) (lf 927837189810274350)) (node (node (lf 8781442908838841073806) (lf 1035945568885194828) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804116066455) (lf 7969822184643240591382) (lf 135804116066455) (lf 135804116066455)) (lf 14020088513050675347516) (lf 17046757502)))) (node (node (node (node (lf 1597573) (lf 1135020364855738446) (lf 1597573) (lf 1597573)) (node (lf 1080961229026295952) (lf 9371927891819419615318) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1794139) (lf 122056796831776) (lf 1794139) (lf 1794139)) (lf 17249067261)) (node (node (lf 783705509597364358) (lf 1135001672419475500) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 69823216705591) (lf 936845487771353136) (lf 69823216705591) (lf 69823216705591)) (node (lf 1974441) (lf 140752387964976) (lf 1974441) (lf 1974441)) (lf 3522875)) (node (node (lf 4228128783) (lf 15435874358) (lf 4228128783) (lf 4228128783)) (node (lf 14564335817) (lf 140751447654412) (lf 14564335817) (lf 14564335817)) (lf 17114718383) (lf 3457393)) (node (node (lf 11611234443) (lf 125358150811726) (lf 11611234443) (lf 11611234443)) (node (lf 6107603027) (lf 936838887815544852) (lf 6107603027) (lf 6107603027)) (lf 2023543) (lf 1089590))) (node (node (node (lf 1351813) (lf 1135024762768031830) (lf 1351813) (lf 1351813)) (node (lf 33538930286629) (lf 124806381305868) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610245099727) (lf 140750239547424) (lf 122610245099727) (lf 122610245099727)) (lf 3326217)) (node (node (lf 14026940559) (lf 126455514972206) (lf 14026940559) (lf 14026940559)) (node (lf 13356277955) (lf 17181728828) (lf 13356277955) (lf 13356277955)) (node (lf 1941707) (lf 122060286918716) (lf 1941707) (lf 1941707)) (lf 3440975)) (node (node (lf 88253503491431971867082756) (lf 139646433230902) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388872717) (lf 792711602964267022) (lf 44535388872717) (lf 44535388872717)) (lf 132507057660081) (lf 3506557)) (node (node (lf 1062946280693907620) (lf 126458199326806) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 64327135043605) (lf 140750642249748) (lf 64327135043605) (lf 64327135043605)) (lf 2023641) (lf 102263507484730))) (node (node (node (lf 79791760605869320014184452) (lf 1080989263820882020) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34638307581975) (lf 17181728788) (lf 34638307581975) (lf 34638307581975)) (node (lf 811043) (lf 7674674287159932289060) (lf 811043) (lf 811043)) (lf 3490079)) (node (node (lf 3691175955) (lf 113261777895476) (lf 3691175955) (lf 3691175955)) (node (lf 1026930679425286276) (lf 140752723771472) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584194605) (lf 999917877820325958) (lf 7584194605) (lf 7584194605)) (lf 3293529)) (node (node (lf 127005338427555) (lf 102261024456762) (lf 127005338427555) (lf 127005338427555)) (node (lf 122609573945487) (lf 7010591488410552565774) (lf 122609573945487) (lf 122609573945487)) (lf 111830139851395718072385586) (lf 963864887183458348)) (node (node (lf 105015240155303) (lf 131956697071716) (lf 105015240155303) (lf 105015240155303)) (node (lf 119311441748167) (lf 7305658333195195957270) (lf 119311441748167) (lf 119311441748167)) (lf 1040507) (lf 1106016))) (node (node (node (lf 7379454317793767374980) (lf 11543167020) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11585104750433446281258) (lf 17181728800) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 13208400242012121219142) (lf 999903582021468198) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3309873)) (node (node (lf 5972959257) (lf 1144013269855109172) (lf 5972959257) (lf 5972959257)) (node (lf 8486466154191170060422) (lf 96760244731916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8523751535) (lf 3457381)) (node (node (lf 1384615) (lf 9372026955618059157562) (lf 1384615) (lf 1384615)) (node (lf 62128917192783) (lf 140752387686414) (lf 62128917192783) (lf 62128917192783)) (lf 2007157) (lf 1026916381612605486)) (node (node (lf 1450033) (lf 1144034160575987788) (lf 1450033) (lf 1450033)) (node (lf 9076770979996205891734) (lf 891795194289553430) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2089087) (lf 117656670355532))))) (node (node (node (node (node (lf 155655) (lf 126452763508812) (lf 155655) (lf 155655)) (node (lf 11216124826914795094032) (lf 1144040757645852748) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53332287348761) (lf 7674701301061115166742) (lf 53332287348761) (lf 53332287348761)) (lf 14093884496544902529086)) (node (node (lf 13624270987) (lf 113261241024556) (lf 13624270987) (lf 13624270987)) (node (lf 12550824107) (lf 124805576097828) (lf 12550824107) (lf 12550824107)) (node (lf 15503777959) (lf 855780690384879664) (lf 15503777959) (lf 15503777959)) (lf 3522871)) (node (node (lf 118759605084310) (lf 981886979388424246) (lf 118759605084310) (lf 118759605084310)) (node (lf 5973286983) (lf 140748494503948) (lf 5973286983) (lf 5973286983)) (lf 7449927727) (lf 3506535)) (node (node (lf 1450153) (lf 14630469708) (lf 1450153) (lf 1450153)) (node (lf 101553901350691461164236816) (lf 936831191234035732) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 7852564533) (lf 12080021511))) (node (node (node (lf 1204363) (lf 1035944471454072916) (lf 1204363) (lf 1204363)) (node (lf 3959873587) (lf 1026940568519573594) (lf 3959873587) (lf 3959873587)) (node (lf 14967070931) (lf 936845484885409824) (lf 14967070931) (lf 14967070931)) (lf 3162371)) (node (node (lf 1140973581) (lf 8412526041208705155118) (lf 1140973581) (lf 1140973581)) (node (lf 69823216672815) (lf 1022424879901212728) (lf 69823216672815) (lf 69823216672815)) (node (lf 909411) (lf 999903583229427768) (lf 909411) (lf 909411)) (lf 3178821)) (node (node (lf 1335331) (lf 6443073590) (lf 1335331) (lf 1335331)) (node (lf 6107537483) (lf 936826793187508238) (lf 6107537483) (lf 6107537483)) (lf 1657386792662171696) (lf 3473779)) (node (node (lf 12550758539) (lf 117661971955796) (lf 12550758539) (lf 12550758539)) (node (lf 14295916739) (lf 936845484885409812) (lf 14295916739) (lf 14295916739)) (lf 7986798647) (lf 119855693643830))) (node (node (node (lf 319495) (lf 1026940570868416602) (lf 319495) (lf 319495)) (node (lf 93091568025196665124454420) (lf 1022408384407977998) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610177982670) (lf 972891874627551264) (lf 122610177982670) (lf 122610177982670)) (lf 3326221)) (node (node (lf 10109185075051545919507) (lf 8486430111093989425198) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 14161633475) (lf 140754334236734) (lf 14161633475) (lf 14161633475)) (node (lf 1958059) (lf 1153035866567475262) (lf 1958059) (lf 1958059)) (lf 3424597)) (node (node (lf 99517413531813) (lf 116560715481146) (lf 99517413531813) (lf 99517413531813)) (node (lf 1695823) (lf 6493992582353198022670) (lf 1695823) (lf 1695823)) (lf 9445818464107209818288) (lf 3441023)) (node (node (lf 1433647) (lf 125358956118106) (lf 1433647) (lf 1433647)) (node (lf 14564368581) (lf 140751984590868) (lf 14564368581) (lf 14564368581)) (lf 17248985273) (lf 1135009369605242938))) (node (node (node (lf 1646727) (lf 1135033558861054054) (lf 1646727) (lf 1646727)) (node (lf 1515577) (lf 1022424877619511318) (lf 1515577) (lf 1515577)) (node (lf 1876069) (lf 7674728330355460833316) (lf 1876069) (lf 1876069)) (lf 3260709)) (node (node (lf 117657945956486) (lf 125356405981236) (lf 117657945956486) (lf 117657945956486)) (node (lf 56630687948871) (lf 78067473170444) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389500973) (lf 140752388227152) (lf 8389500973) (lf 8389500973)) (lf 3473755)) (node (node (lf 1035923583015338118) (lf 9298086856935755857978) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131405532684431) (lf 140747018305550) (lf 131405532684431) (lf 131405532684431)) (lf 2007219) (lf 1135001673023848492)) (node (node (lf 131403519221903) (lf 139653412798566) (lf 131403519221903) (lf 131403519221903)) (node (lf 135804250415255) (lf 7010555464011580047382) (lf 135804250415255) (lf 135804250415255)) (lf 2056411) (lf 16107044869)))) (node (node (node (node (lf 548875) (lf 138547525812300) (lf 548875) (lf 548875)) (node (lf 132503030849681) (lf 1144027563506270286) (lf 132503030849681) (lf 132503030849681)) (node (lf 12691792317210304249880) (lf 999907978994302998) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 141304358756543)) (node (node (lf 9887797105876965343236) (lf 11543511084) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 68723570860077) (lf 140754334023716) (lf 68723570860077) (lf 68723570860077)) (node (lf 1974503) (lf 1153025970023153712) (lf 1974503) (lf 1974503)) (lf 3277113)) (node (node (lf 1794187) (lf 622646) (lf 1794187) (lf 1794187)) (node (lf 13490512069) (lf 122057602236428) (lf 13490512069) (lf 13490512069)) (lf 17114734831) (lf 3441003)) (node (node (lf 3959791659) (lf 16107044940) (lf 3959791659) (lf 3959791659)) (node (lf 114912791167120) (lf 96760244731924) (lf 114912791167120) (lf 114912791167120)) (lf 2007253) (lf 927840488345157684))) (node (node (node (lf 1597587) (lf 1144030862511161428) (lf 1597587) (lf 1597587)) (node (lf 12550824099) (lf 1144039658134208608) (lf 12550824099) (lf 12550824099)) (node (lf 1794251) (lf 122058139172896) (lf 1794251) (lf 1794251)) (lf 3547567)) (node (node (lf 2214731789) (lf 11677564974) (lf 2214731789) (lf 2214731789)) (node (lf 12819316910) (lf 107758783856700) (lf 12819316910) (lf 12819316910)) (node (lf 811083) (lf 140752388030520) (lf 811083) (lf 811083)) (lf 3342661)) (node (node (lf 12013838499) (lf 117654187327542) (lf 12013838499) (lf 12013838499)) (node (lf 13893198019) (lf 6493929531958414721038) (lf 13893198019) (lf 13893198019)) (lf 1657386792527724592) (lf 3187075)) (node (node (lf 26941055082509) (lf 126458065109076) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 140749836845076) (lf 14430134419) (lf 14430134419)) (lf 2023639) (lf 125353251864630))) (node (node (node (lf 1368199) (lf 1135026961925505114) (lf 1368199) (lf 1368199)) (node (lf 1098979476296319140) (lf 124805575901204) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1144036915530088654) (lf 17181687840) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3195157)) (node (node (lf 1466515) (lf 12080037940) (lf 1466515) (lf 1466515)) (node (lf 55531042086981) (lf 124809469526084) (lf 55531042086981) (lf 55531042086981)) (node (lf 2056363) (lf 999907982081310788) (lf 2056363) (lf 2056363)) (lf 3424599)) (node (node (lf 8412526037914533249156) (lf 125356808634426) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12322920480632667160590) (lf 7674593210272011567118) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 958515) (lf 119855827861509)) (node (node (lf 34637904994319) (lf 139652607492186) (lf 34637904994319) (lf 34637904994319)) (node (lf 1098997070630109380) (lf 828744798566613014) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 2105561) (lf 14228168788))) (node (node (node (lf 1646725) (lf 1144052852877934716) (lf 1646725) (lf 1646725)) (node (lf 12416622761) (lf 140747555495958) (lf 12416622761) (lf 12416622761)) (node (lf 15906676933) (lf 1153018272770555942) (lf 15906676933) (lf 15906676933)) (lf 3457325)) (node (node (lf 2214797335) (lf 139650057355316) (lf 2214797335) (lf 2214797335)) (node (lf 118211393167559) (lf 140747017928716) (lf 118211393167559) (lf 118211393167559)) (lf 16175177901) (lf 3375457)) (node (node (lf 3825541159) (lf 8043744288718243676218) (lf 3825541159) (lf 3825541159)) (node (lf 8781587041621250719886) (lf 999906878945787918) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2023603) (lf 11678031918)) (node (node (lf 131404458745999) (lf 1080977167783411788) (lf 131404458745999) (lf 131404458745999)) (node (lf 135804653068487) (lf 7010591492808599076886) (lf 135804653068487) (lf 135804653068487)) (lf 14020088513050675347516) (lf 16912523388)))) (node (node (node (node (lf 1138821) (lf 963883579015348302) (lf 1138821) (lf 1138821)) (node (lf 1080961229026328744) (lf 981902372954128470) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14564368585) (lf 999917874599100438) (lf 14564368585) (lf 14564368585)) (lf 9445881521099734106302)) (node (node (lf 81605370723237347941498886) (lf 138550008840236) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1564735) (lf 140754334040102) (lf 1564735) (lf 1564735)) (node (lf 1876169) (lf 1153035865627951152) (lf 1876169) (lf 1876169)) (lf 3440955)) (node (node (lf 119859250872458) (lf 14630469686) (lf 119859250872458) (lf 119859250872458)) (node (lf 14027399365) (lf 17180360716) (lf 14027399365) (lf 14027399365)) (lf 16040911055) (lf 3285391)) (node (node (lf 11745468587) (lf 117661569302606) (lf 11745468587) (lf 11745468587)) (node (lf 131955422724240) (lf 118753161642004) (lf 131955422724240) (lf 131955422724240)) (lf 16443547861) (lf 1026919680013271092))) (node (node (node (lf 172037) (lf 1026938371845161046) (lf 172037) (lf 172037)) (node (lf 31339638579237) (lf 16845135932) (lf 31339638579237) (lf 31339638579237)) (node (lf 2072795) (lf 17180360736) (lf 2072795) (lf 2072795)) (lf 3227913)) (node (node (lf 5436088337) (lf 119858445107246) (lf 5436088337) (lf 5436088337)) (node (lf 17047216302) (lf 118753900298300) (lf 17047216302) (lf 17047216302)) (node (lf 1958125) (lf 140750776483900) (lf 1958125) (lf 1958125)) (lf 3457357)) (node (node (lf 8338730055520019054755) (lf 1026940568519524406) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698504331) (lf 999881590177972238) (lf 14698504331) (lf 14698504331)) (lf 17248952557) (lf 3416479)) (node (node (lf 97318390292645) (lf 119861129461846) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972369429) (lf 122058541875220) (lf 48933972369429) (lf 48933972369429)) (lf 2105591) (lf 139647037456438))) (node (node (node (lf 335897) (lf 138547525812320) (lf 335897) (lf 335897)) (node (lf 134152768102564) (lf 15234203668) (lf 134152768102564) (lf 134152768102564)) (node (lf 827491) (lf 7674638258362913259556) (lf 827491) (lf 827491)) (lf 3326229)) (node (node (lf 10182981044251920580612) (lf 8855274923874838855732) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 97926681115943860034904068) (lf 140754334302278) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7584194661) (lf 1153040265016705092) (lf 7584194661) (lf 7584194661)) (lf 3211609)) (node (node (lf 56628540203047) (lf 139650460008506) (lf 56628540203047) (lf 56628540203047)) (node (lf 122609573945543) (lf 7674638246268285353998) (lf 122609573945543) (lf 122609573945543)) (lf 811091) (lf 11543830572)) (node (node (lf 91277957943850287122137102) (lf 16912449632) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12618104419557713788950) (lf 140747554947094) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 1153056760913395896) (lf 14630821978))) (node (node (node (lf 1384601) (lf 9371729710346070769708) (lf 1384601) (lf 1384601)) (node (lf 94905178124558541550665770) (lf 15234203680) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15369543845) (lf 1153022670817132582) (lf 15369543845) (lf 15369543845)) (lf 3211569)) (node (node (lf 3825410069) (lf 8043744285419708792884) (lf 3825410069) (lf 3825410069)) (node (lf 127008023109831) (lf 792716001010696204) (lf 127008023109831) (lf 127008023109831)) (lf 1135039063399366828) (lf 3375461)) (node (node (lf 11342766245) (lf 1135009369001033786) (lf 11342766245) (lf 11342766245)) (node (lf 1712209) (lf 1153035863346249742) (lf 1712209) (lf 1712209)) (lf 1859763) (lf 954858787440328750)) (node (node (lf 8781505959783715651726) (lf 1080981565829988428) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9076798002144061571270) (lf 999900282412793878) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1711436585663037500) (lf 113258757996620)))) (node (node (node (node (lf 1138823) (lf 963886877550231636) (lf 1138823) (lf 1138823)) (node (lf 1080961228892078224) (lf 1026938369496318038) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1558312547387064394) (lf 792724797103849504) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 141304359002353)) (node (node (lf 927820697673220230) (lf 927836087681400876) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4228341807) (lf 140752723509296) (lf 4228341807) (lf 4228341807)) (node (lf 1080990369708572840) (lf 855785088431390776) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3244349)) (node (node (lf 4228046863) (lf 16107044918) (lf 4228046863) (lf 4228046863)) (node (lf 1712329) (lf 17181687820) (lf 1712329) (lf 1712329)) (lf 16040714415) (lf 3482023)) (node (node (lf 11745452195) (lf 126457662455886) (lf 11745452195) (lf 11745452195)) (node (lf 5704933395) (lf 792724797103849492) (lf 5704933395) (lf 5704933395)) (lf 8523800679) (lf 1105974))) (node (node (node (lf 1613957) (lf 1135024762902249558) (lf 1613957) (lf 1613957)) (node (lf 33538930286613) (lf 124807723646988) (lf 33538930286613) (lf 33538930286613)) (node (lf 140202699612375) (lf 936856480001851424) (lf 140202699612375) (lf 140202699612375)) (lf 3195149)) (node (node (lf 14027202705) (lf 131953073193006) (lf 14027202705) (lf 14027202705)) (node (lf 13624713411) (lf 17181925436) (lf 13624713411) (lf 13624713411)) (node (lf 1941675) (lf 140751984590908) (lf 1941675) (lf 1941675)) (lf 3457359)) (node (node (lf 88255274414891845003001860) (lf 1135033558256894006) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12249124497688531386436) (lf 828740400520101902) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 17248952529) (lf 3539325)) (node (node (lf 1062946280693907620) (lf 131955757547606) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12544308436063486623812) (lf 122059078811668) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 2023609) (lf 954865384510095418))) (node (node (node (lf 1106053) (lf 1135032459483644004) (lf 1106053) (lf 1106053)) (node (lf 93696104730989123407855654) (lf 17181925396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1876195) (lf 936838887815741476) (lf 1876195) (lf 1876195)) (lf 3522847)) (node (node (lf 5838921751) (lf 116560312827956) (lf 5838921751) (lf 5838921751)) (node (lf 8412670170696942895236) (lf 140754334384208) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8389501029) (lf 1153040265150922822) (lf 8389501029) (lf 8389501029)) (lf 3342681)) (node (node (lf 783718705347707014) (lf 1026922976333365306) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 131405666967695) (lf 999900281875922958) (lf 131405666967695) (lf 131405666967695)) (lf 2023669) (lf 981879285692973100)) (node (node (lf 97318524477583) (lf 138553766936676) (lf 97318524477583) (lf 97318524477583)) (node (lf 122610110881991) (lf 999890386807996438) (lf 122610110881991) (lf 122610110881991)) (lf 1007707) (lf 15301910628))) (node (node (node (lf 1138699) (lf 1144008871808253996) (lf 1138699) (lf 1138699)) (node (lf 11585104751532957909034) (lf 17181925408) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 13208400242012121219110) (lf 1153025969352065062) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424565)) (node (node (lf 5973155865) (lf 8855464075059188760628) (lf 5973155865) (lf 5973155865)) (node (lf 8486466157489772093574) (lf 114354578259980) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 7584211023) (lf 3506533)) (node (node (lf 11879653541) (lf 9372080998813587701818) (lf 11879653541) (lf 11879653541)) (node (lf 62127843418185) (lf 82465519747092) (lf 62127843418185) (lf 62127843418185)) (lf 8389566565) (lf 1035923580867362862)) (node (node (lf 62125695688749) (lf 125351037239372) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798002144061472918) (lf 936831191234347030) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1720444884832141422) (lf 119855827861580))))) (node (node (node (node (node (lf 548871) (lf 126452897726540) (lf 548871) (lf 548871)) (node (lf 97318524526737) (lf 1135039055815114828) (lf 97318524526737) (lf 97318524526737)) (node (lf 103971162662587912732344344) (lf 999903580947726358) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 141304358953183)) (node (node (lf 1400971) (lf 116559775957036) (lf 1400971) (lf 1400971)) (node (lf 1126004372998078634) (lf 1022424878559035428) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9076870067985174806694) (lf 122057602334768) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178809)) (node (node (lf 1532051) (lf 102261024309302) (lf 1532051) (lf 1532051)) (node (lf 5436416069) (lf 855780690384781324) (lf 5436416069) (lf 5436416069)) (lf 8523735119) (lf 3539303)) (node (node (lf 1515689) (lf 786508) (lf 1515689) (lf 1515689)) (node (lf 132505178595529) (lf 972859988789870612) (lf 132505178595529) (lf 132505178595529)) (lf 7852433461) (lf 12080701492))) (node (node (node (lf 1335435) (lf 1035944471588290644) (lf 1335435) (lf 1335435)) (node (lf 12550840499) (lf 1144034160576036954) (lf 12550840499) (lf 12550840499)) (node (lf 14967070923) (lf 122057602236448) (lf 14967070923) (lf 14967070923)) (lf 3227907)) (node (node (lf 2214731791) (lf 8855247898978539700270) (lf 2214731791) (lf 2214731791)) (node (lf 8523341879) (lf 140752723574840) (lf 8523341879) (lf 8523341879)) (node (lf 1007727) (lf 999913478834225208) (lf 1007727) (lf 1007727)) (lf 3195205)) (node (node (lf 2617548835) (lf 125351037075510) (lf 2617548835) (lf 2617548835)) (node (lf 6107553867) (lf 122055320305678) (lf 6107553867) (lf 6107553867)) (lf 13577312605488510795824) (lf 3506547)) (node (node (lf 1417261) (lf 119860995244116) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 140749299908628) (lf 14295916691) (lf 14295916691)) (lf 7986667575) (lf 119855827861558))) (node (node (node (lf 581639) (lf 1035947770123173978) (lf 581639) (lf 581639)) (node (lf 101716973740197) (lf 78071969841166) (lf 101716973740197) (lf 101716973740197)) (node (lf 139652943790294) (lf 122059749982240) (lf 139652943790294) (lf 139652943790294)) (lf 3162383)) (node (node (lf 1237139) (lf 7896161322331974303790) (lf 1237139) (lf 1237139)) (node (lf 8338874188302428700867) (lf 1022425980218163268) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859787) (lf 999917877283455038) (lf 1859787) (lf 1859787)) (lf 3473749)) (node (node (lf 125906229502117) (lf 117660227125306) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535523106831) (lf 999889286759481358) (lf 44535523106831) (lf 44535523106831)) (lf 974965) (lf 3473791)) (node (node (lf 26941189349391) (lf 126458467762266) (lf 26941189349391) (lf 26941189349391)) (node (lf 16443449557) (lf 17181687828) (lf 16443449557) (lf 16443449557)) (lf 2007257) (lf 1089612))) (node (node (node (lf 1187973) (lf 1135033558995271782) (lf 1187973) (lf 1187973)) (node (lf 11511025036863824265240) (lf 1022431474689376278) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 13134604257418382426180) (lf 1153029267752779812) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3309861)) (node (node (lf 117657878806662) (lf 126455917625396) (lf 117657878806662) (lf 117657878806662)) (node (lf 98531217821732469624815622) (lf 792711602964119564) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315497005) (lf 140752388292696) (lf 7315497005) (lf 7315497005)) (lf 3490139)) (node (node (lf 1384489) (lf 7896161328929044070458) (lf 1384489) (lf 1384489)) (node (lf 131406606491791) (lf 7674701296663068655630) (lf 131406606491791) (lf 131406606491791)) (lf 2056439) (lf 1144008872278605868)) (node (node (lf 105015105904807) (lf 138554572243056) (lf 105015105904807) (lf 105015105904807)) (node (lf 122609976631495) (lf 7969786155846221561878) (lf 122609976631495) (lf 122609976631495)) (lf 2056379) (lf 16107217008)))) (node (node (node (node (lf 286739) (lf 139646903238732) (lf 286739) (lf 286739)) (node (lf 132503030833321) (lf 9372026966613175435342) (lf 132503030833321) (lf 132503030833321)) (node (lf 14564384981) (lf 1153030366324899862) (lf 14564384981) (lf 14564384981)) (lf 140204310257855)) (node (node (lf 9887797121270329483268) (lf 125355869110316) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 68723570810925) (lf 1022418281623388198) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892553) (lf 1153029268558086192) (lf 1892553) (lf 1892553)) (lf 3309881)) (node (node (lf 1794235) (lf 13825065014) (lf 1794235) (lf 1794235)) (node (lf 14027399367) (lf 140749299908620) (lf 14027399367) (lf 14027399367)) (lf 16175194319) (lf 3457387)) (node (node (lf 3959808043) (lf 16912449612) (lf 3959808043) (lf 3959808043)) (node (lf 1080978823360086160) (lf 101158828113940) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 2007221) (lf 954862085975212084))) (node (node (node (lf 1597603) (lf 1144030862645379156) (lf 1597603) (lf 1597603)) (node (lf 12550824083) (lf 1144046255204073568) (lf 12550824083) (lf 12550824083)) (node (lf 14967070931) (lf 140749836845088) (lf 14967070931) (lf 14967070931)) (lf 3383707)) (node (node (lf 3288473613) (lf 113261375242286) (lf 3288473613) (lf 3288473613)) (node (lf 139650796044462) (lf 124807723647036) (lf 139650796044462) (lf 139650796044462)) (node (lf 811051) (lf 122058541875260) (lf 811051) (lf 811051)) (lf 3162439)) (node (node (lf 11476983971) (lf 1026938369496236086) (lf 11476983971) (lf 11476983971)) (node (lf 14698537163) (lf 6789077437138304417806) (lf 14698537163) (lf 14698537163)) (lf 17248952559) (lf 3219847)) (node (node (lf 33538393350157) (lf 131955623329876) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698569923) (lf 114354578489364) (lf 14698569923) (lf 14698569923)) (lf 17114783975) (lf 131950321729590))) (node (node (node (lf 1630343) (lf 1144034161180262490) (lf 1630343) (lf 1630343)) (node (lf 134152768102578) (lf 124805710135316) (lf 134152768102578) (lf 134152768102578)) (node (lf 53332287299617) (lf 7010510435711887654948) (lf 53332287299617) (lf 53332287299617)) (lf 3227925)) (node (node (lf 1728659) (lf 1080962874132054068) (lf 1728659) (lf 1728659)) (node (lf 97926090784102505085681668) (lf 140752723673156) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1663147) (lf 1153030369411907652) (lf 1663147) (lf 1663147)) (lf 3473751)) (node (node (lf 8412526040113556504708) (lf 126456320278586) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912858300615) (lf 1153012773601722382) (lf 114912858300615) (lf 114912858300615)) (lf 974947) (lf 810742499852582956)) (node (node (lf 34637770711055) (lf 15301640288) (lf 34637770711055) (lf 34637770711055)) (node (lf 1761367) (lf 936831191234117654) (lf 1761367) (lf 1761367)) (lf 2105529) (lf 14228185172))) (node (node (node (lf 1253521) (lf 783720896786710572) (lf 1253521) (lf 1253521)) (node (lf 12416622745) (lf 140754333909014) (lf 12416622745) (lf 12416622745)) (node (lf 15906676901) (lf 7010591501604692099110) (lf 15906676901) (lf 15906676901)) (lf 3440943)) (node (node (lf 3825410071) (lf 963869282075770932) (lf 3825410071) (lf 3825410071)) (node (lf 118211393151171) (lf 107756703088652) (lf 118211393151171) (lf 118211393151171)) (lf 16980484325) (lf 3408225)) (node (node (lf 3288670245) (lf 9298140900131284402234) (lf 3288670245) (lf 3288670245)) (node (lf 8781650092566125297806) (lf 1153029266276384782) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2056403) (lf 11678048302)) (node (node (lf 7010555477762724118670) (lf 1144027563506122828) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609976533143) (lf 7231952421693516349462) (lf 122609976533143) (lf 122609976533143)) (lf 1711436586065756220) (lf 16912539772)))) (node (node (node (node (lf 1204357) (lf 1026933973798649934) (lf 1204357) (lf 1204357)) (node (lf 8855234388183685070992) (lf 8412697199984778100822) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14564368537) (lf 1153040261929697302) (lf 14564368537) (lf 14564368537)) (lf 9445881521099733975230)) (node (node (lf 113811198713999) (lf 139649520484396) (lf 113811198713999) (lf 113811198713999)) (node (lf 34638576148527) (lf 96763667513392) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876137) (lf 999917876343930928) (lf 1876137) (lf 1876137)) (lf 3473723)) (node (node (lf 2214780943) (lf 786486) (lf 2214780943) (lf 2214780943)) (node (lf 14564270277) (lf 122058541875212) (lf 14564270277) (lf 14564270277)) (lf 16040911023) (lf 3375473)) (node (node (lf 11611234467) (lf 119860592590926) (lf 11611234467) (lf 11611234467)) (node (lf 1728595) (lf 14898429972) (lf 1728595) (lf 1728595)) (lf 16443547829) (lf 1026919680147488820))) (node (node (node (lf 303109) (lf 1035945571099918422) (lf 303109) (lf 303109)) (node (lf 33538661834789) (lf 124804636262412) (lf 33538661834789) (lf 33538661834789)) (node (lf 2072789) (lf 936853181466918944) (lf 2072789) (lf 2072789)) (lf 3260681)) (node (node (lf 5436219409) (lf 11677728814) (lf 5436219409) (lf 5436219409)) (node (lf 139650796044462) (lf 14898978876) (lf 139650796044462) (lf 139650796044462)) (node (lf 1941731) (lf 122059749982268) (lf 1941731) (lf 1941731)) (lf 3490125)) (node (node (lf 1351717) (lf 1080983764853276726) (lf 1351717) (lf 1351717)) (node (lf 981897982089117834) (lf 1153003977508569102) (lf 981897982089117834) (lf 981897982089117834)) (lf 16175177937) (lf 3441021)) (node (node (lf 130304007577765) (lf 14362083414) (lf 130304007577765) (lf 130304007577765)) (node (lf 46734814781461) (lf 140750239547412) (lf 46734814781461) (lf 46734814781461)) (lf 17249001689) (lf 12483338298))) (node (node (node (lf 598041) (lf 139647037456480) (lf 598041) (lf 598041)) (node (lf 34638441930791) (lf 124807723646996) (lf 34638441930791) (lf 34638441930791)) (node (lf 843875) (lf 999895885305741348) (lf 843875) (lf 843875)) (lf 3162391)) (node (node (lf 10182981059645284720644) (lf 9297996781644673400884) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 125908377182403) (lf 972891875365814352) (lf 125908377182403) (lf 125908377182403)) (node (lf 8389533805) (lf 140752388128836) (lf 8389533805) (lf 8389533805)) (lf 3227993)) (node (node (lf 88858040197222780681601030) (lf 927843783054819386) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 131405666967751) (lf 999895883829346318) (lf 131405666967751) (lf 131405666967751)) (lf 811059) (lf 94566926090284)) (node (node (lf 91277957943849737030778894) (lf 17046683744) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12618104419007622332438) (lf 999889287296352278) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2056315) (lf 14630838362))) (node (node (node (lf 1646745) (lf 98967589650476) (lf 1646745) (lf 1646745)) (node (lf 11585104751533025091634) (lf 124807723647008) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9003074083391570215076) (lf 855775192826740774) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244337)) (node (node (lf 5972893717) (lf 8412679166894570913844) (lf 5972893717) (lf 5972893717)) (node (lf 7896134315035445444742) (lf 828744798566531084) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1957999) (lf 3391845)) (node (node (lf 11879653543) (lf 1144016568389992506) (lf 11879653543) (lf 11879653543)) (node (lf 53331750412365) (lf 999917874062229518) (lf 53331750412365) (lf 53331750412365)) (lf 1728691) (lf 963865986829303854)) (node (node (lf 8781505959783715618958) (lf 1026940568519524428) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8191327264458147414166) (lf 1153022669743390742) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17249050869) (lf 116557158711372)))) (node (node (node (node (lf 1204359) (lf 981901275925528660) (lf 1204359) (lf 1204359)) (node (lf 1466419) (lf 1144031961552781398) (lf 1466419) (lf 1466419)) (node (lf 190223699632210) (lf 140748628738080) (lf 190223699632210) (lf 190223699632210)) (lf 17249067249)) (node (node (lf 927837190414786694) (lf 9298122878036193493036) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 69823216705583) (lf 140754334122032) (lf 69823216705583) (lf 69823216705583)) (node (lf 909421) (lf 936849882932019256) (lf 909421) (lf 909421)) (lf 3309885)) (node (node (lf 157234323701774) (lf 16912449590) (lf 157234323701774) (lf 157234323701774)) (node (lf 1777865) (lf 675618010907705358) (lf 1777865) (lf 1777865)) (lf 1974385) (lf 3359091)) (node (node (lf 12550791339) (lf 131955220676686) (lf 12550791339) (lf 12550791339)) (node (lf 6107619411) (lf 828753594659684372) (lf 6107619411) (lf 6107619411)) (lf 8523800663) (lf 8926101558))) (node (node (node (lf 1105927) (lf 1144031962157006934) (lf 1105927) (lf 1105927)) (node (lf 64325524332597) (lf 138001863180300) (lf 64325524332597) (lf 64325524332597)) (node (lf 140202699612367) (lf 972885277557686304) (lf 140202699612367) (lf 140202699612367)) (lf 3244301)) (node (node (lf 114361021636750) (lf 138550143057966) (lf 114361021636750) (lf 114361021636750)) (node (lf 14161584323) (lf 1022424880303865918) (lf 14161584323) (lf 14161584323)) (node (lf 1958115) (lf 17181687868) (lf 1958115) (lf 1958115)) (lf 3490127)) (node (node (lf 99517413499043) (lf 1135039055815114806) (lf 99517413499043) (lf 99517413499043)) (node (lf 12248998395249496195084) (lf 936826793187606542) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 17248952497) (lf 3359103)) (node (node (lf 129754184655018) (lf 138552827412566) (lf 129754184655018) (lf 129754184655018)) (node (lf 14564368595) (lf 122059749982228) (lf 14564368595) (lf 14564368595)) (lf 16577667257) (lf 981886982274367546))) (node (node (node (lf 1187975) (lf 1144039658738401380) (lf 1187975) (lf 1187975)) (node (lf 93696104730989123407855638) (lf 82470016352278) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892579) (lf 122056797028388) (lf 1892579) (lf 1892579)) (lf 3211553)) (node (node (lf 84023517546404981246148614) (lf 117659824472116) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1026937276495052932) (lf 140752723837016) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693645) (lf 140752388145222) (lf 7315693645) (lf 7315693645)) (lf 3359067)) (node (node (lf 8486285992611741450374) (lf 1080966172667117626) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 113813078204559) (lf 1153022669206519822) (lf 113813078204559) (lf 113813078204559)) (lf 2056437) (lf 94566926254124)) (node (node (lf 131403519221927) (lf 139653278580836) (lf 131403519221927) (lf 131403519221927)) (node (lf 135804653084887) (lf 1153012774138593302) (lf 135804653084887) (lf 135804653084887)) (lf 1007675) (lf 15301927012))) (node (node (node (lf 1006739467) (lf 102266124582956) (lf 1006739467) (lf 1006739467)) (node (lf 105015911276715) (lf 1022408385884373028) (lf 105015911276715) (lf 105015911276715)) (node (lf 108203214782563297027211302) (lf 999913477626265638) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408183)) (node (node (lf 12416393367) (lf 9371972909123995729972) (lf 12416393367) (lf 12416393367)) (node (lf 1646665) (lf 14898429964) (lf 1646665) (lf 1646665)) (lf 7584210991) (lf 3408231)) (node (node (lf 12416524453) (lf 13825065036) (lf 12416524453) (lf 12416524453)) (node (lf 62128917192781) (lf 792716001010696212) (lf 62128917192781) (lf 62128917192781)) (lf 8389566549) (lf 1080959577006932014)) (node (node (lf 62125695688745) (lf 126450683084876) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076798001593970114710) (lf 972859988790181910) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14093884496544902529086) (lf 9060483148))))) (node (node (node (node (node (lf 155659) (lf 131950455947340) (lf 155659) (lf 155659)) (node (lf 132503030849709) (lf 1144046255204073548) (lf 132503030849709) (lf 132503030849709)) (node (lf 12691760790363645214744) (lf 1153025968278323222) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 141304358887647)) (node (node (lf 1663115) (lf 117659287601196) (lf 1663115) (lf 1663115)) (node (lf 33539064504365) (lf 1130511269615927332) (lf 33539064504365) (lf 33539064504365)) (node (lf 16175128805) (lf 140749300006960) (lf 16175128805) (lf 16175128805)) (lf 3211577)) (node (node (lf 1794195) (lf 1026922976333217846) (lf 1794195) (lf 1794195)) (node (lf 5973286981) (lf 882802288551657484) (lf 5973286981) (lf 5973286981)) (lf 8523735087) (lf 3359083)) (node (node (lf 1400875) (lf 15301640268) (lf 1400875) (lf 1400875)) (node (lf 132505178595473) (lf 122055857192980) (lf 132505178595473) (lf 132505178595473)) (lf 2072821) (lf 98964972601396))) (node (node (node (lf 1597579) (lf 1080980467727859796) (lf 1597579) (lf 1597579)) (node (lf 12148170915) (lf 9371972930014716657754) (lf 12148170915) (lf 12148170915)) (node (lf 1827035) (lf 140749299908640) (lf 1827035) (lf 1827035)) (lf 3416479)) (node (node (lf 3288473615) (lf 11677384750) (lf 3288473615) (lf 3288473615)) (node (lf 8523341871) (lf 140754334187576) (lf 8523341871) (lf 8523341871)) (node (lf 909387) (lf 1153035866164822072) (lf 909387) (lf 909387)) (lf 3227973)) (node (node (lf 11208532131) (lf 139646433067062) (lf 11208532131) (lf 11208532131)) (node (lf 6107521091) (lf 140747017977870) (lf 6107521091) (lf 6107521091)) (lf 13577312605488510795824) (lf 3252619)) (node (node (lf 26941055131661) (lf 14227865684) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698602707) (lf 101159096746004) (lf 14698602707) (lf 14698602707)) (lf 2089207) (lf 8926265398))) (node (node (node (lf 1171591) (lf 1080983766262743130) (lf 1171591) (lf 1171591)) (node (lf 134702591025317) (lf 1022424877082640398) (lf 134702591025317) (lf 134702591025317)) (node (lf 139652943790286) (lf 140751447654432) (lf 139652943790286) (lf 139652943790286)) (lf 3424531)) (node (node (lf 12013723795) (lf 9298122879135705120814) (lf 12013723795) (lf 12013723795)) (node (lf 1613893) (lf 1022431477776384068) (lf 1613893) (lf 1613893)) (node (lf 1859755) (lf 1153040264614051902) (lf 1859755) (lf 1859755)) (lf 3490133)) (node (node (lf 6641602578041397330052) (lf 119859250413626) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12322920481182758551622) (lf 1153011674090078222) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 958563) (lf 3506559)) (node (node (lf 34637904994343) (lf 131956025983066) (lf 34637904994343) (lf 34637904994343)) (node (lf 134704738771141) (lf 747680004065984534) (lf 134704738771141) (lf 134704738771141)) (lf 2007225) (lf 1105996))) (node (node (node (lf 1253509) (lf 1135039056553410672) (lf 1253509) (lf 1253509)) (node (lf 1405154423445192728) (lf 972859989528608790) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 13134604257418382426148) (lf 792724797909237798) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3162407)) (node (node (lf 1253401) (lf 131953475846196) (lf 1253401) (lf 1253401)) (node (lf 98531217821735768159698950) (lf 936826793187459084) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16175177957) (lf 3539291)) (node (node (lf 2751782949) (lf 8412670162993851039802) (lf 2751782949) (lf 2751782949)) (node (lf 8781650092566125297862) (lf 999903580410855438) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2023651) (lf 95666571755566)) (node (node (lf 105015105904783) (lf 139654083887216) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609976631447) (lf 999895884366217238) (lf 122609976631447) (lf 122609976631447)) (lf 2072701) (lf 16107044871)))) (node (node (node (node (lf 548883) (lf 139647037456460) (lf 548883) (lf 548883)) (node (lf 132503030833297) (lf 8412679184486756958292) (lf 132503030833297) (lf 132503030833297)) (node (lf 14564384969) (lf 999913476552523798) (lf 14564384969) (lf 14564384969)) (lf 140203773386943)) (node (node (lf 1171471) (lf 126455380754476) (lf 1171471) (lf 1171471)) (node (lf 1423171021246464044) (lf 91266109374502) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1892521) (lf 1153030368069730352) (lf 1892521) (lf 1892521)) (lf 3359035)) (node (node (lf 14698373267) (lf 14227767350) (lf 14698373267) (lf 14698373267)) (node (lf 14564270279) (lf 140749836845068) (lf 14564270279) (lf 14564270279)) (lf 16175194287) (lf 3506539)) (node (node (lf 3959775267) (lf 17046683724) (lf 3959775267) (lf 3959775267)) (node (lf 131955422773392) (lf 104457765650452) (lf 131955422773392) (lf 131955422773392)) (lf 16980549861) (lf 981883683739484212))) (node (node (node (lf 7158066364012550996100) (lf 981902375571374166) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837768498751226002) (lf 1144052852273938528) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14967070923) (lf 118753161871392) (lf 14967070923) (lf 14967070923)) (lf 3178761)) (node (node (lf 5435957261) (lf 116559910174766) (lf 5435957261) (lf 5435957261)) (node (lf 17047216314) (lf 108858295500860) (lf 17047216314) (lf 17047216314)) (node (lf 614443) (lf 140750239547452) (lf 614443) (lf 614443)) (lf 3342663)) (node (node (lf 12013854883) (lf 1035945568885194806) (lf 12013854883) (lf 12013854883)) (node (lf 13893197963) (lf 7010438366023221690382) (lf 13893197963) (lf 13893197963)) (lf 16175194321) (lf 3375485)) (node (node (lf 33538124849165) (lf 138552693194836) (lf 33538124849165) (lf 33538124849165)) (node (lf 8043744303020015894674) (lf 14898659348) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17114783959) (lf 138547391594550))) (node (node (node (lf 335889) (lf 125353386082400) (lf 335889) (lf 335889)) (node (lf 1098979476296319140) (lf 124806918242324) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 193520556769360) (lf 1153012775078117412) (lf 193520556769360) (lf 193520556769360)) (lf 3277077)) (node (node (lf 46732801122323) (lf 102266661453876) (lf 46732801122323) (lf 46732801122323)) (node (lf 97926681079912863791333380) (lf 140754334285892) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9224444023323630321834) (lf 999913479639531588) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3490135)) (node (node (lf 8412526040113757855876) (lf 131953878499386) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 122609573945547) (lf 792711603769704462) (lf 122609573945547) (lf 122609573945547)) (lf 974931) (lf 810742494416699399)) (node (node (lf 91277957943850287122169894) (lf 15435874400) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48934106488855) (lf 972859988789952534) (lf 48934106488855) (lf 48934106488855)) (lf 17248755897) (lf 14362386518))) (node (node (node (lf 1384593) (lf 6862972516317008347180) (lf 1384593) (lf 1384593)) (node (lf 101716906541208) (lf 124806381305888) (lf 101716906541208) (lf 101716906541208)) (node (lf 16443547845) (lf 7674674288259443916838) (lf 16443547845) (lf 16443547845)) (lf 3457327)) (node (node (lf 5972893719) (lf 1026919677798481972) (lf 5972893719) (lf 5972893719)) (node (lf 127007486173379) (lf 14898331660) (lf 127007486173379) (lf 127007486173379)) (lf 15906676909) (lf 3490145)) (node (node (lf 3825541157) (lf 1026922976333529146) (lf 3825541157) (lf 3825541157)) (node (lf 8781650092566125265038) (lf 1153030365788028942) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2056371) (lf 95666437718062)) (node (node (lf 8781505959783715651750) (lf 1026938369496236108) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804653068439) (lf 7674674279463350894614) (lf 135804653068439) (lf 135804653068439)) (lf 1711436586065690684) (lf 17046741118)))) (node (node (node (node (lf 1335429) (lf 1035941173053407310) (lf 1335429) (lf 1335429)) (node (lf 1080961229026328720) (lf 8486484176279750525014) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 977398781112287384) (lf 140752387751958) (lf 977398781112287384) (lf 977398781112287384)) (lf 9408965512754617893054)) (node (node (lf 113811198697611) (lf 94564443062316) (lf 113811198697611) (lf 113811198697611)) (node (lf 4228341815) (lf 1022424879364341808) (lf 4228341815) (lf 4228341815)) (node (lf 1974473) (lf 1153040263674527792) (lf 1974473) (lf 1974473)) (lf 3506491)) (node (node (lf 4228128791) (lf 15301640246) (lf 4228128791) (lf 4228128791)) (node (lf 1646789) (lf 140750642249740) (lf 1646789) (lf 1646789)) (lf 17114718415) (lf 3408241)) (node (node (lf 12550774955) (lf 13825212494) (lf 12550774955) (lf 12550774955)) (node (lf 5839167571) (lf 17180131348) (lf 5839167571) (lf 5839167571)) (lf 16443416757) (lf 102263507337270))) (node (node (node (lf 565253) (lf 1080981567239487574) (lf 565253) (lf 565253)) (node (lf 29140480991253) (lf 15233974284) (lf 29140480991253) (lf 29140480991253)) (node (lf 16913219796) (lf 122058541875232) (lf 16913219796) (lf 16913219796)) (lf 3293449)) (node (node (lf 11879456911) (lf 125356003328046) (lf 11879456911) (lf 11879456911)) (node (lf 4765294659) (lf 17180680252) (lf 4765294659) (lf 4765294659)) (node (lf 2056429) (lf 140751447654460) (lf 2056429) (lf 2056429)) (lf 3408207)) (node (node (lf 55528894341157) (lf 1135026961187029046) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 747675606019473422) (lf 42336231399437) (lf 42336231399437)) (lf 16175177905) (lf 3473789)) (node (node (lf 96768634470564) (lf 125358687682646) (lf 96768634470564) (lf 96768634470564)) (node (lf 48933972254741) (lf 122058944577556) (lf 48933972254741) (lf 48933972254741)) (lf 17249001657) (lf 12483354682))) (node (node (node (lf 598057) (lf 1035953267681312868) (lf 598057) (lf 598057)) (node (lf 31339772698647) (lf 138001863180308) (lf 31339772698647) (lf 31339772698647)) (node (lf 811075) (lf 1153018272636338212) (lf 811075) (lf 811075)) (lf 3277079)) (node (node (lf 1237015) (lf 12080218164) (lf 1237015) (lf 1237015)) (node (lf 954873085387358340) (lf 140751447810128) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7584194637) (lf 999913479773749318) (lf 7584194637) (lf 7584194637)) (lf 3277145)) (node (node (lf 96218610196643) (lf 981886979388571706) (lf 96218610196643) (lf 96218610196643)) (node (lf 114912858267791) (lf 1153018271159943182) (lf 114912858267791) (lf 114912858267791)) (lf 679987) (lf 954857687928700972)) (node (node (lf 105015240155307) (lf 126459138850916) (lf 105015240155307) (lf 105015240155307)) (node (lf 122610110882003) (lf 7010510428015306260502) (lf 122610110882003) (lf 122610110882003)) (lf 1024123) (lf 1089632))) (node (node (node (lf 1646761) (lf 837764092583657516) (lf 1646761) (lf 1646761)) (node (lf 11585104751533025091626) (lf 124808529051680) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 1892455) (lf 140748628918310) (lf 1892455) (lf 1892455)) (lf 3260721)) (node (node (lf 3825475609) (lf 8855401024664405458996) (lf 3825475609) (lf 3825475609)) (node (lf 8486430125394151096454) (lf 122055857192972) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7584211047) (lf 3424613)) (node (node (lf 12416524455) (lf 9298185936127558189114) (lf 12416524455) (lf 12416524455)) (node (lf 62127843434573) (lf 1153040261392826382) (lf 62127843434573) (lf 62127843434573)) (lf 9224480056518695862450) (lf 95666572099630)) (node (node (lf 8781505959233624260750) (lf 1080983764853276748) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061571222) (lf 882787994900594710) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1153060609606975724) (lf 116557292929100)))) (node (node (node (node (lf 1335431) (lf 981901276059746388) (lf 1335431) (lf 1335431)) (node (lf 3691421747) (lf 9371972927815693402198) (lf 3691421747) (lf 3691421747)) (node (lf 190223699632202) (lf 855780690384781344) (lf 190223699632202) (lf 190223699632202)) (lf 17249050865)) (node (node (lf 927837190347636870) (lf 981879283209945132) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 8523341883) (lf 101161714024504) (lf 8523341883) (lf 8523341883)) (node (lf 893003) (lf 122058139205688) (lf 893003) (lf 893003)) (lf 3350935)) (node (node (lf 6509830161) (lf 17046683702) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 792711602964168718) (lf 1663051) (lf 1663051)) (lf 62129722499121) (lf 3391859)) (node (node (lf 11745452171) (lf 138552290541646) (lf 11745452171) (lf 11745452171)) (node (lf 14430150867) (lf 855775192826560532) (lf 14430150867) (lf 14430150867)) (lf 8523800631) (lf 113258757996598))) (node (node (node (lf 122887) (lf 119855827910746) (lf 122887) (lf 122887)) (node (lf 31339638464533) (lf 124808529051660) (lf 31339638464533) (lf 31339638464533)) (node (lf 140202699579599) (lf 122059078811680) (lf 140202699579599) (lf 140202699579599)) (lf 3260685)) (node (node (lf 1204243) (lf 139649654702126) (lf 1204243) (lf 1204243)) (node (lf 13624729795) (lf 936853182742134846) (lf 13624729795) (lf 13624729795)) (node (lf 2056431) (lf 7969930293024530235454) (lf 2056431) (lf 2056431)) (lf 3539279)) (node (node (lf 125905692565667) (lf 12482871354) (lf 125905692565667) (lf 125905692565667)) (node (lf 12249124497688531386380) (lf 122055320403982) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16174948529) (lf 3383707)) (node (node (lf 129753983303844) (lf 139652339056726) (lf 129753983303844) (lf 129753983303844)) (node (lf 119311307530437) (lf 140751447654420) (lf 119311307530437) (lf 119311307530437)) (lf 2105589) (lf 1026922978548154426))) (node (node (node (lf 1253511) (lf 1080990363332509798) (lf 1253511) (lf 1253511)) (node (lf 93696104730989123407757334) (lf 124804636573718) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1859779) (lf 140748494700580) (lf 1859779) (lf 1859779)) (lf 3244321)) (node (node (lf 83573018345606) (lf 119858847760436) (lf 83573018345606) (lf 83573018345606)) (node (lf 1026937276696404100) (lf 140754334449752) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7315693613) (lf 999917878491414608) (lf 7315693613) (lf 7315693613)) (lf 3391835)) (node (node (lf 1035920284480454790) (lf 927843784262795322) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 122609439694991) (lf 855761998687207438) (lf 122609439694991) (lf 122609439694991)) (lf 2007267) (lf 1026915281966759980)) (node (node (lf 105015240155279) (lf 131956831289446) (lf 105015240155279) (lf 105015240155279)) (node (lf 122610110881943) (lf 6789194535126662774806) (lf 122610110881943) (lf 122610110881943)) (lf 2072827) (lf 15436128358))) (node (node (node (lf 1171595) (lf 9371783753541599313964) (lf 1171595) (lf 1171595)) (node (lf 12819325107) (lf 1022418281489170468) (lf 12819325107) (lf 12819325107)) (node (lf 16040911047) (lf 999900284157624368) (lf 16040911047) (lf 16040911047)) (lf 3424567)) (node (node (lf 14563877015) (lf 12482723894) (lf 14563877015) (lf 14563877015)) (node (lf 4899528773) (lf 17180131340) (lf 4899528773) (lf 4899528773)) (lf 8523735143) (lf 3424615)) (node (node (lf 1384613) (lf 14227767372) (lf 1384613) (lf 1384613)) (node (lf 62128917192777) (lf 828744798566531092) (lf 62128917192777) (lf 62128917192777)) (lf 8389566517) (lf 1080959577141149742)) (node (node (lf 62125695672361) (lf 139646433230924) (lf 62125695672361) (lf 62125695672361)) (node (lf 1777753) (lf 122055857504278) (lf 1777753) (lf 1777753)) (lf 1720444884832141374) (lf 125353251864652))))))
set_option maxRecDepth 524288 in
private def p23634 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bdc39487350bd12b0e561887d051221d2561c28b051a233a073c5650aba1d9c2e9853f091612642318a9d15be380403c80e704da03f452d8a7b14da00cc06080b100822b0c6f7815f04a600b454582db02da2b3c18383b70c6b18d402c4ac38bc217940b082ad15262b0c12c81c7114d380656f8a9d0ada159426584bf0092011c025804d14da292454981f115a60fe40e483cf0ee937f66fe80d31bff1b4c325c72d0c9537ee24b8d251bc21d9c29f80a1017237ea6fec307081537ee2bd84db08a6175454e8adf14f6290452480f9006201f401f85e90e6e1c6c37c846708ca05b40d5830700b2022431d86309bf31b543938de78cbe04823b3c5e30ece0e1c6f2840d086d37962f185e11bcd1d9e2e8853f0932379420a8079097e011c265804b03e201245538a9d14da2924549825703921d9a6fbc0ff01bd37d610182670d1219d26f0cde10bc217946f489e88cff1ca433f4de19bc22b0a6f9c5830e431ca439085589be31c9c36a46458e5619126f7c5e1099612fc2f282af03dd37b61568ac29bd337a44a84deb9b961a5231dc72d0c7537a614c891c9a4b124424b84991a4a37b44ed85e5157637a41078dea9bdb132c2f289db157606f46f5c94b051622326f4c7db0fba01e2692c56f0bca15742488abb1a4a2a9c1268a5b0476238a692c49113b6124469282891295379e2208ae09bcb178c21b48419086210403c4de38cc218c216fc03b05bd18d631a80d30e26193a6a0c40b00b2350436b4de18bc217941574ddf817201e26eec2070a1e07ca6edccf10afa127c2f44d898bc214646c44dd98bb6088c13d841d1baf1a6435086e69bab17842d685110c25374e2ee82990ddd342e2288d0b0db936f62d28dbc9b6736cc30946cb8e521b2a6e8c6f10d79373e35086989b9b1a046e5c71b0e0135662ee82991ab11cf62ee8223052e09ca2fec73d0d1e17642fe855104e53726686872e88370e7420d4dc78bba107a6e2cd73099d370e39986ec960b06bc5824dc18b3613fc2fd4dbf816e026a6dec0db04c136ee17184789aeb1b7c6ba4db99a820162344c7270d111c2638487330d6d1a36374868c9b6f0e741e94db589f218b26d9c56b050936c627c85fa9b5f1c342584dad8a1618426cac4eb065a36526d5c50f03dd36a62d786108c4f189c3984da786ee149a6b2c5db064613846b24da5833a133a316c5db0dbe18b46ba4d939b261b2a6d1c5e5033a0aa428c82850ad6185a316c6dd0bf618b42a2872f0bd1368639f86dc9aeb176c20f841d094e35d2300c5d90c01367e28286008ddf167c2ff46df8bae1cf43a0862d0c4e1cbc36f8d9e8c5318a43774d4380b2350c1344d9f883e107424f85490bd1367606280e49b3713e468b4d9988020f4a6c5c4e31b1617ea10bc3a3074a00ba109c21700de084a1fdc0db0542054c5eb43f587f615a41fa4d978a0e17642cf82a30bf9365628684ce9b271ca43a1432f865e0cac0174d918bb217a43388d8f8bb2166c27f85fc88fb115423e4d8d88ba144c17985b1090917ce270857d0be5362e33885ee9b130aa43094d8788ba11840ae47078c5a1c1c2584d858be2360e258872f0e7e1c1a372c6e519d6345a6c0c6290dc935fe2708d038bb235f42f4872f0c5a1b7439e8d029afb0c9428285d90a8a15242fd838f083535ee39986de9af317ec1c7c38f0dbd35de6ae87429aeb153c2fd4d7388be11840174d7186f2330a6b7c59d0bf51ace38d86b29adb148c6b5c7310e661c5a6b4cced0e29359e19185d91acb1d0431386df0e7a18b439785e90a92106a6b1c4f91ac317642fe4d5f88b613bc69946719a961cf2315c62b0ce119b623d866d1abb1ca437f41cf831207ec0e74d5b89621b8c38d870c9ab3088c1394d57894212bc29381c5069135561bc81d5095e0d226a9c18d044609ea6a8c39707a117ee2ec85fa9a9f106c19f86b18dba1cfc3584d4d8dba352e39f872e8cdf1c6c3374d498cde1c6c3a24d4782b614540af4d4584ce01646a1c68b1a831c4c31a4d3f85720bda0eec04b090207740ae4253807205cc093814a849309242b182529a7b08941424d3b8ad615d41f943dd87ae0f742bb43eb89060c441f54d39824e052269bc58d049934d60ba8173037134ce2f28197099d0fae02583ea9a630aac28c82ae87d7057c01682f887cb0fac1f285769a5f14ec1c94d2d972e182c5ca4d2b984a182c6134d2984de349e2c682508cc31cb43304d2180963482691c1731a453496136849111c5348e025812702bd34860af801700f11ab639586ac9a3f175c68d841f04ea1b742a58d1d8c5a1cbc2f84d1b8bae1a3c34b862d0c521cbc372841d083e152424f85f09a33177c276858f0bed345e2ec859f054a180a68ac7210e521a4a689c06d082d344635a84b10c521c3a687c51b06e1343639f868e9a0334042274d0b8e7e1baa1c7c6270e810e261c48071071d34261ba8321067d33e6229858309be33e2683c22504a13416200844e9a07176428283250bf6153c20d4d0199da1baa67fc57f09c60a342f54cfd8e821a46399869099f708841394cf9826e11a267bc375089d33d62ec86dd0dbe18b4313872f0e8217a424e85fa99e7176428381890bfa12c43a087330e1133c62ed8399083533be15c830b0b12162c16d4ced8e7e1cf2675c6290e8d33a619082e3068d339e03680730435) (q (ReplayFast.packedGroup 6 0xbe602682f885ef013417b42f5809a0bd217dc04d05f518562f086148c27178430946118bc2184230bc5e10c2d05860258160829300e40a4413388c204ca162c45f0589027e023809e890b117424240e180920382072c04901c9038e02480e2813b011c04e4099808e026204dc0470135037e02480de828f00e40a3414f8072053a0a5c0390295053601c814c85b300ec16c42d780760b5a16ec03b05b90b6e01d82da850b17941424cff8bae33fa23ac45b08e917de2ef85f695c3011c5704a298bae28a2424c03910911c36275870c9a4b012c6c34cef807633ba384c70909612c0e0d681a91605188e31180109a3b02640408d158106133a67dc05901a2192c3184ceb93ca22f40fd889298db0be422f82c10aed313e26381a3034215dc626c3a9075600ba5ddcc33196e113465d474d81ea00dc3a64b9f8056008c19a46bd869e0e2a23dc4ff08f5180e2ec85050692180c67586bc95c302e41a88ace95a70d3415fc2bf05ed2b3e041809a9583011c02581f0954f141c0488d171a920752514c5db0bb228a2534ca69151b01341fa4a8b88c2131c0a581ba9463114c22a8a30950f0c841ba834894fb162c20a85d29047083c4114a6d8b56162c20685d29193141c27f88c894d316ac1fa83f705820bda52bc39f0795293607f80fd0ba5104620883f8947b162c434c3c10aed218e2c583a10aed2126030801f029520ae5de8b25068a2eea411c50d070e150a347c5d70d1d204e22a85030b46204a40ec57b031a203614e880c8e63370c398481382a611ea406c5070bfb175c2fe480388a61bcc23347618af6136c2f5c5d70bd5005e3f585d70922039c00b870d10061f6c3c0875109b615ec3cc87a50f6a062c14587610daa1fbc3478d588dab169c36a476184461c343a8828b031612443ed857b09b6175c14987609007005c38687eb092200e43ed8751051a04dc62f47f58b4e3622335c71b0cd51c0662f8bb1047e328200bc039002e157c2b9870104a21e023e1c32519e11c0600b845d0fbe1dac02d80691b0e019c01c82310f3209bc0a98a8d149a08fc53e4017892200e407380170f861fd43ed876b0f6a1e042298507053a1e64245859f04461f7c0a9847b0e021c6c340825b04c609223d2c0390f491f0e3e187f580721e043d2c58d1a0d005e248848b0f4a1fd42fc8067046201a4137805b002e056c01c82ad0ed61ed43cc87df053a054c40147f58fea1f6a401cc6d173e08fc62647f58f321dac3ef815300b601a400b815b00721b743a88137189d1e9607387a50f871fbc2d382ab0da917b62eb85ec8f73063467d47a580d2019407386dd04221fbc2d38dad0a161b542a180130032109c14084cf069e0cd23b3c39d083917f62f58d4b0bf91aee38d86ba8ecb00540098763884e044a3b0c2730d1f3474347474d876e37f236ec0390db91c3601c8207032606ea37fc4c30a8519b668a855883a7140c2d181530cda074a36ec197037d1b5628586128c6700ec2f8c3cb07fe113a2eac4311091132e36e873f0dd6113a23cc6b10675106e37f87290d71039e07380391a4a132c23c853f037614fc24584530bc617842ea85e50c66137420d884910d21f0c43187630646062c27f84b10e1a1c6c37185658646371a2aec40d07e5106e26e803b08a6178c2f085d50ada17942ae857b0aca17c41e5840d0daa1d943ad87610eb20c8c2cd8cf508351b5601c86d48df31c6c37c46d5953a2a2c0d58a408c67203440187b910121d542cd84ff0516362a23cc47901cd17c63dd87570fea20ac411881d0516062c27f83231b0915962bd84db007200ec22985d50ade15741658465147a295c54386f70e521cd42f881af048209443a6447980761f145348ada88970a9447f438389fe11e20aec7270c660162073c3830aba125c24c84bf01ce150c6928de10ece122c231856f0a3a2b6c53d844b0ba2159403c841101fe105452d87a515a60c04126803314da010455380f715b602cc25f85430daa0694103815d005a048c16d8813151605bc11f8a9380b2378c09c4813959e29b45538adb04a62a4c52082570672242a3d9c6f70e521cd236ac5e50da91e9652d8033016615bc2f2855d05f200b415c8acf060a05741038149049e1b565618aba82bb29b40208aa701ee0574549825702d635122b2c0b7041629242f085e5023237b2225cadb0aba159453d80b30ba62b7c18480f9089a0e0436087270daa102c20483cd08960be415c8acf076e296a225c3cd0bc6178426484bf15a60f3c5368ae101fa01e405b836b08950e0e2ae8565092e126425f80e70a8634946f08767091614741a18adb14f602cc3d985d315be03e4226838305f6204c05b807901fa1e921c1cadb15be0c241a1856d0aca0f3420486d50e4e1b041c18ac110260fe405b80fd00f12b0669f8a69959e0ce452047b38f66104403c80b710260f6c57047b3868637920ecc1d902b9195639586548f4b178c2f085e508960abc534811715811d9e25f84db0992011c026836b0ece17443d288130f651c7e399871f0ab1204e56d8ad3068a29223d9c56d009201342b283f910262b7c1e78ad28f4b012453647678992011c25f804d06d601242f185e10ece29b43d28257154d1e960258a928ecf1e943cf8d030f65039e6928de1092e1d9c6fd80e70aba15ec26d84530baa15b41e582c708ca) (ReplayFast.packedGroup 6 0x1c724f5c9f3083e10fc4f546058c16181421b858b13163ae44dd8de50afe239c1128ebd8b9a093275cc98b0b161fa43f285e51d7237b42bf88e71d7708946278d3c9d73262c75bc3231ce136de0bd82188e3b246c38e8eb7088626ec28b80db0b4a0e7475c898b1b861b8c37085a70fea162c6e5867f0d9622ec1ea8db705c20ffc2e9826304be204c0a8848513bd3ae64d68ead0e4e1b2275bc43f0b5e26746c4832513163abc35b8d7b0c4e108475ac5491bd93ace28884848e3b0a4c150871d11753ac64dd898b01b616946db83ff0b4e162c2e98ded04c6152c12e4eaf93a226744c58e8311753ab64e889ad1cfa26ea394c223052e1ca2755c32f099d12c631584b09d5319d434482689d4f17a433885fe9c9f144c7274ea589561082751c5a70c293a8627185e89d3f02440e94e9d8b52121274dc4ff1d261d0c68b4e998a0a345a74bc14504913a5627085ea8e531b9c6c08dcf0e8e09ec2548d168dcb1ca420e84a90dc937366bb881284b7373412d4e9388aa168c3904979852e25e2748c6df0bfd3a3e2cb83ca93e7107c20e8323073a27ca4f5c325064627aa746c1f903a3024428481d09d171a6c32680d09d13191c3974e87844636f2742c15318f53a0e0488509150d3a062ac83d29b33036c2d283971b3139fe26681bc9cfb036c2d284011b6d39ee06d85a51b6d39e619280910a120d2273bcd1b04e939d607f80e29ce705dc0b0471d8a32067438e4dc58222043c1408dc49ce3353420f4e6f8b2e0932736c06d072539ae112824c9cbf14146cf83751cbe2a1a734c1451ccf13bc23a4e658afa37b46a687b89cc7146c2674e61832e0a1272fc11908a1397611285769cb736043a385fe9cb31d0431385e89caf136c2bd85e88103020404f4e55832e34f2729c1a10346085a728c13d037139161cc8e449c9f0bcc1b34e4d857a0b5a725c5ad0a22184267accf50842127c25385e90ce217ea724c5850e4139162be872719ea10843a08e449b27364c1e94e4799da1084722c4a70bf5390e6c0841c9c8319c42f54e3f8256051a71ec4f3099d38ee1108e3985121b3a71bc2b905e937666f683751bb21ce2367c5eb1b9209d2362c4dd080216041cb82cb07760cec35986c48ab31b3c2ac4e3581be0fe2620cc4718820d145a04e3382f2056a718c7390bd138be097815a9c5b35ec2104e2b8afa37b2714c40119bd389e166869f00b138966248c41079e2f4a711c6270d9138862ec829f0442358470fc71f0e8108d611a84669c3b36042ac4dad859636b270dc07f013138660628e1781fa037a70ac185093519e60c0826e8c6319e43184e13833a0a12704ce09083d384603f809e9c1f18c433c82029a9f13746a74dad9b5a1ee2706c7411c1735ec3dc4e099a9a17aa393cd7b0c4e1c9a703c2cb08020e5c2c083ba9c0b01fc6ce4e0380fe026a700c5191bfb169c3084dfb8a3236126fbc37519ad37be23286c787761b1c37d4ded89c217a238cc3750e3137962708dc31bc735342f44de1817202726eec6bb0dc5376e28b8d849bb318a42274dc3873a36fe19184209b772d0408b8b349b67060c24d4daf864a10826d6c3bb0d861b826b3c0c501bd355e191841e9aa70fd41f983ab01bd353e16584649a8b063413d4d1d8b4e33c628b861087a31ae436583d099d302dc04e436989820da2553c2b905f12a2e6c0842090c703dc6a24803856633223dcc32319e11d9e2c188028e7f14246ab47338bb6353a396c0471a391cae22d8a8a8e530a5c6ec47278bae376a392c2a1154d074e22a81d28e4716846dd471d8bc236ca38dc4d51acd1c662808ce888f7115423d47138bc6218a388c5dd0f710e0e22a838283b3012c0ec470f8bb21d9a208c5ab08211bd607e826e839f13f40e746f1852a354a377c5d90ddd09de2ee827688cb114c23240d18066034209dc035027504e601a8138859f00dc16742cd806e0b32168c03705a102260188088811700c4045408d8062023206ec04101b9024e01f809282ab010c0aa40d580660352169c03705a5034e01980d285cb011417242e7808a0b9a2ffc5d90bfd1aa639986f48c8f1cfc32346a78e261aa2334c7130cd1198e38986628c7f1c4c31f46778e2619da008c72700211a8639386a68c9b1c9c32646838d421a0a32dc6a10cb51b3e37886ce8d8f1bc436346b58de21ad232cc6f10cb11bde38d8dae8dd31c6c38c40c38e52030a33dc7290cf51b0e39486c28d571ca437b469f8d3e1aaa36dc69f0db51abe34f86ae8d3b1ba434e46798dd219e2332c6e90cc91a9639686a48c471cac31146678e56199a2acc7250ab11c2e39185588c8f1c742ac44b18e2212c231cc70f096118de38584b08187191c06140598c720162318c63700b118be31880588c4b18bc02c40118c4a004234cc6990d421d246b04d9f8bb2367a139c5dd04e509ee2ee827a84eb177413a42798bba09e22f4c5d70bd117be2eb85ee883f176c20f441d8bb61072210c5db0841119e229846688d3114c23442bf809a0afa569c04d15a52b3e0238ace904713ac4114da9809237da36ac5e10da936760238dbe81cf177c0734d8b832637726c3c5e11b5936162f08da883bb05d40ee4d478096351a69fc04d1a7d352e0248d9c9a9314146b74d3d8bca34f269cc1731a710fae0bc83ea82b7012c0ad415f8096057a0b1c04b02c5))) (q (ReplayFast.packedGroup 6 0x16a417c4d2f863634ba7e2c24502953f0e1ef8e748cbf00cc090865d0cbe192c0ae800301a53dc623982d885b70c5c16d417382e63dc231ac0330c693f0601980f5061218d21a8c35106b6133a7dfc31907253ef628b86169bb710fc6ed42dd857a0b721b1cd19086d0d761ae8363099d3eee0368075071511c623882529bff03fc1ef80e0880b034c6ff8404959f0d7c5674fb9818a36a2689c0711a253ede01280989f6b059c092813a9f670d847014fb1873e10347d7c58b07953eb629a838c9f5700dc1838db89f5301fc6b94f5b87323d6a7d3c04700ba07dc10c4fa58896254c14b891e88970a7c2254a7f85322452525ca4b14fe2a841208a4e9f47131c0de4ebd89e2157c2fb84c70ae6157c0df81bd1d7a3bd27d0c339015e02327cfc23b01e603427cec6e90dc53e6e1208ede9f3300e40df4ef588b6118477a4a4b9f32294c11c8a4a9f3308ec11f8a8295270494549469b8c9a1a6a7cbcf970c5d28fe05580b3147d3c1e3258f069f2f192c06a4f95806600dc52a4a43808600fc5214add861e2b727c9c8db11c60b2c46b4f91895e10827c7c45b08c205fc0a54def89ba0b2c6f74f8d873a1072395c06500de02ec3954add88ba117c1ed82f894f32b7456c844d14f13e2e18982d89f13116c22e806300c2126a318c63104013e1e0c2826e9f0b116c22e8f8380ea01cc24d4f818dce373c13a4f7f8216041c0174f7380822cd40228b6f1ee60fb45bc4f7d8d4e1b5a7bdcf2101bd0fc6196836c87d30fa41f885769ef305e40af4f778cba192c0684f759e4203927b9c043169a01141f58b6e9ee3049c0a34f6f839a319a451c57f0af6228a7b6c22b03420a127b5ce3309092c460bf84748b6f2c4462e81ab190914e62db85c30aed14c629c8531099d3da61ce84209e870b2c7a14f678b3e35827b2c17d029d3d8e2c387e69ec313a44f94f5f8b3a0e7467a472388aa1c8a7aec5e91a9a36ba7adc4cb1b5d3d6627a86129eaf0c9426a8e710bd13d5621d86169ea703f40714f518e6e3d3e37485209e9b01b406f4f4b874e0fca7a4c2f30b620fca6f3c15d1bcd3d1e27781bc868f0c841a34efd832a066477e4673815a0804044863b0ce5393672682d705720fca7a2c6f90dc53d0e232833b0df71ad437d4f4182fe053a79fc31705bd3cf61d18f3b862e0b6279ccd810e7217ba1e9c54b0a8a15242bc867f0d9609741e9826307fe174a79bc4f909ae3cd61be85209e67062c1394f31828a13bc0dc46a98d521c5a797c4f90e3617ea796c22904993cae2bf82890bd53ca66b485fa9d77179475d4f278afa17a2130c81302a61c1434182609c5f123c7178484819303246d44f2587120e4c05c83708193031c0648f238b8a16e42bb4f218192031c2bb4e9d9d3a126a78fc0ab0062010406086348a5f14d429784ce80a7015c029804f1bf2101278ec3171e190dbe2ca847486d30da41b74f1b8a22185a78cc44d19c93c5e16686438d3e190a78ac0bb07253abe0398eae9e270c4417d4d6d89aa35b2788c07704310f1e25c84cd037100d60b78035008203b46dc43bf877e0f1c2bb4f0f9b961c2a786c46b05b10b6e23982da9e17032c2bb4f098182034a320c12b029501560b9815a80a3015402880570272199432886411e0f034400380889e0b0d4c1f682f49e07192c0694f018cca194277fc2b9154e122416d4efd845200ba049c07d012511be23783c705b53bee31d808a9df3358477bccfd04e53bd60bd814a9adb35b42f44ef38b2e0934128817d02913bc623982de9ddf2b0c4748893050e2542776c3a707ed3bae1d785769dd3165c10b83ca9dcf1ecc2324ee5814e02946114ee3816602a459c4ee1989a0fda553c30b154d3b7e09281389dbb15ec6c84edb8b3e3a9a008c42700213b66270898a9daf07e40de4ed58a0e3582769c433138d3b4610f8e929d9f067469e40118022271a75cc4dd1d713ac631f864e9d5f01b410c4ead8a9e3426253842093d71d1c39c86010bfe12744b0c5450bd1257606d825c8fc725841ba895c8c0b0aac30945f1853e253a008c6050fc636043a380110be2279a3f1c7e31d951f9e27885f68fc71ee44c5460593ca00444f3898b1aca17c20c7c6e71b02373c3a3818e8be30e6c48d4551826e160c233439b854a1bba0c7c29f0c0217fc254855104f5033e15380ce81b30a2438840cf8a0e1802061c57d0bd900464f585f1123618144a78223052e1b8c37086e70d661aec3658dcf04f609d425084a9095e06440c5818f002210d44ce843f1d5900462f3894f04461f8c3f389d113160dd46848a8706760d1c05180890c7a190434e8435056e004414889ad01b2033c1cd80c293e716442fb45f193d6246c4f28605129e0a5c1118e770512239c2ed86e30dc21b9c6c08da10d6619fc365865b1b9e1ce437586f104f622ec0c384a1095e14642f8843f13763ab406d8dbd023a0544758808f0c1607da2f8c99d0832110c4e889f3073e165c4c5837506760b1c2f849f3883210da302c6051d5e3b3c4ce843f13e53b3e3e18eca9d5f181430c86e10d96181448d8eaf087e10d47564eaf8dc61aec20c84430b5e362475746058bf2106430289e49d9b0dd44c54ecb886a26b2764c5870ba53b1e14d8d449d8b064c0de4ec3832607ca760c193099d3afe1cc841c9d730b2c234471d828a0942302c9e70c0a) (q (ReplayFast.packedGroup 6 0x204a84ec31b0715426e27c8e58a1330e9c21c90929e63064c7985039887640e27c8cf9104f5425e4ea82a5122940862ee818b0642408284acdd30e861c842518ef8a12716c41798f4921233ee41fe508f82f20582846c297044617741cc866da11a108425784ab0cda09ea846c297044612b22c8c5911d75422e26f86389df3176c2fd87431df21d02844c1fb0a45421e39086e10841421668686f2a10710cc4e05041864a4102840c6130c2a41fe28b8442a0fb0e640c7507b898606f283cc4eb037911f627f847c901b0a2c0c584e3101941de6f187c2a0eb138c6f1471185121c42839cd4d1d7d41c62d78576a0df416469890528963062c258436fa09a0dba836c03904a13d5628c8f54a0d710f47de4f558b5e3d52834c2f30b62144c7b55067983e2f8c08a8b509af335e43dc418f831e1072832cd810f71418e0a9847c9df31c8472dcd7b1d491c3e72d870e8e233be43884da58a1e3692830ccbb19620edc5d84ffb8a1e3fea82fc31107e941761fb83f507520bda82dc5e10a32369282cc5af08761852788c0711e21415e5bb81151829415621e8cf0a0a710ec6c250519bae3afa4fdc4e113f53b061548e12862b13c475e8ec085bf0c5416f4d119a223fa26d3c4d71b4e1ee2826c03b007211d2809c45b20990dbe809836ea09f0aa4767504d9cba0ea41b78109028231326d6c3991b59369e7ce8da68a03115428083250ded412e28782b2a0933f1c2bb50478b122c42822c46d09e5410e10f895d8b4a2572820c5090ded40fe025804d090940f6270903b86460cfa81cc5af1e9540de2c086f91a9d40d61d38576a0671084818c4af04ed40be27d902aa05b146c19684cea0570ddc29050298d52148239ec2270e7912b62ee86e10dce1c846e784ad04f51cf60ca873ca04f12e426681bea02b116c2778e69202a409a346c039036d0dbe346836e857b0af434650278d1a39a2812c02b0225408e06681128e3b165438e502189ca1bda80fc2bb066940765ff811516c12d6e6158b5b17e5369e27d8da6a03731fc5aa8e17022a2f9a80cc6470de5405e70b824ca02b0aec2675013828200ba6adcd5b0841404605d821aa01f0b0c1d7500d9a7636a41fe500b8bb60e6438f5009816e086a588c4751622051a803cdcb08f940166b78e2d873a38b43a050038e0e1c52800c4eb0a853ffe33786809ca306547284f539ea609326e2c4db0af6119a6b9c32d1b890446088810f074e35cc72e4e71864639c472b4dc9805e01347f742c1805a0b047f7473d827a04ca258c5eb1b921cf20e8c325096207427fec50f0326081c27581ef04a606e25fec72f09522ff27fdc19309d6133a7fcc31105e93cae33880ce9c130c8c7044e419c82358212dc5a302a6096c40940d99e56372406c4f3384420a1c799465f81e2197a6e2c5e51b89396626a8e588da703d43694fa780c23e9a717c56b1c5d3a6e2ec8e9a989f17946274c6d809a31b2399c3230e651a662cf8698880f0c0c2034643860a190a7e7c5e51f9d3c7e0758f1e84c3168c1304dad8b0236b27fbc2231fed3fbe2888fee9ecf13e47b34a5f81e6297a7cdc1671f353eb618d8fac9fc303c40694eff862e3bfa0aec17f02b93c3618d8f0c86ab0c441aa4fc582fa3f12782c1791fc13b7e0b38ede8e5712d439547238a021c8a772c30d1e09024e05180929dc702a4772447b816a3b8a1c1c59b08f507662cd838282eb05d40ec46f18bba1bc27b9c03f1ee53c6e2d68f1a9cd316547344e37861638da569c30d15a5039e25b80e69a7f0c2c69f4d39807234e234cc2990d3235627fbc18b053209ca7f7c5ad1ed52d6e08a8b5a9cb339647b34fc784523fe2202c0f508093df61038ec49df3373c39d85ec9de3169c7f74bfd9a1a09ca5fdc49d09423be2203c0ef056e0f3c1688f7d080d190e057833905a6190c04642cf80ee01c428d850d0431013e02b804f011a190c1674bf981720d6470146a18a360daa166c3171de10576239814a81f703ec0ae4005806e1a840ae800505992fde05b8e1a94bf08fc06a413182622fdc1838a5e94c3079c267413182622fe41818a5f9ff62ff2434c5ab07f911fe0438085099d04c67fb847f14c20bf415c8bfb06aa297c78684cf00760134042802f02623f7416c859310d20bf47e3447f97f60ae41a6808708560cd21aac47f06aa0bda7fbc2b905fa298452f8fdd05b2164c7e380cc97f72fec1848ff717f93fee2e58c009ff3089c0174ff787863f727fac02d0291015609380549fe702e41c54ff189c20c8c19d4fef8c3a361a72ec5e51cb93fb61138229065d3fae08481051ae53fa6190833a83eb15842b485d283db07d426181ec9fcf115427b870699df1d243004cd99ae633bc15c8577045600ba232c4d308c92dd65ba8cdf068a3362784c0e91e113c2e6dc86d7081103360668f0a9fcb01f4051808a9fc714741c4468d862e0b5a0e0c6510d1a09a20dbc1b709760702774c023003a00540148ee89ee316ec2bb4f03862e3dc2369c4071e061b4a7bbc44d1eee04827f0c48302bd3f7e18882f888e316342384fdd85720c2c16b4fdb815e0ce40454fd98b5e10fc7de4fd7830a01e27eac17704dd3f4e25c83708dab187436a4fd18cba04827e7c58d044a0f727e6c015003a01e27e5c12b045d091e12382450aed3c1e31d8f069f930aec16c4fc78b56) (ReplayFast.packedGroup 6 0x291a8afc07d0111457603380de9f2b077c70d4685958e199e0578a3a87c3173430842558b9a2b32092c2630ace116c22e855f02aa049412b8a6304aa0bf43338db30ba614fc1f08ac706022b1212aca7504c605540928255157a2954542823f0ae6157c12780f31f2a05ac02188a103be291c0528d428ccf116c22e82fd22b909961f08ac482ab15cc2af824d1de9049652a80f302d62a14092823f02aa199c342826499f7030467d515d830614f424d4edf835e3b7a8adc16b04ae05528acc9c3026e22222a8c7db0aa21d428abc047009607da89ec56708b611742af913c8d1f062c347515588ba11847bc514791d6451c4ee515380ea01dc1375141a282279a7c5c45b08be3e2a785c3cf1e1542160c090109f9b03f47e68e169e6715448428f32a2a327a48a7d0e512a545362a886ab8d561cd467f514b858e0f2a1f0c45d08be0f8417c5149884e111a234c1ab08d1299618e8e9c946b28d4532833914c5451e09b889495132a24552823f14b134960bc8d24a28b116c22e914380e201bc24d512b88ba117c8955141917e07ec44a513f82f6052289ec5d3063a36ca7d4c0c51f5144ee18e849a9d7716348368eba9bbf0c8c192897c9aef0c646ef447d9b8235dc23e4723916607ec44445c98b920f7220dc71908361c8a89cc497093201e27e9c4b31fa544de6718cdd068a2de21fec5af074e0ff2899c32d226544d61ba90d5a1aa3ad66bd86271d6a36fa806c5110b5a40fa1fec049009a0ff27ffc56b20191f2e3e587cd00f107566de8fff03a937d60b88df49def3bdc3a25031a062347a743c2971d0d44ce28b83708d2f0e7434b8f9104f61d042548d60a06f40dc3a250a38b0a428a824c2210afe1a3a724c59d1ac10cce2c685e3098a0ccc8244d838ad210b4308449f873239221a0c45309b6360c3b0433d8682127c19e47b39c561ecc75c4ef78df215422fec5fd2266152c77b51339ac215142fe4ff785163fda7b3c2991ecd422e22985dd0316422a0bbc58d00aa056c0bb824aa18705fc0a45035980204545b14edd9b4233b420f841d094e153c6b04e4189b63b725fec5e320692fee5fd8e4117fa17aa69ad0c31319058669a8160a2632d745fa811518592a4e0218a92a2431774890512384f2155c20e465b8cb61082890c32522461a5437191311d8d3dee1969120950f114c26e8f7b150d44c62ab84208cb71b9c32d811ca25f4294371512d85162252895c31105ed3df62758f7c9dcf136c7738e56a253353c3d98e2aa22314341b34e479b42391a1c7c7c3071e4442893c2ed06cd44966b2839a9ab30a2c6ac4d1185963442891c18d208112b62568420a2430bb416282df20710eee1cb83baa23f1d1406743bb88020eea88ec7b9206e1b8a366c6cd07a911e626982cb06461ee41be8478a12b167c84a511b89f21802740c39708023a02398c7311a093a062ee822301b61694740511985de3daa88bc59f1ab1445626a8f26a0e741cc7935113853e252a888c5050bf543fe19290fea21f162c2e946c586ea0c84362510d86fa3402885c389188d3d163dc8f451d71442628b8366a20f0c3c17c4de389c2153c2a28de31b7d27ae6b289eb0bfe36042a78dbe9eaf15fc7ab502388fe408a882ceb11e1138c636f8d751d2218046c08545093a38c2881c07f02253f5e18d8fd6a2032de408a8c16a1ff141480250fd89f2401287dc59d1b6143e610f85850e3d43de2cf8d788e4f1804393874087ef0e7c20683f6a1eb169c30b434b8d760d2a549c167152543ce07180df0b563c82878cc97174a0edc64650ef8bb6370c1ce8e1c8b2f165c12850ed85663982875c5971cd5398e0ce8e62a1c737143d98e569dfb39a4871871d05aa3bf2874c0c10c69439e19186f6a1cb0a244754da58bca3692816c5e320593ae62c08eb888fb166c23e4d4f8b02353a2a8c4df0aa13f160958fc499b3013466c50e389de05140df50e181e218d286bc4dd21ad437e18c838a8963138c25850dd8c2234c430a50db87320e5c50c50d989da413286bc2cb1fd134461908d109fd30dd47f450d58dda113a869c4fb06f21482868c4f70a413dee19087089a7717842d7857707fa34ec07f8f7aa19f0de44ca50cd86fa260a865cf351305432647388a103f621d2336c2970cd9431e0c68272a15716c485550c59cae270a861c6271cad430621888dea17f0ae416c4f918d2235ec7c850bd8a1a0daa85dc3790a4d42e61be84d70a4d42de27c85209133135c44c4a0586f228121a3c375068d3aae2868eaaa16b114c26e85dd0a0e063437b50b38bba062c26c86f6a12b088c2ee8399212933ce1918cf2862b177c18a4e0d9c1a3582243c4871a451ca6394841ea16313c44f950af9a7e0fe2684c1930a1e081c0f746979b9e1d2434b8d81073a34246b050ad899a07c2855c2f307f93566111829917f617ac6ac8e40a153064c0f850a7836606d42674f0f88aa3c3c40950a59b96204a7a3c1971e8d16560cb821086df139c2ca836e9c832fec7204d598e5e12a46868d58862b146c18a50a3872e1c82850c22304f519b611185db0cd9031e06380e48d1f1a3c139419b8bc60cb421c902d03ce066c68782ed1efd12c614584b0a13f13542f44e8988a63a2472b500785da0b1234cc18b0d31284e1cc839714253a9639a872f0e42368475246cda00e1b326f5c6f11bd6)))) (q (q (ReplayFast.packedGroup 6 0xc8c37c8015066e33e43c7878c802b1d8439b866b0f8a062427081b1026e1e02009c2430ed61b743e280130f4a138428380150ebe1efc0c4828b0bf900563ac86dd0f8a004c3d280150ea215ec22984e1101a1e5c218859f054633cc3de401584861dcc3ab882104aa1eea009c05b002a004c00c859306dd1b7636e84eb0eb216342f3806700ca00e401d806900d641b41248575002e173c1e587ca8dbb1f1427086dd0eba1d9406c87808ecb1d943da46dd84861b7414e876a8dbb13ac12187a10dba1da23d0c2a30f3117f614e85fc8f271e342c987928eb31d643cc476589d61b723acc2430eb21daa3aec2430ed51d663ac8d968eb7087c565470d9b6219c6338909e8cf713e41528e588bab1d1437490b684871d6c121867b0f4a1c342ea87650f321f943da87eb1ece1d6633887588eb728dc33d47599c561f1233dc2430baa1d943a887990eba19ec3f587590b3e356233dc7510baa019401d80690b1e1f6c3ad87c50cf60b2c0d781a9162e2c1c30f821a8eb7090c3cc87a50f6a1d943a8869909f21d6c24587e48ebb16042be87db0b1e1faa3adc76509fe13e4121885f0c67187c7b0452389f2148a121c5d50eca019c0328039007601a403587810b0a18cc12187db0b1e12442c4847509121fac3f2821b096612ec3ef8a3905262952121c751026e090c3f5867b8baa019401c803b00d61f141658c650c3e1f5c1c98aa30fc9090e3a8813708a617543b2828d0ec21cdc39a872f0df219ec67c87990b0a17642cf821f0c8e0ed412146338eb61f6c31987c48eb700e401d8a928c6718cc51b87ea8c6744a42eac5d514c61d6c53a86328eb7162c01d8fb10eca1eac53787a109221e743d6885909f243ec3a286e90a420df43d3463394c6175431987db09221f92319c75b0c661f6a3adc7650b3e1fac3ad82a51ac51d6e3b287410d22189c7fb8cff0f021d663d287b48c671d9427c858b00763ec401c847509de1d643aa8c090eb60e8462a875d0e8e0df43148632849f010412745d58f46175453147af9af636fa2eac5d51cae10d43d745d598aa1d0472b84350baa00ec7d888391af6370c4044c638af637b23d1ca630f461cbc6768c5587361d923d1c03b1f621cbc6d087a10f3a370c21887a298130c8c802478f88621e3a2a7c54f1b612b361be8f508b2700e401d859309ce11d2565c4531be515661ce85591cf51f4e0d68c548ecb1d943e987ee9593342c6e1485989a2136c26a904d10b12b1e26a85ee8fa70054009803b08622b1c089904f0fa61f143c0857f1f6237943e74ac7886a1faa55ecdc7095e448a542c4e11c11299e2ba83ca8ecb1fbc5318abd0eca04343da4765957a09c4563876504e2019c0358a6700ce005406f85cb15092b1e13880670a322af4035905314cf105c5334abd957a1fd43b28e00958b3e0420e4abd8c3a1f9430c87d315221faa265c40109952ab61e986e094cf019c00a80e10f6a1e643e78a670fad2a8e1be8c62952f138c2eb8323207a069c7f34a938b12399a548c4d520e52a162d78eec94cf036c01d840114ce2e1460483b91d0129de1718d5094eb163c3ed4a6f8f56163c3d74a6380d6019c03480650f95295669081ee8d1f138c3474a478b0237ba51fc193043528ee110858509c238e251cc4d51b21163e2c790d8946f064c2788f98903b012c02384cd098207da185c30b217d0e3605c830d06ae0e323c1cd471d86056a3a7c29f11511cae21f8f488d2f168c787468b89ba3d0a342cccf068a332a132c68b0d0a02bc1328a768d171a140568265049a29ba342ca3704cb09941268a3e8ceb167c1118696849b0c6c1264669860236e2333c0d50c963f42001c175000509a605b8f9484cb02c40558a3884ab137c145881c849f03a4874424d88b6117412640fb860603ea126c53f1b6505d622d845f1e75055614585ea8273147424d41258c16111a028c57b1dcd000e0018a54801b03b412b915b04ce19a4345400380060954551817102de2a5c0aa8a84800728ec0018a63018201445638255154603cc057800d02ea0342006c0c100822b1c12a8aa301e600cc22e845f0c92193c32a8db905fa0c0456282f9079a037412b91551521000e0288ac704aa2a8c0798033024a093c32786670006291c01f862f0cc20934542823f01a2003409c8a3b035e2ab2126c2550ae6157c1268f8e800701240018a8500723ea2001c24f0c9e099454b8051158e199c0928255154603cc019823f01a2000c006862f0cc228ec0d5813884cb012412a8aa301e60554542823f01a202fc8ae8fa8849f0144342803300a22b1c0928255154603cc6dc804315220954551845b049e094c542823f0f05093e2b9845d0abe348c127412585fa0c2418082651591014653a8051014a4582028c255154604940288175846208fc7c78a84824b116c22e816502e22a5c29f831b0935014612a8aa301e6458c55e803308ba118422f82690c7a19d43958a8500a205d4548812503862fdc52381151596298c7e18ee515922b141818acd152615040d2821280a309542b9855f049e2a1455180f3152e459451d803303560224783874f001201443175165898e12d40dd472b84aa116c2308155152e45940a68253034a1cac54882010386072470d8a46a2cb0954344c5730abe0932134c25515461a240798268a2c704648b0cacb17f2) (q (ReplayFast.packedGroup 6 0xa2c49f4a558e3a261a51bc7bb086228dc1cf843121f626ca51bc4f909aa1d1437490ca8f7710d44c68431086a0e543dd8d811b7e27223ddc39f086a1d1c4de859d0bfe17ec6e084f5086a278414985690aea10d481f8de90f760a124b0c1a9047221d2125c24b044e056a4afc0c11f3d24f630c8dda894f129c251908692773f6c19c8f1690d3262c0fd88aa90bf116c2c4857690b3390c3774847a0ca1bba41cc6ef0bfe18046c08eac906f0a7476a44ab8b3e1bbc6c085d90732108425384ab1ac243e43a04357861a0d5c7f946ef906e1d1c88d80150dde246a13ac55704e920de3a3911b0e7220dc41c85ff0c02151424e85e9091624f241cc7470ddd20de3a386ef0e8e18043a38739093a20dc4b085fe906f1d1c6c7893a904f0c6c1c948218bb6439a358c6b11b8520362d385d282fb05f4137480981b6364c68b47ffa15a1a8237dc6fb19f11fe649f828911ad1fbe7cd82410cc6193c0024013802635da3f5c0131fd51f9600991388667004c19947df80263bf20cdc0130335164600985908fb7004c80947d7802635ca3e7c0131b91044600981108f97004c7f647c580263f1a3dfc01319b11ef60098f7e8f77004c72947ab80263b823c6c01318991c7e0098c4e865f004c19742178026085a017c013005d01e600980788da305a40b88c6e83572c4c0d58c5e8cdf142c8254087810e0cd21e9c5e120e10e86009856f045a08ac0cb8eaa839f26341e9898f0aea073c76088aa839f26341e9898f0742260c1cf8981039e242a1e9c3a113060e7c4c087c70b3a097e0098e530aea0a141498e90839f097c0a881ce84bf097c4c485110bb6036c2b483950b4a1224242898705c20f5436486270cde235c1e986191cae2632337c4530b06087c38f43d38f560f4c49f41cf84be262415083cd0f5a036c1ca85a5091612244c589870da21eac49f81cf1b7a087c1e988d6839f1a0433e866f039e22047b18d348da30a840e187bb0c32173402a898d0af61dac336821f127e1e3446b425f8542070c1e687ad01b6169423b850302a61b4473d83ff10261c146ae86830e86097c6b08263131e07d484787bb97b6182c5eb46d182a6140c15085a50d921b4436586270d061d0c6de8e871ac2152c10f893f131e235c1e9861d0c32262c84f898c87a715a46c488ab05420f343d680db0f7a036c2b487bb07a61b847c647bd915642c47b088811316084c0fd8be88f7710643e3898d086e1d944408ea10f6b35347c647ad8ae215a42b685611ee91eae14b822301b60e542d28f910cfa1b2412e8e7b04c60ffc0fa47a79b76046c08c8bd28f4b0e9c7bd4669808a19a224fc5db093d03ee02280fa801b05ac00647a3844a3aea3d0c28920911e762ba8ffe8f3315f483b47978afa42323b5c57b0ed51e4e2f28e628e9f0a9c3a7415589c605523c7cf3d05b9001607480048f1b089412543a98752401a3c3c43d22651e062c68e6a8efb163472e47738b1a3cb23abc39f0ead0ff621d83fc83a3176c0e8476f8b1a405a3b5c5d71d111da62ed8ea48e2316347a940d18afe1c4201cc5db2081002e0258fa6800b030406840018672001431e808b0002002c01c4669816619a23b2c0130b1a0424683813d042d1d7e25984b906d51d7608c811b17991d660268049074e1d523abc04d009210343aac5ab07f11d461e78b748deb013402483a710d11b766058345181d1aae08c811716651a660268047188a2cfc1a28c3e8d1b370c6ee87188d0b122c691466b818a3d3470d436586ca0d7c26745fd81fa037c07183ef1e41164e0098fd68b1f0adc17f82d08abb00c405186248aa30e7c2d5855c86df13ec374902a84971634125434181fa0cde37a825b8b1a43ca12ac0f501663dda128c58d04520942121c37d06ee257a10ace791bba1f0a01cc03706720c1471340178966130c0df4013842a004c12182550fde1dac3cc85a704460a5400b826304b61f7c28885cd0c09005e00b8039049109563da82158f4a005a034cb39039a306a02dc57f213d005e121876b00b6005c0fd81f9007206dc3a84017802e1f9202dc0170fca016c3c0857f0eba13f46b640658232046c5e44017802e1e0202dc05b0fd5005e02d87eb00261fbc248805b0c3a005c27587510d56154202dc05b048601940348587002a17dc27882150ed61d443f281fb00b600e40d8cc87161a06bc62b405b8c32016a035c39d1589019e2848091150d016e00987ee8077435c35887c280331a145b540138eba1e843ae801300321f94121806500d2086428385f9007200ec3a881fb00b61e943da8799055a1a645828c5080b71f5c2c787db0fca090c0328069043200e40358781026e1f141c9837d18a500ee009824300ca01a410c868c8027004c3f5801589d2161c00a401980261faa00ac61f0bed004e3ae87a1002a019c032806900d61f2c00984f90afa39643cc40158486005400c872f19da1dbc6cb879c8033005400984d509f2427c72b857f00321d14374824300761dbc3ff87871cd242243aa4019807600540098fb121f61fe200ac7d7002613e400a90fb00763ec43e7401586fa13547a787448027090c009877d0a0e1d6441387c500763ec441b8c090862211a009c4910eba1b743a880130eb200543c98cff0e5e33b46cb87aa802b00541468780802b062428387c50eb217643b083410e6e) (ReplayFast.packedGroup 6 0x338c60b8c0b1789358e28e8d0b0492163418e817f03f243ac3b98e6f0ad6089c20a8b1b093610c423685730ade408a66ac171189d2c6e0bf84891ac2052403c84310a2b145488180bc8a2b145405c82af1d851eb666a8cdd16f2338c58d82b70f59358628a903e9abb174c2b58e6e9a4317346904d5b88fe1f126acc47f042d354623584f29a6b08cc7ce8dc29a4734e42448d22964303c459045ef8a3a31bc67584d50bde1cdc3598d51110234d44444d518a3a07ec43488b31a6b0df47f84d158fc21f643e387d108361f220cfc19f1a2a07c2690c5cb1a170924737857508621dcc8758e8f1e06009c0894d0786fa0ddc4cb4d0182e2080675482008fc734043f188809a0314740fd886906ee22b267fc98d21c6261a67cc58d1d1e05d42bb4c0b816a33e412781ff1816222a67cc37b06fe261267aca931a46349a5e7c04b179d33ce05380ad15c5037606080dc99e322340fd88b699b315a467881ce999701f45d14bcf8f8a00bc0938d26970304545c34af7822a2bda590c0f501d22f3a58ecb8116422c725c2c0eb01f22e125c0c11502322e02639c51721e931be44581fb1169199e078866698cb02e45d34c5d83d20152590c1171641315608982ab00fe021604281f098a70fb40724c5183860aaa627c0f30382035249dcc7302d232023d6c30500fa24ea1f4c3e90f59313611d828e901316744044c3f845a1e7242cc39910b1306e2d883f8962300b4588474d854222a2007c74d076e001c007893a968706bc5a14c0b86fa22025d1d10501112c0e5d48bad173225845d14a3d896637f229bc53709e2086a15ec577147a0af20d8c16f02e2315a000c305000106ae0d88b0303552f6e28b843f224d2f362c0900a91db06344764baf894e3be20eac15305c607522a4c4e30312175c1928509175e1bdc37187371b5e15247504baf8aa6151c7ae4ba786260e4a5b5c2c5005d19b61ce866c9617135c7a74b0785563752378c9510de22472340c193095f116c27784ce8187030c3978da11ae90d2e6e68d9683ab02442848dbd03aa1a04257834a8027011c0094b0586263c52580c129028d2bce26284bd06d507ce03f808503e52b2e2398ff51e0504be025812f1526056c102848d00f10b762398fc50aee0e7c16e41dd824e077418b84731a723f2485342f585ea38dc1d183ca958b0f3c06086d2849701540bc824a88eb116c23a9047005204ac7754aa38802340487d42a38802443487d4023804a008a14ac29505452a4e097815e94df03cc07b8b7a90ef160c43b41f583ea0f2a497c59f0b361674497487f844229ba3f1c37d0fc50a8e151887e950f0c242054a75889a2efa117c0b700f1008e011822e94df087c4824a55843e167c77c4971a0a209e24aac04b02f201e234bc21f0d2d23f6680911a91a704ac0a646fba1ae0b2c37d48cd83164282461c4fd09f613dc46142eb85e60bac70a47d39f620c2c2a845b78b02161447e41a98b6e1f4c0d481af16151f4e3e98b008c070244301489b9e32338a43dc58108cd21de2d290ee90df234c14c88cc8fc70ddc44d43f78b560fda121c2430fc625c2121c24312b20de44aa486d897612cc8ab42a390de0a8c43b429590da0a5216fc3c305bd21ce03b8073082d079e0f38ae1099d0a5643d829510e521b614e829910d928a62bf8289222d285e7378249044e430a4f8c29f1c6127be1138148926b127c370492b84463a1c7c8867c924305c46f3433386620cca47dc06d04dd23de579811515c923d6281906291e72ebc11f8c5c91e3135c1be852a91df3dac18585d1079523b627e87068d6b1ad419d46c785961b1c75c48a58bb6356a3ddc0751cd91e565788339177d19c61c3820b012a13d63af854284bf15ec6f2423389ae0df486841cf839e10d411989e8846b138479c8dc2846708cc0e7839f086a10c44e5898f1b86360439c891f01b611143d68c171cae188424889dc84670e7c4df81cf873e10c43dd81cf046608d42ce88ed1bc623ca11ac233039e10c446f8395073e1eec0e7823319ea15ec12f8f2f046a23dc24888f484bf0e54723872f0f1223bc24888f109aa17bc12f87f8846b0e543dd8e470e5e33d42bd81cf046615d42708c091e5e35942f785070bfe0a4c11a879511f6228c12f8ffd158508d624888a51c26234c6e988cc84671eec218843514520e7c1ca8233046a166c2ce84f51bc627c424489ee89eb285c2448a14846b15fc67a8235046e13d46f687350e5e33b42fd84a30e42087c49a8491126513d64fa849113ed08de33890fa846b15fc67a89b284671eec218843514520e7c1ca84f50ed6395c39b86f90e6a136c2bf90e3046a08dc1198bb10b9a2e9a11ac2351595073e1cf81cf12421eec21889c10fb2261448a8d651ba6097c4a449218b3e167449541cf8f760e7c1ca8431039e15142cf859d124237b43978da11b7e24a227ac59d1366378c4c041cf8aea1eec21881cf09ea271c4c1849109c2270c2bd8e571d4e1cbc1498ced0bf6141c4598e131226374c4a344f5872a33d42bd857509ea28dc38e8d650fba245c3b28dd314dd13d61ca8cf50af6391c3978569146e13846b285ef0bf6370427a8a5514de097c81f87e094df253c248894a94ab374c1458878946f262c2488986839f1eec2ba8395086a135451b8e471e5e33d4397857b0bde29540e7888114c7))) (q (ReplayFast.packedGroup 6 0xa5653d8a4114b603c4524852b15b504be53081dd0302022c2188435076214742b785730aea089c1228e8f052a0d040974295842608640ad801700ba1f7c537412f8a3a09142b7818104da0a5400b9027025e064c2578a6e852b16342b7856b0ae608a41128a630436354402e829505ba0ae428d8d5a852b15d42b583f9052a1f2c3504a6f862e0c2c74e4a6391de044c23580271e7506d62b881b5027a3562530c5cd03b923de05780a316e51e560198f968bdf0f2c2ba8e6e83bb022c2c681dd1ab9173e2b585d283bb022c21a851d0c4217842d38e6f049215cc2ba8e8f062e11cc0ee8db306163aca12dc5e104b516f60da904484a303cc07880e91795022e28e85ef0b9e022c18c83930172028478a83bd0f7605041d8840d0b7a038c54e8a9b04a2091c0d5474f953a2a6c2bb45ef8a3a022c18c839302823c5405c85cb0f7610343b980e1093914a65be8115163d0b4e6288092852323dc57c408b8ba2022a046cb1922be2dca045c3c3011639a40d28435028208c41d88e6f0ee609242b58143063a172c2068a7d01c20a441698ba50a5217bc327863f1926023458642d3984630845c58af91f423ac43a74291826a069411782d3161e0bd43ca829114c230446658b728f2b2ee43ca8cfe94c303dc06a864f0c7e0a443e7cfa1011201f45b6429181ee0354328869d14de2c4c871829085eb2d0457f807d05e9190e4778b06811b1f3c046422f808e08ba169c0a10152011c03c408b8ba2022c0a085cb174a022c0a083c30b9608c43218e6f0492089c0bf81491926118c1d880f101aa193c35385cb161a3234182833905a5190e2e58c268117174428e818304360284804821303860f0c218843504620ec48758e6f0ee60924113814908c6172c0458bb1177e2bc45dc87950c86298c4c6408b94c2022c537c0f101aa193c3538b1716320c143e782d294c330b457f8c47168203cc295c52b01a923be28c90228117022c7dc847a811703c406a864f0c7e044c03d808b0f9f0df4333474f9e1203545378bca8a57192432786450c7e14ac04946839a622984155462d9e12035407a8be48bdf3c2406a80f317bd14ae1bb8fe48a5314a405580b3161114a657c80af184514561978d0e896f2f2408d8c1e855b0ab459c80a315f102a625b80a90a29124e2498b3c815302bc0548ae28a2b2bec0518b3c896f02ac05980a515cd12766138b57022a2fa2249c75d186911fe08a8b5488f72dcc08a8c10874703dc0758b7e85ef3b8c23d8b52857b019408a8be2855b02ac0528ae484a32e945f48b0d174601f45ab42018a56127429441859d1e33e418b830b1645050610084310b76348421a851d04a215d41d183a5055a0f040a08e691a4e04f40c282bd02121d943e780631c290af61cf874e830b04d41d2839f0b7607e43fa85190c2631540a8818505790bd657f8b9717462f4a15ec9bd139224744c689510646371c74386830dcd061687189b7122e261c4a589c31d0e3ad433e41418a3a10d410082bd19d61b4415682510aea09b40c281f91a4e04d48718cf1092611b40a08079042e11fc28b838917050af612882ad04020e942ba84310b7634840fc85190c261fd46938d2318a90ab60e78250852b110414a4251840217442dd826d1a421634747817504a2178415e8229055a376c71a82dd862e0ae4185848905ed0ab610085bb0b1a1744747817504a2178415e82270efa0c5c13681851a4207e428e82ad0c0a0e2417a8fef09360b5468a807917061f12156c5bb0b1a174474781750bc2091c3be8431086a14640db8d512045094610085d11d1e0c5c21881851a4210d40fc851d04a21d5c15682dd0fbe06dc70a87d3027a41a422342dd83f214745658ceb228206ac26a84f90c5a2222156c2010ba23a3c12885bb02ea07e42c682ad032606dc0de84b705b90ab612887571a4208042dd85d11d1e05d421a877d058e06140fc8acb1a4e06ac4498051111a122416a8a931721094669082010b7617447478175086a1df418b858d086209b40c281f90a3a145412881b708e6091c09e8e15097e23ba14accdd178a305c6728ce306022b12128c2ad058e07e456585ef1a4e094411380e11c6606ac14a8c61176a301c3f78c7a8a2b16ec2e88e8f02ea1df418b843104da06140fc8bab1e62385479d8d610056145403c4bab82ea1df4163843503f22b2c69381ab11260144446848905aa2a4c3a98b918f8a01fc15781ec88ff15c42b6847e970701fc05e472986461ca2591c4bf1d39181628b8604963721a44404a1797222e0c08a8b228fc7025405e474f85562c6a368c76d03f61d4a100c2011a4229b4685851d049205fc18e90eb04620ec43688e9709362c1c2188445195633545e246d19cde08041258d2114da147412485730ad615bc875858d04620ec450b846d08621b4415590230a2e4504222874f19911b4628e83890fc6329c5df86d1189d2c6e309907f21b9080669087731cde09240bf856b21d607e458d85190c260804549843118a90806737856b1a42070c53687731a161054070824902fe089c18e84891ac2052403c81a504012c3e5d58bf5161e332c5ae420181421dcc8758d21046210c4881913102e208040768a6e9637348453687731cde342c20a80e10a3a09240bf82270ad60c7487581f907622c6c24d8e970862358c28d83890882) (q (ReplayFast.packedGroup 6 0x12de6b48522892b12cc25d81ee89030434222447f84fe0aba15ac27f0569117679485268787134c26c888c859302e470d424b83ce1cb2042c5d1010a172c12587810b4e4372156c75d0559092e04285cb0496147470082c91e223abc20b424b810a172c6fe84b30b8a17dc1254363984a11fc5f3424b8b96021473a8e011a3a0b2470885e11bfa12cc26184bd037a21cc21b810d08523c8c71f824a85f703c40758b88859302142e58e011a3a38441d88e4b05f60f0c28e83890f59092e0d581bb1586224a0ddd03518650366306824a814b07a4708408b814a02ac57540858a3a06ec0428d131f7d02162138435010a14742e585a703761e0c30782c90b161784045882709e64514811408b8a3a172c2d387830bc22262042c42703760b2428e84952022169c2c585e108b6033424485cb0f06183c5fc8d1901161fd40898085004a3de2045c51d092a40442d3858b0bc2116c307829306c6408c04584d108da06ac06c43638a3a2262164c1bb0632147478a84270a3a172c0dd858b0b4e1784221851706a60d3c0db848102fe0b243fa8d5f00aa2992164c0cd2046044c04584ef096d06ee21381ba81b321c4449887d01b221d20ddc5a70b96420414985c50a3a0c740dd84171f0a344c43985d1086e0d8c2fb87e70a6e3e0c321814f059206ac350823910e90b262d385c50bc203343fa827f1e46094616083ae837714742f087cb1132022c3078293076217142e885a71f86109c1de83c304a21d7c46982692206033400181bb08ba3e3c525871d0d422c0c0b288e3146a0b2412748d38bc2169c3e5851d1132109c1de85c50886022c2ae80cd00463c8a3afc5c508b6122406691030ebd1a8638e837d0d41226613f83bd1e463e243f5475f8886096c81191070ebd075615081d48f97169c2e587828f4f01bc137479d8b0e17da3c1c427210118162d386048ebb02c4679474d91160a34470473d83be33a238ec8d7130e24fc79988808d432734470888b1e662522333c47b188d117628e845d08b644ea0ddc4b5098e3e3c0dd465f9a0e25f41bc8984891f123c03c41db86c2076c2424645884e10da321cd3713de0922316c7c51a6d17be031805f082d16f61968436845f060c117455d95ba2bca295c1c703962cda294c0f71a8512de012814a890312d47d1430f897239fa0eec4b320f503b60ee80ec85f70c3c17d43c1852e1d321d1c51903e10d06197836a866f242c1be8914836b06d47e5885e85f31f241bc87d8859f00bc10b82c4847308e41678bad047e316a11cc2cf047608e45cc42f789aa136444c42d3931a0df44e942cf98b22ea41208c9c806f00cc01b803115d9099608b811516c909460508265015215dc066804700fe3ecc881822b159e2daa076c25116f603b45c642bd858e000c7e48e3c852b010c0208bc68523045c5d9425b804e4092125c27f0aed091e0b88169173904c6090865d0c963c2409880d483e72cc43ae8c0283c70db41b4832b05f104be020812e826308ec098865e83bb03c41d141b591a605342308576830323841be88d6828305c411d8c4e8047008c08940938aba1914049412f808a010c5ec40f596b2045c596407b825e01ec70c843101e904be045851d0b1a01ec0c0812f071202e45d3835919b20f2a097c18100f604bc045843102820ec464b8c27174a2fa46498309089a030420283cd079e326464783610885014e0298de6830301ec21885cd01eb01fc8758773022501ee0da807b0a3a06041c483430f7604bc045814104620ec40ee81cf1d1e325c6138a9d174a2a6c5ab8ba7161a03d406a806f0c92191404981190386322c158833721d507766ed80e2836b01ec0978141093901ee28e81810f76022c2c6807b07963ba41cf80e10b1a022c03d83cb039e3ba4097814103ba098c0da81e3057a182c80d41e3965611fc08b860b16a107762c6808b0bde01ee0c0807b0a3a10d47c587bb04b6188203dc51d03022e9c0508f8b07820e241a1812f011610c421a81410b1a08c41d886210bc2169c2bb877d045206d40ee8247022601ec14881e30c5a14a20f1c6490c9e191431f808903c60b4c15e41e396862d3a0eecba700ba0e243e582270a2e01bc189824908e62b2c1858a6f0f06182c79241b5967234ac25b4181811605040978231076206d42e6858d011617bc0a0812f011608c41d88181036b0bdc64b8c2719262e942268666830304bc05e82c700060f040458431086a163428e86210b4e17842bb877d0452089c0da85cd062e3de4241824b12aa044c0818181090207ca0c0c60b030106d616380030782163428e84350c4217842d38577044e04bc21881b503da173418b82491e0605fc23982b91fde126a0dac2c70006163431085e10b4e15dc114877d0c1202120c2c44d192902161558085022506063ce80e482eb1e9c5b48c39022a301a097c1dd0302022c28e812f008e02dc80482190fbe076c39e807f042e3a3c28e8181016e08640f181db14dd04be0ee808b0b1a14740978b050712421478a83cb00c60b3c2b68575036a349a097ca6103ba06040458431086a163428e812f02ea084c10c8f110e3a01748a28d271c2a16f409e85a91c6606142b681cf0eca190a0bac12f14c207740458431086a163411883b10a3a070c14a8175079615a42b881cf1b12349c2de88ee82eb16341e081751ee1) (ReplayFast.packedGroup 6 0x43ca3a7c0031a75066e001819a8e5b000c6d247138006416a388c00320591b360018ffa8d8f000c3be468f80063f3a1a8c00306a1033600180cc86bb000c1ae4531800614c2344c0031e41032600180c8877f000c1df462580061cb22e7c0030e250f9600183e487bb000c1ee45c7800634ca267c003099d15de00185768ae7000c2f2858b14da0fdc07e90f28aaf0a8448f42e5856e0b9224fc49f1a2d15162a2909e86db145c1b641db8aae076a2b8c11917d5036600185e101b1159e2bf857b11c5157e4c78e7113b9156657b8b94898f0a9448e44c5977a0edc66744bd967e221a25acd6b205d0a461488b94894f158c2e744a5854a229a230c0030b8e17f2207c5071481031e0638710836702ec5794131881e417a057c4eb015d04a60d9812881e703cc098445f8b4a156222dc58d0fb50c7625284a683b7168436640cb8a26076a011c0cb004507d62c581f4849b1604363422f8f7e18920dec433088d060e145868e800706f42e584c70ae634dc0018ef5098e09340de8183008e1314525878b0f221e24001824d06ea2b620c1c4c70d12157c25a85f7037a118422f8183082a116a0c1c0031dea157c2638183049a06f418e913d096a17dc25e87e5045e083410480a1098a34948958a430e9e159c52583b10fd63bbc5398a5315422a0c2b8816f0f29000e0de85cb0005159e230845f08b71ef421b4003837a000c2b9845b0ba234dc7c78a4b0ace3e4a3a7c00305fe0c14568457181e203dc52745678762159c2b885730abe1d3c52c8aa515123352263c5d1037b06f42b98d371f1e292c58b800308b63e4a0dec5cd096a1e7422d8a79049a131c25a8461037a430c55c8b170ffe2bc6086843694f32bc42e68a7895e32c5c001845b15e11ffe2b98d27098e12d40dc8eee801f0c140074537839214da28dc51b0ffd0e4e031805d07252e061f783e70ef92c7e4868379123524ee58f893a96ff07740db830f1abe052a5bec50d099e0d3c2a14b7b8a1614342234a0983ba0c3c1b541cb8396282224ac4951b492d9e7d882dd0aa12d7e24585ab073e3ec420690ae8dff12ec37f4b4f86060c1c6664b23873e0fe20e5c1c703952c8663a8c8303922d7a3afcb67197103be3af80ee8f570fd402687aa81df2c8459180ef16f52d265a48c43060e30ea5a4c309060a30f2247cba102d62e6a246c48d091d072e0e58b48926b168c49a4a2d9d7a2d3a307c60f14592c6658c865f13a12dae7d88d3f0aa12d3e0cb84f103ba0c3c2674a099ede2d3a47dc06f11f527de4fb837514112b261be8ac896d337044ef4a778b4229da5b3ccb5089a30c249ac9350f85290614e8a41218d28161ba8a048e471c8c4e3471b8e36378c6d8446789a6119a5acc047009a29825aac1fb115d2d4618a8f6d065d2d1622a850310411d6e2d2875a88eb162423a4b4389c2220259fc1fb1161255622a8954967b114c6884b398b1a235259bc58d11de174a598c57d0afe236a13ac27520652a162bf8a84893f1d0c3a08e5b093d2cb62c0868a86df135c1b74595833a1652390c5a504461c82595c50f040e400257dcc6f13a120de41b8cfd15f51cee6e7873b158d23ce4798c9e8343068411581328127328c5958c04807f00fc0494b2b84ae31e2592c32f059d2c8e3af8b2117252c7e0b5817118d5028e04580a316812c6632f8ecd13392c5e2af85712296000a588c2b91e051e9e8a987bb0f4e0e4a580c07500da0e42579c541174d18b64de89450512237212dc78104b618b223acb1108e90d9628d8b0108da0d94579467382e219ca44dc89b189504a6094913e95e705cc5794827817614fc4134b0f8b8e3dc2584c0b91a5d2bf66648117182d2bde5c08b2495d32bf457b8ae8960f2d9c6028115186d2c0e2e985891e7d27ee26d89fa95ff2d145ea811518312bee14e8d4492f32be44bc46818a361a02503c5bf0b6615da2eac5d5223524be49785fa8c1f183c503497992f2246a57cc2a512352bce58081f091a7138c4694af1939a269c165898495db0a8c4734ae791be370c46b4ae5a286209a516c60f145923be13688ee95c706540174add8bc6365233cceaf0cf12b6e6be8f5e959f237c1468888959710045ba4ac59b8636043774ac393a6252414488e095832cfc08d8bd0941b12e42608542940f281c1ba8a0c95370e645d74a7b8a164002532cb3503922f72531cc0f022e3302148c291170d29862868370845f08bc009854294b710ec7784a419b9e33ba51ac047009a0da21b6c32f06d9282e30c87f484170e6c47f42098412082c03c420d841a083c03c49ef8736244a4aac5d90b36387c6e041ef89fe07ba477c26b00f1234e26d888c8f9704645b8460f8f96183c1bc89ec913313546da41e18b5e18520ebc1d703c2133a439cce7062a3aba3e5c37d0c1d1efe35682e48743440462540af8ae60e82000c0af00011eb680e8c3089a307e42684675853219d2280c5db0a0119c628786708abb135486944c58aba131206ec0e901b91e0e1958bda8ebf03c45c2475d82fe2b2a1d4c32b0751074628481d08e3b1f7c80a41118b1a0442350c5e50f7d183e505837713fd18362cd8e448a6f30745ee81151699019683380651656045c59c41ef8b3635e20abc15703dd12fe25f84c906e1131626284bd06d9148e2668133065d119e814846689a313042668ac10da1))))) (q (q (q (ReplayFast.packedGroup 6 0x6544a786cd04aa22a20cac067051215fc11b8ded0c5a1cbc84c8ced1b822532033ceef11d2233c01188df0bc60654033832d0d9a228412290e504ab10c459887f91e5637b2122c0670046237c0ca8241887a3bc2033cac311ae23640ca88e90bae233c777849111c63df4450818d00cd065612088db11d21fe4715872f19da233c474819521ca239c14f911a832b008c46f84311586239c47484d511b63c9c39b86e9032a157446c419591d2239c26a8ac311b63c9c39c86290e6e1acc0ca802311be1e1421e85170ff20df43f387bd0752341446e41959586239c01188df0bc623a477781950ff209045988ded0e6e1be4374855d11b20cb428b84af11c63e4c2324241a182008e467841911d2091446c8255048227c446e88eb0bc2008c439424591d2091457188e884ab23a44678b3111b609548729095119509564748b3104aa239c84f872f1b42233c2b287f884ab18744748b311bb6095446e424191d20904471857b04ab379446b424191d20f342488240848b2bcc46b424191ce237421888df0ff22b0c6e186e31bca1ba42bd88e3091208cc47241f391b610d447441e58dc61d142a78420838303dc0588920835f124c13281f282cf15946eb88cc82cb375c2b24147852e253a051c5850732167c10f831c811b0e8c1f18e7481171034042404f9cd20c5c2e58e4c800f2d8c5a0804d16de012c5a6801f00c2001c0458b47028e21240d2846315d62c9c2398b6d056e02340b4804f006a0ce40e0408d809a2dbc5b682ff00922cd40518b5d04aa3c7a045c04b169a012459a8aeb035e1fbc5934007811608c40248b35164e001432786a70c7e192c01980eb01462d740268b6f00423dcc0b28b47048a059c3178f0316da001c23182550b1d001e0258b4d01462d740268b6f003e01840a481a515d60234003824082cf01345b7802114920bfc1818b6d16ee0b6c2dc83be82cb08c40248b35164e0014327866300962d3476f8aea8147012c02485430f35001e18d81650606001c0b4816716ba00d45a380bb1f9a2cd41e780a307620edc1668b6c81470c6c05d8fcd166a03045a081e50809001e1818b4101e2028c0188f7302d618bc330800707620edc5b682cd168e08fc7da84631e7d001e7b980a3168203c4018862f0d4a18ec6dc864f14be18d43ca8b47000e08c40bf8089034a1d740a78b6d08c6163a12ac3b7048317445bb41e5889a07064138b72806b00d461341b1847607044af4127824e3c120b9c3531c6d00d60d88be9093a32645d280c1190e00d45fc8c9302e60ec42e88c9721e20954118824118ae0b6c016815c82e700d40d8849d17d232645fc8c9300fe0d641e28f090c961974090844d0ba2325a01acc81036212741828be919322fe464981e500fe0d640238041078a2c342138ba504b6321c4af864f0c7e00d46dc8c571276049c0b9815d034a3e84646430580662e920f2c30906020c1464b8c8f191a0d841ed8e368363326447b87cf192e352c1f68c8f060601141f783e7018a2a745d285d3089a324c5fc8b570232322c70b8c81190e08ec18d8b7d02ca24ec0d8812708e2359c6a380550aee01b40f2847f0d7a133c21f8fac96fb00cc29445d38f9e325c6a583ed191e2e9401988f7060601141e285d31bcd23de0558b0c8ba71f3c6a583ef1c32320449d81b108e2174a3e7cfc319310d6605080b301360d6464943c581e22e92046c8f7011a23dc3e742f581522bdc17a43bd878a0ef406c46dd8dba2cca130c21f04c129d653a8bc296872ef411d8ca4967f32a411d8bc0962f11346544b0f9b8a238a57bc667089a415a579c4911ce2238a571c8d711ce13844708eb50e2e434a56ec5910526216230dc4e90c3627ca422c2b30cde07c2421c843108a207c81b8d8e95b3216c414884b223a202a546c80f105a213488e885c90571f743ea87cd223a1f1a00cc01910560edc5ba43d98a32184a1ebc3d9074e0f5c2068367097217de2fb84368d13303c652825718f9150e5a6825716690e8e3448da8804b081c0c985e10d9a187436a8ef10a16150c0f3834f0746057c01680250669227e0248a8c912f1a2407247e7858e3f7419d831f06e231941b347898b0e1f9c2c3889f15a2447444b434986921aec88f449f8b561e2218ec31d093d2b4668c87e7111927de4c089f7130a0e5c4858015131613e4200880893ef10d44bf49718866260a041c0810106027a439c5ab0b160e7c2bb478d8b56161c2f2802f065e1e3417688730efa0fe2143c18b04420a1c4b8452ba19e27da0ccc19915c501a629580689573251c1458888954b138c5a14aa1a25a254a544c6ff03e1078e28681e295070a2446f45c789d6171a53cc32f224e00ba539cb2b14b31b345708d8a8c6f1154768863694a73d9c4894a4f81222dc2526c7b91b021d1c88d4a4b8bfa174a521ca4d0ef9020e04184ce88eb177c27684749483135c2728890940f115428186388fff1554410460381b624722cac2a70c0514c62ca853083d737840f581e68fd702e4701400380062e0224ac003092914be001852e8fb7000c5be436580060d923dfc003161d1e4e0018a068f23000c56e4539800614e20ebc00303ad092e001824a87d3000c1f4468380061a0a0cfc003033d079e00181e68bfb000c2fe478b80061e4a1e9c00307a5172600185c88f13000c5fe477d8006) (q (ReplayFast.packedGroup 6 0x202c16b838f10510066245829300361d1c31487410c4e17e42f3801d0526395c224848b0bf21d5c3ac83ff092200644008cf71029007617c8440803737046cf88168033215442889a713f615f46c8400b803206f400585e7084e0e8a005c019084e0064303860b037a1874008804d008e0eec3ab807b08860dac266800b003a006c00f8047009201840898b7f09a201921ddc5e70c890e8e22282f98eae10da0e6c01d00361d8a0dec2f907461fa43ec861907761fc40de805d009a012c023806109f20f1410d851b0da22d4c63487c721721c5467690fb1b82446c0e6877b1b1a1dd21e2c4330f8e13e43ea832303ca013402386e9217207e450441bd837a00621ddc37d0f8d0e8e17c801910ce214c310860b07460ece0238049035d0e8e1be880a871f1d5c41d8dc30862212a17cc019009a011c30f88530c3a122c43588651b821d143a086bb1af60b5c41487571076202c38c8dc31032212c19690bc85af21ac245886510a60b5c41d848b10ca37043a286b309fe166c4058d790922212c42d843921ae206216bcdc10e861b2c27f804d008e100453b8819217a0c7c196900510950066023804d06d21f2400c82d705f2011c1c78b7106f23bc43f4438f808e013402486dd022a1a6217cc04d008e012441f83fd10621b7406d87a885af013402382d70b962dd216bc01905ae013402483ff07ea1f4216bc7d9008e013402486dd079a0b5c1bc80850ea2335a16bc7d9201a1874430868d100d006617c83a300320e3c16b8adb008e013402486dd073a21546d786e31b021acc39c8e5707660ec440784e106ea3fa489a840719ad0ece42a83cd00be01340238063082e2b2c41642d785f200641c783a305ae215441e889f07fe44d440742d785f200641c783a305ae35fc4c0438f87460ecc414886b071e167c3d843b387460ecc3ab883a876743fc435401985f20ecc42584310746006441443b387660eec3ab86f5103d0eee1d983bb134e10c441f43bb8746011c0268049077610c4426882f0ff61b746a483750e8e335c31483cf19ed0eee02f804d008e0124031881b082e2dd436e87f7079e37da1d9c3a300be0134023806307620ecc00c82d7105e105c56542d78b96227a00cc3b10042018c16b86f500c6017c1d88417009a011c00c43b38746215441f86f5106235243a086271c561ff217cc43505f10e8e023804d06d21f2217cc047009a0da43e4861f009a012417c83ff07ea1f643e684010fa10be6023804d06d21f643f482f90f9a3d6c5ba87d50dea17ba1acc4471b1a11121a4c4fb21750ce62d188f4863b169c30c8ec8862f0e9c2f185ab10bd03fe2898d8d02f20c5c85580ff0b8a0c7400984bf01190c761b384c90ef90c5e6c681790a26426418e85cb073e0c5c0098fd30f3a10da18ec3ab0ada36342d88513207e01b418e836706d212e419781590c490c761cf856121321eec29d85350bed0c5e2b083d6860b39bc21b42c5843a087c59c857684b710d44d342559d6a262a120c30b1f6106562c687c50aed020e0c5828b0e7609ca033cac3032a23a412d808313ca0b4c12a806722a2188427c82410872426421889e1135e11542cd8de90b0a388447e83b3178909060ca808313ca019c8a882d30c5a10c455189ae80cf065412a8431135e3bbc04189e511d2019c120862d0802021421e87a7167d090619685e31fb2426457286810555019e12a832d032a020c4f282d30fda23a477785e300ce10c421e8517135e0fc42c282411fb2393c3c1810704d227840cc81b709ee12bc09a846713b509060ca825500ce10c421e89af01062794169824084ab020c1c48067032a27941698431135e109c120825511d217445a14255a072337c7ee84c484830214714862c8107065412d8eef0bc623a411080830216095419683870d9a026445e829b1a8a1a4c3618431135e161412082c71fba0eec53084390c5909962838e4884ab065412a898c8483065412d8eef131a23a411087ed0bc6041c12a832d0f221b340cc88bd075a0b1414d8d4504820ea41778dcf22a218b446487491c91095612d819511d208847778305133d09060ca825b11d208841328241133d020e0ca8eef04b6263412a899f06ea019c28584eb0bc60c5c45e8083031a0244741829b16e22d9435f860b0c563a3453d43178c3a2caa182c2651efa22f2132ce8305361adc3488d4484ab0904033ceef032a096c2f1915104aa0cb413282d313ca019c3668221117a20dc2ce859b0c5a42644f042db8c821e4a132c19522a2096c2ee8eef0bc60cb46f4826500ce1b3411082b1117a330455f8507087218b42ce8e490e8610c485189ae84cb065431091511bd20abc6614255832a45446f4899f04aa28144c689e509ae175212ac19522a2267c77782651bd20dd419085e3055e330421286cd04aa22f2132c1951319096e4a8819580ce0a240ca914f04b6253c1208264859b1e0c17682c90f0d0996033828904ca0ade218894284cb019c1448195229e096c4a78ac312821fe42488a5b12961b14316425b8ff2019c144825b128210c44a18e2b0e6e1cd437486c31586099484c84890c5a381c4a542658466253212dc4d500ce15fc25a8dec832b019c14481950afe25043fc8245158509562828091069109166f687370e5e1ce435d8ced0c52397a0cac7f9065a019c1448eef0bc6) (ReplayFast.packedGroup 6 0x11140728689123d0e4e2d58577072a080438b8d7b07261074232c5b713f21a2c513446387ae0ff422ec17f0c810ff61f1819707f9101e4d38a2b1e8a27fa1ebc9d5131e0f5c2ed83e3076610d420390ed043a122447589b1123e278c1cc858508aa13dc2d183910e15101e47583b306fa147421984070712111c65a8b430b9a3462203c3e3032e041418a8063027e0ff21f1c3e307560f5c1d583e3086a26c41d583e312a623ac4ea898f0442117420388be88bb27541d9898f09fa0e4434a8ec6882f114c16586b50c71101e1d984f11d8a07e44788e0b0e2d0ff627881be87c7101c21983e307fa0ecc21a829d064641f44bf429d88ba25fc4558399053a105a22ed07d09f2269c215c39103c9101e21983e307fa13c41d984f9086a101c215845d1216116c0f2445d89f23d9c14c874508b625fc25588d688b71ba426b852703f23b12215c31f062a377a20bca8b0ddd101e21983e307fa0ecc21a840706fa41f44d34407876613e421a897f0732235c2c28a5512150ff64c183b313820f9c52943f396161d121f3c7450dd23cda1f1c433128e10d44a183b309f20f8c4a6859b1af224fa1f1c489127e293488e9112809b013461543b3802a0eca1ebc43313950f162198994877727dc4c743b39da63b2c1d5898b13ce2be442343ab8c323d8a1d1c4c30c1234f21c9c19d0f161c4418f841f1349092e05c824a87230df458540258daa13ac1558499091600920c2c19303090e3e28585c686db384405e4369842600d207fc2f301fd0d6626184bb01721892139c4f10bbe075c1c49149198106561118272800f001c0ca4345800e2b720ccc00703310d060038a788667001c3c6432f800e0db217cc007166d0bd6003834085af001c24642cf800e2d42152c0071649097e00388ee8413001c104420d800e0832122c0070a4508de00382ce8437001c3b240af800e02ba10cc0070b25085e00387e48423001c19941ed800e1f7a0cdc007033507360038590837b001c22d4185800e1c720acc0070fad04460038110814f001c3d14079800e1c7a031c007065d01860038216805f001c017405f800e01e202ec1851921013658b8ca4809733142268cc0808f011c60a404994ea34b2023cbd3089a304201ecf8d083e0c8c4c04021800e363417981e902b2172c1f983ab0a29007e27c845c803743ec5b4400b89a64342003c00b084e002c00d80070bf2012c1ac80070faa1f8442c859b0f9a3a4421a87ec8037006c003400b800e007c005801b854a1e6a005c049000e013400583f50fa2006c3ea400b87fe001c00583730fb2113c3758edd0fa9007e005805d00c610ac1c58b590725006e2ce870e80330d0c1c840078fe2001c30e8018800f002c02e80630fe20e2c02f804d008e376c3c38019000e10dc2f784e913e63e1c18e4007803600640058435009a011c3c38ddb0bc20dcc02e80631a3a1b5435e853f0a5e00d40c38007107620cc4178e711301001e023804d0042018c16c8ddb0f0e007c5a7851d039a100c00387ed0bb60a4c806803d10ae20046e1832309c237943738d81140e152c6e7827b037900f63da8e56800f011c00380a700be0174025803d00920184031874b109621043fd8c6321c61ce40b6862908a204545328e0e803f017c02e806100c6007c0e6844f0dda35ec31381ed1b860e8c42541ed9016395c40041cd90a620fc3fe825f109d007e41d8831105e43544c0401b892200661c9800b80361fc400580190fd2007c0e68d190fd9073600d87f100321fa426a8211039a07b43ea42118afa15fc3e6807b0f0907b63ec801b0fe200643f487c7048a08dc3e487d1087228d200fc7d90042018c3ee84d3003e1fb42bd81cd0faa1f1c16c837d19a210c416587cc839b012c6818f5f0e1a1f243e8859b1b1a1f8200fc05d003e01847b1821b0ea605240d5401b8032002c00d8047009207341d0401b83da084400d821905ea0b5c3bb8d710ee10bd610c81ed0036403402382f510a20b5c40b809106f22d9217ac1ed0f36006c0258e84843307b4108879b0036403402588611d0a1dfa0f6c2a90eda017403082a90432012c0238049000e14dc01a401b83da0a4c02385a70c26145c150801b0f3d07b614981ed04221dfc16b87710eee0de41d942d78a2e169c3094211903a21b438941ed83da1db414d87b683eb07ec01a41ed8526178402e804b008e01840f6881d10da146451f84ce8033002c00c8047009205d20dec77905521f0200ec1891689006600c800b0f92011c0268c41000e01243338115068a303200cc019003a011c02690bd065a12440de880f109a2a3442e87570af6379441e41bd8042018c023804d0016124416c801d0bce143427a8a350c8a0ec402f800b00ba011c0248061039a1fd41de827f03ea084469481a5026a0bd4871884e803b00543f6401b8122001a00cc29300160134023848b00320da489b801b0e8a1d0437c86270922205400e8e571031007621a87f31a9e204200cc04d091617e4149805f00ba011c0308063003242f4248831f065a06f416b875705f20e3c3a08d7b0c4e00746b283a39cae21021c7cdc10bfe167441a42f9900a1fec4c08e2d1b810b5e56c82d7100a1fec3fb84ff0e4d0b5e4218d651cca370441241bd808e013485e832d092210d44154019891617e4149801b0e8235ec00c8015003b))) (q (ReplayFast.packedGroup 6 0x3c0452f41b3875606cc55b43b3874a10221d5c23f1a960f345388ab11566113418480b3156629c41d28df9081108fe7e18ab482771164229823f02750b4622b8453076e0b420aec15d005a3c0a1d2ca7101e229421c9cb1d171d0d36074803300820c0c78543358b1617f453643339ace2d6a194c6b11fe10c9e36382ae83b71cdc3a285451b6107560ea80db05c6076a192c29b064a44842a985470a9a15542564315864e0ca431142c5826e3d1215bc98f223a26c214ec3a5045a15da139c4350295097630c89f3002228f2129c60b1909052e0a580151359052e09e814b134a26c44d3897f03ef13e4191842a83eb1474109803503e72d54442414b910a147430c8a0b042607d4457407984fa01e20a2c14b0c3205120a5c9511292051430e814b128a253c0f981f7128210c44a182439c560dbc39b41f783e6253c15b9099129a38ac39b86e9046507ce4a7837d128e39944a1807b119e016c39b86b31fe20b1c7d841bf874e05ee0858006829725240a2861d129e0df40a589430e6238aa0a5c1450c3a253c218807b128e233c2bf8de4828b052c6ed89450a3237f40a5843d128e05ec0df81f7028a0ec41ce85db1b861b846c088ff12961ce43ad8e5700f607ca0a2c17b028a090c2008942848725bc88e89a683ef052c6ed85190b4e184c149894f03ee090c1ce848b101a253413185a111fe036c467821f04ba1ebc33e41f78296376c28c8253101a125c13681f684a7052c6ed851904870ffc0a28415082607de1048095842e0e1c04a867107d62a220a2c39d02f614646fe814b087a051473d87af0d91075e17c8075042d06fe2bc85871bca25420bdc5191bfa052c21e8ddb091225344a289470922253c69a8948829714640a584271bf9052e0a5894d0a3237f42d385e1088612240bd81bf03ae161c24581f704860e24521847b019a440a0ebc96312da25cc4bb803b12d106fe24481be82f7110c244817b037f0e7c2c58a6d081a17f41208c1a829714646fe85a70bc211dc0df814b03ae110c0bd839f14da10342fe83f91a7e3ec20ebc95103ae25020fbc2432215075e0a5894712920dd409e887d09ca075c4a7843512861f0c1cc8da70dc61ccc0d3850083af124421a894b223a250a0a5c14b0a32075a0dfc14b0a3206fc0ebd053128906fe2c585870b1a158422a85a70bc205ec484896312d20b1446a893512d905ee4a18e65128d052e2d0814b02f616342c3858b0b1223444b989a712de21fc1cb876a82f70f3423b85a70bc2225c789894105c6303406d89048297106c4a04145920624046d68906827f0e744aa413d875613c409f8433076610d40a58781049204d40a2813d037e27dc0eb81f702f50936289911883ef0df40fb8aa31d723d14379892912d633b47b341f786fa13e44d28323200a07944b290b508b623120ebc9f709f205ec0eb89a51812283a0ebc37d09f22a8c50a90f7125906fe09e813f029609240a283b3075610cc21a83bb037e289c5088a2b143e370c1be84ca837f10d409f84330756052c1248135027a0eec3c081bf03ae26c209ec13f0296092409e8145026a1dcc1d9851d075610d4126897f04a6249c500858104e6168c50181f713da183c27d846684e704fc21a824d12fe10cc1d5825313f20e642ed814b0492051450085810766134c2298d37043a04d432386f310f5094e09f8435049a25fc21983b302961e0469b8249028a094c10e81351216160426985d90b3e2a6c4ab8f670e8a1be443d425392fe256c49289f507321b92126c13f029609240a28781076613c42198435049a13e4129827306fa0c544d2829d12cd0c561d98435027e10cc278814b0f0209240a2824d09f2094c139837d062a241c499829d8646079422d829c862b0ecc09f8433029609240a2824d09f2094c2cf8d79138509ce4d38a2320fa25ba129c3b3049a13e409f814b049204d43c084f1086610d412989a712923ae453f86f319da18020fbc1f720d1094e22984f909ae094c4d2832303ca1ba441090b9030e3b5a129c37d09f21604233424d875610d44d8813f08660eac0a58249028a272c09a8f4513b9075e86d8f45049a100450c41bf88a6269c4ba8939143a284c75c85810bba1694111901882f7269c0df89c106463d140bd41bf93ee27fa0bdca2b21fa286a0a5c13f09e217344f9413f8756075c0a583e3032e041421983b30a3a13c42ef8a2d037e07e475781090b0e3d8c0bd813f0efa43b4244856b04e627dc26b825284e714742e58272859f3afc20f832312fd09ce19984470f55094e27c84b7125d05ee1f181d70bbe28b40cb84f1037e05ec32090ec840b135c269898683ef018c18a41d787660f8c0a58105086610d427885df021228b40eb82cf1b3a0f8c2ef84f1086a0ecc2198105032e052c28e8a2d037e075c709817b0c82122454982cf088e0e240fb84c10cbe09cc3e58c4483af07e414981d7063e08144d389c1149a2612102c4f922361d143a086e91af642e420f898282973d8c1d9851d07c60f5c0828433086a13c42ef85f507fa04d412984631cc243b40848a2d03f205ec10281d702960c7c016833508e20e4c3dd834d1f7e0d3c6b382d707ea1194203841f0dc61b84365847308b613dc4f1447392fe249c73e898088e311c4203837d131d11c64fc837d14490e4e2e6839288cb11944d243938726) (q (ReplayFast.packedGroup 6 0x10da079c1ab1de2005411285e50f0204340798436835708942c685e50366017c1c281aa836708942c685e5070e06ae22184230aee169c2244033808200cc67d417d841a40020b4c39f07a505061cb871905c610041e84103938e279c05188e681c33db45bf40b599062f8412c8c66814304340cb81b7016a41e400080a104e206943108009006a312c21b8105076215cc20a80e1178a0bec60b8141018232ac0d5823102f903ce0e787be8143065c83c80a1000202d40868621113627544e889d311322702050c001032e41e405a8f47036e17940bf831b093616a431080a11f8a01343df40a1a21e2bc203ec17f0bca1b1c16d404d8852073c21b400f818206aa000c5a703ba0f840ee8611032e06dc7a380b520f206cc6d180550bca06940dd84850b9605fc537879300fa09c4214843702060ec416b80a1037e0b2401b80ed00020704007817102821d7c026829516923504617404d82e203ca007c04d001e077c0b48c70801f2bd45f78bf1001e2fb20efc24f19520c2465241c1990a31fc11d80d50ca21a74626400181da0004123848e80032ef45778001176d06fe5ad87ad06c605042ac41bb83ba18440cb81b71e8e0c3c05a90790366368c2f2817f0f26126c5728f8322860c446b38e1b06ce10a421b83b116b61eb41b181411632285a0d9c22508b9012e0258c3683573a2c147417988461b1a0b9c2e1067105560c5828b1a362af413c8d810a961ce40aa416f873a24aa0b6c5af0bc2361430a8ce316f212cc0f541679dde002209dcff9090904b648980db1365049e5a78cd305fe336a092c2931e65027604e850d0c49048619085dd031a3a0c284870881ff13841918d1e81f7177439040f98bc606fa07bc5dd11d9037625e89ba81a70a5c0b340bf805a093205ac5e5145901f62b6807c8167179414e40b19b1a05e417980ff0a260dc40f4815b0b62354c0368fb68133176c22f40898bca1df203ec56107d10166084802e80af158c533403f887e178430e833516bd00661ad81e706b20d42006c51d0719002600c807d197a00340048bf9177500360048cbb007e32cc5d8800d180230cc0dd8117195e09a401a8089069900fe02b8009007e002465d800d18022ec406080e9157610140698309060e0c0c05a8649196e32c46598f0d0caa0d5406e812d18ee0964657824b0375015e0048cbb001a30045d880c101d201041e68cbd079e32cc04c80d30c9e015c7e08fab00b232da02bc00d18022ec406080e90132034c32986db001232ec02b840a8133002465d800d18020f3c65983cd07623bfc830408982d205b463b8c5d18bd002665e80990012022465b800d18022ec406080e9006630cc0dd8bf71c2200d41b080d31966193c334816902da31dc02a8c5e813300240448cb7001a06ec0068c01176230cc05981c3018203a402080d30c9e192c08b86770cba32bc09081df03d200d463b816921c20dfc1014053819a044a004c089196e003460083b1186606ec08b8cbd195e09a401a80b11a260f6c659809900a600346008c33197a045c65781bb1c22376c004409982e20262004c3db196630cc0068c01176203a40198abb0cd2193c32b800500120ad42e4405384d230cc65b800d18022ec407480330fc6014c334864f0cae17440048004816300346008c33022e32bc0dd8269006a32f40598bb101d200cc7018e1b1f6607a46598c77060205a4334864f000a08c40e18035001a30045d880e90066010455d8631034a06ac0bf8365029d02662e88ca0811332f45fc807d801a06ea029c73d03d2014c01a405982e632c2006c00d1979006600c8c3280a705a463b403f87623f74830400d9a9630cc00c83cd07be0fb41f78cbb196603e40228303176200cc01f8b13001a0164029400d9776209c5dd8bf9001901661d88b0320c100fe55d8460803302ac589400d96c6328401a81bb197a003463b81c9018a37fc65d803116c63dcc0b88c3301ee02c46b38c5300ea01b4659830300b2383c01f8bbb0a3a0062006c0c51bfe32ec619803500fa00c40b880b11ace314c65980fb00b218f45dd8089034a06ac3dd84871a7100261d88701194230040208033186603dc08b81bb195e32f41348bf9006a32dc0588171017e03741e68c5d18ee02640e1886304ce37d4006868706f6002477d8b12813301fc6898098817f095c62e8c76816b0c0c1838cb3057232c2046c51d0f75016602283030381010e02180b514e1010e1d58ab7008629745388ab5084e045c554808d1562115c22a860b024a11141a18361079a2abc18082e70d5e0162046ca710086023452e40b58086297408a8a4517f22ad2046c115148901660218a5d00820e9408a8117148a2aa41348a95016201640b4816d151e3174540404394e229440218aab08aa08fc5598307076e0b4455a86a30d3e1ab43298fe1017e352c62983cd05ca2aba021ca51006606cc54a808d156202d41d28e191f72352c5388a9f15660f34226817106120ecc36c86d70cca19a46dc813b155e010c5408127151d0236519816f15660c4c6d4808d005611ba0b7c1b3152a0e9453883ab14a2359c07e8a9f045e2abc7ee83b102de2c44540422f82e202c40228303045e36e449083cd0c9e100407280bf1fc108be22b8455060608ba1d5c03314a104b615c83551e1a3c14241812d15a6133a0b7c16f0276) (ReplayFast.packedGroup 6 0x4944238433223a238c24881f70206069c437403b808a049400d80c1008623740ef88e3007624f446c40c18236077a022c0c1024a006c4da8045122a00544e8832313aa13e42cf81eb1292085485987451ecd08562298455139a12244e741eb8b56029c1498e0c837b13b40de412583d6263c0928399031e24fa0f5c1250086006c4c08619127a235c49f897d1bbe18cc3e18d19131636044c384fb2115049600a801b130216ac02188d713160d144c7893d1416197c4be821511550076272894d003a048a081c4910419006e219801b13822614191801513a2040c87e89d48207006c060801513a201ec4d3898508662704022c619223a040a00dc4330086006c46f843511b610041e688d715ce36b437188e30d66010c09e887511ae139421988df06461244473812506fa169c19d82c708e9006e3198435008a0f340f586190776370c6c08747003626b487d89b08037370c6d086eb1b021d1c2008dad089e0df44f389d90912006a0f5c435008a04f421981eb0296221411fc97f1286034c48741eb8802346421a804503d6261c6e186e1122e1b2c73d41eba23a242c73d86c91af60b3a022c433134a260c20083970c66271c0228d19148e270a022c433054618644e54041808a01041ea4019803207aa117c12312b1062609e88748183010c47040bd818202f20a3c147123505d629c8d36824b238447588dd15da236a051c5a9017d02667088174808710d402186190b4e04f4117809903120794051893d0866420409288888147028c117818903ca04f421988891306269437d899483130264117813d0312223414389a8831302642ee80a3008618642d3813d08a606246ef81d10316137c09b8f330ece0a4c7ac870683a32204442803b1105062620c8099008618642d3813d127a42041498f33047d0266117813d0312026411f888c8313010c2198619031200d409e8947141600543914189827a10cc4a38a0b002a084a04cc22f0146010c09e824b049a122c04c89a913b2261c4a587b909b20df450586e3116e33c437484fd0a4902660218619014608bc125824d1baa0a4c24584530b06137c123897f127e282c45588691216062410f81d112fa24f44c084010131091e1178419048e44740a5424d931226ac16289d68497176c021824b12fe24fc2c28399141622ac34b890a8497176c20c822f0086139419182471416052c16288b70b0a0e6448b8189002a276427e8636848f252c1628942845f010c08dc6191a31028e0218619134e028c081cd191399028e21989c1130a04f4162888a808710cc08180a30236010c4c289cd026e3d1412d404383be028c0818043045d046e11781df1306046c3a28d9b1225046e05189c3027a456437c8eb9023508be1178015138d08be08180a3002a27644c581371e8a3b2a081c0a3027a22342198889086a091a051c0a32106028c0ef84911da613e4219898306fa12244e283f31b81028e21a81df0206269c0518914820710641188491045e26b4081891a845f077c0fb897f0146242a0efc433139610d44d881df092208bc4f34247827a08fe440911d1109079621989c2834f13fc2cd8d7904e5010e21984f90bb204f41e1823f1386261c191837d03ca1acc374833f2172069c0d680430ded08fe2c181371dee13e468b833708cd08be4ea898f13961ee4371839109ee12244f1420d8912277a101cd4f0d52002a08dc435134903d607a8bcb1676046c61441f384260db20f3c13d110d077e15b89dc8397084c39180348277038c0728073005600a40ad813a82db0a6c47f40178a3236dc00b412f95fa312a094cc9f0c16326a093c1450555048e0a288a8822b01ec46f410183962c8206ec72319d608d406e40f581ea04542b8405f83e626b2019c05f04de0bf4118803281e7303c531811504d22dc202ec05d184903061538556817b129445f40ad815a06b468040a986f20136048816c807f00fc77840378a5a14cc2674005800a17443c04005844a3d842f2810d000a21cc21b4005844a04347b080050b760c12002c22501e602a437f81051a7a1dbc08681012002122c24b849909220a4c7b0858d046217942bb81d718da0e543c781291de6349c67a8123026a04bc0268ec1017a00dc04781df0092011c06080050c920704096803d062a1b8c09386f901b637144db41df936a270420e81df0dc6248c4fe90a51181077e191865b01b62452094c10d1ec210da080c0f301521bfc3378d3c8153089469b80a9092e097a054c1010a16089469b81291a7a16346fe80d91b0603cc248878f0b4e122c70c82691ec2147411885e500e219141d8839f077a110c63683430151049e48e8919114e21e44898aa508aa140c0c488a4815302a409380ef0cce077c023804915ee03046248e250da5077e1c086c10c9a37c406a8a87178504a614086d48203089469381011a7a12440944111839e3a3a080c2251a4e34dc7b080f30b1a17941348e1903ce04040ef83e5084e111c5bd836b022219141958f030ad23a3a088c5e50b1a08941f28b230222111c2de836a83bf08940ef8d368203079c1128d371c3216342f2810107ba04c410482b283cf089469b848103bf386413483a08383180c4de41bf8bca2b8405c872d013906ee1a780868367187440640f381e606ae136878081e7126400a82250b1a17940798873093e)))) (q (q (ReplayFast.packedGroup 6 0x154202ac2550dfa1b2448d88bb04760e742d280db07aa0b8402a881313bd015648d812503c226b42888489090a38bc4ec80550ed6165c10f88e684ab08ec12a812482c722ec7b6816313be004478d4273824a08ec82788e70afe262c75b8dec80b33db47f782f100b1058e48d82a108ee054c0b18272852309bc4f340cf8dbe033a02cc10500b109be48d823b024a0e6c6b2898a8477271c21889ad03c3049411d826f024a15f40f089e70be2246c2cf8ed91d4d07860f089bb04de253c092857d05222244258891a85232744092857d0876262c6f687370d661384148899d16320e247f48dd9076e2ef2148cfd90526376c2d783b1024a262c51d88e701f2013c3d2426f824a043411dc9c71cca262a0f0c9d1024a15f44c58ded0e6a1b2c6cc891a83bb098c1ff880c816310fc05841ad8b5e185c28c8fd902273844089409383c2172c049411f823e14a2049c5af0c2e14640ee8eaf1e22359c049411398622d8408c8cac816f10c40894017802e02dc0ee40a38b52028c1d786c682e31eb45ad823b0ab103c65eb81c9165d026604c85a72102109c751409981e2169c1ec86130a2e0262078cea30bc20cd482c810281d71e644e040a1807606240d3832503bd024e78d8fd90b5e4172007c0eb1c363db4037806d017202dc0508e1118e6003c335815b017a0b4c0498b15191206b443c400f98e609c413782311a7a130c16882d3052202f458a8c371912301407881ad001d03ae3358bf705a603ac0b6c3c102da229a075cc05186e32240758afd0b9a328c0b881b105210b4e5ff8cad022e30c2168c07f018a3db41a08d4a826f046c0fb813703fd0b3e6b38fb90f76226a0abc4bb0966055a12dc28b112103f62e180fd011102c684980b1073e096a165c5a7055641aa162c88f11ca0a340e642c188621b3c2be89a6841f083c83c421b8436040a15ec60b09760af42ba8284857b182c2d382510b163db40598109005e030416a8fb10796021400842b7821a040a05dc1f711022224738888c80ef169c1c485e11f7602ec2a0838b21be361c03b830d0a6210940818443173e037c59142b58046237a156c5b3165509ee5668dec82cb059413d42a38122355214ec1350f65005e00b81dc852b1d3402142878b8617f213cc4bd047e1c8c79c8f8c84e7004463c426d846635ac63141d582a6140c0ea417d8a1605f2135c7f903e5099e11f836881030674040425f87f20bd4221420580f6040a06ec2050a4d000e00180dc8383000c0e0425d80064542033c00300cd096e00185bc8047000c01142598006131a12bc003158509460018644849f000c17b424d80060af2125c00305a5091e00186f0847f000c6754215800628c2106c0031bd107fe00189da83ef000c44941f3800626320f5c0031239079e001893683cb000c49841df800622f20e8c003118d073600189e0837b000c51741a7800625420c4c003133d059e0018a208297000c4bd413d800627a2092c00313c9046e00188e88207000c21b40ef80062272060c00309e5012600189ae808f109c3af404580061882021c00313a500ee00189c8807344547118d988067427c39b86e90d7613541bc8f5d0e7e154c01c401f80062a844f4401d8006059a00dc0031379005607e877c800704f400d8003002a224200dc0430036000c0c4401b8036186400e401b803a006c6ed858d000601ec568801f027a10cc0e88888803f000c2198789134d006e001801b03cd00760ef8003027a10cc021888b111221d4319888103ee2242001c003086610d44d2814b047d000e001801d09d2187c4f984330086237a00ec0030866271c001801d2106006c09e8433003e1c8c4d98983128e0df40c580450076265401989cb16161d145294045886624f44e583e7086624f452989ca803f000c00e9083003610cc00f89711366251c49e89cb09f242e438a8ced14a5007e001801d210610cc01d801f130500ee21984fb1329007e1c484330a56136409e804504260f141908947031600ec00f811b03c901162198995086601140c58946808b0c84219852b09b200cc00fc433128e272c2ee801f0692153480140338642136421981450c32010c2ee841711be079427689f2803b000c00a8033003900ee272837715322cf2019c13d141610cc30c81ca803b0ec400a8003003604f421980431366260c52089c1138e272c48988df0b560df427c859f037a345c0f287450b020b2c00f86f90d6611a419e4003824a011401d80c107620c8c00181cd0c6616ac4f3891f06fa2cb44ee81bd01a6254a001c1030076011409283230732006c30c89f309da108488e86e3122e26dc374861913e612cc6fe85a70c26186c49e83890006034c00e4003927a1864272813d209e1a3c00182131c2207cc18e80ef008e0ab4024826d04d600cc12e81ff06fa230c2924103807616341d884330bbe16a408182250d8e069c30c8511209e392c1608109020a2f3c12883e50909069e01d848b024a069c02241cd803626fa081c125008a00ec081848b034f030424489e708f22772081c61913e63754276911d122e0aac06981448183006c06081a7073236fc6c08747108e040c3198b688207122c2d48102834f0e646df8d810e8e11e46cd8916820726ec14985f9039a25e2060c3991b7e36043a384ed03ee27cc6e0861f041900ee02180450076) (q (ReplayFast.packedGroup 6 0xe1400840038a3a0302000c003021a005c45588b303be00cc0008f111d5e004478a88b506fa3ad486a81050dda0ffc06f845101e6182c1348af6800304340008003855200ca000c017020600040018011006a172c03d80330c16015c30583630592094c02e829480af169c2c580b30bca039406f85510fa621cc03c8fb10f762d9c235822b06ba0cba000c011002e040c0008f4700f6015c21f88b303be22ac45888a31bc9015e02b8010800700443918b1b15f608fc453887106fa43546f18e6507fe22bc03d90c900b615fc146821f1eae1cdc3978769000622b43598a97072a1cac45c404d96d60392019c10d0066395400b8011009a145c28c8057915a077c4508f57116501360868033002201342d386170c263db4730822d021200bc10e8e550b4e0adc0458057058e0b5402c8bf700be3f64702405f83f2110c065805f030201943978da1007a43344e0405f80be019446f811b11ba0ca446b40658396016c01d81eb03e607fc10a887680bf1cdc39786e91b42037401e84f713890166730857500fa06da026c109021a00cc2d386171cc208b42ba8f6d0022013415b808b00ae1a8412f8b05174e01bc070404d821a00cc2d386131cc208b472a801101fa352c06f8fd900e62c0458c82b701c23ec40fc815d040208e438b88df02363ad446b403380663b0411687f51b463db40088109021a0af4389825100c6407c0664033802e004443881df09b200cc14688a1021a01ec4599073115d00ce008801710e2136445382131eda169c0268617006605e411280a702ee031c13c80b4809b002428b8607022500ce45081df11562a1408688b2802f00cc0e18f1100b23c545fb8eaf020a037c2d38011035e017c32f81c3002e01640198213009a181c7b681051e22018c6af8db280bf3ef458c4059838600cc109810d0b4e016410d86c680b3070c019821317ee005c3058eaf020a037c0d286790f5a09c415b80ed02e215641d8828f0d360352026c1051eda0424017810d0b4e02fc02c84428067004403281fb002e070c2d380330c120134034807115f621e411f80111636017c44481590b9e030444283170072221a02fc23f002213548398d5700be360403d873900b621d2038c0170066182c000406984fe00ca026c03304fe01a401981c300ca384400880170c12182c0fd85a70002220c43c88870122013406d813b166501a6008801700ca07ec01985e510e601a40e18e110c160004441809106f20e245b840698086265c4d3810d09aa03aa019c10d0b4e01c430b8fbd002201940fd8017038601a457d823f1112220c019857f07464322034c07100d2024c6a5407180d2019400b85e5050e01c40518d6700e60382051c01103f6070c11f88891a961e047ec88751eae220a038c10f08760392034c1c300d23db4719406980e201940348071020201c403280f1002e00440fe839301d206c42e680f480d301a408b8119038e2ca2038c1c30b4e01c40e1801100ca07ec7088e1b06c210fc0378f6d01c23fbc0ad888710f20fec44740719f7a3842032c01700ca182c05181c300e20d8c1648001190a0a542e5805c80e3070c335801700ca182c2d385e5056e172c2c580710efa02cc52b8169187e08ac16e87bb065d01c62df889680cb01c40328d4b1ace04340818109018a070c7b68059005e3ec416a8f8280e3070c2d385e5021204147088e1b0a2e3ef41b0835f00e201bc0548f6d01c200bc11b806105aa09341418147879215da054c1c31c22169c1288fbc8147004403d82b6809b223c0ea8878802f070c05180171a3a058a00bc0990146347414980110ae6005c0548147121a2c7c02640a99c9602a44cd414782a6204c27e86fd0e061c143138dd10c560a8c0c491151321005e04c85a70146184426184b31c96347414981c30022265c4e789150122054c0e98afb002e05841c4865f1695033604580568147169c0b9858d00221b1c21683950bca03340a3844300f6070c05181bb038a107401d89b3122600e44d241c58dc636046e587390392204c0e289b8839307ac88a890e838b1b8436586e31b96204c6cc89aa837724544da89c1139e44bc7c641478bca169c04c81730d8e10b413f88730386086c0a3801082e7026413f81c30b4e17940088173006a04340dd81c510e6040a0e2c2931a96071408d88cb11be237446b8f8d01b62ab46f241c589fa072c0e4805b038207cc01d8f8d166a29ac26b86e3038a20820e4c7350e5e19fc6d08f8d025a244c59a821f039236f20e5c9b3003600f46a6805a8377169c0088e111c3610fc47d8085221e09420b9c09904d23abc6b386791e22169c008810d1e2a199c58c843f010a443c08141639a9638441d04147839607d4548826680fb16cc03e40e19caa0382092c067056902c621781ba80ab0a9c13240239a3609dc2509030804316ac010401183c226b402a894f0022008c87585cd0011004609288e70afe01544a7826f13ce02c43978da10e6e372c35d823b13a2246c011858b0022368c4c588bb046a3a0c6df89bb133a0e543a7909305c20ce44ef40b1804617b40924055847609c401181251236051c1118e76804708ec0f0812500aa09c414489ad04b6008c0f689d91ce2262a02ac291129e07842d389ad13a2246c13988bb02c6095435b86fd00aa26ec4c58e83133a02c421f89df02e6) (ReplayFast.packedGroup 6 0xe421f803d001a092c00a400d801a15440814015807a10fc6ed85e1194a170c00a400d811a03ac0068332807b3f64149843f1bb616bc2e681b105da03e403381288073002c01c843b03120c840ea814509ae00ec6e386e30d660cec1638fb1020500e60ea80211bf63f8c2e68ca4802b00541fb81028043002c0108003087600e47f1803d028a17740c4804303d613ec1118431009202640338cb4813307ac1d3843b0b5e163407c874f05e20ae41708bbd039a333c1a383b9076a3a4c35c403d80723f8c010843b0216000c04f8189149e077a01cc021000600e413182ab020e426421883a7087616bc2f0800b033601240e681b104060bb40ff80f90b1213bc033811b036a23ca010c039001600f46ed843f034e02640108043007607f40e640998076002c0ef829309ae063427e856502ca1ffc371403d8072002c26b80a103aa0a4c00584d7038605140c4803b03d60c8427d8dc701a6088c37181650d661ba40c8903b0ce6149201cc00b09ae3f640ea8fe3034e062402180390642077c7aa803b1b8e0dbc371403985362afc090400b83e600f449f800b110200e44bf857d0962242a01cc00b007a24fc44081550255002e005890b007a24fc46b80990afe135414b8e3a801700f40798987013201ec4bf81391306242c0058039131104e65488098807302644c2911500721cdc4c086e9213215744be400b813204e44c7803d127e168c3cb8983000644546b5800a81e704e44c785e1127e242c24489891bd6060445540998272263c01e893f03ea260c0aa8025110100f609c803d131e000405187f4807b00f409c898f130600040fa403d9156179409c803d131e22040008197018a05e405f80a312160a4c07081f9014e02644c48e9f12f901de1a7807681c3017407080f3213900f62a48139131e25f4000803d1cae28da01ec139131e00043978da1018a10fc01e4139827207cc485839b021a1b7c4c14035806a179406383c7032e05e40ac809d01ba05ca09cc90b127e07cc09c8a2911ad04e6485893f053207cc09c897f0afa426c05489871c82029c4c4413980f60a640f980a9130e15ec26d8eda825710c44c140e98326017401a81b902863944053815f055e0332023c061028e0a92003c5cb01d1000e0fa80010bc60dcc0df8517087a0cb488483f1008e16b478d8e4b05de10a4085800704d21224095845d036e000c341404783ba06fc023855b20aa158c095c5e30f25011e0df813903ca15ac82a81e70b9607d40df8001087a0dcc28b83f103ca15ac8358269020e042c1a0812b036e093c149821d1dda19ac0e18067008e08bc160804283cf06fc09c81e50ad60dcc21e851707e241ac1348293043a07d4000843103ce019c642851f0496252459886ce83cf07d4042800106e60df4135875e83cb178c2d385768273169c0fa8001037e10f41b9851707e20774196810b2212178c8359055000e0ba42e68683049211b409c41dd837e0dcc21e832d22120e9c1d68fde837f197c0fa418580b20b62096cbf701d903fe4f18d9b123103be07781e721c6245a077c8b311be271409682608133028c01a860503ea260c062843f130205dc05481f3063e0e748138135084206fc371402381de008c2d281dd0af219b2011c5a720aa07ac04c8293004609c4145802510f103be6ed809904e20aac68e82930b4e41542f0898101fe03bc0f240ff84e2026414980ff0516009444340ef8446034c0b280ef030e061204ac09500ae039a0eec39d01320a4c1118f910cfa1b244ae81dd1cf507f627b84d706fa355c7a786e2824b0a2409241fb806a42a20fac427018907b67dd80e2805300a40af41e3954e3f241b341e18616044a0ebcae101d107560c4837703e506fe37c8dc5130d047e08f8de6829f06fc05b4133888a03b60ea8b06816f065c04880ec813b01742f2809d02c60402052ce111c0601fc05281011a2602dc002827f029e0efc0998236816f01fc05b41cb8892072c0eac6ab1581072e2248b068033006404685cd03960e820e9c0670011072e05c8218839305fc1e540198b9a0e842e680b50031071e16f8236838b162c08141bf800201120ddc1a100c105fe0e78102803301f400c413982fe04e20d9c37105920d9a0d8c3a721223d2a0bac07b0146073c0ba418580ba00d407941818a320612087c5e3021e031c0c08210835f272c4a38a291225000628e800082fb1474167401182fa00420c0c2ad002105e6107801082ef0e3c008403f807e004201bc037002105ce422801082d306cc0084005800a00420b1c1bf0021027604e801082bb075c0084025804a004204ac0950021056e28e87e682b329cc008413b9b56004208cc1e30021044e8888010821f296400841019656004207ec495002103d6297801081e71f6c00840f18dfe0042076d079002103ae28e87a681d3283400840e784120042070ca7b0021037e28e82ea81bb1a1400840af815e004206ac21700210336684801081971cb400840c78d9a0042062cef1002103064118010817f1b5400840b581ce0042054c4910021011628e8044814f122c00840a38c3a0042049c53f0021024629e8010811714ec008407d8a6a004203cc533002101c6296801080d3143c00840658a1a004202fc50b00210176275801080b3139c0084057892e004201ac207002100ce1c38010802f))) (q (q (ReplayFast.packedGroup 6 0xadc20a84131cea111408281090266003c00382c902c6004c1ab8ae10152055c0e3400f81ce04b2003c0010212041405f80a9000e044c17082d31eda003c0178ecf01fa0bbc0a68151058a06a423e8894809f04dc56789eb228d00f6000803d014616d42e085e504fe05fc2bb40458212018406c403d800200d4032803d018a040c20a8095056500f622283bd020500d600185cb0206110c01a80010bca0414140803d0e7a380c3f581d7015201bc05385b91e26029201ec2810002031473a8413082a00143d6803d06c60acc03481f101ba3f5457f896116b500f600080e7056500d673a84430b9604ba006ce030265000e0018001018a1794051800d1a96004619a8102801b00340018001018a05dc0cb81790bca028c070807700ba015c00881ab01521fd405f80a702c20a4c2d38105006a110c122813501de00f40e28576807b176c00080bf05260c7c05480a3072a403c2108a7d0dc61b8413186f91b9619fc01e804f03d6410c022404f9b8a15fc48b8ed113ad01160e8881302cd00f600080a9161e046a01ac43f057e021c1618410801b000c00080c5015e110c01f81028007065c0008179000602bc223800d016e11fc70184a71c3203b2006c1051b52172c0cb800102f2027401a82b301d9000e00090ed016e00d2000c00d001600f4000804f00f6000c022805b024a23842bf8e950e5e36846868275052e245202dc045007a00044a4404580160034027807b007a00040228123119e027c02d4045801a002c001804f00f600f40008125158e1cbc6d085648007000c4e0803d001a000c02781150afe01ec00089471506002c4898ded0e5e343426a8297010a065201ec03d0006272c04189b1008a01ec0068953024a23ac2bf84d50bd61cbc6d08d0d157a254a01ec04500060034050803d11320032050c00d0106000c005807b0e362692022c0830006002c006804500f6269438d89b0808b02ac05e89dd08a6020c4d8800b0006272c191800d11d6159c2f285d7123e087c05680db137e10340228a6d0ae60cd406980a081b7175c1ce85a51c3a370a05ec00d000602f2055c00d000602ac05ec00b017a15fc38d88de817b0034001800b0cf61c6c48940ab8156002a056c5990b5216ac4f189bf08aa0e7470e8f6881570034475857f0912278c27b800d09aa09ec4ea40838762013e0818003821a02f405584310016003400189d5134226c488a87370e6a1ba4361804f0466278a027c9b113aa42644df8e0709122772001c0bd0862013c4c8832d087a145c4a189a70bc6002c00690f50526000c84c89ab020e09b44d48317043a020c4428681095e0b340cc4003817a10c402789910a2e10f487a82931286269c005800d09aa000c59888db0f420216254827a800710c405e804f134e26444d18085087a34742e6800304620b2c4878d4b0386036c6078c1317e62c24413840315d21eb40568362809f02f4005843101be019c079800d12820a2c4418fe309aa3c9c001804f15ae41bc075404f817a265c7f1800d09aa10c47938003009e264c04280eb08022b52027c5cd0b4e002c21d804f13320a7412440f3801a135479387390c521cdc37486b30df21cd40018517087a056c2d380f3075203e2079c00d0afa13546a78521094613dc27e812301e60e5c07d8d05122903ce4db84891371037e005800d0be61cdc374800309aa037c09184fd0a41037e005800d09aa000c2f987370dd2037c251852081bf02f42d3800b001a17cc06f829320d603ac21d81ac81bf002c00685f30e5e343439b86e90006135406f827681d71cd4006857d13260e5c07d890c81bf12a429040bd815610c400585e3017a0c8427d800d09aa175c4d389b10002250c13d855d0a8e15ec59887150e0e03dc4d4818b115e060444240ab80160034055836f03b502f6121800c815713e4218800b0156269c4c880bd13460f9c6b740bd8bf201140868439055e05f409740ab8bf2002c006857d1c561cbc67680ab021a02f484c8fa5147203fa05ec90d1ece2502055c00b001a38ac3978ced09f243ec05585fa801b010c006813d017a1d1412c911a817b003409e86e90179034e06f8b22801b17e400640bd9e6e002a006c001001902ae2cf891081431354050807b0156340c7ab88ea815722644d040a1814226444d08e450b3e2432050c4d51a061e644d8409f89fa1cdc37484d51e69026605e8802811b254c12e89dd0ec21cbc6d08d0d157901ae0518031008301044f886df04150106054855e8063028c4e5803b0082251c01880a71389010605189cb13de1d04313804111be00ec2f28225029e22242718f2702ea2692020c03b0afe37b4005403d835e237a018c29f1b1e1d040548627218900566e081cc801b04f402181a7002a10c400a800d010a00c40468fe301c610f40e08021182500c600a8003001a00c401c8085004232fa01cc29703d500c600a8003001a07ac018860b0036036c6a58c0e8063021467080218036100402440158076003400d81eb00160054091839d0646135c2d2804306fa370c56486e30dc2368439986b30cfe1b2c375803101560cec020844f060e100c11185a5052e19b40b7806b12ba05ac11e811e802b002c6e186e71b9e091a006c0151fc6075400680210016135c050906f0b9a10ec6524015801a0aac7ec400d804200e401e82050042) (ReplayFast.packedGroup 6 0x46007803b007e0044000840d015201240ff8dad00150046007803f002e2b7c0084017801e00fc01d803515be3054624811710b2331c024804710e5003e0008017006a004c08d84310092003c00e801b00420e5c05381cd03d613fc404401d8b560e9c0868439009a00e4664400f800210c4024800b002e046c01a80130312029c28283750642073422a859b001e16ac1d3810d009a07ac0d38e990b2a1d140ef9021021e07da00bc017034a08c4086801c802f07dc000805d0462178c01a810d00ce069c110840f03be04040c980c70e220cc40588026802b01141e540038002005402a80350152172c0158051058e005c0278033229a00b40018058802f000401a80a9005600a4894800a802b00042e680a70152005c018803d008207fc0e68015034e13fc2cd87450e82372c1c18151005e39bc0248581212a07aa017c0011b96029c0e680a903fe08542e5809100e201e42b7821d044e08a40f5881303be067c0178bcd0092013c15d800b006e13740c388208083000405380a90b96016c0208e570e5e33b4029883880b7013c163800b00a2444c4f5404193ae18344d4403d802e17343c04017800216cc05380a90b9600c4000803d0006010410a81ff0236073400a81a70b06166c3a287410e8e08846e58659201604fc0ec83830092006c17081511646035c02d81df002e033404782930239016e1a581ea80830004001806a807b00f446985670bd21cbc6768dc113ae23948a6888e80630004018403d83fe07dc08d8ef700290066000840d007a105400c403d8082009a01cc20d007200f2006c00d01310166006808c80ab00344e5401f801a007a029c00d1f49013e0068110809b00341934047801a11fa022c00d039d010e00682b080830034220403f801a111201ec00d029500d6006813c80670034475402d801a2252015c00d13b900a600689b0804f00a401380010026226c015802d01da04347028e0301e202a465e806f02f217443218066805b00ac21882b7004900ae00680270052040c2c583f7000e0abc009889b000202d4076807f0b72014a014c0270026226c00080b50191009e0148fb900520c647f98027081a16ac07687ad001a040c15b83a7064e019a014c027000200ac098802880573eec00080b50efa16342c58103056e074a014c0a714d1009e00680271f7607b4000802903960adc157402981720352013c00d03da10c400382af0fd603b2012c00d055d008e0068040802f01a40fd40138002005c0069097004604340094023801a27542cf89148027003400988e11292088412b80430afe2fec4ea4013801a004c08689490b1a27540218001053e10c44d3857d0046127c074821d0306222a011c00d0862269c4da839713aa010c2be810d1292000448a82231d36009a009c915116a0004014800d116a275400989b500aa1d0c33f80231d0e04344a44013801a22d44ea80230bc600041d38025021a252448a818d0b5608440158725132e019421c801305da06ca015c915116a0004014c153004f029c4e74025801a275445a82a70086238401280d1129100960868023801a010c4e089d5019e22d200cc0c101a9005e00b8007003227044a489b50cea245200bc017134e00640218023004e000c14a8024804f095c012c0c31381008e01189c10732063c4a440238b56000c3638395138215f444590750839006600689d4802f24541cf85ab1382005c00186c71116002c0548019224a010a00cc00d037a23e48a68a2a802f25244e0800d00161ca44ea400d802e000401f800c802f00040fa8102802710a40bd400f8086050400d400d817e003c009800d000203142d380a300be07d4221801702ba01b404a4017800207d405187f5004a070c06284430016048c01180190152017c00b89a5004e17cc39a86c31366381c4e14027800207d401d4019957200ea00bc4150129004e00080a303ea003c3fa80250039003e00081f5000e0aaa006c001018a028c0fa84430016003c0068126801f00040fa8006801b008c4e040078206001600080050886031400682b3000e029c009800f0212407c00080c50566032c00587ad002e00b478e40178002032c02c827f052603140018ef3029a013c57f40138b160134044802b173e01d40c280ca801f000402b8001001a000c00284430e7a001c05482d9004e00b404d806f029206a405d40078b1600040028443000e003c1e5400d8002001422180c5014e352c076800d01023814708806f02763db40af400f818a073a002c0070006004c00281cf1f5d00160028003000e003c00984450002005c0148109003100a626680a903c100667b68285020a15ac03186a10225005e00180070026073a002c003000e003c00984450002001487582b300ca162c05380a900ae3d0408c81e3012e07a40dd83ca800b000c003800f002611142e6800100ca162c00380050152029c8a981e30391004e000858b018a028c05f80a90fea05a400280a71eca39cc0d08044801f162c00380030bca000400b8033001e03142d380a3017e02a43fa816906a60d3c05982f9014e3d9473980f50342068c13e8046801f0004049800f088a0ec4009802906c600645ad817119aa1562014c00100ca162c2f282b3112e038c072819d03e216a403980288027352c099400f800201f40b140078006000401a803d017e)) (q (ReplayFast.packedGroup 3 0x22c00185cb086209440254005800a002c01340058002001c002832d0bc60034063843104a2002400f844b00350036003804302da3324005c4270009001e086800582060014000858b016a1034536839f015200543e9830b08c21d52002c005007e0032002c00b000e0012005c0010206162c05a8019018e015c00a80a91f9100160048001000a008c55c4005800202d400883ff000a16ac054800b0b16005c1cf8a4b04821d52005c001001e029c0058035007607340f78048800b003c081800f007e001401a8259003700946644011801e00d401d80110016040c00b801b04b22b1200bc0010b1602d42d58a4307ed) (ReplayFast.packedGroup 0 0x14001810d0002009402980050026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23634 : (runProg 6 (evenMask 217) (s23634,get4 s23634 0) p23634).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h64 h77 h78 h91 h96 h102 h110 h112 h116 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u80 := (R u110 (R u78 (R u77 Z682 77) 78) 110)
  have u74 := (R u110 (R u78 (R u77 Z685 77) 78) 110)
  have u70 := (R u110 (R u78 (R u77 Z687 77) 78) 110)
  have u94 := (R u110 (R u78 (R u77 Z688 77) 78) 110)
  have u79 := (R u15 Z705 15)
  have u46 := (R u110 Z2348 110)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s23634 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4492 u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1203 u32 32),(R Z5697 u102 102),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2243,(R (R Z7256 u64 64) u94 94),Z2243,Z2243⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u65 Z213 65),(R (R (R Z5115 u32 32) u96 96) u102 102),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u77 Z1487 77),(R Z6361 u94 94),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u116 Z2646 116),(R Z7642 u64 64),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3577⟩,⟨⟨(R u68 Z592 68),(R Z5421 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u4 Z1825 4),(R (R Z6803 u47 47) u70 70),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2818 53),Z3789⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z5589 u32 32) u96 96) u102 102),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2055,(R Z7044 u74 74),Z2055,Z2055⟩,(R u57 Z2954 57),(R (R Z4262 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4566,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u57 Z1242 57),Z5809,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2320 u13 13) u46 46),(R Z7426 u80 80),(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z334,(R (R Z5195 u32 32) u96 96),Z334,Z334⟩,⟨(R u15 Z1570 15),(R Z6494 u94 94),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u53 Z2725 53),(R (R Z7696 u64 64) u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3620⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5445 u91 91) u102 102),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u53 Z1874 53),(R Z6892 u74 74),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R (R Z2880 u52 52) u64 64),Z3837⟩,⟨⟨(R u117 Z1067 117),(R (R Z5607 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2115 121),(R Z7107 u74 74),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3013 57),(R Z4334 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4626,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1305,(R (R Z6028 u64 64) u70 70),Z1305,Z1305⟩,⟨(R Z2448 u112 112),(R (R Z7473 u64 64) u80 80),(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3378⟩,⟨⟨(R u1 Z389 1),(R (R Z5251 u102 102) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1700 65),(R Z6592 u47 47),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2744 117),(R Z7784 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3691⟩,⟨⟨Z899,(R (R Z5510 u32 32) u96 96),Z899,Z899⟩,⟨(R Z1950 u46 46),(R (R Z6945 u64 64) u80 80),(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z2905,Z3882⟩,⟨⟨(R (R Z1128 u70 70) u94 94),(R (R (R Z5625 u32 32) u96 96) u112 112),(R (R Z1128 u70 70) u94 94),(R (R Z1128 u70 70) u94 94)⟩,⟨(R u110 Z2167 110),(R (R Z7164 u47 47) u74 74),(R u110 Z2167 110),(R u110 Z2167 110)⟩,(R u124 Z3090 124),Z4400⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4696,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1367,(R Z6196 u94 94),Z1367,Z1367⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7538 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3489⟩,⟨⟨(R Z543 u91 91),(R (R (R Z5345 u32 32) u96 96) u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1765,(R (R Z6708 u47 47) u64 64),Z1765,Z1765⟩,⟨(R u53 Z2761 53),(R Z7836 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3737⟩,⟨⟨(R Z968 u91 91),Z5538,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2021,(R (R Z6998 u47 47) u94 94),Z2021,Z2021⟩,(R u121 Z2933 121),Z4170⟩,⟨⟨Z1164,(R (R Z5645 u32 32) u96 96),Z1164,Z1164⟩,⟨Z2224,(R Z7228 u94 94),Z2224,Z2224⟩,(R u121 (R u117 Z3142 117) 121),(R (R Z4452 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4506 u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1215,Z5728,Z1215,Z1215⟩,⟨(R Z2267 u60 60),Z7267,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3246⟩,⟨⟨(R Z249 u14 14),(R (R Z5119 u32 32) u96 96),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1507,(R Z6398 u64 64),Z1507,Z1507⟩,⟨(R u124 (R u116 Z2694 116) 124),(R Z7657 u47 47),(R u124 (R u116 Z2694 116) 124),(R u124 (R u116 Z2694 116) 124)⟩,Z3583⟩,⟨⟨(R u78 (R u77 Z633 77) 78),(R Z5429 u91 91),(R u78 (R u77 Z633 77) 78),(R u78 (R u77 Z633 77) 78)⟩,⟨(R u4 Z1836 4),(R Z6823 u70 70),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2822 53),Z3803⟩,⟨⟨(R u53 Z1027 53),(R (R (R Z5593 u32 32) u96 96) u102 102),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z2077 u102 102) u112 112),(R (R Z7052 u64 64) u74 74),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,(R u124 (R u121 Z2974 121) 124),(R Z4268 u102 102)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4584,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1271 121),Z5837,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u110 (R u77 Z2328 77) 110),(R Z7435 u80 80),(R u110 (R u77 Z2328 77) 110),(R u110 (R u77 Z2328 77) 110)⟩,Z3337⟩,⟨⟨(R u4 Z341 4),(R (R Z5222 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1594,(R Z6533 u94 94),Z1594,Z1594⟩,⟨(R u53 Z2729 53),(R Z7724 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3637⟩,⟨⟨(R u65 Z843 65),(R Z5473 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1891 53),Z6904,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R (R Z2884 u52 52) u64 64),Z3861⟩,⟨⟨Z1087,(R (R Z5611 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u121 Z2123 121),(R Z7122 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u124 (R u121 Z3027 121) 124),(R (R Z4344 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4642,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1335 u74 74) u94 94),(R Z6100 u64 64),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨(R (R Z2452 u79 79) u112 112),(R (R Z7482 u64 64) u80 80),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,Z3412⟩,⟨⟨(R u65 Z428 65),Z5305,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1724,Z6610,Z1724,Z1724⟩,⟨(R u117 Z2749 117),(R (R Z7795 u47 47) u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3718⟩,⟨⟨Z913,(R (R (R Z5514 u32 32) u96 96) u112 112),Z913,Z913⟩,⟨(R Z2001 u47 47),(R Z6961 u94 94),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u57 Z2917 57),Z3886⟩,⟨⟨Z1135,(R (R Z5630 u32 32) u96 96),Z1135,Z1135⟩,⟨(R u110 Z2179 110),(R Z7190 u80 80),(R u110 Z2179 110),(R u110 Z2179 110)⟩,(R u124 Z3094 124),(R (R Z4428 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4730,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z6224 u47 47),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2585,Z7572,Z2585,Z2585⟩,Z3503⟩,⟨⟨(R u4 Z548 4),(R (R Z5350 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1792,(R (R Z6728 u47 47) u70 70),Z1792,Z1792⟩,(R u117 Z2781 117),Z3756⟩,⟨⟨(R u4 Z976 4),Z5549,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2025,(R Z7008 u64 64),Z2025,Z2025⟩,(R u121 Z2937 121),Z4198⟩,⟨⟨Z1172,(R (R Z5652 u32 32) u96 96),Z1172,Z1172⟩,⟨Z2230,(R Z7237 u64 64),Z2230,Z2230⟩,(R (R Z3179 u46 46) u64 64),(R (R Z4456 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4516,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1229 u96 96),Z5778,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u124 Z2278 124),(R Z7282 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3258⟩,⟨⟨(R u15 Z301 15),(R (R Z5123 u32 32) u96 96),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R (R Z1526 u14 14) u32 32),Z6418,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u124 (R u116 Z2703 116) 124),(R Z7675 u47 47),(R u124 (R u116 Z2703 116) 124),(R u124 (R u116 Z2703 116) 124)⟩,Z3591⟩,⟨⟨(R u77 Z645 77),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u116 (R u68 Z1854 68) 116),(R (R (R Z6845 u47 47) u70 70) u94 94),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,(R u117 Z2843 117),Z3809⟩,⟨⟨(R u53 Z1043 53),(R (R Z5598 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z2081 u112 112),(R (R Z7076 u74 74) u80 80),(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R u121 Z2979 121),(R Z4288 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4596 u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1288,Z5855,Z1288,Z1288⟩,⟨(R u110 (R u78 Z2381 78) 110),(R (R (R Z7450 u47 47) u80 80) u94 94),(R u110 (R u78 Z2381 78) 110),(R u110 (R u78 Z2381 78) 110)⟩,Z3352⟩,⟨⟨(R u4 Z351 4),(R (R Z5238 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z6545 u94 94),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u53 Z2736 53),(R (R Z7747 u64 64) u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3671⟩,⟨⟨(R u65 Z854 65),(R Z5479 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1914 117),Z6911,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2895,Z3874⟩,⟨⟨Z1101,(R (R Z5616 u32 32) u96 96),Z1101,Z1101⟩,⟨Z2136,(R (R (R Z7136 u64 64) u74 74) u94 94),Z2136,Z2136⟩,(R u121 Z3039 121),(R Z4364 u91 91)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4656 u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R Z6129 u74 74) u94 94),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z7503,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3418⟩,⟨⟨(R Z461 u14 14),(R Z5333 u112 112),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1736,Z6630,Z1736,Z1736⟩,⟨Z2753,(R Z7807 u64 64),Z2753,Z2753⟩,Z3724⟩,⟨⟨Z917,(R (R Z5519 u32 32) u96 96),Z917,Z917⟩,⟨Z2007,Z6973,Z2007,Z2007⟩,(R u57 Z2922 57),(R (R Z4138 u32 32) u96 96)⟩,⟨⟨Z1153,(R (R (R Z5634 u32 32) u96 96) u112 112),Z1153,Z1153⟩,⟨(R Z2210 u47 47),(R (R Z7199 u47 47) u80 80),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u124 (R u116 Z3098 116) 124),(R (R Z4436 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5060 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1447,(R (R Z6309 u80 80) u94 94),Z1447,Z1447⟩,⟨(R u116 Z2601 116),(R Z7585 u47 47),(R u116 Z2601 116),(R u116 Z2601 116)⟩,Z3543⟩,⟨⟨(R u4 Z557 4),(R Z5359 u102 102),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1805,(R (R (R Z6747 u64 64) u70 70) u74 74),Z1805,Z1805⟩,(R u117 Z2788 117),Z3763⟩,⟨⟨(R u4 Z987 4),(R Z5568 u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2029,(R Z7024 u47 47),Z2029,Z2029⟩,(R u121 Z2942 121),Z4212⟩,⟨⟨Z1178,(R Z5675 u102 102),Z1178,Z1178⟩,⟨Z2235,Z7243,Z2235,Z2235⟩,(R Z3183 u46 46),(R (R Z4468 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4548,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1233 u96 96),Z5795,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2295,(R (R Z7408 u47 47) u80 80),Z2295,Z2295⟩,(R u124 Z3291 124)⟩,⟨⟨(R Z328 u79 79),(R Z5136 u102 102),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1566,Z6471,Z1566,Z1566⟩,⟨(R u124 (R u116 Z2710 116) 124),(R (R Z7686 u47 47) u64 64),(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩,Z3596⟩,⟨⟨(R u15 Z713 15),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u68 Z1862 68),(R (R Z6873 u64 64) u70 70),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2847 117),Z3829⟩,⟨⟨(R u117 Z1059 117),(R (R Z5602 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u57 Z2089 57),(R Z7089 u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2999,(R (R (R Z4318 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4614,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1299,(R Z5982 u70 70),Z1299,Z1299⟩,⟨Z2438,(R (R Z7460 u64 64) u80 80),Z2438,Z2438⟩,Z3359⟩,⟨⟨(R u68 Z367 68),(R (R Z5242 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u65 Z1689 65),(R (R Z6566 u64 64) u94 94),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2740 117),(R (R Z7760 u47 47) u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3683⟩,⟨⟨Z885,(R (R Z5493 u91 91) u112 112),Z885,Z885⟩,⟨Z1937,(R Z6934 u80 80),Z1937,Z1937⟩,Z2901,Z3878⟩,⟨⟨(R Z1124 u94 94),(R (R Z5620 u32 32) u96 96),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2156,(R (R Z7151 u64 64) u74 74),Z2156,Z2156⟩,(R u124 (R u116 Z3086 116) 124),(R Z4374 u102 102)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4678,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1358,(R (R Z6166 u64 64) u74 74),Z1358,Z1358⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7516,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3465⟩,⟨⟨(R u15 Z505 15),(R (R Z5341 u32 32) u96 96),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R Z1761 u102 102),(R Z6670 u64 64),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2757 53),(R Z7824 u47 47),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3730⟩,⟨⟨Z956,(R (R Z5525 u102 102) u112 112),Z956,Z956⟩,⟨Z2012,Z6983,Z2012,Z2012⟩,(R u57 Z2929 57),Z4154⟩,⟨⟨Z1160,(R (R Z5639 u32 32) u96 96),Z1160,Z1160⟩,⟨Z2217,Z7220,Z2217,Z2217⟩,(R u57 (R u53 Z3116 53) 57),(R (R (R Z4444 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1472 u13 13),(R (R Z6346 u64 64) u80 80),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R Z2634 u52 52),(R Z7602 u47 47),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3550⟩,⟨⟨(R u4 Z564 4),(R Z5402 u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1815,(R (R Z6781 u70 70) u80 80),Z1815,Z1815⟩,(R u53 Z2808 53),Z3780⟩,⟨⟨(R u116 (R u68 Z1006 68) 116),Z5583,(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨Z2038,(R (R Z7035 u47 47) u64 64),Z2038,Z2038⟩,Z2946,Z4232⟩,⟨⟨Z1182,(R Z5686 u102 102),Z1182,Z1182⟩,⟨Z2239,(R Z7250 u94 94),Z2239,Z2239⟩,Z3211,(R Z4478 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4494 u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1207 u32 32),(R Z5701 u102 102),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2249,Z7259,Z2249,Z2249⟩,(R Z3237 u47 47)⟩,⟨⟨(R u65 Z214 65),(R (R Z5116 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u77 Z1490 77),(R Z6362 u94 94),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R u116 Z2649 116),(R Z7643 u94 94),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3579⟩,⟨⟨(R (R Z595 u74 74) u80 80),(R Z5423 u91 91),(R (R Z595 u74 74) u80 80),(R (R Z595 u74 74) u80 80)⟩,⟨(R u4 Z1827 4),(R (R Z6805 u64 64) u70 70),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2819 53),Z3791⟩,⟨⟨(R u116 (R u68 Z1015 68) 116),(R (R (R Z5590 u32 32) u96 96) u102 102),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨Z2056,(R Z7047 u74 74),Z2056,Z2056⟩,(R u57 Z2955 57),(R (R Z4263 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4570,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 Z1248 57),(R Z5817 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u110 Z2322 110),(R Z7428 u80 80),(R u110 Z2322 110),(R u110 Z2322 110)⟩,Z3317⟩,⟨⟨(R u4 Z335 4),Z5202,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1571,Z6502,Z1571,Z1571⟩,⟨(R u53 Z2726 53),(R Z7702 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3632⟩,⟨⟨Z811,(R (R (R Z5447 u91 91) u102 102) u112 112),Z811,Z811⟩,⟨(R u53 Z1879 53),(R Z6895 u74 74),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R (R Z2881 u52 52) u64 64),Z3839⟩,⟨⟨(R u117 Z1069 117),(R (R Z5608 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2117 121),(R Z7112 u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3014 57),(R Z4338 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4628,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1313,Z6050,Z1313,Z1313⟩,⟨(R (R Z2449 u79 79) u112 112),(R Z7474 u80 80),(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3380⟩,⟨⟨(R Z410 u13 13),Z5263,(R Z410 u13 13),(R Z410 u13 13)⟩,⟨(R u65 Z1703 65),(R Z6600 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2745 117),(R Z7786 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3710⟩,⟨⟨Z901,(R (R Z5511 u32 32) u96 96),Z901,Z901⟩,⟨Z1977,Z6947,Z1977,Z1977⟩,Z2909,Z3883⟩,⟨⟨Z1129,(R (R Z5626 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u110 Z2173 110),(R (R Z7166 u64 64) u74 74),(R u110 Z2173 110),(R u110 Z2173 110)⟩,(R u124 Z3091 124),Z4414⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4702,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1394,Z6202,Z1394,Z1394⟩,⟨Z2560,Z7540,Z2560,Z2560⟩,Z3493⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z5346 u32 32) u96 96),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1782,(R (R Z6716 u70 70) u80 80),Z1782,Z1782⟩,⟨(R u53 Z2762 53),(R (R Z7841 u47 47) u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3738⟩,⟨⟨(R Z969 u91 91),Z5540,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2022,(R (R Z7000 u64 64) u94 94),Z2022,Z2022⟩,(R u121 Z2934 121),Z4182⟩,⟨⟨Z1165,(R (R Z5646 u32 32) u96 96),Z1165,Z1165⟩,⟨Z2225,Z7229,Z2225,Z2225⟩,(R u121 (R u117 Z3148 117) 121),(R (R Z4453 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4508 u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1218,(R Z5737 u112 112),Z1218,Z1218⟩,⟨(R Z2268 u60 60),(R Z7275 u47 47),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3247⟩,⟨⟨(R Z250 u14 14),(R (R (R Z5120 u32 32) u96 96) u112 112),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1509,(R Z6400 u64 64),Z1509,Z1509⟩,⟨(R u124 (R u116 Z2697 116) 124),(R Z7659 u64 64),(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩,Z3585⟩,⟨⟨(R u78 (R u77 Z634 77) 78),(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102),(R u78 (R u77 Z634 77) 78),(R u78 (R u77 Z634 77) 78)⟩,⟨(R u68 Z1848 68),(R (R Z6826 u47 47) u70 70),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2834 117),Z3805⟩,⟨⟨(R u53 Z1032 53),(R (R (R Z5594 u32 32) u96 96) u102 102),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z2078 u102 102) u112 112),(R (R Z7070 u74 74) u80 80),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,(R u124 (R u121 Z2975 121) 124),Z4272⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4586,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1279 121),(R Z5842 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u110 (R u77 Z2330 77) 110),(R (R Z7441 u47 47) u80 80),(R u110 (R u77 Z2330 77) 110),(R u110 (R u77 Z2330 77) 110)⟩,Z3339⟩,⟨⟨(R u4 Z345 4),(R (R (R Z5235 u32 32) u96 96) u102 102),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z6537 u94 94),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u53 Z2731 53),(R (R Z7731 u47 47) u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3641⟩,⟨⟨(R u65 Z845 65),(R (R Z5474 u91 91) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1909 117),Z6905,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R (R Z2885 u52 52) u64 64),Z3866⟩,⟨⟨Z1088,(R (R Z5612 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u121 Z2125 121),(R (R Z7127 u64 64) u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u124 (R u121 Z3028 121) 124),(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4644,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1336 u94 94),(R Z6114 u74 74),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2453 u79 79),(R (R (R Z7487 u47 47) u64 64) u80 80),(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3413⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1729,(R Z6618 u47 47),Z1729,Z1729⟩,⟨(R u117 Z2750 117),(R Z7800 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3719⟩,⟨⟨Z914,(R (R Z5515 u32 32) u96 96),Z914,Z914⟩,⟨(R Z2003 u47 47),Z6965,(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u57 Z2918 57),Z3942⟩,⟨⟨Z1137,(R (R Z5631 u32 32) u96 96),Z1137,Z1137⟩,⟨(R Z2186 u74 74),(R Z7191 u80 80),(R Z2186 u74 74),(R Z2186 u74 74)⟩,(R u124 (R u116 Z3095 116) 124),(R (R Z4430 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4732,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u124 Z1435 124),(R Z6229 u64 64),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u116 Z2598 116),(R Z7577 u64 64),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3531⟩,⟨⟨(R u4 Z551 4),(R (R Z5351 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1796,(R (R Z6730 u64 64) u70 70),Z1796,Z1796⟩,(R u117 Z2783 117),Z3758⟩,⟨⟨(R u4 Z978 4),Z5551,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2026,(R Z7013 u47 47),Z2026,Z2026⟩,(R u121 Z2938 121),(R (R Z4202 u32 32) u96 96)⟩,⟨⟨Z1175,(R Z5659 u102 102),Z1175,Z1175⟩,⟨Z2232,Z7239,Z2232,Z2232⟩,(R Z3180 u64 64),(R (R Z4462 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4520,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1230 u96 96),(R Z5789 u112 112),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u124 Z2282 124),(R Z7284 u47 47),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3259⟩,⟨⟨Z304,(R (R Z5125 u32 32) u96 96),Z304,Z304⟩,⟨Z1553,(R Z6448 u64 64),Z1553,Z1553⟩,⟨(R u124 (R u116 Z2706 116) 124),(R Z7677 u64 64),(R u124 (R u116 Z2706 116) 124),(R u124 (R u116 Z2706 116) 124)⟩,Z3593⟩,⟨⟨(R (R u77 Z651 77) u79 79),(R (R (R Z5435 u32 32) u91 91) u96 96),(R (R u77 Z651 77) u79 79),(R (R u77 Z651 77) u79 79)⟩,⟨(R u68 Z1857 68),(R (R (R Z6847 u64 64) u70 70) u94 94),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2844 117),Z3823⟩,⟨⟨(R u117 Z1053 117),(R (R Z5599 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z2082 u102 102) u112 112),(R (R Z7077 u74 74) u80 80),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,(R u121 Z2980 121),Z4290⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4600,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1290,(R Z5914 u94 94),Z1290,Z1290⟩,⟨(R u110 (R u78 Z2384 78) 110),(R (R (R Z7452 u64 64) u80 80) u94 94),(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,Z3353⟩,⟨⟨(R u4 Z352 4),(R (R Z5239 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z6549 u94 94),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R u117 Z2737 117),(R (R Z7753 u64 64) u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3675⟩,⟨⟨Z859,(R Z5482 u91 91),Z859,Z859⟩,⟨(R u117 Z1917 117),(R Z6914 u47 47),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u116 Z2896 116),Z3875⟩,⟨⟨Z1103,(R (R Z5617 u32 32) u96 96),Z1103,Z1103⟩,⟨Z2140,(R (R Z7142 u47 47) u74 74),Z2140,Z2140⟩,(R u124 (R u116 Z3083 116) 124),(R Z4368 u91 91)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4668 u112 112),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R (R Z1340 u74 74) u94 94),(R (R Z6130 u74 74) u94 94),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7506,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3420⟩,⟨⟨(R Z462 u14 14),Z5336,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1738,(R Z6652 u64 64),Z1738,Z1738⟩,⟨(R u53 Z2754 53),(R Z7811 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3726⟩,⟨⟨Z935,(R (R Z5520 u32 32) u96 96),Z935,Z935⟩,⟨Z2008,Z6976,Z2008,Z2008⟩,(R u57 Z2926 57),(R (R Z4140 u32 32) u96 96)⟩,⟨⟨Z1154,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1154,Z1154⟩,⟨(R Z2212 u47 47),(R (R Z7201 u64 64) u80 80),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u124 Z3101 124),(R (R Z4438 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5072,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1469,(R (R Z6310 u80 80) u94 94),Z1469,Z1469⟩,⟨(R u116 Z2602 116),(R Z7587 u64 64),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3546⟩,⟨⟨(R u4 Z560 4),Z5382,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1808,(R Z6752 u70 70),Z1808,Z1808⟩,(R Z2805 u102 102),Z3775⟩,⟨⟨(R u68 Z999 68),(R Z5570 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2030,(R Z7026 u64 64),Z2030,Z2030⟩,(R u121 Z2943 121),Z4214⟩,⟨⟨Z1179,(R Z5676 u102 102),Z1179,Z1179⟩,⟨Z2236,(R Z7245 u47 47),Z2236,Z2236⟩,(R (R Z3184 u46 46) u64 64),(R Z4472 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4556,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1234 u96 96),(R Z5796 u112 112),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z7411 u80 80),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3292⟩,⟨⟨(R Z329 u79 79),(R Z5141 u112 112),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u15 Z1567 15),(R Z6490 u64 64),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u116 Z2715 116),(R Z7688 u94 94),(R u116 Z2715 116),(R u116 Z2715 116)⟩,Z3601⟩,⟨⟨(R u15 Z722 15),(R (R (R Z5439 u32 32) u91 91) u96 96),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u116 (R u68 Z1863 68) 116),(R (R (R Z6882 u47 47) u64 64) u70 70),(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,(R u117 Z2848 117),Z3830⟩,⟨⟨(R u117 Z1062 117),(R (R Z5603 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 Z2093 57),(R Z7095 u74 74),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z3010 57),(R (R (R Z4320 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4616,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1300,(R Z5998 u70 70),Z1300,Z1300⟩,⟨Z2439,(R Z7462 u80 80),Z2439,Z2439⟩,Z3373⟩,⟨⟨(R u68 Z379 68),(R (R Z5243 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u65 Z1692 65),(R (R Z6568 u64 64) u94 94),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2741 117),(R (R Z7762 u64 64) u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3684⟩,⟨⟨Z888,(R Z5501 u91 91),Z888,Z888⟩,⟨(R Z1945 u46 46),(R Z6935 u80 80),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u116 Z2902 116),Z3879⟩,⟨⟨(R Z1125 u70 70),(R (R Z5621 u32 32) u96 96),(R Z1125 u70 70),(R Z1125 u70 70)⟩,⟨(R Z2157 u46 46),(R (R Z7155 u47 47) u74 74),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u124 (R u116 Z3087 116) 124),Z4382⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4688,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1363,(R (R Z6168 u64 64) u74 74),Z1363,Z1363⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7525 u94 94),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3467⟩,⟨⟨(R u15 Z512 15),(R (R Z5342 u32 32) u96 96),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1762,(R Z6672 u64 64),Z1762,Z1762⟩,⟨(R u53 Z2758 53),(R Z7826 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3732⟩,⟨⟨(R Z964 u91 91),(R Z5526 u102 102),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2013,(R Z6989 u47 47),Z2013,Z2013⟩,(R u121 Z2930 121),Z4158⟩,⟨⟨Z1161,(R (R Z5641 u32 32) u96 96),Z1161,Z1161⟩,⟨Z2220,(R Z7224 u47 47),Z2220,Z2220⟩,(R u57 (R u53 Z3122 53) 57),(R (R Z4446 u32 32) u96 96)⟩⟩,⟨⟨⟨Z175,(R Z5101 u91 91),Z175,Z175⟩,⟨(R Z1473 u13 13),(R (R Z6348 u64 64) u80 80),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R Z2635 u52 52),(R Z7604 u64 64),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3566⟩,⟨⟨(R u4 Z566 4),Z5404,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1816,(R (R Z6787 u70 70) u80 80),Z1816,Z1816⟩,(R u53 Z2809 53),Z3782⟩,⟨⟨(R u68 Z1008 68),Z5586,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2042,(R (R Z7038 u74 74) u80 80),Z2042,Z2042⟩,(R u57 Z2951 57),Z4236⟩,⟨⟨Z1186,(R (R Z5687 u102 102) u112 112),Z1186,Z1186⟩,⟨Z2240,(R Z7251 u94 94),Z2240,Z2240⟩,(R (R Z3232 u47 47) u64 64),(R Z4484 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4496 u102 102),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1211,(R Z5703 u102 102),Z1211,Z1211⟩,⟨Z2264,(R Z7262 u47 47),Z2264,Z2264⟩,Z3243⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R (R Z5117 u32 32) u96 96),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨(R Z1495 u94 94),Z6370,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2665,(R (R Z7649 u47 47) u94 94),Z2665,Z2665⟩,Z3581⟩,⟨⟨(R u78 (R u77 Z631 77) 78),(R (R Z5424 u91 91) u112 112),(R u78 (R u77 Z631 77) 78),(R u78 (R u77 Z631 77) 78)⟩,⟨(R u4 Z1831 4),(R Z6820 u70 70),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2820 53),Z3792⟩,⟨⟨(R u116 (R u68 Z1016 68) 116),(R (R (R (R Z5591 u32 32) u96 96) u102 102) u112 112),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨Z2062,(R Z7048 u74 74),Z2062,Z2062⟩,(R u57 Z2956 57),(R (R Z4264 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4572,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1268 121),(R Z5822 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u110 Z2323 110),(R (R Z7431 u47 47) u80 80),(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3321⟩,⟨⟨(R u4 Z339 4),Z5204,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u15 Z1572 15),(R Z6530 u64 64),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u53 Z2727 53),(R Z7720 u47 47),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3633⟩,⟨⟨(R u1 Z814 1),(R (R Z5448 u91 91) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1885 53),(R (R Z6898 u47 47) u74 74),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R Z2882 u52 52),Z3840⟩,⟨⟨Z1076,(R (R Z5609 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u121 Z2119 121),(R (R Z7117 u64 64) u74 74),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3015 57),(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4632,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1316,(R Z6061 u94 94),Z1316,Z1316⟩,⟨(R (R Z2450 u79 79) u112 112),(R (R Z7476 u47 47) u80 80),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,Z3382⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z5268,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1706,Z6602,Z1706,Z1706⟩,⟨(R u117 Z2747 117),(R Z7788 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3712⟩,⟨⟨Z908,(R (R Z5512 u32 32) u96 96),Z908,Z908⟩,⟨Z1984,(R Z6956 u47 47),Z1984,Z1984⟩,(R u57 Z2914 57),Z3884⟩,⟨⟨Z1132,(R (R Z5627 u32 32) u96 96),Z1132,Z1132⟩,⟨(R u110 Z2174 110),(R (R (R Z7171 u47 47) u64 64) u74 74),(R u110 Z2174 110),(R u110 Z2174 110)⟩,(R u124 (R u116 Z3092 116) 124),(R (R (R Z4422 u32 32) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4704,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1415 u32 32),Z6210,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2581 u52 52),(R Z7545 u64 64),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3495⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z5347 u32 32) u96 96),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1789,(R Z6719 u70 70),Z1789,Z1789⟩,⟨(R u53 Z2763 53),(R (R Z7847 u47 47) u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3739⟩,⟨⟨Z970,Z5542,Z970,Z970⟩,⟨Z2023,Z7003,Z2023,Z2023⟩,(R u121 Z2935 121),Z4186⟩,⟨⟨Z1166,(R (R Z5648 u32 32) u96 96),Z1166,Z1166⟩,⟨Z2226,Z7233,Z2226,Z2226⟩,(R u121 (R u117 Z3149 117) 121),(R (R Z4454 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4510 u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1221,Z5749,Z1221,Z1221⟩,⟨(R u124 Z2271 124),(R Z7277 u64 64),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3256⟩,⟨⟨(R Z254 u14 14),(R (R Z5121 u32 32) u96 96),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1518,Z6406,Z1518,Z1518⟩,⟨(R u124 (R u116 Z2700 116) 124),(R Z7666 u64 64),(R u124 (R u116 Z2700 116) 124),(R u124 (R u116 Z2700 116) 124)⟩,Z3586⟩,⟨⟨(R u78 (R u77 Z635 77) 78),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u78 (R u77 Z635 77) 78),(R u78 (R u77 Z635 77) 78)⟩,⟨(R u68 Z1851 68),(R (R Z6828 u64 64) u70 70),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2835 117),Z3806⟩,⟨⟨(R u53 Z1038 53),(R (R (R Z5596 u32 32) u96 96) u102 102),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2079 u102 102),(R (R Z7071 u74 74) u80 80),(R Z2079 u102 102),(R Z2079 u102 102)⟩,(R u124 (R u121 Z2976 121) 124),Z4274⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4588,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1280 121),(R Z5849 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u77 Z2334 77),(R (R Z7443 u64 64) u80 80),(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3341⟩,⟨⟨(R u4 Z346 4),(R (R Z5236 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z6538 u94 94),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2732 53),(R (R Z7738 u47 47) u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3642⟩,⟨⟨(R u65 Z849 65),(R Z5475 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1911 117),Z6906,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u116 Z2890 116),Z3868⟩,⟨⟨Z1090,(R (R Z5613 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u121 Z2126 121),(R (R Z7131 u74 74) u94 94),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3036 121),(R Z4354 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4648,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z6118 u74 74),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2472,Z7492,Z2472,Z2472⟩,Z3415⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z5323 u91 91),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1734,(R Z6626 u64 64),Z1734,Z1734⟩,⟨(R u117 Z2751 117),(R Z7802 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3721⟩,⟨⟨Z915,(R (R Z5516 u32 32) u96 96),Z915,Z915⟩,⟨Z2004,(R Z6970 u64 64),Z2004,Z2004⟩,(R u57 Z2920 57),Z4126⟩,⟨⟨Z1146,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1146,Z1146⟩,⟨Z2189,(R Z7196 u80 80),Z2189,Z2189⟩,(R u124 (R u116 Z3096 116) 124),(R (R Z4432 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5058 u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u124 Z1436 124),(R Z6232 u64 64),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u116 Z2599 116),Z7579,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3539⟩,⟨⟨(R u4 Z554 4),(R Z5354 u102 102),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1802,(R (R Z6740 u70 70) u74 74),Z1802,Z1802⟩,(R u117 Z2784 117),Z3759⟩,⟨⟨(R u4 Z982 4),Z5564,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2027,(R Z7015 u64 64),Z2027,Z2027⟩,(R u121 Z2940 121),(R (R Z4204 u32 32) u96 96)⟩,⟨⟨Z1176,(R Z5662 u102 102),Z1176,Z1176⟩,⟨Z2233,Z7240,Z2233,Z2233⟩,(R (R Z3181 u46 46) u64 64),(R (R Z4464 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4532,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1231,Z5790,Z1231,Z1231⟩,⟨(R u124 Z2284 124),(R Z7286 u64 64),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3260⟩,⟨⟨Z317,(R (R Z5126 u32 32) u96 96),Z317,Z317⟩,⟨Z1564,(R Z6453 u94 94),Z1564,Z1564⟩,⟨(R u124 (R u116 Z2707 116) 124),(R Z7679 u47 47),(R u124 (R u116 Z2707 116) 124),(R u124 (R u116 Z2707 116) 124)⟩,Z3594⟩,⟨⟨(R u15 Z710 15),(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u68 Z1859 68),(R (R Z6853 u47 47) u70 70),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2845 117),Z3826⟩,⟨⟨(R u117 Z1056 117),(R (R Z5600 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2083,(R (R (R Z7079 u47 47) u74 74) u80 80),Z2083,Z2083⟩,(R u121 Z2981 121),Z4292⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4604,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1293,(R Z5962 u70 70),Z1293,Z1293⟩,⟨(R u110 (R u78 Z2393 78) 110),(R Z7455 u80 80),(R u110 (R u78 Z2393 78) 110),(R u110 (R u78 Z2393 78) 110)⟩,Z3355⟩,⟨⟨(R u4 Z353 4),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z6557 u47 47) u94 94),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u117 Z2738 117),(R (R Z7756 u47 47) u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3677⟩,⟨⟨Z864,(R Z5484 u91 91),Z864,Z864⟩,⟨(R Z1919 u102 102),(R Z6916 u64 64),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u116 Z2897 116),Z3876⟩,⟨⟨Z1115,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1115,Z1115⟩,⟨Z2145,(R (R Z7144 u64 64) u74 74),Z2145,Z2145⟩,(R u124 Z3084 124),(R (R Z4370 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4672 u112 112),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1346,(R Z6138 u74 74),Z1346,Z1346⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7509 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3422⟩,⟨⟨(R Z466 u14 14),Z5338,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1746,Z6653,Z1746,Z1746⟩,⟨(R u53 Z2755 53),(R (R Z7816 u47 47) u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3727⟩,⟨⟨Z938,(R Z5521 u102 102),Z938,Z938⟩,⟨Z2009,(R Z6979 u47 47),Z2009,Z2009⟩,(R u57 Z2927 57),(R Z4142 u102 102)⟩,⟨⟨Z1155,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1155,Z1155⟩,⟨(R Z2215 u47 47),(R Z7212 u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3105,(R (R Z4440 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5075 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1470 u13 13),(R Z6318 u80 80),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2611,(R Z7588 u94 94),Z2611,Z2611⟩,Z3547⟩,⟨⟨(R u4 Z561 4),Z5384,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1813,(R Z6753 u70 70),Z1813,Z1813⟩,Z2806,Z3776⟩,⟨⟨(R u68 Z1002 68),(R Z5571 u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2032,(R Z7028 u47 47),Z2032,Z2032⟩,(R u121 Z2944 121),Z4220⟩,⟨⟨Z1180,(R Z5681 u102 102),Z1180,Z1180⟩,⟨Z2237,(R Z7247 u64 64),Z2237,Z2237⟩,(R u110 Z3196 110),(R Z4474 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4558,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1235,(R Z5801 u112 112),Z1235,Z1235⟩,⟨(R (R (R Z2318 u13 13) u46 46) u47 47),(R (R Z7422 u64 64) u80 80),(R (R (R Z2318 u13 13) u46 46) u47 47),(R (R (R Z2318 u13 13) u46 46) u47 47)⟩,(R u124 Z3295 124)⟩,⟨⟨(R Z332 u79 79),Z5163,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1568,(R Z6492 u64 64),Z1568,Z1568⟩,⟨(R u53 Z2721 53),(R Z7691 u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3603⟩,⟨⟨(R (R u15 (R Z731 u13 13) 15) u47 47),(R (R (R Z5441 u32 32) u91 91) u96 96),(R (R u15 (R Z731 u13 13) 15) u47 47),(R (R u15 (R Z731 u13 13) 15) u47 47)⟩,⟨(R u116 (R u68 Z1864 68) 116),(R Z6884 u74 74),(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,Z2859,Z3833⟩,⟨⟨(R u117 Z1064 117),(R (R Z5604 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 Z2095 57),(R Z7096 u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3011 57),(R (R Z4322 u91 91) u102 102)⟩⟩,⟨⟨⟨Z88,Z4620,Z88,Z88⟩,⟨Z1301,(R Z6000 u70 70),Z1301,Z1301⟩,⟨Z2441,(R Z7463 u80 80),Z2441,Z2441⟩,Z3375⟩,⟨⟨(R (R Z384 u70 70) u80 80),(R (R Z5245 u32 32) u96 96),(R (R Z384 u70 70) u80 80),(R (R Z384 u70 70) u80 80)⟩,⟨(R u65 Z1694 65),Z6570,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2742 117),(R (R (R Z7767 u47 47) u64 64) u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3686⟩,⟨⟨Z895,(R Z5504 u91 91),Z895,Z895⟩,⟨(R Z1946 u46 46),(R Z6940 u80 80),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u116 Z2903 116),Z3880⟩,⟨⟨(R (R Z1126 u70 70) u94 94),(R (R Z5623 u32 32) u96 96),(R (R Z1126 u70 70) u94 94),(R (R Z1126 u70 70) u94 94)⟩,⟨(R u110 Z2163 110),(R (R Z7160 u47 47) u74 74),(R u110 Z2163 110),(R u110 Z2163 110)⟩,(R u124 Z3088 124),Z4390⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4692,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1364,(R Z6193 u94 94),Z1364,Z1364⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7528 u47 47) u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3470⟩,⟨⟨Z517,(R (R Z5343 u32 32) u96 96),Z517,Z517⟩,⟨(R Z1763 u102 102),(R Z6686 u64 64),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u53 Z2759 53),(R (R Z7831 u47 47) u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3733⟩,⟨⟨Z966,(R Z5528 u102 102),Z966,Z966⟩,⟨Z2016,(R Z6991 u64 64),Z2016,Z2016⟩,(R u121 Z2931 121),(R Z4162 u112 112)⟩,⟨⟨Z1162,(R (R Z5642 u32 32) u96 96),Z1162,Z1162⟩,⟨Z2221,(R Z7226 u64 64),Z2221,Z2221⟩,(R u57 (R u53 Z3123 53) 57),(R (R Z4448 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5102 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1484,Z6350,Z1484,Z1484⟩,⟨Z2639,(R Z7620 u47 47),Z2639,Z2639⟩,Z3574⟩,⟨⟨(R u68 Z580 68),Z5407,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1818,(R (R (R Z6790 u47 47) u70 70) u80 80),Z1818,Z1818⟩,(R u53 Z2810 53),Z3786⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z5587 u32 32) u96 96) u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2044,(R Z7041 u74 74),Z2044,Z2044⟩,(R u57 Z2952 57),Z4238⟩,⟨⟨Z1189,(R (R Z5688 u102 102) u112 112),Z1189,Z1189⟩,⟨Z2241,(R Z7252 u94 94),Z2241,Z2241⟩,(R Z3233 u64 64),(R (R Z4488 u102 102) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4500 u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1212,(R Z5704 u102 102),Z1212,Z1212⟩,⟨(R Z2266 u60 60),(R Z7264 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3245⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R (R Z5118 u32 32) u96 96),(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1505,Z6372,Z1505,Z1505⟩,⟨(R u116 Z2693 116),(R (R Z7651 u64 64) u94 94),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3582⟩,⟨⟨(R u78 (R u77 Z632 77) 78),(R Z5425 u91 91),(R u78 (R u77 Z632 77) 78),(R u78 (R u77 Z632 77) 78)⟩,⟨(R u4 Z1833 4),(R Z6821 u70 70),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2821 53),Z3801⟩,⟨⟨Z1023,(R (R (R Z5592 u32 32) u96 96) u102 102),Z1023,Z1023⟩,⟨Z2066,(R (R Z7050 u47 47) u74 74),Z2066,Z2066⟩,(R u124 (R u121 Z2973 121) 124),(R Z4266 u102 102)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4574,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1270 121),Z5827,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u110 (R u77 Z2325 77) 110),(R (R Z7433 u64 64) u80 80),(R u110 (R u77 Z2325 77) 110),(R u110 (R u77 Z2325 77) 110)⟩,Z3331⟩,⟨⟨(R u4 Z340 4),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u15 Z1573 15),(R Z6532 u64 64),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u53 Z2728 53),(R Z7722 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3635⟩,⟨⟨(R u65 Z840 65),(R (R Z5453 u91 91) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1888 53),(R (R Z6900 u64 64) u74 74),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R Z2883 u64 64),Z3854⟩,⟨⟨Z1079,(R (R (R Z5610 u32 32) u96 96) u112 112),Z1079,Z1079⟩,⟨(R u121 Z2121 121),(R (R Z7118 u74 74) u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u124 (R u121 Z3026 121) 124),(R (R Z4342 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4634,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1329,Z6070,Z1329,Z1329⟩,⟨(R (R Z2451 u79 79) u112 112),(R (R Z7478 u64 64) u80 80),(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,Z3405⟩,⟨⟨(R u65 Z427 65),Z5283,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1712,Z6606,Z1712,Z1712⟩,⟨(R u117 Z2748 117),(R Z7790 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3713⟩,⟨⟨Z911,(R (R Z5513 u32 32) u96 96),Z911,Z911⟩,⟨(R Z1998 u47 47),(R Z6958 u64 64),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u57 Z2916 57),Z3885⟩,⟨⟨Z1134,(R (R Z5628 u32 32) u96 96),Z1134,Z1134⟩,⟨Z2176,(R Z7189 u80 80),Z2176,Z2176⟩,(R u124 (R u116 Z3093 116) 124),(R (R (R Z4424 u32 32) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4716,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R Z1419 u32 32) u60 60),Z6213,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R Z2582 u52 52),(R Z7568 u94 94),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3498⟩,⟨⟨Z546,(R (R Z5348 u32 32) u96 96),Z546,Z546⟩,⟨Z1791,(R Z6725 u70 70),Z1791,Z1791⟩,(R u117 Z2780 117),Z3741⟩,⟨⟨(R u4 Z973 4),Z5545,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2024,(R Z7006 u47 47),Z2024,Z2024⟩,(R u121 Z2936 121),(R Z4196 u91 91)⟩,⟨⟨Z1169,(R (R Z5649 u32 32) u96 96),Z1169,Z1169⟩,⟨Z2228,(R Z7235 u47 47),Z2228,Z2228⟩,Z3158,(R (R Z4455 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4512 u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1224,Z5755,Z1224,Z1224⟩,⟨(R u124 Z2276 124),(R Z7280 u47 47),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3257⟩,⟨⟨Z281,(R (R Z5122 u32 32) u96 96),Z281,Z281⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z6409 u94 94),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u124 (R u116 Z2701 116) 124),(R Z7672 u64 64),(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩,Z3589⟩,⟨⟨(R u77 Z644 77),(R (R (R Z5433 u32 32) u91 91) u96 96),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R u68 Z1853 68),(R (R Z6838 u64 64) u70 70),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2836 117),Z3808⟩,⟨⟨(R u53 Z1041 53),(R (R (R Z5597 u32 32) u96 96) u102 102),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z7073 u74 74) u80 80),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,(R u121 Z2977 121),Z4282⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4592,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1282 u91 91),(R Z5852 u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u77 Z2336 77),(R (R Z7448 u80 80) u94 94),(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3351⟩,⟨⟨(R u4 Z347 4),(R (R Z5237 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z6541 u94 94),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u53 Z2735 53),(R (R Z7740 u64 64) u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3651⟩,⟨⟨(R u65 Z851 65),(R Z5476 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1913 117),Z6908,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u116 Z2891 116),Z3873⟩,⟨⟨Z1093,(R (R Z5615 u32 32) u96 96),Z1093,Z1093⟩,⟨Z2131,(R (R (R Z7134 u47 47) u74 74) u94 94),Z2131,Z2131⟩,(R u121 Z3037 121),(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4652 u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1338 u74 74),(R Z6126 u74 74),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z7500 u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3417⟩,⟨⟨Z450,(R (R Z5327 u32 32) u96 96),Z450,Z450⟩,⟨Z1735,(R Z6628 u64 64),Z1735,Z1735⟩,⟨(R u117 Z2752 117),(R Z7805 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3722⟩,⟨⟨Z916,(R (R Z5517 u32 32) u96 96),Z916,Z916⟩,⟨Z2005,(R Z6972 u94 94),Z2005,Z2005⟩,(R u57 Z2921 57),Z4127⟩,⟨⟨Z1151,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1151,Z1151⟩,⟨Z2198,(R Z7197 u80 80),Z2198,Z2198⟩,(R u124 Z3097 124),(R (R Z4434 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5059,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z6302 u80 80),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u116 Z2600 116),Z7582,(R u116 Z2600 116),(R u116 Z2600 116)⟩,Z3540⟩,⟨⟨(R u4 Z555 4),(R Z5357 u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1803,(R (R (R Z6745 u47 47) u70 70) u74 74),Z1803,Z1803⟩,(R u117 Z2786 117),Z3762⟩,⟨⟨(R u4 Z984 4),(R Z5566 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2028,(R Z7021 u64 64),Z2028,Z2028⟩,(R u121 Z2941 121),(R Z4206 u102 102)⟩,⟨⟨Z1177,(R Z5674 u102 102),Z1177,Z1177⟩,⟨Z2234,Z7242,Z2234,Z2234⟩,(R (R Z3182 u46 46) u64 64),(R (R Z4466 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4536,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1232 u96 96),Z5791,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2290 u112 112),(R (R Z7291 u47 47) u64 64),(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3263⟩,⟨⟨Z323,(R (R Z5131 u102 102) u112 112),Z323,Z323⟩,⟨(R u15 Z1565 15),Z6462,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u124 (R u116 Z2709 116) 124),(R Z7681 u64 64),(R u124 (R u116 Z2709 116) 124),(R u124 (R u116 Z2709 116) 124)⟩,Z3595⟩,⟨⟨(R u15 Z711 15),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u116 (R u68 Z1860 68) 116),(R (R Z6862 u64 64) u70 70),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,(R u117 Z2846 117),Z3827⟩,⟨⟨(R u117 Z1058 117),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u57 Z2086 57),(R (R (R Z7081 u64 64) u74 74) u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2982 121),(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4606,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1296,(R (R Z5970 u70 70) u80 80),Z1296,Z1296⟩,⟨(R (R u110 (R Z2395 u102 102) 110) u112 112),(R (R Z7458 u47 47) u80 80),(R (R u110 (R Z2395 u102 102) 110) u112 112),(R (R u110 (R Z2395 u102 102) 110) u112 112)⟩,Z3357⟩,⟨⟨(R u68 Z366 68),(R (R Z5241 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u1 Z1663 1),(R (R Z6565 u64 64) u94 94),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2739 117),(R (R Z7758 u64 64) u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3682⟩,⟨⟨Z882,(R Z5486 u91 91),Z882,Z882⟩,⟨Z1931,(R Z6933 u80 80),Z1931,Z1931⟩,(R u116 Z2898 116),Z3877⟩,⟨⟨(R (R Z1123 u70 70) u94 94),(R (R Z5619 u32 32) u96 96),(R (R Z1123 u70 70) u94 94),(R (R Z1123 u70 70) u94 94)⟩,⟨Z2151,(R (R Z7149 u47 47) u74 74),Z2151,Z2151⟩,(R u124 Z3085 124),(R (R Z4372 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4676,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1349,(R Z6140 u74 74),Z1349,Z1349⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7511 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3427⟩,⟨⟨Z493,(R (R (R Z5340 u32 32) u96 96) u102 102),Z493,Z493⟩,⟨(R Z1760 u102 102),(R Z6669 u64 64),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u53 Z2756 53),(R Z7820 u47 47),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3729⟩,⟨⟨Z944,(R Z5524 u102 102),Z944,Z944⟩,⟨Z2010,(R Z6981 u64 64),Z2010,Z2010⟩,(R u57 Z2928 57),Z4150⟩,⟨⟨Z1157,(R (R Z5638 u32 32) u96 96),Z1157,Z1157⟩,⟨Z2216,Z7218,Z2216,Z2216⟩,(R u57 (R u53 Z3110 53) 57),(R (R (R Z4442 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5088 u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1471 u13 13),(R Z6326 u80 80),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2613,(R (R Z7596 u64 64) u94 94),Z2613,Z2613⟩,Z3548⟩,⟨⟨(R u4 Z563 4),Z5386,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1814,(R (R Z6761 u47 47) u70 70),Z1814,Z1814⟩,(R u53 Z2807 53),Z3778⟩,⟨⟨(R u68 Z1004 68),Z5575,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2033,(R Z7030 u64 64),Z2033,Z2033⟩,(R u121 Z2945 121),(R Z4228 u112 112)⟩,⟨⟨Z1181,(R Z5683 u102 102),Z1181,Z1181⟩,⟨Z2238,(R Z7249 u94 94),Z2238,Z2238⟩,(R Z3206 u94 94),(R Z4476 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4560,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u57 Z1239 57),Z5806,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2319 u13 13) u46 46) u47 47),(R Z7425 u80 80),(R (R (R Z2319 u13 13) u46 46) u47 47),(R (R (R Z2319 u13 13) u46 46) u47 47)⟩,(R u124 Z3301 124)⟩,⟨⟨(R Z333 u79 79),(R Z5165 u112 112),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u15 Z1569 15),(R Z6493 u94 94),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u53 Z2724 53),(R (R Z7694 u47 47) u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3613⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1871,(R Z6889 u74 74),Z1871,Z1871⟩,Z2875,Z3835⟩,⟨⟨(R u117 Z1065 117),(R (R Z5606 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 Z2112 121),(R Z7098 u74 74),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3012 57),(R Z4328 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4624 u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1302,(R Z6006 u70 70),Z1302,Z1302⟩,⟨Z2444,(R (R Z7471 u47 47) u80 80),Z2444,Z2444⟩,Z3376⟩,⟨⟨Z387,(R (R Z5246 u32 32) u96 96),Z387,Z387⟩,⟨(R u65 Z1698 65),Z6577,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2743 117),Z7782,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3688⟩,⟨⟨Z897,(R (R (R Z5509 u32 32) u96 96) u102 102),Z897,Z897⟩,⟨(R Z1948 u46 46),(R (R Z6943 u47 47) u80 80),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u116 Z2904 116),Z3881⟩,⟨⟨(R (R Z1127 u70 70) u94 94),(R (R Z5624 u32 32) u96 96),(R (R Z1127 u70 70) u94 94),(R (R Z1127 u70 70) u94 94)⟩,⟨Z2164,(R (R Z7162 u64 64) u74 74),Z2164,Z2164⟩,(R u124 (R u116 Z3089 116) 124),Z4398⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4694,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1366,(R Z6194 u94 94),Z1366,Z1366⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7530 u64 64) u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3471⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z5344 u32 32) u96 96),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1764 u102 102),(R Z6688 u64 64),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u53 Z2760 53),(R Z7834 u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3735⟩,⟨⟨(R Z967 u91 91),(R Z5535 u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2018,(R Z6992 u94 94),Z2018,Z2018⟩,(R u121 Z2932 121),Z4166⟩,⟨⟨Z1163,(R (R Z5643 u32 32) u96 96),Z1163,Z1163⟩,⟨Z2222,Z7227,Z2222,Z2222⟩,(R u121 (R u117 Z3136 117) 121),(R (R Z4450 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u77 (R u65 Z212 65) 77),Z5114,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨(R u77 Z1485 77),Z6358,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u116 Z2645 116),(R Z7640 u47 47),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3575⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u4 Z1822 4),(R (R (R Z6792 u64 64) u70 70) u80 80),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2817 53),Z3787⟩,⟨⟨(R u116 (R u68 Z1012 68) 116),(R (R (R Z5588 u32 32) u96 96) u102 102),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z2047,(R Z7042 u74 74),Z2047,Z2047⟩,(R u57 Z2953 57),Z4240⟩,⟨⟨Z1195,(R (R Z5692 u102 102) u112 112),Z1195,Z1195⟩,⟨Z2242,(R (R Z7254 u47 47) u94 94),Z2242,Z2242⟩,(R (R Z3234 u47 47) u64 64),(R Z4490 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23634 ok23634)
