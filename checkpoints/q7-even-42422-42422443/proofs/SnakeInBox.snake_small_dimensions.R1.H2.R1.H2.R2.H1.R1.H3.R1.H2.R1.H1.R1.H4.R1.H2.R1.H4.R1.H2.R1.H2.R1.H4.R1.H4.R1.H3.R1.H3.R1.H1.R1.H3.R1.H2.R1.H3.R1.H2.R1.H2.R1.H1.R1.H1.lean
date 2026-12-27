import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s26435 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139646903238684) (lf 90117) (lf 90117)) (node (lf 11879653543) (lf 8855419035764380090414) (lf 11879653543) (lf 11879653543)) (node (lf 114912724033677) (lf 1144046255204073568) (lf 114912724033677) (lf 114912724033677)) (node (lf 958515) (lf 8560009910810986151962) (lf 958515) (lf 958515))) (node (node (lf 5033385995) (lf 8926265428) (lf 5033385995) (lf 5033385995)) (node (lf 131403384938639) (lf 927843786141843514) (lf 131403384938639) (lf 131403384938639)) (node (lf 1540295949585891398) (lf 1022418280549646358) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 1720444884832141374) (lf 118759873626150) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 7748434236364146507923) (lf 837768490630152220) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819161239) (lf 112158508318796) (lf 12819161239) (lf 12819161239)) (node (lf 57731139018789) (lf 140749837197368) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457327) (lf 140753059414120) (lf 3457327) (lf 3457327))) (node (node (lf 1319067) (lf 125351037239324) (lf 1319067) (lf 1319067)) (node (lf 55531042054213) (lf 1035953265466703956) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859755) (lf 140750105968652) (lf 1859755) (lf 1859755)) (lf 3408231))) (node (node (node (lf 1597587) (lf 1035923580733145134) (lf 1597587) (lf 1597587)) (node (lf 11745452195) (lf 1080959576134516782) (lf 11745452195) (lf 11745452195)) (node (lf 12322920481182758551566) (lf 131949717815408) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2056419) (lf 6789140497428692369440) (lf 2056419) (lf 2056419))) (node (node (lf 13758472331) (lf 1026940570734198874) (lf 13758472331) (lf 13758472331)) (node (lf 1080961229026295952) (lf 8486484160886587736122) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9076770979996205891734) (lf 1022408385615937568) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260675) (lf 140750106263600) (lf 3260675) (lf 3260675))) (node (node (lf 10256777027746147745798) (lf 1026922976333217820) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101716906541208) (lf 1144027563506171982) (lf 101716906541208) (lf 101716906541208)) (node (lf 108203214782563847118798886) (lf 17181925564) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408193)) (node (node (lf 1564815) (lf 131949717749788) (lf 1564815) (lf 1564815)) (node (lf 127008023109831) (lf 8412697199984778100822) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941733) (lf 972874286065123342) (lf 1941733) (lf 1941733)) (lf 3375481))) (node (node (node (lf 1237127) (lf 1144013270325116980) (lf 1237127) (lf 1237127)) (node (lf 15906152589) (lf 981883680853753908) (lf 15906152589) (lf 15906152589)) (node (lf 62128917192783) (lf 1022431474018287628) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023543) (lf 972878685319659552) (lf 2023543) (lf 2023543))) (node (node (lf 5435957263) (lf 125353252061284) (lf 5435957263) (lf 5435957263)) (node (lf 29140480991253) (lf 9371981919621785370682) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698569883) (lf 124807187562532) (lf 14698569883) (lf 14698569883)) (node (lf 3162383) (lf 7674728341350577111096) (lf 3162383) (lf 3162383))) (node (node (lf 12416393367) (lf 1144026463994478620) (lf 12416393367) (lf 12416393367)) (node (lf 1564735) (lf 1026933973060452430) (lf 1564735) (lf 1564735)) (node (lf 66527500738601) (lf 127558584303720) (lf 66527500738601) (lf 66527500738601)) (lf 3490125)) (node (node (lf 10773132748219717271556) (lf 7896125293534955274286) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15638012103) (lf 1080981566635507798) (lf 15638012103) (lf 15638012103)) (node (lf 16175194287) (lf 990879888884105236) (lf 16175194287) (lf 16175194287)) (lf 3359103))) (node (node (node (lf 1646727) (lf 112159112495180) (lf 1646727) (lf 1646727)) (node (lf 91276186993368266130636814) (lf 1080962874937835572) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 6107603027) (lf 140752723230734) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988130267192) (lf 120960775880736) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 14027202705) (lf 139646433427463) (lf 14027202705) (lf 14027202705)) (node (lf 134702322458773) (lf 1026932871938080844) (lf 134702322458773) (lf 134702322458773)) (node (lf 2089167) (lf 103365904982064) (lf 2089167) (lf 2089167)) (node (lf 3326231) (lf 120960776126526) (lf 3326231) (lf 3326231))) (node (node (lf 12550627475) (lf 8322187292) (lf 12550627475) (lf 12550627475)) (node (lf 4228325409) (lf 117655797940308) (lf 4228325409) (lf 4228325409)) (node (lf 909387) (lf 1153002877862707212) (lf 909387) (lf 909387)) (lf 3359067)) (node (node (lf 11745419427) (lf 1026916379263664174) (lf 11745419427) (lf 11745419427)) (node (lf 13893198019) (lf 1080983765658763354) (lf 13893198019) (lf 13893198019)) (node (lf 132507057856721) (lf 120960775782420) (lf 132507057856721) (lf 132507057856721)) (lf 119852807454725)))) (node (node (node (node (lf 286739) (lf 810743599498428462) (lf 286739) (lf 286739)) (node (lf 12416524453) (lf 1026916379263762478) (lf 12416524453) (lf 12416524453)) (node (lf 121509793800333) (lf 1035953266943115364) (lf 121509793800333) (lf 121509793800333)) (node (lf 811091) (lf 990888685379911706) (lf 811091) (lf 811091))) (node (node (lf 13624254603) (lf 126452763508820) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 1026922976333430842) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12618104419007622332438) (lf 124809066496022) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17249067247) (lf 1153049059096592422) (lf 17249067247) (lf 17249067247))) (node (node (lf 46732801187861) (lf 981883680853491740) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107989974287270054) (lf 1080976069077368908) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 130307766132901) (lf 107764756799556) (lf 130307766132901) (lf 130307766132901)) (lf 3375413)) (node (node (lf 12819112079) (lf 8322285596) (lf 12819112079) (lf 12819112079)) (node (lf 8412634141899923931268) (lf 1144039658134208596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9224444023323630321834) (lf 140752253452300) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3457387))) (node (node (node (lf 172037) (lf 95665833492487) (lf 172037) (lf 172037)) (node (lf 12550758539) (lf 1144009971320422446) (lf 12550758539) (lf 12550758539)) (node (lf 114912858267791) (lf 16845865059) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224480056518695862450) (lf 1153011675298037792) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 43433863553039) (lf 126450683084805) (lf 43433863553039) (lf 43433863553039)) (node (lf 3959840787) (lf 9371927876426256826426) (lf 3959840787) (lf 3959840787)) (node (lf 119311374549144) (lf 124807187529760) (lf 119311374549144) (lf 119311374549144)) (node (lf 3514795) (lf 1153029268558086192) (lf 3514795) (lf 3514795))) (node (node (lf 1237139) (lf 102262903357468) (lf 1237139) (lf 1237139)) (node (lf 11585104751532957909034) (lf 8855401038958056620110) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 128108608413863) (lf 140754334236734) (lf 128108608413863) (lf 128108608413863)) (lf 3178821)) (node (node (lf 2214830097) (lf 139646433460252) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489772093574) (lf 981902374833176662) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8523751535) (lf 140750105985038) (lf 8523751535) (lf 8523751535)) (lf 3473785))) (node (node (node (lf 204807) (lf 963872583764852794) (lf 204807) (lf 204807)) (node (lf 1062946280492531852) (lf 8043744285419708792884) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 132505178595533) (lf 140752723214348) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523800679) (lf 855787294031331360) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288604689) (lf 1080990363332509798) (lf 3288604689) (lf 3288604689)) (node (lf 11363716797751741530132) (lf 102262903865402) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1810650) (lf 124809335046180) (lf 1810650) (lf 1810650)) (node (lf 3293455) (lf 1044953873154637880) (lf 3293455) (lf 3293455))) (node (node (lf 14563877013) (lf 1026933971449659420) (lf 14563877013) (lf 14563877013)) (node (lf 69823216705583) (lf 9371981930616901648462) (lf 69823216705583) (lf 69823216705583)) (node (lf 1080992019110461640) (lf 17181728988) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3244369)) (node (node (lf 12148056227) (lf 9371864819434403758126) (lf 12148056227) (lf 12148056227)) (node (lf 14564335817) (lf 1144031961553010774) (lf 14564335817) (lf 14564335817)) (node (lf 17114718415) (lf 846773496901402644) (lf 17114718415) (lf 17114718415)) (lf 3473791))) (node (node (node (lf 1646725) (lf 1144026463994478599) (lf 1646725) (lf 1646725)) (node (lf 91277957943849737030778894) (lf 918836584202731578) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134467) (lf 1022407285298987028) (lf 14430134467) (lf 14430134467)) (node (lf 1007675) (lf 846773497975144484) (lf 1007675) (lf 1007675))) (node (node (lf 3422724115) (lf 837765192095219740) (lf 3422724115) (lf 3422724115)) (node (lf 9002839869819446395028) (lf 112158508220492) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 193520556703776) (lf 1022431476434206768) (lf 193520556703776) (lf 193520556703776)) (node (lf 3522845) (lf 972886384317087812) (lf 3522845) (lf 3522845))) (node (node (lf 120409073868947) (lf 1035945568885194780) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926021652512) (lf 1026940568519524436) (lf 175926021652512) (lf 175926021652512)) (node (lf 1007659) (lf 1153006176397639692) (lf 1007659) (lf 1007659)) (lf 3490139)) (node (node (lf 1384489) (lf 1144009971320127534) (lf 1384489) (lf 1384489)) (node (lf 14698504331) (lf 1144034160576266330) (lf 14698504331) (lf 14698504331)) (node (lf 141303419314353) (lf 972865490508840982) (lf 141303419314353) (lf 141303419314353)) (lf 126450682527749)))) (node (node (node (node (lf 1335429) (lf 927837189810274350) (lf 1335429) (lf 1335429)) (node (lf 15637881001) (lf 1144009971320225838) (lf 15637881001) (lf 15637881001)) (node (lf 8707800064226900869260) (lf 1144039658134372452) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023669) (lf 120958896783386) (lf 2023669) (lf 2023669))) (node (node (lf 13624369291) (lf 139646903238740) (lf 13624369291) (lf 13624369291)) (node (lf 3288719377) (lf 102262903570490) (lf 3288719377) (lf 3288719377)) (node (lf 16577667287) (lf 1022418280818081818) (lf 16577667287) (lf 16577667287)) (node (lf 17249059056) (lf 1153022671488221232) (lf 17249059056) (lf 17249059056))) (node (node (lf 83418980840616371656237060) (lf 98964099989532) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1107989973884518550) (lf 1144026463994871884) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9003074085041039229124) (lf 14497054819) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3359035)) (node (node (lf 12819062935) (lf 125352379449372) (lf 12819062935) (lf 12819062935)) (node (lf 1630279) (lf 1144040757645852756) (lf 1630279) (lf 1630279)) (node (lf 7584194637) (lf 7674566188674247294990) (lf 7584194637) (lf 7584194637)) (lf 3441009))) (node (node (node (lf 1220741) (lf 98964972666932) (lf 1220741) (lf 1220741)) (node (lf 12684976293) (lf 837768495059386420) (lf 12684976293) (lf 12684976293)) (node (lf 13893197967) (lf 1022405085738827788) (lf 13893197967) (lf 13893197967)) (node (lf 8121131093) (lf 846773497706709024) (lf 8121131093) (lf 8121131093))) (node (node (lf 13892722831) (lf 9060679776) (lf 13892722831) (lf 13892722831)) (node (lf 12148170915) (lf 102262635233338) (lf 12148170915) (lf 12148170915)) (node (lf 1558312547387064394) (lf 124809066577952) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3211529) (lf 140752253747248) (lf 3211529) (lf 3211529))) (node (node (lf 1677910037) (lf 963882476215304220) (lf 1677910037) (lf 1677910037)) (node (lf 103916399583387) (lf 981897976518230094) (lf 103916399583387) (lf 103916399583387)) (node (lf 9076870067985174806694) (lf 140752723673156) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3293509)) (node (node (lf 10625756950164750401552) (lf 7896044228741662457902) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5436416071) (lf 1144031961552781398) (lf 5436416071) (lf 5436416071)) (node (lf 7449927759) (lf 140752253468686) (lf 7449927759) (lf 7449927759)) (lf 3219847))) (node (node (node (lf 335897) (lf 102263507845178) (lf 335897) (lf 335897)) (node (lf 1433647) (lf 981883682867068980) (lf 1433647) (lf 1433647)) (node (lf 1080978823360118984) (lf 1022413881966198798) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2089207) (lf 7674701306558673305632) (lf 2089207) (lf 2089207))) (node (node (lf 10805715087) (lf 126452763689062) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447589) (lf 7896134317226884448332) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698602703) (lf 1022418281623388198) (lf 14698602703) (lf 14698602703)) (node (lf 3227925) (lf 140750240579646) (lf 3227925) (lf 3227925))) (node (node (lf 1269787) (lf 1144027563506122780) (lf 1269787) (lf 1269787)) (node (lf 12819325103) (lf 113258020143182) (lf 12819325103) (lf 12819325103)) (node (lf 1080992019110232232) (lf 6493893502061884063756) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3424597)) (node (node (lf 15369412773) (lf 927837187193028654) (lf 15369412773) (lf 15369412773)) (node (lf 5302231115) (lf 1144034160576036954) (lf 5302231115) (lf 5302231115)) (node (lf 1974385) (lf 972878684514353172) (lf 1974385) (lf 1974385)) (lf 95666571690012))) (node (node (node (lf 1384601) (lf 1035941172919189582) (lf 1384601) (lf 1384601)) (node (lf 105015240155303) (lf 918836586618650682) (lf 105015240155303) (lf 105015240155303)) (node (lf 46734814781461) (lf 124809066479636) (lf 46734814781461) (lf 46734814781461)) (node (lf 1711436586065756268) (lf 7674701308757696561188) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10403094675) (lf 981880382318559260) (lf 10403094675) (lf 10403094675)) (node (lf 12416606359) (lf 963882478497087564) (lf 12416606359) (lf 12416606359)) (node (lf 843875) (lf 140752723509296) (lf 843875) (lf 843875)) (node (lf 3195173) (lf 140752253927494) (lf 3195173) (lf 3195173))) (node (node (lf 18143888236557) (lf 1144031961552699420) (lf 18143888236557) (lf 18143888236557)) (node (lf 13356277955) (lf 119855089664084) (lf 13356277955) (lf 13356277955)) (node (lf 1941731) (lf 990879888347234316) (lf 1941731) (lf 1941731)) (lf 3408225)) (node (node (lf 7046766631) (lf 8486466139891008454702) (lf 7046766631) (lf 7046766631)) (node (lf 12249124497688531386436) (lf 125352647884896) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9445818464107210014896) (lf 118759873495062) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 131950455947292)))) (node (node (node (node (lf 1204363) (lf 981880385204600878) (lf 1204363) (lf 1204363)) (node (lf 1433771) (lf 8855473078959908634670) (lf 1433771) (lf 1433771)) (node (lf 44535523139599) (lf 9372026979807314968678) (lf 44535523139599) (lf 44535523139599)) (node (lf 2007219) (lf 120960775831578) (lf 2007219) (lf 2007219))) (node (node (lf 81000833945388945089052676) (lf 117656066375687) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702673) (lf 8855401027962940342330) (lf 11879702673) (lf 11879702673)) (node (lf 135804250415255) (lf 124809334964250) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249059056) (lf 936852088397889584) (lf 17249059056) (lf 17249059056))) (node (node (lf 98966046916740) (lf 927843783054671900) (lf 98966046916740) (lf 98966046916740)) (node (lf 8120639513) (lf 1026933971449708622) (lf 8120639513) (lf 8120639513)) (node (lf 9003074083391570215076) (lf 127555966140515) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506491)) (node (node (lf 1564827) (lf 126451891093532) (lf 1564827) (lf 1564827)) (node (lf 98531217785703672605851654) (lf 8322482260) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177957) (lf 7674584203072756809742) (lf 16175177957) (lf 16175177957)) (lf 3391859))) (node (node (node (lf 188423) (lf 1035926879268028468) (lf 188423) (lf 188423)) (node (lf 11879620749) (lf 927840484922605620) (lf 11879620749) (lf 11879620749)) (node (lf 1712209) (lf 1022418279878557708) (lf 1712209) (lf 1712209)) (node (lf 8389566517) (lf 8560081971703559094304) (lf 8389566517) (lf 8389566517))) (node (node (lf 1187857) (lf 139647037456480) (lf 1187857) (lf 1187857)) (node (lf 1466515) (lf 9371972912422530613306) (lf 1466515) (lf 1466515)) (node (lf 14832853203) (lf 140754333990944) (lf 14832853203) (lf 14832853203)) (node (lf 3326217) (lf 120958897029176) (lf 3326217) (lf 3326217))) (node (node (lf 3825410069) (lf 1035940071326973980) (lf 3825410069) (lf 3825410069)) (node (lf 9224218816401005428890) (lf 113257751511118) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66528037642343) (lf 124809066971216) (lf 66528037642343) (lf 66528037642343)) (lf 3260743)) (node (node (lf 11208532131) (lf 837765196256067630) (lf 11208532131) (lf 11208532131)) (node (lf 7047094345) (lf 1035945570093285462) (lf 7047094345) (lf 7047094345)) (node (lf 7449731119) (lf 990876590349172756) (lf 7449731119) (lf 7449731119)) (lf 3441021))) (node (node (node (lf 1106053) (lf 112159112200268) (lf 1106053) (lf 1106053)) (node (lf 26941189316623) (lf 98964368785460) (lf 26941189316623) (lf 26941189316623)) (node (lf 1080978823360086160) (lf 936826794463068174) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 66528440295481) (lf 972885282389524512) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 11879456909) (lf 1144046255673950320) (lf 11879456909) (lf 11879456909)) (node (lf 134702591025317) (lf 9371873843126332932172) (lf 134702591025317) (lf 134702591025317)) (node (lf 1794255) (lf 124809335062566) (lf 1794255) (lf 1794255)) (node (lf 3211543) (lf 14765719740) (lf 3211543) (lf 3211543))) (node (node (lf 50031738707979) (lf 125351037141020) (lf 50031738707979) (lf 50031738707979)) (node (lf 17114325167) (lf 117654187327572) (lf 17114325167) (lf 17114325167)) (node (lf 1007725) (lf 846758103201513484) (lf 1007725) (lf 1007725)) (lf 3359063)) (node (node (lf 88859811084653856798556166) (lf 927837189072076846) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893214411) (lf 1035947769116541018) (lf 13893214411) (lf 13893214411)) (node (lf 13577312605488510795824) (lf 140750106034196) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 113254932381701))) (node (node (node (lf 1138699) (lf 113258019799047) (lf 1138699) (lf 1138699)) (node (lf 131404458762415) (lf 927843784262795322) (lf 131404458762415) (lf 131404458762415)) (node (lf 12544308434414017740820) (lf 1022401787874983958) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1711436586065756268) (lf 140752253648932) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12013723795) (lf 1080959575597105180) (lf 12013723795) (lf 12013723795)) (node (lf 12416508055) (lf 8486484170782192386124) (lf 12416508055) (lf 12416508055)) (node (lf 1892579) (lf 1022425979412856888) (lf 1892579) (lf 1892579)) (node (lf 3227943) (lf 140752254009424) (lf 3227943) (lf 3227943))) (node (node (lf 1279039888305586188) (lf 1080983764853276700) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161600707) (lf 131948912312404) (lf 14161600707) (lf 14161600707)) (node (lf 1958115) (lf 846773496364531724) (lf 1958115) (lf 1958115)) (lf 3424613)) (node (node (lf 3825606697) (lf 9371909855430677545006) (lf 3825606697) (lf 3825606697)) (node (lf 114912724082829) (lf 126452159529056) (lf 114912724082829) (lf 114912724082829)) (node (lf 9445818463007429755056) (lf 6051252716781923729434) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 8926494748))))) (node (node (node (node (node (lf 155659) (lf 139646432673799) (lf 155659) (lf 155659)) (node (lf 12416524455) (lf 981880384332185646) (lf 12416524455) (lf 12416524455)) (node (lf 130306960662733) (lf 8322482272) (lf 130306960662733) (lf 130306960662733)) (node (lf 974947) (lf 1153009475872096282) (lf 974947) (lf 974947))) (node (node (lf 9597722763) (lf 9060483156) (lf 9597722763) (lf 9597722763)) (node (lf 7010555477762724118670) (lf 963872580610719802) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1540295949585891350) (lf 103364160151574) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 1720444884832075838) (lf 140750106181670) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1220629) (lf 927840484519739420) (lf 1220629) (lf 1220629)) (node (lf 16577454247) (lf 1144026463994642508) (lf 16577454247) (lf 16577454247)) (node (lf 107598678076773038304280644) (lf 140752723574840) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211569)) (node (node (lf 10805764239) (lf 126450683084828) (lf 10805764239) (lf 10805764239)) (node (lf 55531042086981) (lf 1080989262411497556) (lf 55531042086981) (lf 55531042086981)) (node (lf 2056395) (lf 7674701295563557027852) (lf 2056395) (lf 2056395)) (lf 3424615))) (node (node (node (lf 1597603) (lf 1080959577006932014) (lf 1597603) (lf 1597603)) (node (lf 12550791339) (lf 1080959576402952238) (lf 12550791339) (lf 12550791339)) (node (lf 12322920480632667160590) (lf 1144046255204139120) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1859795) (lf 846766900636844064) (lf 1859795) (lf 1859795))) (node (node (lf 13758505101) (lf 1080983766262743130) (lf 13758505101) (lf 13758505101)) (node (lf 1466419) (lf 8855419042361449857082) (lf 1466419) (lf 1466419)) (node (lf 14564376776) (lf 1022413883174158368) (lf 14564376776) (lf 14564376776)) (node (lf 3293443) (lf 972881984928333872) (lf 3293443) (lf 3293443))) (node (node (lf 1252047977019793414) (lf 1035930175722176540) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 1531963) (lf 8043744299713359953998) (lf 1531963) (lf 1531963)) (node (lf 108203214782563297027211302) (lf 1044959920871243838) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440961)) (node (node (lf 855771900466610318) (lf 1144046255204073500) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 7896134315035445444742) (lf 8486484176279750525014) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941709) (lf 1153018271159943182) (lf 1941709) (lf 1941709)) (lf 3408249))) (node (node (node (lf 1368199) (lf 918836587491065914) (lf 1368199) (lf 1368199)) (node (lf 15906349197) (lf 98962489638964) (lf 15906349197) (lf 15906349197)) (node (lf 62128917192781) (lf 124809066414092) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523817079) (lf 990893083829141536) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214731789) (lf 125353386279012) (lf 2214731789) (lf 2214731789)) (node (lf 31339638464533) (lf 1080966173204283450) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224362949183415074970) (lf 936838889090973732) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211535) (lf 1153029269094957112) (lf 3211535) (lf 3211535))) (node (node (lf 14563877015) (lf 963883575726948380) (lf 14563877015) (lf 14563877015)) (node (lf 4228341807) (lf 8855473096552094679118) (lf 4228341807) (lf 4228341807)) (node (lf 66528037642313) (lf 17181728984) (lf 66528037642313) (lf 66528037642313)) (lf 3457359)) (node (node (lf 10773348921001831055364) (lf 8043699246124900122670) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14027399365) (lf 9372026971011221946454) (lf 14027399365) (lf 14027399365)) (node (lf 17114718439) (lf 1153009475469443092) (lf 17114718439) (lf 17114718439)) (lf 3383707))) (node (node (node (lf 1187973) (lf 112159112527948) (lf 1187973) (lf 1187973)) (node (lf 91277957943850287122169894) (lf 9372026952319524274228) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5704933395) (lf 140754333843470) (lf 5704933395) (lf 5704933395)) (node (lf 1024123) (lf 140751985180704) (lf 1024123) (lf 1024123))) (node (node (lf 1204243) (lf 139646903238780) (lf 1204243) (lf 1204243)) (node (lf 6936804533563976614036) (lf 1035940071327039564) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 139652608213198) (lf 124807187660848) (lf 139652608213198) (lf 139652608213198)) (node (lf 3162395) (lf 140751985426494) (lf 3162395) (lf 3162395))) (node (node (lf 14698111123) (lf 139646433132572) (lf 14698111123) (lf 14698111123)) (node (lf 4228259873) (lf 117656066375764) (lf 4228259873) (lf 4228259873)) (node (lf 909355) (lf 1153003977374351372) (lf 909355) (lf 909355)) (lf 3391835)) (node (node (lf 15503515811) (lf 1080959575597416494) (lf 15503515811) (lf 15503515811)) (node (lf 14698537163) (lf 9372026973210245202010) (lf 14698537163) (lf 14698537163)) (node (lf 141303419347121) (lf 140751985082388) (lf 141303419347121) (lf 141303419347121)) (lf 119855827861532)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837765197128482862) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749925) (lf 1080959575597514798) (lf 15637749925) (lf 15637749925)) (node (lf 130306960629901) (lf 9371981942711529554020) (lf 130306960629901) (lf 130306960629901)) (node (lf 811059) (lf 1153018271965249562) (lf 811059) (lf 811059))) (node (node (lf 10403045515) (lf 131950321729620) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959783715618958) (lf 1035930175722389562) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564384979) (lf 124809334931478) (lf 14564384979) (lf 14564384979)) (node (lf 17249067199) (lf 846777896827027504) (lf 17249067199) (lf 17249067199))) (node (node (lf 83417800140907063963435012) (lf 1026919677798285340) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1107989974287270038) (lf 9372026965513663807564) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 134705812644037) (lf 108864268427334) (lf 134705812644037) (lf 134705812644037)) (lf 3424565)) (node (node (lf 1319055) (lf 139646433230876) (lf 1319055) (lf 1319055)) (node (lf 1026930679425286276) (lf 1080990361923141716) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941613) (lf 1153049057351761932) (lf 1941613) (lf 1941613)) (lf 3285391))) (node (node (node (lf 303109) (lf 1144009971790233646) (lf 303109) (lf 303109)) (node (lf 11879669925) (lf 1144009971320455214) (lf 11879669925) (lf 11879669925)) (node (lf 14027448463) (lf 1022395190134030348) (lf 14027448463) (lf 14027448463)) (node (lf 2007157) (lf 972868789714862112) (lf 2007157) (lf 2007157))) (node (node (lf 9961448974183116652550) (lf 126452763508832) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11289668610479358230546) (lf 1026922976333529146) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 119311374549144) (lf 1022424878290599968) (lf 119311374549144) (lf 119311374549144)) (node (lf 3547567) (lf 1153030368069730352) (lf 3547567) (lf 3547567))) (node (node (lf 14429642899) (lf 1144016568389681180) (lf 14429642899) (lf 14429642899)) (node (lf 11585104751532957909018) (lf 963883578008715342) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 131407143297191) (lf 1022431477776384068) (lf 131407143297191) (lf 131407143297191)) (lf 3195205)) (node (node (lf 6509830173) (lf 7896017207143898185774) (lf 6509830173) (lf 6509830173)) (node (lf 8486466157489704943750) (lf 1035945568885276758) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211023) (lf 7674701296663068655630) (lf 7584211023) (lf 7584211023)) (lf 3506553))) (node (node (node (lf 204805) (lf 981886982274367546) (lf 204805) (lf 204805)) (node (lf 1062952877965000844) (lf 8486466143189543338036) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 132505178595473) (lf 140754333827084) (lf 132505178595473) (lf 132505178595473)) (node (lf 8523800663) (lf 118759873576992) (lf 8523800663) (lf 8523800663))) (node (node (lf 5436088337) (lf 1080990363466727526) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447603) (lf 1144016568390189114) (lf 103916265447603) (lf 103916265447603)) (node (lf 14832845004) (lf 1044959919126413348) (lf 14832845004) (lf 14832845004)) (node (lf 3326223) (lf 140751985377336) (lf 3326223) (lf 3326223))) (node (node (lf 12416458905) (lf 1080977167783411740) (lf 12416458905) (lf 12416458905)) (node (lf 12819325103) (lf 1080977168320561230) (lf 12819325103) (lf 12819325103)) (node (lf 1080992019110461608) (lf 17181925596) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3260753)) (node (node (lf 125906229436579) (lf 927837186387722286) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638077641) (lf 1080983764853325914) (lf 15638077641) (lf 15638077641)) (node (lf 17114718383) (lf 7674638249566820237332) (lf 17114718383) (lf 17114718383)) (lf 3506559))) (node (node (node (lf 1253521) (lf 113258623828046) (lf 1253521) (lf 1253521)) (node (lf 97318524510375) (lf 7896125300132025040954) (lf 97318524510375) (lf 97318524510375)) (node (lf 14430134419) (lf 1022418280415428628) (lf 14430134419) (lf 14430134419)) (node (lf 2089211) (lf 1153018272636338212) (lf 2089211) (lf 2089211))) (node (node (lf 1812127763) (lf 927837185984806940) (lf 1812127763) (lf 1812127763)) (node (lf 9002857884217955877012) (lf 1144026463994544204) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 193520556703776) (lf 124809066709040) (lf 193520556703776) (lf 193520556703776)) (node (lf 3178785) (lf 140752253911108) (lf 3178785) (lf 3178785))) (node (node (lf 120409073868939) (lf 1080981565829988380) (lf 120409073868939) (lf 120409073868939)) (node (lf 175926021586976) (lf 1035947767908483156) (lf 175926021586976) (lf 175926021586976)) (node (lf 614443) (lf 6493974566855176880140) (lf 614443) (lf 614443)) (lf 3539291)) (node (node (lf 2751782949) (lf 8043744282121173909550) (lf 2751782949) (lf 2751782949)) (node (lf 8043708269824413548682) (lf 1035953265466703968) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132506789224625) (lf 1153009475603660822) (lf 132506789224625) (lf 132506789224625)) (lf 126452763508764)))) (node (node (node (node (lf 1597573) (lf 95666437783598) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 8486529190285791756334) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 1144039658134405220) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056437) (lf 140750106083354) (lf 2056437) (lf 2056437))) (node (node (lf 7453250302387237781643) (lf 981902375437156438) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703087) (lf 1144016568389894202) (lf 7583703087) (lf 7583703087)) (node (lf 14564384919) (lf 103364428587034) (lf 14564384919) (lf 14564384919)) (node (lf 17249059056) (lf 855787295105073200) (lf 17249059056) (lf 17249059056))) (node (node (lf 810731505810817156) (lf 98964368424988) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515577) (lf 963883575726997582) (lf 1515577) (lf 1515577)) (node (lf 9003074085041039229092) (lf 15235481788) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3391803)) (node (node (lf 1269911) (lf 125352647884828) (lf 1269911) (lf 1269911)) (node (lf 47834057990211) (lf 131949449314388) (lf 47834057990211) (lf 47834057990211)) (node (lf 8389501029) (lf 972865489971970062) (lf 8389501029) (lf 8389501029)) (lf 3457393))) (node (node (node (lf 1351813) (lf 963869285229969460) (lf 1351813) (lf 1351813)) (node (lf 11476967565) (lf 918833285667848244) (lf 11476967565) (lf 11476967565)) (node (lf 13893165199) (lf 1022407284762116108) (lf 13893165199) (lf 13893165199)) (node (lf 8121131061) (lf 7231916398394055458848) (lf 8121131061) (lf 8121131061))) (node (node (lf 11745222795) (lf 8926494816) (lf 11745222795) (lf 11745222795)) (node (lf 12148170899) (lf 102262903668794) (lf 12148170899) (lf 12148170899)) (node (lf 1558312547387064346) (lf 124809335013408) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3227913) (lf 1153049059767681072) (lf 3227913) (lf 3227913))) (node (node (lf 2214797335) (lf 981896874993221660) (lf 2214797335) (lf 2214797335)) (node (lf 105015911211163) (lf 981897976786665550) (lf 105015911211163) (lf 105015911211163)) (node (lf 1908841) (lf 124809066889286) (lf 1908841) (lf 1908841)) (lf 3342661)) (node (node (lf 10805772432) (lf 8043618181331607306286) (lf 10805772432) (lf 10805772432)) (node (lf 7047028807) (lf 1026938370838528086) (lf 7047028807) (lf 7047028807)) (node (lf 7449927727) (lf 1153049057485979662) (lf 7449927727) (lf 7449927727)) (lf 3375485))) (node (node (node (lf 598041) (lf 102263507877946) (lf 598041) (lf 598041)) (node (lf 34637904994347) (lf 981883683135504436) (lf 34637904994347) (lf 34637904994347)) (node (lf 941365585509941392) (lf 103363623280654) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577781975) (lf 972881983854592032) (lf 16577781975) (lf 16577781975))) (node (node (lf 11879456911) (lf 126452159528967) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447573) (lf 927853679867445324) (lf 103916265447573) (lf 103916265447573)) (node (lf 17114554583) (lf 103365233893414) (lf 17114554583) (lf 17114554583)) (node (lf 3277077) (lf 140750643232836) (lf 3277077) (lf 3277077))) (node (node (lf 32437539397651) (lf 117653516222492) (lf 32437539397651) (lf 32437539397651)) (node (lf 140200551866543) (lf 1144027563506466894) (lf 140200551866543) (lf 140200551866543)) (node (lf 1080992018976014504) (lf 7674485122781442850828) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3473749)) (node (node (lf 8412526037914533249156) (lf 8486430111093989425198) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107537483) (lf 8486529214475047567450) (lf 6107537483) (lf 6107537483)) (node (lf 62129454063665) (lf 1153022669609173012) (lf 62129454063665) (lf 62129454063665)) (lf 98959536390151))) (node (node (node (lf 1646745) (lf 1080977169192976462) (lf 1646745) (lf 1646745)) (node (lf 97318524477583) (lf 918836586887086138) (lf 97318524477583) (lf 97318524477583)) (node (lf 1531287650685304900) (lf 124809334915092) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1711436586065756268) (lf 7674728330355460833316) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12013707411) (lf 95663954444316) (lf 12013707411) (lf 12013707411)) (node (lf 12819308711) (lf 963882478765523020) (lf 12819308711) (lf 12819308711)) (node (lf 811075) (lf 140754334122032) (lf 811075) (lf 811075)) (node (lf 3309861) (lf 1153049061244076102) (lf 3309861) (lf 3309861))) (node (node (lf 15944730714125) (lf 119853210615836) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 1144034160575987796) (lf 13624713411) (lf 13624713411)) (node (lf 2056429) (lf 1153009474932572172) (lf 2056429) (lf 2056429)) (lf 3440993)) (node (node (lf 3288670245) (lf 8855401021365870575662) (lf 3288670245) (lf 3288670245)) (node (lf 12249124496039062568972) (lf 1144039658134208608) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8892402629997261095088) (lf 140750106050582) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 8926461980)))) (node (node (node (node (lf 1335435) (lf 981880385338818606) (lf 1335435) (lf 1335435)) (node (lf 1400995) (lf 1035923579860729902) (lf 1400995) (lf 1400995)) (node (lf 44535523106831) (lf 126452159676518) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023651) (lf 140751985131546) (lf 2023651) (lf 2023651))) (node (node (lf 9887797105876965343236) (lf 1144031962022789206) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16174686383) (lf 963872582892437562) (lf 16174686383) (lf 16174686383)) (node (lf 14430134471) (lf 1044959918455324698) (lf 14430134471) (lf 14430134471)) (node (lf 2105584) (lf 118759873708080) (lf 2105584) (lf 2105584))) (node (node (lf 98966248267908) (lf 102260219002908) (lf 98966248267908) (lf 98966248267908)) (node (lf 11511308765289616048152) (lf 1080977167783460942) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1892455) (lf 127558584074344) (lf 1892455) (lf 1892455)) (lf 3522875)) (node (node (lf 12819030159) (lf 126452159528988) (lf 12819030159) (lf 12819030159)) (node (lf 98531217821732469624815622) (lf 139646433427540) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175177933) (lf 1153012773601722382) (lf 16175177933) (lf 16175177933)) (lf 3424627))) (node (node (node (lf 319495) (lf 1080962875541815348) (lf 319495) (lf 319495)) (node (lf 12685025421) (lf 7896134304032744914996) (lf 12685025421) (lf 12685025421)) (node (lf 53331750412365) (lf 103363489062924) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852564565) (lf 1153018272367902752) (lf 7852564565) (lf 7852564565))) (node (node (lf 1140973581) (lf 1035953267547095140) (lf 1140973581) (lf 1140973581)) (node (lf 12550824099) (lf 8855473085556978401338) (lf 12550824099) (lf 12550824099)) (node (lf 14832853195) (lf 1022408385884373028) (lf 14832853195) (lf 14832853195)) (node (lf 3178765) (lf 140750106329144) (lf 3178765) (lf 3178765))) (node (node (lf 3825475609) (lf 1080976068271767580) (lf 3825475609) (lf 3825475609)) (node (lf 9224227823600260169882) (lf 113258019946574) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66528037642341) (lf 124809335406672) (lf 66528037642341) (lf 66528037642341)) (lf 3342663)) (node (node (lf 12013838499) (lf 837765196524503086) (lf 12013838499) (lf 12013838499)) (node (lf 13490512069) (lf 1035945570361720918) (lf 13490512069) (lf 13490512069)) (node (lf 16175194343) (lf 1153006176934510612) (lf 16175194343) (lf 16175194343)) (lf 3473789))) (node (node (node (lf 1187975) (lf 112159112298572) (lf 1187975) (lf 1187975)) (node (lf 34637904994319) (lf 1144013269855109172) (lf 34637904994319) (lf 34637904994319)) (node (lf 1080978823225868432) (lf 1022431474152505358) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1693419988264583272) (lf 972886381901168672) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14026940557) (lf 8926494840) (lf 14026940557) (lf 14026940557)) (node (lf 134702591025301) (lf 963882476215369804) (lf 134702591025301) (lf 134702591025301)) (node (lf 2089179) (lf 1044959919260631078) (lf 2089179) (lf 2089179)) (node (lf 3227927) (lf 17181638844) (lf 3227927) (lf 3227927))) (node (node (lf 10404224881745549475850) (lf 126450682986524) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 2089151) (lf 1026938369496236116) (lf 2089151) (lf 2089151)) (node (lf 893003) (lf 7231790286609372577804) (lf 893003) (lf 893003)) (lf 3408215)) (node (node (lf 10847144904496058220550) (lf 963865983540953134) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13758980291) (lf 1035947769384976474) (lf 13758980291) (lf 13758980291)) (node (lf 132507192074417) (lf 7674701299961603538964) (lf 132507192074417) (lf 132507192074417)) (lf 113258757996572))) (node (node (node (lf 1006739467) (lf 1144027563976278094) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221903) (lf 8486430117691059191866) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544308434414017740820) (lf 1022405086409916438) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2089087) (lf 846773498109362214) (lf 2089087) (lf 2089087))) (node (node (lf 14161207443) (lf 95665565057052) (lf 14161207443) (lf 14161207443)) (node (lf 16577405095) (lf 981896877275037772) (lf 16577405095) (lf 16577405095)) (node (lf 1859779) (lf 124809066774584) (lf 1859779) (lf 1859779)) (node (lf 3260711) (lf 1153049061915164752) (lf 3260711) (lf 3260711))) (node (node (lf 10805797015) (lf 119854821228572) (lf 10805797015) (lf 10805797015)) (node (lf 14161633475) (lf 8053850196) (lf 14161633475) (lf 14161633475)) (node (lf 1958091) (lf 1153018271025725452) (lf 1958091) (lf 1958091)) (lf 3457381)) (node (node (lf 7046832169) (lf 981880382721572910) (lf 7046832169) (lf 7046832169)) (node (lf 112713566560397) (lf 1144040757645852768) (lf 112713566560397) (lf 112713566560397)) (node (lf 974965) (lf 846764701210902554) (lf 974965) (lf 974965)) (lf 8321728519))))) (node (node (node (node (node (lf 286731) (lf 139647037456412) (lf 286731) (lf 286731)) (node (lf 15637749927) (lf 981880384600621102) (lf 15637749927) (lf 15637749927)) (node (lf 121510062301325) (lf 139646433427552) (lf 121510062301325) (lf 121510062301325)) (node (lf 974931) (lf 1153012774407028762) (lf 974931) (lf 974931))) (node (node (lf 10403029131) (lf 125353251864660) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959783715651750) (lf 981886979388637242) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12618104419007622332438) (lf 1022425977131155478) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 14093884496544902529086) (lf 1153025969352065062) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 29139004465171) (lf 98961684070428) (lf 29139004465171) (lf 29139004465171)) (node (lf 16577257623) (lf 1035940072803582028) (lf 16577257623) (lf 16577257623)) (node (lf 107598678076773038304280612) (lf 104466221916222) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309873)) (node (node (lf 12819112087) (lf 131948912312348) (lf 12819112087) (lf 12819112087)) (node (lf 97926681079912863791333380) (lf 125352379449428) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2056363) (lf 120960775716876) (lf 2056363) (lf 2056363)) (lf 3457383))) (node (node (node (lf 7158066364012550996100) (lf 95666438078510) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 9372026949020989390894) (lf 11745452171) (lf 11745452171)) (node (lf 114912858300559) (lf 1144046255204171888) (lf 114912858300559) (lf 114912858300559)) (node (lf 1859763) (lf 972867690203217952) (lf 1859763) (lf 1859763))) (node (node (lf 918813498284261508) (lf 119855693922394) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959857203) (lf 981886981401952314) (lf 3959857203) (lf 3959857203)) (node (lf 119311374549144) (lf 1022418281220735008) (lf 119311374549144) (lf 119311374549144)) (node (lf 3326211) (lf 990896383437815856) (lf 3326211) (lf 3326211))) (node (node (lf 1252047976952643590) (lf 1080966172666970140) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 34638576115739) (lf 963883576398102606) (lf 34638576115739) (lf 34638576115739)) (node (lf 135805324288199) (lf 140750239850558) (lf 135805324288199) (lf 135805324288199)) (lf 3522881)) (node (node (lf 1318945) (lf 8322482204) (lf 1318945) (lf 1318945)) (node (lf 8486430125394151096454) (lf 8855419057754612645974) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 990893082621181966) (lf 1957999) (lf 1957999)) (lf 3424633))) (node (node (node (lf 1630343) (lf 927843786745823290) (lf 1630343) (lf 1630343)) (node (lf 846773498378748044) (lf 98964100251700) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 101553310987325458780586000) (lf 124809334849548) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147495) (lf 8560118000500578123808) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473613) (lf 1144039658604183652) (lf 3288473613) (lf 3288473613)) (node (lf 11363446580124630417428) (lf 1080966173472718906) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14832845004) (lf 936838890701586468) (lf 14832845004) (lf 14832845004)) (node (lf 3244303) (lf 972886383511781432) (lf 3244303) (lf 3244303))) (node (node (lf 10805780629) (lf 981897974504865820) (lf 10805780629) (lf 10805780629)) (node (lf 8523341883) (lf 1035941172046774350) (lf 8523341883) (lf 8523341883)) (node (lf 132506789404901) (lf 17181925592) (lf 132506789404901) (lf 132506789404901)) (lf 3490127)) (node (node (lf 88255274414891845003001860) (lf 918829987938271278) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564270277) (lf 117656066654294) (lf 14564270277) (lf 14564270277)) (node (lf 16040911055) (lf 6789140490831622602772) (lf 16040911055) (lf 16040911055)) (lf 3408255))) (node (node (node (lf 1253509) (lf 1144026463994478597) (lf 1253509) (lf 1253509)) (node (lf 91277957880799342247591950) (lf 1144013269855305780) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 6107619411) (lf 1022401787740766228) (lf 6107619411) (lf 6107619411)) (node (lf 1040507) (lf 140752253616160) (lf 1040507) (lf 1040507))) (node (node (lf 1543675923) (lf 139647037456508) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 1080976068271833164) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 23623114832) (lf 138001327194160) (lf 23623114832) (lf 23623114832)) (node (lf 3195163) (lf 140752253861950) (lf 3195163) (lf 3195163))) (node (node (lf 12550627467) (lf 981902372551442460) (lf 12550627467) (lf 12550627467)) (node (lf 3825606689) (lf 1144031961552699476) (lf 3825606689) (lf 3825606689)) (node (lf 811083) (lf 846761401736445964) (lf 811083) (lf 811083)) (lf 3440987)) (node (node (lf 15503581351) (lf 95665565368366) (lf 15503581351) (lf 15503581351)) (node (lf 13893197963) (lf 119855089909850) (lf 13893197963) (lf 13893197963)) (node (lf 132507057660081) (lf 140752253517844) (lf 132507057660081) (lf 132507057660081)) (lf 125353251864604)))) (node (node (node (node (lf 1138821) (lf 918829990421299246) (lf 1138821) (lf 1138821)) (node (lf 12416589993) (lf 95665565466670) (lf 12416589993) (lf 12416589993)) (node (lf 8707854109071898132676) (lf 9372026978707803340900) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 679987) (lf 1153022670011826202) (lf 679987) (lf 679987))) (node (node (lf 13624270987) (lf 8926462036) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 1080966172667183162) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748119) (lf 1044959918186889238) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783983) (lf 7674674293757002055728) (lf 17114783983) (lf 17114783983))) (node (node (lf 83418980732527781374738436) (lf 1035926877187244060) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1107986675349635222) (lf 112158508515404) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 134705812644005) (lf 114361826566224) (lf 134705812644005) (lf 134705812644005)) (lf 3522869)) (node (node (lf 1564833) (lf 1035953265466703900) (lf 1564833) (lf 1564833)) (node (lf 1026932878448541828) (lf 126451891093588) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584194661) (lf 1153006176531857422) (lf 7584194661) (lf 7584194661)) (lf 3375473))) (node (node (node (lf 565253) (lf 1144009971319816199) (lf 565253) (lf 565253)) (node (lf 12685025451) (lf 837768492375031860) (lf 12685025451) (lf 12685025451)) (node (lf 131405666967695) (lf 1022398488668962828) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389599349) (lf 8560036935707285307424) (lf 8389599349) (lf 8389599349))) (node (node (lf 9961593089371192508422) (lf 131950321729632) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1482931) (lf 1035930175722487866) (lf 1482931) (lf 1482931)) (node (lf 14564262040) (lf 1022425977802244128) (lf 14564262040) (lf 14564262040)) (node (lf 3383707) (lf 1153035865627951152) (lf 3383707) (lf 3383707))) (node (node (lf 1761431) (lf 927853678659469340) (lf 1761431) (lf 1761431)) (node (lf 11585104751532957843482) (lf 963883578277150798) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9076870068535266394310) (lf 124809335308356) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227973)) (node (node (lf 6509830169) (lf 7600896323561772761134) (lf 6509830169) (lf 6509830169)) (node (lf 1646665) (lf 117655798022230) (lf 1646665) (lf 1646665)) (node (lf 7584210991) (lf 1153025967741452302) (lf 7584210991) (lf 7584210991)) (lf 3539321))) (node (node (node (lf 204817) (lf 1026922978548154426) (lf 204817) (lf 204817)) (node (lf 1062952877562298508) (lf 963869284625989684) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 132505178579145) (lf 1022399588314824718) (lf 132505178579145) (lf 132505178579145)) (node (lf 7986798679) (lf 120958896832544) (lf 7986798679) (lf 7986798679))) (node (node (lf 5436219409) (lf 126452763656294) (lf 5436219409) (lf 5436219409)) (node (lf 101716973740197) (lf 1144016568390221882) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832845004) (lf 140752723410980) (lf 14832845004) (lf 14832845004)) (node (lf 3178773) (lf 140752253812792) (lf 3178773) (lf 3178773))) (node (node (lf 14563942553) (lf 113257751363612) (lf 14563942553) (lf 14563942553)) (node (lf 1564859) (lf 1080977168588996686) (lf 1564859) (lf 1564859)) (node (lf 8855486620552901755048) (lf 140753059471464) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375445)) (node (node (lf 12148088997) (lf 7896134300734210031662) (lf 12148088997) (lf 12148088997)) (node (lf 15638143177) (lf 119854821277786) (lf 15638143177) (lf 15638143177)) (node (lf 16040714415) (lf 990888684977258516) (lf 16040714415) (lf 16040714415)) (lf 3539327))) (node (node (node (lf 1384593) (lf 963883578881130574) (lf 1384593) (lf 1384593)) (node (lf 105015240155307) (lf 8043699252721969889338) (lf 105015240155307) (lf 105015240155307)) (node (lf 14698569923) (lf 103364025933844) (lf 14698569923) (lf 14698569923)) (node (lf 2056411) (lf 1153022670682914852) (lf 2056411) (lf 2056411))) (node (node (lf 3422773267) (lf 95663149137948) (lf 3422773267) (lf 3422773267)) (node (lf 9002857885867424645268) (lf 8043744298613848326220) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 193520556703776) (lf 124809335144496) (lf 193520556703776) (lf 193520556703776)) (node (lf 3211553) (lf 1153035867104346182) (lf 3211553) (lf 3211553))) (node (node (lf 981886983751221386) (lf 117655797940252) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4765294659) (lf 1080983764853276756) (lf 4765294659) (lf 4765294659)) (node (lf 109412288176133264657432618) (lf 846764700271378444) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3318163)) (node (node (lf 3288670247) (lf 963865984212058158) (lf 3288670247) (lf 3288670247)) (node (lf 1679437) (lf 1080989262411497568) (lf 1679437) (lf 1679437)) (node (lf 141303419117745) (lf 846773497035620374) (lf 141303419117745) (lf 141303419117745)) (lf 126452897726492)))) (node (node (node (node (lf 1138823) (lf 963865986695086126) (lf 1138823) (lf 1138823)) (node (lf 3959808043) (lf 1026916380874407982) (lf 3959808043) (lf 3959808043)) (node (lf 8707854109071898083468) (lf 1080990362460094566) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007267) (lf 972881983451938842) (lf 2007267) (lf 2007267))) (node (node (lf 1155085) (lf 117656670634070) (lf 1155085) (lf 1155085)) (node (lf 7583703057) (lf 963872581281824826) (lf 7583703057) (lf 7583703057)) (node (lf 135804250415303) (lf 124807187480602) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105598) (lf 882808892869345328) (lf 2105598) (lf 2105598))) (node (node (lf 83572884127876) (lf 1144013269854748700) (lf 83572884127876) (lf 83572884127876)) (node (lf 3825639465) (lf 981897974504915022) (lf 3825639465) (lf 3825639465)) (node (lf 8707908163813707907236) (lf 14765490275) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3440955)) (node (node (lf 12819062927) (lf 1144039658134208540) (lf 12819062927) (lf 12819062927)) (node (lf 56630687948871) (lf 131949717749844) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693645) (lf 8560009904213916385294) (lf 7315693645) (lf 7315693645)) (lf 3482023))) (node (node (node (lf 1613957) (lf 98964972765236) (lf 1613957) (lf 1613957)) (node (lf 12684976269) (lf 7896125296833490157620) (lf 12684976269) (lf 12684976269)) (node (lf 16040714383) (lf 1022408384273760268) (lf 16040714383) (lf 16040714383)) (node (lf 8389566565) (lf 972874287273082912) (lf 8389566565) (lf 8389566565))) (node (node (lf 13892968591) (lf 9060712544) (lf 13892968591) (lf 13892968591)) (node (lf 1532083) (lf 1144016568389992506) (lf 1532083) (lf 1532083)) (node (lf 1558312547386998810) (lf 1044959918857977888) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3260681) (lf 855787295641944120) (lf 3260681) (lf 3260681))) (node (node (lf 3825410071) (lf 112156629106716) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150620029098) (lf 9371927887421373104206) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 62129454243941) (lf 1044959921408114758) (lf 62129454243941) (lf 62129454243941)) (lf 3162439)) (node (node (lf 2617548835) (lf 837765194645454894) (lf 2617548835) (lf 2617548835)) (node (lf 5436416069) (lf 1026938371106963542) (lf 5436416069) (lf 5436416069)) (node (lf 8523735119) (lf 972859992816402452) (lf 8523735119) (lf 8523735119)) (lf 3391869))) (node (node (node (lf 598057) (lf 1144016568860000314) (lf 598057) (lf 598057)) (node (lf 26941189349391) (lf 1035926877187604532) (lf 26941189349391) (lf 26941189349391)) (node (lf 8855378520966094717072) (lf 124807187382286) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2023655) (lf 990896382364074016) (lf 2023655) (lf 2023655))) (node (node (lf 14026940559) (lf 1144040758115811430) (lf 14026940559) (lf 14026940559)) (node (lf 134702859493557) (lf 8855365009061525962828) (lf 134702859493557) (lf 134702859493557)) (node (lf 1794263) (lf 1022425978204897318) (lf 1794263) (lf 1794263)) (node (lf 3293461) (lf 140750777450566) (lf 3293461) (lf 3293461))) (node (node (lf 50031738724379) (lf 119852807913500) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325179) (lf 1144027563506499662) (lf 17114325179) (lf 17114325179)) (node (lf 909421) (lf 1152999579327774732) (lf 909421) (lf 909421)) (lf 3490133)) (node (node (lf 1368103) (lf 8855364992568851546158) (lf 1368103) (lf 1368103)) (node (lf 6107553867) (lf 1026940570130219098) (lf 6107553867) (lf 6107553867)) (node (lf 13577312605488510992464) (lf 118759873478676) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 102263641554972))) (node (node (node (lf 1646761) (lf 113258624122958) (lf 1646761) (lf 1646761)) (node (lf 131403519221927) (lf 9371864826031473524794) (lf 131403519221927) (lf 131403519221927)) (node (lf 1531270608053633044) (lf 1044959918052671508) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 208915598884980) (lf 972885282657959972) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 14161191059) (lf 1026916379263352860) (lf 14161191059) (lf 14161191059)) (node (lf 12819308695) (lf 9371909871923351961676) (lf 12819308695) (lf 12819308695)) (node (lf 811043) (lf 103366441852984) (lf 811043) (lf 811043)) (node (lf 3162407) (lf 120960776274000) (lf 3162407) (lf 3162407))) (node (node (lf 18143888187405) (lf 1026940568519524380) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161584323) (lf 125351037239380) (lf 14161584323) (lf 14161584323)) (node (lf 1941707) (lf 6789140486433576091660) (lf 1941707) (lf 1941707)) (lf 3490145)) (node (node (lf 3825541157) (lf 963865985822670894) (lf 3825541157) (lf 3825541157)) (node (lf 114912724082885) (lf 1080990361923141728) (lf 114912724082885) (lf 114912724082885)) (node (lf 9445818464107209818288) (lf 990900779739562006) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 9060679708)))) (node (node (node (node (lf 1597579) (lf 95666572099630) (lf 1597579) (lf 1597579)) (node (lf 1532075) (lf 1035923580129165358) (lf 1532075) (lf 1532075)) (node (lf 12322920481182758551622) (lf 1144040757646000230) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2023635) (lf 140752253567002) (lf 2023635) (lf 2023635))) (node (node (lf 9887797112474236461060) (lf 119855693693018) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16174686377) (lf 963872583160873018) (lf 16174686377) (lf 16174686377)) (node (lf 16577650887) (lf 140754333941786) (lf 16577650887) (lf 16577650887)) (node (lf 3162371) (lf 120958896963632) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 963872580610506780) (lf 1237015) (lf 1237015)) (node (lf 12416622761) (lf 113257751412814) (lf 12416622761) (lf 12416622761)) (node (lf 57731273252903) (lf 17181409379) (lf 57731273252903) (lf 57731273252903)) (lf 3350935)) (node (node (lf 1237135) (lf 1144040757645852700) (lf 1237135) (lf 1237135)) (node (lf 127007486173379) (lf 139646433460308) (lf 127007486173379) (lf 127007486173379)) (node (lf 1974509) (lf 846773496498749454) (lf 1974509) (lf 1974509)) (lf 3539315))) (node (node (node (lf 581639) (lf 98964972961844) (lf 581639) (lf 581639)) (node (lf 15906349233) (lf 927840485727911988) (lf 15906349233) (lf 15906349233)) (node (lf 62127843434573) (lf 124807187365900) (lf 62127843434573) (lf 62127843434573)) (node (lf 7852433461) (lf 846777895753285664) (lf 7852433461) (lf 7852433461))) (node (node (lf 2214731791) (lf 1080989263820882020) (lf 2214731791) (lf 2214731791)) (node (lf 12550824083) (lf 1035930176930496570) (lf 12550824083) (lf 12550824083)) (node (lf 14832853147) (lf 1022418281489170468) (lf 14832853147) (lf 14832853147)) (node (lf 3195149) (lf 990896383974686776) (lf 3195149) (lf 3195149))) (node (node (lf 10268893333) (lf 112158239719452) (lf 10268893333) (lf 10268893333)) (node (lf 12685107381) (lf 1144027563506270286) (lf 12685107381) (lf 12685107381)) (node (lf 62129454227529) (lf 1044959922079203408) (lf 62129454227529) (lf 62129454227529)) (lf 3375437)) (node (node (lf 8338730055520019054755) (lf 9371783754641110941742) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399367) (lf 9371981935014948159574) (lf 14027399367) (lf 14027399367)) (node (lf 17114734831) (lf 846764700808249364) (lf 17114734831) (lf 17114734831)) (lf 3506557))) (node (node (node (lf 1253511) (lf 1026932874152804428) (lf 1253511) (lf 1253511)) (node (lf 34637770743823) (lf 9371972909123995729972) (lf 34637770743823) (lf 34637770743823)) (node (lf 1728595) (lf 124809066430478) (lf 1728595) (lf 1728595)) (node (lf 13872496543863466164280) (lf 972891879459389472) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11879587985) (lf 139646433427461) (lf 11879587985) (lf 11879587985)) (node (lf 103915996881045) (lf 981896874993287244) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761487) (lf 140752723427366) (lf 1761487) (lf 1761487)) (node (lf 3277079) (lf 17181671612) (lf 3277079) (lf 3277079))) (node (node (lf 10404368996933625331722) (lf 131948912214044) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 17114325167) (lf 1035945568885194836) (lf 17114325167) (lf 17114325167)) (node (lf 892971) (lf 990873291277369356) (lf 892971) (lf 892971)) (lf 3424599)) (node (node (lf 10847144907794660253702) (lf 981880382318870574) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14698520779) (lf 9371981937213971415130) (lf 14698520779) (lf 14698520779)) (node (lf 132507191877809) (lf 7674728321559367811092) (lf 132507191877809) (lf 132507191877809)) (lf 9060384796))) (node (node (node (lf 1812045835) (lf 117656670355540) (lf 1812045835) (lf 1812045835)) (node (lf 96218744414351) (lf 8855364999165921312826) (lf 96218744414351) (lf 96218744414351)) (node (lf 1531287650685190164) (lf 1022407285433204758) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 1720444884832141422) (lf 1153018272770555942) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12013756563) (lf 95665833492508) (lf 12013756563) (lf 12013756563)) (node (lf 16577405079) (lf 9371927886321861476428) (lf 16577405079) (lf 16577405079)) (node (lf 1859747) (lf 124809335210040) (lf 1859747) (lf 1859747)) (node (lf 3309863) (lf 17181671640) (lf 3309863) (lf 3309863))) (node (node (lf 10805797007) (lf 119855089664028) (lf 10805797007) (lf 10805797007)) (node (lf 1613893) (lf 8322285652) (lf 1613893) (lf 1613893)) (node (lf 1958059) (lf 1153022669072302092) (lf 1958059) (lf 1958059)) (lf 3506533)) (node (node (lf 7046897705) (lf 8412697177994545545262) (lf 7046897705) (lf 7046897705)) (node (lf 121509793849485) (lf 131949449314400) (lf 121509793849485) (lf 121509793849485)) (node (lf 958563) (lf 7231844337501482516506) (lf 958563) (lf 958563)) (lf 9060712476))))) (node (node (node (node (node (lf 548875) (lf 810743599364210734) (lf 548875) (lf 548875)) (node (lf 11879653541) (lf 9371927869829187059758) (lf 11879653541) (lf 11879653541)) (node (lf 130306155323533) (lf 139646433460320) (lf 130306155323533) (lf 130306155323533)) (node (lf 974899) (lf 846773497304055834) (lf 974899) (lf 974899))) (node (node (lf 11476770955) (lf 126450682986501) (lf 11476770955) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 102261024522298) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1540295949585793046) (lf 1022431474689376278) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 17249067255) (lf 140752253665318) (lf 17249067255) (lf 17249067255))) (node (node (lf 46731190542357) (lf 963869282075574300) (lf 46731190542357) (lf 46731190542357)) (node (lf 855785096216887446) (lf 9371981929517390020684) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 107598678076771388835266596) (lf 124807321976894) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277107)) (node (node (lf 1319063) (lf 8053850140) (lf 1319063) (lf 1319063)) (node (lf 918844288368394372) (lf 125352647884884) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1663147) (lf 140751985016844) (lf 1663147) (lf 1663147)) (lf 3359083))) (node (node (node (lf 106501) (lf 95666438111278) (lf 106501) (lf 106501)) (node (lf 12550758563) (lf 95665834098734) (lf 12550758563) (lf 12550758563)) (node (lf 14027448519) (lf 139646433460344) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 990882088712699936) (lf 1728691) (lf 1728691))) (node (node (lf 1171471) (lf 1144034161046044762) (lf 1171471) (lf 1171471)) (node (lf 3959840803) (lf 981886981670387770) (lf 3959840803) (lf 3959840803)) (node (lf 14564376728) (lf 103364831240224) (lf 14564376728) (lf 14564376728)) (node (lf 3416479) (lf 1153025970023153712) (lf 3416479) (lf 3416479))) (node (node (lf 10268893331) (lf 102262634922012) (lf 10268893331) (lf 10268893331)) (node (lf 32439015923739) (lf 8412679181188222074958) (lf 32439015923739) (lf 32439015923739)) (node (lf 135805324288167) (lf 140752723623998) (lf 135805324288167) (lf 135805324288167)) (lf 3547567)) (node (node (lf 53328528777241) (lf 139646433427484) (lf 53328528777241) (lf 53328528777241)) (node (lf 8486466154191170060422) (lf 981902374564741206) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211047) (lf 118759873429518) (lf 7584211047) (lf 7584211047)) (lf 3449251))) (node (node (node (lf 139271) (lf 102263507550266) (lf 139271) (lf 139271)) (node (lf 1062952877965000868) (lf 1144013269855010868) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 101553901283135817486237712) (lf 1044959917515800588) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147479) (lf 1153022670414479392) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957261) (lf 1144039658738401380) (lf 5435957261) (lf 5435957261)) (node (lf 11363716797751741530148) (lf 9372026955618059157562) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14832845004) (lf 124809066610724) (lf 14832845004) (lf 14832845004)) (node (lf 3260687) (lf 1153035866164822072) (lf 3260687) (lf 3260687))) (node (node (lf 12416393365) (lf 113256140750876) (lf 12416393365) (lf 12416393365)) (node (lf 8523341871) (lf 1035941172315209806) (lf 8523341871) (lf 8523341871)) (node (lf 132506789404873) (lf 127558584336488) (lf 132506789404873) (lf 132506789404873)) (lf 3211601)) (node (node (lf 10773348927599102173188) (lf 918829989817319470) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 15638012101) (lf 1144031961552978006) (lf 15638012101) (lf 15638012101)) (node (lf 16040911023) (lf 7231862348601457147924) (lf 16040911023) (lf 16040911023)) (lf 3441023))) (node (node (node (lf 1384581) (lf 1144026464464650316) (lf 1384581) (lf 1384581)) (node (lf 91277957943850287122169870) (lf 1144013269855338548) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698602707) (lf 1022405086275698708) (lf 14698602707) (lf 14698602707)) (node (lf 1007707) (lf 7674593222366639472676) (lf 1007707) (lf 1007707))) (node (node (lf 1812111379) (lf 810743593928343580) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759956) (lf 112158239785036) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 23623114784) (lf 936845486160740400) (lf 23623114784) (lf 23623114784)) (node (lf 3244315) (lf 1153049060707205182) (lf 3244315) (lf 3244315))) (node (node (lf 14698373275) (lf 1026938369496236060) (lf 14698373275) (lf 14698373275)) (node (lf 175926021652528) (lf 119853210615892) (lf 175926021652528) (lf 175926021652528)) (node (lf 811051) (lf 990876589812301836) (lf 811051) (lf 811051)) (lf 3473755)) (node (node (lf 8486285992611741450374) (lf 95665833803822) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698504387) (lf 1144034160576233562) (lf 14698504387) (lf 14698504387)) (node (lf 141303419314385) (lf 1153006177068728342) (lf 141303419314385) (lf 141303419314385)) (lf 125353386082332)))) (node (node (node (node (lf 1204357) (lf 927837189676056622) (lf 1204357) (lf 1204357)) (node (lf 15637815465) (lf 95665833902126) (lf 15637815465) (lf 15637815465)) (node (lf 8117504253868195217548) (lf 125352648048740) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 111830139851395718072385586) (lf 118759873527834) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11476885643) (lf 8926494804) (lf 11476885643) (lf 11476885643)) (node (lf 1450033) (lf 102262635135034) (lf 1450033) (lf 1450033)) (node (lf 14564384967) (lf 1022405086678351898) (lf 14564384967) (lf 14564384967)) (node (lf 9445881521099734106302) (lf 990893084902883376) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 83418980840614172431630340) (lf 1080962874132037660) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1107989974287171734) (lf 1144026463994839116) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 128108474179749) (lf 124808529936464) (lf 128108474179749) (lf 128108474179749)) (lf 3178809)) (node (node (lf 10403111055) (lf 1080989262411497500) (lf 10403111055) (lf 10403111055)) (node (lf 1026932878649892996) (lf 126452159529044) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8389533805) (lf 6493974567954688507918) (lf 8389533805) (lf 8389533805)) (lf 3408241))) (node (node (node (lf 1155205) (lf 927840488210939956) (lf 1155205) (lf 1155205)) (node (lf 11879669901) (lf 7896044232040197341236) (lf 11879669901) (lf 11879669901)) (node (lf 13893198023) (lf 1022401787203895308) (lf 13893198023) (lf 13893198023)) (node (lf 8121131109) (lf 1153012774809681952) (lf 8121131109) (lf 8121131109))) (node (node (lf 11745239183) (lf 8926462048) (lf 11745239183) (lf 11745239183)) (node (lf 12550840499) (lf 1080966172667281466) (lf 12550840499) (lf 12550840499)) (node (lf 1794139) (lf 1022431475360464928) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 140751985311792) (lf 3178761) (lf 3178761))) (node (node (lf 1253401) (lf 112155823800348) (lf 1253401) (lf 1253401)) (node (lf 11585104749883086422042) (lf 9371909873022863589454) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9076870068535266394278) (lf 1044959921273897028) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260741)) (node (node (lf 6509830161) (lf 837765193840148526) (lf 6509830161) (lf 6509830161)) (node (lf 4899528773) (lf 117656066457686) (lf 4899528773) (lf 4899528773)) (node (lf 8523735143) (lf 140751985033230) (lf 8523735143) (lf 8523735143)) (lf 3187075))) (node (node (node (lf 335889) (lf 1080966174076698682) (lf 335889) (lf 335889)) (node (lf 1062952877964951692) (lf 981883681256456244) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 132505178579089) (lf 1022405085873045518) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114783975) (lf 140750106132512) (lf 17114783975) (lf 17114783975))) (node (node (lf 9731956877) (lf 126452159528965) (lf 9731956877) (lf 9731956877)) (node (lf 103915996995733) (lf 927853679062138956) (lf 103915996995733) (lf 103915996995733)) (node (lf 1810636) (lf 1022413883576811558) (lf 1810636) (lf 1810636)) (node (lf 3195157) (lf 120959031279678) (lf 3195157) (lf 3195157))) (node (node (lf 14564139161) (lf 113258019799068) (lf 14564139161) (lf 14564139161)) (node (lf 17114325179) (lf 9372026966613175435342) (lf 17114325179) (lf 17114325179)) (node (lf 1049465172316979368) (lf 5903597691702104670220) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3391829)) (node (node (lf 15369314469) (lf 8043708253324154880046) (lf 15369314469) (lf 15369314469)) (node (lf 1663051) (lf 119855089713242) (lf 1663051) (lf 1663051)) (node (lf 9372026984762097385646) (lf 1153018271562596372) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 95666437472284))) (node (node (node (lf 1646737) (lf 113258623926350) (lf 1646737) (lf 1646737)) (node (lf 97318524510351) (lf 918836585008037946) (lf 97318524510351) (lf 97318524510351)) (node (lf 14698569875) (lf 124807187431444) (lf 14698569875) (lf 14698569875)) (node (lf 2056379) (lf 140750106165284) (lf 2056379) (lf 2056379))) (node (node (lf 10134659219) (lf 963865983540641820) (lf 10134659219) (lf 10134659219)) (node (lf 12819308723) (lf 963882476886474828) (lf 12819308723) (lf 12819308723)) (node (lf 827491) (lf 1044959919931719728) (lf 827491) (lf 827491)) (node (lf 3178789) (lf 140751985492038) (lf 3178789) (lf 3178789))) (node (node (lf 18143888236565) (lf 117656066375708) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 119854821228628) (lf 5033730115) (lf 5033730115)) (node (lf 1958125) (lf 7674566187574735667212) (lf 1958125) (lf 1958125)) (lf 3375457)) (node (node (lf 3825541159) (lf 8412679163596036030510) (lf 3825541159) (lf 3825541159)) (node (lf 44535388872717) (lf 125352379449440) (lf 44535388872717) (lf 44535388872717)) (node (lf 9445818464107210014928) (lf 1153018271696814102) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 131950321729564)))) (node (node (node (node (lf 1204359) (lf 963865986829303854) (lf 1204359) (lf 1204359)) (node (lf 3959775267) (lf 9371972905825460846638) (lf 3959775267) (lf 3959775267)) (node (lf 1695823) (lf 1080990362728530022) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 990906277566218266) (lf 2007251) (lf 2007251))) (node (node (lf 9887580933094851559428) (lf 117656670666838) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11216124826914795094032) (lf 8486466146488078221370) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311441649815) (lf 124809066528794) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249059056) (lf 891816092124102704) (lf 17249059056) (lf 17249059056))) (node (node (lf 810731505810817156) (lf 918836583665713180) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8120639541) (lf 113256140800078) (lf 8120639541) (lf 8120639541)) (node (lf 9003056068993060733092) (lf 15235514556) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3473723)) (node (node (lf 1269903) (lf 1080990361923141660) (lf 1269903) (lf 1269903)) (node (lf 98530627489893313900199942) (lf 1144046255204073556) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389501005) (lf 1153009475066789902) (lf 8389501005) (lf 8389501005)) (lf 3359091))) (node (node (node (lf 122887) (lf 1026919680013271092) (lf 122887) (lf 122887)) (node (lf 12685025445) (lf 918833286473154612) (lf 12685025445) (lf 12685025445)) (node (lf 8781587041621250719886) (lf 1022413881831981068) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389566549) (lf 990888685782564896) (lf 8389566549) (lf 8389566549))) (node (node (lf 7600842263877932630150) (lf 139646903238752) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466531) (lf 1026922977944174650) (lf 1466531) (lf 1466531)) (node (lf 12765696388194831515674) (lf 140752723378208) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293449) (lf 118759873773624) (lf 3293449) (lf 3293449))) (node (node (lf 2214797333) (lf 1026932871938015260) (lf 2214797333) (lf 2214797333)) (node (lf 9224227824150620029082) (lf 1080977167783559246) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66527500755045) (lf 140752723689542) (lf 66527500755045) (lf 66527500755045)) (lf 3211591)) (node (node (lf 3422871587) (lf 8855274920576303972398) (lf 3422871587) (lf 3422871587)) (node (lf 7047028805) (lf 8855473100950141190230) (lf 7047028805) (lf 7047028805)) (node (lf 8523735087) (lf 846761402273316884) (lf 8523735087) (lf 8523735087)) (lf 3416479))) (node (node (node (lf 79791760605869320014184452) (lf 927853682350473292) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637904994343) (lf 98964100350004) (lf 34637904994343) (lf 34637904994343)) (node (lf 1080978823360118928) (lf 1022425976594284558) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023639) (lf 1153025968949411872) (lf 2023639) (lf 2023639))) (node (node (lf 10805715085) (lf 131950321827952) (lf 10805715085) (lf 10805715085)) (node (lf 101716973625493) (lf 927853681746493516) (lf 101716973625493) (lf 101716973625493)) (node (lf 17114554575) (lf 124809066627110) (lf 17114554575) (lf 17114554575)) (node (lf 3162391) (lf 140751448539216) (lf 3162391) (lf 3162391))) (node (node (lf 50031738707987) (lf 6443139100) (lf 50031738707987) (lf 50031738707987)) (node (lf 1564847) (lf 981902372551442516) (lf 1564847) (lf 1564847)) (node (lf 893027) (lf 6051198665889813790732) (lf 893027) (lf 893027)) (lf 3539285)) (node (node (lf 10846892702916925472774) (lf 927837188803641390) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 6107521091) (lf 8855473103149164445786) (lf 6107521091) (lf 6107521091)) (node (lf 13577312605488510992432) (lf 120958896734228) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 112159246352412))) (node (node (node (lf 7379454317793767374980) (lf 113258624155726) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015240155279) (lf 927843783457488954) (lf 105015240155279) (lf 105015240155279)) (node (lf 1531287650685304852) (lf 140752723279892) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 208915598884972) (lf 140751985213476) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 10403111059) (lf 1035923578652311580) (lf 10403111059) (lf 10403111059)) (node (lf 16577454265) (lf 981896875395989580) (lf 16577454265) (lf 16577454265)) (node (lf 1876195) (lf 124807187726392) (lf 1876195) (lf 1876195)) (node (lf 3211559) (lf 140751985573968) (lf 3211559) (lf 3211559))) (node (node (lf 1279039888305635348) (lf 1035947767908483100) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13624729795) (lf 126450683084884) (lf 13624729795) (lf 13624729795)) (node (lf 1941675) (lf 1153012773467504652) (lf 1941675) (lf 1941675)) (lf 3514795)) (node (node (lf 7046766629) (lf 963865986091106350) (lf 7046766629) (lf 7046766629)) (node (lf 121510062301387) (lf 126451891093600) (lf 121510062301387) (lf 121510062301387)) (node (lf 9445818464106941382832) (lf 140752253534230) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 8321728517)))) (node (node (node (node (lf 1335443) (lf 1026916381478387758) (lf 1335443) (lf 1335443)) (node (lf 1400971) (lf 9371981913024715604014) (lf 1400971) (lf 1400971)) (node (lf 100949364581849158054887438) (lf 1144040757646032998) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2023603) (lf 6493992592248802672672) (lf 2023603) (lf 2023603))) (node (node (lf 9731940491) (lf 119855827910746) (lf 9731940491) (lf 9731940491)) (node (lf 16174686353) (lf 981886979791339578) (lf 16174686353) (lf 16174686353)) (node (lf 14430036119) (lf 1022407286104293408) (lf 14430036119) (lf 14430036119)) (node (lf 3195139) (lf 1044938479454978096) (lf 3195139) (lf 3195139))) (node (node (lf 1252013892092182534) (lf 981886979388424220) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12416622745) (lf 113258019848270) (lf 12416622745) (lf 12416622745)) (node (lf 108203214782563847118798918) (lf 17181728956) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375425)) (node (node (lf 1564823) (lf 131949449314332) (lf 1564823) (lf 1564823)) (node (lf 127008023044291) (lf 981902372954128470) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906676941) (lf 7674638246268285353998) (lf 15906676941) (lf 15906676941)) (lf 3252619))) (node (node (node (lf 1171591) (lf 98964972994612) (lf 1171591) (lf 1171591)) (node (lf 12684927117) (lf 963869282075836468) (lf 12684927117) (lf 12684927117)) (node (lf 53331750412361) (lf 1022425976460066828) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443547829) (lf 7231952427191074488352) (lf 16443547829) (lf 16443547829))) (node (node (lf 3288473615) (lf 125353252028516) (lf 3288473615) (lf 3288473615)) (node (lf 1482805) (lf 1035930177198932026) (lf 1482805) (lf 1482805)) (node (lf 14698569931) (lf 103365099675684) (lf 14698569931) (lf 14698569931)) (node (lf 3244301) (lf 1153025970560024632) (lf 3244301) (lf 3244301))) (node (node (lf 10805780631) (lf 112158508154908) (lf 10805780631) (lf 10805780631)) (node (lf 12685099188) (lf 8486529207877977800782) (lf 12685099188) (lf 12685099188)) (node (lf 66527500738633) (lf 15235514584) (lf 66527500738633) (lf 66527500738633)) (lf 3457357)) (node (node (lf 1351717) (lf 918829987132964910) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 1080981566367072342) (lf 14564270279) (lf 14564270279)) (node (lf 16175194319) (lf 972865490374623252) (lf 16175194319) (lf 16175194319)) (lf 3539325))) (node (node (node (lf 1384583) (lf 1080976069681348684) (lf 1384583) (lf 1384583)) (node (lf 34637770711055) (lf 9371981916323250487348) (lf 34637770711055) (lf 34637770711055)) (node (lf 5839167571) (lf 1044959917650018318) (lf 5839167571) (lf 5839167571)) (node (lf 1693419988264583224) (lf 990906277968871456) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 14027071633) (lf 139646903238776) (lf 14027071633) (lf 14027071633)) (node (lf 134702859460773) (lf 112156629172300) (lf 134702859460773) (lf 134702859460773)) (node (lf 2089175) (lf 1022418282294476848) (lf 2089175) (lf 2089175)) (node (lf 3293463) (lf 140753059151976) (lf 3293463) (lf 3293463))) (node (node (lf 10404369013426299748362) (lf 8053751836) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 4228325425) (lf 1080981565829988436) (lf 4228325425) (lf 4228325425)) (node (lf 909411) (lf 8559955859918876213260) (lf 909411) (lf 909411)) (lf 3473751)) (node (node (lf 11745435815) (lf 95663954755630) (lf 11745435815) (lf 11745435815)) (node (lf 13758980235) (lf 1080983765390327898) (lf 13758980235) (lf 13758980235)) (node (lf 141303419347177) (lf 990906277163565076) (lf 141303419347177) (lf 141303419347177)) (lf 117656804573212))) (node (node (node (lf 1812062219) (lf 119855693643860) (lf 1812062219) (lf 1812062219)) (node (lf 105015105872015) (lf 927843785873408058) (lf 105015105872015) (lf 105015105872015)) (node (lf 1761367) (lf 1022408384944848918) (lf 1761367) (lf 1761367)) (node (lf 14093884496544902529086) (lf 972878685722312742) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14161240211) (lf 1144009971319816220) (lf 14161240211) (lf 14161240211)) (node (lf 12013854871) (lf 112158239883340) (lf 12013854871) (lf 12013854871)) (node (lf 1876069) (lf 1044959920468590648) (lf 1876069) (lf 1876069)) (node (lf 3359023) (lf 140753059381352) (lf 3359023) (lf 3359023))) (node (node (lf 12819112091) (lf 1144034160575987740) (lf 12819112091) (lf 12819112091)) (node (lf 55531042021443) (lf 139646433230932) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859787) (lf 120958896668684) (lf 1859787) (lf 1859787)) (lf 3359079)) (node (node (lf 11342766245) (lf 8486484154289517969454) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301381) (lf 131949717749856) (lf 121510062301381) (lf 121510062301381)) (node (lf 958547) (lf 990879889286758426) (lf 958547) (lf 958547)) (lf 139646432673797))))))
set_option maxRecDepth 524288 in
private def p26435 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f0c37f502783d6336a812c26f04ee0cea80bc057202e0272811c22306960a32810c5bd0d1d357e2be82489ab700c401780351abe14046ad4e458b7614ba71fce450a0238fa80fcf2f0e3d1d863b087c30ede139239ec73d07e1407615a8308a03706ac3fc477b8f2a1dea359c79f0d66015a800d00100ad401602b900503811de63bc87a70f7109c613881e68daf1ebc36b50198f0a1d9a805c14b20151e663db87990c1d1b3e3d886cea02f40443584f6981ca048235ecf690d794056020804306211e6e3d3879b0c1d1b063d786c08ebf1934240875f0a3d404e3a390118f621af2807c19f06194036096830ca017037403b50098082010c18650078d7a1ec436c50058de21ac2801c2d3067d4006359879f0e913ffe01f828c9ffb231446380769ff7035403b4f079e0e0d9a781c14f00ed1da6325846509661da43bb87190f963c0c1964ff985363f762e082889e7704d4241446f9e1218dc79d446d9fba130c2c4846f08da087c10d80249fef0af415d83da9f6f19ac2e58fb69feb1c6c393876a9fe719ac32785c30d1d3fc62748b4396861d8210bc21703811a0e33386828ebb1e9c3ae47458eee1d127f7c0e100ed3fb6393871a8f0b1e543c24683868a1a0a3e0c7c10e2219fe332867f0c0e0ca27f5c77109cd3fa679787b29fcf175c14782849fcb11942584fe39f3616227f0c7b70ee13df62788f7c9fbf19242d7867c9fbb15fc31184c29f3b0e5428f47758eea3e727edc20d06413f6624f83109faf112421b4fd5887214cc2f746e38f5e1b8a35ac6b500ad3f4e23284829fa314a42a74fcf8b3617ba7e6c6ad0cf93f2e2d4867c8f1317042fa456d8f1215b2353c6a70f693de621e85d88ec70ad47c146ad8cce1f043e286ad0d4e1ecc3b18f790ab619da7c6c66707a6165c7c64fc9844616227e3c3db0b113f163e187609f3b199c25a84b30ac23e727e1c6650d053f061d0854a9f7f16d43414f9986d63cf63da87b70e411dd633187c10f8a1ab435387b30ec63cf2354c6a90ee93c563378f14894f0d347cc43378cde0ad41a683368947128c03984a69f7b195c096831087cb1d84356878d0bb10f861f283e1004919c633286711f023eee33286490b5e19fa291c4f10a453ee61ec8f8e948b18dc5224fb786a61a3a7dac3590d1d3ece27c84fd03cd1e1e35687870ad93ec62ce8f5d048e0a6c0f34faf8d521da27d6c5971f5719947d386711f531ecc35687610f823c8a7d3c3d50b6a19942fd85ff0cfa115c2584fa58f6e1d8a7d1c09102d20f9c0124f7b8cde0ad47bd43db87be0f6c0124fa18cfa115e22b87629f3f1e0c3e34f9d8c0a19f27cdc4fb09fa00927ccc66f056a0cea7cbc64b0cf91cfe3ca873e9f2b175c7c9c7b50f6e1e3a7c8cf050f193e3e2d18f5a9f1b1f1435387630f821ab43d986710bfe12c27c5c5a91f13199433f4f87816a088c1a882889f0b13dc2d08f5a9f07195c096830a9f033dc43e047838f4e1e0a7bfc21504c53df61ca85228ebf1e143ca875e9ef70d3419a4f798cce12c42ff867484ab15742b585d904aa108233ec6650cf91cf63b087c30e793dde0a783209eeb085414982629ee71d847b8c7c30f651c063ca87008d0b199410a834904d21a1438087950f911ad63c586b49edf0ae431480fb06153db61b883a485db00cc0ff81b903a50b8e171861905d93dae06e81b29ed31ec43764f6781ea03cc3144f65855e0cd27b1c2ad0615044e01882ad0572044a2a5c6550a953d8624584910c513d7e018814700ed14ae27c852b0b113d7610081ff048d10be2cf859b0a990dde217837707453d6e337821d0b113d660a783cd1ea53d5e2e28f5587b216227a9c043040601da7a8c0f102253d3e078814702253d3610c85a31e970f742c4449d893a126c3144f49877a109c22c4f47808a0f0403b4f43805e3d0a7a2c4f90cd6193c3144f4381e20b5c0894f41814a1c0e2d1824680030014000829703821c0c378c7b10de11cd63d787348cf31ab43d986789e7f198c38887190d5a1aa43d987691e7b12cc25a85ff1e77156c33c4f39879601da79bc5570cf21ecc35687110f2e0ca42b3860e8aaf155c2ae860f06521e6c3d387149e6b03bc08c4f3380d61292798c45f09013cbe3e1871097af3c7c2724b438f861dba22bc6a70f891146228806f08ad190660c8997035619045eb8b431e5b1f043568f2b8ede139a781c5630cfd190660c89970c821ab45dbc76f1575232e332834911952aee0d584e6919716dc10a86831e3a0cb2320c7c10ec219944658b8b08c212c4259856102a2055433e86831576190432583410cde0ad45db833b025a0c4411382231e053ca615782ea8a2313dc2884f278db61e7c3624f258cae18a2791c6650b6a0f5433e860509612d0e33284d509b22edc5a1864b0b6a19f2392c7cd06d61aae35587249e430ad43144f1f9e0a1dba78cc6770aba0ca2788c66f056a0cd2389c6651e321ab43d98f110e261a9c3e286810d0617ec2aa86729e230cac3008f109e3b1f1478dc7b70e253c6633287110f820cac30386809e2f0a941944f15856a088c19a4f1388761392788c32d0aba19ca787c6650ec21d8c35686a70f661f1433885550cf93c363238f0b8c660c5c32f4f098cce11842584f078e3e3c163e187c09e070c2c10181e68a9713e42e381e50a6115262a480750a95) (q (ReplayFast.packedGroup 6 0x18fc28850d18aca12c2867c083004928662db8a18a19b18e433950cb83a2144a56ac3d507a62b52864c6390ce9431e31686371725431635986c4a18701d403884aca183054425a44878722121a7f1c45f090505ae06b841082d305ac0b483331fc542fe7b984b4a17b1aa43d550bb83a2168428c50b98b3e0e2a85bc637216b411c7b987b0a16717342c450b188be11ca796c64b1e5a1a02857c2af0c5142b631b867521571ed42735001a002111a854c6430c5a4272853c21d1ec942960e48246a147118484850a18c6e192c84fd09709cd427678784b10ab6158484dc67321333e0433e50918c6e11bc78784b10f8a424284bc7710ede1a9c78290958ce6155433e50939e0a12c4848c5610cf91d4e1c185950c76117c23987530e9a1dec3a585030902423e29983910a5942367d784b2a1173e0433950898ea21ef2843c37107454216823843b1f3b3e743de432b8ce63fa4195507d8c6a164c7f250698c5a191c8348f0907221d9483e852ca10718bc2329078a1033e94258507f8c6e411a3aac7550f4141f639985330cb541ee18982e4a0f30e0c78b50778d4e1e8a83ac14f095941ce31785370cb941c61088550a0df11bc7f5506d8e661d92835c62d08de1e8c32f506988ca3c24833c4810eba1d92832c1f10d65418e7f284b4a0c33d9c08b505f8a6e37ee2ca8dfa9e2f3c5c3d8505d83a20b9282dc7c51f4a1ec2237cfa50d4e11ba82cc69f0d85415e09086d70d492d0e5a184e6a0ab140c23987510ef9411e2cb8672a04b3dcc33a4fb5842a3ed280bc62d2017165c7a08fe59ee619ca7dac6731fd20cb2210c3d508423c227d8c7430ecd3e7635484e49ed33c6c3c54f4188ca3cde1e984b088431d9c3a184208a9b083c2a64f1987aa12c278bc4730e561d92762c6310cb539fe06880769bf70e0c28147cd841e15423e1ce7f0a3a3b123dbc5370cb51ec61e98f088f5f009c80b446d8cda11b212ac5b904a91e9e3318f368f4b198c78c475f89e21d7a3b4c6690ed111be331846e8f3f010c7d8400183e600022acc02f1e81155e2ac85568f3b19347ce46858b6e1a123cbc4f1208d1e563358fb48f2719bc812478b8cd23c5a3bfc0391ed109c602182708eef0834805476d8cca37ea10bc02b042d1d663338fe4865b19a4196450389de140a085c0290215147e278851e838700ac0e141c5805607120e0c02b03810e1601683848137009c04d4097804e025a04cc02701310276013809c824300e4090412580720492091c0390245047e01c811e821f00a408740ab806e02aa056c0370159076601d81d883b700ec0ed41d78076075a088c0290221071e01581c683bb00ec0ee410d805204321ccc03d07310e6e01e839a872f00f41cb46818cca1a02290c4f10a411d3e3db874e8d6f1f0c35b47558f861dfa3a5c7c30eb11a863c586a08e5f1e2c39746fb8f161bea363c78b0d8d1ce63c5874a8e5b1e2c39c47278f3e1cb237cc79f0df11b6e3cf86da8da31e7c368470d8e4e1c32374c7270dd11d463bb87548e831ddc3a0456d8f2a15b239dc7950f251cce3d387a48e171e9c385472b8f4e1d4238ec71d0e651c1e38e873a8e0b1db438246fd8eda1bf2379c76d0de51a7e3d8869e8deb1ec439546e58f621b9234ec7af0d391ae63d786f48c1f1e7430746b78f2e183a155c7070555015e35c80568d631adc02b46af8d62015a352c6af00ad002e352800a8d431a8400546a38d46002a34fc69f00151c6e38d87270f9a3e227dfc6651f7d0ca63348328865719a4195432f8cd20cba33bc6630ced12d633384b48963199c25844b38cce12ca25bc667096d141627785048a0f13bc2834e858b3a3a12810c66b2041391627c8e44a07b166c81e4ff984323fe27b6c0451ed93e1e2e68f86a0a716d47cb4f658cde3d921bbc04506ed3d3e0188f4e9ea300c47a84f43828e3d0a0f3c04303cd0e9e02283a6875701141d543a5808a0e921d1c04507450ea602283a88d1f19ac347433b8cde0cea261c66d0985029601780a4837b13f40de41198062046208ac031022902de01f80b68a6313e42984f3580623cd208bc031022d046e018811a8a2713dc289451789ee145a297c4f90a5d14b627c852c83a700cc0e94389806a0e221c3c035070d0e3601a838c871700d41c5438f806a0e3a19ac66f06690ce633783388a2b13dc28a451989ee1462816c59d20593ece0218fb28d3b1a74005408d811a1622828ca2705263082827c3a709f60de4314504d8c52040482542298b0208a4113862908d311a42358024a09716042bf80931f35403e8078308a093393c75d83651d41411e2d7852084d709b41358308a08b00fc0218286a0770ad41a68fbc9d0b0a7c81d4dad9b5a096474250439c1605c46bd50418b6e16bc50e503f829a06ca6b3c16f02ea359a81ec5bf089217d281dc5bf089617d233cc6630cf140e631a8fe1842a0d2481c47b59fc21ed281cc5b71adb198c6b650378c6a164c339c6630ce539be7378dd905863aea81ac3d51e1140ce0b98c8e8dc71b8c0ad46758cc619d278bc2151e2d40c611685889ee3370c6b981731c0537ee23284b29adb19cc3e0cf710f811d0e3ca87429acb0d1c1a2880a8e231c446b681731bf51c460b781751ac919e633c8710a05f1efc3558366a05b00bc019829b04320922815c57d0be940a619f824c8dff) (ReplayFast.packedGroup 6 0x3f4286ac56f0aee0a2284cc5a10a213f461028fd0a1230dc41c5507b892e3c7e1df84a891f31bb4367810a91ef11948a948f58caa0c2a478c5a3049923be31791c082d7037c0b548ed8c863c7c27345e58bca17742c448eb81ba40fa473c465096d127647e91fb11de477c47f88fb11da1f1c399849d0ca623dc32191e323c112768ef88ff11f623b424e88f509ee48348fd88ef11ce23ac32182af0f9e1f4433790d50c521174260909091db47ec47791df11fe482c47d449d8b26477c47f88fb23f623bc47388eb0c860abc8f488f9238e19bc906920720f623dc29984f90ca616ec24e48eb8c8618fc47e88ed11ea164c85188f109a223ac8dc85b52131483619e88e791ce483447d520f9f3a46e2906d1df11fe190c8fd920d11dd482e321920aa41b0c5c8f087a11e0a482e33e85b509ba23aa24ec49d0a59481e2c9853720f5477e8ef91fba3f623fc26d84e111e223ac90388fca4131e8432f520788ca471c902d0251e3147ee8fd864b0cfa1f1435391ff11f9480e32584652139480625b8faf0f96414a8ffd0f311d947ee8e385550ac247fc47f85b511d6136447888f311f6119432584b10eca3ebc7e287330f961dbc8fd8680a3ff471c26d84e111e223ac47e91fd88ca47ba8fdc4e70bf30d8432f45f78bf215bc2fb479d89e21e72243c11d090d47d62de90fea3e73e9478c51ef8ce647b67b98f188ec31d8478c51e9a38e47b447891ef11de119447e858f23e647a447f865123e947e6323867323ef41dc32d51f5a3d223fc8f688f107aa23ac2e488fd11f647bc47786470b1e11948e386730f721d7439991530cb60e4429985390a5a23da8f9c67323e33dcc25851efa3d2137c47f51eda3d2136c47f509191e2424447651eb8a76196a8f4d1e90c8623ea8f4c5a90cfa1f1435391bd11f93d5e27c8f56a3cf13542644f218cde3c828f1c3130b5e471c8f1855d0b2623d447d831711ce0ab431f81d105ca0cf447483450cfe47963d98674a3c7471c33987b31e0a3f7a8f0d1c70cbd147e32d87550a3d477e26f88eea3bb3e242b18328a3b71ccc32f51d98e661e428ebc6530a590c9e2b383270f3147568978f88a3a71dec3b343f387e647463a0877ca39f0f1c1c751cd9e32472e7d787bd0ced1d7e1ca875ea03f407c1b351c98cd619448c151c791f618c447651c58caa18a27c8c5a90c8614ec7c88f88a0f71f243e3877b0e66141432e81bf20f546fe8df87c8a3870abc79482e5028e04528abd1570f8d470629d8502a37f1cec2eb51bd8b1e19da8ddc11d1ec53c7e78f867ca197168486550dd8cde43727c8cf910ba946e631b86728c8319045fa51b79ece46aa0e0c2c3038146d607d80f90c5146ce1ec85cd21c91b2e38386caa363171c14251af8a4a1a9220ac56f0af61042207c4150aea103a8d6c40b07fa16228d5c145022946a614090e4a34f14740ec4f558b42144a292c6d7023d12562928495074d0436073816f02191c1631f8518885f0f04294842f1eaa0e92358c7070dc10a5e3588705052d4696070845aa347101422d51a180ea01c4252510d80e24432004c11f0012075a8cfc14b036546760a69199233701bc0d950e58b4643928ccc14d0955465e03a806d08b146560778114a327037415080710365464606b903e9f2b163c7ca518f87661aca8c6c58f2199462e32a85c703ca14ba8c4c5750b0e091a203c3f9080e1622187c1f5005600e409a86b4860f0c3c30f8306a30f123c25240fd81fa18a28c2c0e50219460e1568628837706ec0e942e18416007c7b382e1230314340e9517f892a12a28bec47f094945ee0788114a2f3143c1c5517787fe0e1a8bac3a50a8a11628b9c085014945c60ed86b90ddd1b5637986d4a2df4044361511982164464090516d857200928b5c6f30dbd450e8a186c4a2d303ac0ae81210db61b9a285c50b071519fe7828f2f0cfd459e390871f1e363c1433f51658c4a186c18651638cd2457c8b0c56d0e2e1f2433f515f8c06182c8aecf891e3b3c74194515b810e036c0525159840e074a7cacf950ce5455e399865ca2ab119422f8b70a2a7191c24051518aaa3e228a7c6b70f4145363038328a29708bc208514981d6047a8a3c14705a60c828a2c07f0159450e36d811e9b8f00a4016802b1b8d450632a8530a27f16dc10a8d6ca27b06d40ed513b8356265289ccc050a6e2fca89bc06d00d60c8289ac65d20ee19d2899c35b0d2944c610a8266a25f1ccc3e3512d836a0702895c6350ce144a61c8848882f305e437487569e4b19bc15a8f24a24f052408d51259f0219da891c2b5221544867c08674a23f042488ec45f08ed39fe73f8288a237042c88cc6cf0db1445e2db8f88a22b04241645113856a0c2a888c62d0ce943f615a834f21fa43fa887c59521c1443603582a0a2170d2c111833aa2130f4c1f951078c861a02882c77309cd404e0f283108137404c04d51038b2e19da880c6050ac212c287fc651069e1a3a87ec57d067543ee2e28653074214b287cc109134543de2308643212143d62db8fc2a1e718dc33a50f186260c2a877c6510f2b172c3ca50ed856e079a875c219049543a610c8288a1cf18fc31450e584321622871c461096543861c18506a1bf074417550dd855e08a47b250db88ae12d286cc3e10b11417631f905ca1af19cc7c08680a1ab08a419c50d38b3e))) (q (q (ReplayFast.packedGroup 6 0x32c05e8e991b3a10a48ba450981c602e48d7446b88d60ebc13e8e9488d7372409880291d3609f474a84a306da0f3401c809b01c6005c007847f02421b8436c86dd0a361bd439686b5072e02e420b8077029a38c42a780c3019613fc6bc8e99070a0fb4908439b8d620e6a13ec02122f1026e2358e8b03fa3a7c94d846b1d1607f474f81f51cd207bc73d809b1bda0154028804f03d2038c0108ce319ca185c07880f505c2381c3088527238a094432b854f074e13fc284850f1d2e3a541b6811f0db21b7437a86c7070a49541f68d9d04fa4a2c125461788d63a2c0fe8e9f03ea39a40f78e7b03d2007c6718ce50c2e460495581e705723a6c7b78629255b195c2514f6f84a211ac74581ef1cf6026c6f68051009e038c6718ce50c3a03fc7b78e0704fe36748a19254a5573a6c010846b1d1607d473481fd1d3e45e474a81ef1cf614a474b836d0a36128c04d8ded00aa0144071847f0dc30e6c38386e102414aa60a6842c8c2f11ac04d82b305ce185c0808fd11d39471600f81e705724712952c50f0a9d23e647c81b09fa312f4264446b8032005c007801f0042338c672846b1cd207ac0fb8e7b1d3e0bec9548529254a11a47e890e71d364a1e0a79286a5533a5c2358e6903d639ec17d81f71d3e0ae404d8ded00aa01440f480e30032005c007801f0042338c6728e9b029e0f34950847f08d2048431486dd0a161cb474a836d0736146c2a790e7250d4a9e0b9929087170f1c1c5446b88d60bec32b8e7b03e23a7c9508e9aa54b0f041d3446b99ca338c23581e9059a3ddc74d44cd897a1332235c46b09463a6a84cd09903a54a8e20480a4a543053c94bc3cd0951049e29286cc813707a46718ce501363a2c17c82fd1cf607c40f58e9f252e39a204dc09b19c633940f781f503fa39ec7348e9f060a049a94fc3ed253b035c052412785da46d204dc0ef253a0b8c07c82e70c7e008494f8e9f22f23a5474581ef1cf6049c1808e9301360d84718409b83de39ec7e88e9703d24a6c00b800f00ee154c21680d101be17446bc8d9d1d32106c04d529da53e3a7c94e81e919c6339417c86551cf64a5c0f58e68a53b4a7474f929f83e207f473d82f91d154a760f48ce319ca4a748da863f2536153a94ec0ef01f2184417e82e6a5370f3474d529987da0fbc0528d78a52f03ec00f91b5059a4602873c2ad21cd4a561b883bb070d4a4e06383ef01314a4603e8098a51f084403b528d80f602ec056528b8106033c05242ef85ee0bbc314528984163d1a943c2110641499e0789266a31f00f48c75285801e005c03b5283801a005403b4f679ece0452166c2d9059a18a2940c06b00de12b28bec03902621a9436b917d024149fe1e48427091e0e8a93ec409070d3d3e108854e821b04dc086408985a63d3a043c0870112162293dc3c924f3050c93bc493094945e61e39178a4eb097c0555273883602b2938c36d0a3a0e62216c02f01ae01da04dc3b501820fbc03d809b088d1096212842d0b1149be1a1878a84f718b4339426f84de09ec2c4526d81ce0b0c08542ed8a1a0bb2935c6fd03b549a61d483ab00de007405b526782920452799c06f1e653ce60708f38a4b309cc0f3801b016d45de1e19176a4ab01fc05542db85b648627aec247049a03640524cf79eba09c4185476188c21d82637cc6f19ed409e92a925905cd34f609880e5023d34be30d86250312060c1884d2b9a5634bc1da8d3c997732ec8138ccaa4cb17a42a44c95826e31c261ecc9502e230f2931c033005e0932930ccf706ca338a8acc4f709fa456292fc1490959466e039919aa32b04f48ca5259a4b205147b5824aa4bb037492dc145036533060c5828c98df31bc1618cc0a4b3051406b81b29a0f338c1b18d06a4af1014052525389ee13ec9294cbb83ee07c465d4d2b87720edc6955005836a4012620c14722f5044608886ae9273030c0658c4082231b3c0884937927214dc49b5255829606cc06e80d70495494e204838ca4a330f40ba8c6ea49f005402d80a4a49b0b5c5fa524b8356265a924c4df0d31491e04180b6999f333c67781ed19b5333e0fd81f1199d48ae1df922aa48b265c6a6524380e6490a7c8c58d1f21265e27b84f9132d490e03a8320a483257c5b78155151d48760a2811a932f48744cb898d8a7214ec4c64c49847605d462446bd8d7a06c291fc3c32459483627b84f90422153c039832097eb13dc27e920c97db2fb45f5853b17e92fb629b853917d948f67978708a4770c5c8ab8fba9957140465552398266048291bc03d007232124adc95b0a6e256291ac1412467186c31184f909f6128421383a4932f13dc27c89970a6e263a918c1ab131948be27b84fd0416074a82ac59507064152916c4f709f60e2a915c4f909f6123c1d35229a022025a913c3cd1a850e261ff83c30711402630d86252011481e0189206a44b06cc038813f2447186c31284f909fa0c2c186835703cd48866658c75058633fa90fc06300ca06ca90ec4f709f2486e4c8899f0a6a266290cc1470235485e622817518e5485667f836519dd484e27b84fb078a0e2a8d1c0db2345484606d8452a41b08240e94cf1996e340c1b28cf0a4170a6c2f8520781e202147cd51fb80da06ca8f4cb3923c70f5425a51e189b62f328e3c3cb0bd647060708458a2a716a43218f88a19718fc8654fd18782) (ReplayFast.packedGroup 6 0x1efc33a48839e5e0ca2440d07b16fe2204543888314860a945be89570aba3c8419784db1e7e2d9a790c155204d2b7e0aa84b491072df483d8b7f0b262dd431f90cb03a214cc2a28b7716f618b433a86450aaa1eec3dc87850e66148432e81d50626194415682e9232a0c32440d07b16fe16f410e8b7d0b26165c5ba8adf1f0a2204441833d03a242ec1fd88f0910741ec5bf85bd16fa290c31c88810b262dd47c2859715be0f745b384f70ab619d43d98fc50ca23c8422e84b09103164c5ba8f850b2e2b7c1ee8b671102220c7fb821d0ab618fc52190c90f663f141a790c1067542e694a852ca0f741ec5bd50afa2423e2283dcb7d0aaa18b432191210cf91c6e1a281550e360cb2347c6510d1d409e26d8b669fb315542ae915c9edf10142fa4f398a9607947ec4f03868e16dc10a867f0f663e243e28f1b06523a7e30086749d3b08347814e99879617ac107855285b7051c16d4e97878e4a9216dc2db1ecd3a5603a806f05410a06112828101190e9629483a49cf7173421b4e698b3a17ca703c0db080a45ca6f6c0df207d372606a80b68123083c79c408f8122023c2c4405381b6014a6cec2b1004935e621580d508a533962df83d90b3616221f8c59707a60fc2671c66f215d2c961e883f08e6f3e4c2ec470f8526175a35ec3bd07490a2e8a280eb22850a0e145857d0505099e2d682668d63137c59246178b461032293d0b90825143e316909a8933087c049446b8b7614b2205cf0520a50c6e098918481ff0c6c292870e81fb03fc07e40fb80f603ea16cc07123f503ee05d809881f308cc2c4401f803e01c403a846a81eb06d40eb409b880e029200fc09b01c6008400f80ef1bda00e416c8e31026603d474c84991b3a02f474d840b01b635e401380fb1d2e142c91c86dd0d6a0ebc07c8e948a1711fc79940fb81ea3a6407d8e9a893303d474c80d5003e03d474c8e9b0817005c0078149049f0f2403b40f9a2ee3a7207ac2d91c62007c0778ded01ea03cc04d80e30032008420581dd1af2093c0168e950932033c07c4499803e0b6471880cb01de37b409980f11c0e038c6ce84991d2e450c2124499849e00b474a802107760e1c127802d1d2a038c04d801f01de37b416c8e31004203cc07a840b03ba149c6bc424f8042007c07980f508160b6471880cb01de37b4099824e892b0efc03b442580fe49ca205c3ad07720ec474f840b1d2d077601380cb02660772205cce319ca0ed474a84251d350b6600f82d90815109628584950c51102e92f8e9a85b301bc92d801e84fb0514095c0df0365041e35e8098803f007c74d40f9a5463a72029c4010149007e0838e9f02563a641dc80f91c62032c00f8e97077e014c6e480290136008424783a3082e09f46f680f70286381c94280b11b3a00dc862914484fb032c8ba424f8136038c0eec039235d04ae00f8e9701f7008493f401f803e3a6407d927b1bd903ee00c8dc901f238c400f8e9902560f2402981071d3e026c0718017001e338c67281dd0172030c05e80771af2047c6ce814f0dbe1b6474586fd0d9e042c1618e69048208cc212924704a2093c14080fa849f0f24203845283bb37240838e9f076600f40298f6e825705d46bc8e9d024f036c92b40fb9cf614740ee401f81f238c400f8143024e37b200fcdc9005200f40838e9f0766026c02980f91c62032c35786f50d6a1b4c0718019003e03ec94283c51d2a0db494c838509fe14040938e691bda074c07b82bf1c0e05bc0854127807a026c0838e9f0766014c6e4802901961ac207dc06f01f604ac6f640fb820e3a7c1d98dc901f238c406580290136038c8be40f980a6041c74f8dc90052026c13e8e9901f23a5c0c0818b1c0e3674060807f0836463c36280ac81f30efc0a6918680a7041c74f8dc9003e04bc0298137026204e47188ded1d363a2c07b80fb1c0e03e46bc817300fa093c74a907b1d2e0db40938e9904fb0f24287424f878a04ae09584a8824f338c67283ef25261afc393838509fe140473481d3059a126425140f99b9204c46f680f902723a2c74d81371c62014c09781071d3e006400b801f085a0efc1e283c91d2e3a5474c836d024e4a7c12787370dea0e1427f85011cd23a740e9929d08160b641199026849f49c417c8e7a824f106c0ce8d9c821f049c08541079d36041c13e8e691b920f3408792791bd9043e09880e3021e042c15f82c3250e3a2a087c6170d99041e13e8dc9021e093c0834559829a12b2293c4091d39041e08380290136038c00c80211c6205bc0ba8e071af23a7407b85271bda00e494d8e9b24fa3a542ac8e99076a1ad436e92390dc311fc251455981b610148ad8558821f09f47348dc925361b846f6810f1d3545d601c8f6f8052026c3584f478dba047a293c0b9019645cc2028e98821f04c407184ad0a4e053c36c8e8b0d9e0b0c087424fa53611ac0a68e9a848b09142bb824e8dc3005c07b8e0702de05cc7188d79027e10b2284c3cd095909f613e8ded1d36050c1e6827d24ee37b2235c4ad1d3509f6010846b1d2e09f474a8509076a3a6c93f8e988a1f053406f92848a1311ac74b8dc9026200e4014809b1d36142428746b18d4a185e36b85268a1f04c401c80290136038c007801f00423d1c0a68e310a4e1b6436e86cf0d6a143c0e982bf0352042a293c0e3023d143e0a68e310782)) (q (ReplayFast.packedGroup 6 0x19448dd4a3d89c21ee43d987331f8a1ac496e8317149e40d451e46b1973e40d435851bb8e661d748dd92dca573166c22492b8a3770c4c8dd84828d63138435847578e661d74323875697f3118427084df16762ebc81a864720ce0e441ca854b17f14d26318898912e619d43d98fc509c240d44a3534788920f6420847579fa64b743a8c11d268d1c36559903715550b263188317021211dc3ab87510e1a1eac164470982aa11843188708a68f0c4c7b153458d16068a9a1cb432069043e0728131021d4d0617282db05d54b661be902685930b2432f4709a5b21c247e284b2a67f137c22884a31de94cf6940903ea6773b649978eb8a673476494e52cb8a120f3496553378b8614b294ec29325394cd61ad8308a6630a4c99853338f52196a7fbc3171fed4cc62d685d89ecb00d401985188a273d94289507988c241e2997d24320e90f9614985ad07c90aae0b782aaa57b117c95e532d8a664b92995c21d26154ca658792cf134d4c9e0aa90e2a61315148c54297a5ca4c2423941f383e60a5a992c72b0c6e4c8e1c18472a6430f642df859b25ba4b942398477062614cc1be81031cd2104411d823905c54c7e30d82b5069a129c0b2901502c23e6a114c65704514c763d98fc5263705448715319933a1ccc8398994a2134bdc33a447b8f663f1494f84610f721cac3dd873f08f6442298bc167255d4c561ab8fe6940f281c0f28bdc9b3b36743145313823a07541884e8f9d4a3a3a988c501070935c60b98d70a61f0424420530d84464c2e0b384a6a61314cc1be8510a60f0544253530587a215b2981c5b90ad94bd68a2813b25e94c060aa92aaa5c33cbc7e2846102aa4b8297fc16f08ed14c602180450a614bf62c38248a527159440f46fb83ae1bec36e4ea5a5263a9297dc58f237123e60a892aa8e9306e418647478372079a32cc34f214d15962d08514820f01f40618171020d150e1af83651ca906de31b858f0ce60fb43d98fc51e1216b4230856b0aca0f5c1ea81b6888b039c08542ab81ce04dc47c42658e921c9c1c241b7862e18dc2c786730f721cac3dd873b0e021ecc33191fb0e1e0a4c2a186590bb211cc23b86b7070a03a437a872f05561d1c0db84450182099297cc59f0a294bde3d98fc521c53c4610e8f10a11b055484692eca5eb0ee4862441f814e107a95dd2bb04c505de1b081768d471bf435151af856e46ba979c15525d94bc61ab9012a5df0d5c7c152ed8686085419652eb8f3a307a846d08d0e314b6618b92d8a3a3474488452e9868608540aa92cf1fea0cb2973c4670c514b9631892cca5c70d5c8d852e1896e4b7e2b5832ca5bb18c470452db8b564b221f1c5cd07c6162296cc2a522294b5e1c188eea5ab02140b652d383ca0c22968c357060d0f068c583c10a954b3e0aa929ea59b191c32d42c98c0e0b22965c0710aa50bde17b82daa59310f42ea447b82e611ea963c1d506260c22962c53321954b0e0ea83130ea9476e31891daa557118495552c18aea161c12652bf806600bc12252bb83aa14ba289c7052576144a1bad0272196439c1ba92baa57b191c24152bb878e0e1a95cc3d90825437e31f90de9e97166c7a552b7867a3c5295ac34d214d4ace5e4908316214ac66eb8d7f02ea39321b9c37307d54abe10e82af067a0ce2853c33d214d4aae1ea84b69ef316ac7bc45078c760e0c283929f88c24a7a952c21d094d4a7e1e984b69ebb3d74042824c8a0f474c283529d8b5a175a7b2c1cb00493c561a58f149c6f0d447b24e098c8e197a6e6ce371b9a05bc704529b808a0e7c01252998406079a8d8c1e523614a4e1b08e36a0271954809527f8a72302a93ec461096d49ee125928b21d143e68ca8f6294c743e453152798caa173a3aac6450b4e14e429087550cb949de33384610f3149ce14d8f86a4e3190c3258b6099c70abc885816502c23e6c1a8903b1f06195c0f082d508d2338a840cf9708ca42043e243c184220f042a9526d8b3a17d2852c21b2149496e15681c9235d49660f2865523160c2429983130cb9495e29985d69ecb088c7b25247852646028fdc53b0e1d47160df91a6a37f0f742cd8168a35f08840f081bc865740dc3d98f2f1e0a18d42c9832b065a181c2b18f88a34f164c31a8504a30f190c31687210e3e45463538f0522a219ca387c5ad0e1d46161ee8f8ea17f0f4c85f9036a30316a42c691530a7646fa7f3c5c7231607942998fe691071ecc2b18882a2ff08642ce8588a2fb152c8c5917787820e8a8bac5b30a6a1c3a392c5b705261c947e1506387a6418a8afd08b1f11456e8668fe90f1510be102842e82d319bc0b440ff826a03fa114c66f0451413e022904ea28718dc858470f8b1e1c3a2b4cfb32389143e321850e83bb03ac0ee43278ad20c9a2afc55f22bd3c5e2308f16a0f318ec83c512d827249b2212c0c1084944861db9270a1cf13dc87350eb81a64962860c1f1234d07060fa81c0a1770f348bf50738c8a41ca74bc20b1d2d0e961e083a4a123082c8c0508783d644b2477c58d11dd1e762d8879c8f2f19243cb477f82621dfa138c20104e123a624e88e8a0f705148bd43bb87764242817c0cf248d409e31f90baa03f0eec8434f6d87763db27fbc2931e413cfe149902f23193c461a78f109b3b0acc6ce488191022de42c78b7c9e430d0c80f926e94870a6c87549579fda) (ReplayFast.packedGroup 6 0x1a5419f8eda84634ad411843278e664962118c89f0462041c25181b70c621a546a28d43064e0d141a38ab3136a19d43d98f052366414c53c4327836e1a5408384a30c623b8c1ab90af020e128c118889f036e1a543188ee306ae117c32189810c1e1d3497287a30f421a9c19387088e9b14cc865874d042a16dc33f87b30cea2fc429d8bfe8e9b282c29d8a088c1f041c2518231036e1a5477183570c8618c43a687090f461f1488b860e8e9b041c2518231036e1a54771835708be190c318874d0f461e843538327864e19fc33a85b7141d1d3608384a3046206dc34a8ee306ae117c318860f042a16dc33f874d08ee05bc0c68e628c1f4b9429990cb08be190c3188a0f141219d42c987b922be1cac990860e930318c44c488f3042a44fc2db85930cfe26043d0932d219522e62648efc913f041c54a8631020e0ab41188345113e19d45d7489f8c861ee43d987331e0a3eec7c48bab0b6e27b43aac35724b108c608384a3036e08c45d8416382c60402118c1b708be18c434a8c071db6350c6a286751dfa1ee4264872b0e6611cc972837d204e2fcc89c853b0a022fec6008e770b7608c20ffc1ff03cd1c2678d86a725da19d4507460f8b6e22e22e4c6751311041e26a81068acf0d5c7b1455f8cda17047a64557868a190c18b82a523b61c542ab449b8936183c3cd8fed0aaf1f1c8ee449b8ace157a1aec3130cbd041e32b81b70d2a041c2e8835d0aae0ad481d834d202a3e0c101913724863d7c2e482a1093613744e8449b8d2a126c7538293141d1726318834d056a3e0c189903b03aa1d5409684c9202629544c181091bc9155e1ae81070ba206dc2ab85c90936227455a8347136917267fb8ab28aaf041c1ae81b706ae17242ab8345113d155e1ae85568b9306dc34a86311a4a17245e78ab314b2301c152864322a649dc3e245c98c62163c2e48557836e2ad45e88a5b0e12262a24dc6310b1e172452d849b14210d7695a812d055a041c0db863106ba0d047de8f8303aa0c4c3aa8557156a2ab41a390131369155e1a083450aae22721aec4dd06b9172684591528aaf404c5fd435d836e041c1ae8bcf180e2cec2309153084347cc3e2435d8c62163c2ab82f38b52143a083c1b705e6041c0db86950b920d7415a903b069a3e0c10181e11f6610844e885bf1f7127464e88c07068e283a4e8c6310aae190c1a390a313f5155e5e89357167910862648ee483c3010c337859b0b82448c11181e102c24c7c7e3435d836e0d741e783d9113e10840db889f0d2a18c41ab8557068a301c5e8846112af47c433a4557867e3b421aec4dd036e227c1ae8421913a10842ab48b98b6a27423c5c9570f15155e3188bcf14b2301c59d8a0f08c20f5415286430b6a08542ab916288431084321868121461f144fd8f69149d10865e88a11167a296c81a8ff50f150d760db889f0b361a541ab85c105363fe410c85f52362029c1ae8439068a2f4459e8bfb0b621082083c1b7020e172431888b9256a42be5598ab5136a3f263218e878b6e0d1c8574ce38b823f2245cc2ad0cae0d5c80a889f116b338c71b489f953e2acc87b8ab4820f06dc08382f398022f2c87b8bfe820f0ab415f81b70d2a195c23f85c9025a4c9c2c1857f07be227c2648df7020e0b6c6f2877f0dbe1bcc76e82d105aa39e4314908708d23a1c0f082f3113a3b92083c12d020d227e45c88b521ee227a993c12d057e06dc34a865708fe13246a48d4b1bee4c9c16d8de50efe1b7c3798edd05a239e48438e8705e63b9444e917f8b8245fa993c12d055a041e32b830b036e1a542648ecd06320fb40c681991cca4c6c70e8edd020e08ec6c4531d878a12b298dce651d9a43fe1b28eb0913b0d141a18a108b9322dc45990f711390d766938d290b1106de26d835d0d3606dc2e4908d94b213244c483170eaf042476692191bc917260db85c90ead2cde7328de502ea36223abc659156517261ae869b21de06dc2e484611312423450745c9979e06de1ae869b0c6213240db8b370b92163c87386730f663f143ab931b21f9439e26f934a966f132434d83230eaf0cfc76e41b786ba1d5c34d86310b92163c59b81b70ce64c7487e4b378cb22a7a2e4cbcb155e43fc33a85c90f662cdc79fcfc520691d5e34d934f0f721ecc7e284c921de19441ad84df0d621d5c993449b862e3cfa0dbc35d155e43bc4da85ad0526194433586310b1e06dc3398f950f7214cc29d85390e662aac55692dd21ce4cdc24d8a949fef29645ff8ff7141d3cf679e836886bb0d749ac468f86b61a3a990c44926414d66328835b20414d5e812903486bb0d744c484df175e117c9ab82c9859229629abc4db06ba4d5c55984df175e0d545e7868709c22cec81a87570ec94d5e26d8bf989922f3c26f835b17f2128c50783431dc14d5610e833a86bb136c1ae423184623d2a8ddc45f0c8e46ea1aec63106ba28f626f8a3d0ce94d2e5278973173e117c164435d86ba132426f935526964d3a9aac4a30c622e7c54f83550cea3b843dc873325ba0c4c1b08e6126a719440c38f62a6a30cc42c4534f8c6219d21aec4c906460d7419f84df269b128c76c435d899218c426f835d264e19d49a5c7b90f663f14328835b0eae1ac2993c4a313f60d0c1ad8ee086bb137c318835d269619d43d993491f8a4c9a9a5c631173e117c32386750f72)))) (q (q (ReplayFast.packedGroup 6 0x9ae322863f0c56186430a86130c22172c87783590d362adc3dc87b30f7a1d743998fc50d523b1432f84e709ca14cc189836506c210e4185811d257a2d045c38ea31dc209ac2f1847b09892e1e24984a29683172c30c86150c2618442cd85f304d616247a583cf1e12137c5d04ab78842285631586749187274481a4421918618fc2108c13181e2e1c26d84df09c22f545da8b4108c2191c81a87510ec9230e31f842106b6304a210c63f181e2e1c00f8421142a16dc47681ab1325108631f8c0f0c862e1c46188c106ae30245da88b509ba2adc5a084d5068a2f542308420981318fc6078643170e18ac30c845f0ea21f1c7ef8c0924b2404c3d0811d0e963f8a3a8c62b0c221d7439984830ea2197a947c5b50cf9455e189830ca13f190c8ab8ad29fcb2e545cc853b170d2f5e3dd873b0e1d2b065538a91156e41e45394abf95a6110c5eb4abd8c6e190c84f4aad85263de254bc5970c0a17ec7f28f369517181479b4a7b87964a3a392c3470e49248e99b8a97157e2ab453d8ac11516248c8504aa18882163c27287b50ce529ee55f8abd0c5a4cdc54b84e109b629ec5509347a04a4ba299dc6430cf94cde26f8ac1266e4cec55e86430cfa1f147d284d5268e2a829a4cf8107414d1e81a8a8aa677137c56085b5266f137453d49238356248a802c1eb2009002636d86f900114cb603d80aaa64f0f1401a803f01a63a72990c1451ea13afe1b18ebea63f166c988c6950be13cf679e9036a60b1e8c3d58fa50e9e1aa48718d2502de139a981c4490b7e3f3a859c22321654ba62328f189fab13947ea865aa3c705548f14beb8b82086414d8beb050d438683b9036952b13dc54a4ce38cde338a31dc63b21c14b861db931087c719b41f14f4b8cda3d2a923c347248d4b3e325905ea21f18ec887527b8b364d1a905c581263d37ee31d8dfaa3e714cc29b852d183d47c629985370a5a3062229c3c908a547ae3279336a3bb10e427251db9f4a1d628ecc72b0e660a5a8d8d1b1206d475e1c18b24a39f151428a406b80d6114a8d8c53723612c9621d8b24a38b14ec86891d9238716ac22085d4a377169c2ea51b1a0ee3b1288cc0e5223145b610a83289ef316447bc4b3b967606ac4a751638ef219ca660c18d198145762ce85c12415454622085d8a27316a42ea50f78f4645443d050d98b7e4362875c5972609439e277859521b719a42db82150ad9434631791eaa17316d447644218842417a85ac62f0b2a1412857d0db20bd423e10c85c105360a12057c3cb1ff202bc229508d8a721e727c8c4431f21420e22084e4a0bf16d47c4505b8b6e16d44ec4ff7a5ae14ec9728af4852f18c414b408f811e11a2289c5990c7e144a7e3cfd922bd3e8614791c5048d3da62e391d69e9b3e0481b4ecf8cde0ce43128ce49bab19e41944d458b76262a692c6312239301e2c7867297f30abc17580f123852fce020803f03452fc63dc87b30f363f148684beba51609225d5c3cb08a52cf610a878696073fa41944af78c62417a569c6431f952ad63b68aaf88ae3e5a555c5a91f2d2a7e047816c952b13e42a48d4c852f117c14b4a798b7619544c54a5b82de378a52cc3490b6e08548ae47878b720f443c34a5587aa4c0a51ec57d049528462ce8248941707543cbc5370f2d28262ce824a93a3262c3b249c58a762faa4c5c64708be1d743998481211e4b924c4c20121d511ee25d8588820f0adc8b6401f88f61a5408384cf003e128c77e4713868a1c4a4c1c3651d5d144e7b285129303190c1d0497382de3752479c03300620baa00fc4d5003d1d5e9978eba8e9b133c76e45c989b61a5223dc4db003d0e861a391168593416c340401f859219ec00f8695074211843a6833d215242321d0c107098a0b2433d8695003e0e8452783170eae25ca1d0c33d1db90b261d082c917a218c485a8c0685931d3400f821d074211ec31882b5069e0cec0a888f308c24a7c7d787bd0cea0b242e448f38e9a11ec87345118b7614423a6c01f020e131478887088e1b0d0485343a1820e2c0c0838631160219d43d98fc507422bda23dc33d003d0e8681a84e115a5007e23d8a9f020e29bc00f870d0b6e16a42d785b5136a0e84557470d820e29bc3218fa10f610e865568a792612152c55583a121062a52358c54521f514462a290b90a2111ee00f8107098a18c41a2867b0d2a3b9423d86b107a60d141ab870d042a16dc97491630b2e2622386ca0f11e619d497087b28d630d145e78597227e0d5c4fd447b820e0d1433d8695098a3b943218631160219d43d98f0506ae3e242db89c486eb473c1c783c30bdd007e0838631003e0dd45818bd1156a301c33a87b31f8a4b3c4c54375867e194433581070c620dd49a486b115662a7c537870d1556165c1c1847a8d6319443188bf909be19d43dc87b306b63f148dd86b0803f041c262801f0e131a5476e401f803e041c262870914b20c5c99d47098c6228f200fc709055a194408384c51a2e19ac76e869b0b7a1d3475c82db1bae4d242ce89811c2206040478e4d256205b40528363053e007a4c0c17302de35fc72688b981ae467a44fc2190b3a0a6c93d474d86820c4c1b0830b030e3932384c107098a0d6c767449b82ce442a118c5bf089217ca0dbc6650935041e0db8107094608c434a932b1171183e1c8854a846308c408384a3036e) (q (ReplayFast.packedGroup 6 0x2b22341cb1918061a0c47c8b51088226043e586a909d206ac4d248f99632300c47c83270d0613445e28aab0f961aa426c908316a12c660409037064e1a0c2d487b31e0a3f7c7e1867d0c962c645dc8347078227d258cc4d511f30c9c34185a90102163412a8be523721ecc7828fc304aa0c9c7ef8bd904aa0c9c1e0834714051ec681b80808d070204610859304aa2f7c19391b90f663c143418b4b20a613545df468384aa13645ef4255864e020412a85930d062e4c5448fab177e13745a546838d060c9c12a80810b2618ac9018b611f56137458e473d967213745d64683864e09542d4846f0f8a020439e868311f11cf612a83270b5211bc3e28fc30682428c3248a890d060d1c30c8611202a1cf45dc88cd124622d450d473d878213744fa4255864e199404084ef17323084601858d0b521cf45868b1916a20f54220903521021d9c7d78bc50e861cec2b687cb083a470c12a8fdf072214cc5138f6918351cf62c6838307a61ec4221873c96330c9c61080810cf61a44257863f1632152460d853509923c0258cc5c5064e3084040858d1732118430a86130c2246cc61085a9144e41441a38fc30f921f14380873b1f4a4a7425885330ad64aea544c64b214527f61a48fc293c33efc3e28fa5260226924c0c3271f7e3f7c1a38c1b0782289a47cc5931f564ad453f48e18b523f0a46ec8f9255d1cbe8b18dfa864f02041938c23184e163446e8a2911c22b2c81b87bb0e7626043978c1d0a6a46ea397c32711ba28a41e0c63f06ae0f043974981984e020481b87b31f8a26045a98441180926065cd86150c2613645f391b3265123866138b9b0102186424d910b17ce054497b903691bb0c9c6118c270102238446e853d256a2b2a29ec2930b5a198c2c684ef0686085481b87bb0f661efc380873b0ada3cbc3558f7f22624cc494e92ed06ce0dac0f880c1083214f48a2813b21890f9633184ef14aa1eec81b4327810218ac308869b0f2a0c9c27083e516962e4c61085b388c2164c8f743e589c20204315858d07ca2dec6018b39084311848f743e581021634308879509c210845cc8a2716a211041f2903488431384040858d0c221e5481b87bb0f661cec7e28421206a275c8ba8b4506b63fca210c9e5163a11049984327864e108426bc4db17bd10868f08593206e1eec39d84db14064cc4270844116610c9e26d8be4810318fc0408421170a26441b78bee8103020431f84210c56135c4fe8b69064e26045c44327810218fc19385b313c127f6040863f09ae0c9c4f084db17120d1c040863f064e2784210862b0c8616dc8af498189c22c6433987b31f8a4ba426f8b5a8a474bb47f4827a89af18fc0408421064e278431591e51e0a135c544865913022e2226bcf2f0aaa15741a192ed0cfe2e2426d8b6902aa2562193c081084218fc31586150c260c9c5c484d70b2e2c9c5708b690cb246cc5448959163240948f144d7810218fc1938b8906b21844210862b0c32135c79c8b5b0c8e09ec83b925889af020431f8327171210843158b810ce6148c3d985610b623f1458c84df09ae2d6c3ac8b688a47020431f83271712184421083591702191431586190ce61eec3dc87850eba1ccc4fe81d50a462cfc185811d09be2d6c1ca8fd31632135c5b44b3f810218fc5c086450c560d724fec0810c7e0c9c5c490ef06b2423c34d45218f721ccc3dd87850c8a18ac30c86110a424b1c32e432786ae020431f89fd16d2108430a8327164f163c2cb821917062b84509c5c11e9527f6040863f256e2a243218357064e15742aa871b12b10c9e21080810c7e4adc54483450c8618ac30c827b0ce21ee41938b8081031084879862b0102190c210801f0f721ccc32f87b31e0a190c55e83610d0127be1a2868092eb07548ab434b86963c5416a872e81d318ac30890691316156c3dc86728103007c0748421010225d42e1863f0c22136c26f8ba113161ee487943338822133a074c63f084202044ba85c309c2137c879906f08de1dc427280cb216e18ac30887b901d2262c2208b2682d30ccc0b48f5d03923e8a4bac4210c7e26541b7801e8f834a7c7b9907e8e5f186430892d28dc70d0c34a8ed08b67190c210862b1d0d09ae2db821506921f048794081803e10843158675010209ac31f87bd0d5244ec273426b8c7e108413580810dc616cc1a3864513de1082371c62b1f92302a1ebc029005a11f2132c28f1efd03a623087b90f661cac7e284731e323c241da844707ae0992040c26b08420afc315801f0dc603a4040906f003d1b8e00f84db084218fc4ba836f835642b2074c34301d102060d581ad21e611843dc87b30e563f1423b90e31e12039c08580810dc61b32074c46f0ee2139483781ad035642dc230821521e61ee43d9872b1f8a3cbc23b84731e120ca4074810b076a0dbc369872f070909ae135801e88f7423c2ce829b03be17c42fa83cb0a9d09ae210863f04d611ec5098a170c8a16bc4fe8abd035623a223dc26b08f6191434a84210c56186487987b90f7a1ccc354865f09ce0c4c1b083571f062ade2518ee293fb0d144f7cf890bc73e04879447b8c7e302c2109231157909ae135863f156e1ecc7e284db09c22f4c81a8b3e84d7108431f864504d60d6c23d831320d6178a23dc6190c220c2c08e847b0bc7136c4fe447b88de1d6c95e84df13dd) (ReplayFast.packedGroup 6 0x18645748a9116e216541e983450d021f243e390db0e66277243cc87913a527764f383570f2e49645c74879812a190c1a286810f8e1ccc3e48785066e020427784d913ba2ba45be8b1f0b2a3e441e88b9521b6279c1ab887893bb136404a8643068a1a043e586a9003e139c0d583d7812a18ac32183450d021f1c399865f0632020476285410a6e14fc29984630f961aa43e48701066e0afc30884e509ce06bc1b283d716122c1456b8e45231616d40ea8f7f138d0f5e3e3872b0f921cfc2ca838323ae42c41eb8b4693a70cdc4948337012a2acc26c81ab21722a0219bc081066e40da4e6c0950c8618ac30c83570f2e496449149cb83ca423a19bc3371386020404a889d0c861ee43d987331e0a3f7c33e868112460d0426c86430c56186492c89e09387025432186190c22126c26c87b10f721ecc7828fdf0cfa0e842d285b513a6272c26a898b13990cde4ee89c313de025404085930c8618ac30c834d21ae3c3c84e8775068e11940a8833722160b547c189da93bb270c4f780950c8618ac1a6879716d63a1c1a589dc938727bc04a8643010218ac4f290a313fe2be41a58e87138527fe04a8643214618ac04089e50b2641fc86b87bb0f721ecc1a083470ef63c146fd867d0a6616d44eb8a0b13fe27ac87d89ce9417186471b834b05aa3e0c5d149ef8102025444e85930c8618ac30c89ef13ca428c4918a6d20fe435c3dc8341068e1ccc92c89b293df2a144f78a68913b190c44e49ef8c863eb480b90d7068a29dc26e8a8293cb3d347ef47979fbe1e5c3e349e18b6a16dc4d647978e661e0c04a80810c3218443cb92c720e5275e04a845f0ea1227681b87b31e0a27ba44cc1d503ca1e5c5c74879812a190c040862b0c3249648478a0b171d118e3218ad3225e43421ebc3d710f21abc80086cf07064c8c23e8463021521e644c90fb10f117e62dd85c7144503fe32185f91579025604a808101fe278444e48f982aa1dd244eca7f11f2025407f8081206e1ecc7828fdf1f8a186444e89d72216126c0a890e317b1275e7ef8a15143523e604a80ff010240dc3d98f0511f228544f248f9812a03fc04090370f663c147ef8251159122761a58095113a03fc04088f9206e1ecc7828fc5142a06ac85089f509ba13544eb9035140529fe04a889d01fe020447c90370f663f1454781ab21422a6c26e8a7f206a13545524ac995922a3a565c7b314533cbc782837491f3025407f8081206e1ecc78285930c5623e44bd84d9129a414c26a896c91f33eac901894d09ba25b231dc3471f7d0dd61a288f884ab192c4b641539f023f0a07fc63b134e18ec5cd8b1906ea2d4c3d98fc5206a2f9c98b8acb0c76025444e81ab0102164c5cd8b190f761cfc1ba8b5323ae2c3c12a86150f663f1481a8be70abe28a43df86ab1e5e1ee43ae82bf0c5608541a192ed1baa0da41b581530c0e07e426a80ff1fc62f1a341c6190c22393c1719195031a0c2a1bacb190f761dec12a863b012a02042c9862b0c2a184c1ba8ce50d2a11242df859d0bde40f4299822f0d06140a1bac2550b7e18ec2ce8b9b010218fc58783830d2a0dd42678eea963318ec04a8b9b010226062c991b8913b020404a8f4d113a26045584ac993ca0d2c5c64981959228544c0809515921864308834d202a2dec4578a0d151222d45d6498193022f3250ac34721e9260644e8ab116f6025404090370f761dec50a83ed04aa443c0df8980942b2bfc04a8b190f8a1a9c50a4b1984aa166c30a83dd19c62b2450683a10c9613545d64ac98c7630124c0c21d1301289e0a883cf24f927861a290370f663c1479788f99f861a042b1914c913b227404a863b0102164c6028b7b179a2a247d5873c913b025431d80810b2609543158615113a30145bd83450ce22fdc8c585330e5e157c57f489d8c76020404a85930c56301444e913f1419122698984888c7718ec47c91e093031674957833d1eb923e647c80950c76136c1b7897a91f318ec26d8b6e8c7718ec04a80810b2618ac33987b31f8a4ba447c84df16c123e631584208ed3085452a463b89c202540408b39206e1ef43548abb1299025604a8c271732300c27084db134a2f945a883f383564d0a04ac095144e0d1c31d83f28d070df493d463b812a289c60189a503563cb45e288cb02aa13545f243279a7a039488d409584aa025430a8b99256e2b24193863b0abe2f9231dcb51068a2782193c255012a4adc5648b99010213bc315844909b22f9423083d9016a39ec26e8391178a192c240875b0eba3e9493b87c721c61d6419285611f1102565868327010216545cc92b715920254277907917ca18ec26c8b508c7719942da83d122c10c9e95b88f8812b0c9c5f286190c76289c04a82d5067a2b244d28155068a1da49778bc4812b095431d8a270536184c30a917f0b8216745cc832717ca11842b5855d042602043158247049606fc04a8683161a0fe473485330962474c282468387064744887463b842a0fce95a8ac8864f084c193930b15910c9e309861504aa0854513917f07d20a6c2af859d0b82084c31f832705be2fac12480a503be079403780db0a9e39a2193c2550426085451386150b3a184c8bf8b990102157c5868383053615ac2ae9189049606fc04a83f30c7509563418327172616a412a8b6f173202042c9862b09aa49c484d48f9868a))) (q (q (ReplayFast.packedGroup 6 0x2f8a2a0c52b010209a42c98663012a14dc29d853301da13bc30885410c822e5c5f189810f761ee43d9875d1f8a40d429f8b4f23e243ec1c888f717851506299852b010209a42c9809501da18ac34a93030a811a160ea8b3516e62aa44c08a0706861eec2dc87011efd1506342801f0a8206ac4bf468596fe06ac4b14541803e06ac21089508a7f17142e38b4f144a4aac3b48151255e2b1a297d2af144e3e3a295c52f0102025429b80ed0a562fec0d5899c8a5f025404080ed0a6e14ac5c882690b2614fc5fd452b810209a42c980950a7614cc07686110a5614b42dd8b970a820254040853b01da1844299852b0a5a16ec29789a28a83300429fd0ab237114ae04a80810a7603b4295853d84d2268c2c9862b0ce61ef43548c0109ce14be04a80ed010214ec0d58c008a5718fc1dd83dd0a66184c308859b0b763914295852f229617ca297c439010209a42c980ed012a147c907801e8a3f2dfc7ce903688c72a4c29189e884d31a5404a80ed173a007c040853b184a14dc60f85bb0a6609a45f4846316aa40d483c8fc504c21dbc2cd91dd0bdd118e87d9303256509a604a80ed173a007c308808104d214ec6128537183e13541c886110b7603b45ce8095010218ac5e4864708be1204231875d0e9609843b987a10b363f52231c6470ea509a629b853b184a307c2dd91f284c303b428f8aeb012a4ad453a886510d22c440408611206e1eec3dc87b30f7e1c043ae87331e5e1aac134834106ae272410a853d06522c2c3068607055216ec2318af525ca4b74299853f0a820c64297852d03aa0e44242811f0dba1ad4148836b017a0982231c08101da147c5758b110b2618ac231426981020254076851f15d62c4481b92b514ea186430882691f063ef416a81e50dc62722134caf508be191c3dd87b90ef61d743998ff725ca4b745858533062616ec29682691ec5118e23184d515f917e604a864713ad147e040862b0a3e164c2fc84df09c2136c56d8acf23fa2b722fcc0810a3e164c2e180950c5617e426f84e1084203a456845f98c22020404a851f13021ee42e184df09b6262c576451f812a2ba430885c309b62bec26f84e115e6230c56b44798f6a40da231c4dd08422b6222bc34522bd0dfe1c1907f2112450a1a5c5370a3d09960ea826485e7164c17943378b52190c3dd87b90f661cec3998f050bae19741af915285931de483f4269823a44a207fc53b259103b604a80ed0102190c07f85b51e9a19f207fc09501da02042c982f301da020481b80950c8603b43d98f050d020d0433e85b701fe020444e8269214e26ba134c081012a03b444e87b31e0a3f7c7e287b90e6603fc164867b0c32185430989cd1386442c11181510eea09a46728b1484d30f0432040ff812a03b404085930c8618ac1348681003e46e43dc873301fd09a60408f4d01db09a43088081012a0d2c19b8345220e1f1c32187330e1a0dfc22b85b70e561f24380862b0c32196c32f853f0a820c4c18c80ed03aa403a22bc9f71316118c2fc437f812a190c19b8345220e1f1c399870d0f8a3e9439587c90e861c041a5808109de18ac30c8611025a118c32d865f0a6614fc2a08313063243ec186905b03aa03b441485f913b214b41c884d5140a118493b83d5054e0aa420e84b7084603040ac837e81db0d143428f7f006e0a444658a5901da01fc30682a706ff0dfc014802d08f10dfe357869f06fe11ca134c457012a0cdc1a291070f8e1ccc39587c90e020d2c3218081057e18ac30c861111a6233c3aa8bbb025a0d7432d865f06ae14fc2a0831306322874820830d042a0754131826905221ad435288cb14b21b4c076807f0c1a0a9c26a869d17b60dfc38d810b08f11d5622b88cf11a6025419b8345220e1f1c399875d0f921c041a586430cca0204277862b0c32184422f92e513ae4b7495e879b1e7614fc2a08357062604741548a1d20820c3408f821503aa1b7413182910d69115e04a8337068a441c3e387330c86020431587b6866f025432180810c560cdc95a89230a6e3f7c3e387330cb50cde95a833686bb18ac30c835c866f02543218457220e1f1c399870d0f921c041a582c90cf6020431586150c2226ec2db9247158a16ec6a28a9d0cb614cc297931f21f607541478a8104c6084c7a58337154d1c3631586190ea9115e1a580950c8618ac30c8341068e1c344dd925903ca152c3d08fbd07221d2c7988a9c8697025432184570d020e847ef834513ce2e3c1a58a9088af0b2422b80950cf6020430887c90e021e5c2998537171e16ec722931f03aa0a3c8c589e70b6e0d1c7bf92b515211e5e3e38733012a190c315865a88af0254040863f0c5618643088fe5172a2b4c84f92470f920c4c4f3878506ae226418443d79f8a424a19bd03508ae4a3a164d2b5066e18fc43c8ac113a621e404a83370c86020430883450d021f1c399879706ae0b241eb8b050a6e3b121ebc3370c22020404a887913a60d14321879706ae0b244e392471612085457d85b70e361a043e38d4515e613741eb801e8593190c34087c90ef61f1c96b8af705922f844ee8d4513c11e5e04a86430d021f1c3998337010218ac30c879713ae277492c89e115e60d761ae8f8293c31a043e4877b1bf60b242998ba9140a43ec87383d11665277658282c917b5274e43c8095066e190c04084ef0c56) (ReplayFast.packedGroup 6 0x3a404a808109de18ac08183190cc6164c1a990370f761ee43d987331f8a13841ad84df07ca0fcc589876923de276c302870d07b90fce074835b0632020404a8353206e1ee432384650ea10f9653b92e915050d4e07484db012a0c641a980e9010218ac30c8611162a137c1ad903716ae1ee432382e30eba1ccc32f865b16d60c4c299830b090e47aa1eecb5d0a6e16c4290435389c203a21a5c73b23f50c6607484df01d2138404a8b6305aa45543238b7101d22c7c1ad87510eca4ba2171c647072a16c41a5416982d24aba16fc1ab1e790b5626d80e88207196407440ed86a6429a074c10301da02545ce808112c640dc3d98fc505be2bac2c986190c2a184c17182d5067a2a4c0748b7302aa118c8d9835716423e0c9748b6481d3020407480ed02062e7404a862b206e1ee439984d5259a2d92171c0ed02060b7c57585a301d218ac5ce808112c640dc2c987bb0ef6140c1be91a7037e0b8c5b983dd16fe1a540d58e4f0d0605ac8cf42e381da040c16f8aeb0b4602040748b9d206e1eec3bd91a7037e1cec31f86150c260b8c5cb86930e1e3b7c76e89e90a9208642e391ad04990b8e08180ed01d202545ce808112c640dc3dd877b234e06fc16f8aeb0b2613bc30a861305c627a42e090e505364622171c66304a20b8c59085bf1f722a4c0aa846285c71da452a8a9304263dea16fc0ed020618ac04a80e916fe2e7482387b90e664b345b282df0876137459042df810203b4081851f173903fe2d580fe852b167452142618cd22cf210bc6452361040e0748095010218fc3158615042e007c14a859323721eec3dc87bd0ef61cac39986a9234e140c32d8661037e0df4302831308ee040c171826106320b7c1f28e990bb63d2c264823b081d0f9610b8095003e0a54040859323721ef435480e90f761dec31587b90e561ccc33091a70a060df432d860508ee06fc189810305c6098418c859b0d2a18543098f0107ca16241fb85ee87cb03a404a829505be085c31580810b2646e43dc87330cb61eec3bd91a7037e1984189872b0c0a11dc08182e304c2166c281837d0af617741e0c23b08210b7e04a801f052a02042c991b90f7a1aa42738217012a007c14a80810b2646e407487bb0ef618ac3dc872b0e664b9433091a70a060df432d860508ee06fc189810305c6098434a82df0c8a03b415f86190c220f041f991cd025a0f9418684d506ca1a1218cc6950b3603a431f85870632103478084391d3243fc27643198b0e1a542cd831923ba10421f9c4a313050f0609c8b2f03560d9409683271bdd0c662be859b04763dba16fd27b047640f214ac0ed012a007c14a8be901d20204315846120aa2c4410b89a909920b7c1f98b5485bf166c30a86130b7e112467282df25710a5604080ed01d2025400f8295042e18ac26a8bc925ca1ea43d187ab0f0a1d3c35490b106fa477418c85bf0b764bac5aa431987ba166c20886151e960b7e11782c98d2a17d214acb1109b216546fd838316aa1df43a08b2484d30b246fd42618102164c07480ed012a18ac3978261160e09ec32291f6842f020427482df01d203b404a8217178614ac3dd873b04d227e41ab83c1177a169c29042698b264a7210bc08109d2164c07480ed012a18ac10b8295144a09a41f2865b158e181c10a8343160609ea134c7a30d4e09a214ac6190d2603a431f835707823e0c2a482d51dbd085e0968095010213a42c980e901da0afc31586110a561eec3dc87b30ef61cec3998f2f11de141432d83e50cc200b41c0860706263d8c297834106ae07d44de882d06320ca42b182170bae1bc414a86ae8a5f03a404084e90b2614ac3dd873b253914ae3d884e985be03a40768095010218ac30c8611184a2f242c684e9159a04b42958a2b0b5a085494e834305261e443c687330dfe19844ba82628a5703b461280950c5618641ab83c11f7a3e0c9618c1e89d302040768c250b1a0b7c5e488e311ca03a42748791253a22d451544e981d2025439983e58c561864308812d069a43c433042df8102025407680e925ca1e8c35382690b1a1ea439d847f0c7e1a4425191b91dfe15241e0929d145509a681b8c2481d30254040853b01da14f40768081012a09a416f80e907ca098485f8081012a03b413482df01d20f9413090b702a24abc549815512c50f9629b8b071722118483f93250f710b7e074808104d2164c04a853701da0b7c5838bdd17222fec8dc837f0f762ef439f91d709a22d220b4c169214d0b7e34a80e90c7e18442dd85330a5a0eec04084cf1dd6140473c82df1db903a604082690b26025429b853301da14ac2a080e907ca2dcc5ee85bb0a5e46e223cc58708190f96040809501da14cc134854101d20f9429b8b910b761a542cd85ef16fe10e423c84e887cb03a40408269012a14dc076853f0b7e16ec2e08b49143e164c81b83e50f6608547e288dd124514fe04a85330a8203a41348081206e14be3de86a90d2a166c2f7801f087213b2074c52b010209a42c98663012a14dc29d853301da13bc5f18c1901d22d3c81b87bb0a5e2b1c3b4918b144914be04080950a7603b45cb852b17c614fc37186150a5d1b8e040907d04d114fe1348095010214ec0768b970a6e30642c9866309de40dc3dd87b31f8a14fa074c095010214ec07685371832171429990fb17862e5c134852b01d2)) (q (ReplayFast.packedGroup 6 0x1cf409487408e1b16042b8824905360a747d945358e1a1a4c54a84f90a691d1690a8cb48a6b1d1429d853518391d1627b84f924fe304233cc6250c2a0ba427b84f91a9a33346818c77058619e23a0c19b20951cf630d862509f213f40f381908e734984654472f8e363ecc2bc858106ae488c0c182888e37186c312871a8e1b1cbc34c84f7181a13e43868c188e5f13dc27c85488e370c240c2830c8e1b088c29b8d4c8e0715e42c08e7f1f651bfe62f8d2304be336a371d28107921162305c60b08dd1b4e98788008d0b298c5cb468387960dd233cca6514ba14dc52f463f934e265429b899c8c6315dc2be85f08c2726744d385391345182e00f8b7e8c130f247fd45b38c5a3a1a114c01f08dd080e1a687630406053c26a84df09921a5477e42038cae0d3415a84d520761d8c10183210bf2405404090dd0452129c16982bf025a137c0c084c90d2a17f46f28df7047616cc0874603835639922feceb11dca0d8c73245b38b6636222fcc34d0ec640ec1018065214e0c822eec6430c620f5c90445d788ca42a22d9ce6502ea05c46f2917b1c39169e7ef89228ac73e943538f370bfe411a2a0c5bf008a00fc1ec8fd68a7f19143db453d8b6a4cea297c5c30c9e14c219bc58f0c5a0cdc13d452b80664a22283d0590159140e052859d010d135e1b18ed0892b011424a422389ae088c26a8bde89af2e4c61085e309ae308c5df822317be414c26c8b4a89af135c111c5071846088c3e286a70a063082290d137233d147e1ea87592032084a283c99f08de141c243cfc5176d088e2438fdf06820d141a38c151586288415a818fa246088c2e381e52026063c146450789be13845df92e9169513a62db84e88a0b18f488a4191861206441864503a18e19d2211c3d525d23ec421144eda04a12d2243cfc30d023eec7df85b70c9630545a58a211f822efa237c08f1805117e1de83a68427193422f408f8426023c8f04327810219b42bf83e91b39078e0f19140811f023c558898702aa11bc7d7832688c719e4197441f8c1217f4301860b0f4d0dd627c84f70a9d084e602808f1562084c2ae8555068a19fc3d98374842730140478ab1068a301410985af17ee16dc506848717fa4c245f7863508c5084e2438bfd180a023c55884e9042615ac10a8a0d0b3a0a6c1ba87b3180a3c147c4864b175a3eec5fb85c108de1d1434a85f50872152c0f28fc107220a1c20f8b3889d335b427486011e3913a67c485fb1ad9121e602858f011e2ac42748a57231a18e43dd87b31fc21cec7828a0d043216a42c7808f090e2ac2274cc050b52163c0478ab106ea1eec3d9873b1e0a13a48658533068a4a742eb8fbb0cfe28341478bf704264b8a274c58f180a0dd43d98f050f761cec2d4808f15622fbc31a8fe1141a0864243c3451f764c545fb446f98061ef41bad0f316f50aee7d787cb0ed63fb41ba42278576089c19d4463a1163efc7e186811fbe2ce42db864b17ee28347e08bac88bf16c47be408f9806023c52b8639043a129c9858151179a19d43d98fc51e0a117c602876d1e461cf222fc4e123d1023e0b4808f17dd05a619e92af055e437c620905c811f4c5c5e6808f1806117c57f85a317fa4abc0a8833d043a19bc31a90370f761ecc0b4877b1f8a12dc2b083d516723d5c5fb85351f423e5222fc45f262e2f320b4c7b31e0a023c5fe90a7068218147c5816888bf4abc0a88c030f822dea223c085004905a632c8c04811f111c458859d067a22bc0478169179a2bfc957821d1eba07445f78151037e16542838b7a888f4abc22381671799111e2de8c050b762fdc32485bf1672429c1a092af02a2417c3e28fa525562dea047d0a7011e0d54602408f8b3a22bc458833d255e020433784470c92192c5fb8bad17f213e479281c9011d111e60190a70682111c27c84f717ee2fbc2c9912a888f429c95788b1115e46fc5e6834102a208743378ce51f1e2ce41e790ae864f438c5bd43198cda4b9a16ac60d0c0a17fc1a28fd91f8e220c3394103810200cc01882e881d302049a040959fe6408460b408181d20d6c04a8319020602042fc87b91301025604a8103003e03a427082d5012a0c64040862b088e0c9c5ed82e316650c9e081844706320254040862b08be2d1c1938537260a4b3222fc3190206117c04a864701d240d43b2835b0ea10c9e22383190206117c04a864701d2020415f862b168e14dc1ad92cd0bf21e8c3d087730e9e1d2c2738d25090606b419344478632111c08180950c2235143b2877308c640d459d84e688c7184404a83190206111c16a8d450ee6139c0d5897c888f0b5404a83190c8e040c07480810c56184434d84e10f2a11bc22384630b862742237c58d0a764714868933913b1118e5a6903517c1111e60b82e316990fce10e833d0e050f960d58e4087bb06d48b89086870300ec8024319812a040c00f8319020603a4040838107ba26043de86a909b6139c0d5896487bb0e0418c80e909b62ea21c0c4df01d10d4e2de8fce86330c6408190351f8a1dbc31580810b6603a455d84df12dd0c661a98103012a020415f862b063211843958473070211dc39990790b2640dc837846f0f6604dc3b8878f1f8a139487184b101964bfc073856102161b4c39c84470a76175c1b2866086a7040c04087650f7240d44c0831981d2138426f8b2c8207) (ReplayFast.packedGroup 6 0x8e41dd838903cd0eee92882370ea631a21c6cf271a790e2611b8295132d022e04e808b249a07766a081f7198d02763cd84f70776022c189838d088e310c434879b1a7e0e2469c80cb0e8a0f1c41483ed245a027464b81dd0eda322435f86b3232a325204ec79b1a7e0e243a2838d1886022c1898447078e20a41f688691a72032c039917b192a31c43578175202202723b6c1712521111e014802b004e24dc61643c791ba0be491b438d8f36494c69f408b8f3634fc1e3808b09ee13ec1c6840918850f1e30d85810c4a15c427c84fd078e07ec0fe81f703e2337c65e8cd1046e1db48ca8cf6878f33fc0fc81f519de332c1e3876c811721a4469879b1a7e0e243a2808b088e21a4061879b09ee13ec1c683bb07da34d401e87ae888f21a43cd817502e231d44168c9a811721a43cd808b088e05d40b88c6b105a3242223c79b1a7e0e2404588690186234c3a2844712ea33e2045c8690186009c469879b09ee13ec4c18c71245a0e341dd807307da34cc8bd918f192e1afc0b8808a930721a4469879b1a7e0e243a284471a6607f4434817501861e6c4bac03d09ee13ec1c683ed0f5d022e04c80fb00fa31740458c96926f30cc9268c3891df32640b78c7281df010407748e58192030c61b48dd807a00ec66a48d3827633ea467c1e91f6632ea465cb770a6e2dd213fc61b0c4a13e427e81e704fe0c2a463c5ed0d3522661398d2e90d31e6c44c88690f35230e1a28922916b09cc30d8625062122c60ca8310915f08447af489d85ba48ba3cbc79708dd21e62bc857110f122668cd922c910704c488c48798bde4912364c6fd0d91153627b84f90bd61532434d2131961219602e81b2888f13dc1dd40f7808203dc223482d81e248b40398114905313ec3cd84f707191f068b780968f6f00fc86747b18bda46923cdcd310f361a523d5c405099d1ea60a483c90955057e372815e8f37136c2648d2c8f2f13dc27c8bec81df03bc7cd479189ee13e449b477d8792497a045c03f0115117e27c84fb08bd111e27e84fb005e111a139c20104e63eca3bcc3c909591dbe056843b03611da607387688edb189430a823705ce45623b4c13702151d8e05e80c918a11a0e1028682878315fc2b883c08e731ce402185790b020d447ff87398c4a1ce23aac1031081022e01884fd09f6022c07880248ea705d4619475198fe323428e8c848e7b1cf465647459a820ee469c438989ee13ec1c4474182963daa39ecca10a3a32d239cc165221519e62b8858124c615e403b829f1cd219e4123472f85a64862381cd4d1a62140466646ff8e8232d20b2c16102ca3e6a19cc199067114d630d862509ee13e41e68f4f06ea01c4102900d0955083e1e6820e878f46543a743098e5e0b260ba817118c9093e2bc85710be217d4678824d84221a0a107c20f06e9075e8cf922483230c5c790413f827e14d4127819109ee13e40eb82110d06451c12685790ae20b220ebc5790ae2075c106931083af451c68d419183ae1bfc0c8853504761d4a0ebc13f0422064429a85790ae2075c3418695047617d20ebc13f032214d410885790c4a15c430a920d0d060bac11c82c8832304fc2c0857103220c2418e81d705a2092c1e3813f03220c240eb82d10dff093c68d43c789ee13e42a79265244d09369328d1e83af04fc0c88309063a093c29a857f0b0213dc2b884f9049a0924169829b03ae153c1e385e90bd6018403484110dfe1c0c1a18d2705ea186c31186250c4218540d0819920991c0e5158a17139209a44f446ff959a2ae453a82691525075e29a85810ae20644184824d027e0b4c38682bf049e311c6658cdb197631d484381b50dde1b5c35c81d70e060bd437f8d23068624ac697817519691c0e69e8c8c861304fc2c0857117ea40a20c8c13f0b0215c4905803300ca0934124833d1fb504fe09f81910d2a33c20e6c20503cd06461278535039a064429a861b0c4a08ec3868309069a1c0a397d03318cd1c6e1e683748e07189429a81910e7a040c19f413f8a6a13e427e813f0e36080414d81e6839b346c2f48d1e827f1c6c30d8625039a0c2c09f921f036601bc0368702839b0c0416c9222832314d40c89159245e1d4a0c8c0330a6a186c31281cd040e0a6c7d98191061107360e6824f1a36082c3978738839b08dc1278535039a1cbc3a281cd046e15e42b8837507960b22381d0090e360c043814679806616042b8824b039a036c03b419189f213f4138874f2012186c312861522b208dc11c82e701de066c0c8904a849f14cc29a87530cf213dc1278751118a14d468982370e7919e627b824f0a6a14cc3a8874f028619e43aa829f1ff91d562bc857107921a542f74679853a14d2127c5350eaa0a7427c85350a661d443b1875520121d3c3b485790ae21a542f786791a86038409e824e8ed308dc34a8d1e8e7b402430d862505360a7411d8fb30e7a0c223aac7550a691d8e46a853711bd1d5629987538ae215e498847518a6615c429a857926221a543a885350a6615c42bc85ef1a3e08dc6668501247e34c23a8c5350a6615c42bc86950bde083427b84f909fa302c3a88d370a3a33748ae81e68ea313dc46388c501c2083430d86250c4213e430a83bd1ffa3a7491a904e8e9f186c31284f909fa0c2c13891648e8332ac64f473d8c361604312857104921c3414d829d061a))))) (q (q (q (ReplayFast.packedGroup 6 0x2224321923a835320c431c86b1211606a2358c02f006a49ec1348649102621ac444915b1f5613e42dd8847230a21fa2fcc047084200cc01a859d0e0a117c19e85f90b2622122fcc2691026221481c884689d308542744557a2be211c32585f910f91086023888a865718dc210426b8b321af20d4c269005e00d488b8f89101a16d493d880e808f1bbc3588269008e20941358850808f190c1348d650c6e00c40178033006a461c3b1880b0aae0b540db88070546040c81383130f9e207c1b482df065606a4155804702e21e4e2998d5b1aad1d8e32182691aca178c88b46b18d621d4e19e845e8d6300bc01a8753068e43cc3dd87b30ef63c1488b8fbb0c8623343b1864b10ea225493d90fb0d6221842998dfb117d1d8e82987558bf222523a9c269104a201c18b8755101e178c3a9475584d200bc01a927b101a41fc3dc873325ba1d423a9c26920a61d462fc88148ddf09a441190f30f663c141d0864304451af60198035239d19967e585dd9f02301a2b2c033006a167c28c44719e0e3f0a160c5990a2909a62b286bd0ea2019c034902d0ea60b042d185a110be1bbc2a982690a6e462c46442c1a05a1d4c2ee867b0d7a1a4c2b287510c5a190c332806700d20b043778553206e1ecc782918b1fbe2322160c065006200cc01a80670a2a409c299832110760c5c6e9865d1a023b0c73682c108e11d4e2ee86bd0ea216a4287c58f0a1d15963a886bd0bba00cc01a902d11160cdc299853b0aca22123a8c6bd111a18dc81682230b1e19cc35e902d0446163c2ee85a904321eec3d9873b1e0a3f7c47088cd06823f9a35ec7510bba00bc019803511b6218c10c902d11e2168c12488d7051e1af441f9027067a2304429834523011af62ee867b205a1a4c46d806500ce0afc35e47518bba236c4478229157e40b446b474587de3b1a39ec8c10a76235a1e9c3d321011c1e01c90568df718b408183130cea1ee43d987331f8a3c6470488928ddf40b445e46d583563fc497446d38b16164c2c78f65117919862cb90628c1f37046b88dfe8bbb183c09f889111be177415f86610626238c87987b90f661ccc7e292dd11361284453903509ba21ea2eec5dd00ce019430788df10821af6190831700ca01a42568eca8d6f35646de81711b6d198642082ad0ea90ef615183bc8c1f43bc2eed02d0d3511c63d084710d6d153631691f88a4b237c44880650062019c034884106421b4c18b85f90952374227dc07b01761f0499644c3a0ee1982250c65701020ab418c445f81020ab447943bd854a1d521c5c043007e161c2bd828c83ef058415e910a8383070436a912c8173449c0408f66815302e44958927015224740fb89190102240448d84d1123e118418b85dc8153249c05c892b01022404054891a83ef249c05c892b01022404321853d0f8e058e3998f0a8173246c04089010c5624a40b190f312321ee43998927062e4b7432f8661123a191429980b882c743cc3d98fc5206a136c48f40b9a1f6248a054c643062e4b743d08f050e960e847ef8f3111d2183c491400b8106002c63d81f70172022c1be857f0ae2058c64380c1189a4a2c20681b3028a02a20b1c1f70f56322c005c0b903ae002a054c05d0c4a00bc31180a10992058c7cd40478c8618dc87b865c801707dc04186230c4a1af464780eb09f6020c35e8c8f01d614940418c8f03ee00bc05c84a1189e02fc03f8ca30472153464f80470016011422f83bd09860e2a023c4fd094213e413881a28017022c0418cad06da32d4023804f005a328439e81b500161a7c38386f7224202a40ec46bd810607dc37786bd195d1bbe04180c1019a313c651819511691af67038cb28a4b020c0fb8019024e32ca27dccaf018203346278ca3094208e408084fb0106327c1398ca1009a0afc84385250ddd13ee90c874e894300bc27e84fb0f6d07de0fb84a1018a02ec62880830316328a250c74f03ee02ec04180b9094209cc8cf8c4e89431d3c35e86fb03ee02ec04180b9196212846978c60894308342bc85810bda3304150438b8c36188c1c584a08df707dc37d80c7010632bc06288eb19d11bee05c903f079207dc06280bb010602e46278ca3085611642f68cb68d7b07dc06280bb018e020c6578c5b113233a21c5c3bd246507de0418c31017206cc0a68c428107020c06186bd127202f461581f704e630d42a68c47071630fc28e86fb007e02e462183c909850e6e1cd877e8df7022c27b84f9006622ec2808c328d7b020c06180bd033a30aa041c1f70196020c11d8d0e8d6706d4027926a8107020c0fb80bd04763152213c4270d79130e74e874e871710a435e40838106186c07b81f70c4a09cc4584083807e00bc0418f9b03ee09cc2a68239008e02e4312838b085602dc12887930df61af409480e3011615fc31184f918f231f463f8c850ea2049c0da836d2182248c26186b30ded1af627c84fb0d791bee0fb854d0476346a359c08b005a13dc27c81b50a021a7c0ac8bd28a9b0f2c2a6438b83ee020c01f802f1f3608e407181270715111e1b683968777013408f438b83ee09cc026804f0172332466c81b5085602dc12883898df6047a0fbc0c901961d8c4728ce90106049c67641dd87621ad204ec3b30d69022e3cd92130f3613dc27d838b10d213e427e809d03d2022c6a081dd03f607dc0f88ceb19ae) (q (ReplayFast.packedGroup 6 0x203431c85ab0a260cfc1ae425d9b663b9c12f8e8884a70b1c1348253101e004c43985ad10ee165c135918d05261eec39d85d9088621ba129c2690026094c411843d0b56209c2cb83d100c601a416383ed08aa0b0413580110066019c17983770f761d0c39d841d0baa0e44299825d23d6079c410851d1ccd0bce01a826b006639cc0188ddd05860bcc76043778b2e433212ec269006600d429985012525094e1bb801304a610ec456425380260ddc46b859704d618e433185b900c601a416383ed08aa0b040068269016e019c12e8c59208e1eec3d990eb04c20a844278d9f069e094c6d5425d86ee004c46b859704d618e4331806300d20b1c1f68455074e096c12e83e50f0e1ecc33943e5802609a403180670542339a1d3c01311ae165c0318069058e0fb422a82c104d60194018802f22b6213c1aa87ef1b06376c0ba81b31ca10dde031806900260b1c1f684550582003413480b7006610f41bb8cc3198a36641d3835b1ce10e9e2c8825b04ba3de43c3878c86ef004c1bb826900c600c403382a10526372a1bbc26b002609a4031806705860bcc15082931d190bce032806706410b1e27082c1808e004c46c88e304d220ac135918d0f663cbc93782f284d7011c42084e1002620ec1348807107e163c417883508824cc43c786a725f620c2009c01304d620f2148c33f257d09ae009883f0c5a09ac023884105821ee439982908583004c33a883e85234b3426f883284d7004c41e80130a660b0441b8047108214dc1d188388027011c134806500c6019c03480131056238c135853305823ff481b87b31e5e49bc148426b808e238c46f83170c720ddc462826b058d0dde02388e3062e18e4134882b206e1ee43d987331e5e1974937864710aa080c44d42c7808e237c47188d50c8a44d2160c033006a0b02009c033006a0e9c160806700ca0c841638013074e0ddc008826903ce209445f859307ca21441a1915a87cb19441a7901c86ef09a441285bd00d213e4135864f0a5a22fc81b87b31e5e49bc428859d1eb60d3c15a8377093e0c2a1d3c26900ce019419082c7002620940178033074e22fc81b87b30b3a3cbc9378851043a47d42f48248874f09a40088033006a019c29d40138c720c5c0098593206e1ee439983a70a661974302864709c2137c26d886d239a224a1d3c317002640dc3dc873320e60c5c0328069074622ac26f84ab243e0f943f54013806600d426182c109860c5c13480650022004c03380690746079c45d84df074e12ac3e18ec889870c5c261802f006a166c2cc85df0bc2217476187451af9130e31c83170a66130c442826b04d20044019803500ce01a40f3854f0a4a1462261c4c321e50b1e0338065064209a40088033006a0b1c460853b8b3209ac28c81e70a4b184429242c791b618cc18b8269104e019c0328321058e14ec429926f0e2a1ccc83988d1074614cc96684df112d0e8e32785bd002601a429684df074514ee2ce802f006600d410e82490ff247d42f488b3243e06ac71f42c78b3a09a44138065006200bc0198dc51aea0b1c429821d04921fe40ba8f6b1c410b1e152926f247a0b1a292c61926690e8e27083a28a2f0ad4188432d81024722179c0470523149442a41918a763aca023c0470322235c1798293065a145c02388db00ca019c95f829110a60cf441f8321062e3a4228bc19104d2018c03382a0884300cc01a8f650a2e162c92b432d832219ec34942ab854a29620c8c2f3008e0aac46d92bf0b3a0a3c931845f043a20fc0c888528557011c46d859d05e6011c01780330c860a44429821d067a092441f834707420a3c18b8f068523190c17985b7008e00c40178033006a0d2410a8a590cfe459c88b860105460a943d087c5107e3c6c8138103065a23043fc831306ce0da432e8291035605c4155879285e7011c1348826808f011c2e884210a260bca28ac033006a4be21aec5a30b1e00bc0198035048a4b04147841108721cdc60342f38bf210842ee80470b1e16a41348033006a204c2d182f3103e15948138515104a201c2998643231a457c3dc83410e660d72179c269008e0bcc412435d86ba4b9440a45dd8c5618dc31a85651109144e1348063005e00cc03385a3043a0a8412444218a260d1c02386b1084222342abc5dd22a510862ab86bd0841155e35880470b1e16a42ab88608d7b011c83f87b31e0a454c7c5864b0ea91ac631686371119144e210804704d22034409907f0f663c142898f8b0c961d42289c4210682429c13488250c86201c406881320fe058e0b187b8884309a4289880d1aca011c134881320fe1ecc78284208a27011c2c784e90a260d1c023884720fe1ecc78287bb0e7618dc2c786711f16248c325884905261c3c7bc853321f621122fcc0470b1e16a413484e9108e214431b8d650aaf190c8af4513808e163c42184e9869213a2210d1531049016602c800f001a004c2894047806200cc2108081008e06a619e8f28808f108401a90270352165c1348047101621342db83470c6a457c3218850808f06a42cb804704d235942748812884306a42cb8047084217e4358913f008e1ac42fc85b7084206a42cb85568d6318e441845f9808e09a44094421808e1ac20d4c0470bf2108442c81a90d6309a41a388128353167401980350352164c4188639110a145435e888d0a66) (ReplayFast.packedGroup 6 0x251a211c3950845127e941928502d90eee78d8fa502aa2b7c259856b077512562ad85ff096111c60aa92df15bd0c9e1f38326851f0a3c238448788821b52074c0e9010201c41048f6705cd11f6395910488eb165c8e58f4082530794094446d8b5e16a450c4401841a0824122438788020e1a20fc0db0466026e043809a8833031c953439d81d605721c4c6490c96190c20c41778a0a04240bb40ab8cee19d42aa85fb1f99002620f86811f863ebc8804005855a0b92001c1ed00121b140558003000a0e22094c5c522820e7405a8357051a08941108107004a04a4978441f8f963f0c2db86810c963efc8838fbb083e1f2c34086051f86158424384b0883f26644a6896d1f8223ea20cc2031771098e1a1826286d73c9c946436780761a8c07a4263883e0854331858f0b5a0a4c33b87bb0f661efc380873b0ada3cbc355826704c64cc494e92ed06d60d9c060841903e24bd2234c58f224a2aaa0bcc3451f121f1478d86a70cea18043d2402f82f2221c0168029005d05e645487e9004e00a40bc43bb8c1a0cba0bcc1ab02f103be07586c10dae0eec92a400d801a03ba22fc00d0c111156006873882cb00340b24327801a0c9a223c00d092910d600690d8820f003408341e1801a0782218c00d24151086006929a883b003474e4091801a02421f9c00d08d10f96006904c87c300343bb43dd801a11b21edc00d07c10f4600683da878300347cd43bd801a3d4a1d3c00d1eb10096006802480ef003403b43a384263e7c967438f801a0f247f741cf80ea10040e7838e83bb00f40ee438180560e0207fc58d01fd0b8e31782e2872f16745f5437f8cde42ca1bbc1eb07b90b1e09882c686bb0ebc223434b82de1da207ac1eb01e90ca605e925485e702ec99642e581020b92175c08105d50b9e04082e685db199c5f842e98c721e2a16fc5990a210b362a18ea4858f039408542c181020bb20eec0cb03b90ace1f780668523393c1b08eba84f70d642e590e884e318f488f41c1836a0702135c43508621622134c08105d109860068a7a84a7264c4d489a1248e23f2003c6c70e5a02b4003839683c7082431482cd212214342a98f4f0b76078a0d4c149263906461ca88f6827f01bc036855082070c1c876830a817302d42e69022811f18b431c8a4480d30f243d8406781861db2032c1490171018e32390d080b30d644e540479bb205d46c04035806a395c1af8e46806b0d9475f40338b46087c05082488063020415982ea805f11f42ff847480271c647f68faf0f7e12dc008c55b0ced003e185827106190036134800d0062004c0198035001e207c382856f0b321a6c347400f802200341348013104a0ab408183130062138440780810b2640dc3dc873320e620847a284db08ba473440c400d806200bc0088013006a0034813884d0b2618d427084db09be211442591fd1091003602c80130062011c01a90270686085403187e5005e0194007800d00d20d6c26d84df02da228425581551c29018e00982ad02060c4c008862d006240dc3dc87b30e663cbc83983290c1a181c32e853309c2136c26f83a30df621c202cc013006a409c1a188bf0fe60ab4081831300220b7c04740478022004c04086d300b2011c111852300621fbc0aa84db1145011e02380598026004404086d3005e00d44278851204e09ec426834b0f75011e14983430022085400980810da6011c81b86730c0218dc8b687170e76222c44285ad0841011e00987b30f7e3cbc355832906ce0a8c1898102806300440188597008e09a4415802f10aa0d0c09f801300ca018c01a806700d2409c7fe863510023ed40aa88a70942226c1bf88908063011c134882b005e21541a18011042a004c040806500c6019c03488670aca3ff42c98635100237541de88b706260b7a017c753002500460098081006200cc0d4885304d2209c00982ad02060d0c18988b30022406c1b440118026236c0088269104e0d0c0178059118218bc15681030626085439187210e663c6c19486070cbd00be459802f0022218c134882700c601a446b845b0d36110c1498eac805f22cc147801110c609a4413804711c6004c01a9027118213bc2ca845f067a1fe442981ab06860dac38f826109c221da008c04711c6004c0408065001e003401980350aca23040c888d70b7a094c22f88b3002217a42f6822d07820cf47a58f6b0ff2214c452816d035605546fe8df90a023802008c013010215944598011118200cc01a802f0ff2487c0d58e1f1c66140471c402f802602042b2819111ae094c2cd802f006a00cc2f392fd0821094e02388e3002602042b2819126b2235a008c02f006a004c04085650322235c93d8033051e09a441383f30b3609242c38411243e1fe445981ab10a60d0c0068063016e230402388e30022019c46d82530746079c46885371b2a09647164253806200bc2f38e571ae6370c0b981991c05064613488270526230413485d100c6019c03488db0aa60a8434d81908027004c12982c10a6609ac43185150e7a236a135c2690026094c163826b0522203442f8857231a163c3dd873b2662110442d42c18026094c160829110bd0b06160826900c6019c00982a104d6019414982f30642236c18b869b1d210a46134806300ce004c150851305210bce5eb918c858309a40098253058e09ac4138823101e))) (q (q (ReplayFast.packedGroup 6 0x154a122c401048a0b5c19045758aea15ec2f946679c92199c71e44d789ae3a82042c0850e3d0f4e1e98b008a4f191c5d840bf817e38d46c98e411bd2149c715474588ca0f5490047438102460a05fc0bf019202f46d040bf9c6a02fc6c9471188da3f0a25bc5a9155e12da37dcfe3021e4472371d14f1e15113e227844d00ed01ae039806a8d1f11bc00f860b11022a1c3478b7c88a7035422945d38aea15ec2fa4407880e17d2166c2cd0ba6390a347c4e913bd0ef615a83bd061517ee2de926c8bf3053c7ed43bd829e44dc92183bd0a2d174e16685f91d1d173e1e683c90be517161e48d788b07022c1db83af1a69159e32b85668533166c14c44b1853a0a7c03b44959fea45b220ad26f1fea40d2209c677092a19d215dc1ab125d004616a834500120aec3e284b10d4e0042118c59b04610eee1a1916c853310542fa42799f4e3ea433a427787760d1405b41c1868a0d1c4db40b78f8a002204bc097016e23ac26f84f709f2174434c8a95196e492c2c140d3987230bc6168c33038230d205bc4dd0b9e137c2e88697016e133c04b823b0b8a0a6481f84910bf6352c03240b78b8a025c2e8827901a640fc05b827709be08ec26a84c9081e4c9c34b83df8e223b9205bc0d31d2a40bc05b91e707bd09e62e892490b8a025c23f91e70476104c247849100ca124c13c45cf812e17448868e9509590dae2c784e884f336c47788ef908360daa136c26d04f216222e2c5d1012e0f2426e91c08b0f13dc27c85d10bbe2a5228acdad04ae096c6cd450d9e4e0bca1cdc3b1073513fe1d88514812f479c04b44c58506173a003c77f000e1b7223dc0eb2471116e083830a88b307ac89e43878ca21712161c1370b0d09761e18386838f02f43b7419b8b8211ea05dcdb31b16097427d40b1847e06f204bc0b1012e053c2e885092492174a058c097029e1de204bc09723221d1498d4097817602c404b814909aa182428484c4831300f434740bb8162025c0a4931d081d02c63be809789ba025c3a281c70162103c98d83c50ab102c677c87170879025e3a280971bda17f204bc745038e0b0c2e8847f012e0624058819b08b60fb46fb8e1d1cca37946c4850d200e019a04bc745038e0b0c6f68417061202ec70e8e651b62025c75842c38ba24c6c1e480df08b1071e0e3817d0e8a06542fe41c789aa499c3a28743047e4a046f28ecd1d6239e40fc82c3207e37942e8847f1cca071c37d84dd0dc5071e28492cb028613fc6fb81c701ca45ac91c4743a4ce1d1423f8753082e1d0c0bd836a8ea71d142e886e30e86053428486fa8e87499c3a28b371cca36243a18eb086d736246f28db11bee0dac3bf46ef833200d601a86ef1d4d1d464418df68e8b174492440039c76365c05f8002873b01fc1ce409780fe451436183652022025c6be474385260d9427d8da48e7b3b94766835f1d611ce628e8f348e6f375c726816f1c21044e089830a8e4739946c481711c391c860b1918c8e3f03c40b647198d6238ea29dc33f047e09a20bac0c1019a368a023c0471c9d03167b8853b02ea36ea05dc0c501751c5e70e8de502e6362238ad0ef03cd1c4676683611cc91c3e0a784a4800738ec6cb8deb000638ba2fdce651b123be42fd8de48e0b028408085a3046a162237dc4c90ba51bbe71d83611d211b4e30a86250c460f92062c0c901891b2e0b98d808d8f3fcc307417582ea35a21b3c5a3043609220dac1b506cd1a8e05f8526898b13142e945e782924a5a08bc6a31c9903ce08b80f30bcd183e87781028ba73be475885d31e01116e1e4845a84cf0a4c13343098612183a35ece171bbe05bc72f46b79bca39940b78e1c8d63373c0b78e0a8a4f04d400143df881e00741ef85268d4735fc0b88e108d1f00e46fa440d8ae215fc206466786be38c2331c2ad05cd040631286230201197626d84c88c13174434d45fb82ea10f22fcc3631d7917a611e90308613359c6dc81711ab90b261848c31059230b40b78c2e886f48ac21b45e79ea24d5419f45e18ae21604125456f8ade28f22efc5d10bbd110e33580fd09b62a7a21ec5d1087a110c220892c8bbf263490d45dd877e0ea22ecc2ad04d117161a7911281f3090407c45b98aea4bf22cac5951b7906ee84c81bb0b7111e6270902e878315dc23c41038ca2040a080c101078116e627e86288b33010c10080768b2b38f41618e22822300a408845838b0611ba2b9c04300ed0ece2b98efb07663bb22b9c3b907623bca05dc5731b1e02ec6b5458d8b1a165406380c11a9d16566b780bb1b21163606180cb017a354a2c5c03f019e01da2c1c53913890836103820d04d115ce06180bd1aa1104e2b98583082514c62e38530850f04dc2c5408d844a023414340c5817e03146a7458b826237a22c3c1331b69027601e809c8adb01e49144565828612aa2b0c47f0aa1154e2b8857f0821154620d84250d960d722a1c7110d6d000e12c80028a7705c40b78d608a5b368c20d8eaa8a4b16c43af452388ca419c974437f88aa0dfa28ec08109f219548c1451987a23e3a130c14b01be098222fc03f08bd10de2bf8579086d145620d84250d960e62289c40922e5144606a803f029e0982286c0e5247102ae1eb87b3015514161a28f2c86d33cec1b48133090514060208043060d130e021820500ed110e221843b129510f64c28935087a) (ReplayFast.packedGroup 6 0x7dc0d58e4d233a3b6208dc11b067e08740dc869b0b36002426d81050d1206ac253843102a23d6c0b9c3cf1fd63e9435384b506a2294a08dc1b90012136c0d5811b0012136c0b5d19d09923b620afc22f2359046e2648e4c823305cc6eb410984fa05147b585f4820b06e40848105023200240dc81ab09b613240e0833e823306ac7e88e4c820b00241ad8105045600247f981191e6a046c038860e823306e40d58109020a08ac0f0803504760312082c22b021200240dc81050d0e1a243458bf302be3cd408c80210032116a0afc1ab02be05aa138c23b059908ae2518109037206ac731800906b61dac90c810909b60414344815f044f132439b41f7a54a0cfa0f0c2911c9105ae33385950472150a084c00909b604140c08187031a0422095c12b1c250426290866b0ca205ac18583870c32078419f84c91c223ae46eb8317021249020f0c14520c105ae2b8857f0116075c1be816a82bf0cfc9aa82270c4a0af428c412b8d963762082c00909b60412035c06b025504160af8105037206ac26581e1067e39342908eb9062e2f945868b5108761b545e241e1801206e426581ab03830d5432892a503260ef40e0415f82be06e2082c4e1001306e40d58009020a299c8568a4683830604730410583720024082815f179105e62e0889e820b06e4082815fa1921ef43548aba820b00240dc81ab04e22e72004c179020a06e40af8a4d14921ab413c8fdf001228ec5258347025226aa0bcc1b9020a057c0d58179015642b452041798c9606e4082815f14a611940bbc3d7176d057e995810502be29345178a3f02cb2b2c879415f8372041426c864b0356057c8568a2d02f228e20afc505146104160af81b902ca041410e81ab02ee0784271927309960d34253815103820d1c4fb89c103ee27aa0f0c1b9020a08740af816502ee06ac27192730c96189c13884cb069a129c0e0834713ce02ac50141c1830239520bbc1ab09961a5c2aa8e6482cb057c08281b903820594115821d094e07840a8817721921ecc7e28f050eea27ac31d8b2282ef2ea40bb8b2c845705940d58271045505960b28695207908ae325821d094e078411580ab219218e43d98e87081508ae0a8905b0ad507060dc81ab0b46057c082821d0cde0704271837f1eae08ac86487b31e0a1c447ef834713e108ae4fb8725178107060dc81ab0b46057c082821d0cde192c31381c106fe3d5c236867d0f8a1a9c864846d043a129c0a88ab517c90706271815fa656041619f810502be132c384415f83720cfc34a810509c6347c69081ab1c9e46cc0af8e8519ca40f40d9919f04560514737415f83721a5419f815f05561ba2082c6950209057e0d58e4f031a3b441a38345038211a44dd4105867e06e40d58e4f095e48746ec81051dba393c7e88187031a062c7098df31da236a469e834500fe057c36c478780b621923c1c1731bc1102e20589ce8ed7017c02e83210a011ba654c82771749189e78590bd09cd0f4e313845d072a19343ae878307a519861eb8f2a88fb06ac282427188fa09c2305cefd1bc6361c25e81731c351536966854d0f46156c8ed44498a660e448f5892286d711941764165889215042df821d1f720594200823b1d9d0aae1b586330c86199454e82ab13ed0dae1118a9b178a0dac4fa456b956a2dc225bc465096d15560c084a687b30e543dd83d90f7105de2da821d094e05445b190350eca1dac7d7870b0dd21f2c9478fc30c0e05da1a8d111219229420f0c35103c2423a2a9c1971ff114c681a8faf0f9614f2293ce4f1b0205c47094489a21a0242133c2150686099a094c655025102ae3258465015504a6298812888c70d1496744558a7a0fa67c0911087cf18b429c864523ee301a0bcc5b502f10f663c2875d07a50ac681281550562156c25a41b988de007c0dc84db16b22df44408b670c5a47f42708b1687a7122410942b18ce61ecc7e28155096a12cc2b5860d08c503e62d180f9082106e60dc860a83ef18e433041b98f0e0f4c3c482b10a4e08740dc83d9175e283c5e785b7260e2ad20dcc59d043a19bc22a81f706a2170414d917f211e41141e881b904921a5420343d987b22e7c4f686ad14290f6632583d90f6619dc86485550aa50f4e3c4852705621e2c1f38baf141e2f3c32585b707a50f9e1f383e90f651e2e93984e287d33c147e283d9173e2bbc4f68a8b07410f9e88190c9146d0f663258f050cfa16dc4fd846507ad0e2e94c831086ff0f641bf402587d20f9c1c580248f0f4ad429342b18f0e149c10e82b117fe2de4544930b17950ac6293932b0f16448c0a882b08f17149c99584c90b52087434b834d094e3b940a88347156a27ea1e9cfcd07a51e2699585268f0f08a45ac45278f12182c29383570d1d149e237862d0a4e08a4347878713962ddc44085af21351e261148b7c8f0f1e1c30544578c5a163c2d484568f0f11bc00f8b7908de1e1c00f8a868f0f11bc3c3801f16f91e1e237858f0b52149c31684568eef0ab418845278c86149a3b7c5c1205d15a62b483068edb23bc65947698b820a6c93647639bb2393c0b78e128ebf410c71d45539f9a293a158c64b0b522ad433e8553179d072619f82b1039209a23aac2911da10c9e92783268ea72624183471fa1aa1e222a9c58f22490b0e7318ee306c23b2a143c2c3050e36fa200c08b06fa)) (q (ReplayFast.packedGroup 6 0x13e427e80c5226606cc2f9818907163f74045837d0af215fc2c086210ae20924945840d1fa21c120d9c003001e0314899800905a60b442c0857104921eac30d862509f213f42a9876c818b15e42b880c50be1003e001861b0012003c8998f628313018402f8374820716042b8824905ba0b22007c0030c36189427c84fd001e000c2bc85710be217d4341916481af000c00480d702060b4c34a8108823708ec2b54109996e312463b410380061d3c06bc0030d2a035a078c0f1194a04d463d40f1826604ec64040d78af215c42f885f50d0609348b240c5849a17d2058c6511ec5028e016802b1ce900ce24983c080070024040833d00061a6c89986950b7a16743358687088600cc0c384db09be028c05f84c9016102fe45c8f6281631a6c2ce80b105ba497412440b1a33a021a051d19d046a028c2648086814702048db40879b0a1e0c70c40338066002400180f10d2900ce00480030d2a1a1c899803305a643e2019c00900061a6c34a85bd0d0e00cc11a866b045602fc11d859d013639a4043823f01020cf422185d122661af46e680cd09c22fcc1988dc704e20b2c314837b07d6028c05881a3205e0fec128842f074e0af414381f7031207cc71340b1a36a0be405840bf9e9612fc19340338012000c34a80810d0e1a6c2de859d067a110c18482d3226643e2001c033000602fc45c82d9023502fe00181030211000e0198009067a035c0d98009006608d4121823b067a072410d9003059e13240628009010219b425d84d90b1218a400180bf043e0674817928b23524b4210fc1a30e720c1426240bf8cda101c2be400389aa067c0d081b90606128c05f81ab0005086e0d984c90392135425181e78862398a0e4cfd103670024019833d0212035e06b88b903660514156853a82130024019823b02120b4c98d41718af6026c2e941098d6e0664019823b0bf902267998efc806702240198103801203c619680c589721322044c0330012022411b80c51ed61d040c6814504d2187c810879523250316044823d006619ac004833d166e1c8c07884db153e1a340328efc811300cc004808903020b640c3818d21de3fcc38b82d3020502263918009166e0b4c3774033806602240628f6b028a05c2062c089006608b411e80c500120cf40849003059e072426483bd0012020425c84bb09aa1364314858909460b0c136927883933f440444109811203147e88504811300cc11b800901123dac3a081450bb10226062872303921452019c009067a0204044810900660b640c3818d03ce400c16e84c90cda12e426785a3049246ac10c856883cf00240848171899213548ce860a80670024062808902120cf42829003059e0b742dc8033099e168c20881a9006a0ef40d084c08067086c2d183670066092410c84c90a0a0ef4004868f232a135426c87a9232e372426081e702e1086e26584d908a10426391818d0e2e0b4c39e40899fa20604062851501121bba062c109046e086c062925d0212086c10f84c900120424116833d0436087c1de8299046e03148018339059e167404082bf09aa136425c84bb037218a42f485bb0bb6133c251919508223db41d983810ea6068a1c0c19f03420c0c2c681ab1c5212d41c08e2e85330a642f283f709950a6633684bb0bc9031600480c50e82176210fc7231ed6051438b421b9fa2060459b81c9811206641ef41098012086c10f8187031606347fc81090e2e133c0e482990b7649b20e4c2d9067a037c8cf82ad060e07240f341098b3a0b746af8108843f086c2ce8009067a1c8c0629003059e0b74124845b0b0a08641eb821f0796497c267903d1b9213042bed1950345130639180810992067c39184d5097206e4314830302e1086e7e880090b3a06040cb81991ff2064c19e8b3701120b74078824908b616142be821b153e1304183851d0399154e2a9838a82e31d7c19c8171017e000a2b2c6430b6512d609a8de88783173c2b24171878212d43518e0502e235da2bbc1ab0f2d0e2e1c5830a8ad7485c659401b8036005400c821f0869155634a8762866308ac04383308aa310149084543875e34ca0f3c8f503cd14862fa85f70b76153a28ac691166d141634880c4896b36340b88d54812f025c251430d8cae0c32236c4c90ed911a632191d50cbd116e3188a1081fb03f496a43399c8e38340b88d7c866b0ce419a400980121354264800909be080c19f8708880f4a2c81e876f080d011e70380468817102c756443194b6386a1dec3bd1971103e28a8ea71cfa097c6d1429987ae0a62205ceab1b463aa42a88e0a87f7423c81743d78aee40aa14cc5f70b3a0a6474b82488783379c0b88d62877b32740b88c4a86ff3ddc76c4373853640ba1a8c52903990cc61fd83728137036c04d42cd85b2466c06b83750a05069e2dd8746817f069c05f42bd876a0ec477442ab8cde4d42115c23504861622058c40f078202c411541199afe0464708422b87a2185a0fbcde102de38620e0c1c11c9504160828e9a83c3494465441c192e6383a0b9c0d51e9105ae61e8ca8820b3adc6f88da70d463a02004c00909b6041208dc187031a1b1a082c1b9023604140d584c91cc9046e0b5833f001204140c090fc820b06e400484db0236132c082869b0d1206ac33581c102a206047268cb3067e0cc42ce81730b11070600484db0996) (ReplayFast.packedGroup 6 0x21e404f8097006644cc34a91950c4a186c18882732689002e04f800b0066186c2c0862509f213f404b816b0472347c0629133232a1e7c188409f813e028e01988c70016347a01ec0e10079027e019800b00e2027c11c80a2813f022c1be8d2b0112189427b84f905d6027c63787d312262444485890d0dfe14dc10b8083017e31d466580e319fd027e2fc8d128113189400481e104720baa005c0330016021606e81d6801700cc00580850efa231c6a140858066002c11b800300e2186c31284f909fa0214899869b04760a6c07b838a810b15e42b885ef0b0e035a01ec3c90839002e7e88071006608dc00180e90536233c04f823b0e1a0a742f684270b0600f4045802d010a0e3c0978143029e002c08080d30ada1aba042c085099e0fb465b808301121ebc06940e98d3603f204fc0330476028a038c03309f213dc932820f1a8500ce019861b00e2051404f80df030e467c074409f81e6027c2bc85710be61a6a079cd4323ce128a074c18d0225027e03884f709f20b648cd854e812f481c20084cc80e3025c03891331a0e32a204bc5790ae2040c04b40718066042407c91330e5e01c407c9133006616042b8809f240e0922038c08b06fa186c311862109ee185416e81bb00e203ca04fc0e90c361604312857106760cfc16e809e821303e4019913302122274074861b0b0218942b8809f8492027c18541098422451a07cc24f01d3000c07c40338236042401985790ae204f42e79199028217cc26e81810aa203a20a0c5810ae20dd41058246827b046c26484db0d22347a08dc033021215e42b8800301f2173c2ac41119bda17ca07cc4f709f215240a040338212044401985790c4a13dc2b884fd01e203e4173869b0b9e17cc08d81d30bc24684202855109a2132a07cc109006604442bc8571029e03e42e7811b17ea082433c411b8ae2160412340f98d3603c62bc8571012f17c4062811a80670424088861b0c4a04f4019819303320c2a019c109022204f491585830006022c016861b0af2188c31286210ae2185404b81410be600cc11f800b01e248dc08083e500f2171407c83ed0d5e404404c8c31186e0d9461c41418d36046a04bc003021215e42c085710492025c3d585f2812f18941348997012e4884487413d8006046c2bc8571029e1a6c2e784ac823715e42b885f12489044608483cd06ea081427c84f70a9200cc7a791648213350c082c5c90991040e27c84f7049e152207ec109248903e60f4827f199d03a630d86210316061c36940e383ea044206bc08b06fa13dc381898e817f04dc09d8c6a8147022c1be857f0ae20cca01ec03d04e62372044c083078e02243d78c428113150c045403d807a00dc62b4085992a32c2018d28b086d003678386808003000c00680010326136c8ca8226801b00048ca80010326000c2aa4001801a000401880030b7a19ac26d84e109be02142cd808901ae0dcc1178737268a026c1a985e71df9022600680010012000c01884db09be02142cd866b09921cdc08b808908f242948bf821923120fe40b8857507a21a1c1704089a68a3b72042c5bd0cd64a2c28184cb268a0222018c009000600c48fa868b214d00c62de866b0102136c04292d501fa00c4343823924da090420f40018006000434a8d208003040c8f38003017e0004006810301ae16fc1b981a30012138c25c8081055a0bbc11c82e48003002405f80010006020407482ad0cae3d8416d81c0803f11bc00f88ca800303a4081800d020a0ff405f800301f2068c00091a9211d000600480e9063a0c7c00680bf0006040c0828405094606e407c81a30b16166c85282ad0812174415f902f04d610cc11882330a8e073417580a3022a038c0d58e5d1c6a394c72d8e2b1cb23894066836d04ae00040da40f985ee44cc3b140e982060034082840508120ff4001800902360ab432b8567061a001407481a701f1046e25180030d2a3b6a082c103017e0034001800901024a2c26381a30972135425182ef03461d0c1818104820702fc006800300121cdc9a684dd02060dcc0d1823905ee0012081c003269a1374006811b0b36040c817917f04321a540b84103800602fc081411b800602fc006928b0207040c0d14117802e017408a4103a2663b7206bc0d902be140a05fcfd10143000c384400d8006003408b865d0006003434a85268127051c122400d9fa20032007cf63000a0c1c32a81fe801b002400187092562066462080b0800700340c3800d031a000c30d8009017e000c004800d0302003c30d818d05a63d8a007c61b0c46189431080810f0e062c1f2400d80060314050823b0006028411b800f0afe160400480d7001a064c04940f7827a0034020808b06fa15fc2c08571096203dc20884cd0127067404940f7889a0674266849881af035c0208625059207241068269099a050422740a1801e000c08d810301ee027e006809f0142132c26c85c90af215c42f88bab0be903de0078003020603dc08d85790ae211b43d585c90be9040e00180090206000c0078fd10237035c07b91950ed900ce2bc85710065035e8ca856a801f000c00780c58d3632dc2bb8a94801f002400782d301ae000c062811b036608ec0e4c08b06fa15fc2b88411099a0b220d9c0030c36231c810819904760b22062c009001e0b4c16880030c3615e42c086250ae2)))) (q (q (ReplayFast.packedGroup 6 0x1f441ab92d105060c4c1474045808a1f6c0fb81fe808b06c440280450fda3f7c3e2854109b21f5c2b187e283ff1f7c0d88805008a1fb47ef87c70eba19241ca8f310fb907de0d8880509aa09e43f14045808a010c2dd9140836314bc3f684df0fbe193426d84e10fc603843ed40e38ba2016c02f82510526038a0d4c4e9010d06962d59150831b0f54300860d12ad057631b90f30f721cac88e875d02b742b47f181ab021d049e0d58f992379034e16080d2821b002448840f5857e0c82071c2a1000d02b601d9064806b063435f40079d5e001c71d80e31bde04cc0568da3032e382c07580350db2047a01accf3006a4ab403240358dea1b94367901101c637bc0568da3000e38ec01a8ead032e382c07581a11d4e373c38c810d06960d8431e8e91024e3acc07a8d7b00fa10641598f1702b903d60038e3b015a368c0d08ea706c23a440a781f7019e162c22383c51d563aa41b684d7251608fc1f692e11cd500d600380ad1b4607dc22f814f006a02b40d08da281c702b40ce8da2815b02b47058eaf000e499c6e780e301ea11fc0c981991bde220c15f932f006903d62518eae815b02b4071c0031d4102b600380f51bde38ec09980bd0516001c71d80f51bde04cc05e815b0362069405680e31d220b4c75040e3834a020407a8def000e02b471d80bd19e60c4c0ba90490dba0b3c16e8e6b061e10fc7568eaf01c61ea20adc0f51bde001c0ad8e3a834b001c71d81a501ea37bc00481a9026602f41ad817505161b6420b86e509c612bc1ce41a982a2029c056847f1d5e052410284ac834b02b40a880a7000e15f2056c0ad1bde03d607a819f000e3a9c01a825f05f239f20adc6eb0dae05d2056cdcf01ce001c71d813702a21c6407a807f017a069436286e7015a056c0ae81a90db21b3c0868415088906a600381751c7506960038e3b031b1b6c0ba40f5800e38ec19486c50db603d40ba8dee81eb03d4003818d05f200d20c6c30101eb029c07a8357050503d673e80071c760ca436286f901ea39ac0438151000e38ec00486b105ba3a820bac133229104960048086800f04940038eae824b3abc037903e800f001c077c47f2331001e75781871bde060470580eb031a3a9c0c58da3034a07dc679814d040a001c21c80df00ee15cc73e828304be207440b80ef024a13ac26a849109ba122c36685011f7a05ac36f87731036204418982a30012202437e870b0ec20c6c07a82c4800f05340fb8007088e123c799400783163ab40ba81871bde06046d18eab081607fc1d880070352373a102c3c9078a0efc20541ff831614b20fbd0c31d5d07ce17e806483c70f2c26141e183fa0272093c14f0a11002e09391a30aa2167400541d784f22b3a0e9c229037706ec54381cd840606e20e4c2af093506ee5be81bb0c5a11ba0ddc8810ce61ecc5148b7f09be06e20b1c62d0aad04ae578812b15ea058c49880a112620024157864315e6132c316849b1d0e27020b1ca6b15de24c413b8aed035642e426c8ad082971a9c888412b95e618b427084db15a22bb409583d5146a255c888860502c504ae27080e915a2117490241138c86441c8978ec481e716ec72282650be1021e47e80870f6647fa043c8e923be28a447f406b801200040c68181030e07040a5866b09b616f426f84e100d6021c14f8f6b022605140954087a33a132c2de866b010217ec7348687059a03cc043414b85b2466c0bc859d03764294007814b233e10b406f824b0d2a0f5a0ddc741037507063c38000825700040c081190996172409541bba4ba198a0dac6c905e506ce18b8468834f0f5425b41a3810625c432389a681c30e5429140478b3a038201bc263006e099a00dc0470ec5002e005801a8137002c04d4001801600020c4c00b055505c60058a1282d7002c3a1415f801609b20a9c00b0bd1051e00584428283002c28c408d8016023209ec00b04d504be00581e28237002c250406580160192089c00b0a05044600583188213002c21a41058016157a081c00b2365040600583e281fb002c8bf40f980160a0207bc00b04dd03ce00591b681e3002c87240e980160cb2071c00b1ec103860058f5a81af002c2c440d3801618a2062c58f227102fe3dc9110814719f47ef864b12d1027e0878484812f4444879910315cd022e2d48153237902267db849c810b3e4c96d40838c860952019c5eb0911007e2d6801e80633e3454b8fca803f0d0c7ba400b801602142bc8571003e00cc47581110d35007e29a80848017002c02e8061095a0212005c00b1966020c042808b06fa128c94090c308fe027c05180770792103427c84f70016430c38d8d47003e34ec0458089012e1e441c1843b07de25240188c448147022c005871b1a8e0edc016812f0292053c0a18c7319fa322c07281fd0e0d022604b808b09ee022449e409f810a028c00590c30e36351c04b809e8147002c04290c30e36351c27c84f7003e002c65981ab12bd027e27b84f912b5025e00580031a2d02261c18990810b002c69f40339a92002e019800b00b6467c80440338112002c00a8033024e0212044c00b09ee13e43fe87f50fce1fb431690370c8a14dc8fb40858016017402d805f00c21604312800302d60cd40384033820a00ca038c4bd093d00ce005818900c221e40018d4324be0224078400b8066021405180710016) (q (ReplayFast.packedGroup 6 0xbec032404980a213d427881db0dee1be436280490316314a024c6f1026a33d40988c6d00a213d4277804900fe01ec6498c3b26423d0c15f804b838a32fa024c04d0096012427a84f324ea1a7c68280eb02fe324a062c04d00a213d4278817b030a060c6498d0518a601fc0628cd303b61b2493a40c598520be41828cf502720194636408583b6334a018c1d7006216ac0dd8591010a26a44d280b30f921cec2ea8aad010e14cc29c81ac810b00c40dd8085028202cc3e487c50e761a9c07f80c520fe14cc4ac90cb037e24120a0c085036e257a042c1d712c6075c2e880310b5606ec2c8907f010a1eec0a08612836f06dc83f41d787da133c0eb40858b22021483f41d783760fb42e8933e8393137c04140318062253a0a0c73b028100c60dd83ed0ba200c40e4847f094611442678ef4839313544a140318376251401889510392137c4a141c99e82402c3b386390c6a1cfc481894925b20fc20dfc1b7231906ee1f6843c836f1ecc78280b2831f253c109899a816702cc15a85a9142a238433e80870682063c1c440b38b5206ec05983451f8505062ea9331028102ce0df8341068e021c10c81b700c3171c0f2854b02da0a341cf80b300c106fe8a98926837716a47cb8082836f23847ef88c2835b462c4cd41a98a3a462c2a5816d02520de48bb409f8c5a191c88887b90e561d7439992cd1e1614cc48a81a9132a18fc0318655134611ac1c888f712fe19b428e896308ba027c23b41a98c8e44443dc87331e162454040872b035225042cf829712c506a623a81ad12fe13644a8408392da25bc041897122221ee43d987330352117430280e91e16241a0d4cfc50375020e0d4896f036e25ac04181bf020a07244b241bf923a25bc0418f03010d06a64b7812b03ae021c0d489670c6a165c0db896b123a0d14338903712d21eec8c581e50ef625b42998397037e42d20ebc59709d224720d4c597123a06a40db896b123a165c1a2930912d219c4316896c8393428c4a940b98c6616dc05c41c18d363fca0ddc4db09c2259478c8942836f06ec3e286a712de163c0db41bb81063f2a0dbd1b912a506ce14d8219142106c6004895c835b18b48424127936a26e409381ad136226f44d78087035623b427385a90b5e1dcc4db8a791245049e26d812713650576323815c824f021c0d689b1136a11944dc864703562aec3308771137a3e9478c8126835b06b426f89bc835b06b426e89ac835b13544d989af0a6226e20b5c0ed0011049e27089ac82230d5c04340ed8cae05aa05cc3470365025e57481ad01722bac0d88a69125e080c05c8aeb036229a404b8adb015602840e489bf05260d1c09381b88173137c0dd809715b6138456784db0142121c497409782222b8c04b84df09b6138456d80a101722b3a04bc097137e2bac1a3811115c63eec3e586a903760aec2734097835a03b4534809709b6075a076c1c9012f025c0db80ed15d506de0e08adb014206dc574409794d2025c0ebc1b115d5025e574811115c6070456d864d15b602842328ae7012e18b4176818d09c22b3a0e0c20314d206c40eb4111835a2b945748ae7038204440ebc4df15d504463298081036229a415781110142075c2b28fc1137d07060e081e715d606c498b8a6883cf136c0e0cadb15ce18b404080a1036e2bac32782df15c2164c27091fd159d06de2eb8ae6836306dc0e0853303ce2b8c8c589bf15d213a42c785930361079e0db81c115ce14dc29c81b195c206c457241b795ce190c1a287c7222e06dc4df41c195ce1ccc32181c103622b84317865a83832b9c572833715d106de5738643068a1f1c7dd8f8915c616d40948ace836306c43e28ae9068a0b547dd8ae30caa0b7c315808114662b9c1528643036d06c6353809715d106b6004892e82db04b4978411d82522e2a050cb6f01422d5c0d684df16e5041e1eb81070c6102c62de80468143028423f80b0817f18b484687810d4e301a058cb710c5a2d5c32380bf16d205b4520903706b603a43dc845d0eba1ccc241865f023a0c4c058416da1c23c3205fc0bf036206ec5b8862d09c22c548428add0a8a47ac80f90d302d902fe5ab8b6b09c22c545b8835b017e194439983d31e1a03a452041b196da06ec2708b1516e218b455041ad8cf602864aa84c9014105b60048954828314cc8c58086822f16dc4fe41098c5a153201ed06d1e19005600a803c820f00541304033802a00ca071c0150281038600a838e812300549544077802a22ba038c0150211018600a810680bf0054216405d802a024202dc01507e5011600a83e0808700541ee4041802a0f6a01fc01500ed005e0d684e6802b1e1c01f8199002e011400a805d00c2045c25281e6807f00fc00b801500ba016c02f806117e601c42558efc807f011495a8008802f038c0228043001100563c38017002a00fc02081b10382134c070816d2689038607081c18362038e07186988363011400187870406011402e805b00be018408b876309aa127a00dc01b1db9038e0e0804481af16f406b404380860104328835b0eed0386328834f056a4052022c0450ff902e632680e0808b06c402287f10172021c34980e2817307dc0a881ff0faa059c3f180450fe2163c02180b90fb60cac3ee41ff83621c4c40241f78362201402287f10b52163c021803f00824a943ea834509d2) (ReplayFast.packedGroup 6 0xba015ce13005a3764690802b1db9006e01680331bda006a019cded094611fc727874d007200cc6c0403987da00546f9802d1bb2039409881210dba1cb436c90111a42030c07d80991b5201e476e83ff07ee100c76980391b92065407b84d68073105c214835d1da900ce7038edc805f11ec36c9011026601f4033916907da12bc263402d9db6128c690849100c900ae00586ca802b061c76d819d0326384c727802f005636a40198ed500723764014813701ce00b417a8ed106c63a8400a8ed70762109436286d102160afc94382f91dbe02b47414033828600cc78f40399a42067c76881f3052100ce2498eda805f02f40ce8da8805b067c3aa402ba32a064c3b14027831636a200ed28d1b510066688802d004e007462980191a12114c1ff8d14804f00b400e842b18a5007627984f50076320c0158c6d01ca009c01c801d187601ec34f86d91a79007600c8d09005a097400e802d0032014c684402b9a2205243bc802c804f0064684802d005231b40158cbf004e30ec68880db078605240e7803e805b00646848c2909e234441e2802d005200bc636814900ca194c254402d805a065c019402d8066343401d8c8318a6012463680e5005a01ec61d8d151a22343400c8d090076320c2048513252a342c285804c8093499c68840339a1a00ec6418c9301d600cc629807f005900ce649803300f201f461d80cf0032012468440338066329c01d8c8301d600e427a84f30d3e1b640ba4049a5463452019c0191a1234441e28d0d0076320c01c804909ea13cc0a6804b192603ac0288c3b004e031c03e869f0d3a1aec02a8c5301a200fc0f4804f0d5e31b41d88033254d015601d8c8301d600b2027c4f309ea00ec641804b192603ac0288c3b004e00e403e869f0dee343406380191a1234441e2804900da07a4357804f07723462028d1911a21012e00c8d091a220f14077803b190641ec63680e5005200e427a84f30efe1b6436e869f00a2015461d807b0095015600c8d091a2241ec6368029078a343401d8c8300720124048817d03d2314c06086b480a30064684803b1906343483d8c6d009a342c1b8877f0dbe1bcc27a84ef00aa0ee468c91790199013627984f10735012e0be8c5280670fb494a8d0a805b030400c8d090076320c01c804909ea13cc34f802d0db2105c20d81211a1611fc80f402d89ea13cc28340199a22006468683c9005a1564653402d803234341e4802d20ea33d2016cd15003234340258c2909e613bc01683ed08060fdc1c283b71a320d941b08ce11a0a057c019402d803234341b2805119c1006627984ef00960ed41c283ef187600648c88ca6803313cc277804b076a0e141f78c3b003231b401683ed0076320c0728039009213d4279928b18a64a04052917300f2324c34f816f0dda1b0c0e34019809630a427984ef0292013468c83b7070a0fb43bc8d0d07de30ec08a80650032029432b8f3280a301a468e404d829201343bc8d0c809b014468584ef09e6012c026838507da05241f78c3b22f6324c9458c530ac24a5a028c149185242ec032404d829213d42778055076a0ebc6868d0b009a329c02880df0dee14ac37880cc809b052402e8ce1009a314c288836519e901360a4805d19c20f3401d8c83009a01dc2618cf50d46334a026c4f509e2036c61d804d19a609640da81d8809b036c61d803b19060124294804d089604fa026c529074a1774011847f06a20944286812280971cc439486fd0d82012c1d68055076a0edc1d78d111a1a3464685804d19c2034c636804f01aa036c6298c3b05e64a341288259082e334c1d2802306a1013e27a84f10292130c042404d80960ebc68583b71a320ed468683ad0e521b042f58d15238e468c0b9841718764a34629404b8096329c39886f3009e03fc636802d0e3a344401d8c83007201246148057018a33840fc81ed009a33d2062c03b190600e4024871d005a015c0f48d1101fe31b40a4804b194e1ca436b80e11a1a0314629819702ea324a062cd1101fe31b40a4804b194e1c9c35f87290e6a00b40648d0b018a036461d82b324ce324a064c4f309e2032207fc72901a71b5c01d8d3d1905032620d8398809f13d4277804f0192030c6708c3b047203360e18cbe80971ca4016804a818b1c74398803b190600e402484f1077e111c0f48057019a33842cc820719a61acc65f405189e20ed41db83af1a22343468c8d0b029a037c0f1852b19a6116465f404b8076320c01c84f509e606040c58c9318a603ac03f869c807734440a1803b00a2334c17c8cf5009607f424692971a31014601d8c2903de07ac0f8805119ea32fc68c8657091a125c17883cd025d01460f781f119ea4a8468c403ba32a31b40148143009213d4278805119a600ec0ed86b9018a329c096819d18a602f435283ad0951031627a84f100a2334c0ed86f700764654636802909e605ec64980e7018a1a7a028c2f9060233d46828051194e05ec649814309e613c41af8ce101ba080422380e10306342c68684ff18a501461808d0505f20d8467a404b985207bc0fe81f519a6346465f82ff060a034a024c4f509e201440248ca7026e04ec0998c6d19ea320c17c8f3519a645c402540c580fe060c629404b89ea13bc025404980923442025c2bf05ae012a024c0c5190604d467a813118da30a4024804d99a6))) (q (q (ReplayFast.packedGroup 6 0x195c4d485b704a2432c12989930b3a03cc013899a803f005c4d289a90c8600741d087c70e661f2438085b70d2a012402e83450106007c4d0859d005214cc86589930a6e266c32a80f28053190c966860114b1007e4d289a90c860e843e4870104a20afc34a85d10526007c1298007219607448868e950f9a4a5c28d83771ced007634a8049002e26944d48643010e00744d080b30f8e1ccc014808300c6264c86580378a660302014c0171352021c00e89a101661f2c35489a509ca11044a78fc10185007600b869500ba26a41a289a522ba14cc0898960802f074c00ac015002e01e40434017806e005402e89a7002225ec34a8029003a0d5c00b40378052007403b829b043219ac2ce805904f60054053813d129a26642d884db09be25ec2118082805300dc26d8028806f00a42e8804b02360174041807f068a022a014c0370ba200a402e86970016163c02791bd0ffe200c3de82630d52014c841895080a7021c08185cd016a318c27d8c4b04760d5c87440378052163c0278085128200c423a8068805317448de87b31f8a00a4270807b00ce40d4037402989c2163c02e91bd0f761ecc3de87010e763f143548029010e0a4c01b81a50fb100a6270866b0b96137c0788083079e1d648418944803b005411140178b3a08640b8915d0ed204040574015802e0054043835700ba005c01d833f055a0054043801d068a01fc041911125de00ac04887b906264c6200ec0170d2a007402e803b067e00540438d290052014c02b8163018a02f202bc9a3002225e200ec01700ba00ec19f86950236020c00e807f068a02b2029c029012e07440cd401d802e00540884017803a136c00b401d8cd6031c19f835b00ee3fe4847829b01fa0a540bc818b03be01b41fe837e802f1944335862d01d20ab422e8017010e08642e5835921de496c014869b0b3a014c14d8ff9079e015c09e895700b6251405089770106007487940158c5a017401d8695067e0afc04684c9011200548888d4b08fe03b44b187b908ba1cac096875108ed023601d833f02360226041805d00760cfc15f862d00fe13a4052815d0b261e844ac92c5259901e602e8017134e02943d9808880ef021c00bc4db00ba137c041834305d200e403b87a30ee21d6c07484e108ba023400b894d25d2063424a4017802e18b4323911111ee139c9a38fd306d606bc3ec8078811b005c4bd87e10c5a191c27387a70902120c0d78078811343cc4af405d80ba074a032c14b0f450176032805d09c224aa032c9271232019448f805d125624a4044808300ba137c495406580ba136c495405d80ba246c04689290c6e425c851891f1e26136448c405d80ba0192046c643124d0176493892900ba0234492405d8c8624a448d90a3123e0414043805d12424d244c0405d8c8624a448d90a3123e18b42d180a908aa246402e91d909a2020a05ec0bd13390236321808d1235031e34d8048818b0f9c4d440c39352266c29c80b30f8e1ccc32280c19d8a258205ec64308ad02b626a8ab6813b02744b640a5842a0d242db867e813b02942708b2b001203a426d845d174e47b404e40a5978a2f1c00480a5153602743d98fc51e0a23e47ef8117174e2ee44fa866d005102960048bc5014a1f14353903702d22eca052c66f178e3f7c5dc8a15005227d204ecbc521e62d8204dcfa50d4e104a04cc355214e002204bc5c10b3a08643b4809b0365024610189a9134e18b44b186950092409c08d837d12fe118433a87b90e5611ca046c6370cc901965398a7114de019448b408988ca3c643b2875d021223dc0c88448810b25fc2648695010a180c5e8408589921a5499e8efc80ff26a404f89a6804b19b410c802502a60a1203ec2b70e9101ee4968031129501b6333806d06c20d9474940798c020aa4966865f023e078436e40779e361a9c74f83ba80e7191c23286e280df25740188096802719d433b85ff0c021574009832e80db199c75a83631d1501a626e808280cf24cc018897880cb06ac27387b522210186141840f010d00ae015816d0a96088411282b9084101763dc87c72129015e112808d01f20a2202ac933128224b40d3893a80a719ac06b4051801200e2026c691001500ee34a800a807300e4484804d120600ec48a810d0a622412027d12501650136489810d0072242401d89150bae1374483403989b2244c481803b122a00e4086404b8d2e012619f800a8077241426f890703a604340ae8912807324142f1853c806b19440444033927e00c44d0402f80de01b406f80dd0a4100b61ad935280570d5c0304029855a06a2013c62f0a7d007632683d8803718741e940158c860d241f4911680173b6c00580151be600b46ec801b00e601d41df83cd1daa3b7469e8edf1dae00546f9802d1bb204c401486d90dba1b3c00e809d03c207ec75d8ea10e82009c7e88762804f03d4163401d819603040138e4e8037156400d8e1303323b44256814f0521006e76e8e4f005a37640b7800b1dae00546f9801b1b02074c017847f0e1e3aec1b08035071a3b4420c81a10876007200dce4f005a37640b7800b1dae00546f980e5026200a400d847f0242220c36e82bf091e3b540ee83150ead006e727802d1bb205bc00a8df30e1e043c82482391cdd002e0058ded1c9d002e1e4801b0056384c00a8df31a423b740058d810dc2) (ReplayFast.packedGroup 6 0x9f400791950009003e0a2919b05b2017c7b58092800b0024002800d805a00e2002c009000a466c16c803f01a23dac02f800d00fa072c013802e801b0024006835b0d2a15bc00a400d9ec6003c0138032800f006495a821d001201449958203094e0544006800700860f3c009809d12de259431984ec8027004c4be89a5007a239a009c08f002625ec81288e680270194786400da56a002410e8f7b001a08dc9958203094e054400980871f0e138a009d2b50012068c028801f004a16dc010855b0026023c84d40138b6e19f43e387331e162692006d2b50012080c0d1821d094e05441a6932b00a200740ea80170026003400f80290b5a008c33e80210f8a0f3c3538f85231a00ac4d24029806e0f3c0108025934e26a404f81d2804316dc33e87c70f8a1ccc7d288e71e1625ea00fc09d017225c2006c1a30b4a0034010801f004a25bc4b8896504f2250a012c02512fe254428f899c804b19f43e487c50f0a3e94353818f011e19cc2ad88e7128a25dc1a383a2801b16940d180230cfa1f14353918d134a0d1c14983170019008e4d387211351005e00e81d5043a129c0b081511ef64ad4004834d04064cac02891af03ca009400b80290b4a008c018803b0146269c4d48951017e267201dc7c90f8a1e14353918d031d00c604e896f0a1e25c2014c19721d1005e00b82750062038c01d812a804b05847c385cd008208f40c4401d856a08740de92b500120d34253820326563dec0c981970a2e0c1c308865524860074304802500c23d5411d85df017500760b0821d0cde007401484e2804f194434a40078ba2001a008c0270021010e05880108077174402a40398ba20132017c02f002100de0238010806b01ac008400180020042019c71f002100ae2e88252805301c400840258ba241c2011c5c1002100862df8010803f16ec008401d8b3a004200dc59b0021005e14d8010802b17d40084013a14e0492003cf11000e1a6c0018034800f1a6c10e84a706aa137c12886590946064c0cb8daf1dc6096c003910d1fb60e1a008c01309be004c0088017172d004e009801d013200444ae4013802a006c0088019151a0ac40aa85ff002612ca00ec021002a006c05581b9002a006c00f82790d5a0d1c7ef801d0c8100860088b96802b00540108011023606c200ac0150043004405040158022005426d8b96802b00445af932b0022088c00d8a8d068a0fa4325801120a60e847dd8b1b023a278a008c011003618dc0118025002a00845f140158036074c00883230c6e0ac400a40258ca2008c012802914021a6c3ca4029804a006c0e990f30f663cbc3dc875d0e56008c0088637077649bc30384df174a056c88e4025803643cc3d98f2f1f8a1ee43ae872b09c2004431b84611e3200944ea83bb24de4bcc30386fb09be2ca2012c4e10036118433586370b96255c1e780f115a9008e26d80110046006c0e9836f1345008e0b2801a80432b2c33a401d93e604a45944011803a136c008401d8022006c31b801d1546138433a8a7d1e7e1eca00ec011003a054401b4011803a054400d86370cea1ecc7e28f0500424a940e9801b0c6e2a8c56384611e32480c0088a7d15323f0401c4021803618dc33a87b31e0a1a5c005801d02a200a456380391fbe19041ab81e5025200ac2e3917d0042008c0124029803618dc33a87b31e0a1ee439591230075007600d8637003a00a401986750f721ecc3958f05007200ee26c84d5007628544f9905313a900ee00d86371786447498b86848073049c50a8ac68067136c00e4029803a006c31b84db0cea1ecc782930d158e3f7c3208129005629f48298a98803b006c31b91090036074c1b78978802f007400d8203002d006e00d8203158a00cc61283450446190c34087c51e363e940148be108e22682019c4df003500a600d84670cda05ac4d0401b803600a42708c24805326840148ac5178211f40dc4029805200cc0b38be080672f04232801b09c230944d0864b02ee073200dc02902a22f045a68033184a006c3a28be08037006c0b38028806700cc26d8be080672d345e08bff134206ac5a192e880372d34014815117822b140198be107aa239c3b28faf0e661f2c2318c2500362984786822280370d6c5e080e90036070460b4033958a2f044d081b909b611f46124029806630943288bc106b613845a6869b0f2a025451184a3072a00a477740378d3643f2019d2a5158a2f045ff847d134100a67f9926907560ea401180751d2a1c542074027820e2822008c09b00221f142d3401f813602da00ec67b000600ea009cf730025006600b801d003e00cc19f805d0032005c4d280390c660a94334802700e6020a00fc01d003e0722013c4df0039007e00b801f129e00744d280270a6600a4019c4db12f900a6014899b23d60e443238522804f005c4d281d30066264c31784ef003e253c32387fb0fee0174334865b0f461e843d68fa50e961aac013897d07aa119447b88e71fa61e641c9815702b20a9c19286a106d23d1a019c01d002e269400f894f0052266c32785c308fe02042d090cb204e151434d89a10066128c22081471dee25841ff83f50ec2010c4be40298c8e0b8c4c990cb0a661e7429287850bfe4cca013c4db0039007e270801d83a6005c4d289a90c8601741a28695009200741d087c90f8e1c04399801f006e)) (q (ReplayFast.packedGroup 1 0xab400282e7063e0bac104919b00be011400580110b9206042648118800b0014005c609001500160008005001a006c01a400d801e00340044005828a) (ReplayFast.packedGroup 0 0xe000c00580010012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26435 : (runProg 6 (evenMask 217) (s26435,get4 s26435 0) p26435).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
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
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h44 h46 h64 h78 h79 h86 h91 h96 h106 h111 h112 h124 h126
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26435 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4046 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1002 68),Z5288,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1963,(R Z5849 u112 112),Z1963,Z1963⟩,⟨(R u57 Z2918 57),Z7305,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z193 1),(R (R Z4562 u106 106) u112 112),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1174,(R Z5540 u126 126),Z1174,Z1174⟩,⟨(R (R Z2210 u44 44) u47 47),Z6190,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7592 u30 30) u44 44),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z436,(R Z4785 u78 78),Z436,Z436⟩,⟨(R u91 Z1384 91),(R (R Z5691 u112 112) u126 126),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2576,(R Z6529 u64 64),Z2576,Z2576⟩,⟨Z3540,(R (R Z7851 u46 46) u64 64),Z3540,Z3540⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R (R Z4883 u78 78) u112 112),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1726,(R Z5774 u106 106),Z1726,Z1726⟩,⟨(R u117 Z2748 117),(R (R Z6847 u30 30) u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4234,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1062 117),(R Z5307 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2001 u47 47),(R (R Z5869 u124 124) u126 126),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2939 121),Z7400,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u86 Z264 86),Z4626,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R Z1233 u96 96),Z5561,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2239,Z6298,Z2239,Z2239⟩,⟨Z3323,(R (R Z7651 u30 30) u64 64),Z3323,Z3323⟩⟩,⟨⟨(R Z515 u15 15),(R Z4820 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5716 u106 106),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2635,(R (R Z6568 u30 30) u64 64),Z2635,Z2635⟩,Z3615⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R (R Z4899 u78 78) u126 126),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1808,Z5790,Z1808,Z1808⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6977 u44 44),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4310,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1121 86),(R Z5374 u106 106),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2038,Z6006,Z2038,Z2038⟩,⟨Z2999,(R Z7439 u44 44),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z341 4),(R Z4686 u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1296,Z5580,Z1296,Z1296⟩,⟨(R u111 Z2334 111),(R Z6362 u30 30),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3382,Z7706,Z3382,Z3382⟩⟩,⟨⟨(R u68 Z580 68),(R Z4848 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1553,(R Z5741 u126 126),Z1553,Z1553⟩,⟨Z2681,(R Z6682 u44 44),Z2681,Z2681⟩,Z3677⟩,⟨⟨(R Z885 u22 22),Z5249,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u68 Z1854 68),(R Z5812 u126 126),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2836 117),(R Z7078 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4502 u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1150,(R Z5413 u126 126),Z1150,Z1150⟩,⟨(R u57 Z2089 57),(R Z6098 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R Z7479 u44 44) u46 46),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4727 u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1334,(R Z5666 u106 106),Z1334,Z1334⟩,⟨(R u111 (R u79 Z2447 79) 111),(R Z6453 u30 30),(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨Z3430,(R (R Z7787 u44 44) u46 46),Z3430,Z3430⟩⟩,⟨⟨(R u79 Z637 79),(R (R (R Z4866 u78 78) u106 106) u126 126),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u32 Z1612 32),(R (R Z5758 u106 106) u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u53 Z2728 53),(R Z6747 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3733⟩,⟨⟨(R u91 Z954 91),(R Z5271 u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u117 Z1909 117),(R Z5833 u126 126),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2897,(R (R Z7163 u44 44) u46 46),Z2897,Z2897⟩,(R Z4017 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4192,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1010 68),(R Z5292 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1968,(R Z5855 u126 126),Z1968,Z1968⟩,⟨(R u57 Z2926 57),(R Z7339 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4570 u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1179,(R Z5545 u106 106),Z1179,Z1179⟩,⟨(R Z2215 u47 47),(R Z6214 u44 44),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u111 Z3245 111),(R Z7632 u64 64),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨Z459,(R Z4791 u78 78),Z459,Z459⟩,⟨(R u91 Z1389 91),(R Z5703 u126 126),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2599,(R Z6537 u30 30),Z2599,Z2599⟩,Z3563⟩,⟨⟨(R u79 Z739 79),(R (R (R Z4887 u78 78) u112 112) u126 126),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1761,(R Z5778 u106 106),Z1761,Z1761⟩,⟨(R u117 Z2752 117),(R (R Z6880 u46 46) u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4247 u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5311 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2010,(R Z5914 u30 30),Z2010,Z2010⟩,⟨(R u121 Z2945 121),(R Z7410 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z291,(R Z4653 u112 112),Z291,Z291⟩,⟨(R u57 Z1254 57),Z5565,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6310 u30 30),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3337,(R Z7666 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R (R Z4824 u78 78) u126 126),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R Z1469 u30 30),Z5721,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2649,(R Z6600 u64 64),Z2649,Z2649⟩,Z3632⟩,⟨⟨(R u32 Z772 32),(R (R Z4903 u78 78) u126 126),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1816,(R Z5794 u126 126),Z1816,Z1816⟩,⟨(R u53 Z2808 53),(R (R Z7000 u30 30) u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3862⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4386,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u86 Z1125 86),Z5382,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2059,(R Z6026 u64 64),Z2059,Z2059⟩,⟨(R u57 Z3010 57),(R Z7444 u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4694,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1311 u30 30),(R (R Z5584 u124 124) u126 126),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126),(R Z6386 u46 46),(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126),(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126)⟩,⟨Z3388,(R Z7725 u44 44),Z3388,Z3388⟩⟩,⟨⟨(R u68 Z587 68),(R Z4853 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1568,Z5746,Z1568,Z1568⟩,⟨(R Z2713 u124 124),(R (R Z6698 u46 46) u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3691⟩,⟨⟨(R u86 Z895 86),Z5257,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u68 Z1862 68),(R Z5816 u126 126),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2846 117),(R Z7108 u30 30),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4511,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1155,(R Z5522 u106 106),Z1155,Z1155⟩,⟨(R u121 Z2123 121),Z6114,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7502 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4770 u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1338,(R (R Z5670 u106 106) u126 126),Z1338,Z1338⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6470,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3458,(R Z7798 u44 44),Z3458,Z3458⟩⟩,⟨⟨Z644,(R Z4871 u78 78),Z644,Z644⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5762 u106 106),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u53 Z2734 53),(R Z6778 u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3739⟩,⟨⟨Z970,(R Z5276 u106 106),Z970,Z970⟩,⟨(R u117 Z1917 117),(R Z5837 u126 126),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2903,(R Z7197 u44 44),Z2903,Z2903⟩,(R Z4029 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4212,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1016 68),(R Z5297 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1973,(R Z5861 u124 124),Z1973,Z1973⟩,⟨(R u121 Z2930 121),(R (R Z7358 u30 30) u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4586 u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1190 32),(R (R Z5549 u106 106) u126 126),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u111 Z2221 111),Z6250,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R (R (R Z3311 u112 112) u124 124) u126 126),(R Z7642 u64 64),(R (R (R Z3311 u112 112) u124 124) u126 126),(R (R (R Z3311 u112 112) u124 124) u126 126)⟩⟩,⟨⟨Z466,(R (R Z4796 u78 78) u124 124),Z466,Z466⟩,⟨(R u91 Z1393 91),(R Z5707 u126 126),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2607,(R (R Z6549 u30 30) u44 44),Z2607,Z2607⟩,Z3589⟩,⟨⟨(R u79 Z743 79),(R (R Z4891 u78 78) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,(R Z5782 u106 106),Z1765,Z1765⟩,⟨(R u53 Z2756 53),Z6940,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4274 u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1107 86),(R Z5338 u126 126),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u111 Z2018 111),Z5970,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u57 Z2949 57),(R Z7424 u30 30),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u79 Z316 79),(R (R Z4664 u112 112) u124 124),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u121 Z1270 121),(R (R Z5569 u112 112) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6330 u44 44),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3352,(R (R Z7684 u46 46) u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z548 4),(R Z4840 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1481,(R Z5729 u124 124),Z1481,Z1481⟩,⟨Z2665,(R Z6626 u64 64),Z2665,Z2665⟩,Z3639⟩,⟨⟨(R Z780 u15 15),Z5226,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u4 Z1825 4),(R Z5801 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2818 53),(R (R Z7033 u46 46) u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4410 u124 124),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1129,(R Z5394 u124 124),Z1129,Z1129⟩,⟨(R Z2077 u112 112),Z6054,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7455,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4702 u126 126),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1325,Z5654,Z1325,Z1325⟩,⟨(R u111 Z2438 111),Z6406,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3415,(R (R Z7740 u30 30) u64 64),Z3415,Z3415⟩⟩,⟨⟨Z599,(R Z4858 u78 78),Z599,Z599⟩,⟨(R u79 Z1593 79),(R (R Z5750 u124 124) u126 126),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R Z2717 u124 124),Z6719,(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3710⟩,⟨⟨(R u86 Z908 86),(R Z5261 u112 112),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u53 Z1874 53),(R Z5822 u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2859,(R Z7123 u44 44),Z2859,Z2859⟩,(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4534,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1160,(R Z5529 u124 124),Z1160,Z1160⟩,⟨Z2145,(R Z6150 u44 44),Z2145,Z2145⟩,⟨(R (R Z3179 u46 46) u64 64),Z7533,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4776 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1370 91),(R Z5677 u124 124),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6490 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3489,(R (R Z7829 u46 46) u64 64),Z3489,Z3489⟩⟩,⟨⟨Z654,(R Z4875 u78 78),Z654,Z654⟩,⟨(R u65 Z1689 65),(R (R Z5766 u106 106) u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2738 117),(R Z6789 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3759⟩,⟨⟨(R u4 Z980 4),Z5280,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1945 u46 46),(R (R Z5841 u112 112) u126 126),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2907,(R (R Z7252 u30 30) u44 44),Z2907,Z2907⟩,(R Z4036 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4222,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5303,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1981,Z5865,Z1981,Z1981⟩,⟨(R u121 Z2934 121),(R (R Z7388 u44 44) u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z250,(R Z4615 u126 126),Z250,Z250⟩,⟨(R u86 Z1211 86),Z5555,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2225,(R Z6278 u46 46),Z2225,Z2225⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7646 u30 30),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4815 u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u32 Z1413 32),(R Z5711 u106 106),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2611,(R Z6561 u30 30),Z2611,Z2611⟩,Z3595⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R (R Z4895 u78 78) u124 124),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1788,(R (R (R Z5786 u106 106) u124 124) u126 126),Z1788,Z1788⟩,⟨(R u117 Z2780 117),Z6953,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4294,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1114 86),(R Z5363 u106 106),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2030,Z5986,Z2030,Z2030⟩,⟨(R u57 Z2953 57),Z7432,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z334,(R Z4672 u112 112),Z334,Z334⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5576,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u111 Z2322 111),(R Z6348 u64 64),(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z3359,(R (R Z7693 u30 30) u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z560 4),(R Z4844 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1498,(R (R Z5735 u112 112) u124 124),Z1498,Z1498⟩,⟨Z2671,(R Z6654 u44 44),Z2671,Z2671⟩,Z3647⟩,⟨⟨(R u65 Z840 65),(R Z5232 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1837 4),(R Z5808 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2822 53),(R Z7064 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4474 u106 106),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1135,(R (R Z5401 u112 112) u126 126),Z1135,Z1135⟩,⟨(R Z2081 u112 112),Z6077,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3061,(R Z7463 u44 44),Z3061,Z3061⟩⟩,⟨⟨(R u68 Z372 68),Z4718,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1329,Z5662,Z1329,Z1329⟩,⟨(R u111 (R u79 Z2442 79) 111),(R Z6434 u46 46),(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨Z3424,(R (R (R Z7759 u30 30) u44 44) u46 46),Z3424,Z3424⟩⟩,⟨⟨Z619,(R (R Z4862 u78 78) u106 106),Z619,Z619⟩,⟨(R u91 Z1597 91),(R (R Z5754 u106 106) u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u53 Z2723 53),(R Z6738 u30 30),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3716⟩,⟨⟨Z940,(R Z5266 u126 126),Z940,Z940⟩,⟨(R u117 Z1900 117),(R Z5829 u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2883 u64 64),(R (R Z7136 u30 30) u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4005 u78 78)⟩⟩,⟨⟨⟨Z175,(R Z4547 u126 126),Z175,Z175⟩,⟨Z1164,(R Z5535 u112 112),Z1164,Z1164⟩,⟨(R Z2160 u44 44),Z6170,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z7563 u46 46) u64 64),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4780 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1375 91),Z5682,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6506,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3501,(R (R Z7839 u46 46) u64 64),Z3501,Z3501⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4879 u78 78),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),(R (R Z5770 u106 106) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2742 117),(R Z6819 u30 30),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3778⟩,⟨⟨(R u4 Z987 4),Z5284,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1954,(R (R Z5845 u112 112) u126 126),Z1954,Z1954⟩,⟨Z2911,Z7293,Z2911,Z2911⟩,(R (R Z4042 u78 78) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4047 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1004 68),(R Z5289 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1964,(R (R (R Z5850 u112 112) u124 124) u126 126),Z1964,Z1964⟩,⟨(R u57 Z2920 57),(R Z7306 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4564 u106 106) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1176,(R Z5542 u106 106),Z1176,Z1176⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6193 u30 30),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7596 u30 30) u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z440,(R Z4788 u78 78),Z440,Z440⟩,⟨(R u91 Z1385 91),(R Z5692 u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2581,(R Z6530 u64 64),Z2581,Z2581⟩,Z3546⟩,⟨⟨(R u79 Z736 79),(R (R Z4884 u78 78) u112 112),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1729,(R Z5775 u106 106),Z1729,Z1729⟩,⟨(R u117 Z2749 117),Z6850,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4238,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1064 117),(R Z5308 u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2003 u47 47),(R Z5870 u124 124),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2942 121),(R Z7401 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u86 Z270 86),Z4634,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1235,Z5562,Z1235,Z1235⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z6302,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨Z3325,(R Z7655 u44 44),Z3325,Z3325⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4821 u78 78),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1447,Z5717,Z1447,Z1447⟩,⟨Z2639,Z6594,Z2639,Z2639⟩,Z3616⟩,⟨⟨(R u79 Z752 79),(R Z4900 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1813,Z5791,Z1813,Z1813⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6981 u64 64),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4374,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1122 86),(R (R Z5375 u106 106) u112 112),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2044,(R Z6010 u44 44),Z2044,Z2044⟩,⟨(R u57 Z3000 57),(R Z7440 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4688 u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1302,(R Z5581 u124 124),Z1302,Z1302⟩,⟨Z2346,Z6377,Z2346,Z2346⟩,⟨Z3384,(R Z7711 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u68 Z581 68),(R Z4850 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1555 32),Z5743,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2683,(R (R Z6686 u44 44) u64 64),Z2683,Z2683⟩,Z3684⟩,⟨⟨(R Z887 u22 22),Z5250,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u68 Z1857 68),Z5813,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2843 117),(R Z7081 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4506 u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1151,Z5414,Z1151,Z1151⟩,⟨(R u57 Z2093 57),(R Z6100 u64 64),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7482 u44 44) u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z387,(R Z4730 u126 126),Z387,Z387⟩,⟨Z1335,(R Z5667 u106 106),Z1335,Z1335⟩,⟨(R (R u111 Z2448 111) u112 112),(R Z6454 u30 30),(R (R u111 Z2448 111) u112 112),(R (R u111 Z2448 111) u112 112)⟩,⟨Z3441,(R (R Z7790 u44 44) u64 64),Z3441,Z3441⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4867 u78 78) u106 106),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u32 Z1614 32),(R (R Z5759 u106 106) u126 126),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u53 Z2729 53),(R Z6763 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3735⟩,⟨⟨(R u91 Z958 91),(R Z5273 u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1911 117),Z5834,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2900,(R (R Z7166 u44 44) u64 64),Z2900,Z2900⟩,(R Z4020 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4198,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1012 68),(R Z5294 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1970,Z5856,Z1970,Z1970⟩,⟨(R u57 Z2927 57),(R Z7342 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4574 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1180,(R Z5546 u106 106),Z1180,Z1180⟩,⟨(R u111 Z2216 111),(R Z6218 u46 46),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u111 Z3247 111),(R Z7633 u30 30),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨Z461,(R Z4793 u78 78),Z461,Z461⟩,⟨(R u91 Z1390 91),Z5704,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2600,(R Z6541 u30 30),Z2600,Z2600⟩,Z3566⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R (R Z4888 u78 78) u112 112),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R Z1762 u106 106),(R Z5779 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2753,(R Z6883 u64 64),Z2753,Z2753⟩,Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4250,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1103 86),(R Z5312 u126 126),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u111 Z2012 111),Z5954,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨Z2946,(R Z7418 u44 44),Z2946,Z2946⟩⟩,⟨⟨(R Z302 u15 15),(R Z4654 u112 112),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R Z1256 u27 27),(R Z5566 u112 112),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R (R Z2293 u112 112) u124 124),Z6318,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3339,(R Z7672 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u91 Z535 91),(R Z4825 u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1470 u30 30),(R Z5722 u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2658,Z6606,Z2658,Z2658⟩,Z3633⟩,⟨⟨(R u32 Z774 32),Z5199,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1817,(R Z5797 u112 112),Z1817,Z1817⟩,⟨(R u53 Z2809 53),Z7003,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3863⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4390,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u86 Z1126 86),Z5385,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2066,(R Z6028 u64 64),Z2066,Z2066⟩,⟨(R u57 Z3011 57),(R (R Z7448 u30 30) u44 44),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4696,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1315,(R Z5585 u124 124),Z1315,Z1315⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),Z6394,(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,⟨Z3390,(R (R Z7726 u44 44) u64 64),Z3390,Z3390⟩⟩,⟨⟨(R u68 Z589 68),(R Z4855 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1590 91),(R Z5747 u124 124),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2714 u124 124),(R (R Z6700 u46 46) u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3692⟩,⟨⟨Z899,(R Z5258 u106 106),Z899,Z899⟩,⟨(R u68 Z1863 68),(R Z5819 u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2847 117),Z7112,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4514 u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1156,Z5523,Z1156,Z1156⟩,⟨(R u121 Z2125 121),Z6126,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7511 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4773 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1339,(R Z5671 u106 106),Z1339,Z1339⟩,⟨(R (R (R Z2479 u44 44) u47 47) u64 64),(R Z6474 u44 44),(R (R (R Z2479 u44 44) u47 47) u64 64),(R (R (R Z2479 u44 44) u47 47) u64 64)⟩,⟨Z3469,(R (R Z7814 u46 46) u64 64),Z3469,Z3469⟩⟩,⟨⟨Z645,(R Z4872 u78 78),Z645,Z645⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5763 u106 106),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u53 Z2735 53),Z6781,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3741⟩,⟨⟨(R u4 Z973 4),Z5277,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1919,(R Z5838 u112 112),Z1919,Z1919⟩,⟨Z2904,(R Z7201 u64 64),Z2904,Z2904⟩,(R Z4030 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4214 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,Z5298,Z1023,Z1023⟩,⟨Z1974,(R Z5862 u126 126),Z1974,Z1974⟩,⟨(R u121 Z2931 121),(R (R Z7361 u30 30) u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z225,Z4590,Z225,Z225⟩,⟨(R u32 Z1191 32),(R Z5550 u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u111 Z2222 111),(R Z6253 u30 30),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R (R (R Z3312 u96 96) u124 124) u126 126),(R Z7643 u30 30),(R (R (R Z3312 u96 96) u124 124) u126 126),(R (R (R Z3312 u96 96) u124 124) u126 126)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4797 u78 78) u126 126),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1394,(R Z5708 u106 106),Z1394,Z1394⟩,⟨Z2608,(R (R Z6550 u30 30) u44 44),Z2608,Z2608⟩,Z3591⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R (R Z4892 u78 78) u126 126),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1776,(R (R Z5783 u106 106) u124 124),Z1776,Z1776⟩,⟨(R u53 Z2758 53),(R Z6941 u44 44),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4278,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1108 86),(R Z5353 u106 106),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u111 Z2021 111),Z5974,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2950 57),Z7426,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u79 Z321 79),(R (R Z4666 u112 112) u126 126),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u121 Z1271 121),(R (R Z5570 u112 112) u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6334 u46 46),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3353,(R Z7687 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z551 4),(R Z4841 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1487,(R Z5730 u126 126),Z1487,Z1487⟩,⟨Z2666,(R Z6634 u44 44),Z2666,Z2666⟩,Z3641⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z5227,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u4 Z1828 4),(R Z5804 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2819 53),(R Z7036 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4414 u126 126),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1131,(R Z5395 u126 126),Z1131,Z1131⟩,⟨(R Z2078 u112 112),(R Z6061 u30 30),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z3039 121),(R Z7456 u44 44),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4703 u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1326,(R Z5656 u112 112),Z1326,Z1326⟩,⟨(R u111 Z2439 111),(R Z6409 u30 30),(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3417,(R (R Z7747 u30 30) u64 64),Z3417,Z3417⟩⟩,⟨⟨Z605,(R (R Z4859 u78 78) u106 106),Z605,Z605⟩,⟨Z1594,(R Z5751 u124 124),Z1594,Z1594⟩,⟨(R Z2718 u124 124),Z6725,(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3712⟩,⟨⟨Z914,Z5263,Z914,Z914⟩,⟨(R u53 Z1879 53),Z5823,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2878,(R Z7127 u64 64),Z2878,Z2878⟩,(R Z3987 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4538,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1161,(R Z5530 u126 126),Z1161,Z1161⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6154 u46 46),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7540,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4777 u78 78) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1372 91),(R Z5678 u126 126),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6492 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3495,(R Z7832 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z657,(R (R Z4876 u78 78) u112 112),Z657,Z657⟩,⟨(R u65 Z1692 65),(R Z5767 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2739 117),(R Z6792 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3760⟩,⟨⟨(R u4 Z982 4),Z5281,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1949 u46 46),(R Z5842 u112 112),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2908,(R (R Z7256 u30 30) u64 64),Z2908,Z2908⟩,(R (R Z4038 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4224,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5304 u124 124),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1984,(R (R Z5866 u124 124) u126 126),Z1984,Z1984⟩,⟨(R u121 Z2936 121),(R (R Z7391 u44 44) u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z251 u22 22),Z4618,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u86 Z1212 86),(R Z5556 u124 124),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u111 Z2226 111),Z6286,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126),(R (R Z7647 u30 30) u44 44),(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126),(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4816 u78 78) u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1418 u27 27),(R Z5713 u106 106),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2613,(R Z6562 u30 30),Z2613,Z2613⟩,Z3596⟩,⟨⟨(R u79 Z748 79),(R (R Z4896 u78 78) u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1789,(R (R Z5787 u106 106) u124 124),Z1789,Z1789⟩,⟨(R u117 Z2782 117),(R Z6970 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4298,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1116 86),Z5364,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2032,(R Z5989 u30 30),Z2032,Z2032⟩,⟨(R u57 Z2954 57),(R Z7433 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4674,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),Z5577,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 Z2323 111),Z6350,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3372,(R (R Z7696 u30 30) u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u4 Z563 4),(R Z4845 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1499,(R (R Z5736 u112 112) u126 126),Z1499,Z1499⟩,⟨Z2677,(R Z6658 u46 46),Z2677,Z2677⟩,Z3651⟩,⟨⟨(R u65 Z845 65),(R Z5233 u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1848 68),(R Z5809 u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2833 117),(R Z7067 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4486 u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1137,(R Z5402 u112 112),Z1137,Z1137⟩,⟨(R Z2082 u112 112),Z6078,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z7469 u44 44),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4722 u124 124) u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1330,(R Z5663 u106 106),Z1330,Z1330⟩,⟨(R u111 (R u79 Z2443 79) 111),Z6442,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨Z3425,(R (R (R Z7762 u30 30) u44 44) u64 64),Z3425,Z3425⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4863 u78 78) u106 106),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R Z5755 u106 106),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R u53 Z2724 53),Z6740,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3718⟩,⟨⟨(R Z941 u27 27),(R Z5268 u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u117 Z1903 117),(R Z5830 u126 126),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2892,Z7139,Z2892,Z2892⟩,(R Z4008 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4550,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1165,Z5537,Z1165,Z1165⟩,⟨(R Z2161 u46 46),Z6174,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3211,(R Z7568 u30 30),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4781 u78 78) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1376 91),(R Z5685 u126 126),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6514 u44 44),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3503,(R Z7842 u64 64),Z3503,Z3503⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z4880 u78 78) u124 124),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u65 Z1703 65),(R (R (R Z5771 u106 106) u112 112) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2744 117),(R Z6828 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3780⟩,⟨⟨(R u4 Z989 4),(R Z5285 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1957,(R Z5846 u112 112),Z1957,Z1957⟩,⟨(R u57 Z2914 57),(R Z7297 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R (R Z4043 u78 78) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4048 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1006 68),(R Z5290 u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1965,(R (R Z5851 u112 112) u124 124),Z1965,Z1965⟩,⟨(R u57 Z2921 57),(R Z7331 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4566 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1177,(R Z5543 u106 106),Z1177,Z1177⟩,⟨(R Z2213 u44 44),Z6206,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z3237 u47 47),(R Z7604 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z446,(R (R Z4789 u78 78) u106 106),Z446,Z446⟩,⟨(R u91 Z1387 91),(R Z5700 u126 126),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2582,(R Z6533 u30 30),Z2582,Z2582⟩,Z3550⟩,⟨⟨(R u79 Z737 79),(R (R Z4885 u78 78) u112 112),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1735,(R (R Z5776 u106 106) u124 124),Z1735,Z1735⟩,⟨(R u117 Z2750 117),(R (R Z6874 u44 44) u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4242 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1065 117),Z5309,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2007,(R Z5871 u126 126),Z2007,Z2007⟩,⟨(R u121 Z2943 121),(R Z7406 u44 44),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4642 u126 126),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u57 Z1242 57),(R Z5563 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2290 u106 106) u112 112),Z6306,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3327,(R Z7656 u46 46),Z3327,Z3327⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4822 u78 78),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1459,(R Z5718 u112 112),Z1459,Z1459⟩,⟨Z2647,(R Z6597 u64 64),Z2647,Z2647⟩,Z3619⟩,⟨⟨Z758,(R (R (R Z4901 u78 78) u124 124) u126 126),Z758,Z758⟩,⟨Z1814,Z5792,Z1814,Z1814⟩,⟨Z2806,(R Z6988 u46 46),Z2806,Z2806⟩,Z3860⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4378,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1123 86),(R (R Z5379 u106 106) u124 124),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2052,(R Z6014 u46 46),Z2052,Z2052⟩,⟨(R u57 Z3001 57),Z7442,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4690,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1309 u30 30),(R Z5582 u126 126),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),Z6379,(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,⟨Z3385,(R Z7713 u44 44),Z3385,Z3385⟩⟩,⟨⟨(R u68 Z583 68),(R Z4851 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1557 32),(R Z5744 u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2693,(R (R Z6688 u44 44) u64 64),Z2693,Z2693⟩,Z3686⟩,⟨⟨Z888,(R Z5251 u112 112),Z888,Z888⟩,⟨(R u68 Z1859 68),(R (R Z5814 u124 124) u126 126),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2844 117),Z7084,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4509,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1152,(R Z5416 u124 124),Z1152,Z1152⟩,⟨(R u57 Z2095 57),Z6106,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7485 u46 46) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4732 u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1336,(R Z5668 u106 106),Z1336,Z1336⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R Z6456 u30 30),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3443,(R (R Z7793 u46 46) u64 64),Z3443,Z3443⟩⟩,⟨⟨(R u79 Z639 79),(R Z4868 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u32 Z1623 32),(R Z5760 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u53 Z2731 53),(R Z6769 u30 30),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3737⟩,⟨⟨(R u91 Z961 91),(R (R Z5274 u106 106) u124 124),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u117 Z1913 117),(R (R Z5835 u124 124) u126 126),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2901,(R (R Z7169 u46 46) u64 64),Z2901,Z2901⟩,(R Z4026 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4206,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1013 68),(R (R Z5295 u112 112) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1971,Z5859,Z1971,Z1971⟩,⟨(R u57 Z2928 57),(R Z7352 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4578 u106 106) u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1181,(R Z5547 u106 106),Z1181,Z1181⟩,⟨Z2219,Z6226,Z2219,Z2219⟩,⟨(R u111 Z3254 111),Z7637,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z462,(R Z4794 u78 78),Z462,Z462⟩,⟨(R u91 Z1391 91),(R (R Z5705 u124 124) u126 126),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2601,(R Z6545 u30 30),Z2601,Z2601⟩,Z3570⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R Z4889 u78 78),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R Z1763 u106 106),(R (R Z5780 u106 106) u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2754 53),(R Z6931 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4251,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1104 86),(R Z5330 u106 106),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2013,Z5958,Z2013,Z2013⟩,⟨(R u57 Z2947 57),Z7421,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4658 u112 112),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5567 u112 112),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z6322,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3341,(R Z7677 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z4838 u78 78),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R Z1471 u30 30),(R Z5723 u126 126),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2660,(R Z6614 u46 46),Z2660,Z2660⟩,Z3635⟩,⟨⟨(R u32 Z777 32),Z5224,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1818,(R (R Z5799 u112 112) u124 124),Z1818,Z1818⟩,⟨(R u53 Z2810 53),(R Z7008 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3864⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4398,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1127 86),(R Z5388 u126 126),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2068,Z6034,Z2068,Z2068⟩,⟨(R u57 Z3013 57),(R (R Z7449 u30 30) u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4698 u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1316,(R Z5586 u126 126),Z1316,Z1316⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),(R Z6398 u64 64),(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨Z3412,(R (R Z7729 u46 46) u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4856 u78 78) u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z5748 u126 126),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2715,(R Z6710 u64 64),Z2715,Z2715⟩,Z3707⟩,⟨⟨(R u86 Z901 86),Z5259,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u68 Z1864 68),(R (R Z5820 u112 112) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2848 117),(R Z7114 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4518,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1157,Z5524,Z1157,Z1157⟩,⟨(R u121 Z2126 121),(R Z6129 u30 30),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7521 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4774 u78 78) u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1340,Z5672,Z1340,Z1340⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6478 u46 46),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3470,(R Z7822 u64 64),Z3470,Z3470⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4873 u78 78) u124 124),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u1 Z1663 1),(R Z5764 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2736 53),(R Z6783 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3756⟩,⟨⟨(R u4 Z976 4),(R Z5278 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1924,(R Z5839 u112 112),Z1924,Z1924⟩,⟨Z2905,(R Z7228 u30 30),Z2905,Z2905⟩,(R Z4032 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4218,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1038 53),(R Z5301 u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1976,(R Z5863 u124 124),Z1976,Z1976⟩,⟨(R u121 Z2932 121),(R Z7365 u44 44),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z228,(R Z4610 u124 124),Z228,Z228⟩,⟨(R u32 Z1202 32),(R Z5552 u112 112),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2223,(R Z6254 u30 30),Z2223,Z2223⟩,⟨(R (R (R (R Z3313 u96 96) u112 112) u124 124) u126 126),(R Z7644 u30 30),(R (R (R (R Z3313 u96 96) u112 112) u124 124) u126 126),(R (R (R (R Z3313 u96 96) u112 112) u124 124) u126 126)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4798 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u32 Z1405 32),(R Z5709 u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2609,(R (R Z6553 u30 30) u46 46),Z2609,Z2609⟩,Z3593⟩,⟨⟨(R u79 Z745 79),(R Z4893 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1782,(R (R Z5784 u106 106) u126 126),Z1782,Z1782⟩,⟨(R u53 Z2759 53),Z6944,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4286 u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1110 86),Z5354,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u111 Z2023 111),Z5978,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u57 Z2951 57),(R Z7429 u44 44),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z327 79),(R (R Z4668 u112 112) u126 126),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5571 u112 112),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6342,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3355,(R Z7688 u30 30),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4842 u78 78) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1495,Z5731,Z1495,Z1495⟩,⟨Z2667,Z6646,Z2667,Z2667⟩,Z3642⟩,⟨⟨(R u1 Z814 1),(R Z5228 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1831 4),(R Z5805 u126 126),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2820 53),(R Z7048 u44 44),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4418,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1132,(R Z5398 u112 112),Z1132,Z1132⟩,⟨Z2079,(R Z6062 u30 30),Z2079,Z2079⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7457 u46 46),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4706,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1327,Z5659,Z1327,Z1327⟩,⟨(R u111 (R u79 Z2440 79) 111),Z6422,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨Z3418,(R (R Z7753 u30 30) u64 64),Z3418,Z3418⟩⟩,⟨⟨Z609,(R (R Z4860 u78 78) u106 106),Z609,Z609⟩,⟨(R u79 Z1595 79),(R Z5752 u126 126),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u53 Z2721 53),(R Z6730 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3713⟩,⟨⟨Z917,Z5264,Z917,Z917⟩,⟨(R u53 Z1885 53),(R Z5826 u126 126),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2880 u64 64),(R (R Z7132 u30 30) u44 44),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z3996 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4542 u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1162,Z5531,Z1162,Z1162⟩,⟨(R (R Z2158 u44 44) u46 46),Z6162,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7541 u44 44),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4778 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1373 91),Z5679,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6493 u30 30),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3498,(R (R Z7833 u44 44) u46 46),Z3498,Z3498⟩⟩,⟨⟨Z663,(R Z4877 u78 78),Z663,Z663⟩,⟨(R u65 Z1694 65),(R (R Z5768 u106 106) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2740 117),Z6795,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3762⟩,⟨⟨(R u4 Z984 4),(R Z5282 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1951,(R Z5843 u112 112),Z1951,Z1951⟩,⟨Z2909,(R Z7274 u46 46),Z2909,Z2909⟩,(R (R Z4040 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4228 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5305 u126 126),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R Z1998 u47 47),(R Z5867 u124 124),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2937 121),(R (R Z7394 u46 46) u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z254 u22 22),(R Z4622 u112 112),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u86 Z1221 86),(R Z5557 u126 126),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u111 Z2232 111),(R Z6292 u64 64),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3317,(R (R Z7648 u30 30) u46 46),Z3317,Z3317⟩⟩,⟨⟨Z493,(R Z4817 u78 78),Z493,Z493⟩,⟨(R u91 Z1422 91),(R (R Z5714 u106 106) u124 124),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2623,(R (R Z6565 u30 30) u64 64),Z2623,Z2623⟩,Z3613⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R Z4897 u78 78),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1803,(R (R Z5788 u106 106) u126 126),Z1803,Z1803⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z6972 u30 30),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,Z3841⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4302 u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1117 86),(R Z5366 u112 112),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2033,(R Z5990 u30 30),Z2033,Z2033⟩,⟨(R u57 Z2956 57),(R Z7434 u30 30),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4678,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1280 121),(R Z5578 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2325 111),Z6358,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3373,(R Z7701 u46 46),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4846 u78 78) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u86 Z1531 86),(R Z5737 u112 112),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2678,Z6666,Z2678,Z2678⟩,Z3671⟩,⟨⟨Z859,Z5234,Z859,Z859⟩,⟨(R u68 Z1851 68),Z5810,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2834 117),(R Z7072 u30 30),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4490,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1143,Z5407,Z1143,Z1143⟩,⟨Z2083,(R Z6082 u44 44),Z2083,Z2083⟩,⟨(R Z3074 u64 64),(R Z7474 u44 44),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4725 u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1331,(R Z5664 u106 106),Z1331,Z1331⟩,⟨(R u111 (R u79 Z2445 79) 111),(R Z6446 u64 64),(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨Z3427,(R (R (R Z7765 u30 30) u46 46) u64 64),Z3427,Z3427⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4864 u78 78) u106 106),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u79 Z1599 79),(R Z5756 u106 106),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u53 Z2725 53),(R Z6744 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3719⟩,⟨⟨(R Z942 u27 27),(R Z5269 u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u117 Z1905 117),Z5831,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2895,Z7146,Z2895,Z2895⟩,(R (R Z4012 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4554 u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1167,Z5538,Z1167,Z1167⟩,⟨(R (R Z2162 u44 44) u46 46),Z6178,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7577 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4782 u78 78) u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1377 91),Z5686,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6518 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3505,(R (R (R Z7845 u44 44) u46 46) u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4881 u78 78) u126 126),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1712,(R (R (R Z5772 u106 106) u112 112) u126 126),Z1712,Z1712⟩,⟨(R u117 Z2745 117),(R Z6838 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3782⟩,⟨⟨(R u4 Z990 4),Z5286,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1959,(R (R Z5847 u112 112) u124 124),Z1959,Z1959⟩,⟨(R u57 Z2916 57),Z7299,(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R (R Z4044 u78 78) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4190,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1008 68),Z5291,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1966,(R (R Z5852 u112 112) u126 126),Z1966,Z1966⟩,⟨(R u57 Z2922 57),(R Z7333 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4569 u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1178,(R (R Z5544 u106 106) u112 112),Z1178,Z1178⟩,⟨(R (R Z2214 u44 44) u47 47),Z6210,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u111 Z3243 111),(R (R Z7629 u46 46) u64 64),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨Z453,(R Z4790 u78 78),Z453,Z453⟩,⟨(R u91 Z1388 91),Z5701,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2585,(R Z6534 u30 30),Z2585,Z2585⟩,Z3559⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R (R (R Z4886 u78 78) u112 112) u124 124),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R Z1760 u106 106),(R (R Z5777 u106 106) u126 126),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2751 117),(R (R Z6877 u44 44) u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4246 u126 126),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5310 u124 124) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u111 Z2008 111),(R (R Z5872 u124 124) u126 126),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u121 Z2944 121),(R Z7407 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z281,Z4646,Z281,Z281⟩,⟨(R u57 Z1253 57),(R Z5564 u126 126),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R Z6309 u30 30),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨Z3331,(R Z7659 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u91 Z522 91),(R (R Z4823 u78 78) u124 124),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1464,Z5719,Z1464,Z1464⟩,⟨Z2648,(R Z6598 u64 64),Z2648,Z2648⟩,Z3620⟩,⟨⟨Z771,(R (R Z4902 u78 78) u124 124),Z771,Z771⟩,⟨Z1815,(R Z5793 u124 124),Z1815,Z1815⟩,⟨(R u53 Z2807 53),(R (R Z6996 u30 30) u44 44),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4382 u106 106),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u86 Z1124 86),(R Z5381 u106 106),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2053,Z6022,Z2053,Z2053⟩,⟨(R u57 Z3002 57),(R Z7443 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4692,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1310 u30 30),Z5583,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),(R Z6382 u44 44),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨Z3386,(R Z7722 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4852 u78 78) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1562 32),(R Z5745 u126 126),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2698,(R Z6694 u46 46),Z2698,Z2698⟩,Z3690⟩,⟨⟨(R Z890 u22 22),(R Z5256 u126 126),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u68 Z1860 68),(R Z5815 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2845 117),Z7087,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4510,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1153,(R Z5417 u126 126),Z1153,Z1153⟩,⟨(R u121 Z2121 121),Z6110,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7495,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4768 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1337,(R (R Z5669 u106 106) u124 124),Z1337,Z1337⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),Z6469,(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3445,(R Z7796 u64 64),Z3445,Z3445⟩⟩,⟨⟨(R u79 Z641 79),(R Z4870 u78 78),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5761 u106 106) u112 112),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u53 Z2732 53),(R Z6775 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3738⟩,⟨⟨Z966,(R (R Z5275 u106 106) u126 126),Z966,Z966⟩,⟨(R u117 Z1914 117),(R Z5836 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2902,(R Z7187 u64 64),Z2902,Z2902⟩,(R Z4028 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4210,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1015 68),(R (R Z5296 u112 112) u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1972,(R (R Z5860 u124 124) u126 126),Z1972,Z1972⟩,⟨(R u57 Z2929 57),(R (R Z7357 u30 30) u44 44),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4582 u106 106) u126 126),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1182,(R (R Z5548 u106 106) u124 124),Z1182,Z1182⟩,⟨(R u111 Z2220 111),Z6234,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3259,(R Z7639 u46 46),Z3259,Z3259⟩⟩,⟨⟨Z464,(R Z4795 u78 78),Z464,Z464⟩,⟨(R u91 Z1392 91),(R Z5706 u124 124),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2602,(R Z6546 u30 30),Z2602,Z2602⟩,Z3581⟩,⟨⟨(R u79 Z742 79),(R Z4890 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1764 u106 106),(R (R Z5781 u106 106) u126 126),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2755 53),Z6934,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4270,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1105 86),Z5331,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u111 Z2014 111),Z5966,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u57 Z2948 57),(R Z7422 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z315 79),(R (R Z4662 u112 112) u124 124),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u121 Z1268 121),(R Z5568 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2295,Z6326,Z2295,Z2295⟩,⟨Z3351,(R (R Z7681 u44 44) u64 64),Z3351,Z3351⟩⟩,⟨⟨Z546,(R (R Z4839 u78 78) u106 106),Z546,Z546⟩,⟨(R Z1472 u30 30),Z5724,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2661,Z6622,Z2661,Z2661⟩,Z3637⟩,⟨⟨(R u32 Z778 32),(R Z5225 u106 106),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u4 Z1822 4),(R (R Z5800 u112 112) u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2817 53),(R (R Z7030 u44 44) u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4406,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1128 86),(R Z5390 u112 112),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2072,Z6042,Z2072,Z2072⟩,⟨(R u121 Z3036 121),(R (R Z7452 u30 30) u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4701 u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1320,(R Z5653 u106 106),Z1320,Z1320⟩,⟨(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126),Z6402,(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126),(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126)⟩,⟨Z3413,(R (R Z7737 u30 30) u46 46),Z3413,Z3413⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4857 u78 78) u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1592 91),Z5749,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2716 u124 124),Z6716,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3708⟩,⟨⟨(R u86 Z903 86),Z5260,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1871,(R (R Z5821 u112 112) u126 126),Z1871,Z1871⟩,⟨Z2857,(R Z7117 u64 64),Z2857,Z2857⟩,(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4526 u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1158,(R Z5525 u112 112),Z1158,Z1158⟩,⟨(R u121 Z2128 121),(R Z6130 u30 30),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7530 u30 30) u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4775 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1368 91),(R Z5673 u112 112),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6486,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3488,(R (R Z7826 u44 44) u64 64),Z3488,Z3488⟩⟩,⟨⟨Z653,(R (R Z4874 u78 78) u126 126),Z653,Z653⟩,⟨(R u1 Z1666 1),(R (R Z5765 u106 106) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2737 117),Z6787,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3758⟩,⟨⟨(R u4 Z978 4),Z5279,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1937,(R (R Z5840 u112 112) u124 124),Z1937,Z1937⟩,⟨Z2906,(R Z7237 u64 64),Z2906,Z2906⟩,(R Z4034 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4220,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1041 53),Z5302,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1977,(R Z5864 u126 126),Z1977,Z1977⟩,⟨(R u121 Z2933 121),(R Z7384 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z249 u22 22),(R Z4614 u126 126),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R Z1205 u22 22),Z5554,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2224,(R Z6274 u44 44),Z2224,Z2224⟩,⟨(R (R (R Z3314 u96 96) u112 112) u126 126),(R Z7645 u30 30),(R (R (R Z3314 u96 96) u112 112) u126 126),(R (R (R Z3314 u96 96) u112 112) u126 126)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4814 u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u32 Z1407 32),(R (R Z5710 u106 106) u112 112),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2610,(R (R Z6554 u30 30) u46 46),Z2610,Z2610⟩,Z3594⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R Z4894 u78 78),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1787,(R Z5785 u106 106),Z1787,Z1787⟩,⟨(R u53 Z2761 53),(R Z6945 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4290,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1113 86),(R Z5356 u112 112),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2026,Z5982,Z2026,Z2026⟩,⟨(R u57 Z2952 57),(R Z7430 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z330,(R Z4670 u112 112),Z330,Z330⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5575 u126 126),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2320 u46 46),(R Z6346 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3357,(R (R Z7692 u30 30) u44 44),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z557 4),(R Z4843 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1496,(R Z5734 u112 112),Z1496,Z1496⟩,⟨Z2668,(R Z6650 u64 64),Z2668,Z2668⟩,Z3644⟩,⟨⟨(R u1 Z825 1),Z5231,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u4 Z1834 4),Z5807,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2821 53),(R Z7058 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4470,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1134,(R (R Z5400 u112 112) u124 124),Z1134,Z1134⟩,⟨(R Z2080 u112 112),Z6074,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7460 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4714 u126 126),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1328,(R Z5661 u126 126),Z1328,Z1328⟩,⟨(R u111 Z2441 111),(R Z6430 u44 44),(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3422,(R (R Z7758 u30 30) u64 64),Z3422,Z3422⟩⟩,⟨⟨Z618,(R (R (R Z4861 u78 78) u106 106) u112 112),Z618,Z618⟩,⟨(R u91 (R u79 Z1596 79) 91),(R Z5753 u106 106),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨(R u53 Z2722 53),Z6734,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3715⟩,⟨⟨(R Z938 u27 27),(R Z5265 u124 124),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u53 Z1888 53),Z5828,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2881 u64 64),(R (R Z7133 u30 30) u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4004 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4546 u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1163,(R Z5532 u106 106),Z1163,Z1163⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6166 u64 64),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z7560 u44 44) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4779 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1374 91),(R Z5680 u112 112),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6494 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3500,(R (R Z7836 u44 44) u64 64),Z3500,Z3500⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4878 u78 78),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),(R (R Z5769 u106 106) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2741 117),(R Z6817 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3763⟩,⟨⟨(R u4 Z986 4),(R Z5283 u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1952,(R (R Z5844 u112 112) u124 124),Z1952,Z1952⟩,⟨Z2910,(R (R Z7289 u46 46) u64 64),Z2910,Z2910⟩,(R (R Z4041 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4230,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5306,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2000,(R Z5868 u126 126),Z2000,Z2000⟩,⟨(R u121 Z2938 121),Z7399,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u86 Z257 86),(R Z4624 u112 112),(R u86 Z257 86),(R u86 Z257 86)⟩,⟨(R u86 Z1224 86),(R Z5559 u112 112),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u111 Z2233 111),Z6294,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3319,(R Z7650 u30 30),Z3319,Z3319⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4818 u78 78),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1423 91),(R (R Z5715 u106 106) u126 126),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2634,(R (R Z6566 u30 30) u64 64),Z2634,Z2634⟩,Z3614⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R (R Z4898 u78 78) u124 124),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1805,(R Z5789 u112 112),Z1805,Z1805⟩,⟨(R u117 Z2785 117),Z6976,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4306 u126 126),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1119 86),(R Z5373 u106 106),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2035,Z6002,Z2035,Z2035⟩,⟨(R u121 Z2981 121),Z7436,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4682 u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1288,(R Z5579 u126 126),Z1288,Z1288⟩,⟨(R u111 Z2332 111),(R Z6361 u30 30),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3375,(R Z7704 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4847 u78 78) u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),Z5738,(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,⟨Z2680,(R (R Z6674 u44 44) u46 46),Z2680,Z2680⟩,Z3675⟩,⟨⟨Z864,(R Z5248 u106 106),Z864,Z864⟩,⟨(R u68 Z1853 68),(R Z5811 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2835 117),(R Z7077 u44 44),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4498,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1146,Z5411,Z1146,Z1146⟩,⟨(R u57 Z2086 57),Z6094,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3075 u44 44) u64 64),(R Z7475 u46 46),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4726 u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1332,(R (R Z5665 u106 106) u112 112),Z1332,Z1332⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6450,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨Z3428,(R (R Z7768 u30 30) u64 64),Z3428,Z3428⟩⟩,⟨⟨(R Z625 u15 15),(R (R (R Z4865 u78 78) u106 106) u124 124),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u32 Z1611 32),(R Z5757 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u53 Z2726 53),Z6746,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3721⟩,⟨⟨(R u91 Z948 91),(R (R Z5270 u106 106) u112 112),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u117 Z1907 117),(R Z5832 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2896,(R Z7159 u46 46),Z2896,Z2896⟩,(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4558 u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1172,(R Z5539 u124 124),Z1172,Z1172⟩,⟨Z2189,Z6182,Z2189,Z2189⟩,⟨(R Z3233 u64 64),(R Z7583 u44 44),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4783 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1381 91),(R (R Z5690 u112 112) u124 124),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2560,Z6526,Z2560,Z2560⟩,⟨Z3536,(R (R Z7848 u44 44) u64 64),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z734 79),(R Z4882 u78 78),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1720,(R (R Z5773 u106 106) u112 112),Z1720,Z1720⟩,⟨(R u117 Z2747 117),(R (R Z6844 u30 30) u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3784⟩,⟨⟨(R u68 Z999 68),Z5287,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1961,(R (R Z5848 u112 112) u126 126),Z1961,Z1961⟩,⟨(R u57 Z2917 57),(R Z7303 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4045 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26435 ok26435)
