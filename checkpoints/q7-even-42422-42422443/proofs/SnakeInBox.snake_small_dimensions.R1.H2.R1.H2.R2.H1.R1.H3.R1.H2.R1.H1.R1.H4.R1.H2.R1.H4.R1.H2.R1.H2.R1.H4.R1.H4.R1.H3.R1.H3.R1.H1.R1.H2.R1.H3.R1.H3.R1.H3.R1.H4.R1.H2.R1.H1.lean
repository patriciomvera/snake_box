import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s38136 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3522869) (lf 972855590743687182) (lf 155653)) (node (lf 88859811084653856798556166) (lf 1008923973201428566) (lf 999913472794427440) (lf 88859811084653856798556166)) (node (lf 8117504253868195217548) (lf 1144030862041055286) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 108203214755541699262988326) (lf 1022435873004388378) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1138699) (lf 3375461) (lf 882786895388983316) (lf 1138699)) (node (lf 34637904994319) (lf 139647037456508) (lf 34637904994319) (lf 34637904994319)) (node (lf 14295916691) (lf 8486529196882861523002) (lf 14295916691) (lf 14295916691)) (node (lf 1663147) (lf 14764957752) (lf 1663147) (lf 1663147))) (node (node (lf 5704425491) (lf 1008900883457245228) (lf 990906277297782806) (lf 5704425491)) (node (lf 3825655849) (lf 7896017207143898185774) (lf 3825655849) (lf 3825655849)) (node (lf 135804116066455) (lf 8265123247394833252438) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056439) (lf 990873291277369356) (lf 2056439) (lf 2056439))) (node (node (lf 2214780943) (lf 125353386082358) (lf 108856349163552) (lf 2214780943)) (node (lf 15503777987) (lf 98964368441396) (lf 15503777987) (lf 15503777987)) (node (lf 8523620447) (lf 120955675107340) (lf 8523620447) (lf 8523620447)) (node (lf 3260675) (lf 990900779068473356) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335431) (lf 3350935) (lf 7674521155976508391444) (lf 1335431)) (node (lf 3825541157) (lf 1008926172224684122) (lf 120960775290942) (lf 3825541157)) (node (lf 14966939791) (lf 1080987063388209206) (lf 14966939791) (lf 14966939791)) (node (lf 7047274597) (lf 138001863180320) (lf 7047274597) (lf 7047274597))) (node (node (lf 42334217707533) (lf 3375473) (lf 693636808134836246) (lf 42334217707533)) (node (lf 62125695672337) (lf 1026915279751790636) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510599237843) (lf 954875279510765644) (lf 121510599237843) (lf 121510599237843)) (node (lf 15906676941) (lf 972885278296047684) (lf 15906676941) (lf 15906676941))) (node (node (lf 83573018345606) (lf 981880385204600878) (lf 936833390257373210) (lf 83573018345606)) (node (lf 1532077) (lf 8043618181331607306286) (lf 1532077) (lf 1532077)) (node (lf 6510288969) (lf 1080981566635507798) (lf 6510288969) (lf 6510288969)) (node (lf 1040503) (lf 693631312187310092) (lf 1040503) (lf 1040503))) (node (node (lf 10551960966120767406094) (lf 1008908577555300359) (lf 14764458016) (lf 10551960966120767406094)) (node (lf 14027399367) (lf 954862085371232308) (lf 14027399367) (lf 14027399367)) (node (lf 1843297) (lf 124809334865934) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 7305577264003856629774) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1351813) (lf 3211601) (lf 747678904554356756) (lf 1351813)) (node (lf 3959775243) (lf 1080987064797626464) (lf 990910678565584966) (lf 3959775243)) (node (lf 12396716473473078755400) (lf 8265060181606887161914) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132506789388489) (lf 124805576065060) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 783705509597364358) (lf 3506553) (lf 882787994900365334) (lf 783705509597364358)) (node (lf 12550840499) (lf 918828890305691692) (lf 12550840499) (lf 12550840499)) (node (lf 9003002018649834406084) (lf 1035940072803582028) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1958119) (lf 120960775381080) (lf 1958119) (lf 1958119))) (node (node (lf 14563877015) (lf 1144009971924451374) (lf 972862187813453850) (lf 14563877015)) (node (lf 13356277955) (lf 8043744282121173909550) (lf 13356277955) (lf 13356277955)) (node (lf 12765696389844703002698) (lf 1144034160576266330) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 206716105588792) (lf 972854491231813644) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 11476967587) (lf 1008918475777507404) (lf 120960775290912) (lf 11476967587)) (node (lf 13758980235) (lf 1026919679409291316) (lf 13758980235) (lf 13758980235)) (node (lf 15101305041) (lf 1022439171136667668) (lf 15101305041) (lf 15101305041)) (node (lf 3440927) (lf 990874390923231246) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1106053) (lf 3227993) (lf 990882087907393556) (lf 1106053)) (node (lf 11068532859376786292772) (lf 1144039658604183652) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 132505178579089) (lf 8412679170193105797178) (lf 132505178579089) (lf 132505178579089)) (node (lf 811051) (lf 124807723647024) (lf 811051) (lf 811051))) (node (node (lf 1204243) (lf 3506559) (lf 82467533226006) (lf 1204243)) (node (lf 12148056213) (lf 8855419034664868462636) (lf 12148056213) (lf 12148056213)) (node (lf 103367511432038939215052822) (lf 9371927890719907987540) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507057856721) (lf 639588117061419020) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 119859250946186) (lf 1144013270459334708) (lf 90163711868960) (lf 119859250946186)) (node (lf 125907840311491) (lf 1008901982364893230) (lf 125907840311491) (lf 125907840311491)) (node (lf 9224371956382669815962) (lf 1080990362728530022) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14093884496544902529118) (lf 936825693676109836) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 125905692565667) (lf 1008922873824018516) (lf 1044925280483262500) (lf 125905692565667)) (node (lf 121510062301387) (lf 102262903357494) (lf 121510062301387) (lf 121510062301387)) (node (lf 134706081112293) (lf 124809334931478) (lf 134706081112293) (lf 134706081112293)) (node (lf 3522861) (lf 891790796242812942) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 286727) (lf 3178809) (lf 990906276760911886) (lf 286727)) (node (lf 127005338427555) (lf 1026938371845161046) (lf 14764458040) (lf 127005338427555)) (node (lf 8707854109071898083468) (lf 1035945568885194806) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407277777063) (lf 1022439171539320858) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9597722763) (lf 3506533) (lf 999880487445446676) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 783720901484331052) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698569923) (lf 8855473085556978401338) (lf 14698569923) (lf 14698569923)) (node (lf 8389533805) (lf 124807857881150) (lf 8389533805) (lf 8389533805))) (node (node (lf 83418980840614172431630340) (lf 1080958477495304236) (lf 8191327228716233981974) (lf 83418980840614172431630340)) (node (lf 11511025036863824265240) (lf 9371756733043346669614) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9076770979996205891734) (lf 8412724221582542372950) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056419) (lf 675616912067182604) (lf 2056419) (lf 2056419))) (node (node (lf 6375612431) (lf 8321941511) (lf 122052099309600) (lf 6375612431)) (node (lf 1646665) (lf 8264979113515059462196) (lf 1646665) (lf 1646665)) (node (lf 8523604055) (lf 1044959917515800588) (lf 8523604055) (lf 8523604055)) (node (lf 3383707) (lf 8560226075896518934540) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597579) (lf 3227973) (lf 8559964871516177481748) (lf 1597579)) (node (lf 7046897705) (lf 1080983766262743130) (lf 127558113624126) (lf 7046897705)) (node (lf 1071978771065159878) (lf 1080989262411497526) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7047274537) (lf 138002668584992) (lf 7047274537) (lf 7047274537))) (node (node (lf 112711552835723) (lf 3482023) (lf 693636810148102166) (lf 112711552835723)) (node (lf 11216124826914795094032) (lf 1144008871808253996) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 121510330785941) (lf 8486466156383682871372) (lf 121510330785941) (lf 121510330785941)) (node (lf 1957999) (lf 1044959921273897028) (lf 1957999) (lf 1957999))) (node (node (lf 1253401) (lf 1026916381478387758) (lf 1044919782924877850) (lf 1253401)) (node (lf 34638576148527) (lf 837765196524503086) (lf 34638576148527) (lf 34638576148527)) (node (lf 119311441764553) (lf 8486511200076538052698) (lf 119311441764553) (lf 119311441764553)) (node (lf 8523800679) (lf 7969687071156861091852) (lf 8523800679) (lf 8523800679))) (node (node (lf 270361) (lf 1035930175722176517) (lf 936856480001851424) (lf 270361)) (node (lf 14564270277) (lf 8855401024664405458996) (lf 14564270277) (lf 14564270277)) (node (lf 53332287299617) (lf 124804502126612) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227925) (lf 8191020979543525720078) (lf 3227925) (lf 3227925)))) (node (node (node (lf 188423) (lf 3375445) (lf 882786895388737556) (lf 188423)) (node (lf 11611234443) (lf 123153624596487) (lf 8191327260602071187536) (lf 11611234443)) (node (lf 12396716473473078722576) (lf 918836586887086138) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8855486620552901755048) (lf 1022431475628900388) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3288473615) (lf 3375485) (lf 120956345647126) (lf 3288473615)) (node (lf 12550824083) (lf 8265096202707324796972) (lf 12550824083) (lf 12550824083)) (node (lf 9003002017000365523092) (lf 1144026463994871884) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1958063) (lf 1130525566756962392) (lf 1958063) (lf 1958063))) (node (node (lf 483355) (lf 954862085975212084) (lf 7674728324857902694426) (lf 483355)) (node (lf 8338874188302428700867) (lf 8855401021365870575662) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 104576584825607806998102042) (lf 9371972933313251541088) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1007707) (lf 738667307924226060) (lf 1007707) (lf 1007707))) (node (node (lf 12013887651) (lf 1080976069815566412) (lf 127558113624096) (lf 12013887651)) (node (lf 14698504387) (lf 9371981916323250487348) (lf 14698504387) (lf 14698504387)) (node (lf 843875) (lf 1130488178931875862) (lf 843875) (lf 843875)) (node (lf 3195173) (lf 6125012664882062114830) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1646727) (lf 3391835) (lf 81368021598228) (lf 1646727)) (node (lf 11611234469) (lf 126452763689062) (lf 11611234469) (lf 11611234469)) (node (lf 1728595) (lf 9371909862027747311674) (lf 1728595) (lf 1728595)) (node (lf 1941731) (lf 15235514416) (lf 1941731) (lf 1941731))) (node (node (lf 10134659219) (lf 119855693643783) (lf 120956345843734) (lf 10134659219)) (node (lf 31339772796967) (lf 8855446056262632734764) (lf 31339772796967) (lf 31339772796967)) (node (lf 122610110881991) (lf 1008922873085821012) (lf 122610110881991) (lf 122610110881991)) (node (lf 974947) (lf 990869992742436876) (lf 974947) (lf 974947))) (node (node (lf 2214813709) (lf 112155286749191) (lf 936838887815544864) (lf 2214813709)) (node (lf 125908377247941) (lf 1026916380874407982) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709890928845) (lf 1022398488668962828) (lf 123709890928845) (lf 123709890928845)) (node (lf 115457101795695841518534718) (lf 1044912086343614476) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6641602578041397330052) (lf 1080980467862077524) (lf 91263626313766) (lf 6641602578041397330052)) (node (lf 121509793849485) (lf 981896874993221686) (lf 121509793849485) (lf 121509793849485)) (node (lf 134705812644005) (lf 84669039378458) (lf 134705812644005) (lf 134705812644005)) (node (lf 3178801) (lf 999877188910317582) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548883) (lf 3359035) (lf 999920073085534222) (lf 548883)) (node (lf 1035923583082487942) (lf 1080981565829988359) (lf 120960238354488) (lf 1035923583082487942)) (node (lf 14966988999) (lf 1008926169741606966) (lf 14966988999) (lf 14966988999)) (node (lf 135805189808295) (lf 124805710135328) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10403045515) (lf 3457383) (lf 990906277163565076) (lf 10403045515)) (node (lf 1071952929991475342) (lf 8486313016404165951532) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48933972369429) (lf 9372026955618059157562) (lf 48933972369429) (lf 48933972369429)) (node (lf 7315693645) (lf 14764761150) (lf 7315693645) (lf 7315693645))) (node (node (lf 954846693886673028) (lf 95666437537838) (lf 8560289131788860375062) (lf 954846693886673028)) (node (lf 11585104751532957843482) (lf 981880382318624814) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332287348821) (lf 9371954913417183887446) (lf 53332287348821) (lf 53332287348821)) (node (lf 1859763) (lf 675616914080448524) (lf 1859763) (lf 1859763))) (node (node (lf 6375563287) (lf 139647037456438) (lf 118753161838624) (lf 6375563287)) (node (lf 7047028807) (lf 837768495059386420) (lf 7047028807) (lf 7047028807)) (node (lf 15101321431) (lf 1022401787338113038) (lf 15101321431) (lf 15101321431)) (node (lf 3260681) (lf 999920072951316492) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 693635710233821204) (lf 7158066364012550996100)) (node (lf 127554691580068) (lf 1144034161046044762) (lf 8560181070686570725444) (lf 127554691580068)) (node (lf 1071978771065127054) (lf 126452159529014) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7584161865) (lf 14764761120) (lf 7584161865) (lf 7584161865))) (node (node (lf 918828891447050372) (lf 3506547) (lf 990876590483390486) (lf 918828891447050372)) (node (lf 3959857203) (lf 8412553061706957799468) (lf 3959857203) (lf 3959857203)) (node (lf 121510599237781) (lf 8486484170782192386124) (lf 121510599237781) (lf 121510599237781)) (node (lf 8523735143) (lf 1044959921408114758) (lf 8523735143) (lf 8523735143))) (node (node (lf 5972893719) (lf 1080959575597105159) (lf 936833390257504282) (lf 5972893719)) (node (lf 69823216705583) (lf 9371864819434403758126) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709622493337) (lf 8855464095949909688410) (lf 123709622493337) (lf 123709622493337)) (node (lf 7986667575) (lf 738667307118886924) (lf 7986667575) (lf 7986667575))) (node (node (lf 6509830161) (lf 102263507877946) (lf 1044942872669356064) (lf 6509830161)) (node (lf 15638143177) (lf 8855419039062914973748) (lf 15638143177) (lf 15638143177)) (node (lf 1585320401054597152) (lf 124804502372372) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227927) (lf 6124994650483552600078) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1237127) (lf 3490133) (lf 120956211429396) (lf 1237127)) (node (lf 12550758563) (lf 1144037459110920199) (lf 999920078051590232) (lf 12550758563)) (node (lf 16174948557) (lf 8265096210403906191418) (lf 16174948557) (lf 16174948557)) (node (lf 909421) (lf 124805710282790) (lf 909421) (lf 909421))) (node (node (lf 5435957261) (lf 3473789) (lf 738672805482364950) (lf 5435957261)) (node (lf 31339638579221) (lf 8265105209906579554348) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106587159) (lf 8855401042256591503444) (lf 48934106587159) (lf 48934106587159)) (node (lf 62129454063665) (lf 127558584336488) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6107127827) (lf 1008905279020367879) (lf 8191291202118238208026) (lf 6107127827)) (node (lf 55531042021443) (lf 8412697177994545545262) (lf 55531042021443) (lf 55531042021443)) (node (lf 121510733439131) (lf 1080987064193646688) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056379) (lf 7305649320498383061004) (lf 2056379) (lf 2056379))) (node (node (lf 29140078338083) (lf 112159246745676) (lf 90163711967268) (lf 29140078338083)) (node (lf 44535388921869) (lf 918836583665713206) (lf 44535388921869) (lf 44535388921869)) (node (lf 1892579) (lf 124804636475414) (lf 1892579) (lf 1892579)) (node (lf 3162407) (lf 990876589946519566) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646725) (lf 3539291) (lf 120956211560468) (lf 1646725)) (node (lf 15906218149) (lf 131950321827952) (lf 15906218149) (lf 15906218149)) (node (lf 5704933395) (lf 8855419042361449857082) (lf 5704933395) (lf 5704933395)) (node (lf 1958115) (lf 107758783856696) (lf 1958115) (lf 1958115))) (node (node (lf 10403111059) (lf 94566925910060) (lf 120956345892886) (lf 10403111059)) (node (lf 31339772698647) (lf 8855464070661142249516) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 1026937271595335764) (lf 119311441649815) (lf 119311441649815)) (node (lf 811059) (lf 6051198665889813790732) (lf 811059) (lf 811059))) (node (node (lf 156132798840852) (lf 117656670355510) (lf 91263223513120) (lf 156132798840852)) (node (lf 8412670172895966150788) (lf 9371981913024715604014) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 121510666338508) (lf 124803965386764) (lf 121510666338508) (lf 121510666338508)) (node (lf 1148555360443678942) (lf 999876089398886412) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 8412526040113757855876) (lf 116557293256788) (lf 936839987327385638) (lf 8412526040113757855876)) (node (lf 130306960662733) (lf 112158508154934) (lf 130306960662733) (lf 130306960662733)) (node (lf 9003074085041039229092) (lf 124804904910874) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309873) (lf 78069486714894) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 675621310113693716) (lf 1335429)) (node (lf 3288670247) (lf 1144031961552699397) (lf 972891874627551294) (lf 3288670247)) (node (lf 14966988943) (lf 119855089664054) (lf 14966988943) (lf 14966988943)) (node (lf 9076843046387410583718) (lf 16844783648) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 13624369291) (lf 3391851) (lf 8191327227616722354196) (lf 13624369291)) (node (lf 62125695688749) (lf 954857684640120876) (lf 62125695688749) (lf 62125695688749)) (node (lf 1531272257522515988) (lf 8265096220299510841420) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 7315497005) (lf 138003608223806) (lf 7315497005) (lf 7315497005))) (node (node (lf 1237015) (lf 954858787440328750) (lf 84666153697306) (lf 1237015)) (node (lf 12550824091) (lf 1144009971319881774) (lf 12550824091) (lf 12550824091)) (node (lf 5973401625) (lf 9371972927815693402198) (lf 5973401625) (lf 5973401625)) (node (lf 16443547829) (lf 8559964867118130970636) (lf 16443547829) (lf 16443547829))) (node (node (lf 4228046863) (lf 981886982274367546) (lf 107756703432736) (lf 4228046863)) (node (lf 5973352521) (lf 8855355988668131672116) (lf 5973352521) (lf 5973352521)) (node (lf 140202699612375) (lf 1022408384407977998) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195149) (lf 6051198666989325418510) (lf 3195149) (lf 3195149)))) (node (node (node (lf 303109) (lf 3440973) (lf 7969687075554907602964) (lf 303109)) (node (lf 3154468899) (lf 1026943867054456839) (lf 8560262135479863541828) (lf 3154468899)) (node (lf 62127843418185) (lf 139646433460278) (lf 62127843418185) (lf 62127843418185)) (node (lf 128108608659657) (lf 138003608223776) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 9961448974183116652550) (lf 3408249) (lf 747680004065984534) (lf 9961448974183116652550)) (node (lf 3691405347) (lf 7896125292435443646508) (lf 3691405347) (lf 3691405347)) (node (lf 134705007206597) (lf 1008918475039309900) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114734831) (lf 124809335406672) (lf 17114734831) (lf 17114734831))) (node (node (lf 3825475609) (lf 95665833492487) (lf 84666556547098) (lf 3825475609)) (node (lf 8523341879) (lf 8412670156396781273134) (lf 8523341879) (lf 8523341879)) (node (lf 977398781112287384) (lf 1035947769384976474) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 139654554501334) (lf 76969974956044) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 3422855203) (lf 954875280114745420) (lf 972891874627551264) (lf 3422855203)) (node (lf 6107521035) (lf 8486511179185817124916) (lf 6107521035) (lf 6107521035)) (node (lf 15101321433) (lf 1130517865612050452) (lf 15101321433) (lf 15101321433)) (node (lf 3490077) (lf 7231799294908138962958) (lf 3490077) (lf 3490077)))) (node (node (node (lf 598021) (lf 3424599) (lf 738671706507608084) (lf 598021)) (node (lf 26941055131685) (lf 1080989263820882020) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206673) (lf 954865383906115642) (lf 15101206673) (lf 15101206673)) (node (lf 909411) (lf 1044959919260631078) (lf 909411) (lf 909411))) (node (node (lf 9731956877) (lf 3383707) (lf 7305658333195195957270) (lf 9731956877)) (node (lf 1387137825643986964) (lf 963864886579478572) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641372183) (lf 8412697198885266473044) (lf 52232641372183) (lf 52232641372183)) (node (lf 13577312604388730732592) (lf 6051171644292049518604) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 120409073868939) (lf 1080962875541815348) (lf 999920073890840602) (lf 120409073868939)) (node (lf 97926090784102505085681668) (lf 9371927869829187059758) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9224371956933029675210) (lf 9371981942711529554020) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 208915598884972) (lf 747674508118507532) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 88255274414891845003001860) (lf 963886877416013908) (lf 90164114685988) (lf 88255274414891845003001860)) (node (lf 12248998395249496195084) (lf 1008908577555300406) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 57731139018789) (lf 1022425977131155478) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375405) (lf 78068547059726) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1384601) (lf 3408225) (lf 936830091722686484) (lf 1384601)) (node (lf 26941189349415) (lf 1144046255204073479) (lf 26941189349415) (lf 26941189349415)) (node (lf 6107586579) (lf 8486511182484352008250) (lf 6107586579) (lf 6107586579)) (node (lf 1859787) (lf 118753900298296) (lf 1859787) (lf 1859787))) (node (node (lf 14161240211) (lf 954857687928700972) (lf 8191237156723686408214) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 9371981911925203976236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 9371981933915436531796) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056437) (lf 666609714825691148) (lf 2056437) (lf 2056437))) (node (node (lf 2214813719) (lf 123154228576310) (lf 1044926379994693664) (lf 2214813719)) (node (lf 12027736542807803314182) (lf 981883680853508148) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 69825498701915) (lf 1022424876948422668) (lf 69825498701915) (lf 69825498701915)) (node (lf 17047617760) (lf 120955674804236) (lf 17047617760) (lf 17047617760))) (node (node (lf 56628540153895) (lf 981902375437156438) (lf 127550328602672) (lf 56628540153895)) (node (lf 121509793800333) (lf 1008922871206674486) (lf 121509793800333) (lf 121509793800333)) (node (lf 1892455) (lf 1022424877887946778) (lf 1892455) (lf 1892455)) (node (lf 3375413) (lf 78069486780430) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 286725) (lf 3424567) (lf 120955809021966) (lf 286725)) (node (lf 88859811120682653817520134) (lf 1008923970718318599) (lf 120960775290928) (lf 88859811120682653817520134)) (node (lf 8707800064226900869260) (lf 981902372551442486) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 108203214782563297027211302) (lf 1130522264061280282) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1006739467) (lf 3391845) (lf 936830091722735636) (lf 1006739467)) (node (lf 61027123601455) (lf 783720896786710572) (lf 61027123601455) (lf 61027123601455)) (node (lf 14698602707) (lf 8855464078357723643962) (lf 14698602707) (lf 14698602707)) (node (lf 9224444023323630321834) (lf 124809468690488) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3556974613) (lf 1008900880973791239) (lf 8191291199919214952470) (lf 3556974613)) (node (lf 3825655833) (lf 8264952088618760306734) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571270) (lf 8855419057754612645974) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023651) (lf 8191020978444014092300) (lf 2023651) (lf 2023651))) (node (node (lf 4228128791) (lf 126452763508790) (lf 114354578391072) (lf 4228128791)) (node (lf 127008023044291) (lf 1144013269854765108) (lf 127008023044291) (lf 127008023044291)) (node (lf 69825364451415) (lf 124809334849548) (lf 69825364451415) (lf 69825364451415)) (node (lf 3416479) (lf 7969930265536739541004) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597575) (lf 3547567) (lf 7969669061156398088212) (lf 1597575)) (node (lf 7046766629) (lf 1008926172358901850) (lf 999917870841004094) (lf 7046766629)) (node (lf 14966907023) (lf 123153624596534) (lf 14966907023) (lf 14966907023)) (node (lf 57731273498697) (lf 124807857881120) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5167751181) (lf 3408241) (lf 6125012669280108625942) (lf 5167751181)) (node (lf 11215841098488869093392) (lf 1035922479140749356) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311307530437) (lf 9371900864724097204300) (lf 119311307530437) (lf 119311307530437)) (node (lf 15906676909) (lf 1022435875822960708) (lf 15906676909) (lf 15906676909))) (node (node (lf 963853893275631750) (lf 1008901982968873006) (lf 972862187813208090) (lf 963853893275631750)) (node (lf 12550840493) (lf 8264979110216524578862) (lf 12550840493) (lf 12550840493)) (node (lf 6510288921) (lf 9372026971011221946454) (lf 6510288921) (lf 6510288921)) (node (lf 974951) (lf 693631312589963276) (lf 974951) (lf 974951))) (node (node (lf 10551960982613844508694) (lf 1026922976333217797) (lf 122052099424288) (lf 10551960982613844508694)) (node (lf 14564270279) (lf 9371900851529957670964) (lf 14564270279) (lf 14564270279)) (node (lf 53332690018385) (lf 138003474399246) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244303) (lf 7674512145478718750734) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1613957) (lf 3244369) (lf 81367081943060) (lf 1613957)) (node (lf 11745468587) (lf 1080987064931844192) (lf 999920076843630662) (lf 11745468587)) (node (lf 12396644407632368042000) (lf 8412634134196832010298) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 132506789388457) (lf 124805576114212) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1187857) (lf 3539321) (lf 891795194289324054) (lf 1187857)) (node (lf 12148170915) (lf 9371864818334892130348) (lf 12148170915) (lf 12148170915)) (node (lf 8117540287063797563540) (lf 9371981929517390020684) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16040911023) (lf 124809335472216) (lf 16040911023) (lf 16040911023))) (node (node (lf 14563877013) (lf 98964972421172) (lf 120956614328346) (lf 14563877013)) (node (lf 13624713411) (lf 8265105211006091182126) (lf 13624713411) (lf 13624713411)) (node (lf 12765696389844703002650) (lf 8486529217773582450784) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 206715166064696) (lf 120955674558476) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 12013838499) (lf 1026932874152804428) (lf 999917870841004064) (lf 12013838499)) (node (lf 1663171) (lf 9371972909123995729972) (lf 1663171) (lf 1663171)) (node (lf 15101272273) (lf 1130525562193559572) (lf 15101272273) (lf 15101272273)) (node (lf 3490079) (lf 8191029986742780477454) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1187975) (lf 3277145) (lf 747678906165018644) (lf 1187975)) (node (lf 11068532859376786292748) (lf 1144039658134208519) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 132506252353737) (lf 8486466146488078221370) (lf 132506252353737) (lf 132506252353737)) (node (lf 614443) (lf 124808529051696) (lf 614443) (lf 614443))) (node (node (lf 1543675923) (lf 3539327) (lf 999881586956959766) (lf 1543675923)) (node (lf 134702322458773) (lf 981879285088993324) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038389123694614) (lf 8412724220483030745172) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16175177937) (lf 7305550241306580729868) (lf 16175177937) (lf 16175177937))) (node (node (lf 981886983751221386) (lf 102263507337270) (lf 90164114522144) (lf 981886983751221386)) (node (lf 125908377182403) (lf 9371954891426951331886) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709890978005) (lf 9372026979807314968678) (lf 123709890978005) (lf 123709890978005)) (node (lf 14093884496544902529086) (lf 972854491231944716) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 125906229436579) (lf 1026937272199315540) (lf 1044956070835716132) (lf 125906229436579)) (node (lf 114912724082829) (lf 1144016568389681206) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307766132933) (lf 138003474464790) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359023) (lf 936826793187606542) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 548871) (lf 3227961) (lf 990910674807488526) (lf 548871)) (node (lf 783718705347707014) (lf 1035945571099918422) (lf 122052099424312) (lf 783718705347707014)) (node (lf 14027415751) (lf 1080981565829988406) (lf 14027415751) (lf 14027415751)) (node (lf 135805324288199) (lf 1130525562596212762) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10403029131) (lf 3359079) (lf 1044916484390240276) (lf 10403029131)) (node (lf 96218744414351) (lf 9371729710346070769708) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698569875) (lf 1035930177198932026) (lf 14698569875) (lf 14698569875)) (node (lf 7584194637) (lf 124808529051710) (lf 7584194637) (lf 7584194637))) (node (node (lf 117110136283283) (lf 94566926483500) (lf 8560262110191096102934) (lf 117110136283283)) (node (lf 1531963) (lf 837765192095285294) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061472918) (lf 8486511197877514797142) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056403) (lf 6051207673089068548108) (lf 2056403) (lf 2056403))) (node (node (lf 6375858209) (lf 139646432886789) (lf 127550328537120) (lf 6375858209)) (node (lf 4899528773) (lf 8412553066105004310580) (lf 4899528773) (lf 4899528773)) (node (lf 12913288357932669026390) (lf 1022398488803180558) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3178761) (lf 990910674673270796) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3342661) (lf 693635708623208468) (lf 1335443)) (node (lf 11342766245) (lf 1080983764853276679) (lf 1044957166320730174) (lf 11342766245)) (node (lf 999913480043151502) (lf 125352647884854) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7584161893) (lf 118753900298272) (lf 7584161893) (lf 7584161893))) (node (node (lf 112711552868493) (lf 3359091) (lf 7305604289999667413014) (lf 112711552868493)) (node (lf 11216124826914660876304) (lf 7527109346167288709164) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 117112149942421) (lf 8855401037858544992332) (lf 117112149942421) (lf 117112149942421)) (node (lf 7584211047) (lf 1022435875957178438) (lf 7584211047) (lf 7584211047))) (node (node (lf 1677910037) (lf 1026916381612605486) (lf 7674584209669826576410) (lf 1677910037)) (node (lf 4228341815) (lf 9371783754641110941742) (lf 4228341815) (lf 4228341815)) (node (lf 119311441764505) (lf 8855446081551400173658) (lf 119311441764505) (lf 119311441764505)) (node (lf 8523800663) (lf 990876589812301836) (lf 8523800663) (lf 8523800663))) (node (node (lf 270353) (lf 1035930175722176519) (lf 972885277557686304) (lf 270353)) (node (lf 15638012101) (lf 963869284625989684) (lf 15638012101) (lf 15638012101)) (node (lf 1585320401457315920) (lf 1022408384810631188) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277077) (lf 8559955861018387841038) (lf 3277077) (lf 3277077)))) (node (node (node (lf 319495) (lf 3391829) (lf 891794094777696276) (lf 319495)) (node (lf 11745452195) (lf 123154363023456) (lf 8560262142076933308496) (lf 11745452195)) (node (lf 101553901350691461164236816) (lf 9371864826031473524794) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1049465172316979368) (lf 124809335046180) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5435957263) (lf 3391869) (lf 999881586956828694) (lf 5435957263)) (node (lf 837768498751226002) (lf 8412670155297269645356) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9003002018649834291348) (lf 8043744303011894837332) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1974385) (lf 1044959922616074328) (lf 1974385) (lf 1974385))) (node (node (lf 745499) (lf 963869285229969460) (lf 8191237158922709663770) (lf 745499)) (node (lf 1613893) (lf 963865986091106350) (lf 1613893) (lf 1613893)) (node (lf 122610379350227) (lf 8855473106447699329120) (lf 122610379350227) (lf 122610379350227)) (node (lf 1007675) (lf 738667308461096972) (lf 1007675) (lf 1007675))) (node (node (lf 8338730055520019054755) (lf 112158508154885) (lf 1044957166320730144) (lf 8338730055520019054755)) (node (lf 14698504331) (lf 1080962874937835572) (lf 14698504331) (lf 14698504331)) (node (lf 811075) (lf 124804636344342) (lf 811075) (lf 811075)) (node (lf 3227941) (lf 693632412101591054) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1187973) (lf 3440987) (lf 882786895388868628) (lf 1187973)) (node (lf 95119232770189) (lf 126452897906790) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 8265123232001670463546) (lf 5839167571) (lf 5839167571)) (node (lf 2056429) (lf 124809468690480) (lf 2056429) (lf 2056429))) (node (node (lf 10403094675) (lf 783720902088310828) (lf 999881586957025302) (lf 10403094675)) (node (lf 31339772796951) (lf 1008900882853265452) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804653084887) (lf 9371954912317672259668) (lf 135804653084887) (lf 135804653084887)) (node (lf 974931) (lf 8190993956846249820172) (lf 974931) (lf 974931))) (node (node (lf 1812111373) (lf 116553870131205) (lf 120957285204000) (lf 1812111373)) (node (lf 7822338331541218279556) (lf 9371972905825460846638) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1008927827197329612) (lf 1022399588180606988) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 17114783983) (lf 76969975152652) (lf 17114783983) (lf 17114783983))) (node (node (lf 8412490009117514285188) (lf 116556554731525) (lf 936839987327336486) (lf 8412490009117514285188)) (node (lf 121510062301381) (lf 1008918473160097846) (lf 121510062301381) (lf 121510062301381)) (node (lf 128108474179749) (lf 124804904779802) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211569) (lf 1044913185855111182) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 1044956069359321102) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 1080981567373705302) (lf 120960775290936) (lf 1035923583015338118)) (node (lf 16040730823) (lf 1026940568519524406) (lf 16040730823) (lf 16040730823)) (node (lf 9076870068535266394310) (lf 15234105376) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11476787339) (lf 3539303) (lf 8191291198819703324692) (lf 11476787339)) (node (lf 130853629149326) (lf 9371756731943835041836) (lf 130853629149326) (lf 130853629149326)) (node (lf 46734814781461) (lf 1144016568390221882) (lf 46734814781461) (lf 46734814781461)) (node (lf 7315693613) (lf 15235514430) (lf 7315693613) (lf 7315693613))) (node (node (lf 7822230218758660702340) (lf 837765192095219717) (lf 738675003700281370) (lf 7822230218758660702340)) (node (lf 11585104749883086422042) (lf 1008901980485500974) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 5973401685) (lf 8486529212276024311894) (lf 5973401685) (lf 5973401685)) (node (lf 1728691) (lf 7674521151578461880332) (lf 1728691) (lf 1728691))) (node (node (lf 4228079631) (lf 918836587491065914) (lf 14764408864) (lf 4228079631)) (node (lf 5436416069) (lf 9371783757939645825076) (lf 5436416069) (lf 5436416069)) (node (lf 140202833862871) (lf 1130488178395004942) (lf 140202833862871) (lf 140202833862871)) (node (lf 3293449) (lf 1044956069225103372) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3260743) (lf 693635710636474388) (lf 1089541)) (node (lf 1400875) (lf 1144034160575987719) (lf 7969930296323065118788) (lf 1400875)) (node (lf 1071978770662473870) (lf 1144040757645852726) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7584161833) (lf 15235514400) (lf 7584161833) (lf 7584161833))) (node (node (lf 918828891648401540) (lf 3539315) (lf 8191048005539336503318) (lf 918828891648401540)) (node (lf 3557187619) (lf 8855274919476792344620) (lf 3557187619) (lf 3557187619)) (node (lf 134704738771141) (lf 8855419052257054507084) (lf 134704738771141) (lf 134704738771141)) (node (lf 7449927727) (lf 972891875365814352) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214797333) (lf 1080959577141149742) (lf 972862187813339162) (lf 2214797333)) (node (lf 8523341883) (lf 7896161322331974303790) (lf 8523341883) (lf 8523341883)) (node (lf 1008925627905638600) (lf 1026940570130219098) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 17114783975) (lf 747674506507845644) (lf 17114783975) (lf 17114783975))) (node (node (lf 1335331) (lf 102262903357447) (lf 936857579513495584) (lf 1335331)) (node (lf 1663051) (lf 981883683135504436) (lf 1663051) (lf 1663051)) (node (lf 123710025212121) (lf 1022424877485293588) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277079) (lf 675618012652552206) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1368199) (lf 3539285) (lf 999880487445200916) (lf 1368199)) (node (lf 12550758539) (lf 1144037459715145824) (lf 1044956074325377112) (lf 12550758539)) (node (lf 14027432081) (lf 8412670162993851039802) (lf 14027432081) (lf 14027432081)) (node (lf 893027) (lf 124805710331942) (lf 893027) (lf 893027))) (node (node (lf 3288604689) (lf 3506557) (lf 738672806019235862) (lf 3288604689)) (node (lf 31339638464533) (lf 8412679162496524402732) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232775721031) (lf 963886876812034132) (lf 52232775721031) (lf 52232775721031)) (node (lf 13577312605488510992464) (lf 1044959923018727518) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 6107127819) (lf 1026919680013271092) (lf 8560226083593100328986) (lf 6107127819)) (node (lf 55530505183301) (lf 8486484154289517969454) (lf 55530505183301) (lf 55530505183301)) (node (lf 121510733373595) (lf 9372026976508780085344) (lf 121510733373595) (lf 121510733373595)) (node (lf 208915598884972) (lf 7969732107153134878732) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 55528894341157) (lf 1144026463994478597) (lf 90164114620452) (lf 55528894341157)) (node (lf 42336231399437) (lf 954865381221548086) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859779) (lf 124804636540950) (lf 1859779) (lf 1859779)) (node (lf 3211559) (lf 8191048001141289992206) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1253521) (lf 3277151) (lf 999880487445331988) (lf 1253521)) (node (lf 15906218125) (lf 131950456045680) (lf 15906218125) (lf 15906218125)) (node (lf 6107619411) (lf 981886981670387770) (lf 6107619411) (lf 6107619411)) (node (lf 2056431) (lf 124807723647032) (lf 2056431) (lf 2056431))) (node (node (lf 12013723795) (lf 94561624227847) (lf 999881586957074454) (lf 12013723795)) (node (lf 34638307680279) (lf 1026915281362780204) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804250415255) (lf 9371972926716181774420) (lf 135804250415255) (lf 135804250415255)) (node (lf 679987) (lf 6124985642184786214924) (lf 679987) (lf 679987))) (node (node (lf 156132798840844) (lf 117653515976711) (lf 91263626166304) (lf 156132798840844)) (node (lf 8412670172896167501956) (lf 1080959576402952238) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 123160135106764) (lf 76972458180620) (lf 123160135106764) (lf 123160135106764)) (node (lf 2089201) (lf 882782497342472204) (lf 2089201) (lf 2089201))) (node (node (lf 1368103) (lf 1144030862041055237) (lf 120957419634726) (lf 1368103)) (node (lf 121510062301325) (lf 1144026463994478646) (lf 121510062301325) (lf 121510062301325)) (node (lf 8707908163813707907236) (lf 124804904976410) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326257) (lf 891790796242944014) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 675621311724306452) (lf 1597573)) (node (lf 3825541159) (lf 1144031962022789206) (lf 120960238354494) (lf 3825541159)) (node (lf 16040730767) (lf 1144034160575987766) (lf 16040730767) (lf 16040730767)) (node (lf 9076870067985174806694) (lf 15234220064) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7453250302387237781643) (lf 3457387) (lf 999920073488187412) (lf 7453250302387237781643)) (node (lf 62125695688745) (lf 963864884029079596) (lf 62125695688745) (lf 62125695688745)) (node (lf 12544182333624451366932) (lf 8412670172889455689804) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16175177957) (lf 127558583386174) (lf 16175177957) (lf 16175177957))) (node (node (lf 5838921751) (lf 963865986695086126) (lf 84666556350490) (lf 5838921751)) (node (lf 12550758555) (lf 7527109347266800336942) (lf 12550758555) (lf 12550758555)) (node (lf 6510288981) (lf 8855473100950141190230) (lf 6510288981) (lf 6510288981)) (node (lf 16443416757) (lf 693631310576697356) (lf 16443416757) (lf 16443416757))) (node (node (lf 6375530511) (lf 981886979388424199) (lf 108856349278240) (lf 6375530511)) (node (lf 7047094345) (lf 7896161325630509187124) (lf 7047094345) (lf 7047094345)) (node (lf 17114587355) (lf 124804099604494) (lf 17114587355) (lf 17114587355)) (node (lf 3244301) (lf 6124985643284297842702) (lf 3244301) (lf 3244301)))) (node (node (node (lf 565253) (lf 3457357) (lf 990876590349172756) (lf 565253)) (node (lf 3959808043) (lf 1035951068523839584) (lf 8560289157077627813956) (lf 3959808043)) (node (lf 62128917192781) (lf 7822338323837052616762) (lf 62128917192781) (lf 62128917192781)) (node (lf 128108608659625) (lf 127558583386144) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 96216999387275) (lf 3424633) (lf 82466593570838) (lf 96216999387275)) (node (lf 3959840803) (lf 8265060173910305767468) (lf 3959840803) (lf 3959840803)) (node (lf 121510330671253) (lf 9371954907919625748556) (lf 121510330671253) (lf 121510330671253)) (node (lf 1974511) (lf 138003474939984) (lf 1974511) (lf 1974511))) (node (node (lf 5972959257) (lf 1144009971319816197) (lf 120956614279194) (lf 5972959257)) (node (lf 8523341871) (lf 8855392014166615818286) (lf 8523341871) (lf 8523341871)) (node (lf 1008925627905540248) (lf 9371981937213971415130) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7047159865) (lf 882782497342226444) (lf 7047159865) (lf 7047159865))) (node (node (lf 2886000675) (lf 954875276826345479) (lf 120960238354464) (lf 2886000675)) (node (lf 1679563) (lf 8855446060660679245876) (lf 1679563) (lf 1679563)) (node (lf 15101321425) (lf 1022435872601735188) (lf 15101321425) (lf 15101321425)) (node (lf 3522845) (lf 7305586271203111387150) (lf 3522845) (lf 3522845)))) (node (node (node (lf 598033) (lf 3490135) (lf 738671706910261268) (lf 598033)) (node (lf 24741897609229) (lf 1080989263955099748) (lf 24741897609229) (lf 24741897609229)) (node (lf 16174948497) (lf 9371900854828492554298) (lf 16174948497) (lf 16174948497)) (node (lf 909387) (lf 15234170928) (lf 909387) (lf 909387))) (node (node (lf 14026940559) (lf 3408255) (lf 7674593214670058078230) (lf 14026940559)) (node (lf 12148170917) (lf 9371909854331165917228) (lf 12148170917) (lf 12148170917)) (node (lf 103367511432038939215151174) (lf 8486484175180238897236) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16175194345) (lf 6124958620587021942796) (lf 16175194345) (lf 16175194345))) (node (node (lf 102264984453258) (lf 98964972994612) (lf 1044956070164627482) (lf 102264984453258)) (node (lf 97926681079912863791333380) (lf 8412724199592309817390) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9224371956933029675162) (lf 1080989263216902244) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 25502392428) (lf 990883186882166796) (lf 25502392428) (lf 25502392428))) (node (node (lf 88255274414894044227608580) (lf 1008922871206674437) (lf 936838887815708708) (lf 88255274414894044227608580)) (node (lf 12249124497688531386380) (lf 1026922976333217846) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13134568226422340206660) (lf 1022431474689376278) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3440941) (lf 78069083930638) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1646745) (lf 3440993) (lf 972858889278521364) (lf 1646745)) (node (lf 34637904994347) (lf 139646433460229) (lf 34637904994347) (lf 34637904994347)) (node (lf 14430150867) (lf 8855446063959214129210) (lf 14430150867) (lf 14430150867)) (node (lf 1859755) (lf 124809065988152) (lf 1859755) (lf 1859755))) (node (node (lf 7748434236364146507923) (lf 954857684640038919) (lf 7674737329858134196246) (lf 7748434236364146507923)) (node (lf 93696104703966975552176150) (lf 1080958476891324460) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804653068487) (lf 1080980467123880020) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007267) (lf 7231790286609372577804) (lf 2007267) (lf 2007267))) (node (node (lf 2214813711) (lf 125351036895237) (lf 3758489632) (lf 2214813711)) (node (lf 98531217821732469624815622) (lf 1008905279020384308) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510338139) (lf 1022431474018287628) (lf 6510338139) (lf 6510338139)) (node (lf 3162371) (lf 999876089398935564) (lf 3162371) (lf 3162371))) (node (node (lf 56628540137507) (lf 981902372551442439) (lf 122052099424304) (lf 56628540137507)) (node (lf 130305886822541) (lf 1026937269984591926) (lf 130305886822541) (lf 130305886822541)) (node (lf 57731273252903) (lf 1022425977399590938) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391797) (lf 891790796243009550) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 548869) (lf 3473719) (lf 999877188910563342) (lf 548869)) (node (lf 88859811120685952419553286) (lf 1008923973335646294) (lf 999917870841004080) (lf 88859811120685952419553286)) (node (lf 8707854109071898132620) (lf 1008923970718318646) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 135805726957799) (lf 124809334964250) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1812045835) (lf 3424613) (lf 972858889278570516) (lf 1812045835)) (node (lf 91277957943850287122169894) (lf 8264925065921484406828) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134467) (lf 1026922977944174650) (lf 14430134467) (lf 14430134467)) (node (lf 1941613) (lf 127558583386168) (lf 1941613) (lf 1941613))) (node (node (lf 5704458261) (lf 1026915281966759980) (lf 8560226081394077073430) (lf 5704458261)) (node (lf 3825639465) (lf 8855247898978539700270) (lf 3825639465) (lf 3825639465)) (node (lf 8191327264458147414166) (lf 981902374833176662) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023635) (lf 8559955859918876213260) (lf 2023635) (lf 2023635))) (node (node (lf 6375612439) (lf 131950321729590) (lf 118753161773088) (lf 6375612439)) (node (lf 15503909063) (lf 7527109350565335220276) (lf 15503909063) (lf 15503909063)) (node (lf 6376087639) (lf 138003474382860) (lf 6376087639) (lf 6376087639)) (node (lf 3449251) (lf 990906276626694156) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1204363) (lf 3178821) (lf 990874391325884436) (lf 1204363)) (node (lf 3825606697) (lf 1026940570734198874) (lf 1044953867785797694) (lf 3825606697)) (node (lf 16040648847) (lf 1144037459110920246) (lf 16040648847) (lf 16040648847)) (node (lf 7584161895) (lf 138001997414432) (lf 7584161895) (lf 7584161895))) (node (node (lf 81000834017446539126980612) (lf 3441009) (lf 693636809208578070) (lf 81000834017446539126980612)) (node (lf 11216124826914795126824) (lf 1080958476085542956) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 119311307530389) (lf 8043744298613848326220) (lf 119311307530389) (lf 119311307530389)) (node (lf 15906480301) (lf 124809335308356) (lf 15906480301) (lf 15906480301))) (node (node (lf 117657945956486) (lf 1008901980485435399) (lf 120956614082586) (lf 117657945956486)) (node (lf 1482925) (lf 8486340039101441851438) (lf 1482925) (lf 1482925)) (node (lf 103971162662587912732344344) (lf 1144031961553010774) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 974935) (lf 7305604284502109274124) (lf 974935) (lf 974935))) (node (node (lf 10551960982613844508686) (lf 1026922978548154426) (lf 127550328651808) (lf 10551960982613844508686)) (node (lf 15638012103) (lf 8265105214304626065460) (lf 15638012103) (lf 15638012103)) (node (lf 53332690018337) (lf 1130525561790906382) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178773) (lf 7969660050658608447502) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1105927) (lf 3293521) (lf 81367618813972) (lf 1105927)) (node (lf 11611234467) (lf 123153624596485) (lf 1044956073117417542) (lf 11611234467)) (node (lf 12396716465226405969936) (lf 8486421110491804434490) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1080992019110461640) (lf 1022424878559035428) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1140973581) (lf 3187075) (lf 936831191234117654) (lf 1140973581)) (node (lf 12148170899) (lf 7896161321232462676012) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406036) (lf 1080976069077368908) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2089199) (lf 999917871176597592) (lf 2089199) (lf 2089199))) (node (node (lf 118757524684948) (lf 837768495663366196) (lf 999883785980330010) (lf 118757524684948)) (node (lf 14161584323) (lf 8412679163596036030510) (lf 14161584323) (lf 14161584323)) (node (lf 12765696389844702937114) (lf 8855464099248444571744) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1024123) (lf 999876089398689804) (lf 1024123) (lf 1024123))) (node (node (lf 11476983971) (lf 1035940073407561804) (lf 1044953867785797664) (lf 11476983971)) (node (lf 1794251) (lf 8855473082258443518004) (lf 1794251) (lf 1794251)) (node (lf 1013431976714764496) (lf 1044959918052671508) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522847) (lf 8559964868217642598414) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1253511) (lf 3293529) (lf 990883187419037716) (lf 1253511)) (node (lf 11068532857727317475340) (lf 1144039658738401380) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 132506252353681) (lf 8855401027962940342330) (lf 132506252353681) (lf 132506252353681)) (node (lf 109412288176133264657432618) (lf 118753900298288) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1812127763) (lf 95666437472263) (lf 82467533291542) (lf 1812127763)) (node (lf 1098977826827436180) (lf 9371927868729675431980) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610110882003) (lf 8486511196778003169364) (lf 122610110882003) (lf 122610110882003)) (node (lf 16175145169) (lf 7674485122781442850828) (lf 16175145169) (lf 16175145169))) (node (node (lf 981886983751221386) (lf 112155286749189) (lf 882795691481792544) (lf 981886983751221386)) (node (lf 117111747322053) (lf 8486529190285791756334) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709890977997) (lf 1144040757646032998) (lf 123709890977997) (lf 123709890977997)) (node (lf 14093884496544902398014) (lf 120955674689548) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 99517413531813) (lf 1035944471454072916) (lf 91263223595046) (lf 99517413531813)) (node (lf 121509793849541) (lf 954875276826345526) (lf 121509793849541) (lf 121509793849541)) (node (lf 130307766132901) (lf 1022439171270885398) (lf 130307766132901) (lf 130307766132901)) (node (lf 3440943) (lf 972855590743441422) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 286731) (lf 3277113) (lf 8191327224318187470862) (lf 286731)) (node (lf 8486285992611741450374) (lf 1080981565829988357) (lf 127550328651832) (lf 8486285992611741450374)) (node (lf 14966989003) (lf 117656066375734) (lf 14966989003) (lf 14966989003)) (node (lf 135805324288167) (lf 1044959918455324698) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11476770955) (lf 3408231) (lf 7674728321559367811092) (lf 11476770955)) (node (lf 96218677297294) (lf 7896017206044386557996) (lf 96218677297294) (lf 96218677297294)) (node (lf 1744981) (lf 9371981919621785370682) (lf 1744981) (lf 1744981)) (node (lf 7584194605) (lf 118753900298302) (lf 7584194605) (lf 7584194605))) (node (node (lf 117110136316053) (lf 1144008872278605868) (lf 999920073622405142) (lf 117110136316053)) (node (lf 11585104751532957909034) (lf 918829986595913774) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9076798001593970114710) (lf 8855446079352376918102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056371) (lf 6124994649384040972300) (lf 2056371) (lf 2056371))) (node (node (lf 1812127759) (lf 139646903238710) (lf 4161208352) (lf 1812127759)) (node (lf 5436416071) (lf 8486340042399976734772) (lf 5436416071) (lf 5436416071)) (node (lf 123710025195735) (lf 1022399588314824718) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211529) (lf 8191327223218675843084) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3162439) (lf 6125012668180596998164) (lf 1597587)) (node (lf 15637749927) (lf 119855693922394) (lf 7969885260326791331908) (lf 15637749927)) (node (lf 1071971074081079438) (lf 1144039658134208566) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7047258185) (lf 124809065988128) (lf 7047258185) (lf 7047258185))) (node (node (lf 774698310208405636) (lf 3391859) (lf 7674539171474529533974) (lf 774698310208405636)) (node (lf 1466419) (lf 7896044227642150830124) (lf 1466419) (lf 1466419)) (node (lf 121510599237829) (lf 963882478765523020) (lf 121510599237829) (lf 121510599237829)) (node (lf 8523751535) (lf 124809335324742) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214797335) (lf 1035923580733145134) (lf 747682204699901978) (lf 2214797335)) (node (lf 69823216705591) (lf 7822338317239982850094) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709622509769) (lf 1008926171620704346) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523800631) (lf 8191048000041778364428) (lf 8523800631) (lf 8523800631))) (node (node (lf 794657) (lf 1080966174076698682) (lf 120959432949792) (lf 794657)) (node (lf 14564335817) (lf 9371909858729212428340) (lf 14564335817) (lf 14564335817)) (node (lf 1585320401457315872) (lf 124804502257684) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293461) (lf 5682272792713718054926) (lf 3293461) (lf 3293461)))) (node (node (node (lf 581639) (lf 3424597) (lf 936830091722489876) (lf 581639)) (node (lf 12550791339) (lf 1144037459110920197) (lf 999920077514719312) (lf 12550791339)) (node (lf 14027432137) (lf 7896161328929044070458) (lf 14027432137) (lf 14027432137)) (node (lf 1080992019110232232) (lf 1044959919126413348) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 2214731789) (lf 3416479) (lf 1044917583901622294) (lf 2214731789)) (node (lf 1482805) (lf 954857687324721196) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 8265105231896812109908) (lf 1761367) (lf 1761367)) (node (lf 62129856716849) (lf 124809469722718) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3959644171) (lf 981883683739484212) (lf 7969930273233320935450) (lf 3959644171)) (node (lf 55530236715075) (lf 9371909855430677545006) (lf 55530236715075) (lf 55530236715075)) (node (lf 122610379350219) (lf 1035951067919859808) (lf 122610379350219) (lf 122610379350219)) (node (lf 2089211) (lf 738667308863750156) (lf 2089211) (lf 2089211))) (node (node (lf 1351717) (lf 112159112527948) (lf 747687701855387684) (lf 1351717)) (node (lf 1679437) (lf 9372026952319524274228) (lf 1679437) (lf 1679437)) (node (lf 811043) (lf 137998775877654) (lf 811043) (lf 811043)) (node (lf 3309861) (lf 7674539167076483022862) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1253509) (lf 3473755) (lf 936830091722620948) (lf 1253509)) (node (lf 11611234445) (lf 1144040757645852679) (lf 11611234445) (lf 11611234445)) (node (lf 6107603027) (lf 8412697184591615311930) (lf 6107603027) (lf 6107603027)) (node (lf 1941707) (lf 127558583386160) (lf 1941707) (lf 1941707))) (node (node (lf 12013707411) (lf 810742499852582956) (lf 936831191234363414) (lf 12013707411)) (node (lf 34638441930791) (lf 9371954890327439704108) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610110881943) (lf 8486529211176512684116) (lf 122610110881943) (lf 122610110881943)) (node (lf 974899) (lf 8559928838321111941132) (lf 974899) (lf 974899))) (node (node (lf 2214764557) (lf 116557158711350) (lf 999889283538255904) (lf 2214764557)) (node (lf 8412634141899923931268) (lf 8855473078959908634670) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123160135155924) (lf 1022401787203895308) (lf 123160135155924) (lf 123160135155924)) (node (lf 17114783967) (lf 882782497342423052) (lf 17114783967) (lf 17114783967))) (node (node (lf 8412526037914533249156) (lf 116557159039060) (lf 120957419585574) (lf 8412526037914533249156)) (node (lf 130306155323589) (lf 1026932871938015286) (lf 130306155323589) (lf 130306155323589)) (node (lf 134705543946405) (lf 137999044313114) (lf 134705543946405) (lf 134705543946405)) (node (lf 3244337) (lf 7305649321597894688782) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 8560289127390813863950) (lf 1138821)) (node (lf 1384489) (lf 117656670666838) (lf 127558113624120) (lf 1384489)) (node (lf 14027382927) (lf 1035947767908483126) (lf 14027382927) (lf 14027382927)) (node (lf 9076870068535266394278) (lf 16844718112) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 13624270987) (lf 3178857) (lf 8560226080294565445652) (lf 13624270987)) (node (lf 130853629116558) (lf 837764092583657516) (lf 130853629116558) (lf 130853629116558)) (node (lf 48933972254741) (lf 7896161338824648720460) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389501005) (lf 16846127166) (lf 8389501005) (lf 8389501005))) (node (node (lf 954862087049461892) (lf 837765197128482862) (lf 747682203089240090) (lf 954862087049461892)) (node (lf 94905178124557991190806554) (lf 1080959575597170734) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510288983) (lf 8855464093750886432854) (lf 6510288983) (lf 6510288983)) (node (lf 9224480056518695862450) (lf 990874390789013516) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6375563279) (lf 954865384510095418) (lf 122052099375136) (lf 6375563279)) (node (lf 5973286981) (lf 7822338320538517733428) (lf 5973286981) (lf 5973286981)) (node (lf 17114603743) (lf 124804099473422) (lf 17114603743) (lf 17114603743)) (node (lf 3326217) (lf 5534689832924518449166) (lf 3326217) (lf 3326217)))) (node (node (node (lf 106501) (lf 3342663) (lf 7305604288900155785236) (lf 106501)) (node (lf 3154485291) (lf 1026943867054456837) (lf 8560226106682844512324) (lf 3154485291)) (node (lf 1712209) (lf 131949717749814) (lf 1712209) (lf 1712209)) (node (lf 108807456308923179341512744) (lf 16846127136) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1171471) (lf 3252619) (lf 8559982887014198624278) (lf 1171471)) (node (lf 3557187603) (lf 9371783753541599313964) (lf 3557187603) (lf 3557187603)) (node (lf 119311307415701) (lf 9371927886321861476428) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523735087) (lf 1022435876628267088) (lf 8523735087) (lf 8523735087))) (node (node (lf 3825410069) (lf 95665833492485) (lf 120956614213658) (lf 3825410069)) (node (lf 4228309039) (lf 8043735274921919152174) (lf 4228309039) (lf 4228309039)) (node (lf 8265118743802991411352) (lf 9371972930014716657754) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 17114783959) (lf 76969035431948) (lf 17114783959) (lf 17114783959))) (node (node (lf 2617548835) (lf 1144016568860000314) (lf 120959567183904) (lf 2617548835)) (node (lf 6107537483) (lf 9371927873127721943092) (lf 6107537483) (lf 6107537483)) (node (lf 123710025212113) (lf 1022425976996937748) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326231) (lf 675618013189423118) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1630343) (lf 3359063) (lf 1044916484389994516) (lf 1630343)) (node (lf 6862972516324592599178) (lf 1035953267547095140) (lf 8560289168072744091736) (lf 6862972516324592599178)) (node (lf 15101206729) (lf 8486457139288823463994) (lf 15101206729) (lf 15101206729)) (node (lf 893003) (lf 1022424878693253158) (lf 893003) (lf 893003))) (node (node (lf 5436088337) (lf 3539325) (lf 8191093041535610290198) (lf 5436088337)) (node (lf 1387139475112869924) (lf 8486466138791496826924) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 52232775720983) (lf 9371909876321398472788) (lf 52232775720983) (lf 52232775720983)) (node (lf 13577312605488510992432) (lf 5534662810227242549260) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 6107389979) (lf 1035926879268028468) (lf 990910675612794906) (lf 6107389979)) (node (lf 55531042054213) (lf 8855419035764380090414) (lf 55531042054213) (lf 55531042054213)) (node (lf 122610245066907) (lf 1144037459111149664) (lf 122610245066907) (lf 122610245066907)) (node (lf 208915598884972) (lf 990882087370522636) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 88253503491431971867082756) (lf 1144026464464650316) (lf 120957285302308) (lf 88253503491431971867082756)) (node (lf 44535388872717) (lf 963872580610506806) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859747) (lf 124804636590102) (lf 1859747) (lf 1859747)) (node (lf 3227943) (lf 738668406630514702) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1384593) (lf 3318163) (lf 1044916484390125588) (lf 1384593)) (node (lf 1062944631225090188) (lf 1144046255204073477) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839151171) (lf 9371927876426256826426) (lf 5839151171) (lf 5839151171)) (node (lf 1958091) (lf 124807857881144) (lf 1958091) (lf 1958091))) (node (node (lf 14161207443) (lf 837764097616855084) (lf 1044917583901868054) (lf 14161207443)) (node (lf 34638307581975) (lf 9371972904725949218860) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631495) (lf 8855473099850629562452) (lf 122609976631495) (lf 122609976631495)) (node (lf 13651140118577370775602) (lf 666609713886167052) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 156132396138508) (lf 119852807667717) (lf 120957419438112) (lf 156132396138508)) (node (lf 1630279) (lf 9372026949020989390894) (lf 1630279) (lf 1630279)) (node (lf 1826911) (lf 124803965452300) (lf 1826911) (lf 1826911)) (node (lf 2089185) (lf 936825693676224524) (lf 2089185) (lf 2089185))) (node (node (lf 30239724216359) (lf 1144030862511161428) (lf 1044956070969933862) (lf 30239724216359)) (node (lf 130306155323533) (lf 963886874261880886) (lf 130306155323533) (lf 130306155323533)) (node (lf 9003056068993060733092) (lf 124804905025562) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195187) (lf 936826793187737614) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1138823) (lf 3162431) (lf 675621312126959636) (lf 1138823)) (node (lf 7046766631) (lf 1144031961552699399) (lf 999913472794427454) (lf 7046766631)) (node (lf 14966939847) (lf 1026943867054456886) (lf 14966939847) (lf 14966939847)) (node (lf 1908841) (lf 16844832800) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 3539307) (lf 1044956069761974292) (lf 1155085)) (node (lf 62125695688721) (lf 981879282806997036) (lf 62125695688721) (lf 62125695688721)) (node (lf 1531270608053633044) (lf 8486457149184428113996) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16175177933) (lf 1022425980218163268) (lf 16175177933) (lf 16175177933))) (node (node (lf 84023517546404981246148614) (lf 963865983540641799) (lf 882790193923620890) (lf 84023517546404981246148614)) (node (lf 1126002723126591642) (lf 7822257252446690033710) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 5973385289) (lf 1035945570361720918) (lf 5973385289) (lf 5973385289)) (node (lf 134705476960436) (lf 6125012663782550487052) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 6375858199) (lf 1008908577555300357) (lf 114354578505760) (lf 6375858199)) (node (lf 7047159881) (lf 8265096207105371308084) (lf 7047159881) (lf 7047159881)) (node (lf 17114587351) (lf 124804099719182) (lf 17114587351) (lf 17114587351)) (node (lf 3293453) (lf 666610813934665742) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1155205) (lf 3490125) (lf 8191048004439824875540) (lf 1155205)) (node (lf 3154468875) (lf 1035951066443415559) (lf 990906280519008326) (lf 3154468875)) (node (lf 53331750395921) (lf 7896125300132025040954) (lf 53331750395921) (lf 53331750395921)) (node (lf 132506789404873) (lf 1022408385884373028) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11745239183) (lf 3449251) (lf 82467130441750) (lf 11745239183)) (node (lf 3959840787) (lf 8412634126500250615852) (lf 3959840787) (lf 3959840787)) (node (lf 134705007206549) (lf 8486529206778466173004) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175194287) (lf 1130525566220091472) (lf 16175194287) (lf 16175194287))) (node (node (lf 5973155865) (lf 1144009971790233646) (lf 882790193923866650) (lf 5973155865)) (node (lf 11732696719070832541742) (lf 954858786836348974) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1008925627771322520) (lf 1080983765658763354) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 206716105719896) (lf 891789696731185164) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 3422871587) (lf 963882479369502796) (lf 999913472794427424) (lf 3422871587)) (node (lf 13758980291) (lf 1008905280899776564) (lf 13758980291) (lf 13758980291)) (node (lf 123709890961617) (lf 124809334915092) (lf 123709890961617) (lf 123709890961617)) (node (lf 3359007) (lf 7674521152677973508110) (lf 3359007) (lf 3359007)))) (node (node (node (lf 598057) (lf 3539287) (lf 7231862348601457147924) (lf 598057)) (node (lf 26941055082509) (lf 125353252061284) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353741) (lf 8043744288718243676218) (lf 132506252353741) (lf 132506252353741)) (node (lf 909355) (lf 15234220080) (lf 909355) (lf 909355))) (node (node (lf 14026940557) (lf 3441023) (lf 990883187553255446) (lf 14026940557)) (node (lf 12148170901) (lf 8265123224305089069100) (lf 12148170901) (lf 12148170901)) (node (lf 103367511432038939215151126) (lf 8855419056655101018196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16175194321) (lf 639588116121894924) (lf 16175194321) (lf 16175194321))) (node (node (lf 119857170497674) (lf 1144013270325116980) (lf 8560289133987883630618) (lf 119857170497674)) (node (lf 97926681115943860034904068) (lf 8486511175887282241582) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9224371956933029609626) (lf 9372026978707803340900) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2089087) (lf 76969975087116) (lf 2089087) (lf 2089087))) (node (node (lf 125905424130211) (lf 1008922873689800788) (lf 120957285367844) (lf 125905424130211)) (node (lf 12249124496039062568972) (lf 1035930175722176566) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13134568226422340206628) (lf 972859989528608790) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3457325) (lf 78069486583822) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646761) (lf 3490145) (lf 120956211626004) (lf 1646761)) (node (lf 34637904994343) (lf 139646903238780) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698586323) (lf 1008908579434659898) (lf 14698586323) (lf 14698586323)) (node (lf 2056395) (lf 14764761144) (lf 2056395) (lf 2056395))) (node (node (lf 1220629) (lf 963864887183458348) (lf 990900779739562006) (lf 1220629)) (node (lf 93696104730988573316399126) (lf 9372026947921477763116) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122609976533143) (lf 9372026969911710318676) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007251) (lf 7674512144379207122956) (lf 2007251) (lf 2007251))) (node (node (lf 4228128795) (lf 125353251864630) (lf 4161142816) (lf 4228128795)) (node (lf 14430052551) (lf 1026919677798301748) (lf 14430052551) (lf 14430052551)) (node (lf 69825498701911) (lf 972854491970469900) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195139) (lf 1044912086343729164) (lf 3195139) (lf 3195139))) (node (node (lf 56628540203047) (lf 981902375571374166) (lf 972891874627551280) (lf 56628540203047)) (node (lf 130306960629901) (lf 1080980466318344246) (lf 130306960629901) (lf 130306960629901)) (node (lf 108203214782563847118798918) (lf 1022431474957811738) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424565) (lf 999877188910514190) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90119) (lf 3522871) (lf 8191237152325639897102) (lf 90119)) (node (lf 96218610196643) (lf 1026938371710943318) (lf 114354578505784) (lf 96218610196643)) (node (lf 8707854107422429315212) (lf 1026938369496236086) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407277777095) (lf 138003474497562) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5033385995) (lf 3457381) (lf 120956211675156) (lf 5033385995)) (node (lf 91277957943850287122169870) (lf 8855220876281263800364) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134419) (lf 9371972912422530613306) (lf 14430134419) (lf 14430134419)) (node (lf 7584194661) (lf 124807723647038) (lf 7584194661) (lf 7584194661))) (node (node (lf 5704687637) (lf 1035922481221517356) (lf 990910675344359446) (lf 5704687637)) (node (lf 3825639449) (lf 810743598760230958) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571222) (lf 9371927891819419615318) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023603) (lf 5682272791614206427148) (lf 2023603) (lf 2023603))) (node (node (lf 4228128783) (lf 8926494774) (lf 14764343328) (lf 4228128783)) (node (lf 8486466154191170060422) (lf 8043618184630142189620) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523604059) (lf 1022439170599796748) (lf 8523604059) (lf 8523604059)) (node (lf 3514795) (lf 8191291194421656813580) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 3195205) (lf 8191029990041315360788) (lf 1335435)) (node (lf 7046832169) (lf 1035947769988956250) (lf 122060555403326) (lf 7046832169)) (node (lf 16040845455) (lf 1035953265466703926) (lf 16040845455) (lf 16040845455)) (node (lf 7047274569) (lf 124808529051680) (lf 7047274569) (lf 7047274569))) (node (node (lf 112709673787531) (lf 3457393) (lf 693636809745448982) (lf 112709673787531)) (node (lf 91882494582086001678942224) (lf 94566321930284) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510330785989) (lf 8265105227498765598796) (lf 121510330785989) (lf 121510330785989)) (node (lf 1080994217999302828) (lf 1022439174357893188) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 117657878806662) (lf 1008901983103090734) (lf 999883785980084250) (lf 117657878806662)) (node (lf 12483723436) (lf 8855274920576303972398) (lf 12483723436) (lf 12483723436)) (node (lf 123709622509781) (lf 8412724223781565628506) (lf 123709622509781) (lf 123709622509781)) (node (lf 974903) (lf 7674539165976971395084) (lf 974903) (lf 974903))) (node (node (lf 10551960982613441822734) (lf 1026922976333217799) (lf 891820483057057824) (lf 10551960982613441822734)) (node (lf 14027399365) (lf 8486466143189543338036) (lf 14027399365) (lf 14027399365)) (node (lf 53332689952801) (lf 1022401787740766228) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195157) (lf 990873291411587086) (lf 3195157) (lf 3195157)))) (node (node (node (lf 122887) (lf 3342673) (lf 81368021467156) (lf 122887)) (node (lf 12550774955) (lf 123154228805728) (lf 990910679236673616) (lf 12550774955)) (node (lf 12396716473473078755344) (lf 8855355991966666555450) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1080992019110461608) (lf 1022425978070679588) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 2214731791) (lf 3219847) (lf 972859988789952534) (lf 2214731791)) (node (lf 12550824099) (lf 8043735273822407524396) (lf 12550824099) (lf 12550824099)) (node (lf 9002984002601856041108) (lf 9372026965513663807564) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114718383) (lf 1022439175700070488) (lf 17114718383) (lf 17114718383))) (node (node (lf 1269787) (lf 918833288956182580) (lf 1044919782925123610) (lf 1269787)) (node (lf 14161600707) (lf 8486466139891008454702) (lf 14161600707) (lf 14161600707)) (node (lf 12765696388194831515674) (lf 1026943868665102432) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1040507) (lf 1044912086343483404) (lf 1040507) (lf 1040507))) (node (node (lf 12013854883) (lf 1080976069681348684) (lf 122060555403296) (lf 12013854883)) (node (lf 1663115) (lf 1035926878664048692) (lf 1663115) (lf 1663115)) (node (lf 827491) (lf 1022401787874983958) (lf 827491) (lf 827491)) (node (lf 3178789) (lf 693632410088325134) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1384583) (lf 3359067) (lf 81367618945044) (lf 1384583)) (node (lf 11068532859376786243596) (lf 1080990363332509798) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8855446076609772716176) (lf 963872583160873018) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1958125) (lf 14764761136) (lf 1958125) (lf 1958125))) (node (node (lf 3422773267) (lf 8925921287) (lf 936831191234314262) (lf 3422773267)) (node (lf 34638441930803) (lf 8412724198492798189612) (lf 34638441930803) (lf 34638441930803)) (node (lf 119311441748167) (lf 8855446078252865290324) (lf 119311441748167) (lf 119311441748167)) (node (lf 1085498367919587536) (lf 7969633027961332547596) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2214813717) (lf 112159112134710) (lf 891802890870751264) (lf 2214813717)) (node (lf 125907840344261) (lf 8855464071760653877294) (lf 125907840344261) (lf 125907840344261)) (node (lf 121510733455565) (lf 1144046255204171888) (lf 121510733455565) (lf 121510733455565)) (node (lf 14093884496544365527102) (lf 999876089398820876) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 125906229502117) (lf 1080980467727859796) (lf 1044926379994775590) (lf 125906229502117)) (node (lf 112713566560397) (lf 963882476215304246) (lf 112713566560397) (lf 112713566560397)) (node (lf 134705812644037) (lf 1044959918186889238) (lf 134705812644037) (lf 134705812644037)) (node (lf 3457327) (lf 120955808776206) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548875) (lf 3309881) (lf 8560262105793049591822) (lf 548875)) (node (lf 1035920284480454790) (lf 1080981567239487574) (lf 120959432949816) (lf 1035920284480454790)) (node (lf 14027415695) (lf 1144031961552699446) (lf 14027415695) (lf 14027415695)) (node (lf 128108608413863) (lf 124805575901216) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13624254603) (lf 3424615) (lf 990900779605344276) (lf 13624254603)) (node (lf 130853629149350) (lf 8412526040109193527340) (lf 130853629149350) (lf 130853629149350)) (node (lf 48933972369477) (lf 1080966173472718906) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389501029) (lf 124809065988158) (lf 8389501029) (lf 8389501029))) (node (node (lf 810731505810817156) (lf 810743599364210734) (lf 1044956069896192022) (lf 810731505810817156)) (node (lf 11585104751532957909018) (lf 963865983540707374) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1777753) (lf 1008923972597448790) (lf 1777753) (lf 1777753)) (node (lf 1859795) (lf 675616913677795340) (lf 1859795) (lf 1859795))) (node (node (lf 4228079639) (lf 139646432886791) (lf 114354578456608) (lf 4228079639)) (node (lf 5973286983) (lf 8855274923874838855732) (lf 5973286983) (lf 5973286983)) (node (lf 15101321435) (lf 1130485979371716622) (lf 15101321435) (lf 15101321435)) (node (lf 3227913) (lf 8560262104693537964044) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597603) (lf 3211591) (lf 693635709696950292) (lf 1597603)) (node (lf 15637749925) (lf 1144034160575987717) (lf 990900782826569796) (lf 15637749925)) (node (lf 1071978771065159822) (lf 1080990361923141686) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7047258153) (lf 138003205521440) (lf 7047258153) (lf 7047258153))) (node (node (lf 918813498284261508) (lf 3424627) (lf 7969687076654419230742) (lf 918813498284261508)) (node (lf 3691421747) (lf 8264979109117012951084) (lf 3691421747) (lf 3691421747)) (node (lf 134705007239381) (lf 9371909871923351961676) (lf 134705007239381) (lf 134705007239381)) (node (lf 7584210991) (lf 1022439174492110918) (lf 7584210991) (lf 7584210991))) (node (node (lf 3825410071) (lf 1080959577006932014) (lf 84666556481562) (lf 3825410071)) (node (lf 4228341807) (lf 918829989817319470) (lf 4228341807) (lf 4228341807)) (node (lf 123709622509721) (lf 9371954915616207143002) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986798647) (lf 8559982881516640485388) (lf 7986798647) (lf 7986798647))) (node (node (lf 6509830169) (lf 102262903357445) (lf 999906875724562464) (lf 6509830169)) (node (lf 15638077641) (lf 8265123228703135580212) (lf 15638077641) (lf 15638077641)) (node (lf 1585320401457250336) (lf 124804502323220) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162391) (lf 675618011578810382) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1171591) (lf 3473749) (lf 972858889278324756) (lf 1171591)) (node (lf 11745452171) (lf 1144037459580928096) (lf 1044956073788506192) (lf 11745452171)) (node (lf 15101206733) (lf 8043735281518988918842) (lf 15101206733) (lf 15101206733)) (node (lf 1080992018976014504) (lf 124805710217254) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 3288473613) (lf 3441021) (lf 6125057705276382412822) (lf 3288473613)) (node (lf 31339638579237) (lf 9371900847131911159852) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106587207) (lf 8412679184486756958292) (lf 48934106587207) (lf 48934106587207)) (node (lf 62129722499121) (lf 138003609256030) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 6107389979) (lf 1008905281503756340) (lf 990906277566218266) (lf 6107389979)) (node (lf 55530505150531) (lf 8265123225404600696878) (lf 55530505150531) (lf 55530505150531)) (node (lf 122610379350171) (lf 9371981940512506298464) (lf 122610379350171) (lf 122610379350171)) (node (lf 2056411) (lf 7231862344203410636812) (lf 2056411) (lf 2056411))) (node (node (lf 29139809902627) (lf 112158508154887) (lf 747687702258040868) (lf 29139809902627)) (node (lf 44535388921925) (lf 1144013269855338548) (lf 44535388921925) (lf 44535388921925)) (node (lf 1876195) (lf 1022408384944848918) (lf 1876195) (lf 1876195)) (node (lf 3326245) (lf 7969687072256372719630) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1384581) (lf 3490139) (lf 972858889278455828) (lf 1384581)) (node (lf 11611185293) (lf 1144040758250029158) (lf 11611185293) (lf 11611185293)) (node (lf 5704933443) (lf 8486484160886587736122) (lf 5704933443) (lf 5704933443)) (node (lf 1941675) (lf 15234220088) (lf 1941675) (lf 1941675))) (node (node (lf 14161191059) (lf 94561624227845) (lf 972859988790198294) (lf 14161191059)) (node (lf 34638441930775) (lf 8486529189186280128556) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804250415303) (lf 8855464092651374805076) (lf 135804250415303) (lf 135804250415303)) (node (lf 811091) (lf 666609712812425228) (lf 811091) (lf 811091))) (node (node (lf 1279039888104259596) (lf 116553870131207) (lf 91262686642208) (lf 1279039888104259596)) (node (lf 8412670170696942895236) (lf 1035923580129165358) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123160135155916) (lf 124803965255692) (lf 123160135155916) (lf 123160135155916)) (node (lf 17114718431) (lf 120955674755084) (lf 17114718431) (lf 17114718431))) (node (node (lf 8412526040113556504708) (lf 116556554731527) (lf 1044926379994841126) (lf 8412526040113556504708)) (node (lf 114912724033677) (lf 1080976068271767606) (lf 114912724033677) (lf 114912724033677)) (node (lf 9003074085041039229124) (lf 1022407285701640218) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260721) (lf 7305658328797149446158) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 5682272796012252938260) (lf 1204357)) (node (lf 2751782949) (lf 117656804884566) (lf 1044957166320730168) (lf 2751782949)) (node (lf 16040845521) (lf 1080983764853276726) (lf 16040845521) (lf 16040845521)) (node (lf 8781695141208057757862) (lf 15234170912) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11476885643) (lf 3359083) (lf 990910675210141716) (lf 11476885643)) (node (lf 1071952929991475342) (lf 918828887084285996) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1531272257522516036) (lf 8043735291414593568844) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8389500973) (lf 122052435230782) (lf 8389500973) (lf 8389500973))) (node (node (lf 954862087250813060) (lf 918829990421299246) (lf 84665616826394) (lf 954862087250813060)) (node (lf 12550824107) (lf 95665833558062) (lf 12550824107) (lf 12550824107)) (node (lf 5973401673) (lf 1026938371106963542) (lf 5973401673) (lf 5973401673)) (node (lf 16443547861) (lf 8191029985643268849676) (lf 16443547861) (lf 16443547861))) (node (node (lf 6375858203) (lf 963872583764852794) (lf 127550328602656) (lf 6375858203)) (node (lf 7047028805) (lf 8265060178308352278580) (lf 7047028805) (lf 7047028805)) (node (lf 14967070935) (lf 137998239006734) (lf 14967070935) (lf 14967070935)) (node (lf 3178765) (lf 666610812324053006) (lf 3178765) (lf 3178765)))) (node (node (node (lf 172037) (lf 3375437) (lf 7674539170375017906196) (lf 172037)) (node (lf 3959791659) (lf 1026943869269082208) (lf 990910678431367236) (lf 3959791659)) (node (lf 53331750395977) (lf 1144046255204073526) (lf 53331750395977) (lf 53331750395977)) (node (lf 132506789404901) (lf 124809468690464) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 3154255887) (lf 3375481) (lf 738672804677025814) (lf 3154255887)) (node (lf 3959873587) (lf 7822338316140471222316) (lf 3959873587) (lf 3959873587)) (node (lf 134704738771093) (lf 8855446073854818779212) (lf 134704738771093) (lf 134704738771093)) (node (lf 16175194343) (lf 1130522267685158992) (lf 16175194343) (lf 16175194343))) (node (node (lf 5972893717) (lf 95666438111278) (lf 999883785980215322) (lf 5972893717)) (node (lf 69823216672815) (lf 8265096203806836424750) (lf 69823216672815) (lf 69823216672815)) (node (lf 1008925627905638552) (lf 8855473103149164445786) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 16577781975) (lf 76969572302860) (lf 16577781975) (lf 16577781975))) (node (node (lf 2885984291) (lf 1144016568389681159) (lf 1044943972181000224) (lf 2885984291)) (node (lf 6107521091) (lf 8412724202890844700724) (lf 6107521091) (lf 6107521091)) (node (lf 15101321437) (lf 1022431474555158548) (lf 15101321437) (lf 15101321437)) (node (lf 3440925) (lf 675618013592076302) (lf 3440925) (lf 3440925)))) (node (node (node (lf 598023) (lf 3408215) (lf 738671705970737172) (lf 598023)) (node (lf 1417261) (lf 1035953267681312868) (lf 1417261) (lf 1417261)) (node (lf 16174948553) (lf 8855392020763685584954) (lf 16174948553) (lf 16174948553)) (node (lf 892971) (lf 124809335062566) (lf 892971) (lf 892971))) (node (node (lf 5436219409) (lf 3359103) (lf 7231871356900223533078) (lf 5436219409)) (node (lf 1387139475112869908) (lf 8855401020266358947884) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 48934106488855) (lf 8265123246295321624660) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577312605488510795824) (lf 639588115048153100) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 120409073868947) (lf 1035926877187244039) (lf 8191327230915257237530) (lf 120409073868947)) (node (lf 55531042086981) (lf 981880384600621102) (lf 55531042086981) (lf 55531042086981)) (node (lf 122610245001371) (lf 1035953266943115364) (lf 122610245001371) (lf 122610245001371)) (node (lf 25502392442) (lf 8191093036038052151308) (lf 25502392442) (lf 25502392442))) (node (node (lf 88255274378863047984037892) (lf 1144026463994478599) (lf 1044925280483147812) (lf 88255274378863047984037892)) (node (lf 12249124497688531386436) (lf 981886979388424246) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1876069) (lf 1022424877619511318) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 747675606019473422) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646737) (lf 3375457) (lf 882786895388934164) (lf 1646737)) (node (lf 1433647) (lf 1144046255673950320) (lf 1433647) (lf 1433647)) (node (lf 6107586627) (lf 8412724206189379584058) (lf 6107586627) (lf 6107586627)) (node (lf 1958059) (lf 124808529051704) (lf 1958059) (lf 1958059))) (node (node (lf 12013756563) (lf 918828890909671468) (lf 7674728322658879438870) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 1035922480617537580) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122609976631447) (lf 1035944470850093140) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023669) (lf 666609714423037964) (lf 2023669) (lf 2023669))) (node (node (lf 156132798791692) (lf 119855693643830) (lf 999890383049900064) (lf 156132798791692)) (node (lf 12027664485213765386246) (lf 1144009971320455214) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 53332690034775) (lf 124803965501452) (lf 53332690034775) (lf 53332690034775)) (node (lf 1974497) (lf 972854491232059404) (lf 1974497) (lf 1974497))) (node (node (lf 56628003282983) (lf 1144030862041055239) (lf 14764408880) (lf 56628003282983)) (node (lf 130306960629957) (lf 981901273039798326) (lf 130306960629957) (lf 130306960629957)) (node (lf 9003074083391570215076) (lf 137999044558874) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277107) (lf 999877188910448654) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204359) (lf 3277119) (lf 7305586274501646270484) (lf 1204359)) (node (lf 3288670245) (lf 1144031962157006934) (lf 1044949469739221054) (lf 3288670245)) (node (lf 13624729743) (lf 1035951066443415606) (lf 13624729743) (lf 13624729743)) (node (lf 62129454243941) (lf 124807723647008) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3020038157) (lf 3285391) (lf 8560289130689348747284) (lf 3020038157)) (node (lf 62125695672361) (lf 1008900880973873196) (lf 62125695672361) (lf 62125695672361)) (node (lf 1531272257522401300) (lf 8855392030659290234956) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16175177901) (lf 1022431477776384068) (lf 16175177901) (lf 16175177901))) (node (node (lf 118207768879251) (lf 963865986829303854) (lf 891797393312579610) (lf 118207768879251)) (node (lf 1532085) (lf 7896044228741662457902) (lf 1532085) (lf 1532085)) (node (lf 5973385241) (lf 9371981935014948159574) (lf 5973385241) (lf 5973385241)) (node (lf 2023543) (lf 693631311650439180) (lf 2023543) (lf 2023543))) (node (node (lf 6375858191) (lf 1008908580038639674) (lf 118753161887776) (lf 6375858191)) (node (lf 13490512069) (lf 8855392017465150701620) (lf 13490512069) (lf 13490512069)) (node (lf 1144037465621479638) (lf 1022424877082640398) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3326221) (lf 666610814337318926) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1220741) (lf 3178833) (lf 8559982885914686996500) (lf 1220741)) (node (lf 3959775267) (lf 1035951068658057312) (lf 8560226107782356140102) (lf 3959775267)) (node (lf 62127843418129) (lf 8043699252721969889338) (lf 62127843418129) (lf 62127843418129)) (node (lf 132506789404841) (lf 124805575999524) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11745222795) (lf 3473785) (lf 82467533094934) (lf 11745222795)) (node (lf 92484965266054652776169490) (lf 8855355984270085161004) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 134704470204565) (lf 8855473095452583051340) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114718439) (lf 1044959922079203408) (lf 17114718439) (lf 17114718439))) (node (node (lf 10268893333) (lf 1144009971319816199) (lf 936833390257618970) (lf 10268893333)) (node (lf 4765294659) (lf 9371900848231422787630) (lf 4765294659) (lf 4765294659)) (node (lf 1794139) (lf 9372026973210245202010) (lf 1794139) (lf 1794139)) (node (lf 206716105719864) (lf 936825693675978764) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 11208532131) (lf 981896877879017548) (lf 1044949469739221024) (lf 11208532131)) (node (lf 14698520779) (lf 9371954894725486215220) (lf 14698520779) (lf 14698520779)) (node (lf 15101305049) (lf 138003474448404) (lf 15101305049) (lf 15101305049)) (node (lf 3408159) (lf 7969669057857863204878) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79791760605869320014184452) (lf 3178841) (lf 7674584206371291693076) (lf 79791760605869320014184452)) (node (lf 11068262641749675245580) (lf 125353386279012) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 123709085556881) (lf 8265105217603160948794) (lf 123709085556881) (lf 123709085556881)) (node (lf 811083) (lf 107758783856688) (lf 811083) (lf 811083))) (node (node (lf 114358941237388) (lf 3473791) (lf 82467130572822) (lf 114358941237388)) (node (lf 99517816152213) (lf 8412697176895033917484) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511405016791359471638) (lf 981901275321548884) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16175177961) (lf 639588116658765836) (lf 16175177961) (lf 16175177961))) (node (node (lf 119859250946194) (lf 1144013269854748679) (lf 90163174998048) (lf 119859250946194)) (node (lf 117111747289283) (lf 8855446057362144362542) (lf 117111747289283) (lf 117111747289283)) (node (lf 9224362949183415074970) (lf 1144039658134405220) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 69826438225983) (lf 882782497342357516) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 99517413499043) (lf 1008922871206674439) (lf 1044925280483213348) (lf 99517413499043)) (node (lf 12249124497688531337228) (lf 1080966172666970166) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13134568224772871192612) (lf 1022435872735952918) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3506477) (lf 882783596853854222) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7379454317793767374980) (lf 3514795) (lf 999880487445397524) (lf 7379454317793767374980)) (node (lf 26941189316623) (lf 139646433460231) (lf 26941189316623) (lf 26941189316623)) (node (lf 14295916739) (lf 9371954898024021098554) (lf 14295916739) (lf 14295916739)) (node (lf 2056363) (lf 15235514424) (lf 2056363) (lf 2056363))) (node (node (lf 3556941843) (lf 981879285692973100) (lf 7969930271034297679894) (lf 3556941843)) (node (lf 3825655861) (lf 1144008871808827436) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068439) (lf 1144030862041382996) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007219) (lf 7969660049559096819724) (lf 2007219) (lf 2007219))) (node (node (lf 6375612443) (lf 125351036895239) (lf 107756703318048) (lf 6375612443)) (node (lf 14430036163) (lf 1080962874132054068) (lf 14430036163) (lf 14430036163)) (node (lf 6510338135) (lf 1022435872064864268) (lf 6510338135) (lf 6510338135)) (node (lf 3227907) (lf 7969876222341210996748) (lf 3227907) (lf 3227907))) (node (node (lf 88858040197222780681601030) (lf 1008923970718318597) (lf 120960238354480) (lf 88858040197222780681601030)) (node (lf 8707854109071898132676) (lf 116556554731574) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 108203214782563847118798886) (lf 1130517866014703642) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473717) (lf 936826793187852302) (lf 3473717) (lf 3473717)))))))
set_option maxRecDepth 524288 in
private def p38136 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x372427e8e0a9b2f38e46f68d9709fa06346e647af918a1eba456c8cd115a1bd23d3c8c70f4d4e7640587eca7370e1c219539988ca01fa401c8bd100522be45e88af0de91fee46687fa8f4323143d053979122205a3ccc8c70f314e561a58496a727212424c53918f921e323c8c05f0f22218a9c7d38f0f1d2186430938f916a210a3d1c7a30f9722d43e5538d94c2299403f416181b601fa0afc161004a057a9c5c6bd05254aae955925ca70b0c449c28548a5ef087c0ea44cb878a4bda261c4c30dfa132a9c4c1ad0b5d4e1e16482c707794e1640d882310e14e0e3a5832d25594a762d78867a53a219a9b6c73126d9138e08d886b09c6216645e8858a5531d2c0a792a8a703208c40d489191522242980c74b065a4c0246bc74b056e0cac186476391ae20443a387630dda0c329bfc72b0b121d829bec8790b594dee95088c8a6f311cc2bb8540a6ef1d2c0aa857b0a894dd64668878a6471d4436386830aae0f2c1e4932306394dce39486b10ec14c8e1639322a6e319e4387855ea6df0f14341536d82360bf298ec87d26394dae3648682a6d3028c1ab83dca6cf1144216536587760ffa9b1c3bf08fa159c2af53618f22017a92bc7510d0209441299256901722d4405535f845e1932407c875101d4d7623984dca69b149c9a647d98c1e192a3c4c7890fb14d6e9818760a6b31ab43b0489b913619929abc69f267b0f1499e53558d7a0a3a993c7510e260b1c16493270ac11e0e3c188caa607235c3c488c926054c4e3a4869526254d4e1268682a6a31d4412686c70ee21c1c18e534f86d20ffa959c74910fa4acc98e534d88f6141a9a5c6ff0e2613129a4c50f09894d1e46c8866a63b1d242a285430cb64c723b3c7470ecd4b4635d92d0a55b1cb43b2487d8e8a235c46d87890f06232443492ac8f0f1e1c43e534581e205729a1c0f1024d4d063ae87788a6f144426e45338a6601ec29b447f88fe1204018450b8ea21dc2282c50b0e0a141299fc6b50e8e1cb419b8762a67b1aec341533b878e0f0c01847538e8e1d4c98393398e8e1ca435887628c07172430153378ba21b041c287370c354cd62e786bb26670eec98b5331845a08ac2f8532f8ba2175410648978f12225c332532d8cca232446c8896a4bf173c37f925f256e08b42f8486f8f0e21ba995c8cd10d14ca61e59327879200c21dec3c1077a00c294dd29b10d14c96016815ca6470b2401853218c3e17fa98fc88f11b94c763758760a637174c2ea8030907722a441d4837906e0f7298cc6d51196233445151d98452088c8ec5305a4b622823f1c68d260a1b543f188d911414c5e35292d0a62b1d1c989d2b111ad4c46356930f8e8e1d8a986c6a10d054c2e0e38212a61309341495307a5e6235a3f2c7e5111f22f44475305846a0a64142489991321992981c7490ead4c0615b830ca5ff08ec15b8314a5fb050409052fb8d124be63a28752a5ef120c2ac47618e8e1d8241bc86711b220da97ac86725e7236446447e791521f9a978c20b0d86083a977c05304161b0c95b4791913e1e42976c041045606fc0f652eb8906156a974c0ef01da1c52275c7070e26140a272c4e509d61c52973d2e722f608a48c552e7844a089c8cb52e5a5ca47141cd91b8a5cb0e741cc91bea5c7183c1d292c0a5c306fc0f552d7a3360e448d251b3a5ae46c41c991bea34f469c1c6838b2351469e8d98393234d4b7e350869d0c914b76711838d1c4d4b6e96d91b7071646c296dc391072e469a96cc1c504a94b5e1cd839723514b5620e92d3070e10441a083fea5a70e7c1d083fea5a31d441238682a59f1b04966c3bb0d054b0602992c0a59703ac08752c9844a0c22963c74f015a02bc962c2430d4a4b0e1df8682a583083c017838689eb13ec27a8714a57f1b9423352bd80aa0e9403f52bb8ba21d343998714a57309bc056c03d01591f2646387c8905b014c41652b78456014c0df820e905b083c00c807e9027231441647bf862a069c40988cd0f7d4ad63a285452567219c958c7890eb323243ac52af8e8a204440c87890f0e232443792ad8a8a4aae32a8758a5530c4c37985468f0b074c3c252a78e8e1cb419c8768a54b4a943ac88c90f122044455830d0cc21bd2952c6530cae1bd418688af117a2052951c47d0ac64a2e3a7858f25151e161ab80a30b8e177c44287850fb620e493a866307b94a8646c8810a53f1d1c15b872d062a49ec3b1529d91b221da94dc78311b5191e3238560a4eb1a6493a52718b8e1a4c93852998a2216aa2f7c5cf0bdd4a5e3a783bf0abd49963a79264a52b1d1c1998149252708dc188529182aa0c52947d25b10ed4a363a784830b2e4a2e1e28558a5131d3c2418597078a1582943c1e7250b173c1b485f6a5071a5c3aa52818e8e4a0293bc74724ed4a063b386510ea949fe2c0927d8e8e052493bd2770f1223243ab527b91b649e64668812a4ef1d1c40888d7061e1bb43b2527581460992939c2b1061949c60e985dea4df35846b187210b021d1c93788c90f12235c3b28339185d49be6b187470ead49b61d5864ca4d71d1c43388690f121e0c46488db0ea619443b0526985fe1d02933c1ad0b5949961e284830ac122664668898a4c71a543aa5261856e0c4a92fc2c7041d49763a4846d0a81496e46c88d6a4b3028c0b952578abe191e244848b00611916322807d0c8d) (ReplayFast.packedGroup 6 0x50162b3940388fa1562a00c1ad24b1219e2a188670b594ffe2ed93fd892e214444453fb8d421c5c1b485eea7f34bd43ab53f384764fca9fbc69527d24fd697a92f8a7e74be49f8d37b06214fbe274853aa7d311cc9efc3b50a814f4e2b28558a7a3120c2b087150a1a03dc97e53b381e204829cfc6970ea54e6e28d873ca70b052c9bcc3b50a894c8e3c687f105554c562828503090e048297fc3570bb54bde28a873ca5ab08ec18a442b8cea10aa963c341070d4ab62568538a557144c39e52a9876a49726d2c7451b494a961269322a53f1d2c9c247bf8e961efa949c745254902560278094a523173c9e84d97803a4e6a6c7cd8f1b2d49861da92a8a4bf1d1495547e385321f8a323c74f0c8d410601e92c691b31a2498a48cd80aa4b52463c74b25212316196929e917b1d1c9f448bb8b924f7a45ac74727a522ce3a59040916317249cf48ab8d3e4eca3b1c7470ec522a63a59292914f1d249bc489f80724bda44ec05324bd226e19492fe91171d1c95646018b921802188c74b0621176e2e385da8bfb17242fe41d78072075a0ecc03903b1075601c81d486b700ec1ad435980760d62052c03501490476024811c821300dc08440b9808e02e2100c04b0401080e025820283ff012c0ff435d80760d720edc03903b50816025820491071d2c9304379809a0de21bdc04d06f50dde02683768ecb1d1c3b245ff8b9217fa425c8cd109521fe46688828f2b23643ca485591b2222a419c8d910a91ef646c87bc8027227c00947ef913e1fba418c89f10651dfe45a877e905322d441447d5916a1f523d8c8b50f611ea645a87a8904722d441848079046201a400c82310011f8641187e08f8b208c3e247bb90461eea42dc87f10b5214643f8850907b21fc41e47c390fe1f0a3dcc87f0f712216454889a90eb22a4453484d917a22ea3fec8bd0ff9211e45e884c905722f44424821904220aa41ac821108d209e41088348fe321d43f847d790ea1f5a3e6c8750f991e4e46387928efb231c3be481d918e209a3bdc8c50ef51fde462881c8fa323143e846f591661bd23fac8b10de91e5645586f48ccb227433242bf8fee0afa3c9c7f5057d017e3ca805e8f1b1e4c02f478b8f1a017a3c0c78b00bd004e3c080128eff1dfc009477d8efa004a40dc81b1046238c3b453218d56172499048698b0e0ccc0aa830f0de61d1c18886630dda19743b488db119a21a42a4430d8e960c3218ac74b06290c3e3a5830e86271d2c18952638e8a498a3b4c7470ed115163a485448a931d242a445418e9215022a1c7490a85151e3a485468bbb171c2ee45df8b8e177a3c2c6990f094bf602892fca74717449d153cd88a24f329d8c69d2761132e3a784caa7db090c9c5530b80a64c2a977c22b25dd4bc602992f0a663173c998534380a24d0a975c74f25d54b8611592e0a5c708b497152cb807e4b2a105c05304150836029820c841f014c107421380a6084a1c3c055070d1dc63a687708423014c10841eb808207aa2aec74f0ab9156e3a7855a863b1d4418e45618e9e15822acc74f0ab1157e3a7855e816300f405840af807a02ba0e5c5d503950d262e98348822b00fc08a4111807e0442087c03f021d186e2e8861a82470144091412780a2049a092c0510249030602780c0816700f40594113807e044a090c0510241045e01f81168be3173c2f845f58b9e17d230cc5d10c31185e2e886168c2b174430a46138ba2184a0f4c04103d107c602081f083db01040f641ef808207ba1b6c04306d90dae021836a86e3010c1b8436f80860dba1b9c04306e54a0e3a292828be7173c2f945f78b9e17da9edc74527b54f563a293d4a6c71d3c9b153a78d3e4e9a9b8c74f26e14cbe029932ea7d705e42d653e9867616249e953e78d2a2fba3bdc77b002502560608093012a1a0a9f2c54f02bd204640888d9116e1cf21a3c3870ba60d1c38a53e39e1240640b590a0a7c312142438030a7bf1ac42ff53dd809e014c14853db8e921d2c63953d98d26074c13053d78b02161c69653d58e921d1c6a053d38d661ca43b453d18baa19ec0f68274a73700a41e3939aa79f11ec2634f799ef2421c0b691a09e57059c0b68f2aa79b1aec9e5c3bb085d426e84d816d1f214f267e38ed702d63e5a9e3d125219206347f353c5803a007c0ae52b18e8a4ac29e1d25b11014f06416828ea77f0cc4194898ca77b23c4475832911e94ee62e486b30e5e4ee29ddc23b26eb0cc49db48cba6ea232a9dcc1fd0bfd4ede35a87558e8a1d523c4c78910211f963f282848eb31a3c3a28758a76b1a3c97c53b3848e09d23eec8a90fb94ec601e804308ba1022979c16b1bd549ce88b904302d63cd288ac1fd23d11d5e3a28756a08308ec9394f33a22a3ccc0b59040910f00fc01e8041110d1d8e23985830a851d563aa92f30ec54ebe2c187609efb422c7be816d2349420601f803d00863dce840919902da3dca9d6c03f007a010c8248f3b02d64472958d2b110214eae0f9828ea75336c46bb816d1c35416e3a5823b06520c32443d05b22c605b47a647ff85aa221c45487fea74f00f402093a5848609d29d1c6b70c294e864548886a73f1ac42fe478f916a1e3c02f539188924e3e9c7805e9b93017c9c881d49b4b1a3c2e382e5039a17743aa8d93910a22f44674d8f9b9236946c984fd02f2363a6e4c18102f6)) (q (ReplayFast.packedGroup 6 0x5541894abf8d2a2afaa88c68f0d2e2bc2a87c14b2a1b11b42a1550b86ae177aa84c4f50859541e18c8714aa0b0c7c5e55503a6761a0aa80c69529f153fe46d94fd8f061d5aa7dc31f176153e697c94f7a60e1d92422c7f110894fe69fc8542a9eb1a541da92b4a9e71cdc38a54f1889e0eeca42c6c1290953be35094ed8e3217baa75c65f0a8153a634a8cb6a9cf022401854e58d8e1dc2a71c14b0a8502de2db80b6a9c3046ca6fc51309b9530615b94c0a9bb144c24b54db8a264d72a6bc13f0241079e0f385f0816f02dc3bc4abf8d2e2afaa3bc39b29254a1e2e4872f115d20fe1958c9083a3052c43e8764816f2fbc2b680b71a7a3544a3b883e816f15bc05b8d2b035a1d5c46987870b5a14542ce8d02816f02dc0e84a1186560adc0aa83150cc64dda291c717250d07463ab88c9268e07440a5852283a30f3424681d0941b06b488d40b7816e052c3ab88c9268e148e2a184730b3a34320fac2ff231902de19a8727079a16740fa85150a4614845068a11029606b43ab88cf1192234c40187bd268e1e1c05b41f583ea535c97c94d991a61e1c93354d78caa53560a5854483eb4d1c43b9266816f4e242a181a50de602dc22288430f1e0c040fa82f6a9a708d444b54d1846e235aa67c84d0e8153360bc817d21dd532e3ca88c8a6db0adc9b654c98422531e03e80790a7950c63939430a98b515426e54c382361cc429bc46b0a6d53061578b8ea97f046c398935ca97b0adc18754bb82820492a5cc33506562c9a41fc59d1a4107460d6814b0eae233c46488d30ffa1ef49a387b90f0e150c2a2817102e64e242d686f308f211dc1dc8037073203442918445108620fc42087a90f421e6408480b9014a0bfc0d082d5009207443bd54b780ee0db2a5ac717073e0db2a54c4c509861c5c1b6548d88f61312921d2f50a8930be26b924297df2fbc6178775186e52342c392a3182d52365f78c2f2546305c61a8bef0eea30dc913c72128f92fbe617948d17de489ca53c47d27a152963c388c097df1de461a8c2f244e3084a468beea93701cc23353e782920c3a5f7c56717de498c4698787294e06b42d685152949489e3bc8c21182e30d4a46857b02961d5c46493470a8611cca524c2f986a523491386fd293652a49e88bfd0dfa4f4c5f7869525f2232492d88d111221bdc2df93e70eea30dc2c48c0b0a060dd41c28c2f26721ac439483330676180c5ef8b1503e652ce12694af8d920a3a9f3c5c10dfa4f4c5f7869525f2232492d88cf10b21dd461b9373185e1c843b086a9078a10a41ba83852882302a9e8c3c50ab1489ea46949b27a252bc3ba8c37244e16249f35227a91a132ca4691c7244e05f40c1915926864432806d10903024032a58c2710d0552be9e8949b291a3084a578bfd0a3649442658532a95f15fc9f3c4cb18154f46a4d8c3517fa52a42e093e7119e2324469885924b61ee49e8546787aa05ca9e8c74f291a1dd461b94af0b12302c93293d1028e30bc99c833303162f7c18f946716fd52be390874f291a4dcc3b08c2f0d520f149e8842918160dd4a20c46b288152a6a5487788f4f1e9c3c554ad83ce52ae35185f6a9532ff4610851b186a52340d6875711a61e1c2d694a78afe5296605873529471b143b854a180e614f2a4dcbfd186a305ca50949b184215eca4681ad238d52862b68c3517fa305ca4dc46d0eea30dc390858728e15236a46858f2935527e4268814a93b11ac24b549ba91a52662cd8778a4ff0ccc93f549785821c52a4ac8cb0b590b46423884d115e12641688740a9274e3c222548d982e52343ba8c370aea16446058473291e30d2a48c86f11c21d92a47c72124d552363bc8c21182e15d42ce8c0b28ef11cca3b53eb89ba4fac2a1548b811a02b2a44c46d28e14f4e1df93d2a90f0f5446987b902e552161c28428a7a31cdc9e85483a8ea16b29e8c3c50ba2120c1c293d10a0552061a2836aa4d749ac2a086550cb651aaa38d25f24d6150446d9470a8ff05f42d6547da4d651ee0a5931ca8f314542d654778a2a219a411c823108551d643c88770f06496c97c86510ec151ce92d854128e3196c3b0546fa742176a427c3570d2211ac24b884f10924e8441985db09b651b630e83750c2551aea308760a8d31e0c97c5467820e05c2a32c61d28c7143c39e5461a60e4be2a2fc1c303d1517642888d2a8b71a9c3415459a5f2515e9bd830ea8ab216c3fa54538d7e1ccc1d183b10c25514635f87330c36184c116864ea89f11ec26040bb849e02ec149544d82421422a25c22d0415512646992f886fb01ec932837d0a5a511e9d98504a88b4cac2a0544386b2208402f54418a26136aa1fc095085950f639e943b90aa22daa1cc091018150de3c188b8a86b188439f537da4be4df2a19c84d10d550c628d925f11721d02a17c293052a092c107542d90b221aaa15c7f10f19206e199881b10d147168e2910b03064892a14c2b1061d509e88f84d722455096165802702b5508e2fd91c4a843173c1b484c7283f4ba4087541d81a6506e3c687f10551506631092ff8d224bfaa0bc47d0ace0da42604867835a052c433525fa6561e0c92f5415823a504e3d78780a8231c5c2f753e78aca4f9c97c540f8ad20da423d85270e2e13029a7c44f07761a842b4934ea81b1a849a7540b81e2056aa04c44f077610a2a03c3b5114d) (q (ReplayFast.packedGroup 6 0x2040ec864922e606d412e805b00b2015c02e808304fe56a444f81d701fe0d341a9877f0dc31e6c05246498a62467c0e4838900a608b403f801b21020e2c1c99595233646748d1860f070e13c420a8465a5be42fa22fd59b233107668d281d9054f14c4acf919e83b346941cd81b3a33a14c4ad2919e810314c48cf81c9071202048d292d707360e5c8ce91990682566c22f836a810301d412e81cd0a62467c1c4808123320e2c1c9919b233a036c7ee81b303b21194ad4827f22e6468430784af054e17dc370864c88cb46641c9919d0716466c03a81cd00ba0e240eb81b522e6183c153864d0e2e1b842fb41d9810246641c9919d01b63f741c5919b04ba0e242eb8353054e17e43079173036a07620d9c649208e02048cc8393233a036c7ee80830716466c03a825d0a62467c0e4805b071211941a980a50f3a1e5c3f881b301c642fc278853888cb02048cc8393233a036c7ee80830f3e02048cc8393233a0e2c8cd80750a62467c0e48389036a45cc307853d08ca1932ad4c05b0f8e1e84acc479f8726467412e805b00ba075c3e5879b014a0f34ad54649810246641c9919d01b61e7c7ee42a780ea116c32441b38716466c02d805900ae01741c485d7069a1dec0d981b522e6183c106864904ee1b2c153479f8f3e14c48cf92ad896246823cfc1c9022203a407590bf031a446a040c79f0102020c0428fdd2236036c8ce838d2336566c956559381d60442956c3890a62467c1a09591234205961c4834106d614c48cf81c91c363874956853d09ce13bc2b28715063203dc0b2479f8a62467cac9879f0a62467c0e4838906de0dcc1a095a1a3360e348ce845f88be14f23cfc07504ba016c02e83890bae566cad483cd014a1e6c3cf87cb106a075c0da91732b42168422f919d071a11048cd86cb2b5b183c32655a9ab360e241b58341233656a41c68fdd01b64672ad5c531233e46842de8572ab53027405a80df0a62467cacd95a5ab4216f48d055a18a62467c0e483890a79566e2989593233d14c6298838f23360e648ce90bf082210548d192df83363f72298c38f23360e648ce8531257f10547ee4531871e466c1cc919d0822468c0e481952766446a0ecc05b00ba09fc0418201014a1e643e941c98392467c1ca9199073246741c48073073a46941c7919b0682076429881c9233e0e548cc838f23360d041cc919d071256940e4919f072a46641c48399233a0e748d28079257e11441b48648a57f07248cf8399233a0e240ec839d234a01cc95f4531a5be119c31b836c8407022c05741d98392467c1ca919903b2080c25391a0840707248cf8399233a0e3c8cd8389073a46941ca919903b2080c03c8531098a07248cf83990b824672298c3410bce0db422e864e840707640e4919f072a466425d91a083b307248cf839523320e3c8cd834107120dac0e4919f072a46641cc95a0839301741c48141028642fc8c690470392566c8ce838d07260e6c8cd9199234a4b1c1c0860f0bf245cc17895a90a620dbc2eb85eb22c60b4c0da81d904061f443e355a98392566c8ce83932332564c299559b8b86566c0e48532ab4f46641a095a5a5be0daaacdd59b2b474694acfc3972b3b564c8cc559b8a62050485f807300f20e2437284670c9e1a841b487170bee4664acd838b1fba466c208819b23450726039852b0a5e5674acf9199039256868ce92df87d646820e4c3bb2b3e46640a090bf00ca01b403c83891c3638741c6839b2336469427384ef09d20d041c291a32b224b7c32687150d764f343418093039200c407b81912235567e03c8389072e0e2c1c991a5233646741c284510c9956761c4959f2b3a4afc8ce559d87120e341c9959d2335567e1c491a525ae0e5cacec37f06d64662acdc38908a210548cd92d70716193c2f59198ab33020c05c5597833642faacac393233a0e2c208919aab2712b48d055918bce12cc1b7558f8dd21bc4ac6d30f24f60c32ac5c08d01ba02ba98cd31925f100469b0805f0f66209c08e801106ed56261cc85a901aa4e42ac3c5eb06e556162418506ab07212c45c5581909a1cfaabfc583291d55f6239846b19bd55ee39285150aee136aabcc71b08fe131aabbc7210e7e22fc45b93a124b6176cabac651261d55ce3ca88b6aae30adc949556f8dda0c32ab6c0c9018e460aab5c0d501963f62223c037007600e482e420584320812220c44100b6111aab4c3991d7d480e8c392030b5247faab3d4370ead55969f08506aac71ca499c931f11610a1e11d8286a58f0e7c9635561909a2372947c767251e16baaafc33917dd02de05b85b70ef155760a18116aab7232492d952caab31b04341555781160572aaac09102b9554e06c80b2aaa306347ee554f8ffa0b5aaa6c2af2a7f041c16b40b78b3602da29bc5112a7e14daaa5c46b29c1552628885acaa171a44a855547849a0c72aa2c3b507b9550e3908764aa8303c4091553f8b5a20cc43b553d855e0be2a9dc72129f154e638d8714aa6f1cb45f755358a8a21bc470952caa67028ca98c10702e954be0398110aa5b54945f7552b8d821cdc1c28612aa530ec4327552783a61772a92c3391115548e15788aeaa43198c18a551f86761d92a8ec33b2a3951c6236872128e1547635a8766aa371c8c45748c7865e08ec46355198cae4be2a8bc243052554561218682aa27) (ReplayFast.packedGroup 6 0x58fe02680491bb158f6381870f0a121044283563b8ba2175410756399c6658de75c85a91d8558d63318546ac67173c2ea822f03d94ffe348835727fd58c62bb84730a8558be2e785d3095a0dbab16c5d10ba613a41c3562b87d60e9c1b6562986da131ab0ac03f2c29589e7268dc505a63a12b12c05f10420d72b11c3a701ba0fbc233562191b649e4187561f9b0605b46de561d9c66360c0b681691b7a57cc702453581ba14d2b0dd42b05455866976828eac2f013c02a84329d5f385c70782d31b5137967578ec709ae3792b0ac0eb01164c6ab09c4b12ab958463568721261d079e38c81e6ac1f160c2bc8c5eac1b31742be8c6a8fb30e943ec47918f221492411c3990b460ddc4118442ac171e3440792c8ac13199c3378292ac0f20c44315605a5da57e4b01c6a30bdd5806074810e8fb308b43ec55ff86820dbaafec3c5085d13e627c85010e2957ee074813f024557e60df81e8aaf711ccabd55f78c36512c30955f58bee08bc2f755f382864b2aaf8cfe9219606648d155ef877e15942ae53278e264c9aaf6c68104a2094c32355eb82364432af4c72d261d579e1dd84512909579630e952aabc7174439b9538abc3131c1fc84c4abbf146c9be553988f654e2aeec8b70e8149ae395847324d5576e0398124abb34bd42a355d78e4a1454aead2f92ba750dc39e55d18bfa1cf41ba850f0a05573e1c2952b2b6e143430d92fd045a5736015820aab9716643b855c9ab421b4aae3c11b219557161ba84350851570e3998796ab83215446455bf91a256f643a86d2ab7701cc090450b8d8a142a993c56107964c9aadcc4830a0556de1c287370a054ebe39593aeab6b18ac39e52cf8ba24b3aad9c84d0e7956c69c088e3261d4a1638b9284ab5f163497555ab8b1a4f4aad4c7990fd5569ea8a873c8ff71fec45c55a5a61e197418655a38ffa213445782d709221d02ad0c84d1149567e39d8496ab3b0abc3ca559b846e0c32acbc44f26c9148e3528522ab2b163428141a38f86068aac8c87f11455606ac088dcab0f11ec29d55658c56176aa8ac87f117151bea3788bea80b187c2ed53cb86d213220f3c6a303cd4c1698286d2a4df49bc6a5531988ce036c219411f8056009408f9564a5bf0b4c0ea52d7a59e0e1a07ac0f501e61c5295fc08901b202b405780c1255b0eec36483f4a337092c8ccc20921031b0c147489f863e056a204c0e302111006204866d0801209e1fe83e90d051fc635185f08f6b210c22147a38c9a1a6c325479f8e3217da3cec8270f6910c624a833f06b110ae21584308f2f1afc3b846e18c9a192603c853a8bdb01cc29d453587e6119a298c3bf280913be36293ca89cf1bdc38284c48947199c33a840488bf146c28a8ac487eb1a94a8a43e381e24bf21a6c68926310a9e1c8878e83930f8c1fa86828367128c25987148047008c8be405d8b86119a011c531233e07241c4802323360e341c5919d23321e748d040238712008c79c81b300ba46741c9919906820dac1fc91a083b303dc045831902c506ce298919f00ba46741c9959c80bb14c48cf81c9071201742088413082a4f34227853b09de05963b8877880bb008c79c84130816037470d8e1d2b1602cc02bc2730d05008e1c4805d0046469496b839b072e569c8ce402380ba015c8b180410a62467c0e48389045e05948cc95870102008c1a095a100fd059602e8393036502062f5836e80bb015c8b1804103920e2402e801f054e08bc03f80811fba036c8ce839308bd020600f838900820724117807f013a14c48cf80b501be0204298919f03920e240b281d885c703dc38a41d9803e010411781d900fd0a9e15391a480bb14c48cf805d2b450596298919f09d213c4acb91a280bb14c48cf805d095e468202ec531233e0174040d19b0716567202ec05d0a62467c0e4838901021c1430584ef258e14ec2df84c88103015c8b1822f0392010495e8531233e0e2470d8e1d0102566c8cc8393233a0b8c0b2871485c7139c0ecc4590a75059602b82db22c5020602b9163045e14c48cf8e1b1c3a02048cc84a30bd61c5407fc1c303d9020602b9163045e010402a8e1b1c3a0e4c8ce808103da07a42f282690826540a040c05722c614c48cf8e1b1c3a070c38a84a123410176298919f255a015c8b18531233e07241c48e1b1c3a01748cc8397071646948cd8081022208bc01592e905c602162f481ec810313bc29c405d80ae458c298919f03920e2470d8e1d05c2044c016836f06d617ac2f691a525ae4ba41cd84ef233a113c29a405b8456082a02cc5eb0c9d015e298919f039203fc8238057223603ac956811080af097407f904700ae19248cc8393233a14c48cf805b010a02948d083cd096256aa02bc6492332076412e808101fe411c0b2822d22e606d402e879b0f2e1f2c44f81d7059a0d340e4805900ae043c96580e10ef6021488d464983b2097404080ff208e05941169173036a14c48cf84b50392016c02e83890222045c01680eb059a0dac88d81d5079a02143e586e082cb00fc298919f03920e2495e807f2336007c1c59199096a044207fc1d9010209748d0816b223619248b981b501fe46640b28fdd010609fc02d805d231a0b4c0ea87a301710596298919f095a07241c480910f3a46741c6919b068256440b2479d895a16f429e40ff87160e4c8cd919d257e)))) (q (q (ReplayFast.packedGroup 6 0xed492193b4ae7f4be4b94d37b11ad51ee2c3947a8fcb07f43f29728ae7b18849dc573b84861a7c341529f8b0e05543b387650cba196c375929eae734be49839524ae6f4a0c983951cae6b18acb9252d18d3e0f1496855ab890656aab99c02700560572b98c6930c565c94a8a9526ae5f08d414c92832e5b4f643f0c7e111a94e66a30930e88c7118c9cc572ba5f24dec45957298c3e4ee2b93c2b127cd566e158959a99db18ac676572585fe1c9c39f401180920042a10c71728415c76344971c8f670e3c3d954b588f652d2b46c2212d19510e1c5944290630134418558982765622a70c73129c10d1e02a8346a6031cb49805703873a5c0ab45c12d2d15583e390946aac1b583cb06411f80da047aa6bc0e929ad1b861d886e0ab1f1964ac7554b8e62552a40dc58710354a4633492908fc71abc3f15723856e5c8ab90c6bf2e4157a635695e88f2f1cd43cb40e582620392b35c0cf2cd55b961e496e4ac9f04ecb274431871e10c296fc22125bd02de2ba80b6ad971604a9254358e4650d21bec58f06f912fe11784be810b08bc0425579821655e202cc22f00b15a7e1d5969ead3308b4b6555658d0e5592accc0c52b3155b6065956caad7035cab54abf8d122afaa88c6892a21505e38b941691771ca445d48b18e5222c244dc74b113559ce06c9672ac5f0224b4c55ff873e57faad8c3a92c5d52b638c94aca5df06fc97752e180824b82980c32d2b624c02b91c237065a0c32b90c7332bed3ff60c081851ff95bce16296f2ae3b5184af45719a70223543ab5715ad7e184a99ad33515921a5c674533599d21a24673971919d21a246739715266a3144b8e97212e2e1cb45fc572186622cdcb8fc6bd04860a3ab8ec2b717f14cd6674868919ce1a5464c971d266a338ab8ec68f19d15c6e44885feae2b33a43448ce72e2a5c663b98ceaae2b5c545fc57178ca2195cac6571586722fe43968651261e07cc5fc88df11ba22444019715173a0abc17f82f6ae2b07cc3288ce90d121a3c34b8ce719c62b240f3861d0c6e17fc6725713876214f23cbc6bf0f2e13f430d5711986a323c1948b72ae1f0e6406b8780ae1b037405956d18e2e17d225fc3ab2da112ae25584bf0e29039626b80e502395c2e36480c0ac0f1b24a1c437789a6168c1bb96070a490dde26983768c331cdc30c47b3809a135c008c011106200043d9811ca9db07a4a7681ea83af08742ec81b503ad5c2635d86e72e0f19b421757058d9210b2b81c2292e0304f43c756ff8d3e1b9a005c03b10521e3c0058358adfb19dc3408432adf703741f98202adf3514432256d582865b5408856f78132025c34156db8e2e5b6ab7ad331041d5bce1618030ade300bc0f5405b837e016ab77c6bb07761a7434154b589ce131426194b50a115bb6323815700615bae34a83b507ad525e3a89496add31bac24b45eda5f20abca65429580ee17b2146c2950cee0a3244bc5c90d56225ab70d6e107fd5b9e2e985cf06dd50163439404adcb00a4016848902b6157ab71c08b0159231611d88c4adc31a940568400adbf10ac96396bf07761b0421756dd86d65afc1a18428adb71a6c2f856a5ad4a0e1a171c0f905c54a163509284adb31a842f856bb867e5aeab6bc1b503fd5b5600f801702860eb403f56d3874601fab36c0dd2cd955e6012801f002e00acabc479d823a1e741bd56d18bd6192ab67c60d041d5b3601280acad97183c10756c98a9e15b2b63c3ab06dd5b161d28386ad8707a4b0181ecad830fe405756bf86820e7c1b556bd8e6a1674a5156bb871a0ddab5cc47d0abd5ade04480d9015d5ad611792bcad6711f42ad42a7809a0a9ab58c017003e01fab57c1c305955ab69748110ad5701cc03b853b08f614f2b54c0f52d255a9e1a1836ca887013419f9442ad4b1b0430a56a3811a023c34156a189da5a6ab4fc5eb06d902061d58080abf308acafc569d80f20492b4dc1412a815a6606c80ac8837103c20d868280bb0eb402e482f87160cfc1bb8359103a20bab4bc42b077610a425196738d9259cab4ac59d29c910961a28370883f107c2128682acd7097405255ad80f201ecad64267843659aa12fc25f0cae099a02cc3ab00b117a62f492ecad2705042768122ad23012cb47c78d2d1b203c184568b84420bbc184483190624d840028376ad1300ec1ca9360ad0f165c092568589ae379ab41c87f11195a0676585a51da559fe048931a9bfb38042d48dfcacdf0e24b378ea8acfb1b44713567b896204fab3ccda9026e38b21bcc81306f133b63128cecacd70bb41844cbf8ba218ac3108cbf06ae33d2754d66b1d520e4c75f5677827604cc6dd567581b259ce04480c08f6b1e3c3da5671828612c429e413f827e03a408841e580f2079408b566f8b8214d2b36c3f3015d59ae1cd83971d3d37260da8dc8acd3033406a8d7aaccf12ec1fc8370accb59443128d14acc7007403180aeacc319c433c8428acbf590c088565d9d7e16a47654d998096011c6cc55a1ab421b52b16c3a32c59596e6dd85a91b6d596670f81671bf1595e71381671bf9595675c96538da239a2b28c5cf0ba2344c3158d1aac9f04b40998ddf2c0236ea411c4d3104559360758114ac974b2c0329614ac0304fcb0056499cfe1cec7615647ac8e350c3158d4aac8f18843128d44ac8b4a843fc5643804a02bab20c5d91c3d) (ReplayFast.packedGroup 6 0x62c9b9560dac1a31fa9bac2370d2e4dd2c3ec4db119d582e2ba84daa9b70ac411d83129a8718ac6a1546d844a582a680c8cf11924d1ca3686bf2b8615d426d8d0131025432a36c8cf10b22344448987d29b615d4a5144db8e4a144c2358859109a136ca3692aaa5eb4bd4a865885919e4ed2c41c687110962060aa8c5eb0575dc4bec8d0aa9b7536cbef982b1a15536e6a58d0d0e46536ac3fc32f2e555446a8892f8b0fb34acbef8d28b0f723744454425868610942b047df90a21f7ac3cc7350e2961de11b973eb0eb010c01f920eaeeb5e6cbba587385b61c52c38c4830b3215823c2ccbb1a921e145df586f8ae64a32c36c6c72b9561ae2cd94a2ab971cd4ae55869828e4a227f8d17d21c206047f858678d6a4e62c32c31d0e0e1dc2c31d7e3119d6186b0893c32f79617e31b952aae2b18dcb8a85ee8f8f0af415d877b0f8e0752c2ec7572fda2322c2dc5891a01616623686f4b0af07f4301584b8aea0eec35d84512bce4ab42148c7916460dd499c86b103fa612ac2ac4510dcd1bd63a386f4ac1b5834c1f58538d6a4c3abe7d3712f9e157ac28c8c924b65842c27c451300e60a2c26c74f0d7a4b12c25d31f0c05612640a98488deb563c37a88af2702612646e95a4af5b4ce4bd688daab1f1984ac75847a5365432c22d74f11b5610e9eb8d5491675c6445958418d7a4d4ac1fcc6b18fa51c463f583d8b0e5222b9dc6bd2e7560ee34e8043007a6092c1cc74d0d8e4d4ac1bc15902ae4c6abe6d6f72f9960d63a686c7258960ce5de9523184560c6ad188ceac8b5914b93580588a26012c17c31b0d0521b6228886cb05b18dc373582b8a261c949ae57cf8912122cbe78682b0531a742289796b04f400c87881812341609622898238776100a1c1c3832bed219e2bd8866b0432244bef559d8e4e5672c0fc6bf0c256076392957325550dce1d48372b03715d4ae15819a5562e92c0bc4e50a655e6e02180410bed5dd6bba979aa7fb0d5c9fe97bca72b211c42687430e82187437593950bdd60560318030af5311acbd454df88d6537a842cf77233e05b48425813877e1012c08c51318d1567e97f83572b3d603e9558bacaa371724a8d580d8a26602e95597f3afe6125ac04c80111a960161dd86bb0d3a10a49e695ff300a100ac03d62f0859601605480ab0181600eb5180b0af6323249a3978308da233c42388d110765ec2c00c6e700ea192abd8d7b12a895ffeb5f85eea6534ca4bfec6790e295fc615b97f0a6530b0c99457f188d65fc2bfdc5d906b55fe60b58f42afef041c4ae57f58d9210babf9c61d069617babf8c73125255fbe39e848f2ac95fb6950934708da053cbe157eb82ce1262bf4c483251a16fcadb57e780a6015430d57e58d0209d2bc3c6ab2f0d55c639395708b271cd42c994e4afc71c9c15795a2afc302d4afe57df8d56189439185feafbb4e84bde55b98e6a56e273ec2af1cf92e3664094ef17195f6e01b803b09395f6631287230e7d5f5e35085f2964b2c7ca958b24afab1c642fa57b3820e5ecab21c0732c855f4e9748114afa30f142c7855caf9f093c1258030af9b0b8c0ad57cb892a4702be4c6930bb51fd624b88510fe939f673e95a2af8f120c38a57c5805e0d84ba657c38a8e5f063318310a9bb11aca6e57bf8d924dbabdec3572ac9126e3cf834b09355eee0128110af731b24214449b8be20b9430e80fd09354aae39292aaab0701ec03c864e8937560c24d5591aaca564436957b7a68e151a89dc16722755ed640a85470cbe22babd9d13b2c9a41f2bd8c16b09395ebe2898d20ab431a1c31595a12e695eb62e487232e9d5eae35f87330c295ea62898498af4f1b14bc248718e9621ac43888af2702198418a57a58b2a528abd1d1cb1fd6066c866578587765e12bd0d5c30c895e6e3cf979b0be100b6014802d02b55e7e0c48ff0868b0d14bcd54df8e4a537abced4ad03ce5e6e1d5836aaf33113cbcbc3bb08094b0e34e92c2aa471c9ca915795ad7e17cabc9c18923195e46051869904c55e3e2898d24a1833f7c0cd90c0a1d7431c0cd8fe49ffb3f9c864819b238d3ed67da9195217a066c7ed4fb59ffa43ac0c48fb4af1b4064829819b1f2d5e2e0c48fb2af1307f4ba857878c4a1b52bc2c44f085d356e6ad86211ac10f9e1f383fb0d055e0e236977eaf0344ec8c981691edd5dfe1da8546aefb5a8c057577b8d0e18acab295910da95de6333867507fd0d0e1a18370aeef1abc36a577583c600c2992c02926495dce1cc87b4aee31c942898740aedf18740e685f0aedb461c838816722690e0e02a838300615dae06e96e2aed32154450543f8cee19ec340943e9d033a0473e8794aecf18946ac52138132022c202520fa42641f424a920eaecb11b42a35763ad7e17bc1d29752ab07560c39e5761820e2f32bafc51317595d7638983190abd5d6eafc860d0be15d662759757a5fa1432baac2c72e660c72ba9d5f50c9a17baba8c7230d5618942ff943b0e7d5d3e3a4846d115957b62f8926d0bed4c9eaf6932706395d362fb95f503d15d2e34e86bb07764f34214962f2bfe100a436c3bb0d3a4f34b1784048ccb0ed43328885270221b49305445a75e11cc2c1944511b55d2604580b0900b07f417b82850fce2012ba3c61d0da95d1634785dca6531c4c16293290ac15d0e1e58030ae8312241e48558a487)) (q (ReplayFast.packedGroup 6 0xac0ad52eb820e1e54c5950418c4a1c9c447884d2fbe0bb439f4e9391b64caca714e6582825c4a680c5892a952936116828c933b041c77c488b8906165cc57928883f307e44458a4d133a34046118c110ee6308434492f9119e23244269347316a307c31292ab1bbb5af46024d0183f20cac4454add919e2324457934729d526764ce8a4d0e4e0cb46aa8d2f0eae11b415b874b119e232445793470cbe053cbb24a4d95ba29341958c23180a1c943b98c2127b61d5a63bd7eb110529364ce848d15ba14cc1968d551a221de43ab86cb0a2611ac1968a51149a0ca415b87270e96234446787dd10b2213445797712556171c33086531cca0bbc181830105fe18746a484df177e079c34d83910e322bb4a0d85f1019e2d7e0e6826495bb2b741958c2295bb2b74c3695cb0ee61aa435f8b5f18422c4c60f86890c4a4be41a688d104fa60825afc32916be2d7434492f908e323444678891109a11c256ec32b133b0ccc612488b91161dcc0fc8c7d111626746358bd90e4e1d14680981a933b1d345ec87270e8a12344ce853318be11ac289877318f663142e895c30e6615d408d94e110ae20cc45b977125560bfc173862b171222b463b8ddd0e32280e07a8126933b61b4ae5877316461afc63d8c790d12189497c95c12771222e5ec81f9067231fa238d7d905da5f7a237c4830ac258d497541fb829245020fcc88b15ba26748208773272e3a4c0fc8c23180a308460f87570a261c9431295d283f31d2c15b81f91aa2343ca2b8d4c83f30adc39387572fe255c446888cf1192280c4ff8d0d1a1611c4237889110ea213495086890c4a1aacbef86d50da660ac39e830f03f207ec181814d0ef65c3aa2bc62530394e5e241986d2b96166433a8561028e4e5c6118c2116261a249f95397a8ae35446a68b610c4a226c9cb93b8a8af0adca2b8756a08326748208c23184a577460f5041933a41046aa8d4d267260fe46d9279056e4f9ab1ac3bf0ae55696ad28756933b1d2c246899d0ee6570c2ba85990a6658d461194551a1d58d6ae185990aea60fcb1a984b919e1d5ac1fc2b730961a24b8dc14928b126763bc899d1846355439382b72e36343c23586f4ae371234c3795e78b2e579a4cec779091a5c6c299899d180a30943ab846b0a261c9446788c9108e496c950989531192676b8d899d2fe234424cec2b731721c9c246971b0a6617443a7983f0ae64884c5d899d0a261ad4c608b42b07f0adcc5c87272e361744c5d899d309a196435a98a708d62d0ab8dd041184a1d5c39088c924b64a84987865d30d20c42820c2b71d1f1d5c46492a127cd2676987930111b6195ca34488b98fa222c4ce8c79318e1dccc628c7a933b222c62f8c7d133a570c35f87330eae15d4c3e499d95ba1234445853318be144c9108573077e0f34747846b17b21c9c4d0899d0e9e1de463f86cb0d6e60fc34e8683119e2324423884d24b6114424c84972ee24aac9879219020a0d2c1cb83010d6a524c2018b2301860234820488b97b21c9c63e8add111631e4c63877330da572c3ab8c7b16461aa4468862503fa5c6ac63cc7d18fe5776a7f93389117222c2cc95c2911712343bc8c7f307e232492d888b0aea4a34af38572ab3b5674aee58c58d12317c63c8625255651a445c58a58e8a6292c61c6ad2e3962fe0649322b17712342998ad1317662fac60c3c52e7562fe5768ad108d6629ac2ed2b7051d612e24685330e96515468653db91a2233c448884d27b6307cb1ad5c30d7e1ccc2cc960b18094f6e31286ab255617f439e8c0506ea143c2cc95b89d27123429985c91d1a144c6854adda7b612342b68e911d262b74236985d0e4e22bc40a886b119e58d4c1fc75718f958d60a7960dac6a0c5256ece93091a15b46968c6b182262e456e8325175e0bfc9044e93891a15b47498e950dda62fcc2e82b7055e31f45c498c10ef260fc63f960d0d76612c620869524c65ec43a9835718f231dc39b87190d365c52c25c575309621b2c60c7731a016176611985d17b162fe63582b7182162f66aa85750b06579c687581b88da31f463d868925f2233c46488af2a364d1c32f8c7930361502c5dc5131d195fbe31597eeb17308dc941937b0619569e31595a72ac9340615b8c7d18f61a2497c88cf109a3404bb898b7ad7a317a680c2b718f61a2497c88d111220ba417597df18f21cccb5e8d00b16b11b4ae1857502aa150ac59c7f905ad50b608d858502964d74a168542b16349ec18a58af8e6e0e14adb98ad87c61432c55c22d042162a60fe97deb14f1d1445688af11b6233caba58a5a50656744645455856e144c235872706565384746945490e30cac15b815510e1628e31285fcb1431c849ac529b8ec64a6c9d7589f8d5a4ebaba5c4512e956076235981cb13b49ecb08580d88d66032c05c795109222dcc05589b86764c3aacdc3332b354e4e3929392ab1b0cc435a823b2b196266b7b815aac4305241999621261d4e4e23585130f2a4e4a167c5dd059e1cfac4bc621286a0b3c2ee48258c56171c390874711be23749d0884d2fde22ba1adc77b104a0d6ac4ad7eb233d624e9468597300a15cac48c69b0bdd55d6aba92f8b11f147c1838740ae875d04ba18558ab4b232492d92a12b496236987988b8cba0c42c44c62111755196a9594652b6d621e31095268c071ac4301588182e2) (q (ReplayFast.packedGroup 6 0x5bfc228986e97835e541968727056e2f043bb97ad064a6164bc0cae31a7a08dcbc057ad97820cb439382b730b25e54a758bb29b03028c6c057958e4e5c9abc1c30b064d399e15b8e66ae9f1c9c15b958d29d62c1a3c4c2370f125c8a5e0c32d0e4e0adc3bb86f529d611acb938bc11a422eac35683252602515e11b8ad897831c9cb9387770b1a2f04192945715f608dc98086b12fd23582a2bc32d2c22236c93c986929792f063939727065a0adca75958d0e9e0c2c193974f160e090ca2b8bc10b9e1a8cbdf5727856e5c9abc0c6ad26011e263c49790aeeb1b54369970f0e795d6e35b86168feb171c1ab87f4ae9f53ac5e55727865a5692462c6b5118953c619c8c208b9b1644a7842b98b9a0ae43ca43618d420ef41b08030ae2b04fc28356358232583639b8506abbb1634bf455b98c4a22c2ac8c6a10e3260321b0c36107fd553e11a82992f214fc63ab814927e154fe2c3948eaa7b0bfca9e550f88da1c9c289942ca9e71a6c38c9774a74721342e393a2a9975c5c9cc47e38c4a07f43f153dbb15a56e29d1d7ef115d4bd62e894f29d2f4a84b934e9191b63a063c193b49cfb15d49e64e6785fe54fa6eec6a1259d21c615b874902aa21c4bda960c9a5b03cc0934d01a5620c3232cd8a70ca619649cc4c219a02162442c987a976f18acac84b038ffa0b52461c7192a95200635b84da8687161c0a598470ec107e61a181f918451e16941814b25e907e60fc83430f0a2dec0838757119e211cbd48ddc8ff31dcc61041f98686309439081f9307a30420fcc34303f20c7c5bd81070eae233c46488d3108e496c3dc97a9180a222c9448c1f028e620499c434383f21234393831f16062ef417f82af020e0b5c3fc83430ada34b42368e80868707e41a18b03176e353418f8bbd05fe0abc08382d71002230cbec87731aa12ede0fc831f06862c0c5de82ff055e041c16b88011186570c2cc979496071234581856d1ccd2c0e1a18bb72b8607e43b9831f0eae23444678891109a3a345dc8bbb16061894c3698189ccf07e418f875711a222444678343176e570c3a28e7d0ee6399c581cbb9177662a45814e7d86861b1c0fc824d063e1dcc1478e6703e62ee4bef8bba976f07e45db848d0ada15d43a2831f0eae233c46493471cce543c5d74e678e4e0bfc73e4d0f8d8e0a4a684c59b2b852ede2cd834296b74cac23685470cbe5d3a44ec3392c2121b62c385428c33171ca6593b48ad7036c04a4343868607e418f954e86870d0c23687490a7e1c9c2468785113a18642b5886d0eae233c46487fd24b658d45818abb85fe5532436c72716c20cdcb1a8e9110d9186630c877890db60cc46e46198e4e0d0c3c2889d1576186429f848d0ada07e4a448575064221b255dc53f091a15b423687490e4e2aec5ad83372c6a3a4446e88db2a461e0c5db4619913a1e141a1846d0e921c9c5de8b6105fe0abc19b96352f5a23746a68803109a22bc35b8637317a0bdcbb88e9703e6343c30a84fb0c312aee5de8b611a8e0abcb1a85c7308922763c28343157634243bc85cf0a7e12342b681f9049a11b43a487510d361af4c208293051e0eccb5b889d06420c740a3854710d621bc3fe88d32bba1d5c17f82af2a460b545758e6704ba360244ec69b113934263bc8abb0b9e07e412687512ddd2aee1a181f9049a1e143bc86bd1a120a4c14796b725da22ac29f848d0ada1c9c55d8147307a2ef49b7c2ff2f012aee23697b311924d1cbc1854719722aec5cb865f314934261a1853f091a15b40fc824d0d7a0a4c190962f30512d761bf8348950b2d7497c434383f20d0c5428d2d063e4e7c5d74a858ef21a6c2e781f90ea212343c2954f064234249ed8a850d6e4e8c128936e950b2a14aa753db950a1a6c35b863730a94e8e34d86b727461bdcbad93daa74718dc35b869b2bee5c549d15795aee2343a9edc69b0c6e4f6ab8ac05b2f292a163938a852c6a237446d87830eae2ef4746c2ff055e3a32aa7cd55177e4e7e17f82af0eae041c5aed54f119d2a165b08a8516ba0ce49cf4d098d36173c3a8824d2f7d0d0e39381f92fc65ffc1a18d091aaa352468887450b8e1a3c23585ed301534263c287470e4e2d6c19b96351a12237446d87830eae343c23598328f0b0c7c0fc4343affe1de40fc831f2e2a0d0c1908784868712340fc97150ae6093435e828f03e60c7c38e93dd0a661d44c0d9371063a1c1c16482c72eba5f4c1e583c9068600c490782ff129d606e0a397b3119e2164c1082af30355ece24685732bba0bfcbd957158d3a0efcb8a58218e4e200c42c981b05fe0ce417b581b9a022e92bf1c1f91a5a349c2e393b5119e5f8c18f8baeafff07e4bff8d551a92171c34792f9119e5f8cc05c31f177d5f8e3a297e2afff5ffc246986eafff1d1c3bc872703f21a741df831f2e2a2d6cb1a88dd11b61e0c3ab8d47177a171cbf1c2ff2fc55c563a8824d0d7a4f7414798410baa1744388820f063a01bcc1b4bb7a76a2eda5adcb5b16065c542e382ff30c55c565b093b516b5227637f87072e2a2272b1ac33730a557765de958fa4c62e5a1c1c7370705552e289980aa9e7120ca7954eb85fe0cb415b87210e966124ac797e2a9c70cb415b85590abe15d40a398b10ec9515e41296109d1b1ff4a9f47858f0a2bb2684c48d0a66171c74685131a114f6ebff8616a72f) (ReplayFast.packedGroup 6 0x144c15b88c319921fd46af869b115a552c45c87192f69230e143848d0e4e0adc3a58b5f118636042998757119e232442388af2542198463bcc771c55230e6be8b5f09361a74143848d036a1c9c15b87fb179e360429988c30b8e17247608d5f1aca1c64a7548c38d3a1d2cc0e861d08a238c46b286211186357a718c6b70dcd36063bb849a9afb2d7c24d869d050e12340da8727056e1d2c3fd8bad0eee14cc69286190eae34644678719115e4a1c76094eb1a3d2d7e24d851b15031ddc0fc489b8afe538224dc49b0ef1204628d88ad2f59126e14381b5093611acc058d24893706d424d88112ffe5eca408c49b10220a1c24681b51a4a144c44d8a810b92359466485c10b7e16dc75983c50d8257f421496b72d7e35f41ea8ea0950317242e38811091a06d418596e51d8216e42e18cc91abe35943fd8bcf2f3a1b04afe8aff2c5e360244dc74b056e1c9c0da82870936349428988af115a1e54c0e87db1172212430e97832ee2125c17f834b1ace33246af8bcf0d160c9438c8aff0bea08dc0518b5e8937126c1959570893720442b281b50e4e21c4289889b0b8e3b042dc85c314fa2a046af93d32bde1fec35086fd0e26122c5e7921306c2078c24d489b90e2144c0da8727056e1d2c456879511722124bb882ff1ace2f3cab995911abd21c614381b51a492056026804909bd2046143848d036a1c9c15b874b1022205443897b30ae2233c4648847115e4a84330981b1a0e144c18997eb1c6121c639381b5050e20443a582b70c325fbc6838d350a261d5c3fd86a1119e2ed438c8847109a603240ac1b5050e204439388711a812046236846b1a0d0bf673393b4850f602c4088773102259142cc873529ca120c14386bf2b9d0a1e40896450b321cd4a728483091a1c9c9ca81f908de146c0a382fd050e1aac312939b117e22442fe837527b50a1e28d88112c8a166439a94e50e4e2dbc19486af113606b440b881510321f9c4268787273616c421a86d1050e1b14bf042fd856e0c2c5b997111ac208ec0fe889b0d6606b440b881510321f9c401878705120bf40cd85aca72b1dd440848d78eea07e2408c811036a1ddc0fc851b0ff6235cc058bce91af20443bb9645091a61bcc0588110d3a0f343bb81f90a361b2c0da872714fe29ec1928aff046e60846af8719029206b446b8815103221349ca87870f724e6c18183010b6205cc0689476b04306d453d8a7f079a146c40886cb0e4e05240d688d7102a206442687870f724e6c3a085b102e618bc316830330330344a4957e98c6e17ca408c8110ef1399e31097e890235914445981930421a2cb2281b50e4e61a4c198e671aca4f9c31288109ccf06d4345983330560cac7338325179d60ce15b832b28b160ae6b2982b15fd60b6c048abab0570adc3a5823701460c4c40a8819250e1ee42488174ae370cacb8d57758ef65dd2c10d6452b5606d4c058cc8b03306d4c058d66a94301dca5055c98d561894ae45645891a0c2cc0c81f90ada057c0d681492249399eb228e66b0371c9c43858198eea5fbc0da8d4130171d5cbffc8c925424f9e15b832b27cd1fee39382ff1cce1fec3a057f38d561b4abf7c72708da21c2bf4d437273550ee3938625315250ec9cd57e381ea0482ae4d5c927355efe39382ff2ace1d02bdac74105fe2f3a438c32b10e1416e15b905aaf674be49318689198d5eb63ca88b910925fcc9cd57838c561fd466355738b8e55ccada54578e6e515abc0ccd70a2a332ab93c24504155c8e1a0836ca4d349e49959268ae2f1c5cb0156218d7610b2ad4c6ad0da52b063458ac0aaeb56a415152c58e9e174436192c4aa431d3cbdf55038d6e60b2a75c6b70c6e17bc1f586e6a9c71604a7c5383917222dc3c1925b2ae94a7e35d9502a4f70cb4c614a458e3613042628365148949a6a90854899730f142c78560978f14549344ae387521322522c10d00fd238e1a584c88f134cac2a246f583f2339a0dac1b5065a1604c1f9382836b1c9c37a81b52f2a2b8c5de875d064a2bacb91938111c64e0cc2197232702238c9c18575046e4c0440c87b9102e1f7441d86ad0cb6292452282b7065a5c5cac6847d078a14c42b08cb9028e1e24051927502ea05cc1ed83dd043e04cc069839328352f06434927b253d2bde2c48d0495c71bd49519795036a2f045718155036a5e5437a92a317822b8c39382b7065a0c3c9c087d711c658449c193390aea538c23d85272b6e2f1c1928af695c72ecc1928ae297835c8c9c088e3270615d411b93010d621ab437a92a32f2a2f042c194e308f6149cadb87771ac1538e3bb8d209783095cbca87772f012b361ba88b08faf4e04471881910de11cc2c187690cb6152237acbc10dea5e54674877719f61ab49808237064a2b323d3c7a702111bd65e08727036a5c9c5d044d18af24f7a100c47b0a4e56da0dac727065a0adc37a9849109a200c3fe958d17820bfcb9282d705aa1d0417c82f7043a04ac1ce84d1036a149443287d704021ac4b105457870a14325e0c75d17821de45e081f90e4e146c19682b73092213439e861d0dea11ac23684692f2a1234a7583252e9e15cca2b8ae31a0a08dca9593010d6234e2a2bc3c5251a515ca71574f8d761a74c2a54eb978207e4393851b065a0adcc24884d0e7a187437a846b08da53acbca848d2e9e2ecc5d586bd2f06))))) (q (q (q (ReplayFast.packedGroup 6 0x1c64a0b54238e461a2431295d4a82f0c7c9bfc7732693320c0808c28a4531a24bef95c125f133c6946857331265d2a642c7190e3633c418f8c2b02023212646c7212b026282645cc2d0202321a644ccef0c4233d263cc68925f2570439186ab0c4a17f41ba97df0e3217e436586450d1217243a286fd0dee4be41a688d1119e23249d08875109a1b4c39f873d01ae0e34287851f18f20bb417882e9245243d43ca85b70922140cafd908a98f308640258719059a1fecba2897b28d9096e12d83dc98c7322c62ac1af18aa2e3463c8c63191a1604644931d8a361c84a414c89971a06b463c4c63971a31e43b98c89035a2e3463c81af18aa1a243ad88d30f0e0de4b5e8c6298df1b142144b8d98de318ca37872b082e31140d78b8d18a931be20b8c452b5631bc0d78c5528de2f762c39470882f06bc62a926311924d1c20b8c6f2552161c2bd94eb1919105e20b946f082e498c464925b0eee3224b08833917b94a66048940a93571ab49bf49a9885223361d18386882f06bc62a926311a61e1c46788590d2a31e420b8c630afe4a641bc843b19121c94a6f81830ee653e46464417879a06bcc3743798afe55220d7d42318f206b40d78c8906f2311421d841711a61e1c2d7857f0b02318cb5e8c8c882f0de4622926319150de6a118c79191606bc64481ad263a31bc2b3853106f215d446d88e10f061e1c9da85ad1902143ca0b41af99164c7463781af0ace311434a942318f206b423e86bb119a318c2cb92890ee632342c084170b5a16bc28784352bfa02440ad80f10a0e1c7c5ee833929f1233698e8c6f035e159c622942318f2322c0d6857f24c61454a4a41afa84631e464581ad263a31bc23e874f035e31142989363077e1a742ba928d3052166c22886bb18c623340458c8d0e5610b40ad9475257e03ac2d686fb269106be98e8c6f08fa06bc0f38c8c88eb03ac21bc09102b5105e64588790f06498a0d7d42318f2322c2c0872128ea06ba1bcd31d18de11f4a118c79078a4a342ac8c630b36522464641b1882e1a0a0d7c721284631e42c0931d18de26ac4d4869524c653e44678859109a4a3463185150b5a16ac39e8741035e06c40c184370452138426e878108ea0de298ed42318f215ec98e8c8d0e4251f46455449a8360894113873ea7bf1a5437593f527bd4c760a5942318f206b429f815f0af64c7443788d30eae322a98ec54308e6318c2ce912690fb21f498e876710de1944a24552785de0cf2a11cc8b0eee32243448775191a508ca81d4613141508e3ba8c8d0b0e508aa75c77518f152262be94778e564d62a37c7751919515623e85630ab12e365c6877719112e36289846b0d124be44678847109a126424b92ab2b6a041c1a5861d1719508e9518c6ea7b7160c9fb47db855e1f6a9e8c57929114e562b683fea60f4c1c931536baa562f5297ad561275d372610b8dc8a5871c54171855102c54a1ea1a862128dd49ae2b185c4a4bb0eec22883fea42715dc28988b911824cac42587872a1a5ea40b385aca137062c7b84ec1804a01cc0874eb387021ce21bbc38f06ed2c0e94181d31606233a750c24d26d539e60e696d09ccf023c0584e2bae8a36066c993b49afb0ed44424bc186662f0268bc693310d31de3a8984096bf0e5cbfd4add8d425f12531c2512ea9230e3a792c2915b15e4935411f80ca047a100c5910401225634d950290e31d3c97a46038e52180a408c69d30491ffe34995268ff700e4b4847f58c3a18843098d628fbf01d432747db8d26549c0e987fe8ef71a4c31095272a2a50d2330c6211ab918d695893e68bdf426c8e3449b88da2b7497c86530caa22bc435925c86031cccc0f42b98d2e61da143c11b22110406c05810083cf166c9e8410182020c040fc851b050e079c23587fb1755040618081f90a360a1c246853303ce11ac2368d05057204042a7832b03f504060f3846b050e11b40808d05091a0c0423481f90a66146c3b982b90ae60efc690874d0e4e0adc1858561028e126c68b85cf0e321a842f78d1d287618945a5939b0d8e22e4341927904660c4a2f7c74d0d7e1cccbe6449b83ce11ac1438d21060207e428d848d0a66040439385d70c561a1cada88bf1122570c68e86450d56572499092550bfa169ca1142b9865648820f3c287091a1c9c15b81e7060207e4299851b0572198432992f9119e232442392a118ed0ae63a588af3095079e15c85c902020a1c246830103f214cc28d8ec10ada079c6848d1c85730a1c2468727056e1d2c4568857060207e4299851b0936226c15c449b8e4e04043a582b7115a215c143830103f2226c24d85cb8ee6348224dc74b0f2a212428d8497069622b445c939b0c3a22bc3ed95731a2e0c9438c8ad9102217d411b86a1039a49d465643018eea040215cc727056e1d2c5d582ff0e8222e473c88ac83cf1d2c0f3857528a9079e2bf8ec4829b15d4a724101b016040423588708203126c36581b50e4e0adc3a58b5f03ce1864bdf8757119e2324423884d115e4a1c95082b92fb6126424b87410e7a19842e5834b072e0c0430e8635112a053434d85ef0e32257c080414d94c604060808313029a1dea0f3cb5f1186126c0da8727056e1d2c4388cc91afa1fec3fa86610b922f3c6af8d650e321a6c31b81e70be217bc57f81cd069649d43ef84969afb126c0da87270e96) (ReplayFast.packedGroup 6 0x630c9bf496b83f61a3c39086fd1972051c9da88c927324a84c45475f863e518c0da80870ebe15d439081fb0e360b3437e8c9b11a2233c9d08875109a2fe44b7896b27a62f943bb8bfd0d1e18ac1a695652b6a1cfc3698395027a10fca3654638e360ce45e9537f8eee315a296d56326720dd446e8503109a518a231c6c90e321bf437b97e72b6e0e14a95852d0a5e186c9bf822d002e5ac43278463017a10aaa7bc6bb0851537e13280cf04c1531631782212e8951ce74088b8a52b31cc0da8c189c6306d461849b38d3a38c24d7d34728e5209628d81f88ed30ed4a224651991e06d461a40e7836a2fc2043c651298a07e43bb94c529be11b494a87690e4207ec18f89b3135e323cc5086870d5a18ac4c48825191a237c46e88db0a3e4e8443a884d265655942ee950d0a820d4411081b9010e039cbba54df83f6531432881f90ed24a54a6f831f191e31ccc50862b1312209464688df11ba144c37993a1108e319cacf95ab189153c65a585cd16dd4a560fd92951d224dca94ac1fb0d1e1c8494a94f8a9d70c7c632529583f662140fd8e9125294b1618f8bd6a52b2134a6287210ed219440fc86f70ec21aa494a84db06721f2418f8bd4a52b0c7c5c64c818dfa1bdcaca47c98b2232023b4c72103f60ccc3b494f727691da61999543036a1da41998149298a07ec16688df11ba236c47093a11076224442392790f860c444349295061e195c3318241047e1bcca75862d0c5e4b141ab950b093a5f6c1ee83d703aa0414068816d0f921e2c02381a4a58b07ec31092c4a9d706d40fd82cd25fe176c2ee803b06a24b143019889042e1f1a962cb1718322a9c5f892c518611da639086b504760cc43b488db24f2052418854dfa98a194454054c583f61c84a6294df298a07ec18f871b29e253ac62b54f19d226282a75c31f0ca21c6c3bb8c50a9bf4ed4464925b06661d92a62c71b18430c7c62c81b517fd194618f865093131c84c5095612b69194639081fb0ca2549419c81b511ba236c4268783131230849da939b18ce1874310936baa56318a4c4c6512a4a236c3c181b503f61c6c9da8c588ca307ec32888db0f064ed44c4871b17fd262632888e10f0e236c3c188dd03f64ed40fd884d0e424e6c317862d0a361d0442382cd2b922624a3846518e424dcc3b087650ca21aa4199871b0dee2f845e9936b119e1d6a9b5cc63109a136c9cd861d26d5505e1999416a8fb0cbc188425b8cc6096aa32c3570d1e5ec497c54178ece1d9432e956ea7d36014ba553958af6449a678d5ab0b2e33c2288c46b0a22125a9bfc6fd0dee5d5c28146ed82924e643769458a6fb10fc1ef80cf0dad4d2619c98c2a63f06b41bc52678e960adc08d873129891efe08d87be99df16149f44ccf8e361bf46674cd98e361bf42d08ccf8ae6079a64dd3b503f53216369834b086a4e52629d2790f0654641884b398b363182142c6f730d507ee642871b050a1c646678cf317f607ec59c933f11b61e0c0da8c530df6336467786bb24c6326c999928315953366642871b050a1c646678cf317f607ecb228b38999f0c7c38d82850e3207ec59c8c5304762fec3b98cef190a1a24b9f42898d7a230a0fdc71b0e320a145fd8289050a1c6c38c8bfb0dee499c66c831f29ca1dd4629859919c614cc667832b02361454877934303f5499e38c82850e36499c144c28919e5499e37f871b0e320a1498f86f724ce23249a3814d2691499e38c82850e36321493392f8a693150c23996bd199d4c7e0a381552a8e314a933c6890ee633ba144c1b5063e314a142c285190a0a24a6f51098e42322e35a989a99031bf4a324c6d828e31861e2856098ab53c45f74289863e1c64aa58285190a1c6434482891192496cab8961085134be4642428585120a1446b49a7874a08bc3274285990a0a142ba851b24ce268ea7e88788fcf0efc2b042858fce0c7c28d85a105120a1464287190e361bf44d18bdb18da222c1e2853318c215842bf811b268644224d1c6bf0dee0404609888b180e15fc26d88cf13451f9e28d8c850fce15ec9be47e785120c7c64287190fce268e3ad868926fd1f9e28d857b11924d1c467884708da18a624c81672a19189e36095ce85131c64a3e4285a82e31546428719063e320418f941718aa321438c931f0d961ddc0fc851b050a0a22301c04d0096180a142c6b30e4604040fe8c8b1346269ca758337267e4e0c31486270ea6237c3a086570d2e1f9c142531f863e505c62a87192b0207f464593492fbe4c7c99f5581a82e0c7c62a87190513322c38c828906622f6a144c6b30e465604642428586060a24c5f8284ad231a243a956458676630aae4c0370076127aae0c1f90a36219aa6fd4df03f132066ac8c812b231c8435a83312b0353fc9875417a82e235aab9c8910bf951c62d685ab02720354b475297a86e498a733ce670ac131e62b2929698ab321438c8c5528e207e418f8c78aae30ccc19c8bda98f3321438c8c792a971ddc9a455498b1e4f4aa38c719282e51c45b58c8529bf16040d6931ca8e3505ca6f9470a9d71c8ca1e88baa9bf321428d94230e461c64a3e86b10b021d84a3a85ab11ba236c21a884d0f064e6c97c861d0d0a0c7c9a494838d7a1b9aa3ec31f191551c6642871918ab309c080831f18a9505e38c9417184e0404a37c31f18c5505e642851b2846)) (q (ReplayFast.packedGroup 6 0xc5457f97c911124e8442888bf2dd24e6a18ac233048e090c6498b77065e06b40a4831510f20de46788d24862b49e442583150de6125a9bfc5b1010e07ec9bf8d410d1e3364043937f193616c40fd834b1a821a0433b93b5119e21349558d070eee07e49cd87231a761144408838504da601a9bfc77708da570291bc7232ba136063478cd99b02176a64dc6fb0df25bba400c69d08ba0efc2b283fe8feb4dfc97f4613a8e64aaa2d8c1fb0c56021c30988010b62331c3108d630e3633f430e8b531935184e0fd85b10e36021c40086130fea137c9da88c9268e51941da861d2a563354453877719d51fd63108cc328ca33e2309c5b103f6200431080870e36184c6618d3b19f21ddc412945d30de347a309c7770dee1adc30e861306ea1fd440085b109be1c6c0438ceb24c6234c3c388cf109a21644fb89f303f618bc316861d059a54ac66a87250a2a15fc3a094711367046c27047f58b62137c0fd8357104a1c6438d86f70d6e187430995ff0ae648dca9585328ebf1a041ff45b18b6207ec40086210c56187404386f70ebe26cc9378d3f1aa64ed446788590d821fd4a9583752af6348a4d9c61d2e9d1d7e3bb89b3010e07ec315861d0e3633f4400875f193754ac69149b383f61884043862b193516c60fd86210c56021c4d985b119371ddc6b145b183f6188404389b31a9e06b40fd862b010e18844d98d630e3633e4400868f0c3a326c6a788250eb6234c3c385b1086a33629f8cc63020230ca66cc69d0d761b9a64dc1fb0c56021c31089b31ac61a7438d8cf9077e2004ad5845d0aca347c1ff851308d60d2c24b8847310926ce30e86f713661b043094c79986e040464849b383f618ac043871b0dfa26cc67e8c79035a55240fc4c798e3607ec3158087136633f440086fd077e1a3c64d81470ac231e42ba8d53104a52543ad4c9b93660dd40fd862b010e1c6c67e880114f229d41e6868f0c5e18b437e92f9119e234c42c87870f72326c0b881731aa6209408298190b61326e9e995ab0aea348c3929440936718744d9484f98d204046074801810e20040fd862b1ace1874310884f1ac9325e64981011871213e38d808719fe20940fc86b703f61bdca958d250e4a26cc664857f109d20060fd862b010e1ddc6b3475f8ebe0c7c04381fb0dee1c9428993b5119e2134ada8c910eee20042bf81f88ebf0404ab387250a26021c0fd92ab2b6a18744d98c3689bf021c231871b19460c7c625810117e5118e23188d70e36118c3ba8c9888c71d7c18f81fb0e361bf426f8c3b1936336464b93b502aa23249a38462a6d31dcc64f4c9b8aea15ec2bf8c971842325226fd3690aea15ec2bf831f19361bdc65294e509bd4da63af851b03f653649da4c9b993604044458be69937222c61e4c458ee6311a598c77317dd1d7e18f871b194231240808bf08cbb18ac296c6af05320d3226fc6fd0dee1674313449f89be18741ba830088c7150c23996bd19290f760d6947887af2cc419a8bf2810f1bf404385750ebe118c2c081f927a60f5c1ee833306720c7c5e843dd87ae14b40fd868f010e15d423186fd0ebe16040fc93d30e420f749da87531192496c987865d27e20c7c62243dd87ae14b4043857508c61bf43af858103f24f4c2c4872103f61c6c61093b51192496c987865d27e20c7c61e43d78a5a07ec347875f010e160439082cd06ae498ca1e88d1119e23249d0883b108e213492d92ff2a1618b43178039093e326c987865b07ba0f5c06884492722210c00487cb26d2075264dc6fd0ebe021c23181fb0a5a498c46893a1283216242ba871b06660ce418f94fd18c5127e28f8741026a127a586c33916192b3628f8105093d14b6231875f03f614b418f83c519362b34c308e3186760ccc5944acd810e0c7caa58463078a326c2c485750e361bf4647949d159a2dca64dd54b010e15d423186fd0ebe16040fc93d30e32326c19286a699371bf438d80870aea118ca8c8c210d920c7c2b081fb0df61be437b96f702b603c4283850d0a1e0dd464d8e30aa97021c3af858115012b3637e8463010e15d42b0814706665464296875f03f6506456688810de64a8496a5519863e021c2c48c67036a3032296c0870aea118c37e875f0b0207e49e985890e3632b46108cc10a5a0ce45f854fd98422f52a4ecd2118423582718ce3118c54b161ba8e658c4222c24d9c45113653086a9595b72bba3994a2b4b8d91a2233c448884d31120bb4a1a452d810e15d40fd86210e421bf437b852c96a7144ca2e4463810e161c23180870aea07ec37e86f716a630645ab8589267e341446f862711225cf469c4b53971a4b140fd868f08c6021c2ba86fd0dee162419c8c211682189c3a98b52971b118c0da95911621118e18f9295063e1d7c043857503f61a3ca4e92c50b02162419c81f918ba118c3a98b8ca93b07ec347875f010e15d439081b50b02162419981f918064e6423186b1182951761ab926328ba527264dc72119352b360fd86210ebe021c2ba86fd0dee50649ff88810a1e21545668502a8c75314184543daf7a4dfe6c992629973496c99f475f810e16043af4c9b8c4250f44584c2183f63a4499f496b86721d4a3afc71b18421d7c043871b12d606d42c38bf692d71d7c043871b063e161c627475f8ebe1c6c18f896b12df31440da8bf892d70c7c38d896b17a6) (q (ReplayFast.packedGroup 6 0x5a5463345b1962e040418f8b288b1704046334547810e1dd40fd862b0d0e041404382cd0dee07e441293b511a2233c46986c52742211c426878706aa57249cd87430e4e53143b8857528e25af44b941d5843e0a8c3f687cb0f1e00240ea4357809637221aac3550c5a176a12cc51b08da211c9da95df11924d1c314410582a2041438d81fb04b20d5c17e8ce7063e315c5fe93b511924a849a38a1089bf1dcc66e4357820a021c38d86f70ee661ac66e41518ee6021a082c35702a2041412c81fb0c561a3c18f80870e361bdcaeb969518990d5e0a8810504b207ec315868f010e1c6c37b83572bae4ed4464934725425a545088bf486af137c0a8825903f618ac1ab9473036d0d5e37b8087020a5a5438d86fb0df22b1466592ad06ad137e0a8810504b207ec315868f010e1c6c37b8237276a5cfc467884d036e5a545fa415184b20bf418f871b18a2054456482b917f10de60aa95130de6150a0a8c151020a1bec37c92ac82a31c6c17e8c99063e3144082825903f6021c37b93b511924d1c1ab8cd7076a05540a68544820b096417e81fb0d1e1d1418f85c70e360d440828cd718a22cdc11d86af02a232649da83b5265905461dd86af0c561a3c9da865d11a22b249d088750d4a3214ab241058e3607ec18f82590c561a3c04381052bae5af462641058e3607ec12c83510c561a3c0438105276a234446788c92742224443a884d268e55940db83790da610ec5968463193a20bc0a84105820a1c6c0fd825905fa0d44315868f0d4a15b49da88d111924e8443a93472aca0d2c1bc86d3086a4d92082c25903f64ed438d81fb04b20d443158087059a1bdc46888cf1192213495081b709be0414a5144df8d5e18ac9d09745069a087cab2803b0d1e1d142e3823b0cba221456388fb076e0ee43e388c686f3196c357937716690d5e17e8ccf010d0d461428086862b22a49bd93b485fb1dd40434259810e1dd412c80870dee528a12cc71b010e09642cd8cde84b31c6c2ba8ce9010e09642ce8cd284b31c6c29f831f18b207ec2e3957d0a2a499c5ff41058b3a2cca043c1fb0e36021c0828cff276a23249508c01063e4f9c62d41b78e4a4bda0a8c72302a105be0c5817282a31acc2fe410582a2021c08285131a4a147c28e850f04b216840fd83151ace1a1c53d8a7f0b621bf437b85912b6e140c6b283750e461aac2fe888d111e224443f88a5117e5ef42ee86d50da650d4110815381ae1ed2082c2590b42021c0a881531a8211b49ea8a7b14fe0c546b385b103f60b340a593fd199205bc08288bf255656d469287230b9a3592082c6870b8e4e842ed85dd06aa04120b7c46d0cb61aac2a38d6510d6173442692ab1a49041643a814b08da1b54369821f01ae110c42188410f961e3c3cc81b70352041444284990772214cb3587bb02dd0afe236886682a7054c12cc3150ef106e60d692ab294a0de20a9c153010e05442d886fd2b564f4c692857508d64aac45b883329c230e20a9c53f03f60c5404381511ace1a1c2d8871919924bfc1ab88791102222441593a103f2215441e8851114a22fc2c792ab1a4a2b3464d95dd0c8a359491d87230d564a1c99085fd0b164df4369821b071a20c4439415183f64ed40dc872702a2137c2d888cf109a4aac18a81530ef106de10f8259036e07520dcc151119e21340dc81010b621cf441292ab010e51bc3e4831f109d06e62d88151119e213439e882509be4aac0a9c087181e1734619415189be07ec34785b111a24e842ed83512e8a00e4467884d255623249a388910e8a0c5404382cd0e460bf4a1a873d03f2123c30c81b90c26196c35486ab14f2348cad583bb0b22113c69f84290a8e0dd40a9815502a2180400982e9057d184e3a281fb119e21342d888d127421a3c39185db0e7a123c30c851f0a1e0bf40fc943506aa4aac43a8891062a021c37e86f70bfe17f417483750c261b4c69185910a05184e39185b111a222442ff88cf109a07ec9d09435298a5d1404382cd0ff6035c1a68c3689bf07ec34785b111a24e842ed83552e8a233c426887511221fd43a28315010e0b3466384df19861c8c3559321286a1cf49d186d50da60ba410b851f01ae1fea18ac5b103f62a043fa81fb15020c5404384df19860bf40fc86130eb10bf639182fc8c272154043831509be330c391879303f62a0434787450b62184c65793b511a2233c9d0884d0bb650d439e850f091e320430c83750c020ba45f9479395021d1418a85b1010e07ec16686fd0dee4ed446888cf11924e84448884d268e4bfcba292ab09be32d46578cc308da1c8ca1a951b05fa1cf4a6281b903f2143c2c8850306ea17f4300865b0d660ba40ff85470fa605540a887929503021c0fd85b1062a332443c8a8099371c6438d95ff06e6320243cd2ff274222fc28d939b0dd64ffa18ac4510629212e0e08254900305241894315810e212c9bf83150696200441281f919361a0434e85b10df61be420192bf035a21e439e88c10f0e39f42d648798e461c946b295e71a49212e9bf83150696200441281f903f60d5401d8c9b0d021a742d8871b059a1bec37c868f0eb6234446793a1108e21349cd87430dd61c9ca628499026a1144201808d257e09b405680c32942518c4069361008e06b47f243158b6207ec6c08777104a07e49bf8c9b0b62021c0fd87190e36) (ReplayFast.packedGroup 6 0x5b40b48da6a7fb173c2e893fd15e95276af0836ca92b4e9c48654919ade384c12e8e0ea8fb17542e9806b3029371e6e38d91030237aaa3cc22d041937be6f78df104ba35b2979d2f31b5151ce1d887faa8df01dc03a87faa8cb39a4725825d1b05518e72d8e4104ba35d271fc221044a38faa2ec34b098d36c67218e6f05a636c21f7c3ef06d951062e885d309e20e1a9ffc4b526cd4ff63108af8a7d315a41b6539fac82383a9bfc5cf0ba22f0c30f8bc8a6fb0c940f5537baca63b429b6c4d51ba54d9e1d496e6a65b18ac2e785d12ecd4ca6b2a8ed0a64338ecb3e8e12a5ff074c57e52f79c96176475252eb9c8e3ac42ec8e9ca56b03c4b3f5293aec233f2943c3af0ff549f65e18621179149ae5e7810719fd499e0fc8cea82c30eb40b0523b8cce5c1a4eec1f913b948661d596dca22b1874b6c4e7d904a1d026a5c6950c4a56fc9314cf58e2e5a9a678c15f02b611f40139742999f113c2154cb780aa013c2e1842a9963119c2154c9b8e6a120c2864873878a21ca629c6c5077610ca5e2c6bb00aa013c1dd936695031afc39997e6933b060c0be90b08deb0e8c1d6842885b31d5cc0482d882ef0104b5a416f82de2a040bb86f51ace162469046f59ace1bd42c08d508deb4a8c37a440ba8aa19e4340866d0a4e158c241840a8deb557c94483212b56331457d974901460c7c67d964d133a2f2a0bbca8102de314c0bb8bc50de9143602880550a192f16ad5857517de0ce41e29455063e326caee8bc49937327c9cf8b98978b1a549318753119e33d47468bc4959b0abc17f95a28deb314c2ba8581159a14c437a4acda512120c65b869512d662bc6a5496b92d62fba0bbc16f1502314c0bb85890b0234320bbc16f1502314c2c48a8102de05dc0ab92a319a22b3464d81151752041c843818b20a1326e18f8a80959b05bc5408c53254605dc0ab856519561a545f7934306720c7c6688147022a2ea497c810711a61ee40b88185203905de629831f0aea57bc5668589195633445d49263020e0c844698ad70f72028c0bb817f02e9314e3bc8bef2546314a642cabb19030c7c5e64c598e0e5d62629ccfd06420c7c57e8bcd17eb60b4941440b88161314261871717e931362278400959b158cb594a8182de32445408c8f02de324456685650ac6162463295dd2512318c0a3802d18ae311c34a92f911a61ee46268b8f020e05c40c58752989b311c34a8c5725f2234c3dc88d1274250643a98c8303165e740b980a31565102e293874f2c0249ac205850497eb149cad795ab09065a9c03d839f259632042624acd82de3244946858918c92b1635295969503160463d416f95025af40b741f58b4646720b7c16f0aea528c1e287050ac24d0c5f7857f035a2b1418f81f517512b160ce831f17520bfc85e416f8eea15d45208a431a1a4c9c0a38bef2686046c37a85311aa232dc190926315d25d2446980a30f7205bc7884a8195022ab6b5e8c64950315fc3ba8c7a8a930edc2a44413815e02cc34f96a28817104c205868294230154b6949a787760fbc1a0842c92e70eec1af8b5c91f7041c84c47bf856e1efa175d7c12569077e0ef82ea8faf1cac3eb48c78e9211b4975489b866649f2444cc5311b521fe195936c90f305ec80248738d8a10ca429c3bb2fe90e861d08386909f60d4381986a907b1d3cbfe85609063021c3a784830b321cd499498708de3171cc4146e98dde1ba4378929287bf08eca3e43d987be19541ec47fb8ba2173c32547d3a4c6364ca8547c7865a57a23ddc7dd11a24be22a3c2430a8d1e4e11781ea8ad71adc2e8869b0ad622523acc2c704a20c723a1cf6b02d2463238dd12f1eba05a48be47198f72234a354c11b21c118a60e98e428c334d1ca3d46138146074c7aa45db88e655fa2a3c6c7051d127e19a911488c7022c0184351a9221512189c74f2f8d05460a892f885fb021c020803f05c90bae0f181fba5c2186c4d3861482a34dec189414d8b4e4862082c61d29dd021e0a88105029a144c0438775057e07e20dcc3752af505461a881b90bf207ec082814d0a260bf4a2e81510e8a021c35f846b0e4a171c38d87190dee118c4678859109a22bc26d95b505d615d4a7293e917dd118e0fd93b505f90bae39287410e7a0bac24f42fd820a05342898725010e07ec17e8833116e56d43b98d3c85fb053408280870eea07e4235889b183106e6082814d03f60b3417e81f9037234e42bf84628373053417e810503f207ec31081b889bb3f940cc90c688c711ac39285130e8a1a3c9da861911a2233c46993a1108e2164426878706aa572440a84dd25565dc431782eb28e105460438463196105360a696bd010d05360a88105063e05342a38c0a829b176c0a6810503f60c9432e8aad02022a6a2edc105063e162a2a3c10118c909660808bee829b021c3ba8547020a021c0a6825902021dcc6054259829a151c043877329d505362a380870dee05342cc94e5010e09643b98b1484b3021c0828101063e1dcc593414d8bb6151c082831f029a09645888101164109660fd810503f24ed4467857b04b105360fd810503f24ed446780870dee184c0a682588c27021c08286130ee6305a309c1010ee631c22edc5470bb5162e2c58c0c8bb7021c082831f0ee616c661a8101191d151e08280870dee151c2d8831f0bb65a5460645db8202)))) (q (q (ReplayFast.packedGroup 6 0x393617096329c8b173c2ea82570f265242721c5cf0ba60eac9f496c6976f1a1c5db4e3d8d264eea711c38f2e01387e3108d809c373b0c26b8de09bf31c3c2e785d30df60dc41b683a909890fbe2e785d3074e0fba6f2cde51bf2134c26a8dd89bf33aac26c8dde9bab375405a86290ce219e46f7842e9beb173c2e9808b07f252dcb60446380a203c42314dd58c5237546f7d4e11c65375e33886790859375605a86290ce219e42e8842d258e13f46e581991c3536ce38785cf0ba61bec1d5949d2d8d36c62db856e9b5712ec7194da58ce210ba6cfd6e700f604426cdc20f1cad36363b985fe9af30e8ca204d598e061c3c02880550a111e9602794e68c53387c3d28db31ab218a26bbc3f30ae535ae0a183ad0a7535663d28db302f206046fc898b1b3d35262e785d12c8d321e1ff8b91ad6e10b25c5c4b10ad92a46372864494cb0fccb86498b809e55824b0c5d10ba60e823d7c3ad2ce103a6074803f00a24c6c3388679011210ba3d2ce1f0f4a3a9c0c58e868f4b29944b09659131635e470f8ea52df639840698e730f5e04d42a78a911d465a846eb80e30f4a0424246856c9523299475280fd0e1e1bec28784c70ad9299675285b71d0e387c0c58ea6931705b470f49619ce6089473047af9ce6173c2ea82cd05a6391413781ee8f4b038c0248e9f1ce604d401b85d10ba61e943d587af26c20e24754838d1d3a0e1c266811d05e2544c72a44638baa174c01e84629277173c2ea8793064a58ca330c025024118a6a6b8dd68c4709bcb174601818e034c6cd41d58b9e4b8402986710cf61c442e885d50e5a083c03783390c0218a418e8e6f0526390caa58e5d2c5e4ad401c8d771baa0974067812f151e2a4431181d48c53173c2e88c6317161ac498788db0f064ed45c846018b9e4b8402986008c3f559c0bc817b1b191806338867b052636c4ab08df529ae37540bc8e1a8bff17fc31486010c3e0cac19a893f1655187e2e786290bfe1804330893b0ce219ec33485d106560cd45958b9318c655a44b082752a2e5adc711974f0c3e32424b0c629127618042ff832b17260bfc6ac46618656321a300c93b0bfe18a4338867b0e22173c2ea8321063a07bc19a860112c229945b58bc31c4619846a48293035a558475746018baa24ec2e781ef0bfe18a430e893f0c02546458449618c5217fc19a867b0e220c74190893b0ce2173c2e8898b05de35ac7298961161249f46f392b5052535ae17f85fe9317175449d85cf03de17447208e8524fa074c9fe493f8ce219eca89828e927717442ea8d6b042617fc31485cf1bde262c1768e4f1c7a2dc449d8b6b127e2ddc11287110df60b846d58da51c2204d4311861f283938f62ff83350c51262e6b585cf0ba218a418f85ff0baa084c72894fd16d62dc471e8621131538f62ea8def0b9e0c943c94def8c520c7c2e885d51ad6084c2ff8def1ca20cac9964def8c5217fc37d871105ca17442ea8d6b04260bbc17694d71b9d35ae338867b0e22174437d93dd051e0a4c95b951305ca0c94ab0962f1c7a17fc31493fd292237bca3181691ad61cec6bf4d6b82d235d46c182ef2cf635aa71ece0d1b1205a471d4e239d0a589c1778e229ab32ad42e78c870baa07bc6ac8b9293173a141768e588c03390472682ed2a2638f22ffce8b0ba230cc4c5898f0b9e30b42ea8c390bfe18843918e851cda3a6c0f9821304ee4ed471d88d1119e04e40698891109a5124300838f0e7917fe61c85d11866173c616861f1d361c8c2ff4e9b9d1639b431486710cf60a3c72c827d163117fe2e88c330d56173c616861f03e617fc740888c9d173a2c61c4e978b9e17443bb86449d17173c61686710c5219eca89828f1632174461986b30c3a4ed446888cf1122213474587770dca3094391873d0bfe09f473185a91c253a2e2e885cf0c8918a62e78629185a30e42e88c330c421c8c74b86450eee1b9461293b51c363a2c46785a92b653a5e2e886291866173c61686211d35394e17e895c8c5319ec3388e970526552474b86292ad239bc72e954b1c86476401c8e1b0272034c729831f064a558a729c5cf0ba22f245e1895f1ca5558e33d86711d2e4f7438886fb064e58bc17294d72ac6052455a949102f205a46b555698ce219ec2e8985caacf372c0c68d94aac737d4ab0c03f0baa174c04880eb0061552e338867b051e544c74d5549859a3a5c338867b0ba217541478e1b041e4adc03c8db1259658046fa81791ba919863bb86609d2f18a4aa4832516120c845958b770b9e2dac34792f91d2e2322aa4d54b0c52173caa48b092a32390aaa4c62915162ddc2e78b6b0d1e5522aa5c62915162ddc2e78b6b0d1e17540f79549863e2cac15b82371a0154665b581d31515544e2e885d526ff08b41074e53a6fe188ca0d4d5983a63902314c5d10baa09dc1098e532a26174463185d10b9e35642ea831f06422f2457c81ef0c51394e0fe8e52aa2717442ea82770426394c11d82b70b9e17440fe8d591aca542e3478d00a9fb0ca4996cc6303fa2caa64bcc9719fd388eb008de694df29bc7114661a65a173c2e886611ac553aea75839d07363ad2a75d5691d9553862e785d32c5529be70885fb1c7526462e885d30b2e0e1a4a0c99114de07f44a0539fa73e38eaa6cc7a101714bfe6ae92ff179952965f98ca30202312a979d2f31b4f) (q (ReplayFast.packedGroup 6 0x6348654e7b9fd206447d74e738e261322737c6f70e0a1322730c017002a057418e4e5980da00fc021807108fa158cc36854f0a76551c37f84c69cab446caa890be9c9b15fcae34e43a0a25fe48924a85a35a5f2c828449b89362a146c64e11827241ea706c7352b0937ae891849520552a163b9849b150a37ac4d68101130937ae24d8a8511ae126c5428deb119e4bec6fac987020226c26f5ca850a3621346f98df50c3a18ac7068741109a37cc36396bd1c22260c6f589709c230104021810105fe2694bea89449c1b187439387251bf3260ca9589709beb4e6c0db871f0e4e5a544b84df38e4618949cd4a858ee627b44f392fb119e23249508995109a00f4020896d29a223e4121832504ea2524351973513c5126e24d8a849bd7570c399960a9b8b1a3c34b890489373724036831f0d8e093401f804300e2371418e82ad0eea14f4149859b0ada126c4f68db3241d126e01e849b12da4dbc4a4449b807e010c03680710eea14f490787450aea00f43ab88c9268e10642008dd309364aa439389669ba725dc17f894c9b931b1c126806d00d601bc03895c32781371600b80150b3605726d9c98705fe256a6cfc0170b365552542c98d13ea0c7c4ae82ff055e5fdc1908a7d121a1a5c5424d8d931a27d408089b49af7074c6bac0a31e9535c650385831449351e4de8583137d2d7e4ae894f0af2253250dc04100861a8432685f290434a5c955481fa6c2207a3e7c82528451c6638c81708f3700fc021852709850a5e2c385851435075e19982b129950296029804f0d0219d414b400f819e09740eb87cf0f9620843cd8b5f001e02921cfc39f2e4528d613f82a28fcf1b441cd941a8f634bc4a8b820a8f5b557404396ac8f4b129425b87148c53166c298460185fe50c2225c5730fce15b21f7c37108960fbc30083712df638ca300c3ef06e21804220861f1bd5180624f837107de0094b368e32893f0dc4225ce2701ae384a220c03d0baa174c3d243ef87de033c1b88e1287df35bc1b8c0d301aa18046b88e63011259b4734411d823a06b43d6411d8f5a18a41b893ff2b6204741f7961e823b04743d8811d088219a431483712b624ffc6fc8679080a1eb451a8133006e0f3424f8eb908c60e6c734937b1bc2089c2258049271d1ec631483712b623b4208ec5cf0ba2191431483710752173c2e886cb0c96019c03a822d023911063d680d501a6398a08ec62906e256c49ff8df9079a047442184411d710476334862906e256c49ff8df90cf21014338867b023a10b404494af01810476334862906e256c49ff8df90cf210141d480430ce21744963962d288213342178089263603846f087ad146a04cc314837126ce123408e81851d0504763d487b102120bfc08e4d279b4205ec7024a358c520dc49ff95b11b79127e31483712b624ffc72787ac86e31eb43148db30b9e174c1b883ab06da0fe4b6384bb1b3e18a46d994e106e20eac6e287ad0b9e174c1b683f92cd25b1c25d96770ace1234721861d0ce219ec38885d10df635ec6ba83990ff6085411782e5146a0a3c6c08c2316c235345de82ff093d28d62e785d1146a349c51c8d470f22176c6c686449af716a46bd965a9b8b544c1b84d9f9b7605b46bf4d7b82da35ea6c4c1691af52e463388679172135d66bd816d1b6d0dc63148db329c253ac3d685cf0ba6384470d8d9f1aea3b2c75f8d892cba0354b3383f91b8a0dc41b68037091a0e7c758804d0f22372423181671c1935d63148db31c36367c3d68e1129c253ac2e785d31c9a123425d8df51cf639dc6ba8daf0b5203541fc803706da0e7c73a804d0f22135c6e9816708c637ca6face4d1b3e36cc31484bb1b661eb4314873b1b7635fc0b38df51c0139363148db31b3e173c2e9837107f239546bf4e1b9c36392e11382291cb5386e10a85d10baa3a1410d820f1cb1367e6d98e1b0f5a18a40b681691b8a367c7064e1b9b661eb43148e1b02da05a46d78df31b3f12ec0758d9e9c371eb43148db31c361cec6dd84bb2dce01ecac981691c01386e0b687ac9b6736cc7618e7f1c361cec7684e1b8f5a1c3c37d86291c360e9cb7384c502d238144c58da1010639fc06685cf0ba60db41e695131c9a39a472b8e3f1c9609fc12e95752cd536ce6d98d829c3718a42e785d30cd236cc33c840506da0eac70d4e558e7635d26d9c7ad0c520fbc6d980d51d7139460bc8de09c9f38140b38dbc9b6736cc70dd6491da136ce2e785d30c520eac1b683cd2d8e12343d683ef2c6e1744761813b1b664b1c2668eb910c30e6422188610a4936ce7568ec3071e01343d6813b0b9e174c31483ab2d8e12346d983ef2c6e393472580390ff608543c884cd2bf6386a6edc1791bb535c606980cd1ae1377e09d812d1bbd391670d8eac9c2304ec707c1391cf537be672862119c5379e0fc8b9c9bab38340bc8de69b933b2cb428eb09b573804706873b1be536a6b2886250c423452548c5cf0ba22a423d6c6291bde18a46ea8d951b56393c1d587fb1c2e384c1128e2701ae36a409a80370ba6173cb63848d07560db402780430cf219a42ea822d045e38447078eaf0096372471695b1080a022401880e102121eac3d693612d1a4b7417894411b9537260258e1301ae36a401b850f073236cc7228dc89b57174c2e78e4f1b565b1a727ce331c76385cad8873b1c59) (ReplayFast.packedGroup 6 0x54b2483c06d007e010c03884c31d3614eca958a268143205451b877b050a1c8493188cf0ffa188430e80a12a56241c4c1862f83a618b617f82af05a902860369263119e213400b80710a76048c05088f1178e23f2050c62f0c5a00f402081d301421cec0518f528143074c93188cf109a00fc01e803300822c0c7a590590e82434c15782b5014204ac28a8877809250523edca370ef618ac01e804114e2256c9d3890b1b6635ea3bdc77b050a1d749d387788ef7134451b82850ef623fc4bb81b513320c7c4a687ff2a2a5c923bdc06d007e010c038847d0ef61f6c04384c7111614ea3edce9b0ef611f440a8a3710ee242c4ad89871b661f6a43bc2850e42498c75788cf0dee12bc42685ab036e1cfc4b882ff12951dee51b82850e42134440a8877147626bc3bd933894770a140438eaf1443261c0da831f13611dee4d78a2124c6242c6d9877b12b528864688b8d274223c43ff8942935f29a448389551203074c715487791ba3a4442681b710ee23fc4fc847b248521de748847d2486242a40ac4d1050a1c8401f8043144211f45239263119e213440a873d0a1e131c043894f2e4a25e240ac4d1144228dc23e806d007e00f4020804300e218ac43b8a410a764e9c26389791202021c051894f03a60bfc7a544d180da01c451b84d1102a14ec28782850e4221dc39e88b90f06498c52348778c3a1884a958a3a902b0a1401f8043148e498c2ed88c91402496c23d84c70dee16ac51d9339171a25e22d5c06d002e3cc2268ce9d1ca60ed41428721007e010c730926109a218742d588150e7a1cfc2878877098e021c6d94877850a11ec7a04815850a15e43908a37007e010c45f88b9116e23049d0932b135e1e1c3ff854508d24764263850f28fd16aea039433036d13469308e9d050a28dc2bc8e530e42171c3a3803324fa13444d7886b10de21dc45b8859115e23849b98a6920f614549ae957b036e1d042d5881505e60e343178963056251c293ec2850e4228dc234847320f649f4921937314d1490e46f88dd27422134921527d946e188453452619d3a0a1451b85791ca61c843b288df11ba236c9d0884d26561344a03846924861874310907b14d1490e01f80430ffe1cf428784c723b3021c4ad507b850a54ac7a0c997036a25c2730ce61049a394c1428579076a28dc390806d007e010c03888dd11b6213499584d10a8a11a40a3831d0dfe131c287853b0e7a1874310952b14d1398674e8e53050a15e451b872100da00fc021807126e629a473086ff0e260b04263850f0a7654ac30e873d117e4e843ff895a9cc3093429f8e609d3b0a1451b85791d3a394c53893a712153a7634886ad0c5610ec98298a09ca728dc14285792486051c989853f1ca62f04142952512c5394e5af824d063a1bfc2b78e9c946f0a143ae8e531e8228da729c2850eba394c7a0cea50ef13abe390803f0086498c46788c9109a4d1c39e81b70a1e131c234847d08f613444fc4e539d5e2d7c03780711386394c3258a5d050a1c84036801724c6233c426873d036e143c503847b0e6e3cc61c2944c9d9715e4c504eaf8c3a394e02180412da228dc5af89c314ba498c464925b050a1604142952512f92d7e142875d007a010c408877894ab189452a4a318c3a18ac3108a0f2a5649ba512ca290c56289224dc5750a622d7a142c49b050a28c47298eaf13a93afe01f803d00863aaa757c03f007a010c3bc8eab8ad2130c754c5c308013a76036803f008601c474e4e539d52126c1428a3114ee29f47559263119e213472987271319394e4ae8087007e010c39e850f098e1c4c7294ea989360a145188a7714fa3aac93188cf109a3aa2755c06d00d60104021806f00e2187431596d127193aa624d82852e4a2632518c49b050a00f40218a311022275274ec4c32b0e1322518c49b050a29f424d82851d4a298474e8a311d522574a4a8693063e26d497c823711924d1c95092609d53126c1428ea514c252544c68ea7855e0bfc5814ea58082010c38b8ea38d3617da74ec49b050a29f423e9495007e010c74e85630992021c4ae81d31d3f00f402080a31ea93a7624d8285149e525401e804124c6234c3dc81ad01465004798814903a626d418f895c9d3701b401f804300e2130c946853a9d17171c4574e8580da00fc02180710dee3a1272cc77314e1372637b84c69b3f1874b68499f8d0a1a3c344979b14b10a1600a8017050a056c0ae986d133e1684036803f008601c429d8dc91cb2130a142c99f0b4201b401f804300e25af429d8d9f08fa0a142634d9f807e010c03685a100e214ec261848d007a15bc1e681ad1b3e27e428a8e87a09e3d040b591229b3f005c0368123007a00fc0d693e3275a052c2bd911b2246449c0cc93c90846447c26b882e933f01b401f804300e21dd44cf8d9f2a8e1bfc38984c72d7a14ea6cfc99f1b921dd4036803f002e0054021807102ba61b42a7853b0985267e6cf877500da00f400b8015008201bc038899f02b60524743894f064e0ac412193a704ea290434286a32d7a516451b864f024618ac85a818322513a1e3ba899f064a24046cf8775057225e26cfcd9f0eea291a6cfc06d007e00f400b80710b4206b4b5e853b0246285428a857f209e3d048cf90c7238605ac0cc91231b3e3f92742c7050e6a14ec2634379a6ee198c1bc418d832a))) (q (ReplayFast.packedGroup 6 0x259c3ff862b102226120eac2850e8e075c39082f30b8e06d405093b511a2233c9d0848f05ce4e8c457846908d611b40ea831f135a265c4cc803d008620442cb89931842506420b41d583ae0a1439082f30b8e1d1c9da88cf091e0b9c457846d08d623449d093a3052e124c0da825704ee0064037894512b2252c6e9824d0d7a0a3c10781d51186251caf287f485cf0bcc0eb8285276a233c42388d127421d1c39082970b8e124c01e80430de60ab417382fd31862564408959f128d123e17981d7050a4ed4467884d0e8e1c8414b85c709261cfca1a87412ee2187424788af055a0bf44aa952b1295123e01f80430922123c83b4493a5060bfc157983085e70a1439080a10e8e010c24988cf109a16ac17989e312fa254c17f88b10e810bce2d5849311924a8414b828505e606d4acd894285e716ac24988c924b6233c426880305e60a140508041008620b42fa85f30dee1bf437f86670cde1a6c350883311761f6c4a148bb8926234c3dc88cf109a0a5c142872111761d0417f896312ce0c740a395329177124c46782f3050a1c843a380430a2637e4458c7fd05fe0abcad182d7092a39c2419c72112da27944a489e70c2a0bfc15798a103e61d042ba82fb0a1e046426a850713b120b62d58493119e213414287210142187439e882d0a2625b4b928948905b124c467884d050a1c8430e873d0a1e1cfc464925b05e601b400c882d05fe258c4c18971049a18dc39b8985314242042ba9699262920b624982850b56232492d82f31286255431b87db913a25622d5c493119e2134468887503ae0a5c34b82850e420284020804300de01c41668087063e1f6c3cf85f50d361874326873f0e7a143c17e87070e2620b44ca85130b56265a416c13d006606d44b688e7130a147435686d5102b0a84a3647db93c625f408089a48927075c941829685e7075c14b869728c2075c14b869725f20a14035806f00da01c42fc882d0e4202843a388cf05e618942498a5913c625f435e8101051e09344d244938b920104021861d0c4a17cc2fa869b010e26144f38acd12b10bce467884d11a22244142933926e615d40368721002e1cfc39e88b11176143c1ba84d305da25c40908504852f0284142829711f20c844ca81b512d90a5e0eb8297063e0c844768757119e1ff455d88f0852f075c01e8041052e23d412193a7135a09d497d86a50d4623444c997dd13490a5e14281d70e421d1c01e8041036a23c412193a7130a0c9413a92fb12861a8c46888cf056225f49d093a283af0a5c0eb803d0082273448582430d4a09d214bc2f312b6075c4e680a113da00f4021829713621d44126881100de01c44c38a712e6229746ee8a1a852f0c2c6fa41d7814227b41428721079a1d1c01f803d0086261c6fa831f12b636cc14b81d71eda3bdc6b98493092a567214bc0a100da01c429e857330e9075e05089ed1bea0c7c6d9895b007e010c14b81d7007e010c90783d50b86484214bc0a113da37d418f8db312b60a5c1ea803f020e170483c4297807e010c0ebc10720ed028614b808703ae095c193824d052e1bfc050831d2546005c00a815c8b070a4c978828c852f0a5c17980a10d2228b43ca8a15050a160c3ed8db3191a1ddc53842f394420a1214bc7db01420bcc14b87570fb6028434882850e4200fc02188cf109a1cf439f850f098e1c4c17e8dd2852f0a143ca87210eba00fc0219263119e213439e850f098e11a414b948e8fb702843ca86910082010c30e96d10fb620543bb8a24902b0a142ed8a070c561ddc50747db8086010430e96d101421ddc3494795807e010c23d8527098d1dee4a9862b12b11a4e52e862b14e1075e0eb87770141075e17980a1050a0104021806f00e2075cb6887170bee193435189090d5a1a4447f8769040223f2348c03f008611f42b184c883af028434881d7254623fa0ebc285007a0104121832104ea0c943368721002e00540ad8693145a28a44cc894d0d5a075a349c47d0ac6157a348c06f00e2193c14286930d2224141908bc113491a4e142890906422f044d6469185e60ed4142875d0d5a51143488a151d220a5cc504691814200fc021828505e61a44287862b08f6131c0438693314232349898db28d2700fc021828501420bcc348850f08f6131c37b806d002e15d4090934c8d2318ac35686910e4200f44c495b52b4e160c45f88b910ea1e0c369926307aa28542938f8e85e702841428041008601bc03882f31d7e270cb6887171d4a273430e864d138e1ab42688563137e176c10089bc89a31c8401f804309861e6c264850f137a11f439e92f5137d0bce050803f007a010c75585c7050a1c840d7850f0a4e0bcc45b88c92b6a271c9d388f7139a1a4c97c42f3937a0a143a3925b10664a8c4df8d4708e64d743b2879505e6259a0d7c03f0086130c2b189bf139a176c34792f9137a234423d8891098e08042c886f7138a4b1428140a196be028451b828512ce06d44c9831f128e273434782af05fe2c0c97c88f7119e4e9c4269735138d028651b877b0c421874268890701421f6c142831f130606d40d747db810e2d7c036803f008601c4a95853b098e11f42b740a18ef6187451b8621102a01b401e8041008601c43ed92631192496c4d793a7014223b44aa952b0a76252c05185151efe17647a949af8c560a143ae8a310afa) (q (ReplayFast.packedGroup 6 0x22ac4d842658e4206bc019958d05620c944ad425f8aa6058a0d7c033014224da030c04100865f5a019c03300c202840d7891524f624420d7c25f006706bc190831f05b20994350803285b3018434486ad014223ac478872d066e4e62019c03301420d4c48c8911121e24a4157810703a60b621a9c0612506232492d933f12865cbc4be426580660284132891906a623e2132c06101424bec46788c90ffa496c132835312222aec487435380c24bec464925b11a21f74356804100864cfc11a829912860d349ec861d0be625f2132c0a1092623aa0d7c1af06760992173d2830fc2553a132c06104ca259cc28926284cb630c03041af80c21ab405081af2e3a24420d7c1af063e02844878061122e00cc48c9263119e213400c8041008601bca1e89290416244417f90412e4a5dc4496861d12361cdc30a86670be506be03080a104be245c48a92631192496c0d7425f80c2097cb22896284bf018434493ba83ab041cbd441af8f8e2442019c03300c21b2c9a04033807e00f402181d509863aa401f804303aa130c2878033035e1a443ca825f00c21ab402084d113121874b6889c283ab06bc3488795006601843568569137e26f46a3872b26b506be019871703aa15a425781af13850756951871700c200fc02184c30f36143c0ea92fa84bf00f40218c4d1a8d075603088cf1192213492d87212b6a35c4c504033a4c6232492d88d110ea018434486ad0082010c01996d10e2e5e6c30e87950d221a8c36a82650532075447e40338066232492d825f0f2a1a44132933f12e20756030933f0d5a0752132c0610d5a028448d87691241097e464925b11a221d49d080610d121ab43a380a1010e243c4a9862b2aca584436a86d3079e09ec37840338b42097c38b82e72546233c42688d110ea123403086890d5a1b2c0508033124223a41328a250e42133436a86d30e7a1cfc14d829d087204f43c842e784be1c5c17388c924b6233c426806101424cfcb9a892885cf0184356876904be1c5c37e86f711a222444b8852704021644281837512fa39944c1425f9192496c03086ad01421e5412f42659192496c03086ad0142099212fc69104be099649089f9267e075212fc8c924b6018435680a10ed2246c99f897080c301841aa92631192496c050892f267e2612081c6950b8e074c0819271250623443ee83d31109040e41588cf250501861aa869505ce02840308ea512321c8435a9399066e25b2030c2e700c2123c1aa80a104ca243c475891912524a0c0e988d1274249c43ff83530c3a040c49093db123654ac68b892c82070284475890f250623443ee883b11ca1a5401f803d0066010405192751d3e3bc412f86630ac6040c11383db124610f4a0d4265891e099448293b51192496c249d33f11e1099603082652506232492d933f12f909961aa80a3276a232492d933f11a21f741aa82350d2a09940e9894287a70f4c132406181420c7c2d5848f06aa0f34030831f0d2a1ad42498905134a08d424d449386aa0f34030831f09264dd49da88c924b64cfc4b1406180c2005c00a801b1d4a53ca247c257091e010ca568492891f1d5435a848f06aa1a5439093988eab123c1aa80a1121e1a7c34a803d008222ac48a8275056208cc680448f8666028401e8041091e22ac48a448f866e1d544b144178e5615f4a35435585ce028401e8041082e0d54247983b122e251c47b87db06621f4a3edc9b91d4a270c34780a1122e00f4020972b0fa722ac4c94755807a0104455448f85ce01044f389c7250a296434787552a6e123a3aac0a1125e0cdc4c2448f8142619c4974355882e01040218355091e1e7c249c0a1063e0c941798dc511d64ef411d93b686ab105c1aa8984882f0b9c0508417092624bc9ba831f1359126e19887548927124c050831f093616ae48a97951221126e752803d008620444e18e3d1325124e0508919063e4dd44ca44178d2e0b9c05084930e5a105c497833730cd105e05080410086105c94182af05fe233c46487fd109a496c16a9725267e074c30e89192da224a2249c9852506232492d80a13076442448b44178d2e1d74050890f1292251c35a84170936583a20bc56927610b9e20b82e70925124634d849085cf028401e804112221ad439085ab261e0cc44b188ab063e23c494188d10fba60ec4b380a1122208d40378019041600fc01e82e701465e4413e8ef28b5700f402188db0f06498c40889668927261420bc0a1082e24bc0da933f135a237418f87fd1576256220bc0a10e5a1d1c20b81b5122a028401e8041008622ac475831f121e4a0c17f88cf1162533a248c04100865fa220bc417267e236c3c19263007a010c2488811128d12469418354882f105c99f448f8d3a1a7c47b44179d1a23721aac1b505e70c9418f88f485cf041c4a14297a542496c2c09416850b010402186a10bed075e1778f0a83ab1cac3b093af0afa25dc951897881430a1405081d7052e0bcc0ea896d036a265418f8ea71291075617981d7052e1a5c142872104ee00cc0ea88e705ce258c94188d1119e4e843ee884d06aa105c247896730762614356862b2b6a1cfc1a6813d1029123e9d08b530fea50644b8861d2a56260a20bc355109a08dc39087470562074c9ec988f2746537ca2442e783aa0bcc14b81d7007a010c18f89432506074c46887d32742) (ReplayFast.packedGroup 6 0x48c2036c037006a3bba035c0911b2d018631297df2fb21cf436a95a9008708641cc813d01ae1e42020c68d046a0a64130403d802a1c349c393528067093c05f809a803309341474015802a006415682fc8033005401e804100c200cc0508019136a2454179865d0ee626b200cc015064a00f402082652a1601bc0508019041600f402085d7006601c4021893d12221dcc497864f2f564ed4238892c80870054192806101424ef401e8041277e0ca43b9865d1309010603080a100d624540218015134a52b447a80410f3e1a6c4d682990d5e021c2fa861d069a00f2035c015064a0b9c00a804100860834035879f12fa416c9c088d525f200f2035c2e7007a0054043806b120a0a1447888f7091e416a035c20d007a0b9c050801900de082c1e888a300d601b4958905a80db25f434d898480d70054043803300da01ac03780710d961abc14c86d506aa18749c697ab05b10f46a34803c85cf005404380a1008624a414294ad122e099405089112e52498c01e420d807a005402080430d0a1e7c6e24061863e005201ec015063e00f44e680a1126e26c411d898720b6205c3ee820d12165e44106806112150836192801480c3028449b803314fa0a6472c403d806629f400a8087050a39640508937002a00f414c8325121500f652e86cb00de01c432780a1126e1abc0198a7d002a0064037831f1362082c4c3823b06525eac3f28a68802f1a0420140158066028400a893d002e26d453e843d07a2150453b401b87760d4a00bc03307a2005453b843d007a005c527801b006629f434480a1127a1abc941972f11a2298443a86d70daa10ec30e806113a900f601980a1127a0a6400dc3211219005e019801514fa028449e843d00da01ac01e804300de01c400b89d5089e0eec1908403121a1a8411a92832e5a4e3200bc03307a2005453b803314fa028449e832105ce243200ac20d0036126c00a80a1126e0a64190890a802b126c00d80a100da005c00a83212d7a23ac091891b2506233c3fe843d014200f448882af05fe046c16a825d1e1d00561068015014201ac060849b00360a64190843d01420064037820b11e20bfc24945418d1261fa24dc0a1002e005424d893713620cbc0ad81490eea2834523449b841a1a2421e801b0142126c15785412e3624522a0c68909360bfc03780a10032082c00a806b0182124e19a849289370284488987f12c5083610683d1014224bc00d843d00d6005400c806f0182082c4c282ff09273fe413f91e8841b0f44050892f066a261200dc7750082010c24d86f700e20f4403787330c9a17d400d96bd070e124c4cf843d0d8a3a142a0859b078a10a497c843511a2233c43a884d0b56261452c820d2e4916ae16c86d88a830f440508541124228a46e989772f12289a2a0c9dd07a24be446493470a82283c52c820d2bad15061e8854105b20d322a0c0a10cb61abc453891a89371b1400a80a100d60304a51857530d65e94b5e843d09260f4402080430936283c48d8971140227e435786012b420d344ec8d9f140d126e0368017024601bc0508019041616ac239854107a20284497849b1309150600d80710d124bec46888c910ea4d1c2a083b30cb60d3436b861d086a5a9421645ab8142248424d897689a3061c0cc90ba89270f4453880a1126e01b400b84930b3a2854091898709370cd435444938d8a028449b87712b861dd47428a69130e291ca1d89ec89230b4c8af443d806625743ba894f12b60f444ac868900da005c03896bd129614ec09185150afe10f4399986b129a4fdcaeb89470c3a01843bd443d802a028403580c107a22564037807112aa19343129225201e066488543dba86e5c921e9d49f2e490f461e8803307a60c841ed877314fa26344868bf513e90f6e3b98ea5006601b4035803d008201bc038898d121a4e34c1d82ff03a635d44ea43d387a600cc1ed80a1087a297449489a53076416c4e1848fa7022354931443d80663a943b98d8c87b71dcc4c643d3806602841e9877312790f4e1e880330ee629f44da868f277e5caa1e8c0330ee625721e7c16d02ce3c7a16cc20d14a90996050823b046e23aa106c62b0c42299a0d7c7490cc900fe8348f5d02da45f2019c03305b200f40208f49007e415c0b6915e806700cc1068a7104ca06ba1a9c6a508050b66019820d14e206bc16c82658532099216cc2d9006608340d7875d0ef20f3c1a988a0879f0f4c3908033041a29c40d786b50e8e010402186d50dae187434980610be60f3c4e686a307aa0f444858e5f29a50f4e019820d14e21a34132c90b064209944d843cf86aa1c5c4f688b710921b5436b861d0c4a018453489cd07aa53743e48a1486ab0104021979b0bea1a14ba342d98066083453881af05b200cc01e83550532242c19083251362256c19882d31ed50d56019803d079e3d721a9ccb9130d0b66019820d14e206bc019803f007a3bd477c82990662242c19089b0841b06bc01980a1007e00f400c806f05b20d541a9895b07a609740e98a5d1d4a12444f6820d020e3bcc13e8ef887a700cc0d78887079f0cdc4c34355835e0b6411a803306a60d5452e849114d200cc390895b0d6a261c6d98337055e20121aac03306a6256c0d782d903a6010419d91d286a706bc16c82350d6a00cc18f8987260226c216cc033121600cc01e804104ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbfc5f7418d82f606324acd033223605b47914957a342421c0b3914292ab071c1074953953e046c568494f82324f1c0bc81811fa1253609a81392031075e0eb8f4a929744f489f83d51e4525260b58169208d24de0a4814b18d524be49789371a22161469749479e063dc41698f56928b0eec4a1c6c108592506029822d00fd11660e181ee88ab116422a807e927b19b43339616926f161cc2d492d866624b2499c33915250cb660f832d1a9d24b64968c24925f16042bf857b1a0d24b61958c7e925700ec01c80351e9d0ca64958c7f184a0ca45b1492b92562c8c19b8bd892570cc41968b1292530cbc19d8be2924f2cac19c8b0a92470cac19c8b2a924357e414742f78e5a0bda301c9570c06257a1b9c4ad06e5246e8c6916305a6411a48cc02f04a91a6685981811fa506be11b8699035d245e84582d3241924565c382af17ad244639585890ec9243e2a9815c921b0ccc2c0887d82aa21f2485c3c9079600c2456caf31542242c57a88ad15ce1ddc9a48af0915b24344568ade921b242c57a8aa10e5a0ce42c081ad29f24c7434a8acb157a159c8d048ad9542242c57a81b5156215e44568ad3063e2a3c3ab88cf260621349b997252bca2bba485c90b0eea2b9a485c90b2d7a2b4a485c90b15be2bcc3b98af10a2a508c6848aee92172bcc3b99511119e23244698859268e1e1c2bd96bd15a611cc392851527d52426241879a920f08ec1988310920b1cd4a7248ff8e2a13042fec34b0239133e392888f109a546c2fe84cf0e7923f61c0834891f31accc2b48f781d6057247ac3b50af6052c0d6929d0a8923c617f87270e8123b603d949a91cf4b8447392b691d708bc17248e98d1610ecbf948e78c6e6242472cae30989044eb5c855f01de044a471c2432e4d0e3e1b5836d0e2e1312072c04901ca0e3ca0948d98dd64fe23f3c2270fcd22f6379830e917757fc17e48b7876a576493148b5875e119a3ddc6950f7649d2458c2992eed1d263a48d7c9157043c01581e8914f02c405980252a5d228e35087510d064c5c1298add0061228601a8039007600dc8308ef107f24172439c69510e5221e045815a89af00d401c8f511ea6135c7854873806a00ecaa245df88da5f6a0b0c68f276a364c01c803b0bbd005600a81609093005495a4831802a20c2419c015142120b600a9326905700546784815802a2912402c015253d0d8600a83608fff0054ba147f5802a5f3a3f2c0152de51f8600a96ec8fb700549f047d3802a4a423e4c01524ad1f1e00a92a48f7f005499d43bd802a0ef223fc01508fd191e00a86468f67005495e4031802a00c203fc01500fd1eb63a8874f02bd1e9610c822523d51e7e38788e302391e6e3a698788f2b0a5402e477b8e1e1c1438586fd14051da619587be82071d140814755809a388a205c58d08151d1e3898c5886af00e41ab425b8cae096a38ec1f912dd17a639885e88baf1aec2eb45af8cfe16ba378c7511d411b662c294be878f08b4b674033878e00ca10bc2172dad1aa62cc8e0c8a9311dc2a44485890a2d72349c48512e51a462cd88728ccb021ca4b4627810e1c7230ac5991935021604380848bdb1d142f645e988e650b22ebc3bb309d16be337943e8b571cdc3134541904a5e02288c1310f65128e01d9442892732fc08e443d8486343a1c1c0870bd10c363c1927905624be432b830c83ef00541b4848108fe0ef405484068043013c02a842b0aea126c2a080210b3e0f1421697050d761b040fb8a431266284c937833b116a237446d88470f060e0c53943df82920f7a1c1c49324c627241ff940d069614444f441f78a82008402a804f0856167c1e2842d0d825c140fb8a05124e28fc45e88db0f064bec52541f78a82008402a804f0856167c1e2849b0aea0e0c9b988df11b623849d087830f0e4bec0fb83ff0696501450b8a5f263e50344f841f7809e01542a0842b070615d49b988db0f064bec470878703ee27421c1c54100420154027842b0b3e0f1421686c11416522446d878325f629aa0fbc43b08790086010928d094502960bd8fc0804307dc9468541009e01542158575144627040108a430d7610b41c18a3f076a0294493833b116a236c99594d4814b1a049ee4021809e0154215857500420294b8243838e6e5f9a010c015003e007401089270b5628fc36083828b570cec45a88d9149507de2d583bb281a0154027842d0d82126c1ff834b2e0a2f142a0842b0aea13340fb85af1256171ec5093c32ac916bea8e88df274216bcab28a568b5f547446f889127425594c54898083ef01a4033864b00aa014c0278051126649bc52d833b0c424914809924f23ea443cabb838d019607f40fb812f002116ae02a804f077610b43609705251a150421585750946288c4938a3f13c20cec2368e931169150652985410d9206b43608053128245d22a0c04f00aa10b41e28a530947013c02893c5035a4f1a24dc6670cda10b2249ca73276a296a247c18703324312238c219285628d221ec04f00a2440480481810b5d0f461df940c86ab061c0c18fc285fb113ca04842b2ce6128a179c0f12b7650e2138c26904e20b9e21384210d050b9604382e485b313b4a5d42ad82861e943d642858d0e1a246154265826a0b4c184426187aa59aa106c035018a1e02050c7510582578a038c07700ea1932037c3930736) (ReplayFast.packedGroup 6 0x1b143a6832102be3884211827113aa1b846a3863b1b72186a4eac3010fe227526b9c17d030642d24ead76d1ae61b446fa89d49c43166c1908e1982be26b2708d62d1bad27364e681871ae11e3e3c787ed054609f41408fd69c1b05b47c047a781c61e9a6fcca070a760ea4b8b4df5835a46ea6eec01d02b5374eb7080ae997b18ac3128cbc9b9b5db451386d11af746ec6bd914e944f47248ad81672139286e50d8a269b8b1d34be64d739ae6370e82a8f4702d644a26dcc6a311c609d26d9c2692961367e0d689d49b2f06cc2004d9382d63cfa6c6c143283d35f6ae186c730b935ee0b390909aeb1a942024d739e5642726b8c16d1dd1355e0e081ee9a8f2b8cbd047f18e2e1fc2148c6c70521245e48b91e09a870b240184d118cda5f92687c03108fe0d2265fccbf20991246821849122f534060c581891ffd2b06344868d158133c634495bf25f53366312862b1aad32fe8c782d322d132e6026804b008e3fba64dc3b126bd295601b803b006a3bea07fd6c301fe29525a9c5c30f29003e0078ed6818f031c5a9406f8c6201bc91f838b246931660c181811ffd27a602689e8989b089410f9058944f289c80c812f20893086610817d02f24382610d12f030642925fac04d009243ea571c3b10c9e5be403c8ae2970f1b2c3228b8697c7062c0c290f4978f0d2c08e96a728b52f0610a82110e8d2e361c38c6e970f296c31991f914b3296c52c4b5f8d961744322932096bb012c02490b8818f034c0634b53818e035c0678f3e961b00dc01c80351de12c0e0c1908895eb45f48c4819d21752bce579817902fe4442579d0b5030a4572538c6d114e12bc621583a314e52bbe9cf949111592b9e8d286d1233928ee7f58a3b21992b8e1d193ee95bf0eec2164a3b83324692037c38d00dd28de51b8a3a95bb1bec3cf4ad3830605f485642f585ea481c87682f123e12b36a118c2685eb0bd487382ed21b50bd617782f523d52b2e17782f523d92af68a1817921e126be17782f522e126b64d789ac95631bfc739475f8cde1d7a550d13f02f243b2547c225043245c2538ca7102f205fc8814a81a1761b448664a3f809228fa53ec1891f5929de7de848f21d929ce362842f08560f0c1c34a71a2a206148564a4180922902507c0d3141d29ae344862b19b126b672a89ad1f8e06648504a47948e4132534c2ed2171299e4fa8a0e94c342940bf90e294bf05e40c181852289286e0998a1a83b70b4c0ed4a5d843e08948b049f581ae27d252dc227043e089452991de942b413425891ba80bb030c06980d70192033c76b8f3b1e123cfc02e83cd083210547a28a151e7929665298a4e94af11640f78a558baa1c52529c2152c0a1d1a527c2210452475a525c0470bb1291e82186d120a929168bd86d1232d176601c85d9072e5892106c20d0f425662521c39f06824b5a520c04d0096436251fc04b008e3ec251dd1dd0446485251bc2210452478a51ac2d3216d28c62d385a9240928b64b68e10945342bc0c19140944f04d4099812b217926be4d689af030e060c7d64a2586562c62063c0c7019a03547b040c79e6a03448c140c5818e3f640628f3494473f8c247919c944306040c28ff6943704e4096901a942b13644174a11809e036403f4a0faada55ac7fa49d58c4a350a4e6c9d5139a3e52506cfd92176066c8c440c7819a031c76e4a07876214ea500c08711d64aec3264999809e1084211899893f3413481081811f452536097894c83bf1c1454081df08fd178e2f186a693bb04cc4ee49f581923f8a4f8d0210306420a4f6d1050306487a4f4c0471f75279e06480cf1dad27960c481812221278e0c48181204d27860c08f1693bb04dc09590c693b304b409d902293ab06040c3901c93a31754334871129da0b924c9c0db132527360c18f9e939309f41408f9a8a6b14d4b1183ad098d271e27e812693831a7492e49b9938238e42bd89c11c7226e42c08dcd0e9e1d3470c8e1d05de306a4dcc9c11c721d3c2d0874d1372133449749b9938238e47148e3513721d3c2d0856d095a38842b783cd091a1d344178e2509e224ba4e0c9c1138e169c3d681671bfd271e4e0874f0ea2059c0af8e0a93831d3c2d089c11d7a370c2d48ec917163b3a4e0c74f0b4216942d389c11d6e2e2c6dc49c5874613c44e1c1410a7527062d38eba937f1d343a7859e937b19a433c8402937338e42d18e2e936b012c0238fd6936326c48fb821f23b926c6110822523a91d1e3a389b1044e08648f749b18e8e479410e91f88e8f086c114822523cd13de27b877a8b6b16d41f888ec8db3145436c474185921d1a181c33b16190be618182f902621d024d7d0a9223606047e549ad935a064c0be818f1f5d26b672a817b02f23eda0c6c9a5031a05e40bf8fc2934b26940c68e7a934b3f1c850819b224d003e7ec8fd51fd63f5c0078fde933f3fb47f9825d1dc526661a487e4932f0d7c0184995877a100a4c9c3a708cd0f462b383d0931b189491b498788e616142a14985848626024c1c6ab0c4a133a4c0c5cf0d461a0a01ec711007925f6043987292f311ec29484c692ef03acaab4015809e0052135c26b12e707040f449718dfe1c4c260496f845200dc09a82a692db04dc09d813d2089259e339867d0859258e254856c92bf3cec12e916492bb024404b82928bd717acb78969e92b7)) (q (ReplayFast.packedGroup 6 0x20cc53083a92d2e1dd41af861a87531dd40e3814314e612c450384b70e9a1db499482ac838f1b1436581c707521bd499287a70776570c4d446f58eea192414a86c52bfa0f14a1c84290dea539439988cd258252cc01647a78eea192414a8a7302be5ccc2b78add2b86321c10794b28f3f11f463043a98036071c36583a88c3715bc52c43a98eea192414a8a730d8a570c3b88af10dc21c1c3828e6518c20c9c17283a907764fec21481eb005e23321d4c6c50ee21c0c38286f72b8615bc64384c91afa4b1c3408428838f166c53981c702be1dd414a801b2dc65a6c3b6874d0d960c642508b5f07522b8c38b879f1ef2395472944a18c3612bc25084ad137a1c5230dcadd1b2d0ea600d81c70eea0a54b71969b16be395471241df933a2af20e3c3a90282019403d876d0b3629cc3ba8649052a006c36587a715c61b843fd8717038e12842b792bb250a0b6ca2f41c78d962b8c38b8e29142a02cc362874d0c36071c55884c91ce60c9c172805b0066077a0e3c1b30bc6071c54082e705160252540c42d0d021efc14995cc8f4f0ea40a087a7142b108c4d647a7875205045398775052a006c50a84ad0f4d28565408d731c7a30821d4d4bb0eea14ec1d482950c9220cc5038a7300361e9e2cd87750d8a1e9c2b783bb085a58bc50a8a808f4f12343628ab11ce60c9c16687a70776601c20047a7816639543d34e73aa8e16bc18e4e3d8da238f2252c4b114c2129425b81430d8a03ac9658e73278a5ccc992815d05821efc04892bb119a10b273ac6ab18c539ce530815e9ce3083ca574e658d8a3982643c6c50e9a2bc404a80c10cda00a437a88cd190d39863b887030e9a4d44c32866f0129397e8dd8e59a12205b47c24e559ef2060c7154e53a19206647f3479faaaa1084b1782e30cd204743cf834b08062d7a71ed14f02f244026b9cd73228e05e487a4a8195022b9e8ce90c5031e4482540ca811c5e1b44573818f225138be8be818f222d38a61dd940c9c433dd40b6908294c311f40f349e584ba45a21e0c9e514c23f1200bc66f002d026e1e0809a92ab4adc4aa82e4942b0f3c50a86d11ad937ee84e816d1f2536d66da91869bf3170c6b54da7809243f26b6cd6d1bf240fa1e7cda7079e05a477a4df982da3cba50aca151bb23bf40b490369bb3059c0b68f26942b448479f816b142935c66b88fa69b6b3d940b690709b5f19a433c83fe9a8f19a433c8406932f0ef44cb8d0e970f094c0184b5f8a9e15ba539c7750a6529c686691cb032244a200dc775003527a602489e894c3061480a4a5b809a0124861453980ee01cc29c4a59a342471c0ce90c8888f253c858435f95e629c41af401b803614ca1e5cf6102da41b21afca61030a05e489b41d994b2296c8e8822323f1058e795903b02d23c0200dc35f0b7e192414a86cb095e12c4250801b0a6a12b4246826f04da09cca5584472a520c9419083cb0116080c1e683e90ace07640b192bb01e22e1c50d8a730ce21c0cb378b5f0ee258b41a94a738e9a0b8c3b5868287970d7c2df86cb064a12b4257801b04de52ac139826d0962128429a848d07960f341f48d470ba219c4381811d16be2e1c3b883712c5a29cc0998167094637ea6a3c74d0d8a1a0a1e5c35f0b7e006c14a84a10ade02bc1e5859b0ac10d4e1f7963f023a4d842518a73101a3a247238e751bb20b4cb45401b86be16fc00d86bf0ba212b4257874d0d96570c1a98d470d4617dc1348db30a9a4b3c2b74da7879e40ba6c6cf2102da40c220ed0432096411420e90489ad33cec79e8f371e6a107611284a286a7570c2568301082210741a987331ad135be20c96a91359192603e864896a7166c2b74a73823a36d46d781390945006e53986c50ee21c0c1af8a7316a616fc2988321052a1a943a6801b075a14ec956814102be1d3404a89ac9adb059c0b48f0480370d7c5a984ad00352d4e1af86cb0b7e1284539856f16a60c8436283c50dea1584637802d070d29ce1af84ad094212bc2df874d0eda29cc03d807d07620eb46fc832501fe34441a98d69b0d615ba539c35f0b7e166c2b783bb095a1a942018419064214ec9f288e5828226b21d1d2f3074635ba3d3ca1b018e29549738a4723664f8c02487a68747369c6b481671ad90ab61d182ac8c771a8cba943a385ba36321afc7750d8a18ec1af88e5028635ac29d83a30dea38a421548e586be18ec3658e210dee1c143998e6f11ca588c9638a7318de38a61dd96b686bf1b1431d835f028614ec37a86790cda35ac1d1842b28a601f414a874d064a043c015820f0a8e0252629c62b17b50d7e31d86c50e9a1b2c56e82951c520eec35292ad0dea101c341853b06d20d7c124824500f2019432780312b9a5eac963809518a538ae78a816d204938a63658795052a2b7431d86c50e9a388437b87050e6639bc47292c70a7629cc63780790cda1a04b5395ed1afa0252712d1c9230e1b448dd4e218c76528a643c6c5263231ba31dc6c50c76388437d86690cf20474b16879f069635ac6434e218d8a1d3471083bb1c471a9413686829c430a546fac0af04e65a8a4ead6a304da4b34057463b8b361db4362874d0c760eec3528d75080e35ac20c84b315ba5aa49998e188c771db43a6863b096e050c29d807d13a936e686491a1031e44924eac3250fa6363231dc2d915ba1b2c3ca859b0eda) (q (ReplayFast.packedGroup 6 0x6d45f543ed925a31fc19c8bd883630fb40d84f4f85de14427a5c1311e953d2606e8f492e193d2e09e90bc9e7f3cfc8054f49a91607227a0d127031e432a79fd0090b523f9a79dc39f112a4b1a41fd55f107d3cc636489849d13037410147df80ee1f7a55acaa906562ad2629c3390666314a41fc83f17dd38ee7448e3a9e5f060c0c38fbe944b28944934f2ba016061c8e04f278a3614545994f23849a4e2a748c6971d213c8634196a3109524a619a89289e3f0ccc19c8be081cf039c6244f15a442486c2d491a087030e046874f0f8d5a4a6a782c3c50abd3bf67828efd0b4a169c9234f05a382471c2d191ba9e0309140184efda49a16a49284efb81d6626277bc74f26ad3af60fc9267266a314475e8ce89d433a8463e4ef59fd2066486549a58dba269263ccc7919f93bc60da810119f93bb61e78a5d044a1e9a723c11d0bb2128c7234ee9ac5e02c4b86808f085d118623080de9dc715b42b784ad102138ae71590c89ae335c47f34edd9eb641940b691749d433a846aa4edb8422557276bccbb01462bb2764cec920a63d140b591269d130ccc7444ecf9d9e365e6cb827d05023b6a6cbcd971dc13b3e4e4816b1d9e09f41408fc89d9f3f2c13f912c93932724831827f1f3d3b26764903d02d23c0a764c16d02ce3cb275fc6a12e992e1e07d8759170e0c7275ed3bb166d26963718682888f0b2c4d284469a23344413a82491a1d36e61d883ad0dcd077e0ef8db89d773aec0c1818120053aee87881871f813ade1c68393245d2c0e88181832439034e5819026819b034c0668f669d5f089c1129216946f28dc8c380cf1e8528de06980cd1ec91d1e51b95f90e8d3aae94a8d409d5304741cb838b1d613a9e33885cf0cd217543c986e691670cbc4594ea58c7e54aa750c1b518453a7e027805508553a76164831710093a6e808817b22b13a6618b87149d2731c45aa905b182d268e4d185ac9bb337648be48c598fa2d844628c2296f30adc1588b789d231a3c4564e8d804e4e5a744c33b164d38ee648832f16e937566ea8e3a894b0eec2524e858d124aca711cffd1c4644340c090109cf7465c8bc82ed234939ce0ca8fdc9ccb06d45894945870a2512730c1f9193129f60b68f5e934b25f4b5746998f7e5ee21bdc81306f506360c689a50d32061453e4e5988de15b272ad1bf02ce454a111c22304521d1c97691d09c3b0eec6374dbf9b7e38e46f681971c39390e078955693cb3cfc4f2918295a71b2c3bc4aa195a62a82708c6cb145b5af43bc42ad8dfe0ab2099c133145906360a3818c84bf026412f48b18d1a22c2132c22104c9350e0498d42881304ac2044a4f9c22294a4fac5952f4d27661128a4e9093034c4fa4831826627622f5c22f0bd5185630a8830890b013c42443c387861212238c04b08e11bb619986ec86f315ec1bc47e781ae1f9a6a5c6ab1a951fd63a787f49b7f36fc0bf818b1bed36fe74c817d1c1529ce6df8a731c6938f68b0825d1e6d13467f884d11f66060c7ec4e2586760ccc4934e23830a06247e04e2182fe06247e84df99bf2057a706ce0d23f53636b518d8c9c1b5e7c8be4dfb8d8a1de2103c207051d369e0268da69b4b19cc33e84328e3b1c749334a538cf236920ecca5303b137e63a89506946b28d480c4ddd9e12097485b4dd99e7209748b14dc785de0bb486e4d9784fe3d626c9c7472bf2293a6c6ce2301590ab63868711055935a638b93ca94bb29748af822122f5350e14592d8990f3834847496592ca1ed2579c26f257201d40f54af1ad6e2b14b174ae38cce19bc1474abda22e44a4368912095032a0406a80d324012a068c480d7237929ce0b38e06948b29148c74a71a0e6427c368909294cf3e448ac8169238d2966190948b06392886099907c9217242cb5c4a0f9b6a24643688e591c49283684690951f46292c82f49e78fca0c9c3ac8d42939b036ca1c482b9bba20aa4d4c56f0ae6267623e8560929f07842fb49199bf647221e0c3c12f4523965798a7091c70f548d8483382da3d2a25bc8331419031625b80c490672884bc590e28f4f36340b481671ded1dc63b890371bb244823b8c7711bb205a477e47719b2641321e5c3cb23051bd60b68eec8dc30c8419294248c630b1c018461f9c4246721b7c3e712320dba0e2c1c504150f3e1e792728c37187c6e344b781a6279a252c6a51aea12b42014447848a09d21d4ca0f14cd0d4e471805b04e9084625b82ac838f01a4032853a836736cca2f4163875a119a052d63304e901ae0b18e4280bb595c6db401b888e253c05293c6801f1b2c3628a730eea0a5432481c7075a119c1dd800f0a62006c0af9733264a570c18d88cd041e01aca5780c10865006e0078775038e0eb4365829508ce37e43248a730d8a006cae187710dc21c1c9fd805d1cc20c9c17281eb004e07046be80c080bb1dd41d481c6801f1dd40e383ad0d960a5423383bb14e61b1400d874d0b361db42088419094a5ccc0af82952dc60eb429d814102521b2c23383cd1bf21924246831906360c7c98481e92bee084458692850dc21d1c00785b5095a1a0c08e83ef15de128c1a986311d61003e36586e10a760504094848d15ba06cc4f48db51ef201744e6874725b6003c6b48281041912960e384190eea0ea61d6835f91ca14ea0e3ca730eea192414a81c7028657ec25884a5140e) (ReplayFast.packedGroup 6 0x29f48bf4f199e3243324e4c28104fa2722779cef323093da67b4907502da462a81ad08902da468a7e9c56f1fa53e3639390589e4b091ca454f1d86d21c5c2634a85ac122a12743cf25206a05b488f4dc39e3a3a1a6b6c08b0ae202bc3a7855300e2181c02b4b3b9ada370a582cb3b16093c1e0b68f8c9dab3b540c98f06a03f407c0b390aa823f047c81f50518976608a7ebc60f28f1132623d84c89b8f045c08a80732d992b2e5658dc721d128867eb813914413f5e8c9813520a127264e48fd68bb3457c2ec917e8c87190c9fd505f94e65bba82ec6dd1e91047e23d811e9ee33dc483f505b88f6142282cc7231865415e146971f2c5d3d8e7d184c70df25a8a7b0cf61226205a48c14f35a26605a47b140e5a3023cd48be917b230a42ec88b916f006a0bb410d8f4b01c939de2d385a31d0d39ae13e89b49cc75d3c2b74e49808e415270ac5a907260e349164db78ea260ba17ace630b4e39aa132c3ef023a0aac99187ed0726202c17a8db71cee099472449dd8d964b6c9918e151c262692418c83113b940760b6901ca0ab0a04a0d4f338b4646aa779d06f02da3d8a4dacef31e65015e13680568f1f26d43c74af188025de45789784a0931bdc37e85069f3b3cbc1cd9252950b090c7ce827493bf3f9c8da91ad150a032425149db83f2276c4ef903ca07316a484b816722a940b61cc838d248140a6715838d00230bbc0085019882a14127d6c5a3230927764ee8fad026240627d2d0491f4a492c1cb92329f373b9c8c74f2981c621da6e4c47b1b924d3278ccf1902da40a2130cf9b0c1e01c2003c04b0092001c8678f0d21b6098486b4c4d9fca1b441408f7c9067087c626822510653c7678e8eff02d240e278ec16d02ce3ca2779cf1d1de605a48164f1d82da059c78e504fa09e46e41ca91a8a09f0e641c991aaa09b110c824c39920913e76a8b92ef05193b9e8dc873b237d3b7e8c2873b231525b676f8f9d02da3f6a099c13312da3b9a7a5c13b1e95111e22387149dcf3b9c8c84fe59fb21b447f54ee7826a04e48274ebf9dce3afc7f2504987260e6c91c4feda5be3fb27d2c395073a48d275fc16d1f4929a653490bc88b30c9c4f38b86838711640e18ebe97bf08bc0f44b05960a2f2a59dcb3b0b621d5c46788c90ffa4a84a6d8c5715762f7a2d8c5b119f52cee5938b3b02022c52822c1f9166d410e312862b16c93dc68ca816d1ee140feb0096130a0d3fee02680471ff540f61cc8790823f045c08a955d023d11c60648470a07711f42625037a3823f9c1408f26a06730ec818c1b517c940be28a88f09f17425c8e0816d1f152dfe12e961a960b2e3c5828b7f2e32416a60bcc1718e140868108ae4a04f4b2c2634fa782ce3e9a760c0b11d8202ca812c027004a3f8408a5023a32644ec83e4f6fa0fa464c0b68f6e899f18942674ee98d7658bc9e68ee8a043028c65a5015839a4452808c2ff1819403e06884429a3f62a468f445d88ba1a742024ffd9ffa01aa802c6c30525098e3468299046a098a801c1b517ed305e0da8c168b17162c6694d5bad8a10aa66cccd91ab5400638284c69fff09d41934ff585623fd2745cfdf262107de35281f6859f2134343862b059e3a2a7fec5c10ee13fd608393929a535e5482d8b3e969f34a460893b9169d3fce26a84d321f9053e0a788bd917a5f0a267d8a92ed222c2174d7d905d2133a7f8c6252e493f863508fe09fdf0dd421a83c518dd198e97c88c9268e053c2a285430cc61bcc0a845eda5f217b4464865f2f6d3f8e43788d324c53f861b487172e992b9e3818ae6920f4ed497c869711590d36312834c86630cc4c4e89069fbf236c3c192fa8ab7112c2ad4fd58d8e00623d3c7a71fa9321e64391b49df3574c3ab4ea3b1223a8c36d8db29c9f393c7194dc19c6e37040b68d8692b32f14b31494992b2252479c81671df13f568228f3702d644627c3c6d11231365e7c3909302da46f2462c8c51aa927264e4816d1b2d3f4eb5b806a9f9f14c410180af011e26727e4c047041902ee97880ba9f8b1efc6874f539ea6157a7e0cadd1b1a1c2c264422393b2088c8ef821f23f137d67e08df501653f061fe8d8c9f7b0c741934f538e9e19b433a83bf2ef93d067a08f5323453ece26a84d321853ec60c8911b033a42827d6c83113ba413a501c08714053e8e37d870f28ba04722fec5fd208d3e6e1d295ad1281088e1138222937b04741a589bc9f2f464c82882d322d52b9e37d87110e1e23fa28dc5150a352a865508ae68a37146c64a4b9b8a3614545cd45fd9f2e064c81543f58d4a0fd42fe8402945328a4891919f031e431a7c9c5cf0e2e0b8a7c8c98504865862321c6430c8201fa7aecf5d1fb51e9610f82250f4a57e48ed4ebb9d763e448cf43a7874e52027c8cebb2246064c7f24f8f8cda19d43734f81830e064c8924f419ea63d027bfc4c3074e52a27b6c4292c0e10aa7b3c3ab12813cbe1ce8399249d3cae795922089bb3cbc26e48799ece05f443c4f67a28a061c7e94f539ea6297c859818b21513d9634494e89ebf19bc33b86e6832306440cb90be9ebb44640c9918c9eb701340238fe09ea705f40bc90f2945353345144ebb9d7645040bd90009d7705f40c38fce9ca7278c7d449e19e8a27847754b79a00a43cc0c091a2922b2de448a4cbb9d76394cc13494f8d46253a496cc411976)))) (q (q (ReplayFast.packedGroup 6 0x26193805703ca00242a786bb01da0f143a780a50832104464382570d9636d47b78225018a0aac3f6869f0dca246439d839112de05acb0e8dba82d7095cc4c8db301e22c3450d82ca814b079400480ed00ae1a7c35d83c50e9e5bfc27d816b0cf602920b5c2570d96153c6da8f6f044a031c35d8e5f0d3e60a42aa802d078a165c3a798992dee36cc0788b0d143605ac03b80df052a0e3c21194a91d7a03bc6d3932282d7030465d40b9a9520eac261405783ca00243bc8327001a1aec1e2874f00ad00362a7811d069627041018e892d6e01dc4c88dd680131de4076835303ca0c9c35d83cf0f4e0e8c1e285970e9e095c6d9973b1dee0924122800d08ae106420880c50f4e089436582ab0fda1f2c0048b0d0dca2cecb81835f1b85003658682570d761b2c1e78225018e1dc4b7f82ab0fda1fa43f987d50f4220d4006842301820a546e183990eaa112474385a902d63cf2006c949044a58847eb89b51d9e0bb40ff8217001a02e49e48ed902da3e621a9c77903ca0f142cb80ed0e9e1b2c35d86a508a2115c20c845b08225c34ac580af0826095c34f8981004e009437d870f023a4dc422394e106a63d8c01d86490a765a4c94381ed02520fbc0ec8ea905951a9619386bb03ca0f142cb874f0d3e5bfc13680570df2174cb629621127e59d227dc69f0d7a5c7c52793a486a703746bb93711ea50b2e15593230fda1f2c004c04d008e00247fd8fed1f4103be70a904e81db03b4075815b012e07943a795f32c9a153c57387791dee0c9a076c82903ca03b408a857301de3c12076c32701da01e4087802500ea1de435296010d3e0b2c9d28794859701e4087802500ea1de4b00822b2e3e1e52076c0ed064d001e49580c70552506c3f58799000d03b60f2847d0d4a03b4b098f0481db1f4c3bc869f0e9e03b416593ed04864e948cc973b081e22540f642cb8ef203b43e9847d13aa3c143a7854d097612f435b87d31b6624ac34f86830492095c365960106a60b2c97484fb018e3d7c3058a4114522a847a5839915be242c99181ad0432087c1f691ce95bf30840724a8f9e6a0392485ca8f234e4c8a27dc6e508225d6a1c0cf5f0c165882165c10f00ca0e0401840ed88fa1de456f8f05059603b43e9847d0e9e12f438a85970e710b2e3e9869f08fa1d3c08782cb00ca242c2a684bb097a3a8c38a81ed0e7213ec6884adf8fa627561228ef690531a940f2874f0ef21a74414964d2be6153c0758ae730261b74c4c4829864e07949b1811700e601e408a80250ef21a94b0087d3309a1e5606089ac8df317443a783c52ab11a960f287790f2a14d435287792d6e4fb4b0086f88f2b14d4352960126c6045c03c86f920ae58ecc2646f9acea26b2352cec126c6371a29ac0eb110d1296708800e87eb15b4516856e82d705ac825435d9c5a38040b48d7e854b1bdc800427188fe3c72118c6a508a64144bcb42118ada3e8c41341f192e64c340f841e58462167c3b7876d0ee626fc0af81e5001e1924299832704e21f4c108806b0ade12bc6b784a484e710644d6427184ae14cc246829504de09cc4ea86fb0ba2173c3878679023a58b4322822306963aa41fa82712d6e59d41e68daf04ee584c22382a50fda20a41ac835d067e4baa223cdad1c26059c6f843f58a660a546b587950a6a3f02138c9bf085a375c24d8ade83cb08c42cf876f0ee626fc0af83270df23a94138960103c909c621084190f4e01ac1d18dc31fa615b413886a507ea4a1404a87df1361079620c83270b3e1db44df84470df619a433d870f023a1f4c4de8275069636c426081e4888f057c22381de9d4b1be4118859f064e1dbc3b989bf02be3864b0087a700d60e8c6e1856d0ade0eec6d992851362560c0924e6d8da21dc267ac64513631cec59d4447864e15b42b784bd09521a9497484468df308c42cf832704ae1dcc4df815f04da09bc13989b12d6e59d420c842308424afc96782771e6204745c78645044600ecb0094eb2c7e0fbc37c961b1e96593c71646f98c8a397472d8e131cda367c37c49b18462167c193876f02be26c470c8b8f2bb627525c7cfa30ada393a4eac273137e275256fc3bb2ef9293e7c895f8945b204425d98289363057cb0089ac8a5704844d6423182be08c42b68a4f0a5628b20e4ce4f14425db44d884cd079a07246bd83a903be13f44ef903913b63caa295c2310ada0c9c136815f0ee61aec4ac8e4f14e6255c95f80572dde545c20684131d7a52847c08f3e846308c40af852b149f01ac4acd60103bd1be64ad8bef06562e3a295c15f04620c9c12b8a2d0ade0f343658ee31022114425d80c70f4e370c1e78771044a0e641558845088908c6b5e832702be1de437c84e909da08c406c89ac846314a429589590d7601fc75282310dca250482b9675149e58844b383bb082508c6137974f04625adc05793ed004e084a37cc779064e09cc13690610df201dc06c80dd01563864b0084fd291a130c67a96208df31de435d8f7f0dca2b7cb008fa3291a1be4b77841295bf2b7c23d90589eff1aec23d974f207e1b9c057960100523dfa830c7790d760c9c139847b1b620fa41f980ab15be4164b008fa32bc21be46c6505982be28542844adf8d761c0438184fb257e2b7c209503f92b21aecba780b3015e1a7cb7f8027004a0234b1e8411100a1c042844a7da0d6) (q (ReplayFast.packedGroup 6 0x108c1c080e7071b12f431385730bce20421c0c3810e710dce11296132c021b2c2d78a4100e6045c25d892b14523d2c1b2c0c714522a841cc95891bb24c8a089c7c900ca044a141c74322710136005806b00121d643a8804d251215bc2b68811178a1a7423d869309723a745c384ff0e29013600587a7079e2524004875906421b2c141866f0d361a7437186df063a07bc3b88b3b05922c340938a1b06ca09dc79187e708460134024901f14b50d963b8839b03de0f3c11282ab06a71cec6e142ab879e01ac3248373041639ac00342838b3e0f1435d800b0f4e0f3c4a480090eb20c843a8857518ee0a0c09282d900f201cc0948dc30416025415589b513920bb428a8b0e850700242cf83c50d761d44341831704a631dc005806b0a960f3c3d3822512921d6419086cb0aea286c1418dc3055609cc06386e70ee22f7ca2585a907322c344da8b5d04fa506a141c1c70a66116425784ad0e2a3acc1a4410382060cec48e941a82072d346928d1915b62eb4657828302050aae1e782250d961cec59d86e517be1dc45868399018e4e44528892512065cdc524420d9b72270a076c21901d9039e38a847d2fa5002e005867b00121d440738b5f137a106433887030a9e5b2408e834b10221de414985cf0df61c3c1908a570ba2191411193c5018a106424683cd023a0d2c38786fb0b3a1044229844d041a01e43249026841b047403f932f025236642518e471d61039eb0e8ae72c9a02e6b0f8e32802312e400b400b802202e4005964d01ce12f42548df90eda1de2073c00b017203acaaa96011975002e05c801100120c64190875101ce2d7cb6487790eda1dbc0d884a10015066630f8f9b13e2060c0b68f12801700245af81b12e665b247f081ef091a0f341dd8db707ee002caaa842301e202dc1068301044604cc06382ab048a06643688d9f14b617620cccfa50446031c78c91c50332060c19a8511236d0aae7cd8d9f13d9083630e87df2df250e41c482770333031c0cc820d14ba20cc01f818321a2088486f420d82662c3415581ad14b61e2c106841d22fe461440e843123010836106916716fe3cf2155c7b5149228e44a889011205083602684a30f6a586c0d6895e833304cc0638b0d0c3e0f2c5fa87a52c361e2c4f2881d030627c487f90fb086243da005cb5f07ee1674b9996c91fc207bc24683cd093602dc0cc8fa5044604cc063820d055629f47b4800b1086110c0d68fd9008e1762155c2450da20aac7f58c4d1f923d1a155c1870dea3eaa122c03f0da23df2106c1330c3e3e6c50681870419066606f80c70eba5ccc0f780090616560c3d982612a82085451f835312da09141558187033242f21a9ca3f0266031c58684d1048a0aac26e83992e1e1ed43fb81ad0f1e377414c9526855704cc58690851ee60e64b4487b50f5606b482390bf12361022122c61f13f2123c511820d82da3b920d8c3f107c236da073c0b92e660044004831b06421d443bc8f790eda1dbc6da8f6f0362397c06380e72aaa03c41718a1b041a09143138e2b05de2fbc36889190bc20b9a122c22509863e4c0f78b0d05ce108c3538c87079a0d94026838d29265be47c3420d841a5af4299420d86320c6c3a884a11f261a9c17340e79cbe36d47b782251ef235c414080e70266011c7c58399041a061c7a141b19b6a00247bc8779063610646b882930502039c0d884c3208a3e2cb5e8f26836300243bc841906361d442ce840d036223b4aa08cba81cf143c7bc8d711976061cb5091c081735264008c00906361d44008964d2d923de407387731b6a28dc7b78a210b3e089426682451cbe02e4aaa842301e240a464340b9ad9228dcb268db519765a8407884fd205a02e2073c0112c9a0024b64831b0ea2155c3b989a506a63dbc48c838f0e763e2a05ccf6f044a3de436580091e4635c465d804705025a4c82281331f1641542d4806c802300243a880112c0203ac05c86bb2aaa0574b7b869d16be32ea05cc01100120c6c3a88557134a0d4c2a785570172031c965812900e657ccb0086cb00120c843a88f9d0e8e32eca1c842304ee520c35e8ae31b4e165c52780e72406506c01c80351ea9039e9c884d713fd02e606392cb025201ccaf9960100120c843a8921b017250e421194830d7a2b8c34d8a4f0446440492392111e9e48f205cd21b018e1b2c88092471f0a40243a391ff00923cbc01a90548023002418c831b0ea2039c99286bb0ee6167c23d96ef16be3de46da8f6f146e288411282451cbe004426284c3296a02e438b839f01e23e3caaa842c80231334b5084e509d238ac2598c871d6e0042122c40d1349039e004831b06421d442a7855702b2055c3b989a51b6a031c0738e5f05560d4c48c838f207604cc2618717073e321c0268245072209dc35e8921161a1f9a1c8c0c100e65a1a122c2451ef10e3e2a789191b6a397c07380c700123de419096a104890d7e06085970529091650d835f035a01b450d839b1ede38ac02482ef0fce51b413e824486bf38ac024818300da3d0c3f3833b1dad0d4e36d86df1b6d0aae0738cbb2d2640ec2618717073e5882122cedd2bf23e5a0f2d18d05e245ca004c1e50b36002210bcee7042e1cec7c4816922a5085e7c18169229905ae0fc9045065e3142076c21f2399039e34e9812814b039c664400980121de202bc60d0c89) (ReplayFast.packedGroup 6 0x44076c0ed05050046008946c8423001c077820d29ae0842184c22505524e7418443818962605a156c4b10a65044e09c8112841b001c18f80ef27ca19dc33780e1059a1de436589490f4e0f3c11282ad1a8626d413e82cb05521fb44058267129a04cc276820c8597106406342ad800e0c7c07793e5079e1e9c11289490ef21b2c33f82cd018a0ab413b824b049e0a3415480530fda202c1c0838d0596152c3ed859e871b1e9c33b866f09fe0f1c106835316750b2e16683cf10160e0406287a7044a0c7c043897d14065aa458683ed09fa370c09987551d0e14840c9899f05950e063d38a1b25920bbc9f18ed502d205b480b42ad800e0c7c07793e50ef20ab42cf856f08c211442d784fd13590ab6003831f01de4f9433f80e1055a0d9438384ff05ca212c1b9c025024d0d969448a02855b03bc0038211863e082e9f289ac81df03bc0e1c06b02fb535c0ef40ef8d0219dc33f866f000e0c7c07080872dee3a340ad8255058a03c407582e304ee1de43658db51ef23dbc1728a1b044a32ec20c8d43080a3d7c72f80c70bd61e4c31b83ed14aa1ce427a84e501de2904a0d40e1864a001a037c7052d5900262a58962800f01bc08e834b0ce219ec388800700121d44070817d0ee60c74045964b2e925b8cbb5947d1b5e055c10884a5016d05f6070806f0ce219ec38885cf0cd2174400387791f7a5b8cbb5807730010386190800880df0ab40e1800700121d44190806f1d82371c25484bd0ede1db474c882680df070c00380090ea24afc0be82ad06421d643b9876f26122d4c1f48df500ea07a4450820b00e60ff41fc83cd14ca0ea405b89ad094a049409081331d7613342cc84fd01c20d942b68cb90be6088c037848d0f220dcc9b081ad0f5617f47ae8abd1fca042439d8193122d0dce0998f9b141a059c72a91491f9a292c8954365816e18743ef92850ada16641b281ad08be3c9c5cd829909210d960fc8ac9208a14b467442ad80121d443bc82ad2dde001c15680090ef23c9403981c3000e00243a892bf07e60fa40be89ad024a13f4b1042d980f601e432642ad82fa001c00487512cc61de41908759016200941298fbd0dfe2014003817d0ef202cc05881c30ade3b0401480770a9615cc34d836d098e4a2414a41c382fa001c0048751257e0c8415687590ee61dbc7a4930906ca0dccb009023038601d403981e905b2082c09281330f2e01c4bb682251af60ea44ab88a11b9a3e745138e490e76402a0e1c009000e05f4156876f06ca0dccb0083210ea24afc056948b14b200941f386ff2d26049c55881c303910dce3a892bf13590d9600480070ea24afc190817d016602c403980250a550c5e7088294855b0024190817d000e1d4495f877920ba1d6401082ad0d3a4d9435d974f0bae5bbc1dd8e9d1b1a0eac3e480750b3e251427a85e70c950ab605980b100e600940908cba84f713a4b10417d800e00240be87790ede0c84b71807327661d44ba4831b104e4afc65d417d8012001c3a8831b06425bbcba4400b94461b4451d4007800e1c4400580090cf60c72097c5a91eea05a489f40e7a33e45040b48f768023004417782ed1e1a428c0b490b8802301341788f5922e605a48964007825e5804003800b00121d4419087790eb226b43b6876f1db600441269547051e1bfc164941f2fa61084c1c827b016e12ec2da80e715421b440be89ad009e098405f8d0e84f7002c4ac4011801204bcb00800b135a1d6400387510b3610642118aa1018e5c841098adf03be02dc008856d0ade1b44a0f8fe12b0605f66b991a5157a063c866412f800e002c004806b064202dc3bc875d0ede0f3c3d384a51b8604cc097824d2a8e4f7498486ff0e2605f413d84c70b3615b213dc06b07ee09ec4c98e6d167509ee1fb85e282fb1f1c01e856e825f0894005894900121d6403580b7061604bc0d6806d02fa26d402582ed04fa2a0c19e85210542207a0bed44b136104be39d8b3b289626d4176827d1625004637f831d0b3610642b680110add001e3b98006822f4a241fa4113825e04f48634103a67a167a076c0ed031e060c88c40eda17a05f485340e7984238bc85d404da17e3c440b490a8800f0134b00800b000e4a24072c3f503bd001e0269601001600243ac83210d961d442cf83c501ce19bc34d869d0dc61b7c18e86ff0e0e0b24156975d2fa6507c25d807900ca04a400380331e46108c7e24007801600243ac81ef12563e94111820b01ca24ac00380ec81cb031c7b08a1514820394ac48a8e800f24ac063800704f626b419d83350846263c08140ed818e26b42118a4106ca2b7a073c59f078a1aec0269601001600243ac83210ea231dc34183170226152c073838f2c261aec34182332c021b2c3728bdf28960e3406387150e720e042b5860b012a01cc08b8a2d09762b7c4958a41018e0a0c076810281cf167c004800b009a0f1435d87510d06044c2a59613062e31dcb00875906420dcc1c886e52896039c063838d0e2a1ce43058ade81cf167c1e286bb0d061b945ef944b018e039c11296130466580436585af148201cc08b8a2d097a12ecba6892b020728a45508f4b0732562408193231bba063ca1343738b3e0024005804d078a1aec3a8868302260c5c63b875906420e441b9871a872358041c7c2731ebd0dce2cf83c50dca2f7ca25837301cf))) (q (ReplayFast.packedGroup 6 0x34003831f27ca0fbc3658325023a00ec1a586710e1e19ec38887090b9e17440438a9112c2106475489e905262f0400482e11ad62bbc47f81ad0e3900266b88f791b6a286c82a4003876a0d42000c0e10006008403780010e9e00242b684bb0e9a1de42ba89bf10221144b178d8f12cd00263a687790cd626fc22897970bae58bc27e8cba800301bc003800305ba0004043808f00121c543b696ef0ef101be01080e100de1d3c2b78e351c0e3a540c981691b46554c6c2406f8042001c00182e105ba000418f80e1010e023c004856f070215cc2a684bb000e021c38a94d701de1db43bc89a5251224ac3b687790d9601bc36f8fa5013603b40638007059a276407389ad0846044c51481ad14b65a3c39d82ef2199039e073812f02071cec8d2409b8136040c1f682828207031c4ec81132722085a04dc04914a22684199804c811f00840be800280730cd41978bd88043001c18f800329ae4f9423a8cba800700e400180210e9a0004047876f104d00e6010874d000603840478773079a58bc0008007063e021c04d976d0ede408c1f38f49052608946bd8039099228844ab816b037a12940e4903905b613d44ef403981c2000cb178021000e1d3404d876d0071026e010874d0006001c18f8087110e1db4171408f80420384001962f2e9202cc05880252d7a01cc09189ac80df26fc081402181c2000cb178001000e0c7c04387790042299403783e907fa0fe4047856d0b3e11ec13d95e0811f0ea49f287792716001c04382cd0e9e152c461936302061b6c35b8ebd178226b40d684ff09fa13b42fe8f5d234e3d6c38a81331d7600dcb47930b0e7639ea037d3e5000e021c2b78573016602c43a7854b00524a2403b8103052a1a6cb1440218ef20004010905f000e0384001962f063e221c0788cba8043000407080032c5e001c3bc938b063e5d2405980b12e1a5db404780210b3e588427e81de804335ec2af96b92d56120c75e8f15207240da001c001000e0c7c00180210ef21dbc3b6806f013615b40e0828f03ae013c38982e5037e02fc23f41d7800e0c7c00180210382026c2b780010ef21dbc3b6806f009e1d34043871505860b141de868307ee02fc4cc41c1800e0384000831f00064f9401087790ede1db4037809b0ade15b43d3874d1292021c17383f70d4206f42528dc3098e33d438981fb05c906f6a5c8bee81370084a4c406fa7ca1d34043806f0ade15b404d89ad00a213dc07a89c70e2a0b0c4cb406f8e9a4f942cc8039940626b2010c00700060384010870d0e9e26fc2b7856d10225d3c1728369097e4b8499b40218ee61b2c003831f00064f944a4800101c2021c16687a7079e089401c854d00422694063806f04ee1af414782a90d061fb434d86df25c22cec58682e50e0e06f4b548352837b202c3d3822514364b2415382ef27c6108c80f406f800e06f41b2870709fe01bc17241bd8f4e252450d96ef25121dc41e782250d96040c34d86df16760e6c39d8dc306be192401381eb055500e6b77856e8043001c18f800327ca0004043854b0a9a2694010836509fe040c34e849b0ae63cec4e284c68043001c18f820b00070004003831f01c2021c035815f0f5a000c3bc876d0b320b8c9a1815b012232ea001c06b1ede000c0af85570f5a00b40038087059a1dcc4d280c7004200e4048815b0fca0b8c172859700df040c39c86670d361b7c21192e10c2d00e63658db51ef24e2c6b8828112460c22001c94d2d4204ca000c6770cfe19bc003831f01c2021c000962f1e92522cc01807300060b741708535007200241fc87150bee1db403a80770d021de47af864b0c16250a01cc6810cfe19bc1ff803900de1db425596ac80df1a0433b867f2a12167a01cc6810cfe157cb5c806e80070384000948b00e6018c33f866f0cee5a8c0038039000606f40e082c5024107063b6867f010e0b9438a81c10a9611fc2b640038072000c0708001000e19dc33f866f30060fe4a45806300ea01dc7a4962f2d461a0418f80870ef23d7c0eb82e50bee1c4c16189e70c9609541a4860f0519075e34086770cfe19bc79088e7051900e600180e10002522c039867f000e0c7c0438039037a1db4bf141bd81c2000400180efac5e26b201cc66f0cee19fc7a4868130060ffca45806300ee58bcb518007010e10b44d387e509ea167c96396b90fea0dbc44a877880070384000948b00ea19dc33f866f1e9258bcb518007063e021c746815b04aa0b8c3408677051a50bc30889428003001c18f8003000a000433f94d705ba021c3b687150012077a002c6770cfe19bc77d4003800e0c7c0708001000a4f944a4875d04660b341e780390f4e08940778d43059626d4025827d05da2fbc2528dc30266099c404880d101e1f443fb87ef03fe081419e82a3000606f435588010d1a1e3439d8817073256f2077c007063e000400293e500721e9c3b6867f010e075c07a96a91b8613dc4e38127024225f430a807b0ade15b494280ee83af001c18f800104160012077d45119e900e63b98000800b19dc3378007010e01ac3b68dc4800319fc003831f01c203bc9f2820d05ba0b841088d430ef20b2c00380870702002438a94d714523d2c00382cd0832108c08b8aa100221ce41cc8039006a000400284d70bf23d340eb8f0b0f3a3d42008ca4115be2a8451483991e96) (q (ReplayFast.packedGroup 6 0x17442e7805d298e51cc76880672942026cb6a8001026102e602e805f0ba21c2457385cf0172019c7198ec30b4a000476640b98172017476840b980ba04741a580b9152236ba05cca9100be1c2402e8ae72c7239840b485d10b9e174c7198ec31d720dc409d80b92d8a1f642668e570382276a05cc05d023a017c0fc8e331d8604ec75680b90a4a217c40996ba8173017c0fc870900ba2b9c674811d0b9e338c1a78e331d8604ec756837707aa360c722846326e24fdc66b400d9ab2002402a805300a201742e88ed11cae3ab4722800c80bf017c2e1805d00be38cc2dc8ecd2cc235e40c28de080bf1ddc02f409b80ba393c10180b880bf017c384805d15ce1c0c387809b0b760374b8a896081bb017476685d10b9e19147688ec30e061c3c2818ead09a636a204dc05f00ba17442e786451da21c24573811d069636bc24985c501ba026c2c8805d0e061c4438485d10df60d1c03b807b00fa05ac07f820c81bb1c2402e8ae7027d026e02e85d10b9e191476887030e1e1424722966480bf17442e786450e120174573811d1d863b446de849500bd017602e809b01ba002402a805300a21c0c38785cf0ba214340e38de5140a282450586212d0229ba06ec001013719c402e804f0cf201542db843280bb039404d80ed00ba1c0c33885cf0cd2175407386e70f5e03bc06e82e1023e07bc4b08ea90225037604d805d0cd219c407280ed01ce1b9c3d780dd023a0d2c33d85cf04ea2bbc1fa86790e1e15844c580e90312062c6ce40e99da63a0c39d8ec681cb037404d80ed00ba19e43878a91137a15bc074856081bb017404d87110df61c3c07687032c2a20f45c580dd0ce219a407286e702c9039607681170137175407285cf025e07bc18f809b01fe08ac33d8671051e03b402e80e70ee617fc33486e701ba03ea097c09b01ca03fc115867b0ce20a3c076805d01ce1dcc33486e701ba0c842ff80fb9b824ea42c0832881cb19a4338809b00ba03b407386e701ba19ec388827505ca03ec7de80e51cc5039e381867102c9037606e816681372a44076805d0cf21c3c04d89bd0ade15cc2b08fa301ca0ec43fd822f01f5026ea378711025e026cb7182e5037d026e09780ed0ba2173c3228773152219c433d82570642026c7d183b10ff608b4147967514a5026e07385d10b9e19143658a9101da017408e803b0e1e112c2318a1b2a261c7404d826505ea384a097c5cf0baa04ba0b3c0ed00ba0fcc6bb8fcf0add044e33486710dce1b2c08e803b069619e433d86fb04ae0c94b0081d907de58fc4ee93231cba060c6e840fb8cf61c4433481d681db000402ec5c10b7e017202fc5cf0ba233b402f40e1899a1e4202fc5cf0ba2322202ec05f29ae017c02e85b70b423a5c3ba80e101d3262c52940e18bfe1c3c3818507137a05a438886fb107a15c42468e1b1baa03b407085890b0e27ea070c0e107de047401d835d01da1e4439d936c80bf01744de85b70cf21c3c7d185710ac2017c2428a5280bf1c3c38185070ce219e433d87110e1217442ea86fb14a610a41a3807700fa39c4a1c405d80ba58542db80e903f616dc10283cd0e1e1c0c28380e101ce127c0b485a1023a00ec33887110e1217442e986fb28125b141a3807d2c76026c3da8dab1bb6389a02ecfa30b6e1684381870f0e221bec07d8463107a15c41e68e9700be188cb17825701ce59d413b849f023a0d2c02e8447209a2114151405f88c6173c2ea805f01fe2bcc03c866080bf127c073805f008e044a02fc16702d2047401d805f106a04741a5904d00b903ee07d82110aca16dc529962f0642057a108c5b7040b5adc52940fb828a16dc38787030a0e1c4407d84410409083633d85cf0cd209d4a3288ac841739a472b827f1b410816091861a83f7173c2ea826f0391075e1728ffe83930b840f740ff823a0d2c381870f0e12173c2ea86fb26fa03fa0e0c21b0432396a0dfc67b0e223ef20dec5630aca597a073c0e71c7e087c72040e19bbe03820b5c11d069619e43848ae72f76374a077c0ef1c1e38b20b4c11d07260e5475a4167acee59e2098cecd1d72169c719412f84de1e4a08bc0e90e0619c433c870f0ba2174c28396c50851044e6c88d9502ce362a077c13d0276385a076ce371c1205a46c340e79c7e396a072c6790baa174c0ac87e081c338b40988dca8137012c0248dce811f01a4031846680df03c4443406783f237ba010c01f00ca0442008c0292d8900362fd8a0a801301a403387fa8003001c00487790022000418f800d0b3213b40af94d7171d00460108009000e0c7c19280010ef216742cd815f00de2e3c170815f0b9e1744322811d0696023cb178aef06ba37540088d48811f057c30d406f8b9e1744322811d0696192429989d10962077a010c4190012001c18f87790b363862008c5a91b1237f2004c009000e0c7c19280010e12165c0af801109da13f45c7813f15ce045cb178a651bad004600080070012165c18f815f064a1c441398ea705ca3864b1780e4801300040038009001b57ec192811d06961c4433485d505ca24ecb4e94ec801300043b9800707de167c192811d007619c438886690ba2174c166800926e209cc75386e705ca544cb6282ad1bae58bc00840098002001c18f83250ce21c4433485d10ba6002475386e705ca5b1423a8dd68013000438187730b3e) (ReplayFast.packedGroup 6 0x2d340ea8b3e837f012c9148a6c82ff05fc567419194fa3bcc24a873b20cd05fe56d81d51525014e06f85b70b4215c40c88483037e071c0bf814703965d240b48f1f00a61d5a0e5ce8d032605a4542833906663c7c0488bd317a2056ca1e80f117b64124b0141c7838207240b481c72e9107263ae8e24838f5adc0379049078212dcb0186d10016314c680921c8383047c07d41bf8ae220b418f814706425d240b48339037e4bec5c08bff154e2fc408380a31e06062c77741bf82d2014e3908133018e234c3dc88c924b60ce43568fa50ec2062c9738a4502e63b7c77386d111c6014a0c9d6b704060a3403a87b082ff03ec0bf85612d6e19d4a8b41918ae2064c0df8191025a0ce41998bd517a24c1c4d541918ae21d3c0c841bf863e20b40a3832101762b040b48339037a30345c08bff0b12041c53841bd86721c8435692fb28d6234c2c4818b0f722a6c92c8be683271c843ae85710e9e064c0c88e251d1506462c58f1f0b12064409741938ae220b418f8167828e0c84ba4816702d102ee0598075017506460b496b700de044a0bfce6701f505d6113961a81f71dc407d8b3a82d70f14bfa4169848a187a097c009025d058e0748ec8826306740c590c481f71b441e740df8ae2037c2db80fb027e120c28385050e6e0e94326926500f2564a07dc00901be16dc2b8811502620c7c0b180eb000a00b407d815a82c704fc0264115822a59342458c608263229ca5687df2b0606f205ccf4101723ec452f90a8809b3d047d88a5f0316013208bc5030a0a1cdc16c93b281bf15c406f858d022e120c94481310e0e0b142758507074a048403c95b70c9904c604388eb05ca04c443885e50c9a5d8c03d94468263189c4388644823f5adc08941178ae2037c2c68117064e4a241be888b0c8a193431d80792766412208bc58d105a0c6418d85530b1a20b40ac837d0786222c0c887e10c8a62ac32681dd0395037e2d085b70eea045c2b8831f064a047cba49343028a037c5f7883f1de205bc07740df80125d2401685710aa6021c30e874f0262037c04887e525861ce4302860b0851037e52680de826304c40b48c9682631c840bf931101de236c2c4878325f6162a06fc0092c12037c14680f712aa1824c4c411f801204cc3a78113257e29547648dc30ee21e9c1e78949018e062c1cc8225032e447478d8deb07aa26ec3da40df85ca23ac06f828d00fe255431c92e081775adc05880b3051a009c05d4117801215c408f874f2686045c5f78ef102de034c9498339025f2de495f80ee822f15c43a78553028e18740b1832702d6325c3ab88cf109a05d408b812f026105d63ab88d30f72232495088cf109a051c30e809d2d6e080c136817500e2064c8028c5b1a5230020b5c009064e15c42a981470e9e045c0bf81312d6e35b421541638ae2154c0a3861d06420c6cba48163032205aa0c9c107301d034e069905282c706440b3803f02c603ba0c8c6c908520984147412f825e0cbc62d92ab18d105fe356833b066638c458f86890b12583a098c03f0c3e421407786cf02fe04c4c088c5a82ff16240968c6706622d2a0b5c16924d62bfc66480ff01463bfa0b4c75711a2233c43a884d025e22c45618acf10422b6a0b3cac10d5a0cec0b38b3d16962c1c5978a89020e16240518f0282cf0cec3ab960f11a6062c2c487b902e22ccc0838b0082c716240968b4b05322b62097c12f167d04e6baf8ba2826303fc3a593f30dd22cfc5848ff5169904be9558b4c825b614497d411f8ae231843bd80e91e82252408ec18b1f61045e364898504860a3c3ec84288227044c08b81970316067c7e34117822621e489381931fd1044e08981171ce6446a08bc17f03123f2a089c879234503febc78cfe81f70244076d23b01d903be81a8f7a81d35adc074818c81db1be46ad40e9824a590c09340e7889e2bc2072c5271b91038e74f869881bb03dc37040ab815608c205cc17f0321026e1128d9280cf15fca61405f8e423e3202ed31327be4d62029c96912c9011639382f8801b355c490400980ba38cc033805f0e120174006802115ce071c266800900aa3aa402883ef00a6011402e811d0076378472b8ead1da204b410e833f0bf60dec3c0400d80ce0194034805f00ba2b7429e800c80cf02e402f805d023a0d2c7198067091a2b7404d83cd1b5e351c6b596151c0a3944266805d023a35e44178eac8137017471980dd01ca017406e811d0172019c56e814301363b441cb8e3306e2017c01d85cf0baa39a472580e31cfe04e407380750456058c72b86cb00964c8c12b81c881cf017456e85cf0baa0b840f640e580ba3a24b5b8d2681c7017408e834b25ee083206ec05d0172019c56e848d00ba3ae40a1809b1c66017c08e80dd026258b475680e307aa2e446c140e3823a0cfc02e8eb91da20e5c1b885cf0ba232f41ac881d1082111206ec05d1da219c433486e71a91026e02e8e3306e204741a585cf0ba21914a3783b128e61b2c4a08215045e39fc09c80dd1382026a06ec05d023a0e2c1c98ead1d7258b420a8d791c45026e02e8e57009639a408e803b2646506c12b94652aa6082a033c05d1c660dc405c805f023a0d2c29994a1298e133404d807f075a36bc033409b823a0174a398ed1072e00ec2e885d50252050c0a08dbd1cfe3784071822910ee0bc46cd406780be))))) (q (q (q (ReplayFast.packedGroup 6 0xb5c16a861d026e07343f88ae52042553c12d83d90fce5e42021c48d0b42099c11e814b041a4bec02188c9195e4d1c4c3426782960d2c34a94f504ce161c93188d110765514051826d86422bf2133c34b029653d42c2869525f6234441d95450b4212340a5820d25f6234441d88730146099cadb83210146012c57c426786422b6a132c6d12189048e0a5814918e502c6ba480b08007161c00140b3a90e498a058d6b7016202cc0c6802500e6048a029c77700a5098669285851a8103960a580e484175a0c68b40e58a8a1d8c1da8cac8177305c69f404ba5f6233c42688d110ea1a24a1192291a965e1cbec804b043210fc105405380a6158c05d80e51a7a33141da82550eea359a12ac14b0b0e54d2072c0bb00a6158c0728cb304861dd469f4245a7ce2fba121c69524c6232492d80b72a5a1624681847b2b6e25ac69b40e58eea02ec02985b701ca08f666382398b0e489a072c14b076a498c45b88cf1192234c37586f308e61ff4401934725421ee4a3d85451a462fbc9f38c9104720394a6b93cf010e1c5c1908bcd25fe256c16a40e581ca03f40b8423983160614a9e8c80843f161c02e4211a5f6233c42687450d5618941749228837f1c8c06f40bb80a6158c2d085b70eea06fc05d8d411d56084423d821d98320ce4b0888dd109a0764adb8d3883b31894b9281d88423064cc5088dd100634143908c1902360ce4a9e81d9863e2eca05dc1d908f612340a58061199202ec0af95b71872324c6b285c90d5618940d78aff04222f3c1e993e68423021ca5693cf0c8a535c4724061899a1ab42c387213142237c46e88db112221d4426932b0a8a19541da89cf139656dc0308cc081774f54664847b187201145bb831f179e0bfc1908aff0176028c79b909b1ed5011653f8cc914f6052c19a80452b6e3592022c6af076a1a2c2e4862531522234449888f11224cac44c8807114a22fcbbf8239047a5e1c36986f308f211dc3be829b053a10e4022878a83b3052c1088d25199207642c2815f229645441ea80e91e5908462c38f0f314232b446d83b50f1107660a58d25130e21ac42688030e4a11cc2c293d51872076408d8375043a35941088b77063e1b0c5e79725055e0bfc30e82fb03e6185a108cd251872046c39283352a7a084210ec5c92a46084618f8bce837f014c0df821d0d121dd42db856325f623249508211043e08c635686ed26922f5a115c98d18c5087e3ba821e84234bec46987b91192496c467884d0ffa2344448847b0ac608449a496113142062c0cb817101fa4f3c37b850306ea56e4113d5b7182908762b192fb1192496c10e89ab2692300a10ed2fb11924a843ba8563043a087e63a93e71835087697d88cf109a1ff4108cc1b063e2ed4157972505fe5cd430e82d51cf234d20fdc5891fbe51da0dfc0530ac616dc2d0877503f611ec246814b041a4bec464934700860ed40df854502be044cb5b894b0316447489083d51e35010e97d88cf109a234443a84cd0d12275c4e995b719861aac312942324525e1cbec80430da5082e09e903c837f052c97d88d30f7223249a383b50a8a06fc08996b70416252a0dfc77527aa07ec18f8a63264a052c97d88c9268e0ed42a2820d08f61dd40df832101760934adb86c9043a062c108421d851e25749bf803101d605a20dfc14b116e11dc23c86f30dde4bec4649347076a1514106847b037e062cadb8211a5f6234c3dc88cf064205cc0518aa920822be20dfc47b099a12342d095b725f6234441d8873076a233c426880310ea232434481bf042230cc58c92292f0e09e444b42119122011410886af31521d245e48239047a5c944788013073a085e431852484232c247f88b70841b161c74241fb82964bec46488d3268e4a843dc947b130e32bc9c281fb02be31a445e820b83164474a33912083f722dc37992fb119e21343fe831f175a303cb9282ff2e6a187416a8e791a3107666928c3908e6138c4c341d781d655520e5ce532f19064e2c38af682b32ff47788c5681bf1aacc51405381be014c2db813f0ae21d3c0c980eb2c9a05647da83c10e76071e0e390eb031206147df41c7a01a470a0c9c009031a4afc02641598122227a029c57100a61dd40ac831f18f216c40c8c72117de20fc778816f2a02311a0acc5710eea014c2db8bef1de205bc0ac80ef06723dc44ad8bcc82b35adc08981472e920c845828e8d0325014e02980df0b6e1dd40ac831f192e52940e0814703ae05a40c880f102b6024419292fb156a234c05187b902e6062c0c38eea83230c9497d8ab511a6028c3dc81730316060c78b41598ae207042a8855302b2082c0b4817f192e24a4adb8fa5064e031c12b819082ff07040b481d924d605fc31295b703b905fe97d88cf109a2344448815703f654ac09081dd00e61aac91b85011ed905662b881c10aa615443a79343041605a410281d924d618ac31292fb11a2233c3ee88470ffa07740ac83270396090c3618981185a2f0c55d8cf282b30564190817f041a071c8cd88fd0fc1083619a954f17e5082eba4832103ad08167be81fb9e3206740c191ca83bb2f240838cf883b329c40c58a46832304cc52a868925f606fc468887503b23da4bc3819119f10766b0d92e703163aba0ebd6b700de002e1e084b700161b446808b028397071c1978b9318d2075462d41c79612) (ReplayFast.packedGroup 6 0x8e43ab88c924b61d4407d85a10b9a0eec07f831f049a4ab436488530de2209c5319409017e1a841fb837f0062189c32281ef05923e94495831d09f259344188199044601140638a2b272103fe3908c8b16aa4d2458840fb8eee1d5c464925b2a4a62845f740e981761a2411840a5814a000c2b4809f192e15946a0814b0eee359c2b48cff0aca350461c8727063e2f3c17f82af16b622e4bec97252bca3592052c0030ad2027c2b287770eae234443a80a519c234fc3448a33145e0f342d085cd1a761aac312942324525e1c369851f01d1029600180a5013d03a610c851d02a502962b487770eae23249a3814b014a5d941dc83b70caa233c42385df08da213446893a10aca4f541e685cd01f603a453c8d6325262f34a8d8499093a0accc4b82b50a3a0d6a074c8c9268e5d941db865b0caa543423688d110ea22441e680e900be2f242f68c3281f715a43bb80fb063e31e207dc5cd0ad21ddc3ab88c9268e052c0529765076e196c32a950d11a221d444883cd063e4fc4074c625284606fcbc386d301ae208a052c3cd0b4227cc4fb8cfd0d124bec46888cf10ea21342e68cf90d561894a1192292fb25e1c3698399027a086c0a9409f800616dc2d0856527aa15a43bb809f014a03a466f8d051a7a11ac289872b0b1262844c48ec501fe2372074c14b01d2348412a865b253503a60a586ad1e1e1c841a18cd2814b08e40528cdd18aa340a052c0fb26921624601409fa7aa03a404f8ce11a0e34fc289872525f6233c423884d29ba075495595b506962ed430e94ef1a69027e04f8cfd1a46543c61b409f82964bec46788c9108e21349a3898719aa11b404f849709320d2c0838bad014a56d439e81051a31027e97d88c9268e052c4c3809f014b1c9c607409f82964bec4649347130e335428e976507720edc32f865b08da286450e80a511a61ee4468887511221f749d088cf079a22bc04f815f18d25fb415e82bb03161df489081731082403a04fc00919aa147428f8a19143a0f340888b4d013e2b6c99986c11a3e303a04fc68911620a6413186330dae027c3da411180120eec378831f0d4204e41678d1881ff34cc423884d05a21a84c068087176503ee97d88c924b66282074c0ff1a8234942f48c3881cb052c10640a5829654344c38cd480c31ab43588d6080a70cacbf840038eea000a026c19d217901161028169033a062c1328af480071ddc0014029805200bc1e48646802724a451240038b6e01140298013000616c42b880e92d7e10ac63096b7091652041a2807b022203ea022c053002616dc00196bf0ae220b42a98157009a011428281bd024101162b8882d0aa60c2cb5f834b008a0c7c0308cfb02de2f2cbd788fa80c315c441685710aa65afc2148f6d0d921b0403a926d02cd01361138570808b359c67f8d2529ba214446092ab0c4a10a43608d64800712342b184bb094e01140af81230b6e03940268721014a3aac78f8002809b13340af85a11ace29ec53f95b70382044c93696b7042a04cc0638dc3207a3ff2022c5b7009a129c25d856300c2039402281170b0e087208bc11f1d91011600480e50ea24f5461c8d41008a2ddc126831d0642070408984eb0bc6107a072c0b102c501362db85630b420134030cd3d198a359c1da8254809b051c253848d0696013407280610439039661c8cc91a821a2c18f8321179e2bfc17f80a32a8a20e4adb884d2fb23592058c19304c101363a884bb06964d0c18f832101622b040728193009a04ba072cc39179e098417f8f70809b0ce460c8bf1154e0ed407280a3106d010e69f85851a45004e02980430b6e045c0098571009a064463c404d802615c4074874f027e4a24026413f8ae203a421285e7038103a6b5f8553005a0dac02cc0771ed9004e24685630972004c02c8239048632ca02cc15f0b4203a426681c102260164b5b8b0d1dda370c7648ffd129204cc063903d0b0e0ccc4cd40e982be03a2009c15f0696168409f8d3f14f2331c53a8c91029622dc34a94f525f21bcc239847908ee2344469945902a220ec3dc818b047e0904b7581712246004c09b8399042d04fe0af834b0b4203a426681c10226187402c96b71b022c347768dc31d923ff44a487a70266031c1e7903d073214940cb818b0d9a28cc4eb89b710ca37a48159113035e1f340ed40e99b7e013600480e902c6370c7fe80fb0732016497d804d129204cc3d380c7079e234c093819703161ee401580f502e640ac88983c704ba0b4c1ab89b4822f12ec09f8117031a5adc0264117805a564c03d836a8087014c18580430ac65afc2db882d044e045c0b7817f03ba14149d9807317de080c19c80ee83bb0c2c0b7882d02ae1d440938bef067204ba0bfccfd198e498c46787fd190a2fba08bc5530ac65afc08b817f0a0a4ecc0dec0731ed905fe97d88c924b61a240a39611064206f208bc1570aa615442b196bf03ba141408b93b300e6080c18f817e83bb5afc1a5831f25f6233c3fe8847024e077466a8c0f15762eb20eed4dd18022e8c214811b04220bfc36081dd2035089e18f8114808716842b884a70b6e010c1138cb3196a4d245f44227894e089c1218d3e844f498c464925b091a08f44d5889d12ea300c0258226847b498c467884d0ffa23443ee883b27420d2cab28d35063e2ed460d8a2f14660abc17f88f12e4a)) (q (ReplayFast.packedGroup 6 0x89411486d480270724009424183b606ba07ac0f509e652ea11fc53114c63f820ebc54f03ad07163609337014a4cc40e2423d8a2a3542118d26910ad089e08d81f081eb03d497e422183f2003210ec433132610a2006c00d044233aa006c21d19ae161c0068b3706761ad43b388db265651ec674421d801a2cdc19d933519d25184113400d84622e74674823f1932498c464925b0ae608f41108ceb043a314412686c9251a04bc66689ab19ce3c8c08f869b2aa62b24671800d0c2508fe11e8ce9044233ac10e8c51049a076467392fb1192496c44e8bf8847b33a41108ceb043a3144126875119ae052c2c38e8529ea339c08b8c98844308c4674877319ce08845fc4231843a0c7c628421d84622b2410e8325173908c65fc9335046e5cfc674421d99d208c499a92f91192496c10e8ceb0666089a10ed33525f2232495088cf100661fc59b8231047a0874564423db0da33342a381f310fe2fe2118c2b1266a335c0aa8ce928b20cac5fc4227a6723394445891119990886110943725f508860fc8de7000e0bfcae197d919c907ae6568221195e1dd40f5422383e63f52110c1eb04421ddc6554221a6922f9a10dc0030b8907ae65381eb194a15bc0a5857b0436057c00091588437329c0f58ca50af615bc0d691c704070c7c00341eb994e32b40f5821b04062344464889124b6088465796cb17cd088665680070ee6570c6558ca90c4a1c8c35580df1fde33c210ec2b1046e200210dc321187a32b43ab88c925424f9c5f341eb995a2f9c18f980b187906fe19b872d30cd06a62c08333052e0c3446488db250105e6437878710b658c42d6817926b9058653392cb0bdd032e9a792a30ad2113c3bb80cb2f3210041a581610eea08fc0d48575037e2d445aa85c716b106fe11c8b6b14d62dd20d4d2a32476171425a806b1cbe50e43ef8db512321b4410d4161889e15a4065840106961ddc9a783cd16d22dcc10e8939126a16843ba8b770e4218acad395650d5a4e845db977b117e0e6414f82a10e7e04f43da40cb8eee4d3c951844f0b420f343ba823f2cea06a42ba80cb16d224d45ab893916e62ddc5a582270d0e1ab4c4f862b191a145c28c88df274221d42ee86d30daa088442487b4819708fc0df85a10eea59d40d485b90aea4a8c9a78777047a15a422783cd01961d7c7928251048e01d406187df03d6058210dcb5516ea176c5a441618696091c18d831f0462088c6c08161043635ec099976d07361ed43688930843757ec4d640cb847e06fc3ba9675035216e4951823d0ad2032c4b884c312ee0c72065c23f037e16843ba9675035216e4951934f0eee08f43a88569091a113c1e6834b07f64b3c322821b019636045a840cba392404c92792531b0204ec06588610bb62daa11fc569089e164429385c483534d3c2b4844f07760bf4217923b25a619cc33b81a92ef1086e10d86210c562db211ecb2116522cac2ed8b1e84633a445b5950316cd089e5b48b7313122dda10dd04316cd06fe9a792a30ad2113c1dd821b0eee2da45b982270b2a27d4637967506ea10041a59565110221540df95c316dd089e1858b5716e62ddc0aa86ad1c6221a440d87d70e5253c210ec44f077635d4544421b843a086c1188777044d08c610e821b06164d3c9518569089e08c45b58155047a2a2c562815f069636048a786d1226908f60aa830b00260c52118c21b02aa0ccc10d858724ed089e1858b751c76161c43e421da69e15a422783bb0d8a16544fa84292cea0dd4bcc8d7508021174342834b043a08dc113973f1629089e48388d127422244ab281bf2b862d9210eca8714d622b210dc21b25462d649a78b510d1e08745aa86bb077615a422e96752f0a16445a0872b0aea0ccca7c421d8d5a1bb210dd34f25462d442b4844f077627d4b3a840108ba0d2c5358b548433092478042178b66000a10ad5fd08561b04466411d999e5c2ca0440438086161c2c48d0281733d0408e80b881c7121c10480e2841b048c20793ec840b0e14a429315085619b4039809484074a0c55c41f18e4e54f20f7d003189d06c630e862526d500a60168028800717040014009801206c20eec00903e10016004800483b700246db41d980120a220e0c0091e9106f600489a48367002477b41af801262620d5c009036506a60048a42833300246d94193801225f20c8c009121105fe00488a282cf0024173416380121bc20abc0090f35054e004831282a30024be9413f801231da09cc0092ded04be004952082470024b9d411f80124b4208bc0092ddd04460048664820f002420d410580120b8a07fc009083d03ee004953881eb002407a40e980124afa06bc00925ad02560048094817f002497440a580121a0a04fc0090e29000e3ba8002808b05b47754003814a000c05f8045013e15942e687771d5634f469c80d711ba21340ec8c1881af34f439093110672306205fc0a50b0e052c022809f099a000c2b283cd0b42035c0af8591224e455c8a88777035206ac05f88db2656543443040bf8b0e173405f40d7814a011404f80030ad21ddc2c3814b079a16842e6831f017e237c46e88db10ea2134995886d2a1a151437589ef13d633dc5d08cfb0caa5f6431297872b520c14183873d01ae5dca05fd37331423582022c0a5000615943bb823901d2002400185650ad2027c05285b70eee) (q (ReplayFast.packedGroup 6 0x7bc108822b18ce1dcc28a8c8f001e10ec6338be1079a49244768125050d08ae0f78904842307bc0dc80cb0afe2414633420584c631920f7c0cb03de1dcc64741ef8b3606e421d80cb11ea31ca0dcc77518fa032e3ba80cb316e1dcc0dc843b24c6352c4698c630f0e570c2ba93888373032c55641b782de31c2065c7730eea032c2ba857f2b8631ec5ec821118c5032e3ba82510d8e1c9434a926311a2234c44888750f0e0f7463d8c6b0b360f14ae1802118c5012e0258b1f01962c8c28a857f035a268c59440cb81961ddc59340cb80962ca458f81fb03dd012e59484cd03722c9c344804b1646032c58e875b0f9e233c42681b716561c84132939a836f06e459380cb163a012c3e78c6303531afc3a687370b3a0e1400a85ab262a09fc10240cb80962c8c0dc8b270d1211ec0658b2125f2234446788c91122213492d8ecb165616740d485ab1ce906a639a859d0b5608aa065c0cb1636159c94640cb80962c8c0dc8b270876352c0d4404b836e2c742d081b9164e133448980cb1636012c1008c62819706dc0658b1c836f07bc0dc8b270d124be4464925b036e58420f7c775165506e60dc8777164506e60dc8773165506e60dc8239164106e6a7f888b04aa318a0dbcb0b036e318c82088cf25f62ca20dbc1b71642342449341b7924e12343ba9045104a1b14b5e8b1f0aee06dc631873309b621ac43d947f130d06de2469045242637ca0d4c88b18c5054e7bc8d71033e17ba08fc153023e32520a9c1532d7a328a08fc1531946328408f86890e4a13343ba800d0a36508c97d95d5193a233c30e873310b22134180986b037206da0a9cbe5023e0ce4b0888db0f064bec650411f993e1ddc9b48ca3206600340a98c9d19424da4651858126e6236c3c1932b023e51ec0df411f993e4a0c08f8ab682a7327c0a981a90eee00320d4c77319462e540d481ef165906a665081a9187609345f29355055e0bfc19c96cb03e6237440182f683df1dcc65185812a3a236c3c187571941054e64f8ca102a630ec3b990311945054e14c81ef0e6e021c1608153037e0444234953e85331dcc6518c9517ca06d461d82990d2e0c8c55b42998672162439294f883df1dcc65141bf83de06fc6708cdf0ee60aac66e41ef853a06fe0f7829b166a0a64670832119be2b1c34b81bf17ed0a6614d8b350eea0c7c1908cdf158e1dcc66e86af0532001c1a695c319b50a9e40187c08537337c14d8ce1054e0c8456384df0536338494188cf10b221343ba81b6854f0c7c14d8ce10e6a164c00394e485372fdc14d8cdd0672630c66f429b8642337c56386972e7215d43bb829a836f003466585410e4a15fc0db861d0c4a0a9a155d6bd0d124be4467884d10b2003466585410e4a15fc0db94230c3a0a9e66d830117ee0dd44d9429f8672538a14ec77519c10a6e006856d035a16048e342978b2200561c28014819b03348c480cf1e890a0e33b866f01b6025213cc5b70b8216fc10d42739176039a104c5331df9007600e820884cf00741334217803a085a10dc01d0435086600e8218805300740144003803a000a138c01d04e107fe00e864283ef00744cb417f803a05fa0f2c01d03ed00f600e803c8393007441641bb803a20520c8c01d06c1053600e87fe827b00743f2411d803a0ef206fc01d08fd02be00e864680630074018407f803a01fa047ca3123f901a603489af03c901a653490be80cb28c4900406380c6488c2d4921c80c716940a64055803a12ec085899480a3021c3a68735032203ec2b6404f8d124be4467884d11a221d444885c90d56189491494230e465e1cbec802103921b4c09e83b32e1e22143e88279037607fa010c6ab0c4a037cae286d2803f46241399182803b00740278051135a0a5c9e2401d803a007c74f8283009e0144047818d278a14c401080692df60a7200ec01f00aa018c00e811d015e0a9c95180210539007e02a804f00a2007c00e80650d220a7a032c055127a013cb7e805100ca1414141829b1426287c2c389fd0df204bc505891f06765a4450b429b80ca01540278051038e3ecc26984d503123eea034c051009e388a032c06300aa007414d82a70a62047403280690a790a9e00f801d009e014414fc15d03190a6e141806300aa013c0348cb719610a0e14193c50536015402786bb078a10ca14ec04f00a227840e5816d2be10a6e14182978a9e013c0288cba851b470c7839098851306147ee4283809e01440c68777000109f6273948d0986140c38b839e845b1cbc47c420981ee18c40ad4141a18206240c28fb8802b00543bb827c802b54ac1d89337045a1cdc36097e70412515c0a0807f002a10ac05e85aa802b0824a2b81412a565c4c39b86c12fce0ec499b822d00fe116c00a95291b4a1c5c07a4209aa5611ecb8984870e164cdc39b86c12fce01cc14184290f7e0824144428b8e4e3be2144c4290cda02542154283aa561b9413fc70b0dfa54ac99b86c12b0623b41dd86a10866029414581c484fb54ac1d89337045a1cdc36097e704025024297952908aa01fc214842b243219b405e85ab00b61bf42fb421da58e0872139c5a71f59099e04387e5013d099630e8b2484c705bc2bb8c7084c31a84ba9425ba58e0fac70e42558b024dca128cfe319dd09260a58986848f46bc803818121f1090e5118c5914ed08a636493088393) (ReplayFast.packedGroup 6 0x3b220bdc19d1e1103f697d88cf10b2019a071d3430ef63182032c01b1976535c032401b9fce006c7e894d71f4d023e3d6817a80cb390c6b8405d81fa09e413e404f809e01940478aa9038a2a944d58a9a809f017454f804f089e2a5c0e28aa5011e2aa455382c1043e2a72032caa7038a3f7c552404f811e2aa40278a9b038a2a940fd8aa6809f013c02e8a9f038a2a9416080651539013e55381c5154a017454f874511de23cc1088a9b0d92038c2c8804e84232a9ca7f808f155207144d58aa481c7084499b83850b22038a0e2c05d0eee2a7a047c05d0eea2a7a027c04f1545017602e96bd04fd0176554858100ba2a745548aa7011e236c47087830f0e071454b81ad27124ed421a88ad07a24c7454c41c5a4c62a9a047c08f1536017454e8aa926e6222c551405d95522a9c02e8bdd153101765538aa9053623249da88ad121a2a542bc808f1536071454b805d26262a949b9985f15450a6e30c8aa6838b0eec3a887170d4200440b181c4811f133404741798afe1c9428a817925f509fe54d8773154a2a9c2bf83dd11964bea047caa715520a6c54d4065954e1a24a30806515521c846458a8280cb1dd454f8aa725f6234c2bd96bd04fe2a6a00fc01f00ca169404740bf817e5abc04f42bd857a310207cc75901f20c720d1c819023615fc0a481ad03450a161588333061d04160a5828480b35afc1b583a700b102be42687fd2e4a5dbc316402b8056009408280ae85b7052c9fa898685b319446b342d782da061c0c18f172d6e3f0a168c18520390b3e872918d030a482a165c19d1c550b0613c928c857b032c02542bb83761b14c3242b587620ebc10d42b39c1a0acc0cf818b1fb10ace7fb81872311063607496e31f6a01cc9d940cd8ef6063201bc0370256586a064c0cd1fd203248c440cd95020334044966d238d01960329188855b0ce41998bd0855705dc089429dabfa0e843484285835a4e520dacaed153e06d45574267806e3ca2129c04b1cca2d8a125c27b2819039661580e517b6092c60e828524fe30b2072c0e518260a14616947b10de234c9418321115903961258c1d04a6301c0728c290eae232492d829d04ce30b214ec6b92b95099e1298c070b024dcc13342539856094c1428c2d053715f4395947507b90a1607287731851094e60e824b81ca1ddc61440e5850a03946168253001e1cd4a72824b0d9606a41298c2b0a1e2b32129c253050b0394616857518560a141258c1d2d7a166c6038c130e4a145497c817982f2234a129c0e5185a30ac3a2824b183a25ec4bf82530af615fc6098c0711161b140278c2684a7039461696bd01ca30b41258c1d0d96301c28a95c3184e19143129254849703943ba8c2c81cb092c0728bdb0d5a30ac14286ec84971ab461582850dda0c7c5ed40e584a6307461585810d5a1a24a35841701ca1ca41258c0684cf222c613425384a6236c3c192fb1855094e6158b7d25f626ac46488d3180e4d1c3dc947b1826120c20595ab0b1a2fec5f68321115a028c63695308497309c4458c12827f1b6c36f80a4812b1d4420780db027e02520c8c419203103e6129803081af04440148266811756ac2c783c50e9e159435095ef27a6565c17e844f080a5d0404580f906ce035c0c896df049659d214ccbb505fe306a021c16f00850a5e13c8778852b50e44e680771719072ebc689e31f2a06140e542418d3a100a09cc139121e0902143c217000107d6000853080c7018c8cf81f5234506067708f1103023ce2141c17f0ab1070671481c1080d09fe392851502f109ae0aa857b0eae4abc464934706f107fe1f680d8812b1aec04a41ef87da03ba053c5a9014d06be3d681ae82430b6c09041bb8cfe0a0a0d5c75103dd005600a95b682ff16f40014157823a05fa090c70d0355035656580d481e70484092848701e6055a0bdc1771c0e368c0bd8e3482ef070c0748e9502ee070c074962f064a5804539417782ee381a0c7d4830ef105de0c78de2827701f429481ba81ab47cc56590f105e24822053c13b01aa07e443040278e9a1de2008c3bb0e2e0da49fd934f02ee009c38584c70762029c40884511dd258bc0ff9621015a13a400840a7a7f605dc38b8369004e1c2c2638c9b2509009e013807b00e64fec350871706d257d432688112916045a013c6a10e2e0da4afa93fb250a09ecc1180a704d63f8408b802700e202b2053c3690d424fec38b95f5014e09ee1d7845300fd029e1b486a1304658bc9a793fb0776029c1d286410531029e1b486a130464a140f181770e2e57d49a7807f014e09c40ffc6a1304658bc1dd8261052a09ec7744177850e1a8438b83692bea4d3c94283bb095212c40bb881108a21aec774962f052e10b40ff88ab014e078cabc82df00620dfc4df809f0eda1ce20bbc6a10e2e0da4afa93fb04fe1a841b4934f27f64a14c11829700e258bc1dd8177053337ec216429780e6043481280ac850f1a8438b83692bea4fec9b289c104ff0ebc326427d88f609f2132c26504fe06140c48f1101d23eda13fcb7901d23dea132d1a3217e3ce40cd80e91fb909462c48ed681b30004110811304c6252407480d91f9e1d441284263a9ae02e212ac25506720cd45b1425596260cec6124251926e37da115d7ff182108462c882972b6d07be24082c9013d06e62c385811a55032e3ba80cb0372)))) (q (q (ReplayFast.packedGroup 6 0x1cdc0c940f3a81e009a030c061046e359a030c75d0ef21dd46b386510eea359c03083391869018661a87751ace03ccaa188db265623744268803034e16440308d3d02964e14a868cc519f6503c23d85272a0a5c940f8963519b103ce0308d3d0b0e15ec6b387751aa101860d3823100c2069c2c096bd1acd01860d38597045a2dcc11b8d67034e120c00a80612512051c5f782c106724a9c6a888e1035a1f0c0d280b502d610d4079422d834e4a240a382371ace120c00a8d610e52547c47087c311be224419d806117de0b041168d5106ea06b40d280b5085610d49474237ad7a069a118c2c11aa1069e61a8d210462359c3ba8d510afe08dc0d38c8e847734b49a19546846f08c46b387751aa2348411b859b1a7a11cc11e8866846f08c406a8d6684630ce4690858904622f2c113880311ba550a118c31f0ca1069e5f782b70616348428a823105b234f40a482b702361cc414884e106ea069c5b9823b0539069e1ba81a715f608dc14ec769016a1a420d3c32b023610f42a380b503e6069c153887e852315fc195811b10ae217493c87c5100e4b5444181a710fe2dcc11980b503e60a42118c32b0afe11cc36c815504610a6e362829c8527377485d428f889615b42458e59024e02e2144c5530ade0f9440841d7812203ac0eb80d502b509fe19c83351515009601280c0848f26b49f28cba83f73a84631805f1a9e0cb4ad241b9837207ec69f42078cde199c1034107820e013a05ec0bd045108fe0489344832b08fc8928fe7032a471a11fce211d350086391802083cb1c5c1b4894f03ca130211ac59b01a9088e4d4855c839300240e4421f8d960a5a108c0090eea0c7c0e4c0072945063604380f481e7160494740db84f25f4206ac0090a15015e16282c3027a0d040fb404192ae5dac7bc40098eea1db43a681c90d8e03cc05c831b052603a4147895d063e1dcc19080db031a143c11087330e6a1c1437b800903ea08fc0ae964700ae03ac48c825b098d002618d8d7d0d8e0a3c149877301e60c8406d821100821ccc39a8f6505b6002453193250ade035460840098d8e0c6c06d82210e661cd4382874d025e079c1e286a7001231bc10e92e32da1072606d832104220c7c0e488d1112203cc05c8773031a08840208733043e1dac7da873b07821914038823f1eca22d416d95fd169d087e0c6850f01b6088439987350e0a1bdc4e694390d8a01cc96584c7098a4b1c12d8429078a15ba079c7350e0e1bdc07981272686000403980252a8e0304089421181b6308c3998d4d064208420c6c0db0e660c840c68d4d18460846575831f177a1dcc17f8d512ea2133c0f98fd516c10636190818d009e1ccc06d8c1f0e3e4a0c467884d0e7a18943fc418d81b60c840c688b90f06072697d92830ee62ba20c6c0db0e661c7c478873d031a189418f87731775063618f8bb881b701040c680db0afe06b400091c2831b145402040db8e6a003c06d8b30820f028c5f840db80821cd406d876d020e4d0c2bf95ea81ab0354107807d0c920e1c10841078eda036c39a874d043d036e3b68707031a551c0e4856f01b60aec08940db8e0e0c74aa384ef0d0219bc39987352cea096c20140098636103c06d8009020e087445a85732da21a9a0c6c73504fe010639a8041031a1dd41908ad0831b1dd40c6831f049a1b1c02087330e6a30146858ba505fe1dcc68693ab2ea1063602087330e6a1dd46028d0b16860cd43f187731a19010611187330e6a0c843b98041009e2b5456b86890c4a0c7c54683db25f1010611187730e661cd437b928311a21f7443a82351a3606345a3954f0cba010445881eb202a344a0c6c7330e6a08d460482232506233c3fe8707064216843a69547063e00045d382ff0c5a4d0c0c681cd035a091a11ac2232506234443a83210b421ccc39a871f051208d431286ab0f9e22c44748b3303d6047c0088b44846b0a242e482230ee64a0c46787fd11a2224434b87450e661cd437b8c0b169208d4359973d2772221468a861d07660a6c0e6862d063e2ea214dc5a10be217d433386a100020872144c2230ee61c1c19085a10e6a1b1c1269547063e00049a18293051e35f4b1781f32452302c5d481ad05fe091e71e8af484471cd418f8bab2022172c39987351a3a3034bc4975104462d2a0d8c523002105e60578bd0823f4ed46c088d1105e55ca057c0fd189631249a48c4702f203f46258339189202bc621868f0b0254ea057c0af188e03f46258c49055a630a057c777188231240578aab0d2e03f4625872d053d02be19280fd1896312439680af188e1a24356939901fa0ab462540af82f22e1417f80fd1896312439685a1015e2aac94188cf0ffa2134316972511e239f40e6861d0a2a047cb6d81eb0362311a057cb85015e311c14488dd109a5c9447881b10a2a07aa057c6a3170a0bfc123811f0e2e02bc46e828981fa5b2c62542478b4203f46258c490e5a4f4473e8c3f27061d3c1e283370246012a0bcc777188103f61238c492d7a07ac07e8c3f0ee605e462340fdad7a07ac2cd83c517a203f44ce827fa68606b472640fdad7a07ac624811f01fa3112123c7751881087e08980b901d257ec03542118422441c7f9910c8423084492884d9248108467f98c2e83f715ec6a940898776100404496e08337066c14441418282091a0e2c7711cee) (q (ReplayFast.packedGroup 6 0x2fe36584668177114400440b78ee60022057c6cb0c9d02ae3658644814b1ddc00440a18d961a9a045c27f009d019e108877880cb0f141114061aed63bf202ed5c304250096092812700e60092008c155002101562458282808704ac133402b833a066a013c74f0055004695783110cae0baa004c08b008614fc013800919fa019c46493470492348c00885910a4e028402a83cd00ba0624001821b00ca09f4a6b819080bb01541e680270116002467e806711924d1c02182491a46004429385910296234c3dc805d02e10156004808b00ce23249a3806100860924691802719fa00441008d630b22331c02a856901ce0d2c70f40a18012022c03388c9268e018402182491a46009c67e80110402358c0a588d926f2151402a865b0c42047a008c0430116002403388c9268e01840a588d30f721e1c46787fd11a24e8453c8a750a7e009c6a981b9035a4e249bc85490a8a150c0b881730b5a0e64068844500aa0ee43798479026e210ca4987a90efe531408481cf05a9002603080110eae23249a380a50eea0024021814b0a8611a408881c88023010c01380610156028462b801105b62ab2055c0430116019c64888c9268e4a8441f814e8143010c0aa80610eae23249a392a1130e0de4050401180c21a3c34a801101f9029602185850af602863ba96bd1a19022e5f7872d0672010c2c381d100c1019e03093b524c60152008c011190501560138cfd198e00446ae404381160284030805500864be4469878711924a840338bef27ce05bc1ee8c648087010c045805500c22fbc31a8c7a8117019c185816f01160294030805525f2234c3c388c924b602845f796cb07ba348a052c23500cd022e0338043011608d46a9408b80ce0c2c0b7805517de5ce4030405580c202dc34a80a103d6022c021805517de02ac05280ae8157018434a80b70116010c02a80a103d615fc55f8bef06462e6481780ab118102de0218779011618a4033c0430ef2010c69580a11a062fbc0308067119e21348178bb1063e31c405b82b915c102de0218d2b0142340c5f78067119e213446492a1205e2ec418f8e9318e2200c2a381f310fd010e05b80430eea02ea021c061016e0c2c050808b17de1dd469f8043017e549400888db1d0234c205fc061016e32cc34a87751a7e0c2c0508bef00865ce205bd2a30117009c04580b70eea056205bc027037e0c2c0b7808b014233445f7877519fa046c19c952511ba200c0f8831f173d029619580a48117009c0508cd1001a15fc04588d301571e1c1ee40a981d232ea052c1a327cd0286b5e8bef0e4e02840528bb1004e06fc23d8d3f0672019c46788c91006213492d81f111e21d9499c81190a1e15d4b068d36814b0c7c050806711924a84050824518e10286b5e82c10ef1023625780f480cf009c0df8061276a498c698801119650156030868f1eca00446a24027804e16843bc8259011a019c39a8055004e1684412848d01421664a72804b0352318c5f781fd035a470ca6491768143015401385a1104a0afc638408d80aa009c2bd8259036d019e02a802700ce0964102406780aa2fbc01387270202319408d81ad0a6d01565f78061004e5af406a8575046a0154681831f0c022ea202ac061004e1684412848d2d7a14cc06a80b724420cd42ba823500ce046c42b910724be08ec5aa402791ae009c046830b00860154aad808a811b235c02a806117de5e545f788d7107e009c02a804318ca11ac39680610cb253e4a608697064a2aca045c75700c101c62b2808b04e5015602a831f179a01540138d2300c2075442388cf250609b202ac0271a460184648805317dd009e0fc82c111ae009c05d81f90582009c02a832115c101560fc82c129f6018494188cf0ffa2fbc4ad954c804f235c246802700c208e463c402788da2fbc46b80610e4e009c2c3814b063e2f34157895b0bda194c463402788da0184a47878504d900469a783bb00aa4a149fd822f00e20044360802680e302849a783bb00e24a149fd822f0e2e029403d864d0d820664385870d0119029694281e1269e4fec11783690d42281c13d82710152608a038d3fb250a08bc038864d0d824d3c1dd8055014a009e01381dc814b4fec942822f00e21934360934f07761c5c055807f028607942548121011b4aec3bc407186d24fec94286a1075e18e4c11826f0021015629180110d8201c42b4805500020592038d28503c64fec1b486a100e235a4261870b0902037c08e8407011a4b3c64d4071a50a078c9fd822f0216043408e824a80ab148c1b486a10e02029433b868103820294382870706d24fec05f92850ad2078c291836927f61a8438b87792576098403883af2916015205fc71f0c3a0184152850f1df102963828707250a078c1b493fb014a047408595791cde0ec42b48a010ef1029638086a1014a4fec30281b0814302fc079852301420042079c0bf08f64a149fd822f06d21c5c07984c702761cdc326807b064222aa09dc36908f61c5c07984c72c021d449fd94210356027c82d807b058e0984303815681e71d4423d928527f61c5c64d87370356027c16386c102ad02fe9fd92850e2e0da407980bf0a1e1874030828b17dd02fe23d944f098e0a5c3a68735017d03ce079940f08f64a149fd822f06d21c5c326807112f204ec16f80510ef103ce079928508f6) (ReplayFast.packedGroup 6 0x10540e2409d806e084405c94d700d62b4c0b2409582020252047c05d0ada0aaa042c75100ba021471c8e0b035a24da042c0850e9a0174497806f1c2202ea042c74d0cfa19cc3a880b900ba26e449b8e0b1bfe24bc266842909e2380c6f680a7079a01be2b7808e80bb0f144ce828f0ab900ae3a0831d0cee1a0412681bb08510086010802b1f6e062485f405584aa036201cc03916f1014e02997931ff1014e0cf818b1fb501362ba82cf03160132023c5b90289011634494f505b607aa01bc3250642002a008d5c32d7a0a6a006c0a5000d002e02a800d0016014c0378327002200b40af87ad0076154c02280ef007e011c94c8265019e0b4485f8049208e008c048803f04ae4634112803704ee27340608169062e0272023c06f001a002c022803f00aa03bc0088053064e095c74680c5010601b47ee8023208e011c8c68135044a11c4b0d917304ee0174569408383123e7c0b68ee0808b0154005806f064e095c05f80850106061c0228fa881070acc0628f451fd23dc41408083044a0a8ca6c87e8810b015400680bf00de00440af800b0076154c2a88053064e00b474687ad01ba008407882190316067c569896d2b86129475f873b1fd602ac351898104ea1dac042809e817f03340c580be819b0154008929900a600340af806f001600ec2a98327005a1eb40698ad32b8612943548295019a213c16b40cd851a02747b8873b239502fe008929900aa003457a800b00de01b40af803b0aa6014c193802d0f5a067478480cf017e032e2528ad2817f095c8638831013a4334368839d218a273420a827714b605d204ecad32b861aa414a80ab0d8e261202ac007001b002c0378011001a16ec0bf815302be10dc2078054801b00440af806f001600342dc827900773de42f78153033a4a64715400d8b1e086a005c01102be59349518007002203ac0ad80992c9a123421b92cb025201cc03d80052be65804029806f005a057ca2a853110563ed40e380bf0976031425b8141044a00ec1ca800b0196003404e40cb8486071c0d680630b463bd204eca4901c203b2029c06f064e004474680df014a001c02992cb01d659340028079035e20ac13a81ed01e612eca0840538196029400380b700de0c9c12b80111d1a057c3d68a1b00a6024404e80c1139a004c09d83c502de030c077826504d205647eb82d122c6246c011835722e50276008832701be01bc74687ad274a039c091816b023a0e0c97681272de9014e06580a5000e01bc1938111013a072c0d6816d00a600345b0832f0301032e0528007016e0c9c06f8011005a051c0789299035e08640a780fd07c6004c031800d1189027604e80211de9027623280ee80df00443d680e900de02741238265004200e61aa8ef4804300ac0c5819f1f5d004600880211b7e03a408940218002085c047801101d2000410b89ad2c02255c00dcf8100350046066806b050e044c066832704ae01ac065857500720084147856f079e12343d38949044a065c0c58f1b2056004403680cf026a4f5c0828771022a02dc2528dc3038a0e640298a49065e586a08acd550af63502082c3cd07d644742518415223d0336b0080cb0aea02e2065c0cb04c63b22065c001042e070a029c00d18f900e63cf874f022a00e42ad846f019a012e074828f00d500e608a874f022603a4010c27900d50046006801102be008401c8c750b021d5c464925b2a4a2f5a01cc1ad020a15fcb5e8c5c8043004401089151d1d00860068011065600842bf80392d7a300a01cc00d24fe004460d4021801a057c0d68104801b001c010800d2d7a1d14ae180b725f6233c46492a127ce2dec6028c1f0562260a010c00d2d7a00446358b8918be001c110853102f2498c06588cf100600e2006c00d0042012c15883ed1d1d012e63f94ff2a4a2f62010cb8911362efa006c011001a5af40108b89175e2efc0a4833311162ee4444933880430034b5e8011004231ac69797951821008600696bd0eae00844648c7f24b6222c63183ed267100860a496bd0eae232495093e7050a3092006c00d0eae232495080210346317a010c75711924a842c48c7f27ce3092006c575029600845c48ba516f64f9c0299381001a2354298958e8043052c2ba8757119e200c0108c5f007209dc15e8531044100e60258bd90072089a010c75711924a844688575056222cc9f388010cae2c4cae1887511221b1c60f80b7078a00820a5c01118d608ac3ab40118022052cb5e819b0b0a317c3ab88c92542068e9f38c048337052c00896bd016e1a2497d88c9268e09243318c5e829706b42bd853f02be052c082c001224d004611c853f02be004463f8007020900460cd8bbf0af600441958b828337052c13583ed2e3250a20ccc095024d064e4b995f902e1019e365806680130a24004413f827e00220c8c2410011025604a800882e71b2c10e4171a6aa00220b7d4f7001105ae106800882cb3ba400441599ebe00220abcf23001105560ec8008829f4e2c0044143837a002209dc1b3001104de3658bc682571b2c5004127912a0022091d71f001104860918008822f045c004411fae12002208ed6ff0011046e365931882234fb4004410d8d961932085c63f0011042631e800882031b8c00440fd8dba0022079c6db0011039e35e800881bf1a7c00440d58d3a0022068c69b0011))) (q (ReplayFast.packedGroup 6 0x166cafe800d0029006e1e2859b00e2088200ac3c5001615cc03280870ab210dc3828026801b0f142cd86c5016e0844530847d0f3e002c21b808701ee014495d800f02e655e2003c31f000d00260008020800f001c0198091006200dc017800d04221d4418d80e90002006c00a8035268609941678009234643cc07781ad12a6593447b80a303ea00aa004c2650012045c0a1801f0afe094200ac4cd000e00bc00080330ea203a400d831b006200dc006801504ca00d404a801e806b002409f401f859e026c00f80c7006a0b3c01c9613143603bc30f82d1073642fc8238043009201a4afc8dd9264600fa01cc73b21de467c0c29222802b001c3a880e900360c6c017800d04224ecca6b80f107c60bcc11f8079025200fc13b80e70326154c09c8b0d027e050c44586851efa187c03180150fcd00ce0188037005e001c00687510636000401093b329ae0f8c03996e301de054c04180530012467c09f81028063019c017c007005e16449a18279001a1d4418f8033000e00bc2c89343006209e4a1c8cba8063001c13c831f005e16449a1800d0ea200c4019c073259602a47bc4031805e001c13c831f006e0034b718f792c9a4a8c018402f84f2001c017802129ae0f8c10d8037001a010200dc31f003500be00382790ea20c7c074801a803f46945f1922a803700340448f78800f001c02a81df29ae00344ab4007863e001a00aca49147a1d4c528400d842200645698211002a015c01b808b0d2e006412a92f911a61ee43a8800d028e0c6ca008117003d003618f800d0005001e00380028033006c18f80150006016413c80190042390cb0081528033000cb3a8018803716ec05282790aea0054108859100ae1a2400d8147268632ecb3a808d28725554210842700ee01d40758db5141e397c057831f03b63dbc366960f0d42011414c401b82ee006a00fc30307ad006611f8038802b00cc18f8007006600dc023831f0422000c0a38015004258bc36480192bf2007c01781ad0306438c78b90d504ba013c19c8aec805f2bd48ca8f45219645b4177825d009d007e0c5804d033a0a4c85b804f12661d5c1698718802b08a4a6b803700064ecc03996e3063e0934a5795f900f201ec9a180f125fa04640238033011e051c10880b5047e021409780150d0a083c97c802f11921ef400f8f71051a06840d6807f0e76251c0b687a3213d007e126812f0d0a4be4467884d11a222440428015078a2c34099814704ee1d440c580930a622b4c09f80d102864b941b680c7013a01fc301805f2892007a04eca5d092232fc15487f3106a111422480b31e65024e126857315a60552047c003006e023ca6b9343276601ccb718153099608fa047c0212c5e00e601c80898122593407594a702b900e616585ee806709e401b803900b2000c0498229012208fc0ae80eb059600ca01cc059006300dc12687510d9202f41148167006208fc01c407f977e0ce45bd4047808e0224108831f013e093419085910006024c13c807f00f252bc9d992cb02c257e4047407f8112011c2c8800300fe084418f809f064209e40498a63049a07a42c18091047e05740758033011f3dbc0c5819d1469011e044807f049a08443a880b1045200c49a18091064258bc0ae80eb00661b2405e81670073085c20c809102ba03ac53187510032027404780470071027618f800c806709e42f74031863e09343a8800306421d6418e962f042e1bfc3838713059201ac364803308461084087815100620d240fb80a500f60d8c09b40898642024c03f8211013a028410180a70bde03ac04440a7842215bc126875115a6045a050c0010005027e5e78339170102769eb811481130574048822880733d9c9bf8941011218e40508038812758bc114408f81d2106450740858e26122c244855101f1015e02b808480ff01fc108808d80b22b4a03fc037042201fc046824d063e003457f815519922f3c02c80031aaa051ca0087b70ffa04bc0688d5f0c5e30e2046c07f042202165bb8335187101fe19d8339162e00dc3a7824d063e055c0b8815501d257e40838b81009e01fc04280e503a6003402c8f570b02308a042c0d1033101fe01b804f063e2e04126817103e630c403f80e501a204ba03fc20b311101c6a01820880b31dd42c792a3014a087cba080db00b20b04038821b042a14e4a1c4071939a4d0c01040598b1e0b0407186c9254601c405280db078a087cba0928b0dfa122c02c807f012210dc018803702c602848cd8019040e4adc2fa82b5021901fe2c78e2280bb43b40c2919c80af0cec19c8b1680ab085c001404b82be000a01cc10b021201fa010c021007100f606b800a80572fac17f8b96800736fc012802b0006012a015c02b004a16fc0ca402b84c600ac074806a805709e4012c08d0226017402a856d0ade00f401580250016021c05c808529ae03a4764892f08f64f3c07d850307ee015c04980fe811b00f4a514055810a012e05c94d700d603a40ca403d810a044c07487050e0e00ac012800b010e02e4a6b805d009601ac152856f07d607140ff96bd2576096a015c0250016021c05c808501e90096089802b01720094696954680570154047847b0172535c02e824d063a044c01586ff09e2131c9a586c90ade0fdc01e4055813a021404780b9011a0844089808501d202e4a6b80550056) (q (ReplayFast.packedGroup 5 0x140d68af5044a004c13b8015002e0c24195833900d239346348871256d005e067817b019100560018af5001e1eb401080e900da099401190bf019e012400b40138022003c3d6802101d20074003800b012200b409e82e5001a00140d68af5044a004c060805b01de411c01190bf018601a42bf80428023003c00383e32532502c04c8097000e003c3d6800d0006053c00281430026018a007c003014a0282006c0a500070054001800f04f205f2001c003001e00340018011001e09e401b80192dc63de2001c011001e09e403580030b22006c01b80ad06e626b200dc00f04f200940354011801e09e400d801100d5006e039807500ee003c50880150006164409289ac802b003c008c02f001a003e000806700062b4c007804b005a0042007cad3001e273494c804b002a007a007cad329ca1cd400787330e0a1c1c3638037004e00a494c800b059a001402581d7035a154c00a883100da2bd400f841514b600741728225256e01a402782a12d1e0e24095801a80531d3407440278002009c0508ad3042200ec07594d7086e0082013c0a100022b4c0658037042201840024025806e58ba00ec04d1ee1006e1c492db07d6046a006c05902bd001600e801b000a00341108ad30002000c0258e8d01e2502c94c847d029a097c04b813f0286047a002c00d003a002c0008003009600843d684372d6e2b4c07b80eb0076154c1728005028600dc0e682331d4224b43dd81b4800b0884005800d0002000c0108437003e012c00e96b701d600ec0029579004a03dc01682e5009a5a7c1f680391ef9009600680010006008421b80eb003a5adc0f7401f9542090c01287ad02be03a421b80eb1cbe153c6cb400d803a007c006402582620172006c0030442057c016800d0021007e00e859b0ade24dc0af81771fa23e048a1401d84420004298804a80371d3c0374017802e506c8bd4017ad1e506c8be82ef2175001614382210f3e001c2a98147086a005400282870a1e1d3c1f6892d1d421a5497c88c924b64a8400e8017003e52f400d812d1849007e63f9543290a162462f401d9d42508c00d933918fd006e1ef88a904a604840da401783f6307c15b8c62800b0a1c00a8017086a0efc0038029001600942b3874f043e03540aa818f000a093ca05801d004203a40c8808105c9005e00a85670e9e10d4003800b004a004c110806329420634a1c8020802b10d400a859b09de007c00d859b09de007c1df8c6f04221d3c59c81e71d1a00b4048800b01d2007404392bb04b60e1c14a801700fa39c200fc59b04221d3c39a92890906024401e401b8b3614c400d85510005005610884350d8a) (ReplayFast.packedGroup 1 0x180b7000e003c00080eb086e535c006800880030034000800f000e057c00887ad004203a4005802d012204f404382cd001a000c50d801d05ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38136 : (runProg 6 (evenMask 217) (s38136,get4 s38136 0) p38136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h46 h58 h60 h64 h78 h79 h91 h94 h96 h103 h124 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u95 := (R u128 (R u96 (R u94 Z1636 94) 96) 128)
  have u92 := (R u128 (R u96 (R u94 Z1645 94) 96) 128)
  have u88 := (R u128 (R u96 (R u94 Z1647 94) 96) 128)
  have u80 := (R u128 (R u96 (R u94 Z1648 94) 96) 128)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38136 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3570,(R Z7004 u95 95),(R u1 Z5 1)⟩,⟨Z940,Z4594,(R Z7675 u88 88),Z940⟩,⟨Z1972,(R Z5472 u91 91),Z1972,Z1972⟩,⟨Z2637,Z6274,Z2637,Z2637⟩⟩,⟨⟨Z175,Z3775,(R Z7137 u95 95),Z175⟩,⟨Z1137,(R Z4732 u126 126),Z1137,Z1137⟩,⟨(R u121 Z2119 121),Z5572,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2751 117),(R (R Z6519 u46 46) u92 92),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u14 Z447 14),Z4162,(R Z7279 u46 46),(R u14 Z447 14)⟩,⟨(R u60 Z1403 60),Z5199,(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨Z2235,Z5789,Z2235,Z2235⟩,⟨(R u121 Z2935 121),(R Z6744 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4348 u91 91),(R (R Z7427 u80 80) u88 88),(R u15 Z710 15)⟩,⟨(R u103 Z1803 103),(R (R Z5325 u91 91) u126 126),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u15 Z2411 15),(R Z6013 u46 46),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3323,(R Z6865 u46 46),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3613,Z7047,(R u65 Z26 65)⟩,⟨(R u4 Z984 4),Z4622,(R (R Z7787 u46 46) u95 95),(R u4 Z984 4)⟩,⟨(R u103 Z2018 103),(R Z5490 u91 91),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u60 Z2668 60),(R Z6320 u80 80),(R u60 Z2668 60),(R u60 Z2668 60)⟩⟩,⟨⟨Z244,Z3826,(R Z7173 u80 80),Z244⟩,⟨Z1198,(R Z5096 u91 91),Z1198,Z1198⟩,⟨Z2163,(R Z5670 u126 126),Z2163,Z2163⟩,⟨(R u117 Z2785 117),Z6609,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4222,(R Z7301 u80 80),(R (R Z540 u79 79) u91 91)⟩,⟨(R u96 (R u94 Z1528 94) 96),Z5227,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u60 Z2259 60),(R Z5812 u126 126),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 (R u57 Z3000 57) 60),(R Z6768 u92 92),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R u15 Z727 15),Z4395,(R (R (R Z7457 u46 46) u80 80) u95 95),(R u15 Z727 15)⟩,⟨(R u68 Z1851 68),(R Z5380 u126 126),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2454,(R Z6086 u46 46),Z2454,Z2454⟩,⟨Z3382,Z6894,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3690,(R Z7069 u80 80),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1043 53),Z4658,(R Z7823 u46 46),(R u53 Z1043 53)⟩,⟨(R Z2051 u39 39),Z5525,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2704,(R Z6358 u92 92),Z2704,Z2704⟩⟩,⟨⟨(R Z328 u79 79),Z3863,(R Z7194 u80 80),(R Z328 u79 79)⟩,⟨(R u121 Z1268 121),(R Z5136 u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2183,(R Z5700 u126 126),Z2183,Z2183⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6673 u46 46),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4252,(R Z7365 u95 95),(R u68 Z581 68)⟩,⟨(R u65 Z1689 65),Z5277,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2316 u46 46),(R Z5837 u126 126),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R u60 (R Z3075 u58 58) 60) u64 64),(R Z6788 u80 80),(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4488,(R (R Z7479 u46 46) u80 80),(R u65 Z843 65)⟩,⟨(R u117 Z1907 117),(R Z5406 u126 126),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u128 Z2494 128),Z6158,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3463,(R Z6913 u46 46),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3727,(R Z7091 u46 46),(R u68 Z159 68)⟩,⟨(R Z1098 u30 30),Z4690,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2072,Z5553,Z2072,Z2072⟩,⟨(R u53 Z2732 53),(R Z6462 u88 88),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z387,Z3885,(R (R Z7229 u88 88) u95 95),Z387⟩,⟨(R u94 Z1331 94),Z5168,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2214,Z5767,Z2214,Z2214⟩,⟨Z2897,(R Z6722 u95 95),Z2897,Z2897⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4312,(R (R Z7400 u80 80) u92 92),(R (R Z649 u78 78) u79 79)⟩,⟨Z1744,(R Z5296 u126 126),Z1744,Z1744⟩,⟨Z2347,(R Z5864 u126 126),Z2347,Z2347⟩,⟨(R Z3232 u64 64),(R Z6823 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z897,Z4564,(R Z7537 u95 95),Z897⟩,⟨Z1952,(R (R Z5429 u91 91) u126 126),Z1952,Z1952⟩,⟨Z2597,(R Z6218 u46 46),Z2597,Z2597⟩,⟨Z3534,(R Z6939 u80 80),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3581,(R Z7023 u46 46),(R u1 Z10 1)⟩,⟨Z956,Z4600,(R (R (R Z7701 u46 46) u92 92) u95 95),Z956⟩,⟨Z1976,(R Z5476 u91 91),Z1976,Z1976⟩,⟨Z2646,Z6282,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z202 65),Z3782,(R Z7142 u95 95),(R u65 Z202 65)⟩,⟨Z1155,(R Z5071 u126 126),Z1155,Z1155⟩,⟨(R u121 Z2126 121),Z5577,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2755 53),(R Z6574 u95 95),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z464,Z4174,Z7284,Z464⟩,⟨(R Z1415 u32 32),Z5207,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2239,Z5796,Z2239,Z2239⟩,⟨(R u121 Z2939 121),(R Z6749 u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4363 u91 91) u126 126),(R (R Z7431 u80 80) u88 88),(R u15 Z714 15)⟩,⟨Z1818,Z5333,Z1818,Z1818⟩,⟨(R u15 Z2420 15),Z6022,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3341,Z6872,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,Z7051,(R u65 Z30 65)⟩,⟨(R u4 Z990 4),Z4634,(R (R Z7792 u46 46) u95 95),(R u4 Z990 4)⟩,⟨(R u103 Z2024 103),(R Z5495 u91 91),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u60 Z2675 60),(R Z6328 u80 80),(R u60 Z2675 60),(R u60 Z2675 60)⟩⟩,⟨⟨Z264,Z3830,(R Z7179 u95 95),Z264⟩,⟨(R Z1207 u32 32),(R Z5101 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2169,Z5675,Z2169,Z2169⟩,⟨Z2806,Z6622,Z2806,Z2806⟩⟩,⟨⟨Z546,Z4230,(R Z7305 u80 80),Z546⟩,⟨Z1564,(R Z5233 u126 126),Z1564,Z1564⟩,⟨Z2270,Z5818,Z2270,Z2270⟩,⟨(R u57 Z3010 57),Z6774,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z4401,(R Z7462 u80 80),(R u15 (R u14 Z759 14) 15)⟩,⟨(R u68 Z1859 68),Z5386,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2472,(R Z6110 u80 80),Z2472,Z2472⟩,⟨Z3415,Z6898,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3707,(R Z7074 u80 80),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1059 117),(R Z4667 u126 126),Z7834,(R u117 Z1059 117)⟩,⟨(R Z2055 u39 39),(R Z5530 u126 126),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2715,Z6378,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z340 4),Z3873,(R (R Z7198 u46 46) u80 80),(R u4 Z340 4)⟩,⟨(R u121 Z1280 121),Z5150,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2187,(R Z5707 u126 126),Z2187,Z2187⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6680,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z4274,Z7371,(R u15 (R u14 Z602 14) 15)⟩,⟨Z1706,Z5281,Z1706,Z1706⟩,⟨Z2321,Z5842,Z2321,Z2321⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6794 u88 88),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z854 65),Z4500,(R (R Z7484 u46 46) u80 80),(R u65 Z854 65)⟩,⟨(R u117 Z1914 117),Z5411,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6172,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3489,Z6919,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3735,(R (R Z7109 u88 88) u95 95),(R u68 Z163 68)⟩,⟨(R u94 Z1107 94),(R Z4702 u126 126),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2083,Z5558,Z2083,Z2083⟩,⟨(R u117 Z2738 117),(R (R Z6478 u46 46) u88 88),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3943,(R (R Z7244 u46 46) u92 92),(R u65 Z415 65)⟩,⟨Z1343,Z5174,Z1343,Z1343⟩,⟨Z2220,(R Z5772 u126 126),Z2220,Z2220⟩,⟨(R u57 Z2920 57),(R Z6727 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4323 u91 91),(R Z7405 u80 80),(R u14 Z654 14)⟩,⟨Z1755,(R Z5301 u126 126),Z1755,Z1755⟩,⟨Z2385,Z5958,Z2385,Z2385⟩,⟨Z3237,(R Z6827 u88 88),Z3237,Z3237⟩⟩,⟨⟨Z911,Z4576,(R (R Z7579 u92 92) u95 95),Z911⟩,⟨Z1959,(R Z5446 u91 91),Z1959,Z1959⟩,⟨Z2601,(R Z6233 u80 80),Z2601,Z2601⟩,⟨Z3545,(R Z6943 u80 80),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3589,(R Z7031 u46 46),(R u1 Z16 1)⟩,⟨(R Z968 u91 91),Z4607,(R (R Z7719 u46 46) u92 92),(R Z968 u91 91)⟩,⟨(R u103 Z2008 103),(R Z5481 u91 91),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2659,(R Z6298 u80 80),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z212 65),Z3789,(R Z7159 u46 46),(R u65 Z212 65)⟩,⟨(R Z1178 u88 88),Z5083,(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨Z2140,Z5583,Z2140,Z2140⟩,⟨(R u53 Z2759 53),(R (R Z6585 u46 46) u95 95),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4194 u91 91),Z7290,(R Z488 u78 78)⟩,⟨(R Z1471 u30 30),(R Z5214 u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2243,Z5801,Z2243,Z2243⟩,⟨(R u121 Z2943 121),(R Z6755 u95 95),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4368 u91 91),(R (R Z7439 u80 80) u92 92),(R u15 Z718 15)⟩,⟨(R u4 Z1828 4),(R Z5338 u126 126),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u103 Z2432 103),Z6038,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3355,(R Z6878 u46 46),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,(R Z7057 u92 92),(R u65 Z34 65)⟩,⟨(R (R Z1018 u88 88) u92 92),Z4646,Z7801,(R (R Z1018 u88 88) u92 92)⟩,⟨(R u103 Z2028 103),(R (R Z5501 u91 91) u126 126),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u60 Z2683 60),(R (R Z6333 u46 46) u80 80),(R u60 Z2683 60),(R u60 Z2683 60)⟩⟩,⟨⟨(R Z279 u78 78),Z3840,(R Z7184 u46 46),(R Z279 u78 78)⟩,⟨(R u57 Z1242 57),Z5109,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2175,Z5682,Z2175,Z2175⟩,⟨(R u53 Z2817 53),Z6646,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4239,(R Z7337 u88 88),(R u4 Z555 4)⟩,⟨Z1568,Z5257,Z1568,Z1568⟩,⟨Z2281,Z5824,Z2281,Z2281⟩,⟨(R u57 Z3015 57),(R Z6779 u80 80),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4414 u126 126),(R Z7466 u80 80),(R u15 Z767 15)⟩,⟨(R u68 Z1864 68),Z5393,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6134 u95 95),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3425,Z6904,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3713,(R (R Z7078 u46 46) u80 80),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1067 117),Z4671,(R Z7843 u46 46),(R u117 Z1067 117)⟩,⟨(R u103 Z2059 103),Z5544,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2721 53),(R Z6406 u92 92),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3877,(R Z7203 u88 88),(R u4 Z347 4)⟩,⟨Z1291,Z5158,Z1291,Z1291⟩,⟨Z2193,Z5757,Z2193,Z2193⟩,⟨Z2878,(R Z6694 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z612 15),Z4287,Z7385,(R u15 Z612 15)⟩,⟨Z1720,Z5286,Z1720,Z1720⟩,⟨Z2328,(R Z5848 u126 126),Z2328,Z2328⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6799,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z869,(R Z4508 u126 126),(R (R Z7501 u88 88) u92 92),Z869⟩,⟨Z1928,(R Z5419 u91 91),Z1928,Z1928⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6186 u88 88),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3498,(R Z6928 u46 46),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3741,(R (R Z7114 u46 46) u88 88),(R u68 Z167 68)⟩,⟨(R u94 Z1120 94),(R Z4714 u126 126),(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R u57 Z2093 57),Z5562,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2742 117),(R Z6501 u92 92),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4130 u91 91),(R (R Z7261 u46 46) u95 95),(R u65 Z424 65)⟩,⟨Z1349,Z5179,Z1349,Z1349⟩,⟨Z2224,(R Z5777 u126 126),Z2224,Z2224⟩,⟨(R u57 Z2927 57),Z6734,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),(R Z4334 u91 91),(R (R Z7412 u80 80) u92 92),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨Z1763,Z5306,Z1763,Z1763⟩,⟨(R (R Z2399 u78 78) u126 126),(R Z5982 u88 88),(R (R Z2399 u78 78) u126 126),(R (R Z2399 u78 78) u126 126)⟩,⟨(R Z3263 u95 95),(R Z6836 u92 92),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z916,(R Z4584 u126 126),(R Z7599 u95 95),Z916⟩,⟨Z1964,(R (R Z5452 u91 91) u126 126),Z1964,Z1964⟩,⟨Z2608,(R Z6246 u88 88),Z2608,Z2608⟩,⟨Z3550,(R (R Z6973 u88 88) u95 95),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R Z7038 u80 80),(R u65 Z22 65)⟩,⟨(R u4 Z976 4),Z4617,(R Z7782 u95 95),(R u4 Z976 4)⟩,⟨(R u103 Z2012 103),(R (R Z5486 u91 91) u126 126),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2663,(R (R Z6308 u80 80) u92 92),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z219 65),Z3803,Z7164,(R u65 Z219 65)⟩,⟨Z1186,(R Z5092 u91 91),Z1186,Z1186⟩,⟨(R (R Z2159 u46 46) u58 58),Z5665,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u53 Z2763 53),(R Z6592 u95 95),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z493,Z4214,(R (R Z7296 u80 80) u92 92),Z493⟩,⟨(R u94 Z1479 94),(R Z5221 u91 91),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u60 Z2252 60),Z5806,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u121 Z2981 121),Z6762,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z722 15),Z4390,(R (R Z7453 u80 80) u95 95),(R u15 Z722 15)⟩,⟨(R u4 Z1836 4),Z5359,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2439,Z6050,Z2439,Z2439⟩,⟨Z3373,Z6887,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3674,Z7063,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1036 53),Z4651,Z7810,(R u53 Z1036 53)⟩,⟨Z2042,(R (R Z5508 u91 91) u126 126),Z2042,Z2042⟩,⟨Z2695,(R Z6340 u80 80),Z2695,Z2695⟩⟩,⟨⟨(R Z304 u39 39),Z3859,(R Z7189 u80 80),(R Z304 u39 39)⟩,⟨(R u57 Z1250 57),Z5129,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2179,(R Z5691 u126 126),Z2179,Z2179⟩,⟨(R u117 Z2834 117),(R Z6658 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4247 u126 126),(R (R Z7344 u92 92) u95 95),(R u4 Z563 4)⟩,⟨(R u15 Z1572 15),Z5271,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R Z2292 u124 124),(R Z5830 u126 126),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R (R Z3050 u91 91) u124 124),(R (R Z6784 u80 80) u95 95),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u1 Z819 1),Z4474,(R Z7474 u80 80),(R u1 Z819 1)⟩,⟨(R u53 Z1891 53),Z5398,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u128 Z2486 128),Z6148,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3456,Z6909,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3719,(R Z7084 u92 92),(R u4 Z151 4)⟩,⟨Z1077,Z4678,Z1077,Z1077⟩,⟨(R u103 Z2065 103),(R Z5549 u126 126),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2726 53),Z6442,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3881,Z7220,(R u68 Z361 68)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5163 u126 126),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2207,Z5762,Z2207,Z2207⟩,⟨(R Z2885 u64 64),Z6717,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z645,Z4298,(R Z7392 u46 46),Z645⟩,⟨Z1734,Z5291,Z1734,Z1734⟩,⟨Z2342,Z5856,Z2342,Z2342⟩,⟨(R (R (R Z3183 u30 30) u46 46) u58 58),(R Z6809 u95 95),(R (R (R Z3183 u30 30) u46 46) u58 58),(R (R (R Z3183 u30 30) u46 46) u58 58)⟩⟩,⟨⟨Z888,Z4554,(R (R Z7513 u92 92) u95 95),Z888⟩,⟨(R Z1946 u46 46),(R Z5424 u91 91),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2576,Z6206,Z2576,Z2576⟩,⟨Z3527,(R (R Z6934 u80 80) u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3759,(R Z7122 u92 92),(R u68 Z171 68)⟩,⟨Z1130,Z4719,Z1130,Z1130⟩,⟨(R u57 Z2102 57),Z5567,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2747 117),(R Z6513 u92 92),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4150,Z7269,(R u65 Z431 65)⟩,⟨Z1364,Z5186,Z1364,Z1364⟩,⟨Z2230,Z5782,Z2230,Z2230⟩,⟨(R u121 Z2931 121),(R Z6739 u95 95),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4342 u91 91),(R Z7421 u80 80),(R u15 Z706 15)⟩,⟨(R Z1788 u39 39),(R Z5319 u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2404,Z5998,Z2404,Z2404⟩,⟨(R u128 (R (R Z3311 u124 124) u126 126) 128),(R (R Z6852 u46 46) u95 95),(R u128 (R (R Z3311 u124 124) u126 126) 128),(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩⟩,⟨⟨Z926,Z4590,(R (R Z7641 u88 88) u92 92),Z926⟩,⟨Z1968,(R Z5466 u91 91),Z1968,Z1968⟩,⟨Z2613,Z6262,Z2613,Z2613⟩,⟨Z3563,(R (R Z6983 u92 92) u95 95),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3575,(R (R Z7005 u46 46) u95 95),(R u1 Z6 1)⟩,⟨Z941,Z4595,(R (R Z7678 u46 46) u88 88),Z941⟩,⟨Z1973,(R Z5473 u91 91),Z1973,Z1973⟩,⟨Z2639,Z6276,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z176 1),Z3776,(R Z7139 u95 95),(R u1 Z176 1)⟩,⟨Z1138,(R Z5058 u91 91),Z1138,Z1138⟩,⟨(R u121 Z2121 121),Z5573,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2752 117),(R Z6522 u92 92),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u14 Z452 14),Z4163,Z7280,(R u14 Z452 14)⟩,⟨(R u60 Z1404 60),Z5201,(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨Z2236,Z5792,Z2236,Z2236⟩,⟨(R u121 Z2936 121),Z6745,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4350 u91 91),(R (R Z7428 u80 80) u88 88),(R u15 Z711 15)⟩,⟨Z1805,(R Z5326 u91 91),Z1805,Z1805⟩,⟨Z2413,(R Z6014 u46 46),Z2413,Z2413⟩,⟨Z3331,Z6869,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,Z7048,(R u65 Z27 65)⟩,⟨(R u4 Z986 4),Z4624,(R Z7788 u95 95),(R u4 Z986 4)⟩,⟨(R u103 Z2021 103),(R (R Z5492 u91 91) u126 126),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2669,(R Z6322 u80 80),Z2669,Z2669⟩⟩,⟨⟨(R u14 Z248 14),Z3827,Z7175,(R u14 Z248 14)⟩,⟨(R Z1203 u32 32),(R Z5097 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2164,Z5671,Z2164,Z2164⟩,⟨(R u117 Z2786 117),Z6610,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z543 u91 91),Z4226,(R Z7302 u80 80),(R Z543 u91 91)⟩,⟨(R u94 Z1531 94),Z5228,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R u60 Z2261 60),Z5813,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 (R u57 Z3001 57) 60),(R Z6770 u95 95),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R u15 Z728 15),Z4397,(R (R Z7458 u80 80) u95 95),(R u15 Z728 15)⟩,⟨(R u68 Z1853 68),Z5381,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2459,(R Z6088 u46 46),Z2459,Z2459⟩,⟨Z3385,Z6895,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3691,(R (R Z7070 u80 80) u88 88),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1053 117),Z4660,(R Z7827 u46 46),(R u117 Z1053 117)⟩,⟨(R Z2052 u39 39),Z5526,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2705,(R Z6366 u95 95),Z2705,Z2705⟩⟩,⟨⟨Z334,Z3864,(R Z7195 u80 80),Z334⟩,⟨(R u121 Z1270 121),Z5137,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2184,Z5701,Z2184,Z2184⟩,⟨(R u117 Z2845 117),(R Z6674 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4254 u91 91),(R (R Z7366 u46 46) u95 95),(R u68 Z587 68)⟩,⟨(R u65 Z1692 65),Z5278,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2318 u46 46),Z5838,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R u60 (R Z3078 u58 58) 60) u64 64),(R (R Z6789 u46 46) u80 80),(R (R u60 (R Z3078 u58 58) 60) u64 64),(R (R u60 (R Z3078 u58 58) 60) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4490,(R Z7480 u80 80),(R u65 Z845 65)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5407,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u128 Z2497 128),Z6160,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3465,Z6914,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3729,(R Z7098 u95 95),(R u68 Z160 68)⟩,⟨(R Z1100 u30 30),Z4691,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2073,Z5554,Z2073,Z2073⟩,⟨(R u53 Z2735 53),(R Z6470 u88 88),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3886,(R Z7235 u88 88),(R u1 Z389 1)⟩,⟨Z1334,(R Z5170 u126 126),Z1334,Z1334⟩,⟨Z2215,Z5768,Z2215,Z2215⟩,⟨(R u128 Z2899 128),Z6724,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4314 u91 91),(R (R Z7402 u80 80) u95 95),(R Z650 u78 78)⟩,⟨Z1746,Z5297,Z1746,Z1746⟩,⟨Z2375,Z5865,Z2375,Z2375⟩,⟨(R Z3233 u64 64),(R Z6824 u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z899,Z4566,(R Z7562 u46 46),Z899⟩,⟨Z1954,(R Z5430 u91 91),Z1954,Z1954⟩,⟨Z2598,(R Z6220 u46 46),Z2598,Z2598⟩,⟨Z3536,(R Z6940 u80 80),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3583,(R Z7027 u46 46),(R u1 Z11 1)⟩,⟨(R Z964 u91 91),Z4604,(R (R Z7702 u92 92) u95 95),(R Z964 u91 91)⟩,⟨(R u103 Z2004 103),(R Z5477 u91 91),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2647,Z6284,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z206 65),Z3784,(R Z7143 u95 95),(R u65 Z206 65)⟩,⟨Z1167,Z5072,Z1167,Z1167⟩,⟨(R u121 Z2128 121),(R Z5579 u126 126),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2756 53),(R Z6578 u95 95),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z476,(R Z4182 u126 126),Z7285,Z476⟩,⟨Z1447,(R Z5208 u91 91),Z1447,Z1447⟩,⟨Z2240,Z5797,Z2240,Z2240⟩,⟨(R u121 Z2940 121),Z6750,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4365 u91 91),(R (R Z7432 u80 80) u88 88),(R u15 Z715 15)⟩,⟨(R u4 Z1822 4),Z5334,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2422 u39 39),Z6030,(R Z2422 u39 39),(R Z2422 u39 39)⟩,⟨Z3351,(R Z6874 u46 46),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R Z7053 u80 80),(R u65 Z31 65)⟩,⟨(R u68 Z999 68),Z4635,(R Z7794 u95 95),(R u68 Z999 68)⟩,⟨(R u103 Z2025 103),(R (R Z5497 u91 91) u126 126),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u60 Z2677 60),(R Z6329 u80 80),(R u60 Z2677 60),(R u60 Z2677 60)⟩⟩,⟨⟨Z270,Z3833,Z7181,Z270⟩,⟨(R Z1208 u32 32),Z5103,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2171,Z5676,Z2171,Z2171⟩,⟨(R u53 Z2807 53),Z6634,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4232,Z7314,(R u4 Z548 4)⟩,⟨(R u15 Z1565 15),Z5234,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2272,Z5819,Z2272,Z2272⟩,⟨(R u57 Z3011 57),(R Z6775 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z4403,(R Z7463 u80 80),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u68 Z1860 68),(R Z5388 u126 126),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6118,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3417,Z6899,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3708,(R Z7075 u80 80),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4668 u126 126),Z7835,(R u117 Z1062 117)⟩,⟨Z2056,Z5531,Z2056,Z2056⟩,⟨(R Z2716 u124 124),(R Z6386 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z341 4),Z3874,(R Z7199 u80 80),(R u4 Z341 4)⟩,⟨(R Z1282 u91 91),Z5151,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2188,Z5753,Z2188,Z2188⟩,⟨Z2859,Z6682,Z2859,Z2859⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z4278,Z7374,(R u15 (R u14 Z603 14) 15)⟩,⟨Z1712,(R Z5283 u126 126),Z1712,Z1712⟩,⟨Z2322,Z5843,Z2322,Z2322⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6795 u92 92),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z859,(R Z4505 u126 126),(R Z7486 u80 80),Z859⟩,⟨(R u117 Z1917 117),(R Z5413 u126 126),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6174 u80 80),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3491,(R Z6923 u95 95),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3737,(R Z7110 u88 88),(R u68 Z164 68)⟩,⟨Z1108,(R Z4704 u126 126),Z1108,Z1108⟩,⟨(R u57 Z2086 57),Z5559,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2739 117),(R Z6482 u88 88),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4122,(R Z7245 u92 92),(R u65 Z418 65)⟩,⟨Z1344,(R Z5176 u126 126),Z1344,Z1344⟩,⟨Z2221,Z5773,Z2221,Z2221⟩,⟨(R u57 Z2921 57),Z6728,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4329 u91 91),(R (R Z7407 u46 46) u80 80),(R u14 Z657 14)⟩,⟨Z1760,Z5302,Z1760,Z1760⟩,⟨(R Z2395 u126 126),Z5962,(R Z2395 u126 126),(R Z2395 u126 126)⟩,⟨(R u128 Z3242 128),(R (R Z6830 u92 92) u95 95),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z913,(R Z4581 u126 126),(R Z7582 u92 92),Z913⟩,⟨Z1961,(R Z5447 u91 91),Z1961,Z1961⟩,⟨Z2602,(R Z6234 u80 80),Z2602,Z2602⟩,⟨Z3546,(R Z6944 u80 80),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,(R Z7032 u46 46),(R u1 Z18 1)⟩,⟨(R Z969 u91 91),Z4608,(R (R Z7723 u46 46) u92 92),(R Z969 u91 91)⟩,⟨(R u103 Z2009 103),(R Z5482 u91 91),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2660,(R (R Z6302 u80 80) u88 88),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z213 65),Z3792,Z7160,(R u65 Z213 65)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5087,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2145,(R Z5586 u126 126),Z2145,Z2145⟩,⟨(R u53 Z2760 53),(R (R Z6586 u46 46) u95 95),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z490,Z4197,(R Z7293 u80 80),Z490⟩,⟨(R Z1472 u30 30),(R Z5215 u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u60 Z2245 60),Z5802,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u121 Z2944 121),Z6758,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z719 15),Z4374,(R (R (R Z7440 u46 46) u80 80) u92 92),(R u15 Z719 15)⟩,⟨(R u4 Z1831 4),Z5339,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2433,Z6040,Z2433,Z2433⟩,⟨Z3357,(R Z6879 u46 46),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3647,(R Z7059 u95 95),Z35⟩,⟨Z1023,Z4647,Z7803,Z1023⟩,⟨(R u103 Z2029 103),(R Z5502 u91 91),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u60 Z2684 60),(R (R Z6334 u46 46) u80 80),(R u60 Z2684 60),(R u60 Z2684 60)⟩⟩,⟨⟨(R Z280 u78 78),Z3841,Z7185,(R Z280 u78 78)⟩,⟨(R u57 Z1244 57),Z5111,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2176,Z5683,Z2176,Z2176⟩,⟨(R u53 Z2819 53),Z6653,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z557 4),Z4240,(R Z7338 u88 88),(R u4 Z557 4)⟩,⟨(R u15 Z1569 15),Z5268,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R Z2289 u124 124),(R Z5826 u126 126),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u121 Z3036 121),(R Z6780 u80 80),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z811,(R Z4415 u126 126),(R Z7468 u80 80),Z811⟩,⟨Z1871,(R Z5395 u126 126),Z1871,Z1871⟩,⟨Z2481,Z6138,Z2481,Z2481⟩,⟨Z3427,(R Z6905 u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3715,(R Z7079 u80 80),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1069 117),Z4672,(R Z7844 u46 46),(R u117 Z1069 117)⟩,⟨(R u103 Z2060 103),Z5545,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u53 Z2722 53),(R Z6414 u95 95),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3878,(R Z7204 u92 92),(R u4 Z351 4)⟩,⟨Z1302,Z5159,Z1302,Z1302⟩,⟨Z2194,(R Z5759 u126 126),Z2194,Z2194⟩,⟨(R Z2880 u64 64),Z6702,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u15 Z614 15),Z4290,Z7386,(R u15 Z614 15)⟩,⟨Z1724,Z5287,Z1724,Z1724⟩,⟨Z2330,Z5849,Z2330,Z2330⟩,⟨(R (R (R Z3179 u46 46) u58 58) u64 64),Z6801,(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩⟩,⟨⟨Z882,Z4509,(R (R Z7503 u88 88) u95 95),Z882⟩,⟨Z1931,(R Z5421 u91 91),Z1931,Z1931⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6190 u92 92),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3500,Z6929,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3754,(R Z7115 u88 88),(R u68 Z168 68)⟩,⟨(R u94 Z1122 94),(R Z4716 u126 126),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R u57 Z2095 57),(R Z5564 u126 126),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2743 117),(R Z6502 u92 92),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4131 u91 91),(R Z7262 u95 95),(R u65 Z427 65)⟩,⟨Z1353,(R Z5181 u126 126),Z1353,Z1353⟩,⟨Z2225,Z5778,Z2225,Z2225⟩,⟨(R u57 Z2928 57),Z6735,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R Z4335 u91 91),(R (R Z7414 u80 80) u95 95),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨Z1764,(R Z5308 u126 126),Z1764,Z1764⟩,⟨(R (R Z2400 u78 78) u126 126),(R Z5985 u92 92),(R (R Z2400 u78 78) u126 126),(R (R Z2400 u78 78) u126 126)⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z6848 u95 95),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨Z917,Z4585,(R (R Z7601 u46 46) u95 95),Z917⟩,⟨Z1965,(R Z5453 u91 91),Z1965,Z1965⟩,⟨Z2609,(R Z6250 u92 92),Z2609,Z2609⟩,⟨Z3551,(R Z6975 u88 88),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R Z7042 u92 92),(R u65 Z23 65)⟩,⟨(R u4 Z978 4),Z4618,(R (R Z7783 u46 46) u95 95),(R u4 Z978 4)⟩,⟨(R u103 Z2013 103),(R Z5487 u91 91),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2665,(R (R Z6314 u80 80) u95 95),Z2665,Z2665⟩⟩,⟨⟨Z225,Z3806,(R Z7167 u46 46),Z225⟩,⟨Z1189,(R Z5093 u91 91),Z1189,Z1189⟩,⟨(R Z2160 u58 58),Z5666,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u117 Z2780 117),(R Z6594 u95 95),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u15 Z512 15),Z4218,(R (R Z7298 u80 80) u95 95),(R u15 Z512 15)⟩,⟨(R u94 Z1481 94),Z5223,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u60 Z2254 60),Z5807,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u121 Z2982 121),(R Z6764 u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u15 Z723 15),Z4391,(R (R Z7454 u80 80) u95 95),(R u15 Z723 15)⟩,⟨(R u4 Z1837 4),Z5373,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u103 Z2441 103),(R Z6054 u88 88),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3375,Z6888,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3675,(R Z7064 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),Z4654,Z7815,(R u53 Z1038 53)⟩,⟨Z2044,Z5522,Z2044,Z2044⟩,⟨Z2696,(R Z6342 u80 80),Z2696,Z2696⟩⟩,⟨⟨Z310,Z3860,(R (R Z7190 u80 80) u88 88),Z310⟩,⟨(R u57 Z1253 57),Z5131,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2180,Z5692,Z2180,Z2180⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z6660 u46 46),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4249,(R (R Z7349 u46 46) u92 92),(R u4 Z564 4)⟩,⟨(R u15 Z1573 15),Z5273,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R Z2293 u124 124),Z5831,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u60 Z3072 60),(R Z6785 u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u1 Z823 1),Z4475,(R (R Z7475 u46 46) u80 80),(R u1 Z823 1)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5399,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u128 Z2488 128),Z6150,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3458,Z6910,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3722,(R Z7086 u95 95),(R u4 Z154 4)⟩,⟨Z1082,Z4680,Z1082,Z1082⟩,⟨(R u103 Z2066 103),Z5550,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u53 Z2728 53),(R (R Z6450 u88 88) u92 92),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3882,Z7221,(R u68 Z367 68)⟩,⟨(R u94 Z1319 94),Z5164,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2210,Z5763,Z2210,Z2210⟩,⟨(R u128 Z2890 128),Z6718,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4306 u126 126),(R Z7393 u46 46),(R (R Z646 u78 78) u79 79)⟩,⟨Z1735,Z5292,Z1735,Z1735⟩,⟨Z2344,(R Z5858 u126 126),Z2344,Z2344⟩,⟨(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64),(R Z6814 u46 46),(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64),(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64)⟩⟩,⟨⟨Z890,Z4561,(R Z7516 u92 92),Z890⟩,⟨(R Z1948 u46 46),(R Z5425 u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2581 u58 58),Z6210,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3530,(R (R Z6935 u80 80) u92 92),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3760,(R Z7123 u92 92),(R u68 Z172 68)⟩,⟨Z1131,(R Z4729 u126 126),Z1131,Z1131⟩,⟨(R u121 Z2112 121),Z5568,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2748 117),(R Z6514 u92 92),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z436,Z4151,Z7272,Z436⟩,⟨Z1365,(R Z5188 u126 126),Z1365,Z1365⟩,⟨Z2232,(R Z5784 u126 126),Z2232,Z2232⟩,⟨(R u121 Z2932 121),Z6740,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4345 u91 91),(R (R (R Z7423 u80 80) u88 88) u92 92),(R u15 Z707 15)⟩,⟨Z1789,(R Z5320 u91 91),Z1789,Z1789⟩,⟨(R u15 Z2405 15),Z6006,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3317,(R Z6853 u95 95),Z3317,Z3317⟩⟩,⟨⟨Z932,Z4591,(R (R Z7657 u88 88) u95 95),Z932⟩,⟨Z1969,(R Z5467 u91 91),Z1969,Z1969⟩,⟨Z2623,Z6266,Z2623,Z2623⟩,⟨Z3564,(R Z6985 u92 92),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3577,(R Z7006 u95 95),(R u1 Z7 1)⟩,⟨Z942,Z4596,(R Z7679 u88 88),Z942⟩,⟨Z1974,(R Z5474 u91 91),Z1974,Z1974⟩,⟨Z2644,(R Z6278 u46 46),Z2644,Z2644⟩⟩,⟨⟨(R u1 Z180 1),Z3778,(R Z7140 u95 95),(R u1 Z180 1)⟩,⟨Z1151,Z5066,Z1151,Z1151⟩,⟨(R u121 Z2123 121),(R Z5575 u126 126),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2753,(R Z6526 u92 92),Z2753,Z2753⟩⟩,⟨⟨(R u14 Z453 14),Z4166,Z7281,(R u14 Z453 14)⟩,⟨(R u60 Z1409 60),Z5204,(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨Z2237,(R Z5794 u126 126),Z2237,Z2237⟩,⟨(R u121 Z2937 121),Z6746,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4354 u91 91),(R (R Z7429 u80 80) u88 88),(R u15 Z712 15)⟩,⟨(R u103 Z1808 103),Z5328,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u15 Z2414 15),(R Z6016 u46 46),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3333,(R Z6870 u46 46),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,(R Z7049 u46 46),(R u65 Z28 65)⟩,⟨(R u4 Z987 4),Z4626,(R Z7789 u95 95),(R u4 Z987 4)⟩,⟨(R u103 Z2022 103),(R Z5493 u91 91),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u60 Z2671 60),(R Z6324 u80 80),(R u60 Z2671 60),(R u60 Z2671 60)⟩⟩,⟨⟨Z251,Z3828,(R Z7176 u88 88),Z251⟩,⟨(R Z1204 u32 32),(R Z5098 u91 91),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2166,Z5672,Z2166,Z2166⟩,⟨(R u117 Z2789 117),(R Z6614 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4227,(R (R Z7303 u46 46) u80 80),(R (R Z544 u79 79) u91 91)⟩,⟨(R u96 (R u94 Z1537 94) 96),Z5230,(R u96 (R u94 Z1537 94) 96),(R u96 (R u94 Z1537 94) 96)⟩,⟨Z2264,(R Z5816 u126 126),Z2264,Z2264⟩,⟨(R u60 (R u57 Z3002 57) 60),Z6772,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u15 Z729 15),Z4398,(R (R Z7459 u80 80) u95 95),(R u15 Z729 15)⟩,⟨(R u68 Z1854 68),Z5383,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2461,Z6092,Z2461,Z2461⟩,⟨Z3412,Z6896,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z88,Z3694,(R (R Z7071 u80 80) u92 92),Z88⟩,⟨(R u117 Z1056 117),(R Z4665 u126 126),(R Z7828 u46 46),(R u117 Z1056 117)⟩,⟨(R Z2053 u39 39),Z5527,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2713 u124 124),Z6370,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u4 Z335 4),Z3866,(R Z7196 u80 80),(R u4 Z335 4)⟩,⟨(R u121 Z1271 121),Z5148,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2185,(R Z5703 u126 126),Z2185,Z2185⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6677,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z4258,(R Z7367 u95 95),(R (R Z595 u80 80) u92 92)⟩,⟨(R u65 Z1694 65),Z5279,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2319 u46 46),Z5839,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6790 u80 80),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4494,(R Z7481 u80 80),(R u65 Z849 65)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5408,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R Z2502 u80 80),Z6162,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3467,Z6915,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3730,(R Z7103 u46 46),(R u68 Z161 68)⟩,⟨(R Z1101 u30 30),Z4692,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2076,Z5555,Z2076,Z2076⟩,⟨(R u53 Z2736 53),(R Z6473 u88 88),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3907,(R (R Z7239 u92 92) u95 95),(R u1 Z398 1)⟩,⟨(R Z1338 u92 92),Z5171,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2216,Z5769,Z2216,Z2216⟩,⟨(R u128 Z2902 128),Z6725,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4321 u91 91),(R Z7403 u80 80),(R Z651 u79 79)⟩,⟨Z1749,Z5298,Z1749,Z1749⟩,⟨Z2376,(R Z5868 u126 126),Z2376,Z2376⟩,⟨(R Z3234 u64 64),(R (R Z6825 u46 46) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z901,Z4570,(R (R Z7567 u88 88) u92 92),Z901⟩,⟨Z1955,(R Z5444 u91 91),Z1955,Z1955⟩,⟨Z2599,Z6222,Z2599,Z2599⟩,⟨Z3539,(R Z6941 u80 80),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3585,Z7028,(R u1 Z13 1)⟩,⟨Z966,Z4605,(R (R Z7703 u92 92) u95 95),Z966⟩,⟨(R u103 Z2005 103),(R (R Z5479 u91 91) u126 126),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2648,Z6286,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z207 65),Z3786,Z7146,(R u65 Z207 65)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5079,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2136,Z5580,Z2136,Z2136⟩,⟨(R u53 Z2757 53),(R Z6581 u95 95),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z482,Z4186,(R Z7287 u46 46),Z482⟩,⟨(R Z1469 u30 30),(R Z5210 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2241,Z5798,Z2241,Z2241⟩,⟨(R u121 Z2941 121),Z6751,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4366 u91 91),(R (R (R Z7435 u80 80) u92 92) u95 95),(R u15 Z716 15)⟩,⟨(R u4 Z1825 4),Z5335,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2428,Z6034,Z2428,Z2428⟩,⟨Z3352,Z6875,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,Z7055,(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),(R Z4642 u126 126),Z7798,(R u68 Z1006 68)⟩,⟨(R u103 Z2026 103),(R Z5498 u91 91),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u60 Z2680 60),(R Z6330 u80 80),(R u60 Z2680 60),(R u60 Z2680 60)⟩⟩,⟨⟨(R Z275 u78 78),Z3835,Z7182,(R Z275 u78 78)⟩,⟨Z1235,Z5106,Z1235,Z1235⟩,⟨Z2173,(R Z5678 u126 126),Z2173,Z2173⟩,⟨(R u53 Z2808 53),(R Z6638 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4234,(R Z7323 u95 95),(R u4 Z551 4)⟩,⟨Z1566,Z5248,Z1566,Z1566⟩,⟨Z2273,(R Z5821 u126 126),Z2273,Z2273⟩,⟨(R u57 Z3012 57),Z6776,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4406,(R (R Z7464 u46 46) u80 80),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u68 Z1862 68),Z5389,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6122 u88 88),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3418,Z6901,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3710,(R Z7076 u80 80),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1064 117),Z4669,(R Z7837 u46 46),(R u117 Z1064 117)⟩,⟨(R u103 Z2057 103),Z5542,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z2717 u124 124),Z6394,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u4 Z345 4),Z3875,(R Z7200 u80 80),(R u4 Z345 4)⟩,⟨Z1288,(R Z5155 u126 126),Z1288,Z1288⟩,⟨Z2189,Z5754,Z2189,Z2189⟩,⟨Z2869,(R Z6690 u46 46),Z2869,Z2869⟩⟩,⟨⟨(R u14 Z607 14),Z4282,Z7383,(R u14 Z607 14)⟩,⟨Z1715,Z5284,Z1715,Z1715⟩,⟨Z2323,(R Z5845 u126 126),Z2323,Z2323⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6797 u95 95),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z864,(R Z4506 u126 126),(R Z7490 u92 92),Z864⟩,⟨Z1924,Z5414,Z1924,Z1924⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6176 u80 80),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3495,Z6926,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3738,(R Z7112 u88 88),(R u68 Z165 68)⟩,⟨(R u94 Z1110 94),Z4707,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u57 Z2089 57),Z5560,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2740 117),(R Z6486 u88 88),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4126,(R Z7259 u95 95),(R u65 Z421 65)⟩,⟨Z1346,Z5177,Z1346,Z1346⟩,⟨Z2222,Z5774,Z2222,Z2222⟩,⟨(R u57 Z2922 57),Z6729,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4330 u91 91),(R Z7408 u80 80),(R u14 Z663 14)⟩,⟨Z1761,Z5303,Z1761,Z1761⟩,⟨(R (R Z2397 u78 78) u126 126),Z5966,(R (R Z2397 u78 78) u126 126),(R (R Z2397 u78 78) u126 126)⟩,⟨(R u128 Z3243 128),(R Z6831 u92 92),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z914,(R Z4582 u126 126),(R (R Z7584 u46 46) u92 92),Z914⟩,⟨Z1962,(R Z5448 u91 91),Z1962,Z1962⟩,⟨Z2606,(R Z6236 u80 80),Z2606,Z2606⟩,⟨Z3547,Z6952,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,Z7034,(R u65 Z20 65)⟩,⟨Z970,(R Z4614 u126 126),(R (R Z7728 u46 46) u92 92),Z970⟩,⟨(R u103 Z2010 103),(R Z5483 u91 91),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2661,(R (R Z6304 u80 80) u88 88),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z214 65),Z3793,Z7161,(R u65 Z214 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5088 u91 91),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2151,Z5663,Z2151,Z2151⟩,⟨(R u53 Z2761 53),(R (R Z6588 u46 46) u95 95),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z491 u78 78),Z4198,(R Z7294 u80 80),(R Z491 u78 78)⟩,⟨Z1473,(R Z5218 u91 91),Z1473,Z1473⟩,⟨(R u60 Z2248 60),Z5803,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u121 Z2945 121),(R Z6760 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z720 15),Z4382,(R (R Z7441 u80 80) u92 92),(R u15 Z720 15)⟩,⟨(R u4 Z1833 4),Z5353,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u103 Z2435 103),(R Z6042 u80 80),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3359,Z6884,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3651,Z7061,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1027 53),Z4649,Z7806,(R u53 Z1027 53)⟩,⟨Z2030,(R (R Z5504 u91 91) u126 126),Z2030,Z2030⟩,⟨Z2689,(R (R Z6336 u46 46) u80 80),Z2689,Z2689⟩⟩,⟨⟨Z281,Z3854,Z7186,Z281⟩,⟨(R u57 Z1245 57),Z5114,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2177,Z5686,Z2177,Z2177⟩,⟨(R u53 Z2821 53),Z6654,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4245 u126 126),(R (R Z7339 u46 46) u88 88),(R u4 Z560 4)⟩,⟨(R u15 Z1570 15),Z5269,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2290,Z5827,Z2290,Z2290⟩,⟨(R u121 Z3037 121),(R (R Z6781 u80 80) u88 88),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4418,(R (R Z7470 u46 46) u80 80),(R u1 Z814 1)⟩,⟨(R u53 Z1879 53),Z5396,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2482,Z6142,Z2482,Z2482⟩,⟨Z3430,(R Z6906 u92 92),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3716,(R Z7080 u80 80),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1070,Z4674,Z7846,Z1070⟩,⟨(R u103 Z2061 103),Z5546,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2724 53),Z6418,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3879,Z7212,(R u4 Z352 4)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5160,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2196,Z5760,Z2196,Z2196⟩,⟨(R Z2881 u64 64),Z6714,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u15 Z615 15),Z4294,(R Z7388 u46 46),(R u15 Z615 15)⟩,⟨Z1726,Z5288,Z1726,Z1726⟩,⟨Z2334,(R Z5852 u126 126),Z2334,Z2334⟩,⟨(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z6802 u46 46),(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩⟩,⟨⟨Z885,Z4510,(R (R Z7508 u46 46) u88 88),Z885⟩,⟨Z1937,(R Z5422 u91 91),Z1937,Z1937⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6198 u95 95),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3501,(R Z6932 u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3756,(R Z7116 u88 88),(R u68 Z169 68)⟩,⟨(R Z1125 u88 88),Z4717,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u57 Z2097 57),Z5565,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2744 117),(R Z6506 u92 92),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4134,(R Z7263 u95 95),(R u65 Z428 65)⟩,⟨Z1358,Z5182,Z1358,Z1358⟩,⟨Z2226,Z5779,Z2226,Z2226⟩,⟨(R (R u57 Z2929 57) u58 58),(R Z6736 u88 88),(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R Z4337 u91 91),(R (R Z7419 u46 46) u80 80),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1765,Z5309,Z1765,Z1765⟩,⟨Z2401,(R Z5986 u92 92),Z2401,Z2401⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z6850 u95 95),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨Z922,Z4586,(R Z7628 u46 46),Z922⟩,⟨Z1966,(R Z5464 u91 91),Z1966,Z1966⟩,⟨Z2610,(R Z6258 u95 95),Z2610,Z2610⟩,⟨Z3555,(R Z6976 u88 88),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3606,(R Z7044 u95 95),(R u65 Z24 65)⟩,⟨(R u4 Z980 4),Z4619,(R Z7784 u95 95),(R u4 Z980 4)⟩,⟨(R u103 Z2014 103),(R Z5488 u91 91),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2666,(R (R Z6316 u80 80) u95 95),Z2666,Z2666⟩⟩,⟨⟨Z228,Z3809,(R Z7168 u46 46),Z228⟩,⟨Z1192,(R Z5094 u91 91),Z1192,Z1192⟩,⟨(R (R Z2161 u46 46) u58 58),Z5667,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u117 Z2782 117),Z6602,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z517,Z4219,(R Z7299 u80 80),Z517⟩,⟨(R Z1499 u95 95),Z5225,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u60 Z2256 60),(R Z5809 u126 126),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R Z2998 u124 124) u126 126),Z6766,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u15 Z724 15),Z4393,(R (R Z7455 u80 80) u95 95),(R u15 Z724 15)⟩,⟨(R u4 Z1838 4),Z5375,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u103 Z2444 103),(R Z6066 u95 95),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3378,(R Z6890 u92 92),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3677,Z7065,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1039 53),Z4655,(R Z7819 u46 46),(R u53 Z1039 53)⟩,⟨Z2045,Z5523,Z2045,Z2045⟩,⟨Z2698,Z6350,Z2698,Z2698⟩⟩,⟨⟨(R u103 Z317 103),Z3861,(R (R Z7191 u80 80) u92 92),(R u103 Z317 103)⟩,⟨(R u57 Z1254 57),Z5132,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2181,Z5693,Z2181,Z2181⟩,⟨(R u117 Z2836 117),Z6664,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4250,(R Z7362 u95 95),(R u4 Z566 4)⟩,⟨(R Z1575 u32 32),(R Z5275 u126 126),(R Z1575 u32 32),(R Z1575 u32 32)⟩,⟨(R Z2294 u124 124),(R Z5833 u126 126),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R u60 (R Z3073 u58 58) 60) u64 64),(R Z6786 u80 80),(R (R u60 (R Z3073 u58 58) 60) u64 64),(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩⟩,⟨⟨(R u1 Z825 1),Z4478,(R Z7476 u80 80),(R u1 Z825 1)⟩,⟨(R u117 Z1903 117),(R Z5401 u126 126),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2491,(R Z6154 u46 46),Z2491,Z2491⟩,⟨Z3460,Z6911,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3724,Z7087,(R u4 Z157 4)⟩,⟨Z1088,(R Z4686 u126 126),Z1088,Z1088⟩,⟨Z2070,Z5551,Z2070,Z2070⟩,⟨(R u53 Z2729 53),(R (R Z6458 u88 88) u95 95),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3883,(R Z7223 u46 46),(R u68 Z373 68)⟩,⟨(R u94 Z1320 94),Z5165,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2212,Z5764,Z2212,Z2212⟩,⟨(R u128 Z2893 128),(R Z6719 u88 88),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4310,Z7395,(R (R Z647 u78 78) u79 79)⟩,⟨Z1738,Z5293,Z1738,Z1738⟩,⟨Z2345,Z5859,Z2345,Z2345⟩,⟨Z3211,(R (R Z6820 u88 88) u95 95),Z3211,Z3211⟩⟩,⟨⟨Z894,Z4562,(R (R Z7518 u46 46) u92 92),Z894⟩,⟨(R Z1949 u46 46),(R Z5426 u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2582 u58 58),Z6213,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3531,(R (R Z6937 u80 80) u95 95),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3762,(R (R Z7124 u46 46) u92 92),(R u68 Z173 68)⟩,⟨Z1134,(R Z4730 u126 126),Z1134,Z1134⟩,⟨(R u121 Z2115 121),(R Z5570 u126 126),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 Z2749 117),(R (R Z6517 u46 46) u92 92),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z440,Z4154,(R Z7274 u46 46),Z440⟩,⟨Z1367,Z5189,Z1367,Z1367⟩,⟨Z2233,Z5785,Z2233,Z2233⟩,⟨(R u121 Z2933 121),Z6742,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4346 u91 91),(R (R (R Z7425 u80 80) u88 88) u95 95),(R u15 Z708 15)⟩,⟨(R u103 Z1796 103),(R Z5321 u91 91),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2407,Z6009,Z2407,Z2407⟩,⟨Z3319,(R Z6854 u95 95),Z3319,Z3319⟩⟩,⟨⟨Z935,Z4592,(R Z7673 u88 88),Z935⟩,⟨Z1970,(R Z5469 u91 91),Z1970,Z1970⟩,⟨Z2634,Z6270,Z2634,Z2634⟩,⟨Z3566,(R Z6989 u92 92),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3579,Z7013,(R u1 Z8 1)⟩,⟨Z944,Z4598,(R (R Z7699 u92 92) u95 95),Z944⟩,⟨Z1975,(R Z5475 u91 91),Z1975,Z1975⟩,⟨Z2645,(R Z6280 u46 46),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z193 1),Z3780,(R (R Z7141 u46 46) u95 95),(R u1 Z193 1)⟩,⟨Z1153,Z5069,Z1153,Z1153⟩,⟨(R u121 Z2125 121),Z5576,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2754 53),(R Z6570 u95 95),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u14 Z459 14),Z4170,(R Z7283 u46 46),(R u14 Z459 14)⟩,⟨(R u60 Z1410 60),(R Z5206 u126 126),(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨Z2238,Z5795,Z2238,Z2238⟩,⟨(R u121 Z2938 121),Z6748,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4362 u91 91) u126 126),(R (R (R Z7430 u46 46) u80 80) u88 88),(R u15 Z713 15)⟩,⟨Z1815,Z5332,Z1815,Z1815⟩,⟨(R u15 Z2417 15),Z6018,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3337,Z6871,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,Z7050,(R u65 Z29 65)⟩,⟨(R u4 Z989 4),Z4630,(R (R Z7791 u46 46) u95 95),(R u4 Z989 4)⟩,⟨(R u103 Z2023 103),(R Z5494 u91 91),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u60 Z2674 60),(R Z6326 u80 80),(R u60 Z2674 60),(R u60 Z2674 60)⟩⟩,⟨⟨Z258,Z3829,(R Z7177 u92 92),Z258⟩,⟨Z1205,(R (R Z5100 u91 91) u126 126),Z1205,Z1205⟩,⟨Z2167,Z5673,Z2167,Z2167⟩,⟨(R Z2805 u126 126),Z6618,(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4228,(R Z7304 u80 80),(R (R Z545 u79 79) u91 91)⟩,⟨(R (R u94 (R Z1551 u78 78) 94) u126 126),Z5231,(R (R u94 (R Z1551 u78 78) 94) u126 126),(R (R u94 (R Z1551 u78 78) 94) u126 126)⟩,⟨Z2269,Z5817,Z2269,Z2269⟩,⟨(R u60 (R u57 Z3003 57) 60),Z6773,(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R u15 Z731 15),Z4399,(R Z7461 u80 80),(R u15 Z731 15)⟩,⟨(R u68 Z1857 68),Z5385,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2463,Z6106,Z2463,Z2463⟩,⟨Z3413,(R Z6897 u46 46),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3696,(R (R Z7073 u80 80) u95 95),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1058 117),(R Z4666 u126 126),(R Z7833 u46 46),(R u117 Z1058 117)⟩,⟨(R Z2054 u39 39),Z5528,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R Z2714 u124 124),Z6374,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u4 Z339 4),Z3868,(R Z7197 u80 80),(R u4 Z339 4)⟩,⟨(R u121 Z1279 121),Z5149,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2186,Z5704,Z2186,Z2186⟩,⟨(R u117 Z2847 117),Z6678,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z599,Z4266,(R Z7368 u95 95),Z599⟩,⟨(R u65 Z1700 65),Z5280,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2320 u46 46),(R Z5841 u126 126),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6791 u80 80),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4498,(R (R Z7483 u46 46) u80 80),(R u65 Z851 65)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5410 u126 126),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6170,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3488,(R Z6917 u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3733,(R (R Z7107 u88 88) u92 92),(R u68 Z162 68)⟩,⟨(R Z1102 u30 30),Z4694,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2082,(R Z5557 u126 126),Z2082,Z2082⟩,⟨(R u117 Z2737 117),(R (R Z6477 u46 46) u88 88),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z404 1),(R Z3915 u91 91),(R Z7242 u92 92),(R u1 Z404 1)⟩,⟨Z1342,Z5172,Z1342,Z1342⟩,⟨Z2217,Z5770,Z2217,Z2217⟩,⟨(R Z2908 u88 88),Z6726,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4322 u91 91),(R Z7404 u80 80),(R u14 Z653 14)⟩,⟨Z1750,Z5299,Z1750,Z1750⟩,⟨Z2379,(R Z5871 u126 126),Z2379,Z2379⟩,⟨(R Z3235 u64 64),(R Z6826 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z908,Z4574,(R Z7576 u88 88),Z908⟩,⟨Z1957,(R Z5445 u91 91),Z1957,Z1957⟩,⟨Z2600,Z6226,Z2600,Z2600⟩,⟨Z3540,(R (R Z6942 u46 46) u80 80),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3586,Z7029,(R u1 Z14 1)⟩,⟨(R Z967 u91 91),Z4606,(R (R Z7708 u46 46) u92 92),(R Z967 u91 91)⟩,⟨(R u103 Z2007 103),(R Z5480 u91 91),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2649,(R Z6294 u80 80),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z208 65),Z3787,(R Z7154 u46 46),(R u65 Z208 65)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5082,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2138,(R Z5582 u126 126),Z2138,Z2138⟩,⟨(R u53 Z2758 53),(R Z6582 u95 95),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z487 u78 78),Z4190,(R Z7288 u46 46),(R Z487 u78 78)⟩,⟨(R Z1470 u30 30),(R Z5213 u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2242,(R Z5800 u126 126),Z2242,Z2242⟩,⟨(R u121 Z2942 121),(R Z6753 u92 92),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4367 u91 91),(R (R Z7438 u80 80) u92 92),(R u15 Z717 15)⟩,⟨(R u4 Z1827 4),Z5336,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u103 Z2429 103),Z6036,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3353,Z6876,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3644,(R Z7056 u88 88),(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),Z4645,(R Z7799 u46 46),(R u68 Z1012 68)⟩,⟨(R u103 Z2027 103),(R Z5499 u91 91),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u60 Z2681 60),(R Z6332 u80 80),(R u60 Z2681 60),(R u60 Z2681 60)⟩⟩,⟨⟨(R Z276 u78 78),Z3837,Z7183,(R Z276 u78 78)⟩,⟨(R u57 Z1239 57),Z5108,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2174,Z5679,Z2174,Z2174⟩,⟨(R u53 Z2810 53),Z6642,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4238,(R (R Z7334 u88 88) u95 95),(R u4 Z554 4)⟩,⟨(R u15 Z1567 15),(R Z5256 u126 126),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2275,Z5822,Z2275,Z2275⟩,⟨(R u57 Z3014 57),Z6777,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4413 u126 126),(R Z7465 u80 80),(R u15 Z765 15)⟩,⟨(R u68 Z1863 68),Z5390,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6126 u92 92),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3422,(R Z6902 u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3712,(R Z7077 u80 80),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1065 117),Z4670,(R Z7838 u46 46),(R u117 Z1065 117)⟩,⟨(R u103 Z2058 103),Z5543,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2718 u124 124),(R Z6402 u88 88),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u4 Z346 4),Z3876,Z7202,(R u4 Z346 4)⟩,⟨Z1290,Z5156,Z1290,Z1290⟩,⟨Z2191,Z5755,Z2191,Z2191⟩,⟨Z2875,(R Z6692 u46 46),Z2875,Z2875⟩⟩,⟨⟨(R u14 Z609 14),Z4286,(R Z7384 u46 46),(R u14 Z609 14)⟩,⟨Z1718,Z5285,Z1718,Z1718⟩,⟨Z2325,Z5846,Z2325,Z2325⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6798,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z866,(R Z4507 u126 126),(R Z7492 u95 95),Z866⟩,⟨Z1925,(R Z5417 u126 126),Z1925,Z1925⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6182,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3496,Z6927,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3739,(R Z7113 u88 88),(R u68 Z166 68)⟩,⟨(R u94 Z1119 94),Z4708,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u57 Z2091 57),Z5561,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2741 117),(R (R Z6498 u92 92) u95 95),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4129 u91 91),(R Z7260 u95 95),(R u65 Z422 65)⟩,⟨Z1347,Z5178,Z1347,Z1347⟩,⟨Z2223,Z5775,Z2223,Z2223⟩,⟨(R u57 Z2926 57),(R Z6733 u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R u14 Z674 14) u46 46),(R Z4331 u91 91),(R (R Z7411 u80 80) u88 88),(R (R u14 Z674 14) u46 46)⟩,⟨Z1762,(R Z5305 u126 126),Z1762,Z1762⟩,⟨(R (R Z2398 u78 78) u126 126),(R Z5970 u80 80),(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨(R u128 Z3245 128),(R (R Z6835 u46 46) u92 92),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z915,(R Z4583 u126 126),(R Z7586 u92 92),Z915⟩,⟨Z1963,(R Z5450 u91 91),Z1963,Z1963⟩,⟨Z2607,Z6238,Z2607,Z2607⟩,⟨Z3548,Z6964,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,Z7037,(R u65 Z21 65)⟩,⟨(R u4 Z973 4),(R Z4616 u126 126),(R Z7730 u92 92),(R u4 Z973 4)⟩,⟨(R u103 Z2011 103),(R Z5484 u91 91),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2662,(R (R Z6306 u80 80) u92 92),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z218 65),Z3801,(R Z7163 u46 46),(R u65 Z218 65)⟩,⟨(R Z1181 u95 95),(R Z5090 u91 91),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5664,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u53 Z2762 53),(R Z6589 u95 95),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z492 u78 78),Z4206,(R (R Z7295 u80 80) u88 88),(R Z492 u78 78)⟩,⟨(R u94 Z1478 94),(R (R Z5220 u91 91) u126 126),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u60 Z2250 60),(R Z5805 u126 126),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u121 Z2980 121),Z6761,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u15 Z721 15),Z4386,(R (R Z7442 u80 80) u92 92),(R u15 Z721 15)⟩,⟨(R u4 Z1834 4),Z5356,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u103 Z2438 103),(R Z6044 u80 80),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3372,(R Z6886 u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3671,Z7062,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1032 53),Z4650,(R Z7808 u46 46),(R u53 Z1032 53)⟩,⟨Z2041,(R Z5505 u91 91),Z2041,Z2041⟩,⟨Z2693,(R Z6338 u80 80),Z2693,Z2693⟩⟩,⟨⟨(R u15 Z289 15),Z3858,(R Z7188 u80 80),(R u15 Z289 15)⟩,⟨(R u57 Z1248 57),Z5128,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2178,Z5689,Z2178,Z2178⟩,⟨(R u117 Z2833 117),Z6656,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4246 u126 126),(R Z7340 u88 88),(R u4 Z561 4)⟩,⟨Z1571,Z5270,Z1571,Z1571⟩,⟨(R Z2291 u124 124),Z5828,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u121 Z3039 121),(R (R Z6782 u80 80) u92 92),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z817 1),Z4419,(R Z7472 u80 80),(R u1 Z817 1)⟩,⟨(R u53 Z1888 53),Z5397,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u128 Z2483 128),Z6146,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3454,(R Z6908 u95 95),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3718,(R Z7083 u88 88),(R u4 Z147 4)⟩,⟨Z1076,Z4676,Z1076,Z1076⟩,⟨(R u103 Z2062 103),Z5547,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2725 53),(R Z6434 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3880,Z7219,(R u4 Z353 4)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5161,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2198,Z5761,Z2198,Z2198⟩,⟨(R Z2883 u64 64),(R Z6716 u80 80),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z644,Z4295,Z7389,Z644⟩,⟨Z1729,(R Z5290 u126 126),Z1729,Z1729⟩,⟨Z2336,(R Z5855 u126 126),Z2336,Z2336⟩,⟨(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64),Z6803,(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64),(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64)⟩⟩,⟨⟨Z887,Z4511,(R Z7510 u88 88),Z887⟩,⟨(R Z1945 u46 46),(R Z5423 u91 91),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2560,Z6202,Z2560,Z2560⟩,⟨Z3505,(R Z6933 u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3758,(R Z7120 u92 92),(R u68 Z170 68)⟩,⟨Z1129,Z4718,Z1129,Z1129⟩,⟨(R u57 Z2100 57),Z5566,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2745 117),(R Z6510 u92 92),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4142,Z7266,(R u65 Z430 65)⟩,⟨Z1363,(R Z5185 u126 126),Z1363,Z1363⟩,⟨Z2228,(R Z5781 u126 126),Z2228,Z2228⟩,⟨(R u121 Z2930 121),(R Z6737 u92 92),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),(R Z4338 u91 91),(R Z7420 u80 80),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨(R Z1787 u39 39),(R Z5312 u126 126),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2402,(R Z5994 u95 95),Z2402,Z2402⟩,⟨(R u128 (R u96 Z3310 96) 128),(R Z6851 u95 95),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨Z924,Z4587,(R (R (R Z7639 u46 46) u88 88) u92 92),Z924⟩,⟨Z1967,(R Z5465 u91 91),Z1967,Z1967⟩,⟨Z2611,(R Z6260 u95 95),Z2611,Z2611⟩,⟨Z3559,(R Z6979 u88 88),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3610,Z7046,(R u65 Z25 65)⟩,⟨(R u4 Z982 4),Z4620,(R Z7785 u95 95),(R u4 Z982 4)⟩,⟨(R u103 Z2016 103),(R Z5489 u91 91),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2667,(R Z6318 u80 80),Z2667,Z2667⟩⟩,⟨⟨(R u14 Z242 14),Z3823,Z7170,(R u14 Z242 14)⟩,⟨Z1195,(R Z5095 u91 91),Z1195,Z1195⟩,⟨(R (R Z2162 u46 46) u58 58),Z5668,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u117 Z2783 117),Z6606,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z523,Z4220,(R Z7300 u80 80),Z523⟩,⟨(R u96 (R u94 Z1527 94) 96),Z5226,(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R u60 Z2258 60),Z5810,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z2999,(R Z6767 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u15 Z725 15),Z4394,(R (R Z7456 u80 80) u95 95),(R u15 Z725 15)⟩,⟨(R u68 Z1848 68),Z5378,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2450 u79 79),Z6070,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3380,(R Z6892 u95 95),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3689,Z7066,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1041 53),Z4656,Z7821,(R u53 Z1041 53)⟩,⟨Z2046,Z5524,Z2046,Z2046⟩,⟨Z2699,(R Z6354 u88 88),Z2699,Z2699⟩⟩,⟨⟨(R u103 Z323 103),Z3862,(R (R Z7193 u80 80) u95 95),(R u103 Z323 103)⟩,⟨Z1256,Z5134,Z1256,Z1256⟩,⟨Z2182,Z5698,Z2182,Z2182⟩,⟨(R u117 Z2843 117),Z6666,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4251,(R Z7364 u95 95),(R u68 Z574 68)⟩,⟨(R u1 Z1663 1),Z5276,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2295,Z5834,Z2295,Z2295⟩,⟨(R (R u60 (R Z3074 u58 58) 60) u64 64),(R Z6787 u80 80),(R (R u60 (R Z3074 u58 58) 60) u64 64),(R (R u60 (R Z3074 u58 58) 60) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4482,(R Z7477 u80 80),(R u65 Z840 65)⟩,⟨(R u117 Z1905 117),Z5402,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u128 Z2492 128),(R Z6156 u46 46),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3462,Z6912,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3725,Z7089,(R u4 Z158 4)⟩,⟨(R Z1097 u30 30),(R Z4688 u126 126),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2071,Z5552,Z2071,Z2071⟩,⟨(R u53 Z2731 53),(R Z6461 u88 88),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R (R Z384 u80 80) u88 88),Z3884,(R (R Z7227 u88 88) u92 92),(R (R Z384 u80 80) u88 88)⟩,⟨Z1322,Z5166,Z1322,Z1322⟩,⟨Z2213,(R Z5766 u126 126),Z2213,Z2213⟩,⟨(R u128 Z2896 128),(R Z6720 u92 92),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4311,(R (R Z7399 u80 80) u88 88),(R (R Z648 u78 78) u79 79)⟩,⟨Z1743,Z5294,Z1743,Z1743⟩,⟨Z2346,(R Z5862 u126 126),Z2346,Z2346⟩,⟨Z3231,(R Z6821 u88 88),Z3231,Z3231⟩⟩,⟨⟨Z895,Z4563,(R Z7520 u92 92),Z895⟩,⟨(R Z1950 u46 46),(R Z5427 u91 91),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2585 u58 58),Z6214,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3533,(R Z6938 u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3763,(R Z7125 u92 92),(R u68 Z174 68)⟩,⟨Z1135,(R Z4731 u126 126),Z1135,Z1135⟩,⟨(R u121 Z2117 121),Z5571,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2750 117),(R (R Z6518 u46 46) u92 92),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u14 Z446 14),Z4158,Z7278,(R u14 Z446 14)⟩,⟨(R u60 Z1398 60),(R Z5192 u126 126),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2234,(R Z5788 u126 126),Z2234,Z2234⟩,⟨(R u121 Z2934 121),Z6743,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4347 u91 91),(R (R Z7426 u80 80) u88 88),(R u15 Z709 15)⟩,⟨(R u103 Z1802 103),(R Z5323 u91 91),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u15 Z2408 15),Z6010,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3321,Z6858,Z3321,Z3321⟩⟩,⟨⟨Z938,Z4593,(R (R Z7674 u46 46) u88 88),Z938⟩,⟨Z1971,(R (R Z5471 u91 91) u126 126),Z1971,Z1971⟩,⟨Z2635,Z6272,Z2635,Z2635⟩,⟨Z3568,(R Z7003 u95 95),Z3568,Z3568⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38136 ok38136)
