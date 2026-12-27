import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s30507 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539291) (lf 990896382364074016) (lf 90117)) (node (lf 7046766629) (lf 918836583665713180) (lf 7046766629) (lf 7046766629)) (node (lf 130306960629901) (lf 1008908577555562554) (lf 130306960629901) (lf 130306960629901)) (node (lf 2072813) (lf 15235481688) (lf 2072813) (lf 2072813))) (node (node (lf 1812045835) (lf 112159246352412) (lf 118759067680816) (lf 1812045835)) (node (lf 8781505959783715651750) (lf 7527082325669036064814) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609976631495) (lf 1080990361923141716) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859763) (lf 8559955861018387841038) (lf 1859763) (lf 1859763))) (node (node (lf 29139004497941) (lf 15436128358) (lf 14765719640) (lf 29139004497941)) (node (lf 1531963) (lf 139650057355316) (lf 1531963) (lf 1531963)) (node (lf 193520556703776) (lf 1022435872199081998) (lf 193520556703776) (lf 193520556703776)) (node (lf 1711436586065690684) (lf 693635710502256660) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10478020867438799912972) (lf 125353386082394) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1026932878448541828) (lf 16912449614) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500738633) (lf 15235022880) (lf 66527500738633) (lf 66527500738633)) (node (lf 3260721) (lf 10066821142) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597575) (lf 3506535) (lf 91270471270436) (lf 1597575)) (node (lf 3959808043) (lf 1080976068271767580) (lf 3959808043) (lf 3959808043)) (node (lf 53331750412361) (lf 9372062984415078187066) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718439) (lf 999877191997177868) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887797112474236461060) (lf 136348502523932) (lf 13153894460) (lf 9887797112474236461060)) (node (lf 1450153) (lf 138550143057966) (lf 1450153) (lf 1450153)) (node (lf 66526963769431) (lf 1144039658134208602) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712114357) (lf 84671925010446) (lf 16712114357) (lf 16712114357))) (node (node (lf 963853893275631750) (lf 17046683655) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227823600260169882) (lf 1144013269855010868) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1013431976446263456) (lf 1022425976996937748) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1148555360443547838) (lf 990882087907393556) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 2214830097) (lf 1117018060839911524) (lf 2214830097) (lf 2214830097)) (node (lf 1646665) (lf 15033172058) (lf 1646665) (lf 1646665)) (node (lf 136905372803273) (lf 1022431475763118118) (lf 136905372803273) (lf 136905372803273)) (node (lf 3277117) (lf 7969714100451206758426) (lf 3277117) (lf 3277117)))) (node (node (node (lf 122887) (lf 3473779) (lf 990888686185218086) (lf 122887)) (node (lf 15906250917) (lf 131948912214044) (lf 15906250917) (lf 15906250917)) (node (lf 1080978823225868432) (lf 9372081008709192351820) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 132507057660081) (lf 999883789067042828) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214731789) (lf 1080959577006932014) (lf 122060556189758) (lf 2214731789)) (node (lf 31339638579237) (lf 95663552053294) (lf 31339638579237) (lf 31339638579237)) (node (lf 136903762043081) (lf 9372063007504822370404) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114783959) (lf 990888684574605326) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416393367) (lf 6040436741) (lf 12416393367) (lf 12416393367)) (node (lf 12819308721) (lf 9372026952319524274228) (lf 12819308721) (lf 12819308721)) (node (lf 128108474179749) (lf 124809469149206) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293453) (lf 9932603412) (lf 3293453) (lf 3293453))) (node (node (lf 11476967587) (lf 1144052852877934716) (lf 11476967587) (lf 11476967587)) (node (lf 14564270277) (lf 138553766936676) (lf 14564270277) (lf 14564270277)) (node (lf 811051) (lf 1022431476971077688) (lf 811051) (lf 811051)) (node (lf 3440973) (lf 122056125939738) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1253511) (lf 3539325) (lf 14899527718) (lf 1253511)) (node (lf 91277957943850287122169894) (lf 1035953265466703900) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12544308434414017740820) (lf 1144052852273938510) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 811059) (lf 990888684440387596) (lf 811059) (lf 811059))) (node (node (lf 1204243) (lf 1144013269854748679) (lf 127556503011396) (lf 1204243)) (node (lf 1098979476296319140) (lf 8855473078959908634670) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 138553499295948) (lf 1022408384273760268) (lf 138553499295948) (lf 138553499295948)) (node (lf 1121531563521933496) (lf 8560181040999756775438) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12483518602) (lf 136347495596037) (lf 12483518602) (lf 12483518602)) (node (lf 14161600707) (lf 13690896460) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 138003608715290) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490079) (lf 7010456384819777716246) (lf 3490079) (lf 3490079))) (node (node (lf 10846892702916925472774) (lf 1116991671687872540) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12249124497688531386436) (lf 9150503897146556252218) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9224444023323630321834) (lf 1022431477910601798) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3490133) (lf 14765211674) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 286731) (lf 3440993) (lf 108862389141536) (lf 286731)) (node (lf 11342766245) (lf 102260621656092) (lf 11342766245) (lf 11342766245)) (node (lf 8707854109071898132620) (lf 1116994970223067194) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523751535) (lf 2056412) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476770955) (lf 9060384796) (lf 127555160834096) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 9297969756748374245422) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804653068439) (lf 1135043453861691476) (lf 135804653068439) (lf 135804653068439)) (node (lf 8389599349) (lf 6124994650483552600078) (lf 8389599349) (lf 8389599349))) (node (node (lf 83418980840614172431630340) (lf 16107044871) (lf 15571058792) (lf 83418980840614172431630340)) (node (lf 94905178124558541550665770) (lf 9150422829054728552500) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123710025212065) (lf 15234875406) (lf 123710025212065) (lf 123710025212065)) (node (lf 139105000063196) (lf 999883789603913748) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 2214780943) (lf 138546787336197) (lf 2214780943) (lf 2214780943)) (node (lf 56630687899719) (lf 15301640276) (lf 56630687899719) (lf 56630687899719)) (node (lf 108807751488355205487591464) (lf 124805576097828) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3211577) (lf 108861718052886) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1335443) (lf 3391851) (lf 7010591500505180471332) (lf 1335443)) (node (lf 1400995) (lf 5637783580) (lf 1400995) (lf 1400995)) (node (lf 62128917192781) (lf 112156226519116) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 666609714691473420) (lf 1974385) (lf 1974385))) (node (node (lf 5301739535) (lf 139646432673799) (lf 13959299132) (lf 5301739535)) (node (lf 16174686353) (lf 837765194242801710) (lf 16174686353) (lf 16174686353)) (node (lf 66526426865689) (lf 1144046255204073562) (lf 66526426865689) (lf 66526426865689)) (node (lf 1135043461982748852) (lf 7674566188674247294990) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1677910037) (lf 1116994970222804997) (lf 1677910037) (lf 1677910037)) (node (lf 68723570810909) (lf 1144013269855060020) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876195) (lf 1044959918052671508) (lf 1876195) (lf 1876195)) (node (lf 3416479) (lf 990883187419037716) (lf 3416479) (lf 3416479))) (node (node (lf 53328528777241) (lf 1080990363332509798) (lf 53328528777241) (lf 53328528777241)) (node (lf 7047028807) (lf 16643981402) (lf 7047028807) (lf 7047028807)) (node (lf 8855486620552901755048) (lf 15235072038) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3178821) (lf 90170288537626) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1171591) (lf 3408249) (lf 8560118003799113007142) (lf 1171591)) (node (lf 129754184630436) (lf 117653784674332) (lf 129754184630436) (lf 129754184630436)) (node (lf 1728595) (lf 138546787287118) (lf 1728595) (lf 1728595)) (node (lf 8892402629997261095088) (lf 7010483400919983849484) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5436088337) (lf 1144009971790233646) (lf 127556100358206) (lf 5436088337)) (node (lf 33538930286613) (lf 1080959575597416494) (lf 33538930286613) (lf 33538930286613)) (node (lf 1117015867454570696) (lf 9298276032309361573990) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 66527500640313) (lf 101164599672846) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14563877013) (lf 131948912164869) (lf 14563877013) (lf 14563877013)) (node (lf 104465954111648) (lf 12482887738) (lf 104465954111648) (lf 104465954111648)) (node (lf 8707908163813707907236) (lf 1022405086678351898) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227925) (lf 990900779605344276) (lf 3227925) (lf 3227925))) (node (node (lf 1351717) (lf 1116988373152940060) (lf 1351717) (lf 1351717)) (node (lf 15638143177) (lf 138553901154406) (lf 15638143177) (lf 15638143177)) (node (lf 1941731) (lf 124807857881148) (lf 1941731) (lf 1941731)) (node (lf 3408207) (lf 7969849208440028119066) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1253509) (lf 3441023) (lf 101166881374256) (lf 1253509)) (node (lf 105015240155307) (lf 1144039658134208540) (lf 105015240155307) (lf 105015240155307)) (node (lf 48934106488855) (lf 1135024762163740756) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056437) (lf 9395732492) (lf 2056437) (lf 2056437))) (node (node (lf 10134659219) (lf 13691314252) (lf 114362497499206) (lf 10134659219)) (node (lf 1098979476296204436) (lf 9372080992216517935150) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16913244364) (lf 1022425976460066828) (lf 16913244364) (lf 16913244364)) (node (lf 1121530463204868280) (lf 122060555796494) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 18143888236557) (lf 139647037456468) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042021443) (lf 131955086458956) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076843046387410583718) (lf 16845586458) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277089) (lf 7010483406417541988374) (lf 3277089) (lf 3277089))) (node (node (lf 783718705347707014) (lf 13690830876) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 114912724082829) (lf 1026922976333381690) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194637) (lf 1044959921408114758) (lf 7584194637) (lf 7584194637)) (node (lf 3490135) (lf 90170691190816) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548899) (lf 3391845) (lf 122060555943968) (lf 548899)) (node (lf 11879653541) (lf 1080966172666970140) (lf 11879653541) (lf 11879653541)) (node (lf 44535523106831) (lf 8486529196882861523002) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927759) (lf 2056414) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624270987) (lf 125353251864604) (lf 104465953177656) (lf 13624270987)) (node (lf 1369121227842846736) (lf 11677630510) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 9076770979996205891734) (lf 8486529212276024311894) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566565) (lf 999881590177972238) (lf 8389566565) (lf 8389566565))) (node (node (lf 810731505810817156) (lf 16643981319) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124557991190806554) (lf 9371864822732938641460) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709890961617) (lf 1022405086275698708) (lf 123709890961617) (lf 123709890961617)) (node (lf 14093884496544902529086) (lf 7010483405318030360596) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4228079639) (lf 139647037456474) (lf 4228079639) (lf 4228079639)) (node (lf 98531217821732469624815622) (lf 17046683732) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608659657) (lf 1022435873675477028) (lf 128108608659657) (lf 128108608659657)) (node (lf 3359035) (lf 14765178902) (lf 3359035) (lf 3359035)))) (node (node (node (lf 106501) (lf 3408241) (lf 855774093315112996) (lf 106501)) (node (lf 12550791339) (lf 136347495546908) (lf 12550791339) (lf 12550791339)) (node (lf 123709085556937) (lf 963882476483821644) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129454063665) (lf 7969660049559096819724) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 79174434898054) (lf 11678048302) (lf 1802300) (lf 79174434898054)) (node (lf 3959857203) (lf 9150422825756193669166) (lf 3959857203) (lf 3959857203)) (node (lf 103971162662587912732344344) (lf 8855464099248444571744) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8121147479) (lf 7674584203072756809742) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214797333) (lf 1144016568389681159) (lf 2214797333) (lf 2214797333)) (node (lf 69823216705583) (lf 8855464075059188760628) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876069) (lf 1022408384944848918) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 96766955749396) (lf 3211529) (lf 3211529))) (node (node (lf 123156108083344) (lf 1135039056419192944) (lf 123156108083344) (lf 123156108083344)) (node (lf 5973352521) (lf 126458870415456) (lf 5973352521) (lf 5973352521)) (node (lf 909421) (lf 1022431476434206768) (lf 909421) (lf 909421)) (node (lf 3342661) (lf 96767358402586) (lf 3342661) (lf 3342661)))) (node (node (node (lf 204817) (lf 3187075) (lf 11140562982) (lf 204817)) (node (lf 129754184581260) (lf 125351037190172) (lf 129754184581260) (lf 129754184581260)) (node (lf 14430134467) (lf 136347495645262) (lf 14430134467) (lf 14430134467)) (node (lf 974965) (lf 999887087601975308) (lf 974965) (lf 974965))) (node (node (lf 11879456911) (lf 98961684070405) (lf 999913479639531588) (lf 11879456911)) (node (lf 93091568025198314593337364) (lf 1080959575597465646) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9150593986187843141784) (lf 9372081028500401651824) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 13872496542763149099064) (lf 1044913185855340558) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1269787) (lf 139646903238734) (lf 1269787) (lf 1269787)) (node (lf 104465954111648) (lf 123157785346106) (lf 104465954111648) (lf 104465954111648)) (node (lf 57731273252903) (lf 1022418280818081818) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162391) (lf 999917874464882708) (lf 3162391) (lf 3162391))) (node (node (lf 10773348927599102173188) (lf 918833285130780700) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 6107553867) (lf 139654083887216) (lf 6107553867) (lf 6107553867)) (node (lf 1958115) (lf 127558583386172) (lf 1958115) (lf 1958115)) (node (lf 3211601) (lf 104463939911706) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1384593) (lf 1105925) (lf 990896383437815856) (lf 1384593)) (node (lf 131403519221927) (lf 1117024657037197340) (lf 131403519221927) (lf 131403519221927)) (node (lf 122610110882003) (lf 131948912263252) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056439) (lf 14765096972) (lf 2056439) (lf 2056439))) (node (node (lf 10403111059) (lf 1089620) (lf 14899789894) (lf 10403111059)) (node (lf 1405189058262794264) (lf 12080283700) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 15034212566) (lf 1044959917515800588) (lf 15034212566) (lf 15034212566)) (node (lf 1007675) (lf 14899331086) (lf 1007675) (lf 1007675))) (node (node (lf 33537051025421) (lf 1026938371845161046) (lf 33537051025421) (lf 33537051025421)) (node (lf 97926090784102505085681668) (lf 688206) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500755045) (lf 1022418281220735008) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162407) (lf 87970996813846) (lf 3162407) (lf 3162407))) (node (node (lf 1035923583015338118) (lf 737308) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301381) (lf 1144016568389845050) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175177957) (lf 124809335406672) (lf 16175177957) (lf 16175177957)) (node (lf 3277145) (lf 990888685782564896) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597573) (lf 3359079) (lf 14899478560) (lf 1597573)) (node (lf 15637815465) (lf 112155823800348) (lf 15637815465) (lf 15637815465)) (node (lf 12322920480632667160590) (lf 9371981919621785370682) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7449731119) (lf 6124958620587021942796) (lf 7449731119) (lf 7449731119))) (node (node (lf 1155085) (lf 131950321729564) (lf 14765457464) (lf 1155085)) (node (lf 16174686383) (lf 125356003328046) (lf 16174686383) (lf 16174686383)) (node (lf 53332287348821) (lf 1135030259721961562) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852564533) (lf 7010456380421731205134) (lf 7852564533) (lf 7852564533))) (node (node (lf 5838675991) (lf 16912449543) (lf 5838675991) (lf 5838675991)) (node (lf 1126004372998078634) (lf 98962086985780) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1013431976714764496) (lf 1022418280415428628) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 140204310257855) (lf 999887088138846228) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1288063580436119566) (lf 1035953267547095140) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 1035937878814244998) (lf 126458199326806) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136905372803301) (lf 1022418281623388198) (lf 136905372803301) (lf 136905372803301)) (node (lf 3506491) (lf 6493974574551758274586) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1155205) (lf 3506545) (lf 118758262374436) (lf 1155205)) (node (lf 11879669925) (lf 6040485916) (lf 11879669925) (lf 11879669925)) (node (lf 132506252353737) (lf 1117004865827717196) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074449) (lf 693631312455745548) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1140973581) (lf 95666437783598) (lf 108864402407486) (lf 1140973581)) (node (lf 12148170899) (lf 918829987535618094) (lf 12148170899) (lf 12148170899)) (node (lf 103972048137830297449857048) (lf 9371981942711529554020) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 17114800375) (lf 990883187016384526) (lf 17114800375) (lf 17114800375))) (node (node (lf 5972959257) (lf 1117004865827602437) (lf 5972959257) (lf 5972959257)) (node (lf 17114325179) (lf 9150620987438333214772) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076773038304280644) (lf 1022425977131155478) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326217) (lf 855765297222090772) (lf 3326217) (lf 3326217))) (node (node (lf 3422855203) (lf 1144050653720461432) (lf 3422855203) (lf 3422855203)) (node (lf 14027399367) (lf 139653010145376) (lf 14027399367) (lf 14027399367)) (node (lf 1007727) (lf 15235153968) (lf 1007727) (lf 1007727)) (node (lf 3260743) (lf 101165404979226) (lf 3260743) (lf 3260743)))) (node (node (node (lf 598041) (lf 3416479) (lf 990906278371524646) (lf 598041)) (node (lf 34637904994343) (lf 138546787336220) (lf 34637904994343) (lf 34637904994343)) (node (lf 46734814781461) (lf 1117019159478976590) (lf 46734814781461) (lf 46734814781461)) (node (lf 974947) (lf 7010510422517748121612) (lf 974947) (lf 974947))) (node (node (lf 14026940557) (lf 1116991672560844852) (lf 118760409858116) (lf 14026940557)) (node (lf 101716973625493) (lf 8486529190285791756334) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558312547386998810) (lf 1022399588180606988) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 136905641238713) (lf 999903580410855438) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6107389979) (lf 9060434004) (lf 6107389979) (lf 6107389979)) (node (lf 13356277955) (lf 136351925076026) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563297027211302) (lf 936833391532834842) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3326231) (lf 14765162516) (lf 3326231) (lf 3326231))) (node (node (lf 15369412773) (lf 98962086723612) (lf 15369412773) (lf 15369412773)) (node (lf 112163810721930) (lf 918836583800078394) (lf 112163810721930) (lf 112163810721930)) (node (lf 1859787) (lf 15235268670) (lf 1859787) (lf 1859787)) (node (lf 3375445) (lf 999917874867535898) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1646761) (lf 98959536390151) (lf 108863462883376) (lf 1646761)) (node (lf 105015105872015) (lf 1144050653250650140) (lf 105015105872015) (lf 105015105872015)) (node (lf 122610110881943) (lf 1144037459110920276) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056419) (lf 666610814203101198) (lf 2056419) (lf 2056419))) (node (node (lf 14161240211) (lf 15033491552) (lf 14765654096) (lf 14161240211)) (node (lf 16711622837) (lf 125356405981236) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 1022401787338113038) (lf 1843297) (lf 1843297)) (node (lf 2072701) (lf 990874391325884436) (lf 2072701) (lf 2072701))) (node (node (lf 33537050976269) (lf 1117010363385823237) (lf 33537050976269) (lf 33537050976269)) (node (lf 125907840344261) (lf 15301640270) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454243881) (lf 1022435873407041568) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457327) (lf 999900282412793878) (lf 3457327) (lf 3457327))) (node (node (lf 3825541159) (lf 16107044892) (lf 3825541159) (lf 3825541159)) (node (lf 130306155323533) (lf 1080966172667183162) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484325) (lf 16846028880) (lf 16980484325) (lf 16980484325)) (node (lf 3391835) (lf 855771894291857440) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 999903581618815008) (lf 90119)) (node (lf 3825606697) (lf 102259816349724) (lf 3825606697) (lf 3825606697)) (node (lf 8707854109071898132676) (lf 1026922976333479994) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941709) (lf 16846094424) (lf 1941709) (lf 1941709))) (node (node (lf 2885787659) (lf 5234720773) (lf 122060556075056) (lf 2885787659)) (node (lf 8781442908838841073806) (lf 810743596478529582) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609976631447) (lf 1135033558256894036) (lf 122609976631447) (lf 122609976631447)) (node (lf 1728691) (lf 81373390077966) (lf 1728691) (lf 1728691))) (node (node (lf 46732801187861) (lf 15436144742) (lf 14899937368) (lf 46732801187861)) (node (lf 34638710399003) (lf 837768491972378676) (lf 34638710399003) (lf 34638710399003)) (node (lf 1585320401054597152) (lf 124809334865934) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 14020088513050675347516) (lf 7674539170375017906196) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2214813719) (lf 126452897726554) (lf 2214813719) (lf 2214813719)) (node (lf 1026932878649892996) (lf 17046683726) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66527500738601) (lf 16845635616) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309873) (lf 990896381692985366) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204363) (lf 3309929) (lf 6789194542823244169252) (lf 1204363)) (node (lf 3959775267) (lf 1117004865827602460) (lf 3959775267) (lf 3959775267)) (node (lf 62128917192783) (lf 9372080998813587701818) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911023) (lf 78074720927756) (lf 16040911023) (lf 16040911023))) (node (node (lf 13758472331) (lf 138547525812252) (lf 122059078811708) (lf 13758472331)) (node (lf 16174686377) (lf 139649654702126) (lf 16174686377) (lf 16174686377)) (node (lf 53332287332425) (lf 1080990361923141722) (lf 53332287332425) (lf 53332287332425)) (node (lf 16980549861) (lf 6493974567954688507918) (lf 16980549861) (lf 16980549861))) (node (node (lf 117657945956486) (lf 17046757502) (lf 117657945956486) (lf 117657945956486)) (node (lf 33539064504349) (lf 1080962874132348980) (lf 33539064504349) (lf 33539064504349)) (node (lf 1013430876934635680) (lf 1022431474555158548) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 1148555359906676926) (lf 8560027921910960783380) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 6509830173) (lf 1117018059967332359) (lf 6509830173) (lf 6509830173)) (node (lf 4899528773) (lf 15301640282) (lf 4899528773) (lf 4899528773)) (node (lf 136905372803241) (lf 1022435873809694758) (lf 136905372803241) (lf 136905372803241)) (node (lf 3309885) (lf 990879889286758426) (lf 3309885) (lf 3309885)))) (node (node (node (lf 188423) (lf 3506547) (lf 8560081975002093977638) (lf 188423)) (node (lf 15906250893) (lf 136347495596060) (lf 15906250893) (lf 15906250893)) (node (lf 1080987069898653840) (lf 6040485966) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132506789224625) (lf 84671790792716) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3288473613) (lf 1116988373152940037) (lf 1044956072580546622) (lf 3288473613)) (node (lf 31339638579221) (lf 1116988373153202222) (lf 31339638579221) (lf 31339638579221)) (node (lf 136903762043033) (lf 9372081021903331885156) (lf 136903762043033) (lf 136903762043033)) (node (lf 16577781975) (lf 96766553096206) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563877015) (lf 123154228576334) (lf 14563877015) (lf 14563877015)) (node (lf 12819308705) (lf 9372062981116543303732) (lf 12819308705) (lf 12819308705)) (node (lf 134705543946405) (lf 1044959918186889238) (lf 134705543946405) (lf 134705543946405)) (node (lf 3326221) (lf 999903580813508628) (lf 3326221) (lf 3326221))) (node (node (lf 12013838499) (lf 11677319196) (lf 12013838499) (lf 12013838499)) (node (lf 15638012101) (lf 139653278580836) (lf 15638012101) (lf 15638012101)) (node (lf 614443) (lf 1022435875017654328) (lf 614443) (lf 614443)) (node (lf 3457357) (lf 1044919782925107226) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1384583) (lf 3359103) (lf 127554489745446) (lf 1384583)) (node (lf 91277957943850287122169870) (lf 1080989262411497500) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12544308436063486509076) (lf 1026938369496236116) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 679987) (lf 96766418878476) (lf 679987) (lf 679987))) (node (node (lf 1543675923) (lf 12483338298) (lf 7969930297422576746566) (lf 1543675923)) (node (lf 1098979476296319124) (lf 9150620984139798331438) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15034196172) (lf 1022418279878557708) (lf 15034196172) (lf 15034196172)) (node (lf 1121531563521802424) (lf 108861181181966) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 102264984453258) (lf 136347495596039) (lf 102264984453258) (lf 102264984453258)) (node (lf 8338874188302428700867) (lf 13690945612) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805189808295) (lf 1044959918455324698) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522847) (lf 990876590483390486) (lf 3522847) (lf 3522847))) (node (node (lf 88859811084653856798556166) (lf 1135006070465789980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124497688531386380) (lf 9371864826031473524794) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941613) (lf 1022435875957178438) (lf 1941613) (lf 1941613)) (node (lf 3408215) (lf 14899429402) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548875) (lf 3490145) (lf 990906277968871456) (lf 548875)) (node (lf 11879653543) (lf 1008908577555300380) (lf 11879653543) (lf 11879653543)) (node (lf 8707854107422429315212) (lf 1135009369000984634) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211023) (lf 127558584352872) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624254603) (lf 117656804573212) (lf 855785088431390776) (lf 13624254603)) (node (lf 1450033) (lf 102266258800686) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571270) (lf 1144050653250650196) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121131109) (lf 7010438366023221690382) (lf 8121131109) (lf 8121131109))) (node (node (lf 83418980840616371656237060) (lf 16107233392) (lf 15571075176) (lf 83418980840616371656237060)) (node (lf 94905178124558541550665754) (lf 9371783757939645825076) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025179345) (lf 16845488142) (lf 123710025179345) (lf 123710025179345)) (node (lf 1139548161054703836) (lf 84672327663636) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 4228128791) (lf 138546787336199) (lf 4228128791) (lf 4228128791)) (node (lf 56630687948871) (lf 16107044948) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751488355205353373736) (lf 1022424878559035428) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3227961) (lf 990906277297782806) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1597587) (lf 3457387) (lf 990893084097576996) (lf 1597587)) (node (lf 1532075) (lf 123151745400860) (lf 1532075) (lf 1532075)) (node (lf 101553310987325458780586000) (lf 1080976068271833164) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129856913489) (lf 7010429357724455305228) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 43433863553039) (lf 139647037456412) (lf 122060286918716) (lf 43433863553039)) (node (lf 16174686377) (lf 8412553062806469427246) (lf 16174686377) (lf 16174686377)) (node (lf 66526963769417) (lf 1144050653250650202) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023543) (lf 990879888481452046) (lf 2023543) (lf 2023543))) (node (node (lf 2214797335) (lf 1116994971095728186) (lf 2214797335) (lf 2214797335)) (node (lf 1423171021246464028) (lf 9298167918430513791028) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 1892579) (lf 15234924564) (lf 1892579) (lf 1892579)) (node (lf 3514795) (lf 91269397528596) (lf 3514795) (lf 3514795))) (node (node (lf 10625756950164750401552) (lf 1080990363466727526) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5436416069) (lf 16912449626) (lf 5436416069) (lf 5436416069)) (node (lf 9150634525732254580904) (lf 16845684774) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3195205) (lf 7010510430214329516058) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1237127) (lf 3424633) (lf 101166210285606) (lf 1237127)) (node (lf 1062946280492531852) (lf 1026938369496236060) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 5839167571) (lf 139646433132622) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919390896) (lf 7674566187574735667212) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5436219409) (lf 1144009971924451374) (lf 999907982081310788) (lf 5436219409)) (node (lf 31339638464533) (lf 1116988373153251374) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008925627905540248) (lf 9372063008604333998182) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 13872496543863466164312) (lf 855761998687207438) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12416458905) (lf 131950321729614) (lf 12416458905) (lf 12416458905)) (node (lf 12752191664) (lf 12482936890) (lf 12752191664) (lf 12752191664)) (node (lf 9003056068993060733092) (lf 1130491477735243802) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277077) (lf 108861583835156) (lf 3277077) (lf 3277077))) (node (node (lf 55528894308389) (lf 1135002771930857500) (lf 55528894308389) (lf 55528894308389)) (node (lf 1663051) (lf 139653412798566) (lf 1663051) (lf 1663051)) (node (lf 2056429) (lf 124808529051708) (lf 2056429) (lf 2056429)) (node (lf 3440975) (lf 990896381961420826) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1384581) (lf 3473791) (lf 120958090706992) (lf 1384581)) (node (lf 97318524510351) (lf 1080990361923141660) (lf 97318524510351) (lf 97318524510351)) (node (lf 12618104419557713788998) (lf 1144031961552699476) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2007267) (lf 999903580276637708) (lf 2007267) (lf 2007267))) (node (node (lf 10403094675) (lf 638981) (lf 8560262136579375169606) (lf 10403094675)) (node (lf 1515577) (lf 102266661453876) (lf 1515577) (lf 1515577)) (node (lf 138553499295948) (lf 1022431474018287628) (lf 138553499295948) (lf 138553499295948)) (node (lf 1024123) (lf 1044956069359321102) (lf 1024123) (lf 1024123))) (node (node (lf 33537319477275) (lf 117653784674309) (lf 33537319477275) (lf 33537319477275)) (node (lf 55530505183301) (lf 136353133035596) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870067985174806694) (lf 1022408385615937568) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195173) (lf 7969714098252183502870) (lf 3195173) (lf 3195173))) (node (node (lf 8486285992611741450374) (lf 639004) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121509793849541) (lf 1035930175722340410) (lf 121509793849541) (lf 121509793849541)) (node (lf 8389501029) (lf 15235334214) (lf 8389501029) (lf 8389501029)) (node (lf 3178841) (lf 747685503100567584) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 1044956070567280672) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 1116994970222805020) (lf 12416524453) (lf 12416524453)) (node (lf 12322920481182758551622) (lf 9371972912422530613306) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7449927727) (lf 15570108515) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476885643) (lf 125353386082332) (lf 108863999754296) (lf 11476885643)) (node (lf 11216124826914795094032) (lf 117659421818926) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076798002144061472918) (lf 9150611998930776129622) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566549) (lf 82472901722126) (lf 8389566549) (lf 8389566549))) (node (node (lf 98966046916740) (lf 16644104312) (lf 98966046916740) (lf 98966046916740)) (node (lf 105015911276699) (lf 1135006070466002996) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709890961569) (lf 1022407285298987028) (lf 123709890961569) (lf 123709890961569)) (node (lf 1720444884832141374) (lf 7674566191972782178324) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 4228079631) (lf 1026943869403299936) (lf 4228079631) (lf 4228079631)) (node (lf 98531217821735768226848774) (lf 14362034262) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136905372803303) (lf 1044959919126413348) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391803) (lf 1044957169407819798) (lf 3391803) (lf 3391803)))) (node (node (node (lf 172037) (lf 3441009) (lf 120957285400612) (lf 172037)) (node (lf 11745452171) (lf 138546787237916) (lf 11745452171) (lf 11745452171)) (node (lf 132506252353741) (lf 8486466156383682871372) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510992464) (lf 990873291277369356) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 95667176464518) (lf 837765197128482862) (lf 1818684) (lf 95667176464518)) (node (lf 3959840787) (lf 9297996778346138517550) (lf 3959840787) (lf 3959840787)) (node (lf 103972048137830297584173080) (lf 8855473106447699329120) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 8523800679) (lf 8560027918612425900046) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825410069) (lf 112155421147141) (lf 3825410069) (lf 3825410069)) (node (lf 8523341883) (lf 9150611980239078457396) (lf 8523341883) (lf 8523341883)) (node (lf 59930430971973) (lf 1022413882503069718) (lf 59930430971973) (lf 59930430971973)) (node (lf 3227913) (lf 7010591491709087449108) (lf 3227913) (lf 3227913))) (node (node (lf 1335331) (lf 1144046255673950320) (lf 1335331) (lf 1335331)) (node (lf 7047094345) (lf 131956428636256) (lf 7047094345) (lf 7047094345)) (node (lf 893003) (lf 1022435874480783408) (lf 893003) (lf 893003)) (node (lf 3162439) (lf 7969822186842263846938) (lf 3162439) (lf 3162439)))) (node (node (node (lf 335889) (lf 3219847) (lf 990896382766727206) (lf 335889)) (node (lf 1433647) (lf 126450683035676) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 138546787336270) (lf 14430134419) (lf 14430134419)) (node (lf 958563) (lf 87970325725196) (lf 958563) (lf 958563))) (node (node (lf 14026940559) (lf 1026919680013271092) (lf 8560226106682844512324) (lf 14026940559)) (node (lf 93091568025196665124454420) (lf 1116988373153300526) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1117015867454455960) (lf 9372081032898448162936) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136905775456473) (lf 9529950222) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3959660571) (lf 139646433083399) (lf 3959660571) (lf 3959660571)) (node (lf 12349472928) (lf 125356808634426) (lf 12349472928) (lf 12349472928)) (node (lf 65427854647335) (lf 1130504671874973722) (lf 65427854647335) (lf 65427854647335)) (node (lf 3211543) (lf 118757188632596) (lf 3211543) (lf 3211543))) (node (node (lf 12148056227) (lf 98961281417244) (lf 12148056227) (lf 12148056227)) (node (lf 6107521091) (lf 138555109113976) (lf 6107521091) (lf 6107521091)) (node (lf 2056431) (lf 1859644) (lf 2056431) (lf 2056431)) (node (lf 3244369) (lf 108861986488346) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1646737) (lf 9060335621) (lf 104465416306736) (lf 1646737)) (node (lf 105015240155279) (lf 1135039055815114780) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311441748167) (lf 136347495645268) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023651) (lf 14899314700) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 14362001413) (lf 127556637229126) (lf 12013723795)) (node (lf 11511308765289616048152) (lf 117659824472116) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 139653010940118) (lf 15234859020) (lf 139653010940118) (lf 139653010940118)) (node (lf 2072827) (lf 127552879132686) (lf 2072827) (lf 2072827))) (node (node (lf 18143888187405) (lf 1035945571099918422) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926681079912863791333380) (lf 14362001486) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273498665) (lf 124805307662368) (lf 57731273498665) (lf 57731273498665)) (node (lf 3309863) (lf 90170020102166) (lf 3309863) (lf 3309863))) (node (node (lf 1384489) (lf 15033171996) (lf 1384489) (lf 1384489)) (node (lf 114912724033677) (lf 963872580610719802) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980517101) (lf 124809469624400) (lf 16980517101) (lf 16980517101)) (node (lf 3293529) (lf 96767761055776) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1138823) (lf 3408231) (lf 127554087092256) (lf 1138823)) (node (lf 15637881001) (lf 112156226453532) (lf 15637881001) (lf 15637881001)) (node (lf 1712209) (lf 9298239979323086733370) (lf 1712209) (lf 1712209)) (node (lf 16175194343) (lf 6493893502061884063756) (lf 16175194343) (lf 16175194343))) (node (node (lf 42333143965709) (lf 131948911755271) (lf 14899675192) (lf 42333143965709)) (node (lf 11879702697) (lf 126455514972206) (lf 11879702697) (lf 11879702697)) (node (lf 66526426882133) (lf 1035953265466703962) (lf 66526426882133) (lf 66526426882133)) (node (lf 7852433461) (lf 7969687072256372719630) (lf 7852433461) (lf 7852433461))) (node (node (lf 10256777027746147745798) (lf 16912539772) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1126004372998078618) (lf 1026919677798547508) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8302034753247350751392) (lf 124804502355988) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 140203773386943) (lf 87970862596116) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1288063580033433614) (lf 1035953267681312868) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 8486466154191170060422) (lf 131955757547606) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789388489) (lf 124805710315558) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522875) (lf 720660606801412122) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1220741) (lf 3359091) (lf 14899511332) (lf 1220741)) (node (lf 11879669901) (lf 123151745450012) (lf 11879669901) (lf 11879669901)) (node (lf 132506252353681) (lf 1144026463994593356) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192074417) (lf 7674539165976971395084) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2214731791) (lf 963865986829303854) (lf 114361960628286) (lf 2214731791)) (node (lf 12550824099) (lf 8412634127599762243630) (lf 12550824099) (lf 12550824099)) (node (lf 123709622509769) (lf 9298240002412830916708) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712130791) (lf 91268994875406) (lf 16712130791) (lf 16712130791))) (node (node (lf 5973155865) (lf 1144026464464650316) (lf 5973155865) (lf 5973155865)) (node (lf 17114325167) (lf 9371981916323250487348) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304280612) (lf 1022431474689376278) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195149) (lf 936830091722719252) (lf 3195149) (lf 3195149))) (node (node (lf 2886000675) (lf 1144052852273938437) (lf 2886000675) (lf 2886000675)) (node (lf 14564270279) (lf 126459138850916) (lf 14564270279) (lf 14564270279)) (node (lf 909387) (lf 16845766704) (lf 909387) (lf 909387)) (node (lf 3293511) (lf 855768595756974106) (lf 3293511) (lf 3293511)))) (node (node (node (lf 598057) (lf 3441021) (lf 114360350015526) (lf 598057)) (node (lf 26941189316623) (lf 139646433181724) (lf 26941189316623) (lf 26941189316623)) (node (lf 48933972254741) (lf 1117024657037197390) (lf 48933972254741) (lf 48933972254741)) (node (lf 974931) (lf 91268860657676) (lf 974931) (lf 974931))) (node (node (lf 11879587985) (lf 1116991671687872519) (lf 122060556238916) (lf 11879587985)) (node (lf 134702591025317) (lf 8855464071760653877294) (lf 134702591025317) (lf 134702591025317)) (node (lf 12765696388194831515674) (lf 1022401787203895308) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 136905641107641) (lf 104463134605326) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 102264984453258) (lf 125351037140997) (lf 102264984453258) (lf 102264984453258)) (node (lf 13624713411) (lf 138550948364346) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777095) (lf 1022431474957811738) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375389) (lf 14899380244) (lf 3375389) (lf 3375389))) (node (node (lf 8412526037914533249156) (lf 1026919677798285340) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679437) (lf 918836584202731578) (lf 1679437) (lf 1679437)) (node (lf 1859755) (lf 16845881406) (lf 1859755) (lf 1859755)) (node (lf 3391829) (lf 118757591285786) (lf 3391829) (lf 3391829)))) (node (node (node (lf 7379454317793767374980) (lf 98965106622492) (lf 990906279042613296) (lf 7379454317793767374980)) (node (lf 131403384938639) (lf 1144052852273938460) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804250415303) (lf 1080989262411497556) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056403) (lf 7010429358823966933006) (lf 2056403) (lf 2056403))) (node (node (lf 7748434236364146507923) (lf 15301640197) (lf 14899871824) (lf 7748434236364146507923)) (node (lf 16711622825) (lf 131953475846196) (lf 16711622825) (lf 16711622825)) (node (lf 53332287299617) (lf 1022405085873045518) (lf 53332287299617) (lf 53332287299617)) (node (lf 1711436586065756268) (lf 999881590580625428) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10478020867438799962132) (lf 1117010364392734806) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 918844288368394372) (lf 15435874382) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66527500755017) (lf 124809335013408) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506479) (lf 101165136543766) (lf 3506479) (lf 3506479))) (node (node (lf 7046766631) (lf 16643981340) (lf 7046766631) (lf 7046766631)) (node (lf 130306960629957) (lf 1116994970223018042) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906676941) (lf 124809335472216) (lf 15906676941) (lf 15906676941)) (node (lf 3440987) (lf 936836688792485920) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 155655) (lf 3375457) (lf 104464342564896) (lf 155655)) (node (lf 7046832169) (lf 102260219002908) (lf 7046832169) (lf 7046832169)) (node (lf 8117504253868195217548) (lf 1035930175722438714) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 127558584336488) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 9060335644) (lf 14765391920) (lf 9597722763)) (node (lf 8781505959783715651726) (lf 8412526041208705155118) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 135804653068487) (lf 1117024657037197396) (lf 135804653068487) (lf 135804653068487)) (node (lf 9224480056518695862450) (lf 5682272792713718054926) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 83417800140907063963435012) (lf 16107044869) (lf 127557845188696) (lf 83417800140907063963435012)) (node (lf 33539064487979) (lf 837768492777685044) (lf 33539064487979) (lf 33539064487979)) (node (lf 123710025212121) (lf 138003608616974) (lf 123710025212121) (lf 123710025212121)) (node (lf 1139548161054703836) (lf 7969687075554907602964) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 2214813711) (lf 131950321729626) (lf 2214813711) (lf 2214813711)) (node (lf 1630279) (lf 737364) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 1022408385884373028) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375413) (lf 999903580947726358) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335435) (lf 3342697) (lf 8560081973902582349860) (lf 1335435)) (node (lf 3959775243) (lf 1135019264605519900) (lf 3959775243) (lf 3959775243)) (node (lf 53331750412305) (lf 112155823816780) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718383) (lf 5682263784414951669772) (lf 17114718383) (lf 17114718383))) (node (node (lf 13758505101) (lf 139646432673797) (lf 13288128572) (lf 13758505101)) (node (lf 1450129) (lf 7527109347266800336942) (lf 1450129) (lf 1450129)) (node (lf 66526963769429) (lf 1117019159478976602) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980549813) (lf 720654009731645454) (lf 16980549813) (lf 16980549813))) (node (node (lf 117657878806662) (lf 1026922978548154426) (lf 117657878806662) (lf 117657878806662)) (node (lf 68723570860085) (lf 1116991671688183860) (lf 68723570860085) (lf 68723570860085)) (node (lf 827491) (lf 1022435872601735188) (lf 827491) (lf 827491)) (node (lf 9408965512754617893054) (lf 90169885884436) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6509830169) (lf 1144039658604183652) (lf 6509830169) (lf 6509830169)) (node (lf 5436416071) (lf 15435874394) (lf 5436416071) (lf 5436416071)) (node (lf 9150666052579048063176) (lf 138003608813606) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3350935) (lf 999887088541499418) (lf 3350935) (lf 3350935)))) (node (node (node (lf 319495) (lf 3252619) (lf 96768163708966) (lf 319495)) (node (lf 15906152589) (lf 138546787287068) (lf 15906152589) (lf 15906152589)) (node (lf 1080987069898621072) (lf 125351037141070) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1085498367919587536) (lf 6493974566855176880140) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5435957261) (lf 1116988374025961518) (lf 14765506622) (lf 5435957261)) (node (lf 33538661834773) (lf 1135002771931119662) (lf 33538661834773) (lf 33538661834773)) (node (lf 136904298930377) (lf 9298240003512342544486) (lf 136904298930377) (lf 136904298930377)) (node (lf 2039929) (lf 990893082621181966) (lf 2039929) (lf 2039929))) (node (node (lf 10805780629) (lf 125353251864654) (lf 10805780629) (lf 10805780629)) (node (lf 12819243169) (lf 9372080995515052818484) (lf 12819243169) (lf 12819243169)) (node (lf 9003074085041039229124) (lf 15234940950) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178773) (lf 104463537258516) (lf 3178773) (lf 3178773))) (node (node (lf 11476983971) (lf 95662746484764) (lf 11476983971) (lf 11476983971)) (node (lf 14564335817) (lf 131956831289446) (lf 14564335817) (lf 14564335817)) (node (lf 109412288176133264657432618) (lf 1044959920468590648) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3490125) (lf 10335256602) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1646727) (lf 3383707) (lf 990893084902883376) (lf 1646727)) (node (lf 91277957943849737030778894) (lf 1117018059967332380) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761367) (lf 1035945568885194836) (lf 1761367) (lf 1761367)) (node (lf 111830139851395718072385586) (lf 101164465455116) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812111379) (lf 12483354682) (lf 990906280519008326) (lf 1812111379)) (node (lf 9002839869819446395028) (lf 9298239972726016966702) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16913268957) (lf 124803965485068) (lf 16913268957) (lf 16913268957)) (node (lf 9187586568371679461560) (lf 114358739402766) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 102264984453258) (lf 139646903238740) (lf 102264984453258) (lf 102264984453258)) (node (lf 1613893) (lf 125358016593996) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394310) (lf 10335576090) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211553) (lf 999883789738131478) (lf 3211553) (lf 3211553))) (node (node (lf 10847144904496058220550) (lf 1144013269854748700) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12249124496039062568972) (lf 102260219166778) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584194661) (lf 124809335324742) (lf 7584194661) (lf 7584194661)) (node (lf 3424599) (lf 127553684439066) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286739) (lf 3514795) (lf 114359947362336) (lf 286739)) (node (lf 12416524455) (lf 1026922976333217820) (lf 12416524455) (lf 12416524455)) (node (lf 8707854109071898083468) (lf 1144016568389943354) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584210991) (lf 1818723) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403045515) (lf 6040027141) (lf 120958627577912) (lf 10403045515)) (node (lf 62125695688745) (lf 112161863598126) (lf 62125695688745) (lf 62125695688745)) (node (lf 8191327264458147414166) (lf 1144052852273938516) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121131093) (lf 7305586271203111387150) (lf 8121131093) (lf 8121131093))) (node (node (lf 810731505810817156) (lf 16643981317) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124558541550600218) (lf 918833285667848244) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123710025179297) (lf 1022399588717477908) (lf 123710025179297) (lf 123710025179297)) (node (lf 2089087) (lf 6493974571253223391252) (lf 2089087) (lf 2089087))) (node (node (lf 4228128783) (lf 139646903238746) (lf 4228128783) (lf 4228128783)) (node (lf 98530627489893313900199942) (lf 16643981396) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789404901) (lf 1022425978070679588) (lf 132506789404901) (lf 132506789404901)) (node (lf 3277113) (lf 114359276273686) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597603) (lf 3285391) (lf 8560118002699601379364) (lf 1597603)) (node (lf 1400971) (lf 125351037091868) (lf 1400971) (lf 1400971)) (node (lf 101553901283135817486237712) (lf 1117004865827668044) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856716849) (lf 7231790286609372577804) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5301985295) (lf 810743599364210734) (lf 14496235580) (lf 5301985295)) (node (lf 16174686353) (lf 8486340039101441851438) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769369) (lf 1144052852273938522) (lf 66526963769369) (lf 66526963769369)) (node (lf 8523817079) (lf 999887087736193038) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825410071) (lf 1135009369605242938) (lf 3825410071) (lf 3825410071)) (node (lf 1564735) (lf 9371954894725486215220) (lf 1564735) (lf 1564735)) (node (lf 1859779) (lf 1022401787874983958) (lf 1859779) (lf 1859779)) (node (lf 3383707) (lf 7010555462912068419604) (lf 3383707) (lf 3383707))) (node (node (lf 15100813465) (lf 1117019160351539302) (lf 15100813465) (lf 15100813465)) (node (lf 5973286981) (lf 17046683738) (lf 5973286981) (lf 5973286981)) (node (lf 9150666052579047833768) (lf 1022424879364341808) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3227973) (lf 7010555466210603302938) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1368199) (lf 3449251) (lf 120957419618342) (lf 1368199)) (node (lf 129754184630412) (lf 1135024762163740700) (lf 129754184630412) (lf 129754184630412)) (node (lf 6107603027) (lf 125351037190222) (lf 6107603027) (lf 6107603027)) (node (lf 1085498367650955440) (lf 7969714092754625363980) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 9731956877) (lf 12080685108) (lf 108864805060676) (lf 9731956877)) (node (lf 33538661720085) (lf 1144009971320127534) (lf 33538661720085) (lf 33538661720085)) (node (lf 1117015867454570648) (lf 9372081023002843512934) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 13872496543863466164280) (lf 120955809005582) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14563942553) (lf 136347495546885) (lf 14563942553) (lf 14563942553)) (node (lf 12752191648) (lf 117660227125306) (lf 12752191648) (lf 12752191648)) (node (lf 9003074083391570215076) (lf 1022413882771505178) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293461) (lf 999913476418306068) (lf 3293461) (lf 3293461))) (node (node (lf 10773132748219717271556) (lf 1144009971319816220) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5302231115) (lf 136355548954736) (lf 5302231115) (lf 5302231115)) (node (lf 1941707) (lf 124809065988156) (lf 1941707) (lf 1941707)) (node (lf 3457359) (lf 999903581216161818) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1646725) (lf 3506559) (lf 122057602334768) (lf 1646725)) (node (lf 105015240155303) (lf 1117019159478976540) (lf 105015240155303) (lf 105015240155303)) (node (lf 103367511405016791359471638) (lf 125351037190228) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007251) (lf 104463000387596) (lf 2007251) (lf 2007251))) (node (node (lf 12013707411) (lf 1105998) (lf 118760544075846) (lf 12013707411)) (node (lf 1405154423310975000) (lf 112162266251316) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 140202833862871) (lf 1022435872064864268) (lf 140202833862871) (lf 140202833862871)) (node (lf 1040507) (lf 14765113358) (lf 1040507) (lf 1040507))) (node (node (lf 15944730714125) (lf 1008923973335646294) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042054213) (lf 138552156323916) (lf 55531042054213) (lf 55531042054213)) (node (lf 1908841) (lf 1022413883174158368) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 990879889018322966) (lf 3227941) (lf 3227941))) (node (node (lf 1035920284480454790) (lf 688156) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 112713566560397) (lf 1116994970222968890) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693645) (lf 16845946950) (lf 7315693645) (lf 7315693645)) (node (lf 3211609) (lf 91270202834976) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1138821) (lf 3457381) (lf 14765260832) (lf 1138821)) (node (lf 15637749925) (lf 1144016568389681180) (lf 15637749925) (lf 15637749925)) (node (lf 100949364581849158054887438) (lf 8855473085556978401338) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523735119) (lf 15571116136) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624369291) (lf 126452897726492) (lf 114361557975096) (lf 13624369291)) (node (lf 1369155862660448272) (lf 11677679662) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 9076798001593970114710) (lf 9150621006130030886998) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566517) (lf 5903651735997144842254) (lf 8389566517) (lf 8389566517))) (node (node (lf 98966248267908) (lf 16912449541) (lf 98966248267908) (lf 98966248267908)) (node (lf 105015911211163) (lf 1144013269854961716) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709890896033) (lf 1022408384810631188) (lf 123709890896033) (lf 123709890896033)) (node (lf 1720444884832075838) (lf 7969714097152671875092) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 4228046863) (lf 1035951068658057312) (lf 4228046863) (lf 4228046863)) (node (lf 127008023044291) (lf 123159664394326) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789404841) (lf 15235055652) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440955) (lf 14899396630) (lf 3440955) (lf 3440955)))) (node (node (node (lf 303109) (lf 3457393) (lf 11006345252) (lf 303109)) (node (lf 12550758563) (lf 139646433083420) (lf 12550758563) (lf 12550758563)) (node (lf 123709085556881) (lf 1035940071327088716) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510992432) (lf 81373255860236) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 95667109314694) (lf 918829990421299246) (lf 15570108476) (lf 95667109314694)) (node (lf 12550840499) (lf 9371783754641110941742) (lf 12550840499) (lf 12550840499)) (node (lf 103972048106303450790821912) (lf 9298240000213807661152) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8523800663) (lf 90169483231246) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972893717) (lf 1026932874152804428) (lf 5972893717) (lf 5972893717)) (node (lf 8523341871) (lf 9371972909123995729972) (lf 8523341871) (lf 8523341871)) (node (lf 59930430971941) (lf 1130500273559961622) (lf 59930430971941) (lf 59930430971941)) (node (lf 3260681) (lf 990893083023835156) (lf 3260681) (lf 3260681))) (node (node (lf 2617548835) (lf 1135043453861691397) (lf 2617548835) (lf 2617548835)) (node (lf 7047159881) (lf 136354475212896) (lf 7047159881) (lf 7047159881)) (node (lf 892971) (lf 138003608895536) (lf 892971) (lf 892971)) (node (lf 3211591) (lf 990893083426488346) (lf 3211591) (lf 3211591)))) (node (node (node (lf 598033) (lf 3375485) (lf 104464745218086) (lf 598033)) (node (lf 26941189349415) (lf 131948912263196) (lf 26941189349415) (lf 26941189349415)) (node (lf 117661905731730) (lf 139646433181774) (lf 117661905731730) (lf 117661905731730)) (node (lf 958547) (lf 7231862344203410636812) (lf 958547) (lf 958547))) (node (node (lf 10805715085) (lf 1026919677798285319) (lf 114362363281476) (lf 10805715085)) (node (lf 101716973740197) (lf 1135002771931217966) (lf 101716973740197) (lf 101716973740197)) (node (lf 1558312547387064394) (lf 1022395190134030348) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 136905775456441) (lf 7231979438893234110478) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6107144219) (lf 139647037456462) (lf 6107144219) (lf 6107144219)) (node (lf 1597507) (lf 126456320278586) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 124804905009178) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227927) (lf 122060555845652) (lf 3227927) (lf 3227927))) (node (node (lf 12148088997) (lf 98961684070428) (lf 12148088997) (lf 12148088997)) (node (lf 13758980291) (lf 139654620758136) (lf 13758980291) (lf 13758980291)) (node (lf 1958091) (lf 2056252) (lf 1958091) (lf 1958091)) (node (lf 3260753) (lf 990906277566218266) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1384601) (lf 95666437472284) (lf 990899681972748336) (lf 1384601)) (node (lf 131403519221903) (lf 1144046255204073500) (lf 131403519221903) (lf 131403519221903)) (node (lf 122610110881991) (lf 138546787336276) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023635) (lf 127552744914956) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 737285) (lf 8560262142076933308496) (lf 14161207443)) (node (lf 12416622761) (lf 12080332852) (lf 12416622761) (lf 12416622761)) (node (lf 17047486687) (lf 1022398488803180558) (lf 17047486687) (lf 17047486687)) (node (lf 2089211) (lf 5903633724897170210836) (lf 2089211) (lf 2089211))) (node (node (lf 33537319477269) (lf 1080981567239487574) (lf 33537319477269) (lf 33537319477269)) (node (lf 97926681115941660810297348) (lf 737358) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642343) (lf 1022425977802244128) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359023) (lf 91269531746326) (lf 3359023) (lf 3359023))) (node (node (lf 2751782949) (lf 15301640220) (lf 2751782949) (lf 2751782949)) (node (lf 130306960662733) (lf 102260621869114) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175177933) (lf 1044959922079203408) (lf 16175177933) (lf 16175177933)) (node (lf 3342681) (lf 999900283083882528) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1204359) (lf 3424615) (lf 7674593222366639472676) (lf 1204359)) (node (lf 8560118009301034123428) (lf 1008918473160097820) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 53331750412365) (lf 9372026955618059157562) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114734831) (lf 7010402336126691033100) (lf 17114734831) (lf 17114734831))) (node (node (lf 9887580933094851559428) (lf 136348368306204) (lf 127555697705016) (lf 9887580933094851559428)) (node (lf 11879702673) (lf 131953073193006) (lf 11879702673) (lf 11879702673)) (node (lf 48934106603545) (lf 1080989262411497562) (lf 48934106603545) (lf 48934106603545)) (node (lf 16980582645) (lf 990876589946519566) (lf 16980582645) (lf 16980582645))) (node (node (lf 83573018345606) (lf 17046683653) (lf 83573018345606) (lf 83573018345606)) (node (lf 1126004372998013082) (lf 1116991671688134708) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1013431976714764448) (lf 1022424877485293588) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1148555360443678942) (lf 7010501419716539875348) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1318945) (lf 1080989263955099748) (lf 1318945) (lf 1318945)) (node (lf 1035945575462789254) (lf 136353804124246) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 136904835899593) (lf 1022424878693253158) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195197) (lf 7010483408616565243930) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1351813) (lf 3391859) (lf 127554355527716) (lf 1351813)) (node (lf 11476967565) (lf 125351037141020) (lf 11476967565) (lf 11476967565)) (node (lf 1080987069898653896) (lf 9298167931624653324364) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507191877809) (lf 7969687071156861091852) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288473615) (lf 1026916381478387758) (lf 990910678028714046) (lf 3288473615)) (node (lf 12550824083) (lf 9150503890549486485550) (lf 12550824083) (lf 12550824083)) (node (lf 136904298930391) (lf 9372026978707803340900) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130775) (lf 7305703364793423233038) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268893333) (lf 1144026464598868044) (lf 10268893333) (lf 10268893333)) (node (lf 140200551866543) (lf 9150666023434607001652) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076771388835266596) (lf 1022435872735952918) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244301) (lf 120956211658772) (lf 3244301) (lf 3244301))) (node (node (lf 3422871587) (lf 1144052852743716988) (lf 3422871587) (lf 3422871587)) (node (lf 15638012103) (lf 131956697071716) (lf 15638012103) (lf 15638012103)) (node (lf 909355) (lf 124806918275128) (lf 909355) (lf 909355)) (node (lf 3342663) (lf 936833390257602586) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79791760605869320014184452) (lf 3473789) (lf 118758396592166) (lf 79791760605869320014184452)) (node (lf 34637904994319) (lf 1080987063388209180) (lf 34637904994319) (lf 34637904994319)) (node (lf 12544308436063486623812) (lf 1144046255204073550) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 974899) (lf 7010555458514021908492) (lf 974899) (lf 974899))) (node (node (lf 14027071633) (lf 1144013269854748677) (lf 14765555780) (lf 14027071633)) (node (lf 134702591025301) (lf 9150611976940543574062) (lf 134702591025301) (lf 134702591025301)) (node (lf 12765696388194831515674) (lf 1022405085738827788) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 136904835801273) (lf 999906878945787918) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10403070090) (lf 125351037140999) (lf 10403070090) (lf 10403070090)) (node (lf 14161584323) (lf 139650460008506) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777063) (lf 1022435873004388378) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490077) (lf 127553281785876) (lf 3490077) (lf 3490077))) (node (node (lf 1368103) (lf 1035926877187244060) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 918836584605384762) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056363) (lf 1022425980218163268) (lf 2056363) (lf 2056363)) (node (lf 3424597) (lf 122060555894810) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1138699) (lf 1089564) (lf 114361021104176) (lf 1138699)) (node (lf 131404458745999) (lf 98967723868206) (lf 131404458745999) (lf 131404458745999)) (node (lf 119311441649815) (lf 1117018059967332436) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056371) (lf 990873291411587086) (lf 2056371) (lf 2056371))) (node (node (lf 1220629) (lf 15301910628) (lf 127557308317776) (lf 1220629)) (node (lf 16711622809) (lf 136351522422836) (lf 16711622809) (lf 16711622809)) (node (lf 193520556769360) (lf 1022413881966198798) (lf 193520556769360) (lf 193520556769360)) (node (lf 14020088513050675347516) (lf 82473304375316) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10478020867438799962124) (lf 1144031962157006934) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8412634141899923931268) (lf 16107044942) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500754985) (lf 138003608764448) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211569) (lf 855766396733718550) (lf 3211569) (lf 3211569))) (node (node (lf 3288670245) (lf 16912449564) (lf 3288670245) (lf 3288670245)) (node (lf 121509793800333) (lf 1144016568389894202) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941733) (lf 124809469689944) (lf 1941733) (lf 1941733)) (node (lf 3473755) (lf 122056528592928) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 155659) (lf 3408225) (lf 990899680899006496) (lf 155659)) (node (lf 7046897705) (lf 963872580610506780) (lf 7046897705) (lf 7046897705)) (node (lf 8707800064226900869260) (lf 1080966172667232314) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211047) (lf 1859804) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403029131) (lf 5637373959) (lf 14899609648) (lf 10403029131)) (node (lf 8781505959783715618958) (lf 9150395804158429397038) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609976533143) (lf 1144046255204073556) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007157) (lf 5903633721598635327502) (lf 2007157) (lf 2007157))) (node (node (lf 83418980732527781374738436) (lf 16107217008) (lf 1818844) (lf 83418980732527781374738436)) (node (lf 33539064422427) (lf 8855274923874838855732) (lf 33539064422427) (lf 33539064422427)) (node (lf 123710025212113) (lf 1044959917650018318) (lf 123710025212113) (lf 123710025212113)) (node (lf 139105000128748) (lf 990876590349172756) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 4228128795) (lf 136347495645189) (lf 4228128795) (lf 4228128795)) (node (lf 56630151028807) (lf 15033172052) (lf 56630151028807) (lf 56630151028807)) (node (lf 108807751456828358694338600) (lf 1022418281489170468) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424565) (lf 104463671476246) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3359083) (lf 96768029491236) (lf 1597579)) (node (lf 1433771) (lf 1144026463994478620) (lf 1433771) (lf 1433771)) (node (lf 62127843434513) (lf 1144026463994495052) (lf 62127843434513) (lf 62127843434513)) (node (lf 1144046262788341934) (lf 6051198665889813790732) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 918813498284261508) (lf 139646903238684) (lf 122059749982268) (lf 918813498284261508)) (node (lf 1974449) (lf 837765193840148526) (lf 1974449) (lf 1974449)) (node (lf 66526426865737) (lf 1135039055815114842) (lf 66526426865737) (lf 66526426865737)) (node (lf 16443547829) (lf 7010483402019495477262) (lf 16443547829) (lf 16443547829))) (node (node (lf 1253401) (lf 1080966174076698682) (lf 1253401) (lf 1253401)) (node (lf 68723570860061) (lf 1135006070466101300) (lf 68723570860061) (lf 68723570860061)) (node (lf 843875) (lf 124809334915092) (lf 843875) (lf 843875)) (node (lf 3162371) (lf 7010510426915794632724) (lf 3162371) (lf 3162371))) (node (node (lf 6509830161) (lf 1144039658738401380) (lf 6509830161) (lf 6509830161)) (node (lf 5973286983) (lf 16107044954) (lf 5973286983) (lf 5973286983)) (node (lf 9150666052579048063144) (lf 1044959919260631078) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3547567) (lf 87971265249306) (lf 3547567) (lf 3547567)))) (node (node (node (lf 581639) (lf 3375481) (lf 990893084231794726) (lf 581639)) (node (lf 96768433094796) (lf 139646433132572) (lf 96768433094796) (lf 96768433094796)) (node (lf 8855446076609772716176) (lf 136347495596110) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1085498367919587504) (lf 720652910220017676) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3288604689) (lf 1135002772535476270) (lf 14899724350) (lf 3288604689)) (node (lf 33538930286629) (lf 95663552102446) (lf 33538930286629) (lf 33538930286629)) (node (lf 136904298930329) (lf 9372026979807314968678) (lf 136904298930329) (lf 136904298930329)) (node (lf 66528440164409) (lf 999900281875922958) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 12416393365) (lf 126452763508814) (lf 12416393365) (lf 12416393365)) (node (lf 12416589985) (lf 112162668904506) (lf 12416589985) (lf 12416589985)) (node (lf 9003074085041039229092) (lf 16845553686) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195157) (lf 107762072190996) (lf 3195157) (lf 3195157))) (node (node (lf 12013854883) (lf 95663149137948) (lf 12013854883) (lf 12013854883)) (node (lf 15638077641) (lf 136354877866086) (lf 15638077641) (lf 15638077641)) (node (lf 1958125) (lf 15235219512) (lf 1958125) (lf 1958125)) (node (lf 3359055) (lf 7674701303260138422298) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1187973) (lf 3408255) (lf 8560118009296671146032) (lf 1187973)) (node (lf 97318524510375) (lf 1135032458745249820) (lf 97318524510375) (lf 97318524510375)) (node (lf 48934106587207) (lf 1117010363385823316) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023669) (lf 855760899175579660) (lf 2023669) (lf 2023669))) (node (node (lf 3422724115) (lf 13691297868) (lf 8560226107782356140102) (lf 3422724115)) (node (lf 1098977826827436180) (lf 9372026949020989390894) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 138553499295948) (lf 1022421578413490188) (lf 138553499295948) (lf 138553499295948)) (node (lf 1121531562716496056) (lf 118756785979406) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 18143888236565) (lf 139646433132551) (lf 18143888236565) (lf 18143888236565)) (node (lf 55530505150531) (lf 126457528238156) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076870068535266394278) (lf 15234973722) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244321) (lf 84672461881366) (lf 3244321) (lf 3244321))) (node (node (lf 10847144907794660253702) (lf 12482723868) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 121510062301387) (lf 1008908577555464250) (lf 121510062301387) (lf 121510062301387)) (node (lf 8389533805) (lf 124809469542470) (lf 8389533805) (lf 8389533805)) (node (lf 3473751) (lf 990882088712699936) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 548883) (lf 3375461) (lf 118757993938976) (lf 548883)) (node (lf 15637749927) (lf 1035930175722176540) (lf 15637749927) (lf 15637749927)) (node (lf 44535523139655) (lf 9371954898024021098554) (lf 44535523139655) (lf 44535523139655)) (node (lf 8523735143) (lf 1859806) (lf 8523735143) (lf 8523735143))) (node (node (lf 11476787339) (lf 6040027143) (lf 12348522552) (lf 11476787339)) (node (lf 62125695688721) (lf 11677581358) (lf 62125695688721) (lf 62125695688721)) (node (lf 9076798002144061571222) (lf 1026938369496268886) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121131061) (lf 990874390923231246) (lf 8121131061) (lf 8121131061))) (node (node (lf 83572884127876) (lf 16644087928) (lf 83572884127876) (lf 83572884127876)) (node (lf 94905178115550791936065562) (lf 918833286070501428) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123710025113761) (lf 1022401787740766228) (lf 123710025113761) (lf 123710025113761)) (node (lf 1720444884832141422) (lf 720657308266528788) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1812127759) (lf 139646433181703) (lf 1812127759) (lf 1812127759)) (node (lf 98531217785703672605851654) (lf 16912449620) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835916005) (lf 1022431475628900388) (lf 136904835916005) (lf 136904835916005)) (node (lf 3309881) (lf 122060555862038) (lf 3309881) (lf 3309881)))) (node (node (node (lf 7158066364012550996100) (lf 3375473) (lf 101166076067876) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 131948912164892) (lf 11745452195) (lf 11745452195)) (node (lf 101553901350691461164236816) (lf 1144026463994544204) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129722695761) (lf 7674512144379207122956) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 783705509597364358) (lf 11678031918) (lf 14899970108) (lf 783705509597364358)) (node (lf 1466419) (lf 8855274920576303972398) (lf 1466419) (lf 1466419)) (node (lf 103972048137830297584173128) (lf 8486529217773582450784) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 8121147495) (lf 87970459942926) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972893719) (lf 1144016568389681157) (lf 5972893719) (lf 5972893719)) (node (lf 4228341807) (lf 8486529193584326639668) (lf 4228341807) (lf 4228341807)) (node (lf 1859747) (lf 1022405086409916438) (lf 1859747) (lf 1859747)) (node (lf 3178761) (lf 990888684977258516) (lf 3178761) (lf 3178761))) (node (node (lf 15100813457) (lf 1144040758250029158) (lf 15100813457) (lf 15100813457)) (node (lf 7047028805) (lf 125359358771296) (lf 7047028805) (lf 7047028805)) (node (lf 9150666052578913616040) (lf 1022425978875985968) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3260741) (lf 990888685379911706) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1630343) (lf 3473785) (lf 122056931246118) (lf 1630343)) (node (lf 129753781928076) (lf 123151745499164) (lf 129753781928076) (lf 129753781928076)) (node (lf 6107619411) (lf 126450683035726) (lf 6107619411) (lf 6107619411)) (node (lf 1085497268139327664) (lf 990879888347234316) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10805715087) (lf 837768495663366196) (lf 7969930296323065118788) (lf 10805715087)) (node (lf 93091568025198314593337380) (lf 1026916379263713326) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1117012018962432152) (lf 9298276037806919712880) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 13872496543863466033208) (lf 122055320633358) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14564139161) (lf 138547391594574) (lf 14564139161) (lf 14564139161)) (node (lf 12752126112) (lf 12482986042) (lf 12752126112) (lf 12752126112)) (node (lf 1892455) (lf 1130500273828397082) (lf 1892455) (lf 1892455)) (node (lf 3326229) (lf 114359142055956) (lf 3326229) (lf 3326229))) (node (node (lf 10773348921001831055364) (lf 12080021532) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6107537483) (lf 138554572243056) (lf 6107537483) (lf 6107537483)) (node (lf 1941675) (lf 15235514428) (lf 1941675) (lf 1941675)) (node (lf 3490127) (lf 8560145018799807512602) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1253521) (lf 3539327) (lf 11811651632) (lf 1253521)) (node (lf 97318524477583) (lf 1144040757645852700) (lf 97318524477583) (lf 97318524477583)) (node (lf 12618104419007622332438) (lf 126450683035732) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007219) (lf 114358605185036) (lf 2007219) (lf 2007219))) (node (node (lf 14161191059) (lf 688133) (lf 14765572166) (lf 14161191059)) (node (lf 11511308765289616048152) (lf 12080234548) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 139653010940118) (lf 124809334849548) (lf 139653010940118) (lf 139653010940118)) (node (lf 1007707) (lf 1044957168870948878) (lf 1007707) (lf 1007707))) (node (node (lf 33537051025429) (lf 1026938369496236039) (lf 33537051025429) (lf 33537051025429)) (node (lf 55531042086981) (lf 139651667968076) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243941) (lf 1130500274231050272) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309861) (lf 999887088273063958) (lf 3309861) (lf 3309861))) (node (node (lf 1035923583082487942) (lf 14362001436) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 121509793849485) (lf 1135009369000886330) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389501005) (lf 1022435876628267088) (lf 8389501005) (lf 8389501005)) (node (lf 3227993) (lf 7674638256163890004000) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1335429) (lf 3506533) (lf 1044957170078908448) (lf 1335429)) (node (lf 12416589993) (lf 112155421147164) (lf 12416589993) (lf 12416589993)) (node (lf 12322920481182758551566) (lf 9298194943326812946490) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8523735087) (lf 5903597691702104670220) (lf 8523735087) (lf 8523735087))) (node (node (lf 7453250302387237781643) (lf 131948911755269) (lf 118759604551736) (lf 7453250302387237781643)) (node (lf 1450159) (lf 123156980039726) (lf 1450159) (lf 1450159)) (node (lf 1777753) (lf 1026943867054456922) (lf 1777753) (lf 1777753)) (node (lf 7852564565) (lf 6125012664882062114830) (lf 7852564565) (lf 7852564565))) (node (node (lf 1237015) (lf 16912523388) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 963869282075836468) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709622460577) (lf 1022413882368851988) (lf 123709622460577) (lf 123709622460577)) (node (lf 14093884496544902529086) (lf 990879888884105236) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1288063580436119574) (lf 1080987064797626464) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 963880284776317062) (lf 125358687682646) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136904835915977) (lf 1022413883576811558) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473723) (lf 127553416003606) (lf 3473723) (lf 3473723)))) (node (node (node (lf 565253) (lf 3482023) (lf 8560172045895129923620) (lf 565253)) (node (lf 12550758539) (lf 117653516222492) (lf 12550758539) (lf 12550758539)) (node (lf 132505178579089) (lf 1080976068271882316) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510795824) (lf 82472767504396) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1187857) (lf 95666437734446) (lf 990900782423916606) (lf 1187857)) (node (lf 12148170915) (lf 918829987132964910) (lf 12148170915) (lf 12148170915)) (node (lf 103972048137830297584074776) (lf 9298194966416557129828) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7986798679) (lf 7305658328797149446158) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825475609) (lf 1035940073407561804) (lf 3825475609) (lf 3825475609)) (node (lf 12819325103) (lf 8855473082258443518004) (lf 12819325103) (lf 12819325103)) (node (lf 57731139018789) (lf 1130504671606538262) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293449) (lf 101165002326036) (lf 3293449) (lf 3293449))) (node (node (lf 2885984291) (lf 1144050653250650117) (lf 2885984291) (lf 2885984291)) (node (lf 13490512069) (lf 138553498501216) (lf 13490512069) (lf 13490512069)) (node (lf 909411) (lf 1044959919931719728) (lf 909411) (lf 909411)) (node (lf 3227975) (lf 999900282681229338) (lf 3227975) (lf 3227975)))) (node (node (node (lf 335897) (lf 3391869) (lf 108862791794726) (lf 335897)) (node (lf 26941189349391) (lf 136347495645212) (lf 26941189349391) (lf 26941189349391)) (node (lf 48933972369477) (lf 1135030259721961550) (lf 48933972369477) (lf 48933972369477)) (node (lf 958515) (lf 90169349013516) (lf 958515) (lf 958515))) (node (node (lf 11879456909) (lf 1080962875541815348) (lf 8560262135479863541828) (lf 11879456909)) (node (lf 99517816152213) (lf 1144009971320176686) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558312547387064346) (lf 1022398488668962828) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 136905641238745) (lf 990896381156114446) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 50031738724379) (lf 117653516222469) (lf 50031738724379) (lf 50031738724379)) (node (lf 4765294659) (lf 131953878499386) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 1022425977399590938) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293463) (lf 1044956069761974292) (lf 3293463) (lf 3293463))) (node (node (lf 15369314469) (lf 963869282075574300) (lf 15369314469) (lf 15369314469)) (node (lf 13758980235) (lf 139654889193596) (lf 13758980235) (lf 13758980235)) (node (lf 1958059) (lf 138003609010238) (lf 1958059) (lf 1958059)) (node (lf 3342673) (lf 114359544709146) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1646745) (lf 98959536390149) (lf 107763951239216) (lf 1646745)) (node (lf 105015105904783) (lf 1135043453861691420) (lf 105015105904783) (lf 105015105904783)) (node (lf 135804653084887) (lf 1080987063388209236) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023603) (lf 6124985643284297842702) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 1089626) (lf 1044956073788506192) (lf 12013756563)) (node (lf 12416622745) (lf 123157382692916) (lf 12416622745) (lf 12416622745)) (node (lf 17047478486) (lf 1022399588314824718) (lf 17047478486) (lf 17047478486)) (node (lf 2056379) (lf 7969669061156398088212) (lf 2056379) (lf 2056379))) (node (node (lf 33537319477261) (lf 1080981567373705302) (lf 33537319477261) (lf 33537319477261)) (node (lf 125907840311491) (lf 15033172046) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243913) (lf 1022431475360464928) (lf 62129454243913) (lf 62129454243913)) (node (lf 3408175) (lf 96767089967126) (lf 3408175) (lf 3408175))) (node (node (lf 3288670247) (lf 15435874332) (lf 3288670247) (lf 3288670247)) (node (lf 121510062301325) (lf 1035930175722389562) (lf 121510062301325) (lf 121510062301325)) (node (lf 1974509) (lf 15235416144) (lf 1974509) (lf 1974509)) (node (lf 3359067) (lf 101165807632416) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335431) (lf 3457383) (lf 8560036937906308562980) (lf 1335431)) (node (lf 1400875) (lf 1026932871938015260) (lf 1400875) (lf 1400875)) (node (lf 62127843434573) (lf 9298276008120105762874) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194287) (lf 7674485122781442850828) (lf 16175194287) (lf 16175194287))) (node (node (lf 81000833945388945089052676) (lf 136347495137287) (lf 12751192124) (lf 81000833945388945089052676)) (node (lf 16174686383) (lf 136351119769646) (lf 16174686383) (lf 16174686383)) (node (lf 53332287348809) (lf 1117018059967332442) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712114405) (lf 999883789201260558) (lf 16712114405) (lf 16712114405))) (node (node (lf 963853893275631750) (lf 17046741118) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1126002723126591642) (lf 1135006070466052148) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1013431976714698912) (lf 1130511268542185492) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1148555360443678910) (lf 7231862348601457147924) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 2214830105) (lf 1117018059967332357) (lf 2214830105) (lf 2214830105)) (node (lf 1035945575395639430) (lf 138552827412566) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835899561) (lf 1022425978204897318) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244349) (lf 7674566195271317061658) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1613957) (lf 3424627) (lf 6789194543922755797030) (lf 1613957)) (node (lf 11879620749) (lf 126450682986524) (lf 11879620749) (lf 11879620749)) (node (lf 1008921229187940496) (lf 9298194953222417596492) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 132507057856721) (lf 990876589812301836) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5435957263) (lf 1035923580733145134) (lf 118760007204926) (lf 5435957263)) (node (lf 1482805) (lf 9371864819434403758126) (lf 1482805) (lf 1482805)) (node (lf 123709622509721) (lf 9298276031209849946212) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114783975) (lf 7674638246268285353998) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805780631) (lf 5637783557) (lf 10805780631) (lf 10805780631)) (node (lf 139650796044462) (lf 9298239976024551850036) (lf 139650796044462) (lf 139650796044462)) (node (lf 134705812644005) (lf 124809334931478) (lf 134705812644005) (lf 134705812644005)) (node (lf 3260685) (lf 1044916484390223892) (lf 3260685) (lf 3260685))) (node (node (lf 11208532131) (lf 1144052852273938439) (lf 11208532131) (lf 11208532131)) (node (lf 14027399365) (lf 136354743648356) (lf 14027399365) (lf 14027399365)) (node (lf 811083) (lf 1022425979412856888) (lf 811083) (lf 811083)) (node (lf 3375437) (lf 120956614311962) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1187975) (lf 3506557) (lf 14765309990) (lf 1187975)) (node (lf 34637770711055) (lf 1135030259721961500) (lf 34637770711055) (lf 34637770711055)) (node (lf 12544308436063486623764) (lf 1144050653250650190) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 811091) (lf 7674638245168773726220) (lf 811091) (lf 811091))) (node (node (lf 14027202705) (lf 1144013270325116980) (lf 14899773508) (lf 14027202705)) (node (lf 828761849185206420) (lf 9371972905825460846638) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 139103322218701) (lf 1022407284762116108) (lf 139103322218701) (lf 139103322218701)) (node (lf 1121531563521933528) (lf 107761669537806) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12483518610) (lf 126452897726548) (lf 12483518610) (lf 12483518610)) (node (lf 13624729795) (lf 13690847308) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 124809334964250) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408159) (lf 5903651740395191353366) (lf 3408159) (lf 3408159))) (node (node (lf 56628003282983) (lf 1080962874132037660) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535388872717) (lf 8486421110491804434490) (lf 44535388872717) (lf 44535388872717)) (node (lf 1663147) (lf 15235317828) (lf 1663147) (lf 1663147)) (node (lf 3473749) (lf 1044956070164627482) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1006739467) (lf 1105948) (lf 990910677089189936) (lf 1006739467)) (node (lf 7010555477762724118670) (lf 6862999539014284247086) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 135804250415255) (lf 1144039658134208596) (lf 135804250415255) (lf 135804250415255)) (node (lf 1859795) (lf 999880490666328078) (lf 1859795) (lf 1859795))) (node (node (lf 29139004465171) (lf 15435874309) (lf 122060556402776) (lf 29139004465171)) (node (lf 1116994424494424216) (lf 138550545711156) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 193520556769312) (lf 1022431474152505358) (lf 193520556769312) (lf 193520556769312)) (node (lf 1711436586065756220) (lf 6493947549655459119124) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10478020865789331144716) (lf 125351037190149) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1026930679425286276) (lf 16643981390) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642341) (lf 1044959918857977888) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244337) (lf 122055857504278) (lf 3244337) (lf 3244337))) (node (node (lf 3825541157) (lf 17046683676) (lf 3825541157) (lf 3825541157)) (node (lf 130305886822541) (lf 8412679170193105797178) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484301) (lf 1044959922616074328) (lf 16980484301) (lf 16980484301)) (node (lf 3490139) (lf 10737909792) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p30507 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20f4371475190a21d4245dc4c700f520f60a5924a8ce3216441e866489df49249238d050ce219a427786e30c8645447018dbb0cf619c42ee85d300960124026804f1a8e342c6d582831bda124412d8469117512e625c8107247b1fb43a3c8530e8d12e61d684b89b6b1cec39847ef8fde21146d2c767035513be2778d05887610dc91e44ef8c86168c277850b24aa01246828da5009a174c2ee8049050649646da4da5809a3692277c4ef0ba601242ee804d050636ec6858dab24b3096c45844ef8dea01ec26184eea4af050c08e5255898e494e21d807a90532164414525185622bfa927c699107f213441f86648fcf1adc23587e70aa91f463e8873b90a61cea926c14d2497036c03d52498ba60a9c32352478ce2174c33485a10c8a49161e286dea487037403d5241833a0d4a91fc2a706a548f62708e0889df13bc708523b8ed61cc291cc4b90e6b017439a87f0a46748cc3995237885e48d63f79233908a1f4a3b6c8450ed948c64d289a700f548be0a7807a82c30a7c1a8415f82c2008c0af522d855a0aac03d522b8532187c1425229a2261a4c2d986fa89bb0c3491284dca44f0af415d91c4a3ab1bd431291d4a44b1e6c3d38800a4471bd435f86210e3d450e28087f7a2861fda8fbd1f70e3d488642687e4a43f20343e7521d829e085c90dc0df00f548663d3879aa42f0a5c1405215852e0a12909c837103d1c4643187910dda1c4432e8308a423201c27f520fa28e2152906c6f102b213628a0c6f72281482e1c58dea8f8f21943e352098d66183c387520781a202c2902c38b0aa946f640591bca40702340ae5141a2820c62383c5f30e0d473e1e1807a90531fe441491cea403113c26a51ff8e6a01723c5c8450f1547f60568ef08b8b171420b882910b21f223c7c8030f1d47ee2fa8644a3f3182439651f78cee0c628fac6090e1d47ce30f864a905720ac2e251f18c3a1c728f7c6c10e3947b61c590f08e531ca442b51eb883e18da8d2c6ef079e17bc8d251e98dee08c419b831ca39708c42f0472d8dde202c8de87f70e1e1cb432891caa3cf21943fb51bd8dde136426b85bb2379195637787f910ae19528f2c1a320311c563768714a3c701cc03b81b0a3c3185438a51df8c3a1c8a8eec0ad1db1202e375886310ce1cb439488550ff21952395c72b1015195626c84d70b66195437d51db81e20492266c4e7220d132626480770999124e37b86c106721c82246c4930cea12328ecc6ed0df646648ebc6ed0d66183c38845598a4e15628eac33d0e3d474e10782090a8d4746295852f03d5473e26a865f0b89209e39688270b8947362fb917d04920a640f547ff8e561ffa8e5c8550df5472637691c90df6215439687f710c644d28e4c3d10c2a1bb432886550e1e110c26a51c790b21fe28e2c3d707aa00ba8e1c70f0887110c3fc51c1805605728dfc601049146f632d870ea37714b4297802ea3731ad438751b790ba1f0e41b87c2a36b137c2ff8708a3671a4437e51b18c6a46be42b8859106146b6886882ea3571dd4432882ea353180c8bc51a7879e1bb48d2c8670e521fe4431872d10aa1bec32a84d4a34718248d0c6ed0e21467e42a872d10c61c3a0e3c1c703e146761188284a33714a42fe9178a333463443151978bae174c18c47e7903e20dc3f351958b8a1ff441b882a84af16d42e1863704ae105a8c9c5c3082d1c3e376870ea3231fdc43287bea31f1fdc8c6c86510a91de641b8778823f02d4059802300de047a8c5c1e90c4607b28c4c04d03d2188c005410d807203b4086518785e201743c68735905a1cd22aec359073109c6026855d04e207aa174c03d041206fc0ed42df85be19bc17440ef809a082c13681e881db03bc0768684a30b0ad418c518380761a8408a51818cee1a0c245517f8a1e192a8b8c47108ee1a122afc55f077a45c28bdc04f22f545f61058209049145ee1af8396a2f31bdc11585e0a2e301348b8517781d604328bac20305d945ce0758147021945c60f6802d073545be24284810d0945b61dc8444a2d7013c1de807aa2d3406c318900ca2cf0d047f95165814e458e3018248a2c30d0c1a390728ed7214c3b5400b841201340df81ec8007013410581ee8003002c001800100ba0e3439787b390a21eca8afc6f50d72455a8aec43100f51e4e3c988590ebd456e375915909b20c2c3fb86570e071cb442a8702a2b31bac3c887990e5a1cac42a87ff09ae136432a85b30e05455e312833b0e3d455619780ad0331454e37985f90d461c1a8a8c2fb05fa01ea8a7c3c700f5453641f884d0f29452e0748112a29301bc265514790ca1e428a2d12d09f9450e432880488871ca4433443d887a01cc22151418cde1c1a89fc6f704560c7289ec601049944ee2ff84e2a2730ad417351378a52151289ac6ed0c2a0f44387865b09a944ce17c82e2a2630f0436f512f82b20c42896d10d100944ae34e91298de6180438351278dee08ac18f51218dda054c890872d10aa1bfc32886570e260c2c892c867224721643c951218dda1e44431830b0cba1c4a88fc2b1061144763798706a237107427e51198d4a1c2e37986010e15445e37687f70ff21cb4394885510ce1bec2d8870ea22b056411084d70cc60c42889c6ef089a1352888c359076e1a7c1bf510f8dde0564186510d90ca218a2d3c72b10d916962d280790b4d) (ReplayFast.packedGroup 6 0xec08a45478a52151a2a5c5290a9515a629585688acf14ac2b345658a5615920edc03d03b50df601f837c86f700fc1bd4381807e0e021bfc03f06fd0e0e01f838286331bdc18c431b8dee0c6a18ec6f706390c7e37b831e8a9314a42a4454d8a521532384c6f30e111c163798704903f012494347338dd649f200fc03d003d1c5e02691d08af300fc8884119979e04645cd8579174d195619c8b568af3178c37585fd0c062ef45b48691079e1bec8c79200843b05648ac910e8233087408c438987a22e9a10ec62703e32a745cd8bc5073a2df4414838b00e241e487881ef0e36415c12c90b882332f145e7821d0af207c4091890512122e6c3628a9d17a20cd429386b723ae21ac41b881f0e2e077c3098555071219544838733177a167c03d885709f202dc2798f950232426a42bd28d17651cce2f5869123b1195687e909d211224347cb41f19736048c37a86b90e3e07c45d38f770caa063c7d887278672057a32ac6f50d721c9a1e5ca9d17362f141ce8b7d015a0e2c7718deb10ae02d20f8c6f5178a1adc54e86130a4e1bac5d3844f0e66096c2ab881b10b21fe432a84d5031e0f2c7ba8d450bc207140f847338dea1ae45d387278e3e0cb419c8b5702b2195442c875f248206622bcc9070af201c4414421d843a1ccc488904503de01c439349118d8a2e6c4848905024608144148071016e07bc82d904b1eea0ecc08c490d8196046608c918690532a745cd8bc5073a2df405980ad0fcb0e2c7714727953a2e6c5e2839d16fa02cc056838b1d79004e39380128e6708745cd8907179a15e42678bc50ae22ef429489070e661b2482e800b03e2474c81c80290d4e044457d82cb1ea51cce84b857b89362e2a10ecbc5179e154410e857b073a41e22bdc56d0dce125c5e2855117361adc54e86130dd6095412c857b17a249e4434884d0fca11ac2278ba68c5b068c4fc457b8dce125c3758b9b0d721b8434f8bbd171617ac2258b7d174e11ac1e888290fc508765e281dd0ada241c5e685790ae208740eb8bbc8af316b4948857900f615ec5e685ad251d15ee5e6862d024607bc54e857b20961b24267905c8af72f142bd8b9b040a02dc2a8825b121a2444399813702323dc2399c909120a0a5602e8733108a1dfc14a4911819e0e74771490d873a424a316c1ef0b5a2a7494e90628af307bc3168a9300de049c54f8bc7121a24446fc90890aee15e40f7904520fa154483c839b004e00ac05781251d8602fc54d4df9a5320a3c146825b1bf218c42bb9187212937e687e909d1de6461c05783a5004e0e6c8794a938c5a048c03d80b7153e2f1c4868911152642242bb8579153741a454d8f769527048c488890d178e02dc1468a930c6215dc84a8f8d153704b48c34a9382462e7426791048c5b07bc549806f0c5a4a2c0a681431fe63ddc0c481831d864a5c7d8462d80de4a6454d862d23b604fc9498124953715d43188a9b1bf237dc12d8ee51c2702bc42bc08f0dfb02442f0462d83ee0114093806f0bce384c87e909d1f2e18b40659295092e05340a4901b1eba038c37e8a9b04b6060c77992971fc91bf601986890dd61abc365884f109220dc42c881f10ae155437e83a502ea0b2402e81050e8e1cc294ac06f252a096c77980af011e02141264a9383de01ec549928f899e4a2a549d299152615d43188a9b04b64a6c7724a9382462a4c9478b9895272a4c94ec25b1de64a6e067835295271abc87e862d0246384c3448a93252a125c365884f106e207c9028a8ea52b44145495293a526406a948c5ad25222f3c94a8bd2a533418c318905aa52f02340575295a52a04fc1a95295979215d45cf9105029a0d4a949c023015e3bcc0c28fe4a52316b403d8bcf17a6048c5e48b9f0aea4a3e88284d1251b06bc1a951059f2e4414234839d21e54a2e84490810d9241a21b0c39b0a5a0d8434252898bb608dc11a868508a2114c01747cf9ffe42a427d90ac897304d401b84b88e2f183c2ab45a78dda185420b87170b4e1f3a943c0d325050d7e1af8398a50b19ac33986dea5070244058528180920134141527f8d3e166436f527d8dde1bb4656527b809e123293cc6130d661c5a93bc52f0bb6076c1255275879a107420b5131a0c2096c77850079db6096c82a45458d3e44c42a24fe78d7a123c33686e28dd3401c29b8fe68dcf1b9c33386e89177131445d527382ce05cc71f527182860504371526f8986124200fc063003e076a936cfa31eda063c755526b803600740ae47038dd61c0a934d10d101d46ce37591b2a4cf00e401e9265854e0942388c6eb0e21218e432886323ad498e34885eb24c31bac37e525f8d72491a92ed0351e820b2c847525b87a2444a37fc6eb0dfd447e110911ea31b3c6c729816d1f4d3e6e30d86469c8f113c26b47118dfa463438847cd906e1f3271cc7911c8e05b47cd479182ce05cc71c47038e061e4225cc45b097111ce2398684a4b3175c325524b8ef21e5a8a6d14d0cc91dd64328774a49307d46d34db580ba36d405052478c3a1c7a8c8c61b0acd380e8c883e0903b1af425e86de8f97187c14f86468ba7207442687ca89df13bc01c803d249217742e986430495205641b88148ba7174c701523b908a1ccc02e5233a4660172277c5d309de380e153864a9bdb017491d81cc9b57204c426885a9a0b050403d483da49a)) (q (ReplayFast.packedGroup 6 0x47482ecfe303063e522cfc553179a1a243758bc50d5e2a7430985270b3e2ef42d285eb0ae22df45d380ad07a23bcc37d80b310ba0344909924110553f9e2a391370422157403d80d11de63aec2a88ee28b3f2ecc2a98bcd0d121bac5e286af0a4e2df45d3859f0d4e2bec5c584d3094a113492d90970ff61f7441f82c308bd167e2a98b7d17162ecc5d38bcd0d121be45e286af094a496c26991010ff6138440985fb0d9615b482e45538232210c3608fe717162ecc2a98bcf0d3a4a3c37184970b3e4a34949d29315394a5e0568eec8b3f1b0434e86e3092e4a3c5c58a9d1216241c2cf807b252620f4068929124aa11e45be80ad250e4a56757818b1d254a4e92a8b7d23ce02b4402928709fe0cb40ce83508aa704644218fe71766154c5c58693177a17ac898c6fb10aa479c92a455397161a4c37586c50d822a745e2890b120e14a434f86e10dc6167c03d81ef226203442a992919de202b45be45538dea149c23a917116fa2e9c15780ad089a496c7718ebb0ff6154c41f5131816e24144849291210e418484d90fb2262077c5be80cf084240640d29186a523125c34986eb0dea184c2938905121245c45be8ba7055e02b4226925b07a21ff43fd91e70f9a1f7441f88050832117c2a984ff070e04c4822904b0406461a947c69d0dc14a3610c85a8a5170f4426a528790021d8c5d389f9034605540cc41f1854a07c2941c45d24fb1f743fd5279865a0ce45ab832524c2483c4204fe78d8213b425e92071fce0e64015811ca4ef03c408e526f894a4812932c68d094a1b2a92fc15524af0f3c26c505d97662f345e291370a8e002c1bb8b8b09a612941cc905c90872f1454e8bd1066a210a92acb7d24b62e9a920c55704aa4222421c84310ce471c9205247894a2e2a920cb7d174e48ae1e89229a2262e2a903c48d0916114c08e52058c5a13fa900c69f0b51473634b882986de14e208cc119178a2a7448591cd073a2df441480ad01a23b8a8e6d1cd173547de25086caa3e3088418851ef843216b28f0c1892031477e06880b2a34f219c39491c7174e391c5c543cb82aa27e20f8c2a100f5046648581190c02242c08c91a70de607c41e5505da0ba154487651dba1361b2488151d386b20e6a0f8c90b03e147361c58b7ca34f242c08c8bc517361adc54e8bd1066a210c4348813239a2f34300911d0d0e1a8c5c591a7177947462b886caa39b242c8958118a34f15c48b3c49b0d95459626f8b6917162e9c897c3cf222536d60188db489bb1bc426e42578c32095a88ac32f2229384e0248e12a24314a493b47e78a4e1f9a88fc43924a9391e375922890cb01348e6410d828a043242cc03922c91516294854490a71adc90248518dea47da426c5e7234d212e1939120908b1bc489748438dda49e23c8c1750f212106378911e906f17dc93248358dda391a416c6bd24dd20663779200823f012c08f48118686459a186c6f1061914e62928538820b00cc08245558a4e15520e7c035039d073601a81cc86e700dc1b94371806e0dc21bac03706e90276018809c813f00c404f40a18062028208dc04302350426019810883c701140f141e5808a07920f0c04503c1042e019810a83a300d40e841e7808a079a083c033020d0e3e023838e8723011c1c8438d808e0e321c9c04707251c4e37687128aaf149c2ab47db90b21f6a406c85910211ce643287388fab219440c47af905a1eba39fc82d0e7d1e0641687808f7320b43ea47b7905a1ee23d6c8450f591d5642287548e9321143a447a7908a1eda3b1c7a70ec51fa640687e88fc320343f047c5901a1f123b0c80d0ec11d76406875c905720dc4154825906e20d2409c84d10951e1e42687868fbb21343ee47b1909a204a3d2c7a50f61208e3d288248feb1e943fa47d78f4a1f5a3dec7a50f79200e40188228f47200c3d1478390061e0a3b9c8030ee51dbe401876e8f57214c3d5479d90a61e72009c85100251dc642887708ccb210c332483b9082199239cc83b0cc9017639c805c8e6f1cdc02e47318e620172397c72f00b921be1b785ed0d2e0f9404c824f039214f23cdc79b0f4e21bc8d051bf8666056418586630dda0c342e1865d0b7a468443387f990b21fe426d51b58dda4782184c6f106110c46378831086171bc4185430f8de20c3a37dc6eb0df51c06375870089b31bbc26c44d58dde135226bc6ef09ad136e37784da8a77149429d453d8a4a14f21afc04f06bd46460249282a317012c92b51898dea497a8c2c6f5248d45de0249206a2e714ac8c844ef8de613ba8abc2272455452e37a91de8e0f1bcc38351118dea47c2882c6f523dd071e02681c684e3082c138509d8412462284ac04d2315416e29491d28abb013c2ae5057845646fa81cc04b23b53af637991b49bf318548dc4a9b8dee4612549c03b22e5157e107855e922300ec8bb490d8dea455a0f4c04d03d107ae02681ea83db01340f6439b809e0e6a1cfc04f073d0e660278398872f013c1cb439d809e0e72390c6f50e411c7e37a871e8e471bd4391471d8dea1c72392c6f50e4907be02681ee86431bdc19040a78072029a1b1c52d06c5044e01d8112821f00ec08740b5809202d22b5c52b0ad5215e01d914a8243012c090412580960492091c04b024502ce02480b2815f012405740b1809202c2088c03b02210476025811c822b) (ReplayFast.packedGroup 6 0x206c968881b22622f3c34e8bb317362e9c8f68b8aa4ab0eec1de86de90372f1495a811922622f3c92a8bcd176613d45c5868d103549565c584c10d7a1a7436f859d177a1a5c2b692550ffa20543e492018bc617fc29c836f16d144c68988b9b16fa2f140548ba6a34b469427b5131a5ae480489892d0a5c7214c365926f8faa211a900cb8b22622f343448bb310362f445d9926f1789206e2528bc50d5e046403c80731036495417587fb24024a9e409856d0d954a96807900908d23dc2898c4f102321af45c5869322624a6e2f185eb177a15162ce8544a52317ec1bc9136a50f17e494851ed889e12648edd153223a2ef42ff869716d23f4e1b791da8ab30234057449d8e52212208ccbc5093a04642ac92a523da15ec5e8920910ce471c8b28fd2a12f03c43f4c141023904662ac8119176612745e687e917a215ec5cd929b0942053c881449d8ab247b42ac81190af612745e8483596d22ecc5be843d083a43ea2bdd2c316fa2a7484b80ad00de02cc77845598232156441a8bc5179a4ad45cd8b7d073a0e2c971857b21d9491e904922990ce471c91548358ab22f1496b8b9b234a2f449048ba710ce471c5e88835173548460d79150a34b2e9c2378b7c9213086c2d4455982322ecc2ac8bd10fd2127427947e9978a482443488130d660bac5e687e9177a4a9c34492470d9d1fa634585710d9912765d386bd178a482417c82fb15f612745e7869d0fd112764338729234a12745b445598ab213c2410d2cd242115665d9811905d62f142ac8bcd0d5e2e2c40dc4a50d1a495436788130ff5156608c8bb30ab22f3c5d3869d0d820be417d8afb0fd34a1c3e4c69d223915665d382eb178a15645e686af17161a2425292cd10921b3a2accb7d178a18445d38b7d07a21b0448682f9153a2bec3e48b69093a21548f39228893b0be457d86950dfe1bec2f1890b120e0be417e915115f607c40528325049a08ac5ab446f8c22149c35b838b037a214c2b6844f0d7202a45e7869d0dbe125c2358b8b0fc6471c92d40a9920a24240548b8a837b0f44227881b1042471c90f87e909b610640c7846e81530e2c30883d1089e1bbc35b85270d26444c3fe87fb0f9a484c910883f0832104c429855908d602b405483b303f606f424e87370ee60782972c44f092e11ac5c587e3238e444a971c14f099d08be1428287045e07b2970d1c709a94b7e227849b22264b7623592210ff51e0e3c18736a5b708c418c52d9a5aa1362969c02502b54a1e2fc85ff16d24a1c2d486dea50f1a7424b86dd1716113434d9282a4f3023405a5275a50e48323e4c69507a202b42f7927524f21f2438f91c70bae483426c8b5702a20c72965c0ed02214aae80d900f0d923fda149c7370f060a4a414c5ed10514a0e96591dba50644ba8d3c1d905c13e2643391c7225d04667c492ab023201d48f6829d097e2f342d69093a3b6442a7e9d1a7179d3e26955811900de01d45e28b7d25a62f342d692d717360e741c5909321e61b24876814d028640247c4818903063f4a96bcbc5256b13b495a52d5a31e4982969d2ab0232131c03a86e70b521a7c37186b9053a13da968cb9b174e113c5d98bcd09424b3a955d2ab17362ecc5d38b8b089e1264967c9f92573068c0aa92b8a59b471c3948e46a5970d941b78bbd0bf244da959c11b0ea21cba937d20910da1cac93752ab97662f1408c807500de0a745e685ad24022f4490488670e52471c43488130fba2e9c5c586af094a1a34226912f0d96391c22e8b690ae22f3c1b285ff177a4a463519136a40348049618a9d01664a42900c6c1121a2df45e28a9d03de02cc0568ebb1d923bcc2a886c91dc611d4773429d8d7a01d426186e724021b8a08cc119053a4b045e892b31789459635185f922ca1c1241ac3cb106945de2ff8704853b2f1495a92ab02322f14485890709da2df41ce812317360e2c14e8f88a17302348bb429d86760a7485c8351032a06440d78fd39dc63f4c964c08d01614b1e31292c58d721c7214ec29d053601ea955c11925562f148f692b52587189488251ed96fa2f145cd839d23d94b0619d92bf8c4a1c8a95ec1591fb54aee1588310a573135c95bc7f709fd4ad65e892b3974e482443391c717161134958c3cb09ad4abe22e87e1102d4aae95584f4a55b17bc37d52ab96fa2ecc08c8bc525522e6c1ce838b25562f3426884a121d94aae8af8118a5531b04486462d844218b2953d153179d4a965e68bc5177a4a8e2d285712215210e2f788430fcb463c37d462d864e49841c4d20f06190466316811908362a745e28b7d015a0e245e892a11de213b45cd839d0fc94a8606980b28b3f0f442cf9112a53f1f343fe529d8bfe447294dcbb3179a2e6c26884a122054a6625284fca52703740d8528f830a1402920c47509a118b631681189fcf1cac27e462d97662a742228b7d01ba034c056862d1d5d210e22785a7879e13521c4c3350d6602b41c485a68b3f1ff42a9c7cd082d046608c8843153a2f142a98bcd212e13b45be8bb30b3e02b45e78fe7177a16942b890fd1de6107405980b5019a2da401383d70bfe0dfc2034fe78232210c84b84ed0b3e2f3c54e8b7d015a154c5e2890b120e17e43519241000647bc7f352418232210c84b855309da2ecc5e68b8b094a4a4a84bca9d16fa02b477880b3016a033c011808d2032))) (q (q (ReplayFast.packedGroup 6 0x17ac37d5361864a21029afc6170e294d7634986fe90a30ce4985885122394d6e357883ea6b3036c0d853578d4a44729aac32f044221129a9c22704994d461138284a69f0564187534d82aa4d2e22684d6a6930dbc29e534783b20b9a944c2b525122a6a9a2c3d10c3210623bfc77f0f160bca8d3c6a7234d4d0e37d9341a3321c4a99fd289063d4cf62268a9ca67712f499347db8d3e1f6a99cc5bf09a94cde0af8fe2a66b0ce48cbc7210e4619dc8cb53338d721c82998c085005d4cbe35d856aa65b1aec9915319866e4c62995c33726530a5c1a753278d7a4c8a968c69525a14a0e115834d069e0c6417e81f10cde4a0a992c6b926471a8417c86e2a643175c54d531f856a0c6a98ec80b0e2508de11b831ca63715b42b3531984622a6a98bc3290d2a1bfa98ac0ad0c32098a989c73910a944ce3509132a623177c126515987a202b430c8416983745641854b3f8286048a583cb07167e0c8c60d4b0786520c9c583530f841a07ba986c07100ea06c2428c5c70b9e2142985c6670cde465c38f53098c4a08c44285307829606c403882fea60b01bc223530382a60c2a980c2b505c54bfe09f811ca5fb1d1c39852f983b24b3e2fe854ca56301bc269529b86720b12908c5fb06fd476e34992ad231e44ba8e6c2b1061d467e225845c90970ccc425505b84560c62706c2b50d092e2e3ee8813107e117c16186ce96d30ecc103923308592a76356919e906b1ca437d446f8bd61a4437d43cb811e02d2162c22b153502a65d3846f1c1a0b1441a80a925f62f4497c8bcd07962f3c5c58a9d16d2137c88343cb815211bc97d8bd1058a4be41e542c5858a2e9a5cdc1d304910b161628bcd08de383441a80a925f62f445cd8bcf22ee2da45c58a9d8d5a1bb4226868d225e1fec3ff883f10da0abc389832d06660cd45ab92db15392e6e054846f25f62f4416283cb87962f325bec44d25610b165d38b7d058a2f3a5bec83501522e9c5be8b8b0d7645dc5b4925b089a1ff440a91cd0dbe125c8ed47db8d76416a162c0a9106a11bc5be8b8b25f62f44376844d0d26496c3fe87fb0ffe20543ee885f2422125c25e8b9b0d6a1f6c5de85250bd60b1441f52118d764a0c48589070dbe1b8c8e6921122a22da421a8520906b2ecc41a8ba725f22f345c5844d094a4b3a902d2ed09fd20d65d380a908de20d28e6c58f239a17b45de483597664bec5e88b7d106a2e2c1e88615089a13543ff91e710da201438786ab0d5a2f3494e8bcf253648145de84970b1e1b7a97dc6bf0c421c7297cc69d0d3e2e2c5e7929b17794bde19b92daa5eb113c35a919f8d12445c26a85b30b76467c37d52f38d3620fa958c693259a445c26a886725614bc617c86e087971ab43449117079646f2977c4a109fd4bb640388050e52443437d85b10e1d4b9688684d5256316ec387529b8d2e11342f586fb10aa479c95851cd8ada163c8e68bbca45715b41c28564a0b7163c82d47e38ffe135a3edc6930d76113c375858f20b64a6c36f83850fc6125c97287db0e5216cc2df82c50ce1416e2b285690b8e188c82d922b03d14bae8cc9260a5d3040c194846124c22bee3f0885e858b0abc349845f24c203f4162913315f54a6e35d858f0dbe1b8424b82fb08d60e142b285690b8e4254915c1bf0a8d48a61ac83969fcf4ab420e8fe710bd1956930920f061515ee0a9862c88df2df40548ba707a248a45cd84f70d7e1884237857b179a4ba4054857b179a1ac43439223089e1bbc352922b0d462bec3fd8bbd0a4a20fc15886548af71a1c1e8869d0d3e2e2c5e7929b177911be054922909ee188435f8ba717362df41e8857b179a11bc974cbcf17164a9e34486b125be126c88983850ff64a9c2b2446f8af62f349148b9b08de2e9c8a98bbd22ee2da45c592e78d16113c24d8fd2a2ef137c8bb52e18c421afc1dd83c90ac94b5e41f87fb09a9491e31086bf0ad6159410785ae8af702a491484f70d7e2e9c5cd844f08de2df49419247177a15ec5c54bc58d222f122bdc3d10d2e15ec5e7929b8bd61f948895283898a165c36f457b8d2e496c3fe881525061b7c2b6857b0e0a137c4148b68a5071a5c24b85050e0a17fc2bd8b690ada4a0a923c6210d7e163c37085650ace08341cb802d22be07a2914c46f16fa2e9c2768bd10c2a491c5e686ad24521c3a923c46f09da2f445d38b7d248e1a7434f8bcf25362ef2923c46f248e2e9a94dc5eb239149d60c18f86a48f02a425e86c30dbe163c37182f9248e44a45e75247977a2bec34c85eb16fa0f445c591130ffe4b5a900c33b24454696806900908223aba237cb7d08de13d28b2c20f03d111be0549223176611bc5d34bc58bd61f9240dc85f0df515ee34b920088df0cb41e8833b06722a745ab80ad24e9046622d8f5a81532df45d391a5178a04645e6846f173602a48b28bce88df2e9c40d8bc50af6491c5e84119974e0f445e281191736113c2378bd124124b844334119a34a0464262881b00ee1af49038b8b077a1b7c34386a10d3a496c57d8bcf0ffe4a6c96bc85f13f24b461949260a3db1a4c95651a59766206c08c807700e627e40d891e4a2630dc43d2805c903747b440d8b9b22622f3c5e28b7d234a2f345d391658716184435b8527089e06f44298571177a45943fd92211716126c23551a5978a206c8d28b9aa56b17e43518704a3db) (ReplayFast.packedGroup 6 0x1c406c80df22415266295852d08ea0e6aa4bce011bee13ec6c0549587e20efc1be54938546086c32349638076258a538c5290a562994538856f14d952460a38114a91f219c891830aa91b14a4295806500c616a2a45ccef02e6349aa44c1ed0501520e3c18290a4ab0ba414052458ce619ac1e392449bcf19cc33592549a83084c0ed496f9bce37f42348d4092c703ac04391ba92bb14a4295807700ea16a246dc80124320c2a46ac3d109b11ede1e3864301be11123d7c6090d5a468223ec04308fa3a4a39ac73509611b6e2e385cf050915e61d3835708b60e4425a87b70fe1158e0888e828ac317f489b455f86b20dfa23ec0471dc6522423e45438f5e1fc223ec47d00ee048a23ec5631dce011c77180451d76157c779812508fa011c771802b005203a41cd8e830ac2150c353837f1dbe116c4b1895d0d9214dc76482db1d69150e23e80451d764fb476486c912c6236c22d82cb1dbe3ad42a1837e8ac3011c77180451d76158433386a10af21a7ca418edf1d6a116c29b895c8ac7011c77180451d76157c779847d02860eec09084cf01d21a842bc86db0d3e3a0c76f8ec905d23ad4165853711a911f60228ebb008e3b8c6858d0912de050c23e83bb024200aca008563073525be4b780471dc652262438ef0a3a71d944d1c747020925be0228ebb008e3b8c4b785631a12342ca00812492df3b9c0228ebb008e3b8c8e98edf2912002c2af8eb50a963bcc29b895d12de126c4d154898abe52240a086e6a91304842af80290dce521e10681eca90b03a409e8120a907076c17482150acd08d615d8235063152062b591650ac951fe2a68215226d51f6301824ea8431a2ca10547b8d72511aa3cc0d701be101aa0bc4a50d5a505c27f5477819e1562a3ac339229551ce32683470dcd51c68a8807b0b461b9aa37c4e90a3d51b63619288a8d7186c2c98644a8d3129441054678c3a511aa32c5f326ad518e42386cea28308ac8a0464fa45a193632785c70c9951862fa84330c89214e2938852a8bf0ce48c2945d8cee416aa2dc69d0e0d516637d918f25151fde3fb9298a8af1ac425094558df6514e24e86caa51f108c1e8860b0bce1bec42e885510be1f348f3872b082e4a3c26c54518d821c82971c60b0a4e15d4971544f8282048a3eac7d510a9513642e88250c65369691d8da4a89717f412654498ada18ca86fc57f0d95046686f81192205511e19c871ea88b21a440986caa8871cf404e477d81860a4404e873b0ef949be365926f0aa951063008708a87f1b344098832a87b163430d8644a8771874882543989da4beaa1bc8150ff91ce63e2881685870b0c39c543587860e0aa19c38b0fcd50c630485e9085218caa17c5ff26ad46b630486ad0afe46b48d0542d8492093c15280a6a85708542d454298cee0b82a13c5e70e015076a0e886aa84b0ad489c82e1028e043aa11c1d90bfa0922406c80d10614eae9d58868a83f15fc29d941f0d9950862bf8538a83f2034424536b902a4daa0e9c251049a074c116802ea83b209431a512782a2449aa0dc5e70df5506634a832524c1505e896870ea82b179ca09c6950df550463018402a81f154488452898dee4a228d6d1ad0c65503634986faa80f501c8c5540b8b46499c03d540781e603d4a03540981ba145c0d854078dae1b4c342540581da4fc2a01c121280303d40798684a7ff116c9fec0e302114cbe2e385d5080d10362d4932f0b5d101620685cd08094fee20083ef0bc14fe60078372a7ef0aec11a831ea7eb0414176874d8f1e1d329f9c3a306ae041c9ee8370a7e3051408741e38aa2078a9f7c5fd0a8d4fb60a0820d05fd4b4e01492d2a7d705cc08347ef80b6015c02987ef09611ef62f885aa8eb31ef43ac53e988b60d5c1b853e78c421c929f2c4fb22051d0e1b887a50e854f8e06c8444a7c30ef41ce53df8b8e175420453dd8f4a1d3a9edc63122154f66078918aa363179c8d843f9875248ea1f4c3e907f217829ebc1ff006a010c09691fea7ab0fcc06c8027014d4f4e909883aa7a315041bf53cf81ee1a129e6c0e3020d4f2e0e181da8a7f14fc0ed53c9841207a29e3c5410b5d4f16082800701394f0e075810ea78312f409053bf81ca05b408353bd890e0e5a9ddc087014d4ee6049815ca76f1b0438f53b5810a033405853b3a3424ec68928308a75f022406c80a6a75b08440ed51b1a3621bea8e7c03f239d347e01980371a3d4eae40986cca7531a5c34c868b16394e9e2d891a0a74b1bbc3768caaa74736ac29c53a1817a02ec7f7539f819202fc751539d876237d29cdc76f0e6d4ba634a92e8a733088413151d3876e474a9cbc81310d14e560da81cc8f270cbc11091550f260c329c9c14902294e460a684cb00e606c29c7d12904564e36337831ea7170af418f5389827e048a9c3c0cf01654e16043815ca70744ec88e53818c2e4682753c18f1d4d4dfe19082bd02490cf619e823123aa19dc190537d86360c7433b85d70e3d4d262f6934887cb0f3c1f2537b820611829bbd1ff26ed4de6356871288ab03e422a802702b94c2619e9308a6ef1fc425a537581e204829b9c86d10be1c5438985b10ca21bea9b8c5d706414dbe0ac9364a6db1ab49a1536590021ffc90c886d26c94dae0e4853aa6d305649a55367866a1c4a9b2c3330e2a1c4c2de865d06214d7e19a935ea6c7)) (q (ReplayFast.packedGroup 6 0x4cfe37b933eaa9304d4aa454f583f653d29fac13327e94b7e35892de86c3013c1b051158de24452ad5c06f278512be1d384aeab2304ecac8519f8d26467a2bcc1350af13f4e34b8fd2853b01dc14e52438096490a143c217050d53b606894eca92717dca4953eb82624faaa04c14528114fa61d393e8a7ff04bc9ff41e383f6078aad4c3c1099d54de10a9536ab170854ac5453f842a14faa85c14d2a15540e1099502a78f08549e35501878654021bec51706f94e560fa9394a243172489054218bca50826dec5c91b79534e0b494d290a7184442955a781e6462aa1ec5f128794ef61dc93bca74302fc9d0539f81964e7aad2c145278511f6020847c8abf0edc2af55a38782526a9f3c6bf27cd4be635392f886bf0ee41af44ef8b9613ba84ec1bf213915761db855c9d8f06247635579857255e2a79c13529e5568690c88610dfd567e35c91108b37166c948559d82ae1362acdc7ff09b15666912830ea45f02b430c8335234221ac3bc87cd04ca170c20c45438792134a259c217245d12be097835708d20dd42a184b485bb051c16e4059895e016425955978762032c3975595878a133aac9c3b9073954de1e1953685bb0b7416d55918d920bc20e7c043025e48ea0dac1fb0a6e06d40e7558f8d3e151a13dc23304f61bf2ac6c0d32591562e2a081daab1304ec91d55878bee1922ac2c0d10ab1560e06c83f727755606010837eaaff171c2eb8248aafb1e043b4514f8432453aabdc09501261782aa3c0d92a8d55e615b802ea79306fc9e455778bea1782921c13f248555d636091849c1b1bdc706557384d603447095571879a0f82ab7c69d22ed55b633686750dc555ae1dc8398aad31bd4312871d0ce61782143c213048d09fe14385d704fd559e93c8e82aacb0ad48995211a4221022ab1c85d102a14f2ab0c0cf2591557e211955d815a3b92971c6b709364b8a04bc22d012d556e33a866d0dbd4f3609493ccaab3121c09047f1a3fe1fc425b53cf81f24f3aaabc07f0172027aaaac23d0bc1554e00881ceaaa30fa4053554f806e0eac8ff554d877601eaaa5c0471b495526083923d0969551e1f980a6aa8b14240af833909e5532606c94c8aa87034c05855418e7a027c1ed837aaa7f0f1c2fe863f0b5d54f6289814d09a509461e49538848f091c2e782508eb3046c3ac8390aa770afc0845539829a53faa9bc5410b5554d62a781ecaa6705cca98c1ab278a1d928e9d1d3035554be0f690950ac954b60b6951aaa570f0c1bf55298ac2076aa93c0d52a4b0ff40535523829e1b741e484ce9347035405347b593461ed2a90c359076e0deaa8fc3c10995547606283df013d546e040809e871b0e941c65519843601eaa8bc78f0ead54561ef93f2aa2716642f88646aa231d940d5550f810a0334053550d842a45aaa85c3c50a2e1342a84c08710b153be07594ee87f3011c1fc5507802a006c03d5505aa0a043a16dc0ed021d0b5616d82d50d094f1639d93c48e9b1d34085437d878a037421f435b86b60df2a82d18301d9540e16a81da8117086c2d540898112022c2f0537588f24dd2a80c54106f94f461e193d0a9b300cca6c4a0d941a276c1928a66855317dc154537582864dd2a7fc03901aa01eaa7ec68924c109ae13582750bc14f1e1e193c6a9f714240d854f9828611e409054f78e6e1e3c17654f5808a0ea42a8873703cb1dcc0f254f3820e48f425854f1890603d409054ef8292043a8a4c073229148a61db9228a29f037c8a754ed84de07ac01280ae9c4b00dc1d691fe85bb0b74a4847918f2238940b58e28a9d71a9435181daa9d31804335911c9aab35540bb816b19b5539e0ed82489a8711a46a154e5811a46eaa70cd5d09f6356a6dec5db29c1361e27d8dc29a37346c6c38dbd059a3462a71c0bb19fd538612794cf0499537e68881351af102861ef80c50141537616481330209531e41287fca49314a42958b2f166615d45984d93a98e49246c954db827204c469254d9a3fe1d2c08354b5819a52d26aacd5502d23392a6bc03d0072093aa6ad1ff0d921e3417954d381825346040809ca99f14a429793aca99b052426954cb819602f467f4b3d827a03a40874b39967a2ce268dd4cb1a360b1c68954cb85920b2c6c454c987ee029aa63c20103f636126c5c037006a362aa62c1b51bd9530ea61817502d6343aa61cd1b02ce3552a60c0c1019233aaa5fd23b0e621cf49e2c7472789319e1fe838098c7318c6334d1d806600dc68e54bd9b6e33940b98d1a9b6f05d46db54bb8036017c05354b984920b6616c8cb0a96f37d427d8dfea96b021405754b3a2fa07b26dbc17719ad365e6cb8db703ee369a6cbc20503f6365aa4cc3bb293137f66f984fb1bf952c669284fb1a4552be0a783bb09a5343669084691a1952b60b380e5097152ae5308e14a35b17948d64a618a5214ac5304cb3828a0452538c30b02f705ec3ae879894d703ac0894a6194e229ac2ba857f14c12cf62b78b3c996314a42978d40995f32c4657857f196532c62b88575196152a601180a69a73011c0218d3898cb031c14a4c638a5214ac632857118c5529e339867f0a5614b41cc84909b8f385470086c91b8d29ae294852b14d615c453154a58a5614bc0f654a38a5214bca50c21503b5527e6ef845b1c01527622784d685530aa4325549b8a5214b41bf512180ce) (q (ReplayFast.packedGroup 6 0x5a84b51c5f326ae0a9c1a7834b02960bfca49c2132afe524a1c6c7b3071948ae1e686332456104ab50c68d16a25a7c5db8ba12d422ecc2f386fb10aa479c9b456a1a29655d427852df87a24b7ab4fcbb72d3b2e8499e8bb8ad371f2c13f820f045d20d641a8848ad330f1c21f5697844e508ab2fc6152cbe4682b4ac6ad23e95a36b4691a0a37318248dc53398dde1c3c434933910cd5a4e29585a51c295a467a08a6b1f895a3e04389a2a91f1854a4751f3853e47ca9d9c3310c2e08849d9548f82a60ccca4791a0858315fc2f286ad0d1a21ac434883f102a204c29d82c10d995a3622184d6ad17185c8e1542188be49f426a483f8afe149435686ed0d1a21ac43488151026508441f45538ffa107c2a9510fac22443c40756898be61c22887c619079a209a430d62f0ff917060ac910f0f3248643ff88610b8158be1e8962ea29b13c439045c1a4c216ccaee45bf889a040c34682b102ae0c8c2e084db0b8616fc8a6830ead0f1134b3156858bae0932b41c5f704955a0642d87dd08bd4e9e9d386faacff0ddc1b1567d8c2a1c3ab3dc5f7049959e61989380abef0ca4afb46c7acea216a332c3890dfd1706158868d0ff620043ff87dd0f0e486422f82d1061e1b1c2e08664acef0c9c37f56758d62126c2259221102611ac9159166ab430c94ad052df87164b7ab39d18f269559c62f2882aa69f451c9a754ed841653b2b37c32f241d32d606780b0987b30f462b841f196959b685690b50d92423ab35c6c10d0959a62f98704accf00f401d82e6accb3e2438951c3a38644ba934c7af24d25842b31c15926ca135ab30cf592202116c86e565f8886496a99cc83f238e4ce2b2ec855221a1ebab2dc443251559660aa965788864d2aad0d5a11081595685690a108b63d02addc61f2b75594e1e084d2aca3123c24684510731593e80a8f5902e639c23f2c7e524b51e4e0a98792a0033b5c7c1818920010e0e1df8382ac9b0564afc5195aaf6465295bd2b726951fde21187f724b5580eb01840aac9718842b24f2d82b23cb2957c4a50d1a58442bf92af102a196c42786caac930564af54ccf8bd2333c8975647807e00f42a652af8d1a0dbc9579610ac8b0a2c0e49056a98f033c7094fd3889a3f4a667d4c7199d581e2259606a6b7149c9ad464985161922b21c15709b5590634986eb08964c6ab1fc15902a6296ab1ec077088158ee29b8372a783131c9e05639876648eab1bc36f2ae1237e08188deac6b0eb43f856338266117ab18c18f1dd158be30c882aa8431b2c22b9420ac5b059c22f562b809a013c2b55629ac4a22f2131c18509aa170c13147d18fa210aab13c1bf03d5155e30385750d5e155ab12c5fd0a91588e019803708c158863e987ad06e5587e2ba86af0d9958761578320ac3705648f5531b8a4e4c6ab0cc41f2ae118ae1b786970a4a0f3c2f488150f8620ac414862b07c11ce639c83e4ac2f479cafc51678d1a459aaf3c68d2bcd58563059608ac27170c187561186de5082b07c08702c5459e3589166ac1b01dc03a85aeac1717942bf8632ac13107c319480da84220343195599ab3257e298dc6b7107d09863bc882504c218d40ee931a9e5b113430682210de217a4afc8f2d0cb21984b0245678c421afc2b356078936117a925d24b2629581637887fb100220fc90c85c1062106f61c581bd10a54e66417877527313cb61e78f2cac0717342ef824eac0300f401c8246abff12a4af4534782a6056452c44dd82b20f3c26e4165804e05921eec3dd08c105960158164a32b4f3c0b24ff58d4e4d1a7d6c6c322e53cb68ca95f89cbb3cb47d6816d1cb93de698a91eb238e1dda763cff51d8e3de2afec147278557ee11582b5063d47ae22683d109b5333e30591ea998b08c418e4cbb999e32ec2b88cc487ff15fc66443ed87da0ffc2f055f18d2e0dbcaf895f9889a57d2afbc1031e7921be40a87c310dd507e2f2941eabeb0f3c26d55f38112029aa16d42d010e093aaf8d4370a7957be2e385d5080557b61e0837eabd71a5c2f2857f089a0dbc1e78539286e136a8e0c027238157a602e87d708551f6e34f858f0fb6151c2a583b706b217ec1bd55e78d62126c36755e582920442af1c56f19995786964827eabbf15d465c55dd889a136aaedd4810baa0d8aa3fd47f0b5a44da338c6ef089a19c283fc68d25c541d683f8f2f08b641d2aecc6a522514dae2bf868b0bca50743d7828b10d64dac12455d7854e57562fb864aa853199ca144b9b84522e6aae9d279016a023c18f413da89e048c09e82e2a58713b496155d18d5a2e32ae7c5eb0d2214ea8aec43522b95736a0e87af051a0a3c43595cd0ef201140208264ab9b1ebc4358815284221a4409941d0afe1ab4ae186cb027638943c69174ab9705548de55c98bee571e1158248ab8b56dc9fb55c38afe4eac3d755c18d161a4464455bf8be64614333911ca83b18242f287af0afe5072638cbf91482055c63855bd8d721c7aaddc2270bee1782adcc1590e2a1c4c2de85bb0cb613729d6c60328fa4eb412655b7804a00a40ae52d9879e4b62adac7090e1656ce2e386670e3d56c689486670c02187488882a70a0e192aad7c6ed0c2e0884198882b0f2e1ff418895ad8cc6136aa1fd43f0c6945063009140a5d74bac8d052538872494a907d419241e4d82981c2b106464c0aa05c5a12815) (ReplayFast.packedGroup 6 0x216c1e984fd0fba117422f83ab01ca04c4b6d83728c271a9c5e1438dabf2463c8f642558ffa1f349a241df8c261abc293844d0dd6179c2ba87d519021bec8d88835008a077c254885d10b6095490988252c5e20ac3ee88130aaa18cc1e99623071a565a231c033006e118a64dd67328190e261c48c150d4e326c64e933d197132763578b7d1785326e3538ba287131a9c33383890b7e326c38e84ed25bd326e64d83890b7e13b435392de99371a9c350861d0b4a2ef45dd85752215208627f84fd026e0324a7b4389993620849028221182a1a9c3438667177a4614196838913e9326e2528c150d4e1a1c6408bba9043326c60a86a7253612944108c029937129460a86a70d0e444c64d8c8118061a9c3338339230a32729fcc3391536175c3925113889a129460a82bf0d0e19bc8ed92cd100e4a6406492b9034a4fe442a911323ce32049a58b5502a20ce418d53f9a3b611349ae8e4706561fec3cf87dd0e921eb422f845d020a0eac9fc5113889a216c42a87dd23ce11749459113075610b41e996208c9315b420d8648a40b48143538a98a7570ce49855205a75648143538bc30cce5c56312871ea5bf2eec5d18b7925be2e5a9d5c6a7240a0cec5e15205a40a1a9cb8a97172756305435397172e32219c394971bab822942b8cd1d719355c5e3568b7d18295c5690293190d4e0ccc5a953aba632300a902cc150d4e1ab45be8ace997f30543538b7d1745321623c84c899031abc2f3857528a91f562f385570faa1bea60cd29f22b1305635286a71781304635693ab2d29301663d8c850ae232025fbc5750ade32fa5f5c07700ea16a437345458d3e187435c854485830b04b4a4bdfa25e50dc9a44aad8d2612943569204941f5c545ef8bf70d2630142268a0f183250ec5f58c1518225162507d71517be30145fb92cd10ce4d7c55696bd182a179c3048a0f0e595c565fb91ed10aa479c8978c04a63b0a9cb3d521d8d2a4a3a2a2c5f10b32544c93f85450c8a4874370481b901646f498e87150ffe19442d8881aae27057c7f05519878e5462b58c15f2d615c468f3912eae1f0a9c326570d8d5a1c3a60bc715259a219a608c5e50bce304460b86a322ed283e0aa8a0e84cf082c0e2826703d120d634685e7106a459aa62c1f529895c2e091811d0d7a5002382c69d0e095c268408f3108b641dab83c14512215c1615e8320ae0720a41b78738ae03008c0378110ade7113c9455693ab9e36ac23756778bea5bcaa49c3cf10554496199912485470a8ca49563b8a525a4aae0c6932ced56461d7963aaa07081cac853498d2e4d22414c69710512e2e34b95c08387070ca81468f8d1e2e2ab78c2f52de15bfe14b8352adfb15b42b88565199956e614b95b8adf717d432356f98ae232f2b73c5ed2dcd2c3eaec8b0ead970d4c32582f52d955bde3339110adeb1c8439186670b8e4472925c22124964d82b25c6bf2c9510262198409080a4f7c1ea952b28c15bce219864aade3085416f56e580ee5b92b77c1531fb55bb621996eb8c3a575ab74c21106a55b7630e9460966315d42b88b309033471c40c446d808e010c2365647adba11ba2fcc5f92c8d508e2bf96e0a5f30a9c97c81d9284655fc41b822d2a8e575ab73c36f2dcd5b762b896dca56301cc95856e7883a55c2b72c06f08815b8e0af81531fc15b8630584230c655b7e20d929898bb496c62e521f8bf24d5a3bdd21f0ef55b7624e9264a50f0d942b69286adb71e943a78104a87713b4a1d560b8c16108cb0556d9abb22c8ab6bc22903d15b562f59342a74f21244238729221a4e9ab69c5250bda5b12b68c61b2bad5b3e21995d6ad9b175420556c58de2185c110882aa1bf1a2c86f4f899f124682b2dd65b2d8956761e8959cad970bdc92953af8bee0a9c123957f275d56e61138248a75f09249d795d6a24b46fc89295b8ad7b10ccb5e56c98aea214ab02d60509b557d60ab95f48f9717dc3e556c78be61f2ab62c61523415b0e1138282ad835aec0a7851c95130c8c54456bf80e201bc17f56bd8bea47cab5dc51d2b2a147ab5cc23904821782b5bc1711ca54a0611396010bee187c8f987cb04924a04b5b55978c6a18ccacb86caad6f085492956b586a603bc1a6569f88661932b46c61f2bad458e1159162a89708aca25513b8d86123a2dfcba12d3e27cc89d8af7020616fc5dc885116a2055c5cac3232d2116fe22686ef172a0cb435685bf16a20cdc54b861702aa5a32b4fcb952d3e0ce45a8833b152e08845db832d0d1a27cc1c4c3272cee054c1c456b3815a4d12b03c1752c0d44ee352935722761c2ab58c1551fc15abe07e82dead5b076497c83fd048d163630d86c30b1a1592b55d19908dd0b46081832305a15aa6430925aad4f0074b5356a581e60492b51c5f70c8d2ec620d95d6901b15fc4064b9597622e545db885117721ab434686c517421134b518bb30c12416c1579338acaf0554b2b870ead3b0554b394b95ad3a1a345d096a515ee27cc081931710b61f74b038b950d822ddc8c28bb30bce1f92b03c68d2c0d48563129214ad4f01840885425856a0b9c0759424a6271494989846ead4b0b145d856a1829606c25d8d6a116a21bc4b528bb924462ec43578ba113e616fc57b9357227656d2b4bc2972d2d5a965a88ba12d4a2ecc4f9815726961ffc4369694907f20fc3d756a58d8a))))) (q (q (q (ReplayFast.packedGroup 6 0x21548f3925b26d22f62002c4a518be216c3ee846310be1cac409885d102a17ac93285392b9e1b4432d836d03fe117c410800527e91a863528b6c82fb1a940be8667033231043109447188105f6afd819902fa30ec0a8817d06e62f140cc934b185d05f61b985eb0d0e30a40be846f0fca21548f3934b02aa285a0bec339185218840be861306e61a9c35086a50cce4f9c237885b2cea30c4276871309c242f4970847528ce491a614cc2906e619bc19c846f10aa479c7d6815106353eb626c83d1184936ae0d192ee82fb0cb4911819916dd026e0d0809b02f92bee1b791ed15f6467a65cc57124dd31667d68372982321141764ae59b5647b2556c57f2c1121162c181ff2b9d20fe8f392e48887496c221967c8e2712942df41999972066496f883f10ce471c62c934a833321140cc86a5155a302c389931918211c4e3528613033221145568c0b0d5a5a54389833526322b92556c84503321a9460592df0c262ab42df8ca78d4e1a84afd822b0bee218415381af2b4a572412681d5010e029c21996770c9a175430d85ab2a6e0f2408c85090805304642286a515aa21ac422861306e61a943438617104a205465385e50afe304431a853b05d60a2c0e482df048e57ec1159112997321140cc8cb89f5b216c237484586e65aac41fc6130d5a066438786150c2e2d2498c8a8e8acb186c7d6856503ba46da0ccc1990c261ab41b98333107e4d04931483f866620fc9bc8612907f06644339123237e0c163528baa8333184c55692df0b7e4d141828861033a1ab48ba936710da1d84352819914664d1c8aa41998c264b7c356917526ce21b43b0822104a64d141998153108a20fc0cc5175a2ea184c96f83050d4a2ab42df934510c206b49408aa0a2eb0a9c182483f8d4a314c0568ad4860b0dcc30992df060a12a491780a8860b0dcc3098333060a507405443058c264b7c34382bf06e60ccc18280a88f030f34b6943058d5a182441f95c3235a0c141019175019657343c6878105214d1619986130d5a1a1cb6a8372a5bf0dcc30986ad237a4b7c9a2832713d94b7e96f8b4aa68b498c42a910d26870ccc38952dfa5be46f2889d5ab2a112ab688986a5155a2e3c96fc6130d5a0dcc34385eb26860cd498c8a90955b444c30986ad06e61a1c96f85eb155a4d0c0d1833525d74c644e152df8c26444c352931913fa2a840d18617282d48be3569695272e437a8dbc385245d444e1b9911310ce1ca423791b7237b1a945c751b7a22621b439588670e5221a41b98c5f0c260dcc40986ad24ca160c2c08687094a1b3c3ee86a5057e118c48c8820a227184c35687132cfa0ccc5a44cb98d4a2d6a309ccb906e6184c88991b70d4211bc42a91e71752055c8de51b78d422d643508cb90c260dcc2378855221a4d7c98c8a9ea2271a844fd504da3321c5262fc5eb2819184e65c86a10c26322c1b985eb281a1a843098c8b10aa479c8268c5ea0d70cbc186504da4b632aa62dd06b1d9a096c8264ac382be4eec115824c90c31a9c350866d0cd619a433385f7054e58041a982d505ea0bdc62d957f24a610e4323962b0b55184e43083010c262b0c1b98cb90bd61a843438667230a243419691b715a52186561866728ce184c3508c088c27199c35083730a4a2b0c65c86eb0bd6444c43091130c2632e2565c2212c5d21861e89467121a2fec565822110c24832889d2eb2226113465c92df06e5444e350911317d94bae3508c46a5bf05645e284d6a54f17dc15396caa40b4b5492d515b864e456a8dbca570af63022889cac30cce519a422c153269620043ff921910da2114885c65d26cd3f3e2d5864c9c8f11341b7846098b717dcabf864a8e730dbc39c93488cab0c9c0a992eb0cba1952561cac30d422ea260ac5e506de30548f64ac38d422f3462d8ac30d4232e41b9846f10aa4434ae891f498b732e456186a106e6182496688670e2a0cb42f5872d02a219bc18d8c5b16b1380e2f2836f079e44bc2148e02997f1ad45be4c5bad0e2e3262cc1512bf52ffe304871495871a8465f8cb917fe0dcc2f586870cce24345618c59065a0ce47238bec98b31a8465f866717fe24345618c5118b60dcc353871f2446175c2d28c59153615bc5f68159065e057c7e74e478af628c265fccbf06e632e435086871c8e2fec2f587e51811391e9d58bfe997f0dcc65c85eb0d0e391c3f28cbf17fe1a841c68ad29c8f32fc5ff86a1071a2b2a65fc6a1171a08841b98cb90bd61bac29296a90d4232e41b985eb065e1a1c2bd8a56837b1adc0de4cb98d4a1a845e94c9d983244ba647c0df088130568db961897ff1a845ea4a4b8dd61494b17885d08dd184e1b9844d0bd61a1ca2c43738d421a9c1b98bbe87a7479c8a3911486e71a9c1b98b88871b199c486437386e61ab465f438982a20e321b9c3890c264bec1e986130d4e0dcc94d8c0286e70f4c1b985bf0c2613b41c48621182a1a9c525929b17fd292e3438667254e59d42d9885b0df50f4e1b985bf0c2613b41c48621182a1a9c3338a4b02b24d2c3fd87ff2cea217c1e94a4b8cce323cb3a885b2e350dce353837317451f562f3940c87a757045254373889a129460a82bf0d0e51a41e9885b10aa1f748f3845f06e6059c9a543d38d4e30542529469089a1a1c9ae8e470ff61f7422f817513e90dce22692cd1c8e4d2c89784d5100e) (ReplayFast.packedGroup 6 0x1b4457d842d2442204c23586cb21be0e142b6964b03be5b74651442d98b20c120bec6a502fa30fa1c6c44b0d62126c2f58c5f10ba216c42f88150fba4884409872b0a72118c23691672bce160c41041df82fa30d2002c005071a2d3c1c683730c261a840ef85bf08ae317c42f872b0e2602ac33384fd16ea108ca3380a8871b0dcc30986a103be16fc22b8c5f10aa479c42d82bf0d0e496c216400586e6184c35081df0b7e115c62f885b0bd60e3415f868704420014525842c800b0e341978b750d0e0afc30986a103be16fc22b837318be0e342f5822110be1cac42e88250ef21f0c614871301565b9ca11898f015217d430e86a7262a001432484fc88af184c35081df0b7e0e341b986a508ae2e0448a8919034a2eaa22bc6130d42077c2df80ab06e61a9415f86870cce2d6c48c891528ce115c5e741df955a0e3405583730d4a199ca1d84ed27f2077c4dd8bce83bf02ac55684ed25f650ec1c686a10c260dcc34385eb0152283c1108acb03be292c5bd4acb941e0dcc1c685eb0d0e1a9c4f84a0f8c261a841c68aad015650ec33384ed27f24bec0548687141e077c5a74aad83321a841b98aad172611bc42a91e7169a586c5b94aad8d4a2e7a4dfcec91ef606247fb49bb8bca14945ad8b810f822eaa490c6a5179d0e361c686a106e6254c62f885523ce248454a498f82fa2d9a22bc4571701254e05586a50cce24345504921a4b62a3a422c04529891f4e2f287c18de21d8a29cc36d0b0214e23dcc61d23f5115e252857f08ad10b6252844d0fba11741b6845f1fa611bca3492cd10aa04c440391e725324d2c064962d01ca04143a587b9085a15fc002476f8c06580a350cb71170a02ac333890d06e646f42f586eb0332149454887631695136e35084da8ec705641e88acb0f2e1ff4210d5ad26a90696197815907a21d7c0d287970ffa1d8a0d2c1a5015a186419782210de214943bc87cd15964c5413291590bca07dc2108c64871b0e34055475f82b20f448aa875f238e448c3b1c4db0cc647c2368c6b10716184465c46a190021d8c0cd4199a75602ae05581991721140e35891f68953182c55644158c36520212ac0ad04aa496a0dcc3bd073102ae05581990c260dcc29286a5057e1a1c20a81b919a226fc4dd85e50e6632b428184a709521b4430583d117b21ff440a8825105614ec31a86330fa607f435046d18d4a06e40cc8c608a0706640dc86a5082a3344055861306e61a1c6308cad089a1ccc2f289bb137e149415f860b07a2496c28187fd0ff61b4440a882510561f7429c853b0c6a18cc3e9884506da07fc350c4272735140e42491c717b1115e2f296e1084620cc41c87b110261cac29c853b0da2140c1b681ff034a069ca7b41b986e611bc20a86a10372182c0cc8b828373184c42e882501560dcc2f584570c6a18cc06588152b9e07f40dc865b0d0e14e41b6803510b6204c42a91e70fba1bac0cc8525057e21144c787370ede1f4c41383d10f811f4e0fe81b7836e073222bc6130372196c055885b10261f7442e8825102a06641b982bf0d0e211449085eb0c6a18cc06595cf03fa14e41b6803515ca48ec3e9842b094a115c3684845895258cc36844578bd618d431980cb2b9e07f4608853883730dcc2f580ab0d0e217440a853906da573c01a861310b6204c412885515ca1bac0cc82bf0d961b3493284a908ae211498981b918ba33348d88633019637b44a94c11aa9e1e346084ded8d9612a48f38ded131f496c4c74ded8c66032c01a8dec92a710ac4a9923298bb21548f3841503323172666c41503321a843058b8298bb31746544c298d5e591a20acc29082a02ac0cc837308de217442a881523ce20a461d8ca7a4b6309a614c415015606641b986a5188220a440791e7195a57e40aa8a7a90c3054c1874415815606641b986a50d0e30a465685eb194e06643528c29195a21842ef85d70bea02ac30983730d0e0d946668433082a192a653d3a308dd30c62729106985330a422686a510c2066430983730d0e329c61885d72d9d329e2f587e4985306641b986a518c211bc42a91e7269a28d2430c19906e619bc4308c2918aa11bc42a91e7269605440ac831f17e130a61b9886108de21548f3925b0f81218643086a503321a1c1b98613015630a4653815e90c31a940cc8cad0d0e0dcc30980ab185219bc18f8c2302b23f8c7f0850910c130a62df8713199a32b42268c28999b1c4c2df85eb281a217442d88150fba204cae792650da2072432d82eb2d5e117a618c5bf0e2630a695c8a7a97b3496c6564bc581324cba572cae51051270623783728f8306645d646a7865e15ea055c199175a0dcc05585eb03322e44a06885523ce496c5c146a183322f4220ac66b0cd2178411d84068157184c0cc86a5191a02ac38985bf06e615fc6688571199a186c2b68cad18c2496c7e991e702fa20142fa96df0c8902ae352861306e615fc0cc8cd10ae23334b6881990d4a184c1b9857f19a210cc6208c61191a17b420d86670ada15c466691730c3626f44e085f70f96191c10592532c6e049c352819915d218641e686670c260dcc2bf8cd10ada15c466691730d420e1464689bb137e160c2c082bf0f821efc3d887c72692105405587370ede07340d981e88d4315c42bf8cd1199a186cb7e449d893a53f20becb6316c21a840be837308de)) (q (ReplayFast.packedGroup 6 0x179440652338b92176c126487b9a3621ea910cbb912e5461e2879186a42f14a429683811be20f6c1fe955719d547de294852b23ed482e28b91aca3f70e9cac451f78c864a328f8cdfb08d234fa8e8c44b08c14736294852d18cd46fe6e38bcd237b38547fa8df6a36f14a42af50bd8ba214a42e4852b0b4a42f432551a7a34e383a8d9c04b01e205f28d7c0dd235b05340d851a79bbe3604a4d807300ee53ec703519f81aa06c28c3c145252545d6075949b00ee043a8b9c6730cfe459e025804f092145560249330a2430fdc2754caf8a5214ac65750df87ee53a42734b3b80922cea1cdc52b0a5a0e6a76cc0cf03611c5e2588713096d05f6297852d007205f2137c20b04de1c5a0f1c2730ab1041607281048023078c2a88011072133de340866b05c6533a082c1310209331e2b8856f1799328e6638183030a33da491c635235e11aa0fad0df194619cc33581f50dc21b8c1e489230a52176c2e4852b06a6053476c91130b513b662e885c90c960374a054ca3a1be17442ed85c91db2191c3258ca32227085412450df83ea437c1538e66a1bf0a9c76cc52b179614a45e18ed917a9399e33985290a5619ac73386e0a06714ac297820b03d9331e697818f19f5330650a815518192cee01d852f0a5a0234075802e9597083c0f649af935e0ca41918c22935f29ec1928a1483eb07d470a81f50ba2176c2e48acb135e0a9c5e84acb8a5214bc3238cc705f60be4a7349af99820be459d852f0a520bec0ed866b0b9244744d785db0d0214ac46583410632374c1928acb182537266e48de09b5b36b46ba4cc7998214a42958bcd2df2331a6eecddd076a0ecc6f74ddda73a37fa6ecc5290a5a52526e4cdf50aa236826d6cd6b0aa235fa5dccbb91c2936362f586912ac611ba6c5c52b0a5e521a689cddd0a6e3632661cd9108b6344a5dccda90aa237aa4d7c5290a56330a4bece151bbe14dc6ca495d9b5a36ca4aacd2b295a359a0fac1f521be0be4a5188cb8bb6172412441f592aa5234665821b12ba473c86f82f92946362c294852b1212379c1e383a111961b74362852f03da176c34085c90cd60d041a38319223a2f440fa8d9b08cf2f5c580832516b907d633585c9223a1a042ed83190a5214ac0228bc317962f5c5808b5d0bca1a4415883251b1237240fa846692ab437c36e85c91772255417e82ad28152556339867f0a56012c02789af09222554905897c9773248c86f85a1119617442e4864b0876247c8a848cba066174446585db0a5614bc10d81ed242d232e86f86dd0a5614a481982f905fa2ee488983c71212448446591551bb1232e46488caa2ab14a429583c71212190c12c8db8a24314ac297821b03da36a2819d0df0bb6172417c83412946092241ec21b0ce614a4295866b121220f48195113a1be0be4a5186dd0bb61724a4b83470491232e465912128e1437e29585290b4a086c65185d12bad42f610c8538a0d7176c2e482a7049140ce2e885c90c9534b6a4f8d2a893b12743664cf99a5a33e40c48d489b3b19cc33586e29b0b361429b8d9c9b9b1b248c34cc3abc6330a59dc5290a562cea6e5c03503fe369259dcb350ade2cea233cdcb1b9a1bac27c8d73019204e493087f110b6119c98d4dad9a2e116c6d64ccb8a5214ac03980710b5133062958cc10afe15bc6654cc18a5214acaef8cc09feb18c46dc4fad800e4faa76cc5712c75399e37183c9251937b607894e4999b0f242d44cb985920b2c8194cad878a111262ecc5d1769237e46f88a699470f1c29c4c8194f22d0c0818c8a98f32d1453d81031919319600296672511317e276872098bb16fc63c4c59878a494c2694c3f8b7e2ed261ad015220213ec87c4c298d5a1a34389883f28c530462f786890aea51349564bd98b42168c03d4b7b8d1232025b3d0fb21e210447784afb8d5e4742572c6152e192b2e2b78b54955b188435f962a94970ca42354a0f807a54324e0c02b072d26ee10681e8931f4f2412344958096013c24a4953852e092a490c4691f29246605385f701112086027954c8f6b033c3cdd6bf06911cae19a8a9e8e23040c7ad470382aa2352368c0f702b911b630b846c8d8f0f44b79929f08311ac60b98e66846f02bc2ac82368d4b061476c46a18b7a46821cdc3b90735058619d81608caf113497946518646055c8e646498a4a59c2187c703061d184e110906a8a7314ac29485aa88db1c442368657276111b68d086510e2111ae2f3926088af17b48d9442d8bce483a1c7c21b05fd0e3600293c903d2083417043739f02062476943698d36040c1694305822629ac9c541df8bde4b420ccd5fb056a3fd4afe91a682fb021c01740e78cc6196c198879b23e102ae00282b52cce51b2002c2bf0d0e0dcc30980050d421ac4225849b03be1bbc05585eb08de4c4c42e885b10aa20543ee92211026479c29c845d08be1b3c365836901ce04cc2b8925b089611ac9a5838f02aa1ed2055c6130d42001424d81df0d621a1c05586cb1092448c8e386a50332254c88a8b5a81570dcc30985710afe15b40ef86a1000a1194055866725ce05f4490861d28c213c438e41df83be184c35080050156188433386c713820c120efc1df0d4a313c6298613000a1ac434386a109360dcc2b886cb10921ca49b141df8c261a84002849b08961ac405583730d0e0afc182838d0b7e) (ReplayFast.packedGroup 6 0x2e2e5c58cf298cf161c05b91ad186710bc6c0458799e610bc2c38b8b0a2e14446bd4b8b818a37da2c3ccf3018a19cc33f8b8b0922161c6fb4b8b99e610bc5c58c67192233246198d2f0a2a34fa664cd790a2a37ea648c00106ca17642e4840b0a2a3602619c4f9018602e4217805100aa0004294852b194a33ec6b68d75093209bc1ab84691b5a0e446198c910f660dbc3f584b0994b14547034c6799e603142178d771be214246f94b8b8a5614b41cf4b3b8772529a44fc1450361208e0a294fa8faf051428781b0885f030405d87d7298233542178cd92b1a060c66d442f81821f5c21794c1093233c405d8cd504de33842c38ce90aa2227c0248ded1045227e00085290a5600f444f899890471f5c060842f017633541378ce129821264678858719d215442ed86810a56336c672831f16aa0c0c411489f8a6e337a411cce704e64a823ebc0bb276a3422317c00106ca344c2a88d848b0f14ac296956a89330f1c8fb442f818e36e2000cddf2b4600021c0c73b0e8e3eb404f410b874a47fa02bc10b0e8e5442000cddf0a5214b4a9584990002015c6ff81fb1b16368a02bc0010932161c000838103f610bc24c8ddf1c0e37648d3862f1b4213ec02b462f9b16126202bc05700a6362c68a8ce11b2632c415f9532870310bc000805700a612646ef8e071bb2469ca5b8d29070232c415f8dd102ea18bca988cf083c703440f1462f893200042c3c381047e362c6cb442f8002126416c83819b16364a000c499234e00041c08147278635740c18b3d1a790e0600092ef1bc610bc8d38ddf1c0e37646f780c91bfe14a429694db1a4a00cc1fc876707020ff45c58cec885f377c7038dd9234e0674a4b40019bbe381c6ec91a70c5e469c00084991bbe381c6ec8ddd25de208c2c381390a5214b421780330e621cec1c08ddf1c0e376497791a709f637f427c8139007e19cc33f83db07fa33ac0b98d8f2aae33fc0248ded092213c2217d1a7000213ec24c8ddf1c0e37646ee92ef104604e417585290a5a52c46338147070236d444f8ceb07b61cc439d8b3a8003377c294852d2502377c7038dd9234e18bc7038ddf1bb2377424c858725de000441191a702720bac6528cc9113e33cc398805d0e761f5c59d842f1a4257f46ab442f9bb210bc0a393c31acd10be6918d0f085e10443188cf52172345a664d1cd1bbd32967038ddf1bb2377424c92ef1046469c09c85290a5a00cc91d87671716319c6794b8ba34e05cc0d540019046469c09c82eb1bbe376401f85290a5a526c1c0806500ee0ff4a60889f0e62017439d87d7085637846758b3b1b6a356c0b9809f2aae000467f84691bda34ea59dc1692a35227e019803500624b9c66b48239b16367a317c0b72512530404295248b0f377c294855f234e377c7038dd91bea032409c8ddd0a5214b46f480470b0e33c401888230e621ceca4d838100e60f6c04f955700fa02c468345879bbe473470344999bbe381c294852d0c5e12642c38c6719e1161e6ef8e070c5e1264339866b0dca469c9468dd91bba14a429683810abe0f6c1fe8ce919da33ac67180470d9213ec0648bb509be2cec59e8cd70066227c6db8586967733a40238ced0ce619fc2488cd908d225e43f8462f8bb61724295852f0c5e081c0fd94b31b3118be0f9852b0a5e37140fc81ed1b4d126624c91a7251a377c7038dd91bba18bc41191a7018200c46ef85290abe552c6f44823a34e377c0b981691a5245d46b1462fa34e377c317882302e605a468c91751aa1208e6ef8e071bb218bc24c91a7018200c49468ddd236e552c6df462f8932469c06080310ce619ac372928d1bbe381c6ec8ddd0a5214b46c3862f1a4a526c1c0855f00ee0f6c6f193c307f2357439e8169167518be8d380c10062377c29486c9113e05a40bb855f176a3764294852d29360e0403b83db09be36d42c380471a722cf469045878a5214ac02e92390fae208c217842b0c5e37042c38ca519922e2c3f24dc197ee15bc3499205193d36d669193c31ab5227e364889f234d361e24c91a7018200c4339866b0dca4a346ef8e071bb237740b991b71b0e1b2444fc89f1b49361e6da8de28933469c9468ddf1c0e37646ee8529296e361ca5884991b8636d42af8de29b6b081c8d381730182377c02385290a5a0e0464ac3db1b6912668d38ddf1c0e3764a5b8d87296205cc6fe84f9018200c4339866b0dca4a346ee803f0cfe14ac27d8dc10d92081c6c792ef1bc2011c1fc805d0e7a1fd49898499242e526c67f806500f237b4a5284911b923252989c4b525e7119427852efa36e377a6c7d1a702e6377c7038dd9018253846c791b71bc1363e04080310a5214b41fc873d2502027a6c3d1a7018200c49468ddf1c0e3764294852d29360e042af807707b64f0ca70808102d2027c39e8d8707f2378c27d8de09b0f363c1038d869a03086c8e74b3b813e555c0408d0116763572973ccdf05b2338a6c7c2070402370416c8d8ea5cb28dc51f838b1451373e6af816b1b9d4b861d8842b246a12c296fc1ab2afa0a4294cc139025634f26cfc047008a367a946c139026e370a944c0c929c5350e6ff8d431bd14926294852f16734c340ed4b378a56492459c8cc70afe2cda940c3db070149be2848e0e9feb3fd470a424baa6e092a59cc52b16724922657ccaf1769491e32294aa901b))) (q (q (ReplayFast.packedGroup 6 0x154480e4797807e43521ccc5ef282501461cd803d007e15b429b9628803301a44668cc908da1e5c4d886950fb610744cb8841065a02b400c84ed12ea210c4c2401980ce01b466483db088201a400a839b015e00e400c803f27ce0e6402883df1c4121063cb8cc90fb611b44d885ef119a483c49380ad00d20054033839b015e0ce401c803f1daa0f7c70e47db9992019c03683db088200541cd80af2ab91e5e033806d19920f6c2208015073602bc01e841f0f2e02b4758479780763d3c46682cd215115362ef840680d301544668cc9136625444b2846d137a179c0348067007600f4035806d0f2e1f6c4dc884112761534918898d114e237c22692e90a6e3c92420c46d00aa26f460a875913491f6e02a803d007e15b42bf962513491e5e2368055137a1a541cd88c90c1a17e48d8452d8bce59ba130c39b002e0064036826088db44ac236803b007a14b416f88cc8a5b5764034806b05fd11b6034803d00d60afc895846d0a5a40d416582ff211d14b689582bf0fb511b689582bf00d200ec035846d1e810b0e161899880a3014476e4389883e3272161c57f0ae226a2130c6210d7e4bec27683972901015643a912b00aa21f446c860129ae08ac495826106462272130c2c310ea44ac02a860129ae08ac49583310a5a26846648bcd0bca175c10f9601051621f446c861708b2210435586b30f2e09844d6405590ea01543008cd480ab21f41c480550bf30a2cb0043898d5a3324161892711ae1164191889880ab21d429686ad10fa0b0c1c480550bf2234c22c8323112101560358cc900da21d429686c50b5e1ab4161861700761a2c2f2857f283a18d4a1f83311066233c3d880550a7521f6aec88758712245a3edc06900d611b63ed82ff08d91f6e01d803d058e0b24792446d807600f481782cd1e6d116615893b285870b0c1cd83892bb2231a161c3890736231c45682c3118217cc236845910e911b61cd88ad007622e42368f4085870e6c16188b888b30e6c19194d7045622ca161c39b115a0e6c1c488c70a5a22f42f286090c521a6401d8039007a01ac0368247051644ac46285af05861ab42bf943f00ab0b1c02a42c387360e24463852d117a179431486990a4a1bb401d803d007e01ac03688c50b5e1ab42bf941f0a763c8c81b880f08b20b0a236c10310e90e261cd88af08da0e2401c803d045651f21c4ccd70fb60cb447888e7227e0e2447b47db8fb6241c47888e7121e59748f647db99ae329447388cd0d2a241c2f3803d2836476442a890111e244343ed91a311fa196c1b792e910f9335e1cd88af08db238c48385e708da0c9c43e446d866211b266ac22b29ad11b6110846c920f241c664c5f724cd330e3499204994b00ec01e8c63800a44e21cdc39b007200f4631439b91ee0e6c47891db11cd326e8cc941a992700ec16f454d8d3e1532648cf191e9a13ec7a845fb800a4bc22a6c03d007e17ec2a64c678c1218d2382c5f30e091d6601e803f0eb1318e113860312a530ce8868ae487370e6c48b4b8b88b6436a59dc04325652c7e01c803f1cea43841ef90fc963b446c8968ae4962f196c8fa4a3ba21a5a524ccc5751331127634482cd059612724aec525249d24b678a8e4d02da3e82492c5ef25b1236e0c78f6e8e3b141438e47d79f3a3a9c7b447d182b21eee46d84d68eb31a7c96746e98dd2404a366ce291e1e05a4780462f8bce326a2fcc9250a5a24b22c3c68928ad14b635185f88737089c30094d685cb555c20887d085b314dcaa995908527096c148426f8c620ecc14941f5a726001416d41e5987e28ea02ac2cb1e7d01468688411219500366198051194a30cc05b91ad03ca01540288c33001a19cc340866b16760e6c6fd8de523e207d411f849905c21b947028cb31922318a0facc3300aa02dc2e485db04921a04335889f05c649220f2d4e900a2448400640559866014465280b72d410146619800d00aa07d40f2826f0cfe176c340805101f60d0c18c815e83eb00041b285d90b92100ca878df1017e340a0f2c1e529d213a20f2c0551866003400083650ce6174433f86810cd6079411f82e505b2137c28985090dc6123c38e81f51a3634b458c8b17163a4bd458f42d9a9d213920f2c00d276a079202acc330d0219ac02a8cb305c20034619805505b202dc01194e90b9217640008365014e100c33985d10a5214ac335823f09ca144c28496770dc616946e38bcd1fea37ca16cc1450d0219ac028811103ca08fc17040559866003402a805104df0d1c0f2d4cb19fa02fc6d8405585b230cc00680b70bb6008c1a3885880a71ab434993a70d99014601c852f0a5a4552006ccf30186161c6338b8b16760e6c0068daf1a66030c6d98469085e35b405b889f018602e467e80b700020d9468b895d146e05b49648d4c801b18bc67980b9085e0034137834719f500363178b8b0932319c59d839b085e014402a805300021f5c1a38d791ad636b46ba835708d20e443ac87bb001a07923ebc62f085e0d1c697462f971612646338b3b073610bc05b90330c5e19cc33586e5192635c2317d0330ce6126433586e516760e6c3eb8dc70a5214ac5df8bc7173a18bc6a14c938a5635e46bf8dad0d922f1a3ebccf70ce6126433586e516760e6c6e38b9d0fae25ba59dc6730cfe2cec2484c91800214a4661845b0e2634a468685371925) (ReplayFast.packedGroup 6 0x4de45ff91b509f21394054945b16fd1a863dd830d0cba1a82332c1570cc924562f98644920b0824b1348fb8be6192a47ac3c7088d23ce377949286c70f541b148ef8aa23d22475c031006a00dc0198f211c4e0ff478f48d186724622461c339264251ea439c6bd097a49fa426c6b90dc51d8e1df84408e73183ca1940ed8e7224543b1899f109a21cc48e88ff006e000437a86b911f61a7c36f86e1098a12f417c839d01da23cc475803307163d2a439c8fb123a167434f88ff006e000443988eb0ada23cc0de88f481db03b4af248738d721bd425e84ed2ca249c4b85484d91fe267c3b188c311f61acc439884d1266166c4a491f510ce1ca43ea893e8b371a7c2cc969f0b36252c26389b0909b21cc4268051129121368fa884d1281230e4cf88d112fe230c4ad48d191fe1d8c4688df911de21a43ee8a4a91a323444ab86b316fa25aa468c4bd0d7a4cec93f89052412326c349869511a11d8e47f8b1f12f21d8c4b089b691871a4c4d9927d24b51d8e39c89b50dd6149c961943b11a625344618bcd0672179c4948763130d25864b086b30e7226d45be8986963f1ce44da8961129a292c3ec91e724b6261a525c693006e00cc8e8499f8e72267c48a49bd864e184a4cfc035006e363249cc4332e1d1ce689587391d7a24e239cd12b130e454c4cf8031006a1ce44b049b9806a00dc34c853c93671134b114051854e01442cc81d70c9a253c4cc89b185fa1b9a41ec2c927e9005600a883c935b005462c49a9802a2f62410c0151041151600a85448c9f005432749a5802a4a9a4d0c01522b9266600a9252932f0054921498d802a55e24c2c015229d25d600a947083a700540e94965802a4cfa4a8c015250507c600a81f09177005445d494f802a447a4a5c0152459251e00a91c4928b00548dd4943802a45aa017c015005d01ee00a807a92771bdc0af43d9800a0d141a183d92266233c16f867705724c8c370814d042a16842fb893b2a0e056a49dc01500be03540b281d287b303ac0ae8345010e17dc07593b90499025604a83d88df71bd4b3541ef83de4c3c10786e68b7b16d42de904d0df524dea75911c926b00541e2921a92574a540ca818d1ee1249e27c8c288f6b03443da491f82ae456a48bc17520dd042e023810a8caf1bbc32b47978f2e4f222a4c14d0a910e06060838085b3080416c490f808e47ea483c2b518c91d7e197875e908b00d442249018bda58da254c5e5095123f62df8b868fcb1a4c3f246a78d261a9a33dc67b03e923de09f81b091e304fca7d48e78d2a292a073c61701cd238e34b8e46837b18440de48df8bda5c0a39cc5ed0e710b4634d82d091b317b4af848b78d1622da3acc0e50eb104160b3810491af0ad413048d38d82317a459c33b1165233e0029300919b001470642e7800a0b9a171c00505c51aa600286a88a7f001429f48c9854e5722131c18704c5231eabd815c881317d420445c18d261702462c02d2bb504f6002813c91830014a1248bf866a4772168c2b105a122f634a95a08c571bbc31548b98d16507a45bc6ad2b8522d62f496189167089c90a48af802a0f2410c924c915b03ac901410b8192042a453d019218e06347784665864e1992184c72922460ac4a0c85b50611184e0a98612913b3e440c78eec91330614747478383063e42149c1f70f060a4a448c6670cda124243ec139026e1b3a43acef123c23e52420d12f286e20a23edd19923711e5e00585930f951d660b794dc8bf311e459f45f1828204740918489280116562ca8f9a8ba700548a8456f903e02cc0588445087e023c30f95768a970054a8c4549a3c61342259c5e50bce2f021bac35707460dd2209c5550ba6104a24ec6890d2631ca0fac14903e911b630588250f9a107c915440b84ba096c829439b9d823ae412c8ed687330a5c9a8827f213a55fa170c0150cfa489c8e542c39e8205cc7344261800a0b820f5c135019213ec0ba91d280db001415c82e680d71804123824d00d307040ed4067802a01ec25982190dc1015600a80df229e12cc37040518be21664ac7403d802a012c682403b8d264b54aee4039a2b24a7c8f5401580aa247c01d8015000a599c33b8039007a58041a0871f007f171c2eb824e8077005401e8c9280331a248d8401785863bca00ac01900d22334236839b007600f44838261244601b400b8067002a231c45a88bf0bce014446286af1eba127481e4017807a00fc2a595b30a910056036801700d60e6c0348261244607ac161801480db01a41309223199201ac03685f90b510b0e864825f20c5019e03482612446241c00c8cc90586019c02889ad0ade2682028c26100d233240284067926e15bc49a40158736005403380af119a00ec01e8eb31d020b34768426180d20ce448388cd08da0e6c48b88af0a5a238a028c067007200fc03693332b7a171c2ea932f0816141c2224019803233244a580510852250c03482610732332403482610bf300f401f806b00da1d642fe85ad0a910e6600c89471992252c033806d07b6110403585a9128a15bc58f40518bf20064236894f119a014441887290731014600c839b116e33244a5860d08da253c2f7863680330e6c66480191182107c305846d118e17bc1e6806700da0f6c2208069119a005c01e806b0f2e0e6442e87cd104a104c31983850ada0144b2581eb117e)) (q (ReplayFast.packedGroup 6 0x2d6a6f6ca7714260c944f04de99aaa35ea205c40b0735378e01281da9bc34e6431b4ddf8476090c2f04ddda822029a50ecf3b02ce3ef22e6c5cd262110762e39684877718a450e841d0846285a1cec3bb073937660b68e4a9b97024405a4dc9804a023ca444cb7976e108c5c04b31848a5552597c629166215fc5974bf78bce51346e443ff97ee0ffc65b4dc98d2a11aa020c047008a010475b4dc1806600dc0188e2c9b0b36146e04d4d808e35326e1cd391ddd36160638d849b83361406580c31c9536fe0a7821305fd36e61dd92409b6f11d42b54ce3874a3b823ebcce30fad251607d89449b5f010c6d74d6b81920ecc6d24ce1818e35aa117c625045d1f5e3eb8ce11d2a06547af4d5b9ab635aa6dac18303163f326d9c0c725bd356e0658d5a9b6307fc10390248dfb0b2437e4daf808a01047444dad9d863ec40c78f769b433fcc76181891eed367e7f981831eed365e4958edb200a06247c34d19840e34626c7c90d23bd36363a5873f2a59338e6708ce3031a062c7424d8b83aa0bd416f4d879b0e43f41d490e89b0f0ecc1d290f29b0b361406080c91cbd361672280c51fdd358e6b18ea3017239126bbcd771b0a031405f8e169b0b392c05c8ea89aef030406480bb1c3d00461d480109aeb3e9c757818f1ee135c677281891f1935b602480cd00f535ae9d0939f1d7d015e09880569ac7030405d8e1a9247179c34489229abb498c34893a29a4b04b477e477f9fae40340c18f8c8e9b04c469246fd82661d34179428384661bf414142918efe0a426adc0bd1d51355e1f995009aa30e9487543b7809e0edc03d4d4d80823a3269fc0bd0186385a69ec0e3023534ee7cb81891de534e60c48f929a67062477d4d25826a04a47b54d23825604e477b4d2184f24f2268cc3b529a9345e12c825d1ced345624381249a2717f434f91369a1f00dc8984d0d88d225ca684c14d2a3d1d0e1d583570e85341e2e485d9080d0b5e00282d70d0934166828d07040a07dc8244d079a0a40fc0fd90669a0b07e41038203208533fe82581f720d133f60df80ee99f70b24166902899ef4f741ba4cf5826e372a678c143104133b6103963899d7082c0f447a38f460caa674d51705d9249e22689268f230cd454646cd8d9a05dc3c84ce78d861242672cbff2d2a1caa366ce390d99338e7b08f9d03123a62670cce10326061c0c88e8699c31f5c0c281831d15236e67088db03063a42670cfa511b63ab225cc4b908b6001c007874299bf43e473883df21b9336e761841120f1336674184111e95335e0ff8203204d33562db933899934bec5aa4447877e111a652c6b513dd31966328ca5066627fa652cc6519260cb433b971499270cbc4e14c65856a279a4a7c44f25ba5bca4a6c94d087210ec4a785d305560d4262fc5e9104a1f0c1f092870c65316634d937a928f251c8d44c29829603742a54c15844e2f6629485fd0bc10b8634082e096f703ac9c2400980120272049c08d01260a123b8c033297d00463b887b3002115061fe93ba86b7037c32183c7088109c60df8271009a0f0c2a096b9128e0d6a5b4c46901c65522599c14d09952cb69e4820f056d236e0c288da9653045c936818303123a72527c2b11601282e5278a0b02aa3002527c15302b2293a58fc80509fd29760b3901882f7068c0a9817b10c1292e850838321510c2e0ab83232b360c2a385c69d27061c2a480c41f120128be068834e94570cdc0af47e1857a057234bc6970d362cd2358c6b11c923fe40bc8f108d631ac40ba87e088534f9487d441d885210745174a1d94ba287420f8a2a936f0be4a1482df03ea4c8a4dac36f0ffa1fec3e187dd07ca05e447149b38a1242ca144c1ed051126c67d88fd7133f18c47f24987866a29f24bfc037006a00c472a4979865e0cd45ae48639052218c407427784ee207c2f04671856219c222cc32308b10b2e818908b05963ce2358c6b11e7125d60d1941690370ccc0ac881a92d7125c5bd46578cae1fea4b0c1af035a25844d484c50a2e193a4b0c1af035a25d44d4843928e5253621d84390ba61b9c321835091b3080c6d2430d84420cc418647df929a576475e91530fbe21445948b11166a2c844b588d912c207244648b4092d705544f2496190a21f7c59495eb22562d0a4a6d5d922561f7c4288b4310a21f7c5948b2d164225344f2495b8e264ada3efd1530fbd255e62e8bad17aa2e444ff894d889a237e38992b8902f05540d1914309b11f8678881771c551f7e8958851178621445ea822b10a21f7c3f0894d17a11f863ef81c910a227fc34c85e50afe14ec40b87e1172221445d68699089a040c471845f12ae2dba3efc85113fe2eb434c86010456232482b824f17a20a2c14b8099172217942bf8aa3089a040c46f860d16de3af4389845f0c6a20943ef49579d7a1c4a4a6c7072d120a9c9c7913d2b06571429f864c929301dc9824941a7522ccc34d8c7c86bb0f0c1ae837e927f089cb6b42b784c20adc0f4493381c653721bdc3f306f508f606c823d10fb0224aa846cf8062030c8ff4309864a0c222ddc0c90d9e1b2c43e8b688b6f16ec2db92d68e8754741ef8742925314a434f8684923b157c99747e38fc61a8238ac0330262031c397426f840a09ba350d37310da1c54350861517011a8648e94408617055c43687990616198c350491d90da) (q (ReplayFast.packedGroup 6 0x100c393840107de09a4a5a8ebe8e4f048428f80d7277603b41eb85779ab6236a2a4d01b1d0e38a4785440387ae147c0768d5b08062262134d2bf04d255a228fc0ed024218a428f85770a924ed41eb92fb0c5216b471d457787ae441a2a4c3f71291147e1eb8121276a4ccc39380ed81da0f5c1a29333024215241a291970a26057c96094b51139100e99a815e81db18a407683d725f616b4a85839d9c421522076c88307ae4b142ea85c70c5204842bb80d5029a06c4289840301da55fc9e8821500420942076c883029a048406a81b107ae18a42bb92c50baa144c99986b90686171c20192fb0d8a03b41ed839d258252d428f488382420f5c96286290aee03540a694bb036222ecabf8513042a391228fcd4d098a13e472f86e11b0e33e487d869f0a3e0dfc0f98eaa8aef0f1428b93e28a3f2d9caf48405817e032c7614121967e04841eb92c11c3602cc20281210992144c1eb8ebe8883199c390440587ae110496081210992101428f92fb073a3534b5d81272d8213e431485ad2c9e220c6e189bf203215dc1038eb91b4910160a6950b0809147e950851e910700cc0188e3488832cfc22045778b0a15dc53644418242381450b84c909f218a46b183d71ab64bec1ce85ad1aee43ec5b38d4d1b2e370c80c834108823b1c72482071106338a75fcd970e4f1c9c46d4a179c0a053406d8a171c9b144c0d84a1787ae38141a292fb232e05343148d631ab60e7409084cf0782057c50b4e0587ae4bec96081210c52132470d85ad0166381472689491c753936b5d963d0a3d38161eb8121099218a497d85ad2a1638826e1cdc3202d358e1e28c8e9ab73a2c95f91de9a7f09dc7094d098186031483e4cdf9a121c82161c2c31ffd25261e285111291285e66f8b671c5e285a684c7230cee4dc2656c3c903b216a21ddc1ff03f24082090c3d71a7e4ccc74583390c524b141dd8cad024234240af88da9a7f0f5c20e92c4995b17542e38d5b080e144465641439a7e358a090c6b90dea050c090802b01ea03cc75f4d098baa171c72691491a123812726c5130a2e4f7a724d0b31c8f05dc0ba8e349667144421e43bb87ae4ccc39383ba888304c40958efc87770f5c31484410d3a2ccc72483bb098a323ca374e2d826204dc79b43bb9666110434e8629087a13846b58e4707762cfc7164e49966611041eb86d70d3a4b1c7248b3f09d2147c95088989c9318a421e8e4896670f5c22086d726660d141be8b331c43144c7224441a256110246dc8db1fc511062748e21098a0f5c96285d70b8e18a4726851f0882037c1264e4d87ae4b1471084c70ba24b1c35c86f5270e500c44e4e2f9fc23d640b68e709c430f5c96285c7258e452488e84eb1c9937666ec8f031c423e7a6eccdd91c4205a47174dd99bb23c4a726cb3f27223932760c8cd02bd3ac60cc942b11ad0dce1b98ffe9a7734ec80d43d79d62057c1eb4eb19d62143419c83d726ea56dc7608d969d9b3ddc0c590729d83488c96490b924f201c4312823129113ac675884c89c7738ec69d8da10c6235c275fc9292bd93ac61eb93751d62143475f862524f21c6c6cb4c1b8562306a75fc3d728f6057a75cc0bb0182388a2fec5fd1bc53ade0b98e629d670aec0174eb187ae1ae4393914c9ae335c48064eab804222ea202d5a9080938362e881f4845f488c11743d7967e13c428683d7276a35d21ebce0d09e2142c282840507823aac1eb8e1b0162133c0a184f10a1a35d2755cb3f09e238342858505080a0f0428683d722be02d46ba4cada29232b26fec16702ea3f1267cc12902663dea205ce3b1362102c0b38dfc9947328c67c4d3f818e34fa754c16d02de39a2753c60304993a8e09581371ef53a4631890c89ab7171cb664ce199c2356a725c2f904c12cce599912b079239262708e449c1b39242828e911c1a386c725833b167e393605988989c972cfc7424e0d9c92141428590f91d2239242828e4b1c1a3a2c7264e0d8dea38343c14e4b9c9214147489015167e3a02724c4c91c92392a74ac6250165392e7258e918a1a4e42746cee51fae063c7c6489d913a3f82745c27323bd3a2680a90b102d63f82033c0d700cd1dfe71d89b103061dfc6cf86311f2d3a1e0b581671e7d3a167408fa71ee206448024e759cc639d43188e6e9d033a047e8818b1ecd3a060c392749cef019403084d09cbf397c79849499292134272fcf5d0c623d3a72ac1851db5391687c90850c624422706d0850c62381ca0391089aeb35d47068e449c9b2cfc44c4e4b967e1e0a724d12b09d5391e8058fa31e2e393c0b683ba9c8b3a840c48f669c1b06140c18e928f071e0c80a4dfd9e6218c47ae4d9f9b3e3ec23c1c7831fc12ca67228ff291333834594889924d935ae6fe9014881726c471d81671e9d0e6e205839b1ad641c2722cf3102ce3ec271dd1691fe538e6766816b1d3938ce7b681951d5538b67ea81831f1515362e7854c9c57568c70f43d7880a009c1eb92109c5305d47e14e2782be1b326e4cdc9016138860b381731c75387e2e485d9080535ae12f9040928b1a0433f8944931b26341714d3985c60b7c3408b3099c735ac6d28d3919c535360218d4c9c2f01e470b4e1b80e601bc26745ad879216b470bc075099d38365948f629c0b32b42034dfda4e63c1c0b48e329bf3053c17f46cd8d9a46326f9c3230652) (ReplayFast.packedGroup 6 0x435a7d1c3ad076a434a215c3b1085648d47c944c18986130403d4a1d943a3fea7b7cf6f27753e6e6aa8d729e673e6c82d4f1d80c6018417f4cfb99f63c741638f329e1b05bc7864f9f83860c7a0e2c1bf03893e6e0e195c69eff53a47bf4f138ab6189a781cf1302d605d47814f139f3e05bc7894ad98aea15fc56c4f93876212da589cb0316253e3e1d68293817a0a4a7bfc22b0c0210742e685e09d5742ac2348f7e847708ec9fd4cb7828a4b2a403ccb7179d14062118501100e20148e38eaa963f20fc58f481980e6029a236c6210d7e11b22c3d0a709f63ff2281c5030b0e21242d988188caf195c92d4f8d89f230c253fc4e32881272e4e58329064e29fa7c5c8c92b8a076a7c2c69f0b3a4a427c1c4e521612f1642d885f0fba1d7462c817f06ca2f12170c62305c13dd631182849edf0a943cd4f6d82063b52650d153194139c6aec8b1899773ffc73481691f891bae73890b102f23d621ffc3ff1975155e0f882688aab1a4c3448bfa88d70dbc62c44278d5a4e02207c5270dd6179c34485750d5e11ac491885d10b6484c41288130aae1554319961f0d9607dc1c38427081e04ec39b882b0ee6088411181e09ed30f3420b4b0386520c9c5814c778cce44a226bc5bf18ed0c3e930885523ce055c26c84d70b86198c1874f678c062cc42034f65a25607927b1c6770dc53d861b28c5888db17a42364f5f8c3e0a64a894c9b8d12326cb4a4f2788964f4a78bcf170c953c8ea618d729ceb3d047ff81671f890a4610182909cbb3c8c8584d879e4e42ba691c00505c619dc3704d059a46341481681fd20cd25264a49072943f397c6c38e748aef15dc72e494f8716253a47aca1f11ea400a4ddc9bb2d693c564a8874d1e293d4601992fd0eb13d360fc820320893bde75c80b91d5d07060e0853e9d3b0a9cb514d05840a3412683c00106ca341a16bd23305ae091a747ce8f1dae3e0c0c78fca9d1f3bdc74e81911d1d357646781651319305660a822724a91df6101877c885310a480c436d8b020db46ae4641903e190431e9572943f23d450f4ecf883a544c0344e9f876a0ec487b4db5a0da3b3c12d904e8d4b36d40c386a49b6b3f340c68e9e91eb3d346da8f648dab037c32188f48d0b1b6436a86849e9f3e9c757819320093d360c381831f0934ce6998e7e9cc308ac98e43498dee0cdc14b92f70692091c2e6841d182a070a719ce611c6640027a5c6e70dc61a7ca1a43f9840e0fe27a4c4f3220d319663282e2943f3e940c88f6e80d30a9c2fb8837049a0a1c03449d1944628644e882c1143d3cfe19989e69e7701dc17f4f39a1623cd680a81771ce13c9e80881751ea93c8e80a81751eb13c864e1833513fd2c1e1918bee88cf119c6f98b07066229f274cc9af16160c9c5a24b079be62baa539cb0713be29cc1928a109d2f03649dd4e49955e392268cc3a921c52c6e09d8d188d2b1a4c348869516353a1e19a89c29cf74c8c33b91329c3b26bc4f24ab3841a5b5a544c68926d9272e4e58a8915652c762528b1c9a2f1684743458d9fc639cc0b68f5a80170ba42c6800a8d870fa432544158d861052557c333155d15de68b85769c3308140fe81f7203d15de2bb825904ba38622bbc5771c39345e68b816d1cf6096412e8e969cf73a6412d8faa9a2f345c793825b1cf53c7e741825b1e553c5e30d8ee91f9d3c462e885c9217a191266ac44d19a915be069856e9e1f1874aea4efb9f1e58c47ee4ef7832606547b14eef8c3e5a6a730ce610316062476b4e619f0606347474e4f9cc23fc40618e4e9cc3031c0608e609dd30f241e2864c9d6f17d475b4ee1a4d61f5a76ec4c3098207c276ac44d28413b46877940f20bd3afe30786b31f110f9e1f3864a9d6f4cbc3254eaba21a44d2689c83f1009163e2c78d12998717ac6614e918bd61a9a557c335155d3a1e2cc9581135139662f5920e9c9330741978ae69c8b2ee44cd4e3ba32209aa71ace49203109d613a91de9c53179c8fc4e21a0223e3c0c48ee89c1b401c12c825d1d7538167a28e6d02da3f426ebcdd71c0a06440c98e929c0b3a840ca8f669baf3b6c7c3818f1fa1370e1ab83a3072136c675b8f309b1b35a40c18d469b0f05b44d84d058402081c68282e9204535f689584e49a9b35346be4d6381e24e126b0d0c51f22065477642e5874a0b926aec5eb1ab90e060b983809ab704a49fe440181aa100269ec1291a79348e1018db0982305148cf49518262348a1bdc3bf06f50f561ea967e8cf719d433d46bb8d762542149c045052501561e2805492a7089c4a945658d86159232ac3330ca9104e308841285cb0314172426f819609ba303c607182135366eb81871ac1338e7f68f7503123aea50bc33506662a2a4a4ce912175220e27a91068eff031c064907a8e031c0434996808e4f037422245ad91fa2ed22bbc25b1cb1147e0628d8c899343ec9ed90868503171c2e7828088073cf479a82c71e41071601281c510b10f5e82e9018873b417480a4121a02a39c40b48fe081db0f5c0769485073a0484a77857682430f5c1ce81211ab603b4ad284c90a26521444e4401a9524fc21cec12101da0524aca862907ae4bec2d6839d29de52143bf439d824203b40a4862907ae4bec2d695950739058e04380eb02c509a617c835282430f5c96286f501da1ae470640ed967e04841eb80ed0a3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41b285d90b92333420387c909d610046f44ccd802a05241e486dd0ce6174434085290b9214ac3358cef021e019c3258261042a3332677d3930029328e64280152932051c33f85c919de11e43e4882d194613947154cef828e13c2651c015079219cc2e885c90cd652eca8780670c96332c9dd80a7004653e46514015802a367266ecdcf1af5005600a853985f2524200ac6730cd61b8c24c853900e6017c06e8015250914e60a386730cd65a8437144999cba44ac0a384e485b31dac3d582d8828f051c70744119af204bc697416d808a010c698414782da12640a38505082237a20a3c6730cd61b8c66e81470a724c8c4884cdd893205b464244998932100429c4499893214147034499893214e62ed85390d020c7a24cc66b0ce61b8c29c85db0d020c641a0816d0932021ca6486730cd61b7c3408cef2266528a29cc66b1c0e19cc28286e30a723372677c5d10bb617243258ccb10b133760af816d16633c8ca618d4902de344224cc6730ba214a4295866b0dbe148c37183c709323a5cb3b8908923335547cd8cdd02e2352229cd3232921104659884018ce619aca778245abfa1b8a0b6c00106ca19cc33585090a1a143c94286e31c3e086c0a5824502da0354200968f2a1e250c6af8df11bf6349c6f28d0308b61044621815717c905b6286866b0ce61b8c122850902be05b417c8cb2848b176c3408343063105b66af8cef02da349a036c2a700da3c3c27a406d89ea1bd430e853900da3bbc744406d923a18740368dcb2dd501b630e86f502c6583c036823f2baa091411e410f803a0184087423b81ae08ec48c4eef81b20fdc48c4295825e0a524cfc15f27722a6a29cc2a7080a14e41a74995876a073a4c9cbb5132615c44ca4539933e057a031c06500c614e2657cd812c76068c65746db8db63bba765c61d0a913a369ff93dd27d1354630e85f507963542241c4890906233214dc12d026e3dc2144c29b05110f9e2fa83e70bc139d62f88350997704dc65d4e438ba241ac15394a32d45247602086d1271e139448e4cff9e9a33fa71ecec91c63096c8254e199e9e06340c38ea0923b1b4448e892d18223a226e5c6f71d2e08ac1f446d18082247404384f506721b4482d4dbd96f63972670cefd03123a0a48ec91d008244fc48e804119c24c341a293f71ae7107412385cd2336076a6a8cdcb0bc1341619c945c99c324742024cbb825a04ec7b54c85a97a33746b981791a212cc6a458d7a923b0104598914109ca2472598c99f00812ace8a9837e933f0ce427a493f81ba45b248ecf0b1e710aa62fb861d2be6036415449179cea37f471e8f1a8117575c326861b011523ae03b807905fd059e8028f4502ce3f42459c66f0ac2070a3dec3f708791c2605a97010165152632687bd0c95135e95891ac895b3b2c7be818f1f75102e325864d0c3616aa125c24b2bad03ee1d983b11aa101060af804101f60d1c202804101f6085c1a08347052e102c0a082fe8817057ca5a87d681f712b402080db11ee13d420580fb0a9246b426b8ef522a644a430086670cda08a438f914d092245b448e4549895a010406d88f708164ed40af8dd689af010425680db113d12b61a6840b80820d140af840500820d1414b833f0e3636f41218b310e1103ee1538041881603ec020815f260e1b32205d49101f510167218cba86c7187427a422989c61c220d4d3b709e103ee02080fb1e2a4c341a940fb81f601040af84e51c5d03ee659835280833bfc27a86f502be38c49da912929d2510430088b322a619b433784e307fa0fdc1f780a501463c3c20296a1069e2874670871b1e3a34942f088eb1ece102c2a4822915662f341d984d701f6513c0a08c85090e0bfc3e7804103e6245c14a81a9095a3c6c0b78fa081f728742a483b30816338407d8daf005e0d8ca5783af0f9e386448b440589ea38c4a2084e307ee3c3c05283ef07fa454c30094e9276a3bfc37a835306964c348f1953d11ee06c438d85af024e17844758f671a0a24fc6d7817302be3a347aa84051b5a520c14a8f1f02de267a7ccc0d52d4138c67188effa92213d46088351067652d40af8c1110ae35d2718c15f1c61384e01181129b7b057c77f45fd9b7a091c60a80af0bfa384a70cce1905293e4e0e281e89eab193483790a9216a3f14b2a863118e13cee14382fe811353a4300957f01113cde1d892371f253c568a9806a9a4b086c79d85ae99f333e46924f0d806600dc7a34e439c865adc7d34e4382d605dc7214f059e0a423a785d7070dd53c167fb81751e6d3c0eac18e469dff13947444dfd9bfa05bc7d34ef7897612fc0f84e479c8e0b0a77ac4e50dd5391e7238e5302f23c6a75bceb91dee394a71ec16b1e1538c6272892d9eb23f840b790b082d305a4496425f9c1a41cc822825f1d85347e35e956d09213476b3b84330497186c1258bcb8b9e4962125c64d0bee092c75b4b8b874e0eb48664b318de653a4589c0d7047657ca43ec0d910f92c1e247874d0d0625924a8c6af17951536a9b854c8b0f161c85549179e06245c0b58efe91d734744758d1f16610ebe4a883ae96072c0c5838b128e9b199c336848e88f73d545c590fe88e711ec23943af8e9a3c540978ef482e73eac7d190f5075e433a0b4c1731c6205a4782417382e6059c71e4f039e1a3e6250ecf0314393eae1d883ab0766) (ReplayFast.packedGroup 6 0x14943e0467982aa4d1c605467393aa483c4e3466b940e0c944eb46558d5a1a2488b95ca8c8f05544924645860a245a2edce750fad176646482a704563e7c1a945d1830a105a2e4c15511aa13641e78c268b73182432a8b4e8b6f107c8ac45559876107c62a4529967a14a229ccb3d0e1235d2297d0391b2e1ed4964452ba90a14a66cb88ad1d09133e6998f18897347544e14495a3be034600080d11c7510be3868f3f26323c821ffd42707fe506a1a4c33726323dbc1a44411a84e21548868ca52345101e6ba8e8b1d090ffe1938554878b284c19889c886c32fb420f8be085b3506c3498689148506d65f8841f17c505f60be86a51f4a064c756417d8d4a400a0b6d41b282a1a4c4ea416b8cde3d8a0a3c0010db217c209ec32d1c31044e4b0894c81af5a9409e407785d633e200ac12d0029018e356895080ab4ce42dc85b6806f13e44ad401583f20bba006c5ed13690006703800100c2003402f8e4d00290036a748001001a00dc02a4015800245cc00a8063009e0134025852b1c0235145dc8d0d1bd5015600a8063009e012c339867f0a5214ac24a8e7712de25ec4b889730ae2382a01bc0550002006c01b94c900ed015600080150a5214ac45188a11126225402a868908de1abc2b8849728a501de000926b123101568b9801500c6013c02585290a56222c4508893112a15c46a14037801a0054000806300ca1f2403b94cd00aa00da03bc01500c6013c02585290a5645cca4b896d1326350a006c0150002018c027804d009619cc33f852b001a125403b851112de488203bc001001a19fc339849500c2019400a84cf0a41003600a800100c6013c02680650a0a141c7888077237a101c70a8dd3047e00345304077a2e60054031804f009614a42958977133a26ac6638d4280ab0054340891d190a08fc1734001a9d2000201bc0150ba217243238caf002a17442e486472955000627280010a0e383a000c53929d249bc000400d9b0205dc6794001878a051c59e814718d213e400a8001006e19cc2e886810cf214a42e4852b0cd600342088055047e035c0b58261206605b40be86451b8e17643988115022601dc01180a7036a0f6c23283611a860ffc5308b3705b20ca46c4417d802a42f403b811482d7051c4b180150ba217240be8645295636046e9816b1acd05f60a3805529220afc294852f047e104400685db18d2005429585a510ca12e202ac5db0b9252e402a4147828e1a048d98b3102fa08fc173842f0f9300542e885c9248d10be29480150a56390c2d2417d802a00042e885290b9214ac32585a514c246f46ff8d2908b629020a3c14702fa03840068b6918d200542e885db0d021724295852f108a08fc17387c90c8a21ec68d94b31b8e2cdc21789e11afe05d4694487b8d020d0482d815e8f931a04173800d16d231a400a85db0a5214ac29785a50f92219468d84b8908b005400083650ba214a42e4852b0c9601542d291bd108a32c415f887b1a5a0054294852b180921ee00a852b0a5217442e4864b0b4a37446ff8d7f1bea07ac6944845810e00542ed868105ce5afc42c41479662251400a85d10d0217240a3823f05ce211492387c9802a42f403b87c8908b1a041738d1b139d1f2610c801505fd051e0518146878b341c2744147802a174429485c90a56192c2d2888080ab00542e885290b9214ac32585a5237d00560a38055003a4fc400a86810a521f24899801f10f501564658147108a05343e480dd078a01ec2e486730bb619ac02a91130dc1232e7038845028e19cc33588cb121222bc3704909908a051c28988cb029a19cc2e885c90cd61b843258ccb0361232e0a383470dba17442e48645002a00041b28529237a298c17c8cb112f9211633586730dc61f260a38347119517662ec820703f636622eccdc503f2369a0a3c909028e1a042ec8261047e176c98e8e668bb324240a38e67299e41aa203c00106ca14a4295897d1c89051e0a387c91c0e2424297868112aa0b9c11f852b290e17243358147042e1b740a7801500020d9433985d9108a51e420380551042328a422c66b0b92447442284ea994714ac5dc889492ab051c36e85c91212533c335911d002a00041b286810a520d0482d8dd312fa2832484c35311970be465888ca910346f400085291482298c1b78a20908b051c29cc5051c1d051e703912b028e1392209c4870245051e0a38d9c836b000401b8d930e621fc43b58d911b4606d46ff4147828e0bf420d80150ce614a4295866b0dbe49142b6821b121210cc4cc889522e6222c44288810d6e0e2c1e68412828f19ac33986e30a72051a25ccd95108a36a2217cd89108a366a0a3c4f909724a142e885290b9214ac4aa91b3085e08fc3258147121110be27c868105ce10ba4aac6c509f2360400089551c01104694c841098d300041d583ad1bdd2da6a6d94de8973000470083ad002a1b140008e011bee34ac25c8cf2885f00543628001006e0d942948e011a5a36046ca8d2b075a04d44ea8887147a10bc0e59238880331d46248c83037a31a20a3cde707420054362800106ca38046968deb1a562da46a24015802a10040a6814726b2051c00a8401246612660a6919e8803005424c8ca30932100400a814721be53bc66e4ca3a9de24623e4c2f92725100624c86730cd6100437082f919dd10067078ca3028e)) (q (ReplayFast.packedGroup 6 0x2c4a2dec001196d16e600092ca8b370004342456f800219022a6c0011bbd14be00086c28a570004af94529800234fa26dc0011d8112e60008946850700041414277800209da138c00104e1127600089b6847b000411e4483800217c21f6c00107d9109e00096b8883300042b7441580021bea1ffc0010cf507d600081f487d300048ca438b800256ea13dc00104f50b7600082dc870f0004466426b800209aa19ec001279d0b6e00082da85ab000416a430f80025412168c00128010a560009404851300041f4410d80020432132c00122e10956000917884970004463423b800217820d0c05309d2141c1fb90191ce605dc859419f85ea0bdc4cc405380a6067c4f8416d8fb605b20cfc05313fa067c02984e90a4213b40d089ed259a1ddc4f587e50bce08ecb5e89f8834314842768339244608d412581a113d61f942f3879a849712e44e186b9051108ee4e1861904aa02b41c2823b0d7e092a11dc23b13dd092e31092230ad60cb40ee82650442279a11dc38b13ed06865148a3f0c2228a451b92e5015a1b1a0cfc05313fa067c02984e9034227b4226823b153a598c509423b889a22944548a15146a057cb1f83d124b61ff43ff87790f9a217c11d86292d7a575c15389cd0c0a186c12582210ebe5acc056832f1ef200e453793b501920e1c26d82651d3607dc14a423b85b229d20d0c19f00a613a429081a1089a27fc11d85f50b365af4a3584f7264e3a1c168965b0cba1acc4ee8b55064a1f42168ca03138a28b472c89d28477113411d932705a228444ef8a730666056460d42d18bce4724b318a028477113465f9663140d06865238a05034229042cd96bd147a271c2f583310ce64cec27b41a182b238a20cfc05313fa13a402989ed089a067c11d96bd0342496c3ff886d138627fc36c93668477113405485e70fca06865188a9d1469067e2748521033e166c27b93271299067e02989ed0152179c3f289ea82cf1f9451a4053833e059c0298bab0a422e140d0815f09da2e4c5a788a1175106865c2915f2dd62d3c5d3833d1529067e0b38bab02ce014c2748339244608d429084ed170a067c1448b7503421ee42b68b9317522a545d2844b0716126c30c87e683431a4c0548b9317524b8c5d2419f8672488c992947b11a2175c05485e717262e9457a844b0652040c9688bc510b60544b0e964082cf014c2748521033e068411d815502ce200490c87fb0fba1ff490984ed173e2e04168833b2d7a488c5e98bc92d922f3a168cb9f17a62a845ad86130ebe581c5c7423b8002055427686f50672488c11a828917022a84056830f0c3a1ee46a8967704760b442978ea0861f02a45cf8bd3171e41fc5e441a18a4205540b38801243213b4992915f03422a845ad925126a906868af815502ce1ff43e6833924462e0455096b3173e0e2c5e4419f80a606840cf96eb02aa0c3c46a87ff10be0ffc054430f81522dfc5a485e70d120c3a19ec5e70d4d067e2908339046a0a240cf42d195364c7c2a688c085130ce419e828926321a020cfc4ed067205540cf852f1f4e3f44740811f0279067e0cf931e8343014c290932522be13b40d0815f0a72245a0d0d15f02aa0ce4295819f0d9a3f44a5a813c833f40e493c8d9680a7067c0298baa833f120c0aa819f00a613a40b387ff10da4d7c5e9969515ca02a4b5e8ac4833f21ec36280530906119427c933b082a31d44c4898b164e314c081869b083219e4605833306460ac49818a71291e1e540cf81a10cb61f743c38c5908be0b441b481ff2c6910666298b2718ea040c995822b15aa0c140569567122d1056029848302aa059c9b28b5b02aa059c3ff886d24122e048da832d0d762f220b3c8d526963122029c5b9090621ec274865511025af4029815f142e0cfc294816680a75af432a849d0f92242454a8617066a109c2de8a8910d616cc2f587790f9a571449280ad262a106414583850c9a0d4c20a856d05d6014c6374925989e50f46264909a412219c394846f262e2e8c97c8af491031274054941b10aa4434b4a8ba88cab242432a96bd0f932ea40aa87c90ffe21b439591d72da22f1a3e4c8d52696311a2dcc48310f613a423287c902be1b141ed84f90b7218a4b5e833f142e22040aa8153169d22067ce8fc91f8e067c0d08f368b7322045c286930152179c2dc488182aa38a405447c9a676249444087c910aa44349af932b1529249699d81551c52220605488731299120e2418bd68dff17d4a35430f864e0c3a241cbad10f614842748925110205545c8934b0ffe217ca0d846f262e570437f80a92d7a2c0424192f91825120e00080050dee120c15a916f2ba635c46ba8d9717060c548d2931d02ea2dec66c492590f64cec5d68155124a21cc4a2934b0ffe217c2379317166924960aa89250d264d2c3ff885f28364c5c5a04925990e179c492494d854e3e2c17d8352928b24942f58c7e924b05546258b2111aa463c9684919908e16ea484c6550e5a2f32465c6ad2cad228624d96ee91031a243498c8a90f713dc290486582aa4d2ca4e8c6a908b4b4458047d7a3722e4a3e4d41b282a1a4c58c472d8bce18240aa872c8f375bac054470986821b9a36cc6ad13f50aa600086f505510a2619c92230c4a08c4144919c86930d248f445db8002176a352c2f92dfd0c860b583208d0342e43cd92c88cff) (ReplayFast.packedGroup 6 0x48fa32ece0d20e5196e1a38d968cab182c413464f8c9e331c570857f15c5193e56e8ad915b5191678c8e7f030a3c22320c68928a91726b1f8cc08b8b1414006455382a200342a985051c362cfc995827c8aaf0834af04553801a14142a945558c9a548c1a9455382be2cfc1eb427d84fa0f5a235cee91d9505460a8846b0bce003425e80ed098e13145d689ff10ca1ffc42f85571089054600684bd167e11ac2828151170a1cb44f641518d26506c1eb885502a2443471487d688d712a4054441193fe0cc64f3833113850d464bc8aa282db003426384c503e211ac00684bd0a0a2cfc0af816d11b64b142eb93b51d4d05b6254800d098e131425e85110a0a1be42ab939306a2154c2088a731c3a05b43354351865a02a41a886dd0991104625e855313fe10440544553897a2cfc0af86cd09bb4ed446d44a9801a131c26285111296193c36e835288d71be427442558bee095222cd68d0716207c8ab43dd8c161834547436182b21a4c158832524c200ec42a85c3269d0d2624186e28617182460b42c1a256295a04fd5d91611003604f800d058256c4034c06913e201a45a78b8502a657641a48af480d3137c03489e900d20c2c4f3964d0ff6200490c95d92256113437789fb0d1a273c158935b26aa27dc90089c28617290450285e92252199c351890d147a28a433f89c280d35764034830a8693040c5ca430b82be137c0aa8b4706162bb419182b118ee24342268155151a0cbc3dd430b86162c32034c4df2bb201a41a4836106764ca21b0c1552bf2200490c87fb0fba113489591290d4602a41b095eb15f22a64110865086c32bf42358bbe8693055489591290cce1a8c48680a9069257ac5f4838915550d265f68361193a2ac2034c1552252199c351890d00d2022c5c48b710cfe2a42045c5e90bda31ea034c3cf17f22a9c5f2860d015a154c46a400d813e003426f95d90be644ac89482a70d460d4c9d78069054624dc01294c91032022a185c3231f890b0604f84df01cd06d6158810314e1039eae2860104564e3ca16893700e20844561400d813e137c006850701ce057c0da82c11402190450d42c186160b020dac15f080a245ca6495d91c25039e0068507083644ac26f95d90fbe454c1c181b5061a039c4e88a2081cf1f7c89580e714ae295451c8a510c120d22073c0e7023229021a4c36f10190c367818916836b29ac9c7400d89be00340da82c10616280450c968714350c2e895830b14ae29545048a39066649a48a98a5086170c2c186936f14210c2e1e7860906161ab4b4a91c310ce28148e3920c861718248958a1314860ccc36c8f88858344ac5138a7914b629d45238a1502b257ac8a98a68836b44ac26f95d90fbe454c05489d101ce295c51c89d905822942073c0e7225e27b2073c7df22561ffc436969513f5003626f834902be003418581b507ba30dc0738bdc87bb02a489583dd0c122f844658bda836b0c2c00681b5174e1164073c15301cd11668958c0917ea5a5443588152c2213720dac1b501510f760ab80e686172f4400681b5181a58fc07341b582aa039e8959129052e576435189b11a4a0d4a006c30b001a1ab407381b50c2e0f745578c2b186e59648d043dd8c2e1ab4b4a8867238e19145ee8459161d06d65528ab71572054c9b2934a81cf1ab40da861701ce2abc8d08867238e0c3460384592db10c361e7912f18e21362073d69510ce471c92f969510ce448c43487dd10d620542f486ad09521a34b0884dd02a6039c1868d651fae37f41ee96c489bb454c60144a997ea116473841b58d5a06d45578ac92cca2b420dad69510d6219c40a91c72246497c5638aa92c220ccc9818acf243e2a0a006c00d18762f8c55f8c2f02aa0cbc9a5880124324c0caec8b10801b0c2c0da8ae7190e32a460e8e490b92113411084dd001a454c65e41b58bd212a430681b5181a1bc4b1f82210aaa171462a41b582aa0f3c26c87fd1002486430685e90caa2ff40da8c9d17e1195611093550cc223ca254cad7159a0554af5915315bd0c2e89593a5179a2f541858abd17c230e432d88010ffe4864436910b26a90c2e895830b0bd2182489584a91812054c1108c51083e171605683cd1ab217122dbd5d9164912a62f483cf02aa13643ff886d26ce1964ad78bfb06c232745f6430b95622b4c19983cf061657645434349a256137c1a4915309be1f7caec912b0b6e1ab432a861709521e448d08867238e185c3568b630c8b595c3818c2489531f7caec80a90c2e1bb4b4a85e910d6219c40a87cd104a471c32284a92c22313420f80ad1ed112a662184a918d919162d383cf0cbe20ac26c821f02a2191232ac0a92d2a21ac4338825238e195455b8a8105822aea32ad25f158212a456745b78e562f3454f8b6b0b6e57445bf8389175116de30491a10caa21ac3e185b718a2240463945b78c12468443587cd1f1216dc623465b985a4d3461c4655993e5a2c63e4095a38202522acceab214510d619c8cde87ef5afc1a9435b86b61c2213ec55910e909de950827d04ed0a7607892770fd20a721c0c3810fd9027e0d080530a0e13e427483db086a0fdc80c91031ce604e406081ab0eca1cec04f955700fa02c4778464182b23f8a000c0011ddd184e000887c87cf00041f34611800235422f8c001298d01b6000806c88e7000423945e18002))) (q (q (ReplayFast.packedGroup 6 0x8625e86bb0096013c68f85090041019e49e8969132221044d340218092012c1a1926b1d1d007e1c489390866019c35e86d310f62584010893900ce1b4c2cc84332bae0a9c2eb810f1cf6035400d801e80cf008427793b507ba019c1c489390b3210ccab7835d0a42014c291804b009e49ac1f788912d1a0d6c2ec833f0bb50d761ee8021127210cc37f80d5080e14241ae95ef2d9d0d762cc855d1a2e0d7409f882c880f0f7403383e98d7625821eec06708660f741c484f70a4200841f78939035a035427785a10b461664a7f950706b64c8c5e5801f803e21621eec43300ce14641c484f686b718ec2a64067804224e42d185a1098e1b5c25e843306b654e4033855486b70e2401089390b4616842638d6d097a10cc27b88ed009e2d9a0b4c04b1ae90086ab786c506b60e240b489611272166421980212a564cbcaeb41698866014c290810f10fe10cc0248d7700960ebc1ed862909f213dc935846502d10e2635c861d230a0064b3b435b9272166420484ef092e12f4369851303ea14148888e352ade1ccc49c85990ada10cc37f84a906b6222c44a88851156198c39c416982d23cdc6ec435b9146222c44a889311122214348867a80a7014c291430996aa2fcc5fa81bd17c90b6637383470a450ade311855c848714248f191c11566139210ec4bd09da14720b6c91d1fc500662a9834106760cb41c4816d04860a9c14580a9043a2a545d4860d0a5a2bd410580190ada15d42b38ba4843b087454f8689251e2a3a10ec221043a0c9c1e9885505b1090e153816d0712154c19d832d04862e845da8a970d12088433289f2848702a436182431dee03b2133c2d12315090e19d83450d8605b41c4855306820ce419686fb001a1c6c38c84ed0a460adc14582670dea090a133ca9f17522e745bf822102b2099a121c12523be11f415080df080e26fc1b992d307d232ec19289bb0c060904121953f191e1d8c1dd897f25560e8475c94f6856f0d14361800d0a46106c05483890bce154c19d828b065a00141ee863710620c2457a8aef0fca2bc2133c44f084105b61c485530d860d0419d8339068a1bd419686b90b3e0a9c05485b10e0605b437d86e30dce148c38d869f04320d6c21886030b520adc20693c904ce0a2412745b197422a5c2d8832515ee4c9415282a1098203b22d8c2210b822e1a2cfc3890aa60d0419d8345065a16c42cf85b3854e02a22cfc4f90d7203b42cf45b189f21ae41c485530d860d0419d8345065a0a9c0548edd0b3f0a2c99286e30dce1a1c2b687b70b3e2a5c5bb924b15ed167e3e783252362183453e4421a62a0f443fc8776882f18743404389854e154c19d828b065a0e248958420871302a42a9833b05160cb420b838908432a845c08221262a1ddc8e39123175605641e884208713454c75e859f07122dfc5bc8b5f2c922dc21c4c38916ca2a3429287d287130e246678a90871317a41c4867f1711167e3788a9517522e8c5b18b8516ea088429285e5221d105e2d680a90aa60d0419d828b065a167c2da85b10b66179430c8aa11702201c05693150ef6105a30cd153177e2de45c487f71745167e145859f01521b1c8a98b791532186405684231bc11b1e0548aa11702201c110860d262a46ac31b459f81520a2c2cf8aa117a60884306857f0c6a20bc3ba93151701167e054859f153e183414586c70c6e108c5bf46c7953e20c48e39123222a2ea22cfc0a90b3e2a3cb058831238e2a54ace80688b3f15fc345828b0c1a18d44198831105e1ec489187750a7607241458221262a2dd4110815926aa4aec157826115dd154e361833b06720d14145832d1516154c5a8859f16b644ac8a98b5916a61b1c5ab860d0bca15fc31a882f0eea1f1c5a480ad0846464c98a46c7a2561c1c33386c72221167e1538b570bce2d3c5a587e51691154e54582a716ae18343848b5b0aa62d64381816d16922d2c29180ad0836167c5a7455396ae1c245ad8a8b0c1a0a2c5a7871d0d12154c8d884ed0aea332238ed6b113cd1c2689591531d7a2d645a98b4f16962d1caf5815513cd1a0638396890cce1a02381c4bd01d9188697d86211b6d1bee006851c856f0a9431092fb0dea45b464784ed0aa645ec914854d084e1dba105c20b056d178612185e08d8f01b403446c3867223941a083450d861b1c895891b064e21fa363caad1226240c024804b00ca48fc48591ef0aea34ea361c04b068a01241b946bf9d7a039a0d0c5090a0a068235dc04b24f51ade7288e41030e39aa353c6bd09e5049616881248d3703b4992445986761162349c00d0a351a162268b1e8d031c740064673865e0cd450a4657a72e49922cac3331d7d06968978a5680d3069432b92fb0b2a21440349440834b16544fc868501da19cc32b86bf121a214489581e5034a27bc3408a568d0b21444f389f10cae1afc48692fb09da44ac0d281e48caf195c4fb46818942057c95e89f08cf7149c35b8f2710a5195e2ca89f90ce627ac8948667121a270c8a9852713ea17943e089f080d3142403445958cae18744fb91290d4651942f986f328820a9caea8595000201aa339c85113cd195e42889e7225627ec29394650d5e27b44f889eb139e0ac432b41a593860884aec91530ce6200490c832f02b24aec43b887913a606944ed467382b223549a58a28856f4f2415b466b85f2) (ReplayFast.packedGroup 6 0x27b42ca8a56878b12f4a1d8a7913da5af41e28a572cbe28c21f7c3ef097a27ea1f7c9f913ee27b42a989e70d1a125c29386af0aea155436588490aba0ccc1f7455d93fa01a4a178a5b0ce227922aac5750d5e27b42a9868d092e1b2c42788250aaa15742f4961513fa01a451a455d944a01a451345558d5e15d44f6868d092e1b2c51d88468aa725ac4fb454d87620ed48734503866e4c6414b8399276a0e2207bc6890a05005600a80f687bb00541ee42e1802a0b822a5c0150b89151600a86fa80a7005402942d9802a0b622a1c015120d14b600a8692834300540d04417802a105a0cfc015033d003600a800c82a300540a84529802a30a2260c0150981148600a8b068a0f00544c644b9802a12e2282c01512c1014600a805089fb005468044dd802a24d226dc0152a71135600a88ae89a300542a544cb802a26b2254c015135102ae00a80aa890300542a2447f802a269223ac0151341112600a899888730054a7f4251802a0942203c0151309074e00a81d2861b00548e741f1802a25920b4c01503e101ee00a88ba80c300544a5402f802a00ba02fc01500f5012e00a85d280930cf44cf401d89ea123200dc30d1cb90056935806100be00540d88168802b101c00a8509003a006c024804b02ba227200ac01b003a057400a44318a1e145488344259a2613f2210d103124243c2206d1450e1d02de09680b6802f15d400b4409ad2a1ab432b41bb837620aa00ac049009600547ca818f1fc5101e9358169809205a20adc59b071d03de07b8eb302b50fbe35694450f5d0fa605a88be87bb14242e242e1866e0b8496d43938ffa21ac58b84d486a304dc06388d885a3080c10386348573285c1a84279a00a39547e8426791b62cf432241779f4a3f040ba81771e12390459e84dc821f4bfc9c486c105a1042e133847f167d03d615a8e4a80cb04fc027cb3d023a0ae4171404d99ee041a00ac87f1da600547578175021e3a0a00ac0151d9201341a38343005a09fc70688b0802b013c0878e8300963a4c00a804d1a7a04b475d81f919d1013e02780651d050056030801d002a0afc2b1801500cb0b24769404f857e5a9a00ac04b1d26013c7718ef108d23b9c232804d1d76018403280f502161e3400a86c509a21414776410b809e3b8c77283a5009a012c4388e931de211a47738ebb03f204b423e810b23fe3abc28688f9084a23b207ac04b1d26013c7718ef108d23b9c232806100ca142c26540b783f22cea050d3b5080900b60168ff3016e3ddc07a80a11b5a3ec40c89073068641a409680cf008636ec8f1889f235a4ed420c906f1e624204731907d1a120b240198b1b076242247a88cff19ae09e40df91648143421c84280a1005a3fcc05b80f502be1394271885122564a7427984d711210286842802d1fe602dc7bb95611d86065483980f52a8a28ac98695b708ca11d4242848120de458484080a120d207a40978f3119fe0b246748d3c8607156c9f040b781ea02dc83e80dd11ed02de1bf8fb1167a3cc409f819d01ea41bc181881120d204cc3ac87450f6604749c4802908ca421c243847920f2420402383a7261a06c48f180b7019e0f747a883932a6a33fa181d06f06fe3ec409f811d01e60c6c8398303167a3cc40b789e687bb336c8439559090e27021c4c247083a173460a437f81e24bfa07ac0f5005a3fca0f5c07903e60e5c1aa8d0e81eb421c28490848163001416d40a189b65c1a016c19d0162367c6d0802d276a22b46d8402da10a06740588da107d202c47bb819d1b3e36848438ecd07de563483e80f5011a0f740218389005a42241bf8da509f23254271402d81623ddc0ce8d9f1b42421c4568f3101c641bc050958d20fa101c20490812e1207ac15f82cd204e4f44016958a8813053c28286dd0a85101e050819d016236846cf8f77210e563483e808d07ba0e2407193cd0e8e1d940d584f909f642040a786dd1b72594c83c951520ed0dfe10081fb204e348482240a1816206746d083ef06fe41a40ce80b11b3e36841f78f77210e563483e80f5011a0f740248043071213ec9da90811cc653bc7988d5d20de24cc3a5873f27ae47fc8138cff040e06fc844958b014241da1f7c03107d34ed4731437f81623ddc843819d1b42367c04683dd071241a4ac6907d01ea010c67a90271d9a36946908cfe81eb0ec41d283ab210241e483b80e988ea48a2058d087016206743f4835281a7141c1df8418816303c47d881851d8606740748b291e6203d407980e1004600ac1f49081009636ec058807300de034c83e84fb0762048c232848929e64214b84800d06fe24a42d643e98bf2421a1eec0b701610e2609581311eee2cf4798435d82ba057c07b905a86b75bdc38342d9835e06b403d4113a25e1fec3ee8bdf059a238a010c4bd0d7a008440e866d22ce1b9c089864d087210ec2e94113822612f401086e7042e1af440e866d22ce0bf4006899905b1044e25e80210dce0d1c25e80210c9a143c1f44021a2560082033c5ef0d2a4982010c06710e600844b0933b1299019e25e80212876007c277896100a610ec321863f0c72044c19f852b0a525b0c3cb89528043007c47484bd003e50ec439856d00ce012c35e804f092211242c98021065a0d6c2d387fd0ffe205443691d712be20a44cd435b9302260c43189588043008402580491dc1)) (q (ReplayFast.packedGroup 6 0xf44147828d094a57fa080c0131722026c07380ff0202334c53c8c8106520554b48410195462f5c306857f0a621a5c8d89693051607248b140ff808206dc04d80411722004c29881030fbe307461085c902be15fc07f84df1e0e3f7cb06811481ff308422688df181d039e073805500822d72073c09b00822e440738c1d184617942e489af00760f445f840e78026180c2988337052e3ccc1a5409b80822c2c5a089e517224d343ff885f0faa01545a240838dde0f4432a406789be3f82020c9ff0602057c5c8804100ce2d0466885eb06c1019e5c8830102be010474c80130c06056429285e500ce2d1463c82b101061d6c3c2817f06d202640e4895315d21f046304083a3ce451cb0980fe80cf17940ac85310d2e498401d88550b86451c5278860808305641808b9100263af48958c5d0082068c7e08323006e2d0a009c01302ce2d82009c06706de113400980e70106285462c85c92c2e1f62041c06706de0f3c22680e70d3208ac08087fd0ff61ffc40a87dd10be4d240418461059a115c04d8a7a820344bc033409b8c0221ba033c0130402039c5f180670a66289c65387ff10be4b44131406780262f8c0738067144e1134974826280cf17ac13140138402039c009853701361f640338c2f144e020e2268c5880cf026c42a87d90f7e0804009853701ce072c29a803503920ac434c8531079e019c080844d07ca3164471813508ba0f8406282cd076a22a4398873b29a2027404195988203291c646815707ca026420686010ca2087c127409b9722039cb88914723ce30bc51386510b8603fa009c2e10b86004c8f3809b185e289c07fc44d2c85026e5ef8b9080270b8411182250b6a039c15882010d32203c3ad8785081214f44dc934906d60d9c523896702ae0c8c16982cf020203fc103801301361cba170c0e705c211345b08a4702ae1944206c7990ffe495a170c2e101ce203c2049349081a291a033c32500cd1036afa92250ca110263c282b1185e289c191836885c3039c8a38651144e039c8a3865117be291a131c055188108065b7884102cd06de3ef8a1482cf039c523815502ce323402a8bfd02be0c8c7df84e307ba3f020b3c699148e0ca432340e781ce2c4209ac44d06de238c09a845c81cf17b4590836f079e23744708525225e21047e98bdf0ffa1fec3ff856d04020ed43e187dd10be0f841f288e30836031409a87310ed606dc479862b0c0a2d0448a846f1689015602a81670bca1f7c073912b2ba247d44358815104a098c345857f0a765914633426381ce44ac5c6416780aa039c3ef8b8504c644ac2d691530c1231f4b86886b10ce1f348e381671889098e3ef80e7170a0154304912b1d7a454c5b08c7d0d5a1c3c43391c724be28f2073d12b01ce1afc61f40e780aa1f7caec915301ce098c27c8713245e2e8a131c4f90e261a3435686090dda1134b868cd5084a1a14204922f10d621a44338661055e18c43bc91c70d1e4bdc9a582631509039eaec91530fbe015430486ed22562504073870f10ce471c1708cd526960abc89342e1a256576457e84f90456295c182891d0e21039e895805517521f7c359912b22a613e42068bc701ce17fc170440d8fbe44ac39586a10ffe496c5bf40e78b5a2dac7018bbe80ab015407380a91d7a44ac383946522a619bc97b891d2b8a10346598a6b0a7110368598f5b02ea406498681db119101563ef912b01ce0f6c75e81e50a2e015475e87070cde4bdc4e1885109ea574c8fe8a2880ab1f7c89580e707b63af40f285170e0e19bc97b89c30c2e1a1c8a994650dda01544ec8a5714a2223c44686ad282e1294292870f081a21a4409868f24ca2bec2dd844b0ada294c2b28a4880ab1f7c383866f25ee270c30b868728ca44ac0f28055088744ac4fd4055889a1bb43569417094a5c342218055107e109443486610fb2211c347846310f216ea28bcbcd1482295444d88970d5a1294221868d089a145c3424553a72632cc006409f857e027a2a4c6c12222519448e4517907e24642124119a2563af44ab91531d7a44ac2d6891d2882180c28b822b2b8a450418293ad065a0ff408c8b8d26d62e2228bc15f23ca32cc280d0b31eb605bc7f144bfa70a1ac225eca091406496c50241d38146074a249c103089a05543f18f09065a2cf465988f48443057c7804119923a3d6c859811902ea135c80c417b84420c8c158817a882f2cbc57e43efa69613641e78b6087c720943e185e907c618dc04c828b26a50f161998bfe855b3a741e395d6855714143268523055a0aac03d41678c120f4428084230ba22352098c61d06b656fc2f98417003245fa049c2f9056a44cc0cc95fb2b4a53bc9e1932d0cd62faa031c063057a4bda031c61f066e47a414f809302b901864f6806100c604c41e283ef14ea29ec2f3816714b50fbe2768492878b04c4a1d89fe826327c4098806313f904c64f6933d00c627b425e8a7714ae1b645be40638d7e01860309439097a27fc4f589ed0db2110c4f8406193da12fc25d84bd092e13e41f7943b00c20f14346855304a65af430f854903e6018c4f889e9079e155428885170a16420c76a9011026236ca2aac61f0c9a47cc47d856d0bc619044fe4549889215222a9c3c507de50ec4f689f1089a27fc03183312cb627aa1e2c3ef097a29b425e943b14f21acc1e28a231426) (q (ReplayFast.packedGroup 6 0x4ee015813b070a224412b42638a1242c20e5c3db09c506a60d490b30056072c131854b0a4656341b94263839629ac0028257a162093e9c184e483973f147ff802b03063e020d4cfff00563e04a77815b83063f1209dd0b31baa11dc0fa40df8272032497085bf085500ae01590b2808f144c858402b8bf2011c01580df1cd202e406280c31da642a483782750a1e0d140d484f4805700ac73480df808e056c858402b81be423c856813b04ae072c7e28047027e098c852848704e25564a42802b01c23d049de90a904d608041ef90a1049e034ca6c426ba4525952131c2571f8a00c406f908f215a072c131890f0e7a5342131c2571f8a02040e580df211e011c09f8203040e2cf4069906f216a034420390a884af0dfc02341cb808e2cf47a08fc5125a3aa40adc0d511e1039624180050cde199ca78820d0fd2104c0ad80292a5d037e06f8ed3008e0d0c84f819306fe3f1206fc047019e23c485840d1a14259543a14047808e513c02390391ffe037c27c85f90f9e42c46ea8fc5030a3b4c068835281bf17e416782dc81a7423c0ff81ca808f3ffc16982cf08ca11e42438489215a429409c8047074e2cf47a0803305c2423c0728e6901a60d4483790b101be095c3f7873484af0c14b2a41cb84ae40d206fcf41215a0e9c6ea83db01be59541f883fb07d642a41728ed304d6477a06fc139070212c2069d0ad074e011c7ff81391baa13e43e790b101a6034406f8ed307b60fc4aab90a12caa1cf43d681ca81a73ffc85690b10f9e423c7a081391baa00b413182030d9e034cac6874b2caa4efc7e240dfa11e3d0401990ad0daa037c85a966d040e1cdc9bb88032caa0e0c22385310c52162a072c2e1167a11e424390a51ffe122416780e50f9e4ed48588ed32b0606147e240e59e8242b41d3846521620394b2a83fd060b3d2c00685ac81cb53cc07080e5270a3f12170c4791ffe0b843e790971f8a06143f48ed30046550a170c2cf08f20b76858800d13e50b4e06080bb1cd24ed476942cf967a245c6b18e4684e30ec410f93bd2151098e7698fff211e06141b990b31f8a03c4a7c90ad1ffe00b403f80310406031c68a90a5121e510a130d15309d508160978469214242d41d4803100860814837826306ea12bc3d487a50f66370c2a785510afa4144130805c84c7010c85a90a108d204bc102906f092e0ea401882630f661fac25a966d0b061cbc06083471ffd098e102906f075200c46e1854f0aa215c42b9905126ee0986a7680b91da508161d4803101860814398872f26ee1eac3d983750ae2370a12bd08f1baa07e4101820720a241bc85a827100564f42127c04724524292111c2812b71087e1d383ad214a0d6485042018a3e4efa0f2c2f52dd20982095c137025634da0e5c35707460dc20dbd3d506f5069610b83bf01be00f20c0c219061905fe28991ac81a315bc21e92a107ea03420b3c4e5218100e62d6817f0d82059c8959467090218744f98a0b170e06046008be7176200e20c0c18119323a4464b4181a69620045db9219137905fe89589f302fe05545d0417f82ce27cc0bf8c99170e13942268c5711aa00e43fd841b187a1f74b8988c328f62cac7b095ee82ff2ecc5c3862f1741059e54b915f0b59054637a8458826b04041ed84e9026a0f6c314818102a204040b38a770d72291437a89eb026a1c0c30585e907b618a487c96e5061e59841b283832ae21a7c3e286df107251220b3c15113d6182c09a85e902fe059c8f6885d10aa1f0c41291e7116a18cc1b2856d034a1bd435c87030dce0b74b30416782a2290c4f5813521f2457c4e192a1252d054608089eb026a1b140a8868d02ce079438987f71fce29620b3c13513d604040a885e902ce13b40769101093629343f28a4882cf04d44f5810102a24bec4fe91ed0c0e2154b888a5282a329143448607255a28fc236885c820301a489589eb026a040453c86ed079a182c3008a570726317c0b3864914c9040609a83db0c520404a20815107ba43ea080c9eb079a182c09a810118be1ff44358ae50fbe296c2e484d882031be408089eb036e28f458e8a68836f4abcb058a47186620ba0c0c43d21f105fe1ed8629087a04d487c4167879a182c3e6882507c6095c4e14151887a2ccc0204135883e27aa080cf6514bd03fe71b8e230312394a073ca690026296a04dc6e10dc6085426382d902d20d4a029c32f07a205643e0865f0ca61964330960480831454006403b8532089cb414013802600ec02089ff02aa026c0298099923a4cda029c0131d7a004c01d843300a627fc0208e9902aa057c04c8f0707ba3c2204dc15f003e44ac27284f51fb90106020805514f617ac5c885310d2e29ec2269459146902665c8810318f2330c58a40418076004c29887df0132232415395c503b60854b4f84e5123a0102029d3931966014a04cc7df0076004c298801f09ea1394020c22b11920c14ae28b391b0d00ee01d912b17ae2e4401d912b0026026c02085310d2e17ac073822b060a57149d6809901fe1394afb89fe81ff17ac07f832913fd03fe930885f0eba27fc08181811e7a06740a840e7942a1724b3992d0807703fc04d8b910076334453a85eb2d3a4b4201dcb9101fe039c04d8041089a004c1ed85e5020224bc4988c23156a308450a85c9135e18342bf810306da00ec4918bf70e02) (ReplayFast.packedGroup 6 0x25405c823707ba44fc1bf8d60817302541ee80c5052e0d1401380d3017a02e423388d323be4e240af8e8e81a702541ee8345218902e608382b8812b0a5c06d8347068a025499982a100f605ac82d80d2812b441c1a28513012a04a405c80f32296048a079c0b902520254289834501e64fbc220812281e702e409480950a2614540d680c5022a0a5c1a3834501e61aa409186f511a6488c08791df005629cc09080bd16062d9c1cf81651bad048609084172191048e0d680c5022a0a5c1a38345057204840918afc81e7144c0d68115020e0ae4090909315f902e61208211025206b40628115052e0d1405c88d302664bfc0148023126e08fc07989c313fe0fa44f5413384220a5c09480950a2603140d680db091a1d341db952923be4b4c09940b9852e4e1c09480b925a64e24099c3451bad02e610882d907420a5c09481ad018a04541a38345126e0a9c11f81330cce1c8407980b8826703141089389012a06b406d9529076e009c0948513026504d6043835c82530d1489f8345012a08d409482bd0cde06b4062831700aa13a40ae808702d24a449d64129868a416a04ac513035a036c1a28219128602543418675240e04a422a831a812b086416c80db035a250c0c080c5052e0d1404a8591025208d489f905b03d2076c33b82bd0ad600fc4628087005d04a614b8095068a488c069409581b608640d689430a260a5c1a28129012a4e241bf91810636034a04ac0270252144c06d8219035a250c14b8345054e16948a980950267123406284210265025637b8235227e416c11582bd0c4e12e404a8bd882530a5c00180db043206b44a181810a2614540628115068a234c8cb96f522961c8439191df2712169433386051b5e4b3c11f8dc1265e04a4539815b026a27a20adcb67160504ce4f78df315e504a62ac80a9173e2e645ce8b73081e2d32091d091217e1b24864412199f60b2a084cfd102de3d12083d6f507ba56d2079c02708ce03a673681791e8902e64e18673005642447368f451db611f46f68a731c3a00c4164813301721ebc30689e329ee21ac2f3882505a1034e15c90c6818b0d1c03281ad018a4f0c467815e818b0a5c1a280c481a3363c6eb40c5a3be375a05ecc9313cd02c60aa81531811023e08e812308a603cc20a404da76a04847178cb500464fc2023c67505b5009e013802b05a63ffa015c0271baa00ac76980bf017202f48548e6920de42cc28790b10bc218f43de402ba76a009c73480c521523754859850f23c61062013c0b1008e023cb2a81f7009a42cc85887cf004e3b4c0158f81031e090c7e2408f83ee13e485992f300563e040588f41031600ac7c080b11e8204a40718047215a07dc27c804d21520ec4859810702120afc48e86c5096a03a43f5404da166009c015837303ee13e4069804d214a0ee402390ad00563e040588f4101c604a40218dd501ba24fc21f85f507b6023c232849f24520e5cac9917b21420d5430d81eb1a1e0dc411d805f0f4a052c3a7908f0212080c92e823920dd023e02690a5077207dc27c80dd087e0f6c06980271da600ac7c080b11e82038c094808f020e063c3a58fc50e7e555c131408f83ee13e402690a5127e03740698047215a00ac7c080b11e82038c094804303fa0344b50908f0406081c83786432169013601381f709f2011c856802b1f0202c47a080e30252010c1d384692166034c06881a901ba023c850804d02b60f6c9f48e8d0f560afc3f6891d0d8a12d20adc0dd23c610fa026c047215a00ac7c08469074e02c47a080e3025255249f9804d07b6160cb4c90b481a7106c02390ad01623d04b2a845b21620fc41308a4a81a300cc9bb86c5059d023e1df80d2804f07dc27c8047215a375401383a107621064854402783ee011c04790a502b642a43e795611f8a033c02390ad00563e0423480b11e8232d49c393b5004e01f47348ea901a208040e780d383e6034c0a5805e839f00cc0e795408403094c0158f8101623d0407181290066010c1e190b504de41bc1a380d31675056e02390ad00563e0427c80b11baa4ed420c8e69077e0f1cb2a8204811f07dc023802b1f02023c7ff87cf2b1a056a047c1f709f2375406793b52ac232d48c88e69270e3f14047820107721062100cdd5215242c410082b704760feca904201808e00ac7c080b11e8204a4850965507be08020fbc1f70056087c1618372843f42c4859850904d507f602390ad00563e040588f4101c604a402d83b1075a0ed410f90a9214242d400d8529211e046c3ab87530f1e1d1c0fe925d1ab6129c17741fdaa02355c1f886ea83ef42c40fb89b313e507de02382dc83171d14074c7511a79011e13880471ffe0b4c27c802b1f0202c47a081290066010c1b9818303160b0c7e2909f03c600b40fb8da5008e3ffc0158f8103063f1412b90a921660e941d590a501d242820fbc1f703fa41446909034808f011c13842c381624ed416142cf806653648ff891d0e9654ea138c02b1f0209c47ff81831f8a0dcc85884e50e164ac4964427189ae44ac7c1426b849e1394002869d1239098e73495832161095eac681a980560dca058c0b11f8a095c0d480cf1da600ac0c78f8084af42c40d48823216502c685881a901d65c1c05890b32a8a267a09dc515252502c685981a904c604ec8528485035205146ea80b10229))))) (q (q (q (ReplayFast.packedGroup 6 0x2140b980a31f32000c09d8343227e07b2044c0a322a602220f6c027292207b2100d5bd11d507b653981d59cbe05bc4d8413b81aa04ec23a80a7004604444964173810a3e6400181730c9a5a7c2248213275d05ce0428f990a0a0e3a044c0851f32035475e80891bc6029a042c0a305fe02140b9834300065244013841d227e56f42338e04814707540388213261a028c044c0030de605cc75e8089014d0756013820d261a084c0388343050e000cb479509276a3af4115822703a9028e17d820d0686000c79d913f014652d401381d584be272a0b9d12b1e7504ce20e96a30a52575a051c3430006084c1068222813701c42ab408580060d0c113824d0b960e2203dc003068608d40f481ed046247a4ab08f7480ef32e481582cd2119012e7978f2904b639f200ac0e9045601ec00a807701aa5424b478085046a0b1405c8d411f0a012a042c0e9045601ec00a807701aa54241a186e7042a0c4c5bd9133066e4f249da91c12b8a4f4429f81db0b3a10e416c8127049e080203bc31d063e0d0c0b5401581d201dc1158015063e0af497f805523d252d4274889c80ef01ec1158015063e19dc15e92ff0a4257ec37b866f0b7a1a0c18e834327ee47a40748603014612e4ae3802f213a01dc0ed837707aa0c0c2b0407780ea0854a5a889d0276549c0b9401581d203541159509010a026c03c8075042a08240ea919f2e0e03a49da968f010e0dfc03d80d50456470400a8319067203a4043815d01f24704b4f86030456542437b80b9004e00b419b820b2a8e0814786823d0c4e44ec1cb813300ed082e28c854102e705cc105409b81d203541159509010a5a3c30193b506fe01ec05c833727922dec467809b005224dc0ed8f8d0b5a0b641d083790417009c0168f0d040a01de84d906100ee0a4a102cedf1d923b9c741845b05922bc2100c02d1e1a417c86e91011f1e3bb204dd38501d102160a5834304260b1417f407b81d20354115807b010a0d0c89f82c51b7e5422042c0e901aa08ac04d88592a12021418f95a702fe227204dc14d01d2035411586f7013647a4afd831f296a4f240bf866f0cee16e449689cf1386009c0168f1f0592426a04dc0e92d1e05348cf809b2d3e07dc100409b842a094203dc14d01d20354115809b063e5a3ca84919f03ee007c03d821504031324054409b81d20354115809b0dba012c1a183c1227e22cca84409b857a19dc33780e901aa08ac1008205098a4f0404d93b52a123bea102c49901d1080e1cd89c2840344ac28984e483fb01c46b940e984563a9c07484e9220d07de06e920a83e70064aba41eb82ee297413341cf919e070616489ce836b143488341b187ba51020d4d10700aa154c0af8500833b141401082fd05f6067422495230195067617e84490555062e895801f09d1032e00685228187032c0618e6e83031b04a33417980c214720add3ed0b1e2b2a099cb8b21b20e8c876412d85f20a9c1a980b907b214140158253067e233c15a8145063e4a4c5e540d99c6200b2015c0d907b600ac099850523120d0c15385f71e1e4ebc154824d01ba07048d6884c81b300ac09688d1225603645ad915f1516141435c861d054e13bc5a386110bea2d2432580ad01ba46b444f932316962bac08183291cf104ce30e82a72df604ca09fc1c9275d04b606c88d113cd036606c9189065a1204895812d16da2d9434885eb0af627a2099c02b23120d0c153864d06fa1b9a096c02b0a0a46241a1819d0d720cb430e8481054e44ac2fa864b01ba46b4991884d0d0e04b44fa89fd1cb2273a096c153025a2e3c57f8323036904b60a983270c5a1e4c2f58b7881b34624196848122be44ac5508a990bd62a3c54a83d1123e270a015c2a706a60bf430e82a71e1e5a8c01580d909a1038e071883c81bf13ec06f41298682196a08cc01f1a3900ae17c802a822b013471c40478cda011a087d43b0a910426360862081e71bd408740e98dee3dfa06dc3dd09c9034e1ee84e681a30e9c2a640c58c3a3a72020c511008102e61a58003069902562e685fc80570a9c76740178dde3352001c3450172488c04a80db068e478c986802b13ee000c11a930901e6270c0f6823713f60a9c05491ef002d00ae05c8095068e0d14015919701e6045448e402b82be02e404a834501b606c409f802b0cce0342015c34501724df40018095068e036c0d8813f113e00ac062891d0e4609d46eb402b868a02e409f834705c619dc0684003817202541a2834701b606c409f889f005601a4001812318ca042205cc0d3025203a408a8345046a034c05c802b012a0d1c14b913f19d65c1c7908109a12204241648f4481d3034c05c8095068e0d140748297057e00ac10582b90213036c8488f8720aa04b40fc82ed0f121d1c499889f1e8903a606981230055034e015809501b60d1444f80d3052e0ae40af810881a703a406d8095113e00ac1a38345119e0a5c82d913f01a61b44863811917ae0ca45804119866a2a84194898681d3015406d8095113e57640158345052e0a9c05482b902320424b4780e8825301544ff8129052e0cc2094d12b13f6454c4fa828b283a0a9c4fc412393ce273c19289fc82433d641649098822b0d141624003868a488c14b800281e74c2c062c6b9018a2132069c16b0cde19dc062c4d50dc102e604a80db11ed02561a280db052e) (ReplayFast.packedGroup 6 0x7c2f9809f22521a8c00986ad00aa279cb44804123e6270cb3c886b10ce20548e380670f0228f492d8a5080d3007c2f983db0451019e1ed8a2d145204fc9a4401fa2521a8c0808a630bda1494520809f000a273c34380130d5a1bb402a8a5513ce0f3c2268601056220ec43796c5044e270a009c01f002627fa00fc067003e51043ef95d90aa6057c48b4067a882007c28495d90351004e00f95d900ce041c058806928820f742a987df02be006488289170b8e004ca2083dd07b6144c88e874d25fe008c4d1841c816301a4a2083dd25f644ac00c8531013e02c400680850262169484940b1a5f614440768e1708d602a200fc01303965102009c01300ce007a04cc15502d9019e8a9810e803f2dbc00980b119421f7c00f84df256a29a40ab815f00cd007e00980b11942007c90f912b0fbe27fc0ab80988163004c3ef8c1317c61a8c8bb921f0fbe28540af85c9013e44ac607891d03463e9426b8bfd0e263f62009c7df002602c43ef8b5c81632d1c298809f225650bc08180691d7a247497d92a316a9004e3ef801300d202c4089813509be5b8a09ac069285e14c404f912b123a4bec2d2815f015215fc0a98fe4822757640348aed0646009a058c0692256519409880b0820701a4a32912b1d7a02c648e835a80272dbc5d6912b002600148bb8956813f44ac04f942f15fa015475e8bb508862474058815f022604d40e28b851956040c960817b152904d657e8135037a3f0404282c91f6d06f609a8cb31e11044e0af80b115fa3f041918bfb0926302204fd12b0226027c02a8a12813f015453f81132256027c8958bfb288202c40af83dd15fa154c0de41c5a25601546044113a256044c0e2944103da077c5da41ed860244ac5c285b72bb20c8c0818553016208820efc4f914fd07161608113a2a6044a0dec1031e11044e013912b038a044c0de8a42838b29940dec3230379044e8958113037b576457e4113a2560c8c0898a228113187c0444181a18a09747764037a2564d5c17f401f80c62f040de8bbd021e2f0c00f8baf13ea068c8958bbf1746055401b8b88821f27d40318bc101ee2e5c0de8bbd2256043a031cba300c62d4c0ac8181178603dc5cb81bd177a4aa4b758b791532106c60c88d48303018c40d8b5280c706f45de8ba303022f0c4fa815510164d7c0318a98830303dc5cb81bd03022ef207bc1c51782077c07b8bc313ea1ad40f68bbf0d124bb46d541ed838a2f0407b8bc313ea07b44258b5283db06f45de81df038a2f0407b89f5054e13e4232802706522be413484f3002903de0e28bc103be06f45de802b177e03142b680f7174507168958bbf038a077e5d781bd177a007c5e18b891746077cacf911125f62efc3558bbb0936253c5bc41df837a2ef40ef8bc117462e241ee96690e0a44645bc8687177e2be41e8849b1eda27d20efc1bd177a007c5e181df00562efa0efc689037a2ef400f8bc303be2d944218ba283bf06f4b768bbc837b06f45d78ba316f20f44211881713e907165d184a1089e4ae44fa41bd974607145e181bd065a0cec19c8a9916a6077c5e091291d7a1a1c5b28f2d1711077e0e28bc3037a0ce40ef8b52837b2e8c0e28bc311a6488c5cb8bbb16f206f42ba8bbf22562f0425987e51711077e013832713e907160ef8af9038a2d4c4fa8323224a2e8a0efc9f52bb22f043968ba2838b071402a8bc0838b27d457c88e710aa479cae58ba2803f07145df801f22562f0200fc1c5177e00845cb801f16ca2e8c22785a70ffe217c28289f503be19ac57c41c596f22e8c5c486ad0c2a595c4fa415b8836324200ec1c50cd60074065815b186a16b20adc01d038a0a9c5e5866b0196519437b85ad0852056c27041e59df2062473e41c5854e0ad400e8bcb063e193400286f729de0b8ca918265212e4c6493c887482670ffc122409b85ee0bd402f401d813600740998005049e3d2204dc01d026613dc04d817781461512099c01d067251d405c819f09e100760c0801d087610dca3284f50999007615a822b063e007417a81e52b4a233a00ec133056a08ac18f92770136112402f83b9003904ce17b88cf028a48fa04dc2b5013644cc15a809b05c6053c17382130995026e0a4809b09960ad4a0481e481375024335409581aa14aa03dc1af012a3c840df8343000633140bb809b00f5025600181af0686025417a82f905d60714099824713f207644ff89fb116e27d20e2d3b50732270c7c9825e812b376c04a93b50732270c12f820d1f2502561c48247083a0a1c4e193c9012a097a0dfcf3f13fd05deaf08cc482e709fc12f89c2814302846ba414b8952193209ec13d04f103960a080e4826b05540bb4017889a20fc42387d90d1a1c4c4939265002e117c10382b105664fd2042c14b01090226119828304f60a12042c343010a04d4044415b86c60f9a051c0030029022605180850686000c044815e8277143c9494089846a35ca042c085276a021405184390686000c0ad80892afe0802044c003068604ec13f8089227e07b4013413b810a035409d80a30872000c0e282ff0b2e521a0adc08501aa04ec27e834302e60ba40df815b1bad05ce0448343227e000c0b9802704fe07b6233865d139505ce1a1808501aa04ec27e8529014610e47cc8173266656f42ce83dd0baa076c0128ddc82e7028c17f413b8112)) (q (ReplayFast.packedGroup 6 0x2e30f82a709de1f2c2d085932d1a0e2c01d835f00161064b6141318cd607dcb4640f781ee00ac4ff40f78056279c098886722461ca423780f71ebe16644e184110bf64d844e741318d6a4d0a097c505054e062c0ce8352810727c434485e7283621548f384bd13d6479c1e8928b09b2197c183808282470afc0914107a3be4ed412340ed81da27ea081c0f110e903ee0f58d6310e902660f580991c4103b60818a9f051604fc08380ed25360ce45da891d15fa068c00a832901f5041e09f8bd50e5a2ea2081c13f16b20c9c01340fb85163fe412e82591d4a3faca5a898e81db0ce407d4089868200b203cc005021501ce00c805580aa03ec95f92230dea0a7c03986db027a143c044954302c20a04012948680ab03ecb8a8d05257e0f7431295bd2446234c08380a901da040c03c81a9037e01540de812f0aea04c202ac0550282059c83f816c828305647ed849b027d01e603c8b9316ea2ea45c2907f174901e62f3807902822fec3f28bec82832d542f38575061220d43f28b7280f305647f0407381f61894911807300f23724117413d81f61894ade92230c963b2c326820f050103ee46980fb230a041c08f9279270e3a1207dc0fb015104e6162808481f7234c076813d01f604e481c8d60820f234c083413d81f6234c1ee8721020f04e4682815e81f7041c9c3800c81af425cb8287e881a303ec06b80d121e904e609e93891bad04561a7947704bd039619c905a8077187c2fb82272d1a184c01d40c9825a4baa03dc07b035e4522063cfe31f2a063c778408181021df205ec2f9017101ee0bf81b52359016e042807a80af016c16486fd0956015a045c2310795017e1ca8ce680bb052426e40598792053c02f4033967a2262008c6bd0dbe1a7c00286692ab61b9c42b80590022598482f855f01ca122a008c0590d7a1b7c00288570cd2440423286e70d8a01140ee803309f230d488384a300ba121c88496611eb200b487781fb077e1c54008841904b63bb2019c04500b21af436f800510ae1a7c880813908ca1b1488496611eb20ed40fd855f006612dc87787f10fe61fac05d808b100602f2045c0c70efe393c83a83f30705016635e86df000a215c88084650d8a022c02c8045027244247ac802d076a07ec01980c726ed022e35e86df0cd21b9c88380e520bd016637386bd0dbe00141a0885722021b140ee805d00b20634862405d88ca30d488381a5090e3d648778ed10af2437202cc6e702821af436f869f2202119410b86c500ba2e1c02c80210a3a087423a87f30fd6121c05f816f170a2d843b988031722022c06486e70682430c05e90b681932d841e78187066a0fbc3f781e703c21ff4293860f0375017635e86df000a215c34f8523170e0174243855f08f5017623291011d3e04e429187170fe6200c3fa87eb0dce1af436f80050682215c334955b091603942b4805d019202ec87b90e5017a416202ece9f0272417c022811500ba00cc47f88ef1ead04560fd90c3031a061c77590b91fbd02f60fd81dd22020ed437386bd0dbe119436283850aa2004444885690b12094c1a08629053a477c89f8115017a3b5a009c0131861071600986788247004c09141a1802606820dfc013175506f600984008363004c55041a980262e7a06dc01301b5034e00980d282fb004c9a3417b802628320b7c0130e6505b60098bee82cf004c60f415b802627f20abc013146504fe0098bd2826b004c533413180263222097c0131905048600984e6820b0af401740d787660ed468c406f82fa23d40908105000a035c04786c100de3a54392410582fa4ed435b8121263e0afc47a8b3d0d9a06fc8018fcd1e8604143a5873f29a504866a6817d276a04bc09093330f6a02ca090cd4d02fa4ed4090812f852e0e22090c17d145e004c0be93b511ea2cf43668f21015e008c8c5854502cd044e00984e8821f051460893592cf501de03b8402820f4a849c3852282075634ab08522817f004c0d084f900d60404287850d017e358c59e86ea817f009c08095612b6e057c49d84651f2244046b08eed21f20c5405f83b10206021c5bd968f068605740908f590c0642640708033016e417c8be81072cc242541f64107825e12c491e8d5a820756943754101804e03566de8f3480d7004c03581a1013f013444e406b8026068459e892c80c711bc031405580262f2200bc08701d1004e00b8012806f0cfc05c4017806e015400b815f02aa06c47f14037a2563af408091532882040caec85530d7e057c00b80371c4e000c0358247042a009c50f80d4806f005c0af80370006245a01bc0172252027c0af86012bb21bcc01b80a70a560094abf853f126e350403c83532a7a59b40ea80d596460c8c603403780e201bc06a803706a5040e300810122a644a4aeb82a7275e1074326853f042a009440c840a82030104a2040898ade4a84044954281e30dfc9ec8544816303543754099967a03c49c2964e80d30a2474b4007800e510a033c01309c9007e2c38a1d02b605d40b78fa48027005c04f801300aa23f4aec912b02be007c304897501322e1200fc05502be027c47e81a300ce2e14389801f09fd019eaec912b0131007e009809f0d5a20244028813221a49949bc856d01525b1c50b401780aa004c4f6809f003e27c44f986ad002e279a00fc01f2882137c4f4401f80d2) (q (ReplayFast.packedGroup 6 0x4dc23e8007006a08440478027052e0a9411f8eb71c464f2475d81f9001e3b8c6788ee7167a3a0c164877100ae4f14253812a801f021401a829727923aec0fc823f1c46000c75b82a71d5e04dc047802700123a0c16493c50f1211f43b882f307520e8c3628ef3278e3b7a004cb3d000f00d4108808f010a009c0018297054a08fc120803f001e062401c8495000e3adc07f8d3b2792081c01880430536338c071802900123b8c0228ee7076a3732022c1491041002601883f929ea1cf400440399a16078c6c64007807e003c0c48003052e00d4120823f054e021414d808f004e006424a8eb71aea03fc9e48ce303f2038c014803901223b9c77181f90062010c1d38469016e48ec003400f80060a5c01f8035048208fc15380850536084404780270032360c729849500623adc6ba8eaf00fe027439e87a70e921d544998f1b008a406c01c900f00ba046c007809120120e9c487839103f2153c4828fec81233c4c0758241049501766c18465254a0ef4181917b084d00e61e48038808b010c1038ced132a403402e900e807f000c042829b1ee2023c01a823f1c6e03041208d47054a0a5c13e84951d2601fc04e873b0eca06ac27c801909e900d60478085004e0d0400182a1054e02ac18088d7007e11f40228091026e02ec01a80b503823c9205acb3d03123dca01ac027006a0b1c0ff832b0f3e1e2c3b6923b05e602f40e8939507421b142c081b30a6216bcb5a90628123009c75a82c706561e7c3b680bd272a06ccb5a8eba808b009c7f482c706561e7c3b680bd272a06ccb5a8fec807f02ac115834111ae1bdc18082a7054a0a5c0478085004e006400181e3015e02d418f80df007e008c03e809128fa466c02280d1058e273a068cfe90182395a022c3bb020605047f48fa91cae40840188045026e1d9433b866f0356060c27c8f7320761cc421e96a5231604741a484872c1a03420a0c2c706561e7c3d0876d0e7e4e5404e8e5a82071cec3ce809d06560b1c72b40bd858e07fc0e640ab852e006419f408f8006023c48b8405016a2cf46ba408f811e009c00180ab03420352055c1e30006040c047c1e30006023c7238e5d04d6358c0018874811f000c0f18b7b004e3cd459e826b10e902161a08003010a3c1459e808e810b0d040428e6500063fdc05a8ec9030a02ac7dc40b584e652d2055c3410006023c0428d631cc902161a08019010a13e427a909a811f3dec7fb89bf0306078c7dc40858682000c7fb80c1011e02140d5408f9c5a2cf475140858eca1ceca68809d1f7201fc0f18ec8807305240b4402999c23c6a008c0110d7201548a64011817a004435c9715244602e49878029069e363c6cb402981724e1c04280aa80234ccc23c86b92e2a488c0f7808f02be1bd402a8067007202e499187e909060bec0a3802900461a7c0ed80b50022000c0428202802302e461a80271d120d3c008817b034a1ba2047d333011e11e435c871f0bae4624911829d01ae0c82047c6b90e3e175cb8a922300aa4c2c9be831924f24704341814100ce02e40478e3282831b7c0dc8490827f019c717413d967a0f5a037c06f026356141a740cf819e4bfc01180ae825f06447ca404b98b6012c1648ec5208e096c832412d8592397c054412b8f120bca055c00302e5023e04781af0686015402d809b097601ea047d1af00f604bc17c812d029a4d640958343011e02ac0989223261e4e1c12f413192f204c2055c0ab263e4c3c08a4131829a4d64326813c811f19340478131027b25240544131800a0ae437b931f056a0994239947716ce2a3a047c005029a1bd491194510d821c7c0478471270e171c16a85470c9e43247cb81951de504be042812d029a4d641a191ad019e270c0168067030104b60a68ed906860e62095c3c9029a1b7426941278f461d0208ccd852b1a050a08bc2f90109042610d81190866029402c852281ef02e402d834e81df0ce402a40df84da03bc9fb833e819322749c38782808f233c4e7403b807627ba005c03b13de002c01d89ef008e037a005c6bd00160be437a932522be17ec59681f5093a0424b788cac8017032400540df809e01ce06480a8809f1af400589f8808f00ec4f7933b13e60be435e86c513fe182400282bf13ce10bc1e2886b10da20943b0807304a65a5c056815f025a011c08b804f0336065c09384c301761b942b6943118ce5b8431980df05223eca056c5e70bca04d2023c9ff00e603dc4f383c510ce448c2178227052e094c01d89ef26760be435e89e702be011c6c59133055e1a0c188822502564ed405680a509ea1304247412b9d4e04847d78e3f0efa3ed2023c297007627bc99d86bd0d4a30440a2804705ad03de14b8253007627bc99d89f305f21b1415f85cb0cfa24ec9a99133182203dc0968d531a9604ac0d38290825b279c1e288670e5205640be87d5170903de69a8d4f030635ba039c2f9006d00ee039803b13fd020e3018b9b03a600ba039c9e702b6206c4f8403b88ca279c01d807322be1a6c4e189cf065e10b40ad40738076014e0ad89fb0106009a01dc15b0076270c0a880a8807700ec05489f300e61874b3b89e713e227a42f7805313d502b6090889c807727ac05684f904a611940af84f11de2047c9c383d68017056c01589e70016270c208812d117a273a005c0f713de04bc00581312645) (ReplayFast.packedGroup 6 0xa61a18064804b0484704401d86fe5c1497f400980120074014891d004a08ac0188007054a08dc02c4029804a00c4003800300de229a012c01d0012009448e801501d24ed407d40258012009400a80e9276a00a40068098805307ac9ec8874804b0024011c04502a5005e549970706a500260188083000e005c00495c50045002601280170106001c00e822b0dee002408285cd048e512cae2815d03b605a40758d4100ea00c49e480070051002601280170106001c018803d003a08ac004807100ea029c42c89112792084c10a814700530d4c0038031138600744e780150276009c09680428013020c0128017000e00c4022803d003a08ac37b815d1ac62dec07080f90066002402d8df9075e032c0bb800d00d201240db84f700ba0224673855b005259840768d3b0b0a00e2004c0312b8a07a40128b7b1ac6020c00389c3003a273c0238015001236d2023c01d0106001c01e8031004a2dec1ee80768067029cb4783f6804b005c04180070062011401e801d04560c7c9fb82af008e008c012804b00fa029cb5f803280fb0af4341866f003a08ac30184b9014a09249e583d506ee15842ad8a0f077a02dc0d6807f00320f74054404b82de3c844e78071014e216430181d7042a039c0a386d919ca023c434936b12ba295c2268a42804b08ac18f82bd27ee00c400e80e91ae6091c1ee8075050e4f24088807c804700749da81fd015d005e0418007006200f400e8025002e4ed46b980710165005e01880170046001c022801d009600cc02d87e91ae900ce115831f0062007437b803307ba05ca019c6770cde01dc086803280ef273c03e93c900ed012e2e68096802f008c0128007138600744e78017011a021c1ee8d73048e01d414393c90222012a041c03d003a08ac89f905b0fc2023402cc04501ee02e400180d71b2d00f64f9801d008a00c44e1803d01065afc47580590166557c0ab8a35193628c2041c0450062270c4f980b90032001c08391e3022a00b4aaf80ed02ae326c51a403d8062270c00e89cf0456038c08193c9276a00f42d98027005a00640878f1f059238f201ec22b02064ed40718045003a5afc47582131f3200f427a887480fb273c02589c2803b4c6415a95c5071a57ec1158a9b000e011415f8301003a233c00c817301d62dec8c3947702ba01f4013802d018605544e1832b0f421cfc04e8e5b04b6388a00ed5fb238208ac54d8007057e0c041a19097004e00740ae808300fa005c04680870232034c07f8f39024e027200ec22b15360d0c00e9319011203b4afd909705d601141968199000a1bdc075833d18c61aac0e488b9012229a40568a890269024601380d51c8e4ed406d8874811f29a4528813516fa28f203fc0e3003236fc0bb404381b23b22005c00b021100ae08485b300be478c98680c100863e6401582df05c6076433e815100fe08f2021c0c1021216cc02f8b9b261a07a48f18103012210742ee822d03b217c407780dd132e07dc04d802b0a0e0b8c0b286770236023c06285ab008613c208dc33f057212b42bb81b1064e2a2a077c5b3083a03ba060c5b3028a043c949811a8177017c2d980c1003202ec09b811d019505ce00a801882db05d40f24169883a091c5ec94a082cf017c13b812b24f104260af8108806f431c0c98ef0805700ac01b41098212009a03fc07f006d055627a8153817e13da084c1550212054c0338fe082ab059c0848fe302a7054c0aa81c506522c120b3c109024706844968857013d04264e78123004d013e027803a820f0cdc00393b5270e574c083944b03860062008c629002100e6314803881530424054412d8c5204b20b0c18b0151007600e80a8821f043c0544151881602a20a7c19d0151052e0a580a8829b07cc054402b805602a20a4c2ad0151031606280a8828f24e4054414384aa02a2010c0210151050633580a8826f067c054412bad1a02a2094c6291d61000600080a880db01b4054411d9e2e02a208dcbcb015104563148726820b39840544103a63a02a201ac035015103beaea80a881cb1414054405180a202a2071c8c90151037e1ec80a881a311fc05440c1a5f202a205ed43b015102ee15180a8816f18a4a3f40b5871602a2055d5870151024641b80a8811f444405440858c3e02a203fc61d0151017e2fb80a880bb18a431340598c52111202bc2990151012621980a8808b517c008d30900220ce407780451386012498f891d0869012698480451386004419c80ef1a0a1c8437b891d000a0122023c2bb020901160088253008a0ce40729223227e071c05c903924f204a408a40458152341419c854301de1c8448e89cf02b627c44f9921d13d5010e228805e807f086c02c4039910e270c520828f051a536201ac5f50a5d006600c835280631bdc28140118672004200cc0070171003e467833e80133b1c16484ce800f3a2c01a80070032000c00782970062002419f810b27b208e49c640098006009c042808f000e0a5c00c834100122cf419f81cf1e3500260138085052e002407e82c9011e00641a08047067d0026003803900122cf47a94039810a001c01a8cfd03f22cf47954009801e02ec0428137011e00d423e801900123d6c01f8039035500fe27c84f480731d9c3b4878b1c4a0bc4a818f470d8a3d7415393c68063360c0c2893b1ad1003e04280031d5e)))) (q (q (ReplayFast.packedGroup 5 0xb40028007000600c4078887504fa0334723400f800a10c40028041001e151400b8e88801f0014285800300820402002c00f0042004408480050052057c19d80670191001601080110212001400780f302be006a010c023001f019c00780091e723a240b18e5c801f009c00c802700420be442b8a93001d009e0108023028a460c37a86b90529008e003815f02aa000a010c021000e4c3408b810902be0b8c0b58d2304a204fa010c0270042019cb278d63276a05b480a40219afa3a2200dc067002b0134747400f8142002a003c009000e000c022800f09e9001e003800f8146024c011800a800f004c00383432b8a003c07a9707002a1af41bf8315004255b424780db0035008698691e309b635ca00ac013000e005402284f2801f478c98695c500260d0c0038337008a008400781db0d3e00546b984db0d4e1b8a010c01323c60d0cb8380df006601ec99681290dcd006e00580b10016542437540138012004c00581170171004e162913f0026002c82d82bd01722a4c25f4013865a44fc1968013006204c4196801b212e02e200dc92b0027004c005832d0271004e19680b88017056c005801b0e1a008427980128017008401d800b0012038c028807301ca57146a080188043006c00589f10042013c36c8b7d13d9008600d800b0e1a002401080671105006e00589ff003604244f3803b029a4aa40af89c313e205641e98fe110aa044cb568062803701144ff400b8036002c018801b001600e400889fe8073270c19a815b13e20c2c4f640338d7a001415a838703e204ccab2401b8012014a00bc0330a1e00e400d800704d2005a019c50f0036143c01940398a1e006c287958d167a365a01bd4ef0a4500ce1ee8f390012058a011c023021100360af800c805b057c001401d808a02f402a86f502be042401d8003000a0f7438c8125013d000e0068003003a0d0c0b9801d005a00340148108803b00b459e801d00664ed42c64033806e3f8a00ed0c700260154006802d1fc600cc00e8036806700cc4f3402d9fc604bc8638027018e00341a1909b001a000c016800d1fc600e40b8808104a64e1a01cd3b51ce500760678231003900ce19985c8801b38440098545001a099c07e88db00262cfc48b8060801b04f49da8013006601046b5800d002601040bc4033801a4ed4009852d0d9a0182006d3b5001a042401988f5000e03a2019c03300262cfc2964033801a0424045803300720cdc08f4039802601041ce4033a6fe23d2006c013001a00cc28d93b51ad600ec15a803911ea09dc2e7831e807300349da8d6b00764c6408f4033801a0014085839c801b0f5c00980790019) (ReplayFast.packedGroup 3 0x15c08180350129003e00d800f0049006e37b8011000a00aa007c6f7021219f40088001001e001402b8ea71f320b8a008c00f122d000600880010bbe175c002814302820422008c00f0bbe175c00281430021005e0038108800300142d985df0bae17740078009021200440688e890d9a01b42d680011a72048400f80ab014a00fa008c1091b16175c002801102920b62008c5dd0bbe001405a802a801f003c00881a100050046033800f967a027a002c00500220f7400d8e5d000a003c00d801700220f7401b401b802e001c0af4017800a01ac008c017002200b400191c12b6e03ac017808d000e21d200bcb3d0023)) (q (ReplayFast.packedGroup 2 0x482001c00307ba003400281610011000e00180050b660d4c0a78008800700140848141000a02ec0844001800a000400780110176000c00795fb000a000400e80bf0342143c9c4812b067e0052008c00500020394008400f8002048c00140018002004400280172bf600aa000c00f0022001402f8001010a) (q (ReplayFast.packedGroup 1 0x4002804500050016003800182be0002001c009000a000400983151276000c00c85b302ce040c84b82fd001a13d4710400d80020014ac1814b014a) (ReplayFast.packedGroup 0 0x16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30507 : (runProg 6 (evenMask 217) (s30507,get4 s30507 0) p30507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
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
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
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
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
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
  intro h15 h27 h46 h47 h64 h78 h79 h86 h91 h94 h96 h103 h106 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30507 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3741,(R Z7457 u46 46),(R u1 Z4 1)⟩,⟨(R u4 Z986 4),(R Z4814 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1970,(R Z5559 u109 109),Z1970,Z1970⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z6686 u64 64) u128 128),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4004 u78 78),(R (R Z7681 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1177,Z5196,Z1177,Z1177⟩,⟨Z2226,(R Z5779 u106 106),Z2226,Z2226⟩,⟨(R u121 Z2943 121),Z6899,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z452,(R (R Z4350 u27 27) u91 91),(R (R (R Z7845 u46 46) u64 64) u128 128),Z452⟩,⟨Z1447,(R (R Z5326 u27 27) u91 91),Z1447,Z1447⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6082,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7058 u94 94),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z678 u46 46),(R Z4628 u109 109),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R Z1763 u106 106),(R (R (R Z5462 u27 27) u91 91) u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2680,(R (R Z6346 u64 64) u128 128),Z2680,Z2680⟩,⟨Z3548,(R (R (R Z7256 u64 64) u94 94) u128 128),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3791,(R (R Z7500 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u53 Z1038 53),(R Z4845 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2035,Z5585,Z2035,Z2035⟩,⟨(R u117 Z2843 117),(R Z6728 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z254 u22 22),(R Z4040 u78 78),(R (R (R Z7747 u64 64) u94 94) u128 128),(R Z254 u22 22)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R (R Z5220 u27 27) u91 91),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2248,(R Z5827 u109 109),Z2248,Z2248⟩,⟨(R u121 Z2976 121),(R (R Z6931 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4367 u27 27) u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1499,(R Z5381 u106 106),Z1499,Z1499⟩,⟨(R Z2505 u128 128),Z6142,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨(R Z3260 u128 128),(R Z7091 u46 46),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u15 Z760 15),Z4682,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1818,(R (R (R Z5481 u27 27) u91 91) u109 109),Z1818,Z1818⟩,⟨Z2709,Z6426,Z2709,Z2709⟩,⟨Z3602,Z7302,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3839,(R Z7574 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1115 86),(R (R Z4864 u78 78) u106 106),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R Z2079 u103 103),Z5707,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2901,(R Z6776 u47 47),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z345 4),Z4238,(R (R Z7791 u46 46) u47 47),(R u4 Z345 4)⟩,⟨Z1290,(R (R Z5260 u103 103) u109 109),Z1290,Z1290⟩,⟨Z2276,Z5861,Z2276,Z2276⟩,⟨(R u121 Z3037 121),(R Z6978 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4521 u103 103) u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1637 96),Z5414,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2602,(R Z6222 u47 47),Z2602,Z2602⟩,⟨Z3378,(R (R (R Z7136 u64 64) u94 94) u128 128),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z843 65),Z4732,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1859 68),(R (R Z5497 u27 27) u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2732 53),Z6510,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3674,(R (R Z7359 u47 47) u94 94),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3879,(R (R (R Z7631 u47 47) u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1151,(R Z4889 u78 78),Z1151,Z1151⟩,⟨(R Z2161 u46 46),(R Z5752 u103 103),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2927 57),(R Z6825 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z387,Z4311,(R (R Z7817 u64 64) u128 128),Z387⟩,⟨(R Z1336 u94 94),Z5303,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2395 u106 106) u109 109),Z5978,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R Z3100 u128 128),Z7020,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4577 u106 106),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u65 Z1700 65),(R (R (R Z5444 u27 27) u91 91) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,(R Z6284 u47 47),Z2658,Z2658⟩,⟨Z3465,Z7179,Z3465,Z3465⟩⟩,⟨⟨(R Z938 u27 27),(R Z4796 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1945 u46 46),Z5529,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2752 117),Z6630,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3713,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3760,(R (R Z7473 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u68 Z999 68),(R (R Z4818 u78 78) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1974,(R Z5563 u109 109),Z1974,Z1974⟩,⟨(R u53 Z2808 53),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4012 u78 78) u106 106),(R (R Z7687 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1181,Z5206,Z1181,Z1181⟩,⟨Z2234,(R Z5786 u106 106),Z2234,Z2234⟩,⟨(R u57 Z2947 57),Z6904,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z464,(R (R Z4355 u27 27) u91 91),(R (R (R Z7851 u46 46) u64 64) u128 128),Z464⟩,⟨Z1469,Z5337,Z1469,Z1469⟩,⟨Z2484,(R (R Z6098 u64 64) u128 128),Z2484,Z2484⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z7065 u47 47),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4641 u109 109),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1773,(R (R (R Z5467 u27 27) u91 91) u106 106),Z1773,Z1773⟩,⟨Z2691,(R Z6362 u94 94),Z2691,Z2691⟩,⟨Z3582,(R (R Z7277 u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3803,Z7513,(R u65 Z31 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R (R Z4849 u78 78) u103 103) u106 106),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2044,(R (R Z5664 u106 106) u109 109),Z2044,Z2044⟩,⟨Z2859,(R Z6738 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z290 15),(R Z4047 u78 78),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u15 Z290 15)⟩,⟨(R u86 Z1224 86),(R Z5227 u109 109),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2258,(R Z5834 u109 109),Z2258,Z2258⟩,⟨(R Z2998 u106 106),Z6940,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u4 Z548 4),Z4409,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1519,(R Z5396 u109 109),Z1519,Z1519⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6162,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3331,(R Z7103 u46 46),Z3331,Z3331⟩⟩,⟨⟨Z771,Z4694,Z771,Z771⟩,⟨(R u4 Z1828 4),(R (R (R Z5485 u27 27) u91 91) u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2715,(R (R Z6446 u64 64) u128 128),Z2715,Z2715⟩,⟨Z3632,(R (R Z7319 u64 64) u128 128),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3859,Z7586,(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R u86 Z1124 86) u94 94),(R (R Z4868 u78 78) u109 109),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z2083,(R (R Z5715 u103 103) u106 106),Z2083,Z2083⟩,⟨Z2908,Z6784,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z352 4),Z4250,(R (R Z7796 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1300,(R Z5273 u106 106),Z1300,Z1300⟩,⟨(R Z2289 u106 106),Z5866,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3072,(R (R Z6991 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z587 68),(R Z4537 u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R (R Z5420 u27 27) u91 91) u103 103),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2609,Z6234,Z2609,Z2609⟩,⟨Z3415,(R Z7154 u46 46),Z3415,Z3415⟩⟩,⟨⟨Z864,(R Z4781 u78 78),Z864,Z864⟩,⟨(R u68 Z1864 68),(R (R Z5501 u27 27) u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2738 117),(R Z6542 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3682,Z7365,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3883,(R (R Z7642 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1157,(R Z4893 u78 78),Z1157,Z1157⟩,⟨Z2198,(R Z5759 u106 106),Z2198,Z2198⟩,⟨(R u121 Z2931 121),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4324 u27 27) u91 91),(R (R Z7822 u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R Z1340 u94 94),Z5312,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z6002,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R Z3104 u128 128),(R (R Z7031 u46 46) u47 47),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z654,(R Z4588 u106 106),Z654,Z654⟩,⟨Z1720,(R (R Z5450 u27 27) u91 91),Z1720,Z1720⟩,⟨Z2663,(R (R Z6292 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3472,Z7193,Z3472,Z3472⟩⟩,⟨⟨(R Z964 u91 91),(R (R (R Z4801 u27 27) u78 78) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1954,(R Z5536 u103 103),Z1954,Z1954⟩,⟨(R u53 Z2756 53),Z6646,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3722,(R (R Z7410 u64 64) u128 128),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R (R Z7483 u46 46) u47 47),(R u1 Z17 1)⟩,⟨(R u68 Z1008 68),(R Z4822 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1984,Z5572,Z1984,Z1984⟩,⟨(R u53 Z2818 53),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4026 u78 78),(R (R Z7704 u64 64) u128 128),(R u65 Z214 65)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R (R Z5212 u27 27) u91 91) u106 106),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2239,Z5802,Z2239,Z2239⟩,⟨(R u57 Z2951 57),(R Z6914 u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4359 u27 27) u91 91),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1473,Z5362,Z1473,Z1473⟩,⟨Z2491,Z6110,Z2491,Z2491⟩,⟨(R Z3233 u64 64),Z7073,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4648 u109 109),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1789,(R (R (R Z5472 u27 27) u91 91) u106 106),Z1789,Z1789⟩,⟨Z2695,Z6382,Z2695,Z2695⟩,⟨Z3589,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3827,(R Z7522 u94 94),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z4856 u78 78) u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2067,(R Z5672 u109 109),Z2067,Z2067⟩,⟨Z2878,Z6743,Z2878,Z2878⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4196 u27 27) u91 91),(R (R (R (R Z7765 u46 46) u64 64) u94 94) u128 128),(R (R Z329 u79 79) u103 103)⟩,⟨(R u57 Z1242 57),Z5232,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2264,Z5839,Z2264,Z2264⟩,⟨(R u57 Z3002 57),Z6953,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4419,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1568,Z5404,Z1568,Z1568⟩,⟨Z2560,Z6182,Z2560,Z2560⟩,⟨Z3352,(R (R Z7117 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4714,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u4 Z1836 4),(R (R Z5489 u27 27) u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2721 53),Z6470,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3641,(R (R Z7342 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3866,(R (R (R Z7596 u64 64) u94 94) u128 128),(R u4 Z152 4)⟩,⟨(R (R u86 Z1128 86) u94 94),(R (R Z4877 u78 78) u109 109),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R u121 Z2123 121),(R (R Z5729 u103 103) u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2914 57),(R Z6790 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4273 u106 106),(R Z7805 u47 47),(R u68 Z366 68)⟩,⟨Z1311,(R Z5288 u109 109),Z1311,Z1311⟩,⟨Z2293,Z5871,Z2293,Z2293⟩,⟨(R Z3078 u64 64),(R Z6999 u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z599,(R Z4550 u103 103),Z599,Z599⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5424 u27 27) u91 91),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2623,Z6250,Z2623,Z2623⟩,⟨Z3422,(R Z7164 u47 47),Z3422,Z3422⟩⟩,⟨⟨(R Z890 u22 22),(R Z4787 u78 78),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u53 Z1885 53),(R (R Z5505 u27 27) u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2742 117),(R Z6562 u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3690,(R (R Z7369 u64 64) u128 128),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z3914 u27 27) u91 91),(R Z7656 u46 46),(R u68 Z169 68)⟩,⟨Z1162,(R Z4898 u78 78),Z1162,Z1162⟩,⟨Z2216,(R (R Z5764 u106 106) u109 109),Z2216,Z2216⟩,⟨(R u121 Z2935 121),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4330 u27 27) u91 91) u106 106),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R (R Z5317 u27 27) u91 91) u106 106),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),Z6022,(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z660,Z4600,Z660,Z660⟩,⟨Z1734,(R (R (R (R Z5454 u27 27) u91 91) u103 103) u106 106),Z1734,Z1734⟩,⟨Z2668,Z6306,Z2668,Z2668⟩,⟨Z3498,(R (R Z7201 u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R Z969 u91 91),(R (R (R (R Z4805 u27 27) u78 78) u91 91) u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1961,(R Z5541 u103 103),Z1961,Z1961⟩,⟨(R u117 Z2780 117),(R Z6658 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3729,(R Z7430 u46 46),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3784,(R (R (R Z7487 u47 47) u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u68 Z1015 68),(R (R Z4839 u78 78) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2003 u47 47),Z5580,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2822 53),Z6718,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z228,(R Z4034 u78 78),(R (R (R Z7729 u46 46) u64 64) u128 128),Z228⟩,⟨(R u86 Z1212 86),(R (R Z5216 u27 27) u91 91),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2243,(R Z5821 u109 109),Z2243,Z2243⟩,⟨(R u57 Z2955 57),Z6923,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z500 15),(R (R Z4363 u27 27) u91 91),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1495 u94 94),(R (R Z5374 u106 106) u109 109),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2501 u128 128),Z6126,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3256,(R Z7079 u47 47),Z3256,Z3256⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z4674,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R Z1814 u103 103),(R (R Z5476 u27 27) u91 91),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2703,Z6406,Z2703,Z2703⟩,⟨Z3595,Z7295,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3831,(R (R Z7560 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1103 86),(R (R (R Z4860 u78 78) u106 106) u109 109),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2073,(R Z5684 u109 109),Z2073,Z2073⟩,⟨Z2891,(R Z6769 u94 94),Z2891,Z2891⟩⟩,⟨⟨(R u4 Z335 4),(R Z4214 u106 106),(R (R Z7781 u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R u121 Z1271 121),(R Z5250 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2268,Z5856,Z2268,Z2268⟩,⟨(R u121 Z3026 121),(R Z6967 u46 46),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4501,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1583 96),Z5409,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2581,Z6206,Z2581,Z2581⟩,⟨Z3359,(R Z7128 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z819 1),Z4726,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u68 Z1851 68),(R (R Z5493 u27 27) u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2727 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3647,(R (R Z7352 u64 64) u128 128),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3875,(R Z7619 u46 46),(R u4 Z156 4)⟩,⟨Z1134,(R (R Z4881 u78 78) u109 109),Z1134,Z1134⟩,⟨Z2145,(R Z5744 u103 103),Z2145,Z2145⟩,⟨(R u57 Z2920 57),Z6809,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4302,(R (R Z7811 u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1328,Z5298,Z1328,Z1328⟩,⟨(R (R Z2319 u46 46) u47 47),Z5962,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3093,(R Z7006 u47 47),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4560 u106 106) u109 109),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u65 Z1689 65),(R (R Z5428 u27 27) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2639,Z6269,Z2639,Z2639⟩,⟨Z3430,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨(R u86 Z908 86),(R (R Z4791 u78 78) u109 109),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R (R Z1919 u103 103) u109 109),(R Z5521 u103 103),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u117 Z2747 117),(R (R Z6598 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3707,(R Z7389 u47 47),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z3987 u78 78),(R (R Z7672 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1172,(R Z4902 u78 78),Z1172,Z1172⟩,⟨Z2222,(R Z5773 u106 106),Z2222,Z2222⟩,⟨(R u121 Z2939 121),(R Z6891 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4344 u27 27) u91 91),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u65 Z431 65)⟩,⟨(R u96 Z1433 96),(R (R Z5321 u27 27) u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2454,Z6038,Z2454,Z2454⟩,⟨Z3158,(R Z7049 u46 46),Z3158,Z3158⟩⟩,⟨⟨Z669,Z4609,Z669,Z669⟩,⟨Z1750,(R (R (R Z5458 u27 27) u91 91) u103 103),Z1750,Z1750⟩,⟨Z2673,Z6330,Z2673,Z2673⟩,⟨Z3540,(R Z7245 u47 47),Z3540,Z3540⟩⟩,⟨⟨(R u4 Z978 4),(R (R (R Z4809 u27 27) u78 78) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1966,(R Z5547 u106 106),Z1966,Z1966⟩,⟨(R u117 Z2784 117),(R (R Z6672 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3735,(R Z7444 u94 94),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R Z7458 u47 47),(R u1 Z8 1)⟩,⟨(R u4 Z987 4),(R (R Z4815 u78 78) u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1971,(R Z5560 u109 109),Z1971,Z1971⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z6688 u64 64) u128 128),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z4005 u78 78) u103 103),(R (R Z7682 u46 46) u47 47),(R u1 Z181 1)⟩,⟨Z1178,(R Z5200 u109 109),Z1178,Z1178⟩,⟨Z2228,(R Z5781 u106 106),Z2228,Z2228⟩,⟨(R u121 Z2944 121),(R (R Z6900 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z459,(R (R Z4352 u27 27) u91 91),(R (R (R Z7847 u47 47) u64 64) u128 128),Z459⟩,⟨Z1450,(R Z5329 u103 103),Z1450,Z1450⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6086 u46 46),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R Z3183 u46 46),Z7062,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4632 u109 109),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1764 u106 106),(R (R (R Z5463 u27 27) u91 91) u103 103),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2681,(R (R Z6348 u64 64) u128 128),Z2681,Z2681⟩,⟨Z3550,(R Z7261 u46 46),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3799,Z7501,(R u65 Z28 65)⟩,⟨(R u53 Z1041 53),(R Z4846 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2038,Z5586,Z2038,Z2038⟩,⟨(R u117 Z2845 117),(R (R Z6730 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4044 u78 78),(R (R Z7751 u47 47) u94 94),(R u86 Z264 86)⟩,⟨(R u86 Z1221 86),(R (R Z5221 u27 27) u91 91),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2253,(R Z5828 u109 109),Z2253,Z2253⟩,⟨(R u121 Z2977 121),Z6934,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4368 u27 27) u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1506,(R Z5393 u109 109),Z1506,Z1506⟩,⟨(R Z2506 u128 128),Z6146,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨(R Z3261 u128 128),Z7093,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u15 Z762 15),Z4683,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u4 Z1822 4),(R (R (R Z5482 u27 27) u91 91) u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2710,Z6430,Z2710,Z2710⟩,⟨Z3603,(R Z7303 u46 46),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3840,Z7576,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1118 86),(R (R Z4865 u78 78) u106 106),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R Z2080 u103 103),(R (R (R Z5709 u103 103) u106 106) u109 109),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2904,(R (R Z6778 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z346 4),Z4241,(R Z7792 u46 46),(R u4 Z346 4)⟩,⟨Z1291,(R Z5265 u103 103),Z1291,Z1291⟩,⟨Z2278,Z5862,Z2278,Z2278⟩,⟨(R u121 Z3039 121),(R (R Z6981 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4526 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1638 96),Z5416,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2606,Z6226,Z2606,Z2606⟩,⟨Z3380,(R Z7142 u47 47),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4769 u27 27) u78 78) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1860 68),(R (R Z5498 u27 27) u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2735 53),Z6514,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3675,(R Z7360 u94 94),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3880,(R (R Z7632 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1153,(R Z4890 u78 78),Z1153,Z1153⟩,⟨(R Z2162 u46 46),(R Z5755 u106 106),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2928 57),(R (R Z6828 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4314 u27 27) u91 91),Z7818,(R u1 Z389 1)⟩,⟨(R Z1337 u94 94),Z5304,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z5986,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R Z3101 u128 128),(R (R Z7021 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4579 u106 106),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1706,(R (R (R Z5446 u27 27) u91 91) u109 109),Z1706,Z1706⟩,⟨Z2659,Z6286,Z2659,Z2659⟩,⟨Z3467,(R Z7184 u46 46),Z3467,Z3467⟩⟩,⟨⟨Z940,(R Z4797 u78 78),Z940,Z940⟩,⟨(R Z1948 u46 46),Z5531,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2753,Z6634,Z2753,Z2753⟩,⟨Z3718,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3762,(R Z7475 u46 46),(R u1 Z14 1)⟩,⟨(R u68 Z1002 68),(R Z4819 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1975,(R Z5564 u109 109),Z1975,Z1975⟩,⟨(R u53 Z2809 53),(R Z6702 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4016 u78 78),(R Z7688 u94 94),(R u65 Z208 65)⟩,⟨Z1182,(R (R Z5208 u27 27) u91 91),Z1182,Z1182⟩,⟨Z2236,(R Z5787 u106 106),Z2236,Z2236⟩,⟨(R u57 Z2948 57),Z6908,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z466,(R (R Z4356 u27 27) u91 91),(R (R (R Z7852 u47 47) u64 64) u128 128),Z466⟩,⟨Z1470,Z5339,Z1470,Z1470⟩,⟨Z2485,(R (R Z6100 u64 64) u128 128),Z2485,Z2485⟩,⟨(R Z3209 u94 94),(R (R Z7067 u64 64) u128 128),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4643 u109 109),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1782,(R (R (R Z5469 u27 27) u91 91) u106 106),Z1782,Z1782⟩,⟨Z2692,Z6370,Z2692,Z2692⟩,⟨Z3583,(R Z7279 u46 46),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3806,(R Z7518 u46 46),(R u65 Z32 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z4852 u78 78) u103 103),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2052,(R Z5668 u106 106),Z2052,Z2052⟩,⟨Z2865,Z6739,Z2865,Z2865⟩⟩,⟨⟨Z291,(R Z4048 u78 78),(R (R Z7760 u47 47) u94 94),Z291⟩,⟨(R u96 Z1226 96),Z5229,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2259,(R Z5836 u109 109),Z2259,Z2259⟩,⟨Z2999,(R Z6942 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z551 4),Z4410,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1521 u22 22) u32 32),Z5401,(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6166 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3337,(R (R Z7106 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R Z784 u32 32),Z4696,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u4 Z1831 4),(R (R (R Z5486 u27 27) u91 91) u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2716,(R (R Z6448 u64 64) u128 128),Z2716,Z2716⟩,⟨Z3633,Z7323,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3860,(R (R Z7587 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1125 86),(R Z4870 u78 78),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u57 Z2086 57),(R (R Z5716 u103 103) u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2909 u128 128),Z6787,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z353 4),Z4252,(R Z7800 u47 47),(R u4 Z353 4)⟩,⟨Z1302,(R Z5274 u106 106),Z1302,Z1302⟩,⟨(R Z2290 u106 106),Z5867,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3073 u64 64),(R Z6992 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4538 u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R (R Z5421 u27 27) u91 91) u106 106),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2610,Z6236,Z2610,Z2610⟩,⟨Z3417,(R (R Z7157 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨Z879,(R Z4782 u78 78),Z879,Z879⟩,⟨Z1871,(R (R Z5502 u27 27) u91 91),Z1871,Z1871⟩,⟨(R u117 Z2739 117),(R Z6546 u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3683,(R Z7366 u46 46),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3884,(R (R Z7648 u46 46) u94 94),(R u68 Z166 68)⟩,⟨Z1158,(R Z4894 u78 78),Z1158,Z1158⟩,⟨(R Z2210 u47 47),(R Z5760 u106 106),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2932 121),(R Z6853 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4325 u27 27) u91 91) u103 103),Z7825,(R u65 Z418 65)⟩,⟨Z1394,(R (R Z5313 u27 27) u91 91),Z1394,Z1394⟩,⟨(R (R Z2400 u78 78) u106 106),Z6006,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7032 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z655,(R Z4589 u109 109),Z655,Z655⟩,⟨Z1724,(R (R Z5451 u27 27) u91 91),Z1724,Z1724⟩,⟨Z2665,Z6298,Z2665,Z2665⟩,⟨Z3489,Z7197,Z3489,Z3489⟩⟩,⟨⟨Z966,(R (R (R (R Z4802 u27 27) u78 78) u91 91) u103 103),Z966,Z966⟩,⟨Z1955,(R Z5537 u103 103),Z1955,Z1955⟩,⟨(R u53 Z2758 53),(R (R Z6650 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3725,(R Z7413 u94 94),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,(R Z7484 u46 46),(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),(R Z4823 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1998 u47 47),Z5576,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2819 53),(R (R Z6709 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4028 u78 78),(R (R Z7717 u64 64) u128 128),(R u65 Z218 65)⟩,⟨(R Z1207 u32 32),(R (R Z5213 u27 27) u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2240,Z5804,Z2240,Z2240⟩,⟨(R u57 Z2952 57),(R (R Z6916 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4360 u27 27) u91 91),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1485,(R Z5371 u103 103),Z1485,Z1485⟩,⟨Z2493,Z6114,Z2493,Z2493⟩,⟨(R (R Z3234 u47 47) u64 64),Z7076,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u15 Z719 15),Z4652,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1790,(R (R (R Z5473 u27 27) u91 91) u109 109),Z1790,Z1790⟩,⟨Z2697,Z6394,Z2697,Z2697⟩,⟨Z3591,(R Z7290 u47 47),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3828,(R (R Z7527 u46 46) u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z4857 u78 78) u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2070,Z5675,Z2070,Z2070⟩,⟨(R Z2880 u64 64),(R Z6744 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4198,(R (R (R (R Z7767 u47 47) u64 64) u94 94) u128 128),(R (R Z332 u79 79) u103 103)⟩,⟨(R u57 Z1254 57),Z5233,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2265,Z5843,Z2265,Z2265⟩,⟨(R u57 Z3010 57),Z6957,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4469 u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u15 Z1569 15),Z5405,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2572,Z6186,Z2572,Z2572⟩,⟨Z3353,Z7119,Z3353,Z3353⟩⟩,⟨⟨Z811,Z4718,Z811,Z811⟩,⟨(R u4 Z1837 4),(R (R Z5490 u27 27) u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2724 53),Z6474,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3642,Z7348,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3868,(R Z7601 u46 46),(R u4 Z153 4)⟩,⟨Z1129,(R (R Z4878 u78 78) u109 109),Z1129,Z1129⟩,⟨(R u121 Z2125 121),(R (R Z5730 u103 103) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2916 57),(R (R Z6792 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4290,Z7806,(R u68 Z367 68)⟩,⟨Z1313,(R Z5289 u109 109),Z1313,Z1313⟩,⟨(R Z2294 u106 106),Z5872,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3086,(R (R (R Z7000 u64 64) u94 94) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z602 15),(R Z4551 u103 103),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R Z5425 u27 27) u91 91),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2633,Z6252,Z2633,Z2633⟩,⟨Z3424,(R (R Z7166 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u86 Z895 86),(R (R Z4788 u78 78) u103 103),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u53 Z1888 53),(R (R Z5506 u27 27) u91 91),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2743 117),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3691,(R (R Z7382 u64 64) u128 128),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3930 u103 103),(R (R Z7659 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1163,(R Z4899 u78 78),Z1163,Z1163⟩,⟨Z2217,(R (R Z5765 u106 106) u109 109),Z2217,Z2217⟩,⟨(R u121 Z2936 121),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4333 u27 27) u91 91),(R (R Z7832 u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R Z1420 u32 32),(R (R Z5318 u27 27) u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2450 u79 79) u109 109),(R (R Z6026 u64 64) u128 128),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7036 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z663,Z4604,Z663,Z663⟩,⟨Z1735,(R (R (R Z5455 u27 27) u91 91) u103 103),Z1735,Z1735⟩,⟨Z2670,(R Z6310 u94 94),Z2670,Z2670⟩,⟨Z3505,(R (R Z7214 u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨Z970,(R (R (R Z4806 u27 27) u78 78) u91 91),Z970,Z970⟩,⟨Z1963,(R Z5542 u106 106),Z1963,Z1963⟩,⟨(R u117 Z2781 117),(R Z6662 u47 47),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3730,(R (R Z7433 u64 64) u128 128),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3786,(R (R Z7488 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u68 Z1016 68),(R (R Z4841 u78 78) u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2030,Z5582,Z2030,Z2030⟩,⟨(R u117 Z2833 117),Z6719,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z243,(R Z4035 u78 78),(R (R (R Z7731 u47 47) u64 64) u128 128),Z243⟩,⟨(R u96 Z1213 96),(R (R Z5217 u27 27) u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2245,(R Z5823 u109 109),Z2245,Z2245⟩,⟨(R u57 Z2956 57),Z6927,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4364 u27 27) u91 91),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1496 u94 94),(R Z5376 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2502,(R Z6130 u94 94),Z2502,Z2502⟩,⟨Z3257,(R (R Z7081 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4676,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z1815,(R (R Z5477 u27 27) u91 91),Z1815,Z1815⟩,⟨Z2704,(R Z6410 u94 94),Z2704,Z2704⟩,⟨Z3596,(R Z7297 u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3833,(R (R (R Z7565 u47 47) u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1105 86),(R (R Z4861 u78 78) u106 106),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2076,(R Z5686 u109 109),Z2076,Z2076⟩,⟨Z2892,Z6773,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z339 4),Z4220,(R (R Z7786 u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R u121 Z1279 121),Z5252,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2273,Z5858,Z2273,Z2273⟩,⟨(R u121 Z3027 121),(R (R Z6970 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4510,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1588 96),Z5411,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2582,Z6210,Z2582,Z2582⟩,⟨Z3373,(R Z7131 u94 94),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z823 1),Z4729,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u68 Z1853 68),(R (R Z5494 u27 27) u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2728 53),(R (R Z6492 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3649,(R Z7353 u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3876,(R (R Z7622 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1135,(R (R Z4882 u78 78) u109 109),Z1135,Z1135⟩,⟨Z2151,(R Z5747 u103 103),Z2151,Z2151⟩,⟨(R u57 Z2921 57),(R (R Z6817 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4303,(R (R Z7812 u46 46) u47 47),(R u68 Z377 68)⟩,⟨Z1329,Z5299,Z1329,Z1329⟩,⟨(R Z2320 u46 46),Z5966,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3094,(R (R Z7008 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4565 u106 106),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u65 Z1692 65),(R (R Z5429 u27 27) u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2645,Z6270,Z2645,Z2645⟩,⟨Z3451,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z914,(R Z4793 u78 78),Z914,Z914⟩,⟨Z1924,(R Z5522 u106 106),Z1924,Z1924⟩,⟨(R u117 Z2748 117),(R (R Z6600 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3708,(R (R Z7391 u64 64) u128 128),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z3988 u78 78),(R Z7674 u46 46),(R u68 Z174 68)⟩,⟨Z1174,(R Z4903 u78 78),Z1174,Z1174⟩,⟨Z2223,(R Z5775 u106 106),Z2223,Z2223⟩,⟨(R u121 Z2940 121),Z6892,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z436,(R (R Z4345 u27 27) u91 91),(R (R (R Z7841 u47 47) u64 64) u128 128),Z436⟩,⟨(R u96 Z1438 96),(R (R Z5323 u27 27) u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2472,Z6042,Z2472,Z2472⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7050 u47 47),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z675 u46 46),Z4612,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1760 u106 106),(R (R (R Z5459 u27 27) u91 91) u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2674,(R Z6334 u46 46),Z2674,Z2674⟩,⟨Z3542,(R (R Z7247 u64 64) u128 128),Z3542,Z3542⟩⟩,⟨⟨(R u4 Z980 4),(R (R (R Z4810 u27 27) u78 78) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1967,(R Z5548 u106 106),Z1967,Z1967⟩,⟨(R u117 Z2785 117),(R Z6674 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3737,(R Z7447 u94 94),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3758,(R (R Z7460 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u4 Z989 4),(R (R Z4816 u78 78) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1972,(R Z5561 u109 109),Z1972,Z1972⟩,⟨Z2806,(R Z6694 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4008 u78 78) u103 103),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1179,Z5202,Z1179,Z1179⟩,⟨Z2232,(R Z5783 u106 106),Z2232,Z2232⟩,⟨(R u121 Z2945 121),Z6901,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z461,(R (R Z4353 u27 27) u91 91),(R (R Z7848 u64 64) u128 128),Z461⟩,⟨Z1452,(R Z5332 u109 109),Z1452,Z1452⟩,⟨Z2481,(R Z6092 u47 47),Z2481,Z2481⟩,⟨(R Z3205 u128 128),Z7063,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4634 u109 109),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1765,(R (R (R (R Z5465 u27 27) u91 91) u106 106) u109 109),Z1765,Z1765⟩,⟨Z2683,Z6350,Z2683,Z2683⟩,⟨Z3563,(R Z7262 u47 47),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3800,Z7510,(R u65 Z29 65)⟩,⟨(R u53 Z1043 53),(R Z4847 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2039,(R (R Z5653 u103 103) u106 106),Z2039,Z2039⟩,⟨(R u117 Z2847 117),Z6732,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u86 Z270 86),(R Z4045 u78 78),(R (R (R Z7753 u64 64) u94 94) u128 128),(R u86 Z270 86)⟩,⟨(R u96 (R u86 Z1222 86) 96),Z5223,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2254,(R Z5829 u109 109),Z2254,Z2254⟩,⟨(R u121 Z2979 121),(R Z6936 u94 94),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4398,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1507,(R Z5394 u109 109),Z1507,Z1507⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6150,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3263,(R (R Z7094 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u15 Z765 15),Z4690,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u4 Z1825 4),(R (R (R Z5483 u27 27) u91 91) u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2713,(R Z6440 u47 47),Z2713,Z2713⟩,⟨Z3613,(R Z7304 u47 47),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3854,(R (R Z7577 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1121 86),(R (R Z4866 u78 78) u106 106),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z2081 u103 103),(R (R Z5711 u103 103) u106 106),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R Z2906 u128 128),Z6781,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z347 4),Z4242,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1294,(R Z5266 u103 103),Z1294,Z1294⟩,⟨Z2285,Z5864,Z2285,Z2285⟩,⟨Z3052,(R Z6988 u46 46),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z583 68),(R Z4530 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1640 96),Z5417,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2607,(R (R Z6230 u64 64) u128 128),Z2607,Z2607⟩,⟨Z3412,(R (R Z7144 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4773 u78 78) u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1862 68),(R (R Z5499 u27 27) u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2736 53),Z6526,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3677,(R (R (R Z7361 u64 64) u94 94) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3881,(R Z7639 u46 46),(R u68 Z163 68)⟩,⟨Z1155,(R Z4891 u78 78),Z1155,Z1155⟩,⟨Z2189,(R Z5756 u106 106),Z2189,Z2189⟩,⟨(R u57 Z2929 57),(R (R Z6838 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4316 u27 27) u91 91),(R Z7819 u46 46),(R u1 Z392 1)⟩,⟨Z1338,Z5308,Z1338,Z1338⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R Z5990 u94 94),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨Z3102,(R (R Z7026 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4586 u106 106),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1712,(R (R Z5448 u27 27) u91 91),Z1712,Z1712⟩,⟨Z2660,(R (R Z6289 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3470,(R Z7185 u47 47),Z3470,Z3470⟩⟩,⟨⟨(R Z941 u27 27),(R Z4798 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1949 u46 46),(R (R Z5532 u103 103) u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2754 53),(R Z6638 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3719,(R (R Z7397 u64 64) u128 128),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R (R Z7478 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u68 Z1004 68),(R Z4820 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1976,(R Z5565 u109 109),Z1976,Z1976⟩,⟨(R u53 Z2810 53),(R (R (R Z6705 u47 47) u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4017 u78 78) u109 109),(R (R Z7693 u46 46) u94 94),(R u65 Z212 65)⟩,⟨Z1189,(R (R Z5210 u27 27) u91 91),Z1189,Z1189⟩,⟨Z2237,(R Z5788 u106 106),Z2237,Z2237⟩,⟨(R u57 Z2949 57),Z6910,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4357 u27 27) u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1471,(R Z5353 u106 106),Z1471,Z1471⟩,⟨Z2487,Z6102,Z2487,Z2487⟩,⟨Z3211,Z7070,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z713 15),(R Z4646 u109 109),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1787,(R (R (R Z5470 u27 27) u91 91) u106 106),Z1787,Z1787⟩,⟨Z2693,Z6374,Z2693,Z2693⟩,⟨Z3585,(R (R Z7282 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,Z7520,(R u65 Z33 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z4853 u78 78) u103 103),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2053,(R Z5669 u106 106),Z2053,Z2053⟩,⟨Z2869,Z6740,Z2869,Z2869⟩⟩,⟨⟨(R u15 Z301 15),Z4190,(R (R (R Z7762 u64 64) u94 94) u128 128),(R u15 Z301 15)⟩,⟨(R u96 Z1228 96),Z5230,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2261,(R Z5837 u109 109),Z2261,Z2261⟩,⟨(R u57 Z3000 57),(R Z6943 u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4414,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1553,Z5402,Z1553,Z1553⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6170,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3341,Z7109,Z3341,Z3341⟩⟩,⟨⟨(R u96 Z803 96),Z4698,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1833 4),(R (R (R Z5487 u27 27) u91 91) u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2717,Z6462,Z2717,Z2717⟩,⟨Z3635,Z7334,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3861,(R (R Z7593 u46 46) u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R u86 Z1126 86) u94 94),(R Z4874 u78 78),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R u57 Z2089 57),(R (R Z5726 u103 103) u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2910 u128 128),Z6788,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4254 u27 27) u91 91),(R (R Z7802 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1305,(R Z5276 u106 106),Z1305,Z1305⟩,⟨(R Z2291 u106 106),Z5868,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3074 u64 64),(R (R Z6997 u46 46) u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4541 u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R Z5422 u27 27) u91 91),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2611,Z6246,Z2611,Z2611⟩,⟨Z3418,(R Z7160 u47 47),Z3418,Z3418⟩⟩,⟨⟨(R Z885 u22 22),(R Z4783 u78 78),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u53 Z1874 53),(R (R Z5503 u27 27) u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2740 117),(R Z6550 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3684,(R Z7367 u47 47),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3885,(R (R Z7649 u47 47) u94 94),(R u68 Z167 68)⟩,⟨Z1160,(R Z4895 u78 78),Z1160,Z1160⟩,⟨Z2213,(R (R Z5762 u106 106) u109 109),Z2213,Z2213⟩,⟨(R u121 Z2933 121),(R (R Z6855 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4328 u27 27) u91 91) u103 103),(R (R Z7826 u64 64) u128 128),(R u65 Z421 65)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5315 u27 27) u91 91),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2433,Z6010,Z2433,Z2433⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z657,Z4596,Z657,Z657⟩,⟨Z1726,(R (R Z5452 u27 27) u91 91),Z1726,Z1726⟩,⟨Z2666,Z6302,Z2666,Z2666⟩,⟨Z3491,(R Z7198 u46 46),Z3491,Z3491⟩⟩,⟨⟨(R Z967 u91 91),(R (R (R (R Z4803 u27 27) u78 78) u91 91) u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1957,(R Z5539 u103 103),Z1957,Z1957⟩,⟨(R u53 Z2759 53),(R (R Z6652 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3726,(R (R Z7422 u64 64) u128 128),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3780,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),(R Z4825 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2000,Z5577,Z2000,Z2000⟩,⟨(R u53 Z2820 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4032 u78 78),(R (R Z7722 u64 64) u128 128),(R u65 Z219 65)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R (R Z5214 u27 27) u91 91) u109 109),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2241,Z5808,Z2241,Z2241⟩,⟨(R u57 Z2953 57),Z6917,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4361 u27 27) u91 91),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1487,(R Z5372 u103 103),Z1487,Z1487⟩,⟨Z2495,Z6118,Z2495,Z2495⟩,⟨(R (R Z3235 u47 47) u64 64),Z7077,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u15 Z722 15),Z4656,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1805,(R (R Z5474 u27 27) u91 91),Z1805,Z1805⟩,⟨Z2699,(R (R Z6398 u64 64) u128 128),Z2699,Z2699⟩,⟨Z3593,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3829,(R (R (R Z7530 u64 64) u94 94) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z4858 u78 78) u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2071,(R Z5682 u109 109),Z2071,Z2071⟩,⟨(R Z2881 u64 64),(R (R Z6747 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4206,(R (R (R Z7768 u64 64) u94 94) u128 128),(R (R Z333 u79 79) u103 103)⟩,⟨(R u121 Z1268 121),Z5234,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2266,Z5848,Z2266,Z2266⟩,⟨(R u57 Z3011 57),(R (R Z6958 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4490,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u15 Z1573 15),Z5407,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2573,Z6188,Z2573,Z2573⟩,⟨Z3355,(R Z7124 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z814 1),Z4721,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1838 4),(R (R Z5491 u27 27) u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2725 53),(R Z6484 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3644,(R Z7349 u46 46),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3873,(R (R Z7604 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1130,(R (R Z4879 u78 78) u109 109),Z1130,Z1130⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R Z5731 u103 103) u109 109),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z2917 57),Z6798,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4291,(R (R Z7807 u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1316,(R Z5290 u109 109),Z1316,Z1316⟩,⟨(R (R Z2316 u46 46) u47 47),Z5954,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3087,Z7001,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z603 15),(R Z4552 u103 103),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨Z1659,(R (R Z5426 u27 27) u91 91),Z1659,Z1659⟩,⟨Z2634,(R Z6254 u94 94),Z2634,Z2634⟩,⟨Z3425,(R (R Z7167 u46 46) u47 47),Z3425,Z3425⟩⟩,⟨⟨(R u86 Z901 86),(R (R Z4789 u78 78) u106 106),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u117 Z1903 117),(R (R Z5507 u27 27) u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2744 117),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3692,(R Z7384 u46 46),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z3982 u78 78),(R Z7663 u46 46),(R u68 Z171 68)⟩,⟨Z1165,(R Z4900 u78 78),Z1165,Z1165⟩,⟨Z2220,(R (R Z5766 u106 106) u109 109),Z2220,Z2220⟩,⟨(R u121 Z2937 121),(R (R Z6883 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4337 u27 27) u91 91) u109 109),Z7835,(R u65 Z428 65)⟩,⟨(R u96 Z1431 96),(R (R (R Z5319 u27 27) u91 91) u109 109),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u109 109),Z6030,(R (R (R Z2451 u79 79) u103 103) u109 109),(R (R (R Z2451 u79 79) u103 103) u109 109)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7038,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z664,Z4606,Z664,Z664⟩,⟨Z1736,(R (R (R (R Z5456 u27 27) u91 91) u103 103) u109 109),Z1736,Z1736⟩,⟨Z2671,Z6322,Z2671,Z2671⟩,⟨Z3536,(R (R Z7226 u64 64) u128 128),Z3536,Z3536⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4807 u27 27) u78 78) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1964,(R (R Z5543 u106 106) u109 109),Z1964,Z1964⟩,⟨(R u117 Z2782 117),Z6666,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3732,(R Z7441 u47 47),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3787,Z7495,(R u65 Z25 65)⟩,⟨Z1018,(R Z4842 u78 78),Z1018,Z1018⟩,⟨Z2032,Z5583,Z2032,Z2032⟩,⟨(R u117 Z2834 117),Z6722,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z249 u22 22),(R Z4038 u78 78),(R (R Z7732 u64 64) u128 128),(R Z249 u22 22)⟩,⟨(R u96 Z1216 96),(R (R Z5218 u27 27) u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2246,(R Z5824 u109 109),Z2246,Z2246⟩,⟨(R u121 Z2973 121),(R Z6928 u46 46),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4365 u27 27) u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1497 u94 94),(R Z5379 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2503 u128 128),Z6138,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨(R Z3258 u128 128),Z7086,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z758,Z4680,Z758,Z758⟩,⟨(R Z1816 u103 103),(R (R Z5478 u27 27) u91 91),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2706,Z6418,Z2706,Z2706⟩,⟨Z3599,Z7298,Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3835,(R (R Z7566 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1108 86),(R (R Z4862 u78 78) u106 106),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z2077 u103 103),Z5691,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2895,Z6774,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z340 4),Z4230,(R Z7787 u46 46),(R u4 Z340 4)⟩,⟨(R u121 Z1280 121),Z5255,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2274,Z5859,Z2274,Z2274⟩,⟨(R u121 Z3028 121),Z6975,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4512,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1594,Z5412,Z1594,Z1594⟩,⟨Z2585,Z6214,Z2585,Z2585⟩,⟨Z3375,(R (R Z7133 u46 46) u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z825 1),Z4730,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u68 Z1854 68),(R (R Z5495 u27 27) u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2729 53),(R Z6494 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3651,(R Z7356 u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3877,(R (R Z7626 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1137,(R Z4885 u78 78),Z1137,Z1137⟩,⟨(R Z2157 u46 46),(R Z5749 u103 103),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2922 57),Z6820,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4309,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1330,Z5300,Z1330,Z1330⟩,⟨(R Z2321 u47 47),Z5970,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3098,(R Z7013 u47 47),Z3098,Z3098⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4567 u106 106),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u65 Z1694 65),(R (R Z5430 u27 27) u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2646,Z6274,Z2646,Z2646⟩,⟨Z3456,(R (R Z7172 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨Z917,(R Z4794 u78 78),Z917,Z917⟩,⟨Z1925,(R Z5524 u109 109),Z1925,Z1925⟩,⟨(R u117 Z2750 117),Z6602,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3710,(R (R Z7392 u46 46) u47 47),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z175,(R (R (R Z3990 u27 27) u78 78) u91 91),(R (R Z7677 u64 64) u128 128),Z175⟩,⟨Z1175,(R (R Z5193 u27 27) u91 91),Z1175,Z1175⟩,⟨Z2224,(R Z5776 u106 106),Z2224,Z2224⟩,⟨(R u121 Z2941 121),(R Z6897 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z440,(R (R Z4346 u27 27) u91 91),(R (R Z7842 u64 64) u128 128),Z440⟩,⟨(R u96 Z1439 96),(R (R Z5324 u27 27) u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6054,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R Z3180 u64 64),(R (R Z7052 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z676 u46 46),Z4620,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1761,(R (R (R Z5460 u27 27) u91 91) u103 103),Z1761,Z1761⟩,⟨Z2675,(R Z6340 u47 47),Z2675,Z2675⟩,⟨Z3546,(R Z7248 u94 94),Z3546,Z3546⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4811 u27 27) u78 78) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1968,(R Z5550 u106 106),Z1968,Z1968⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6678 u47 47),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,⟨Z3738,(R (R Z7450 u47 47) u94 94),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R Z7464 u46 46),(R u1 Z12 1)⟩,⟨(R u4 Z990 4),(R Z4817 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1973,(R Z5562 u109 109),Z1973,Z1973⟩,⟨(R u53 Z2807 53),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4011 u78 78) u106 106),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1180,Z5205,Z1180,Z1180⟩,⟨Z2233,(R Z5785 u106 106),Z2233,Z2233⟩,⟨Z2946,Z6902,Z2946,Z2946⟩⟩,⟨⟨Z462,(R (R Z4354 u27 27) u91 91),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z462⟩,⟨Z1455,Z5336,Z1455,Z1455⟩,⟨Z2482,Z6094,Z2482,Z2482⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7064 u46 46),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4637 u109 109),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1771,(R (R (R Z5466 u27 27) u91 91) u106 106),Z1771,Z1771⟩,⟨Z2690,Z6358,Z2690,Z2690⟩,⟨Z3566,(R (R Z7264 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3801,(R (R Z7511 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4848 u78 78),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2040,(R Z5662 u103 103),Z2040,Z2040⟩,⟨(R Z2857 u103 103),Z6734,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4046 u78 78),(R (R Z7756 u47 47) u94 94),(R Z276 u78 78)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R Z5225 u106 106),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2256,(R Z5833 u109 109),Z2256,Z2256⟩,⟨(R u121 Z2981 121),Z6937,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z546,Z4406,Z546,Z546⟩,⟨Z1510,(R Z5395 u109 109),Z1510,Z1510⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6154 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3317,Z7098,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z767 15),Z4692,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u4 Z1827 4),(R (R (R Z5484 u27 27) u91 91) u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2714,Z6442,Z2714,Z2714⟩,⟨Z3620,(R (R Z7306 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3858,(R Z7584 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R u86 Z1123 86) u94 94),(R (R Z4867 u78 78) u106 106),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨Z2082,(R (R Z5714 u103 103) u106 106),Z2082,Z2082⟩,⟨(R Z2907 u128 128),(R Z6783 u94 94),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z351 4),Z4246,(R (R (R Z7795 u47 47) u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1299,(R (R Z5269 u106 106) u109 109),Z1299,Z1299⟩,⟨Z2287,Z5865,Z2287,Z2287⟩,⟨Z3062,(R Z6989 u47 47),Z3062,Z3062⟩⟩,⟨⟨(R u68 Z586 68),(R Z4534 u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1649 96),(R (R Z5419 u27 27) u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2608,(R (R Z6232 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3413,(R (R Z7151 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4774 u78 78) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1863 68),(R (R Z5500 u27 27) u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2737 117),(R (R Z6530 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3680,Z7364,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3882,Z7641,(R u68 Z164 68)⟩,⟨Z1156,(R Z4892 u78 78),Z1156,Z1156⟩,⟨Z2191,(R Z5758 u106 106),Z2191,Z2191⟩,⟨(R u121 Z2930 121),(R Z6839 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4322 u27 27) u91 91),Z7821,(R u1 Z395 1)⟩,⟨(R Z1339 u94 94),Z5309,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2398 u78 78) u109 109),Z5994,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R Z3103 u128 128),(R (R Z7030 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z653,(R Z4587 u106 106),Z653,Z653⟩,⟨Z1718,(R (R Z5449 u27 27) u91 91),Z1718,Z1718⟩,⟨Z2661,(R (R Z6290 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3471,(R (R Z7187 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R Z942 u27 27),(R (R (R Z4799 u27 27) u78 78) u91 91),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1952,(R Z5535 u103 103),Z1952,Z1952⟩,⟨(R u53 Z2755 53),(R Z6642 u47 47),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3721,(R Z7407 u46 46),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3775,(R (R Z7482 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u68 Z1006 68),(R Z4821 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1978,Z5571,Z1978,Z1978⟩,⟨(R u53 Z2817 53),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4019 u78 78) u109 109),(R (R (R Z7696 u64 64) u94 94) u128 128),(R u65 Z213 65)⟩,⟨Z1192,(R (R (R Z5211 u27 27) u91 91) u103 103),Z1192,Z1192⟩,⟨Z2238,(R Z5790 u109 109),Z2238,Z2238⟩,⟨(R u57 Z2950 57),(R Z6913 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4358 u27 27) u91 91),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1472,(R Z5355 u109 109),Z1472,Z1472⟩,⟨Z2489,Z6106,Z2489,Z2489⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7072 u94 94),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4647 u109 109),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1788,(R (R (R Z5471 u27 27) u91 91) u106 106),Z1788,Z1788⟩,⟨Z2694,Z6378,Z2694,Z2694⟩,⟨Z3586,(R (R Z7287 u46 46) u47 47),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3826,(R (R Z7521 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u117 Z1062 117),(R (R Z4855 u78 78) u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2056,(R Z5671 u106 106),Z2056,Z2056⟩,⟨Z2871,Z6742,Z2871,Z2871⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4194 u27 27) u91 91),(R (R (R Z7763 u46 46) u47 47) u94 94),(R Z328 u79 79)⟩,⟨Z1235,Z5231,Z1235,Z1235⟩,⟨Z2263,Z5838,Z2263,Z2263⟩,⟨(R u57 Z3001 57),(R (R Z6945 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4417,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u15 Z1567 15),Z5403,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6174,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3351,(R Z7114 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u96 Z804 96),Z4708,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1834 4),(R (R Z5488 u27 27) u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2718,Z6466,Z2718,Z2718⟩,⟨Z3637,(R Z7339 u46 46),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3862,(R (R Z7594 u47 47) u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R u86 Z1127 86) u94 94),(R (R Z4876 u78 78) u109 109),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u57 Z2095 57),(R (R Z5727 u103 103) u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2911 u128 128),(R Z6789 u46 46),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z365 68),Z4258,Z7803,(R u68 Z365 68)⟩,⟨Z1310,(R Z5286 u109 109),Z1310,Z1310⟩,⟨(R Z2292 u106 106),Z5869,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3075 u64 64),(R (R Z6998 u47 47) u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4546 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R (R Z5423 u27 27) u91 91) u109 109),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2613,Z6248,Z2613,Z2613⟩,⟨Z3420,(R (R Z7162 u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R Z887 u22 22),(R (R (R Z4784 u27 27) u78 78) u91 91),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u53 Z1879 53),(R (R Z5504 u27 27) u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2741 117),(R (R Z6554 u46 46) u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3686,Z7368,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3886,(R (R (R Z7651 u64 64) u94 94) u128 128),(R u68 Z168 68)⟩,⟨Z1161,(R Z4897 u78 78),Z1161,Z1161⟩,⟨(R Z2215 u47 47),(R (R Z5763 u106 106) u109 109),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2934 121),(R (R Z6873 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4329 u27 27) u91 91) u106 106),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u65 Z422 65)⟩,⟨(R Z1418 u27 27),(R (R (R Z5316 u27 27) u91 91) u103 103),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R Z2448 u103 103) u109 109),(R Z6014 u46 46),(R (R Z2448 u103 103) u109 109),(R (R Z2448 u103 103) u109 109)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7034 u47 47),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z658,Z4599,Z658,Z658⟩,⟨Z1729,(R (R Z5453 u27 27) u91 91),Z1729,Z1729⟩,⟨Z2667,Z6304,Z2667,Z2667⟩,⟨Z3495,(R Z7199 u47 47),Z3495,Z3495⟩⟩,⟨⟨(R Z968 u91 91),(R (R (R Z4804 u27 27) u78 78) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1959,(R Z5540 u103 103),Z1959,Z1959⟩,⟨(R u53 Z2761 53),Z6654,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3727,Z7428,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3782,(R Z7486 u47 47),(R u65 Z22 65)⟩,⟨(R u68 Z1013 68),(R (R Z4838 u78 78) u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2001 u47 47),Z5579,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2821 53),Z6716,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z225,(R Z4033 u78 78),(R (R Z7726 u64 64) u128 128),Z225⟩,⟨(R u96 (R u86 Z1210 86) 96),(R (R Z5215 u27 27) u91 91),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2242,(R Z5817 u109 109),Z2242,Z2242⟩,⟨(R u57 Z2954 57),Z6919,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z493,(R (R Z4362 u27 27) u91 91),Z493,Z493⟩,⟨Z1490,(R Z5373 u106 106),Z1490,Z1490⟩,⟨Z2498,Z6122,Z2498,Z2498⟩,⟨(R Z3237 u47 47),(R Z7078 u46 46),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z4658,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R Z1813 u103 103),(R (R Z5475 u27 27) u91 91),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2700,Z6402,Z2700,Z2700⟩,⟨Z3594,(R (R Z7292 u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3830,Z7544,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z4859 u78 78) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2072,(R Z5683 u109 109),Z2072,Z2072⟩,⟨(R Z2883 u64 64),(R (R Z6763 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z334,(R Z4210 u103 103),(R Z7778 u46 46),Z334⟩,⟨(R u121 Z1270 121),(R Z5248 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2267,Z5855,Z2267,Z2267⟩,⟨(R u57 Z3013 57),Z6964,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4494,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1581 96),Z5408,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2576,Z6192,Z2576,Z2576⟩,⟨Z3357,(R (R Z7127 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z817 1),Z4725,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1848 68),(R (R Z5492 u27 27) u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2726 53),Z6486,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3645,(R Z7350 u47 47),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3874,(R (R Z7617 u64 64) u128 128),(R u4 Z155 4)⟩,⟨Z1132,(R (R Z4880 u78 78) u109 109),Z1132,Z1132⟩,⟨Z2138,(R Z5736 u103 103),Z2138,Z2138⟩,⟨(R u57 Z2918 57),(R (R Z6805 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4298,Z7810,(R u68 Z372 68)⟩,⟨Z1322,(R Z5291 u109 109),Z1322,Z1322⟩,⟨(R (R Z2318 u46 46) u47 47),Z5958,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3092,(R Z7005 u46 46),Z3092,Z3092⟩⟩,⟨⟨Z609,(R Z4553 u106 106),Z609,Z609⟩,⟨(R u1 Z1663 1),(R (R Z5427 u27 27) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,Z6266,Z2635,Z2635⟩,⟨Z3428,(R Z7168 u46 46),Z3428,Z3428⟩⟩,⟨⟨(R u86 Z903 86),(R Z4790 u78 78),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u117 Z1907 117),(R (R Z5508 u27 27) u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2745 117),(R Z6592 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3696,(R (R Z7387 u64 64) u128 128),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z3985 u78 78),(R (R Z7666 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1169,(R Z4901 u78 78),Z1169,Z1169⟩,⟨Z2221,(R Z5770 u106 106),Z2221,Z2221⟩,⟨(R u121 Z2938 121),Z6888,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4338 u27 27) u91 91) u109 109),(R Z7838 u46 46),(R u65 Z430 65)⟩,⟨(R u96 Z1432 96),(R (R Z5320 u27 27) u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u109 109),Z6034,(R (R (R Z2453 u79 79) u103 103) u109 109),(R (R (R Z2453 u79 79) u103 103) u109 109)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7048,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z666,Z4608,Z666,Z666⟩,⟨Z1744,(R (R (R Z5457 u27 27) u91 91) u103 103),Z1744,Z1744⟩,⟨Z2672,Z6326,Z2672,Z2672⟩,⟨Z3538,(R (R Z7237 u64 64) u128 128),Z3538,Z3538⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4808 u27 27) u78 78) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1965,(R Z5546 u106 106),Z1965,Z1965⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z6670 u64 64) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,⟨Z3733,(R (R Z7443 u64 64) u128 128),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3789,Z7499,(R u65 Z26 65)⟩,⟨Z1023,(R Z4843 u78 78),Z1023,Z1023⟩,⟨Z2033,Z5584,Z2033,Z2033⟩,⟨(R u117 Z2836 117),Z6725,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z250,(R Z4039 u78 78),(R (R (R Z7740 u64 64) u94 94) u128 128),Z250⟩,⟨(R u96 Z1217 96),(R (R Z5219 u27 27) u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2247,(R Z5825 u109 109),Z2247,Z2247⟩,⟨(R u121 Z2974 121),(R Z6929 u47 47),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4366 u27 27) u91 91),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1498 u94 94),(R Z5380 u106 106),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2504 u128 128),Z6140,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨(R Z3259 u128 128),Z7087,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u15 Z759 15),Z4681,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1817 u103 103),(R (R Z5479 u27 27) u91 91),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2707,Z6422,Z2707,Z2707⟩,⟨Z3601,Z7301,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3837,Z7567,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1114 86),(R (R Z4863 u78 78) u106 106),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z2078 u103 103),Z5700,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2897,(R Z6775 u46 46),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z341 4),Z4234,(R (R Z7790 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1288,Z5257,Z1288,Z1288⟩,⟨Z2275,Z5860,Z2275,Z2275⟩,⟨(R u121 Z3036 121),Z6976,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4513 u103 103) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5413,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2601,(R Z6218 u46 46),Z2601,Z2601⟩,⟨Z3376,(R Z7135 u94 94),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z840 65),Z4731,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1857 68),(R (R Z5496 u27 27) u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2731 53),Z6506,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3671,(R (R Z7358 u46 46) u94 94),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3878,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1146,(R Z4887 u78 78),Z1146,Z1146⟩,⟨(R Z2159 u46 46),(R Z5751 u103 103),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2926 57),Z6823,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4310,(R (R (R Z7816 u47 47) u64 64) u128 128),(R u68 Z379 68)⟩,⟨(R Z1335 u94 94),Z5302,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2388,Z5974,Z2388,Z2388⟩,⟨(R Z3099 u128 128),(R (R Z7015 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4572 u106 106),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u65 Z1698 65),(R (R (R Z5443 u27 27) u91 91) u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,(R Z6278 u46 46),Z2649,Z2649⟩,⟨Z3462,Z7173,Z3462,Z3462⟩⟩,⟨⟨Z924,(R Z4795 u78 78),Z924,Z924⟩,⟨Z1937,Z5527,Z1937,Z1937⟩,⟨(R u117 Z2751 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3712,(R Z7393 u46 46),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z3992 u27 27) u78 78) u91 91),(R Z7678 u46 46),(R u1 Z176 1)⟩,⟨Z1176,Z5194,Z1176,Z1176⟩,⟨Z2225,(R Z5778 u106 106),Z2225,Z2225⟩,⟨(R u121 Z2942 121),(R Z6898 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z446,(R (R Z4349 u27 27) u91 91),(R (R Z7843 u46 46) u47 47),Z446⟩,⟨(R Z1444 u91 91),(R (R Z5325 u27 27) u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6078,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7056,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4625 u109 109),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1762 u106 106),(R (R (R Z5461 u27 27) u91 91) u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2677,Z6342,Z2677,Z2677⟩,⟨Z3547,(R (R Z7254 u47 47) u94 94),Z3547,Z3547⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4812 u27 27) u78 78) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1969,Z5553,Z1969,Z1969⟩,⟨(R u117 Z2787 117),Z6682,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3739,(R (R (R Z7452 u64 64) u94 94) u128 128),Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30507 ok30507)
